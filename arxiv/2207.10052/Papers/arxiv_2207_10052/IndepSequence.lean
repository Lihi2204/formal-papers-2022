module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaella Mulas, Jiaxi Nie, "On Tur\'an
   numbers for disconnected hypergraphs", arXiv:2207.10052, https://arxiv.org/abs/2207.10052,
   DOI: https://doi.org/10.1007/s10474-023-01340-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10052.Defs
public import Mathlib.Algebra.BigOperators.Fin

import PaperLib.Combinatorics.Hypergraph.ListColoring

/-!
# Independence Sequences, Disjoint Unions, Realizability, and Dual Turán Definitions

This module formalizes the foundational Section 2 invariants (, lines
160–174) of Raffaella Mulas and Jiaxi Nie, *On Turán numbers for disconnected hypergraphs*
(`arXiv:2207.10052v2`, `Turan.tex`), inside
`namespace Papers.arxiv_2207_10052`.

## Main declarations

- **Independence sequence `S(H)`**: `Papers.arxiv_2207_10052.indepSeq`, `indepSeq_def`,
  `card_indepSeq`, `sum_indepSeq_toHypergraph`, `sum_indepSeq`,
  `mem_indepSeq_eq_one_or_sub_one_le`, `mem_indepSeq_pos`, `indepSeq_eq_singleton_iff_toHypergraph`,
  `indepSeq_eq_singleton_iff`, `iso_indepSeq_eq`.
- **Disjoint unions and component splitting**: `Papers.arxiv_2207_10052.disjointUnion`,
  `card_edges_disjointUnion`, `indepSeq_disjointUnion`, `disjointUnionFin`,
  `card_edges_disjointUnionFin`, `indepSeq_disjointUnionFin`, `disjointUnionPair`,
  `card_edges_disjointUnionPair`, `indepSeq_disjointUnionPair`, `exists_split_of_indepSeq_add`,
  `exists_family_of_indepSeq_eq_sum`.
- **Admissible sequences and realizability**: `Papers.arxiv_2207_10052.IsAdmissibleSeq`,
  `exists_isConnected_indepNum_eq`, `exists_indepSeq_eq_singleton`,
  `exists_indepSeq_eq_of_isAdmissibleSeq`.
- **Dual Turán sequence invariants**: `Papers.arxiv_2207_10052.dualTuranSeq`,
  `dualTuranSeq_le_card_edges`, `exists_card_edges_eq_dualTuranSeq`, `dualTuranSeq_le_choose`,
  `dualTuranSeqDensity`, `dualTuranSeqDensity_eq_of_tendsto`, `dualTuranSeq_singleton_sub_one`,
  `dualTuranSeq_singleton_two_of_three`, `dualTuranSeqDensity_singleton_sub_one`,
  `dualTuranSeqDensity_three_two`.

## Source correspondence

All labels and line numbers below refer to `Turan.tex`
(`arXiv:2207.10052v2`):

- Section 2 (, lines 160–174): `indepSeq`, `IsAdmissibleSeq`,
  `exists_isConnected_indepNum_eq`, `exists_indepSeq_eq_of_isAdmissibleSeq`, `dualTuranSeq`,
  `dualTuranSeqDensity`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2207_10052

/-! ### Independence Sequence `indepSeq` and Disjoint Unions -/

section IndepSequence

variable {r : ℕ} {U V : Type*}

/-- The **independence sequence** `S(H)` of a finite `r`-uniform hypergraph `H`: the multiset of
independence numbers `(H.toHypergraph.induce C).indepNum` over all connected components `C` of
`H.toHypergraph`. -/
noncomputable def indepSeq {r : ℕ} {V : Type*} [Finite V] (H : UniformHypergraph r V) :
    Multiset ℕ :=
  (H.toHypergraph.finite_components (Set.toFinite _)).toFinset.val.map
    fun C ↦ (H.toHypergraph.induce C).indepNum

/-- Definitional unfolding of `Papers.arxiv_2207_10052.indepSeq`. -/
lemma indepSeq_def [Finite V] (H : UniformHypergraph r V) :
    indepSeq H = (H.toHypergraph.finite_components (Set.toFinite _)).toFinset.val.map
      fun C ↦ (H.toHypergraph.induce C).indepNum := by rfl

/-- The cardinality of `indepSeq H` equals the connected-component count `componentCount H`. -/
theorem card_indepSeq [Finite V] (H : UniformHypergraph r V) :
    (indepSeq H).card = componentCount H := by
  rw [indepSeq_def, Multiset.card_map, Finset.card_val, componentCount_def,
    Hypergraph.componentCount_def,
    Set.ncard_eq_toFinset_card _ (H.toHypergraph.finite_components (Set.toFinite _))]

/-- When `1 ≤ r`, the sum of `indepSeq H` equals `H.toHypergraph.indepNum`. -/
theorem sum_indepSeq_toHypergraph [Finite V] (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    (indepSeq H).sum = H.toHypergraph.indepNum := by
  rw [indepSeq_def]
  have hsum :
      ((H.toHypergraph.finite_components (Set.toFinite _)).toFinset.val.map
        fun C ↦ (H.toHypergraph.induce C).indepNum).sum =
        ∑ C ∈ (H.toHypergraph.finite_components (Set.toFinite _)).toFinset,
          (H.toHypergraph.induce C).indepNum := rfl
  rw [hsum, ← H.toHypergraph.indepNum_eq_sum_components_induce (Set.toFinite _)
    (H.isUniform_toHypergraph.hasNonemptyEdges hr)]

/-- When `1 ≤ r`, the sum of `indepSeq H` equals `H.indepNum`. -/
theorem sum_indepSeq [Fintype V] [DecidableEq V] (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    (indepSeq H).sum = H.indepNum :=
  (sum_indepSeq_toHypergraph hr H).trans (H.toHypergraph_indepNum hr)

/-- When `2 ≤ r`, every entry `s ∈ indepSeq H` satisfies `s = 1 ∨ r - 1 ≤ s`. -/
theorem mem_indepSeq_eq_one_or_sub_one_le [Finite V] (hr : 2 ≤ r)
    {H : UniformHypergraph r V} {s : ℕ} (hs : s ∈ indepSeq H) :
    s = 1 ∨ r - 1 ≤ s := by
  rw [indepSeq_def, Multiset.mem_map] at hs
  rcases hs with ⟨C, hCmem, rfl⟩
  have hC : C ∈ H.toHypergraph.components :=
    (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp hCmem
  have hCpos : 1 ≤ C.ncard :=
    (Set.ncard_pos (Set.toFinite C)).mpr (H.toHypergraph.nonempty_of_mem_components hC)
  rcases Nat.eq_or_lt_of_le hCpos with h1 | h2
  · left
    exact H.toHypergraph.induce_indepNum_eq_one_of_mem_components_of_ncard_eq_one
      hr H.isUniform_toHypergraph hC h1.symm
  · right
    exact H.toHypergraph.sub_one_le_induce_indepNum_of_mem_components
      hr H.isUniform_toHypergraph (Set.toFinite _) hC h2

/-- When `2 ≤ r`, every entry of `indepSeq H` is strictly positive. -/
theorem mem_indepSeq_pos [Finite V] (hr : 2 ≤ r) {H : UniformHypergraph r V} {s : ℕ}
    (hs : s ∈ indepSeq H) : 0 < s := by
  rcases mem_indepSeq_eq_one_or_sub_one_le hr hs with rfl | hle
  · exact Nat.one_pos
  · omega

private lemma toHypergraph_induce_univ (H : UniformHypergraph r V) :
    H.toHypergraph.induce Set.univ = H.toHypergraph := by
  ext x <;> simp

private lemma toHypergraph_components_eq_singleton_of_isConnected
    {H : UniformHypergraph r V} (hconn : IsConnected H) :
    H.toHypergraph.components = {Set.univ} := by
  rw [isConnected_def, Hypergraph.isConnected_def] at hconn
  rcases hconn with ⟨⟨u₀, hu₀⟩, hreach⟩
  have hcomp : H.toHypergraph.componentOf u₀ = Set.univ := by
    ext v
    simp only [Hypergraph.mem_componentOf_iff, Set.mem_univ, iff_true]
    exact hreach hu₀ (by simp)
  ext C
  simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_univ, true_and,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hC ↦ ⟨u₀, hcomp.trans hC.symm⟩⟩
  rw [← hv, ← hcomp]
  exact ((H.toHypergraph.componentOf_eq_componentOf_iff hu₀).mpr (hreach hu₀ (by simp))).symm

/-- `indepSeq H = {s}` if and only if `H` is connected and `H.toHypergraph.indepNum = s`. -/
theorem indepSeq_eq_singleton_iff_toHypergraph [Finite V] {H : UniformHypergraph r V} {s : ℕ} :
    indepSeq H = {s} ↔ IsConnected H ∧ H.toHypergraph.indepNum = s := by
  classical
  constructor
  · intro hEq
    have hcard : componentCount H = 1 := by
      rw [← card_indepSeq, hEq, Multiset.card_singleton]
    have hconn : IsConnected H := isConnected_iff_componentCount_eq_one.mpr hcard
    have hset : (H.toHypergraph.finite_components (Set.toFinite _)).toFinset = {Set.univ} := by
      ext C
      rw [Set.Finite.mem_toFinset, mem_singleton,
        toHypergraph_components_eq_singleton_of_isConnected hconn, Set.mem_singleton_iff]
    rw [indepSeq_def, hset, Finset.singleton_val, Multiset.map_singleton,
      toHypergraph_induce_univ, Multiset.singleton_inj] at hEq
    exact ⟨hconn, hEq⟩
  · rintro ⟨hconn, rfl⟩
    have hset : (H.toHypergraph.finite_components (Set.toFinite _)).toFinset = {Set.univ} := by
      ext C
      rw [Set.Finite.mem_toFinset, mem_singleton,
        toHypergraph_components_eq_singleton_of_isConnected hconn, Set.mem_singleton_iff]
    rw [indepSeq_def, hset, Finset.singleton_val, Multiset.map_singleton,
      toHypergraph_induce_univ]

/-- When `1 ≤ r`, `indepSeq H = {s}` if and only if `H` is connected and `H.indepNum = s`. -/
theorem indepSeq_eq_singleton_iff [Fintype V] [DecidableEq V] (hr : 1 ≤ r)
    {H : UniformHypergraph r V} {s : ℕ} :
    indepSeq H = {s} ↔ IsConnected H ∧ H.indepNum = s := by
  rw [indepSeq_eq_singleton_iff_toHypergraph, H.toHypergraph_indepNum hr]

private lemma induce_indepNum_eq_of_inj_image (H₁ : Hypergraph U) (H₂ : Hypergraph V)
    (f : U → V) (hf : Function.Injective f) (C₁ : Set U) (C₂ : Set V)
    (hC : f '' C₁ = C₂) (hV₁ : H₁.vertexSet = Set.univ) (hV₂ : H₂.vertexSet = Set.univ)
    (hmap₁ : ∀ e ∈ H₁.edgeSet, e ⊆ C₁ → f '' e ∈ H₂.edgeSet)
    (hmap₂ : ∀ e ∈ H₂.edgeSet, e ⊆ C₂ → ∃ e₀ ∈ H₁.edgeSet, f '' e₀ = e) :
    (H₂.induce C₂).indepNum = (H₁.induce C₁).indepNum := by
  classical
  have hiff : ∀ I : Set U, (I ⊆ (H₁.induce C₁).vertexSet ∧ (H₁.induce C₁).IsStrongIndep I) ↔
      ((f '' I) ⊆ (H₂.induce C₂).vertexSet ∧ (H₂.induce C₂).IsStrongIndep (f '' I)) := by
    intro I
    rw [Hypergraph.induce_vertexSet, Hypergraph.induce_vertexSet, hV₁, hV₂,
      Set.univ_inter, Set.univ_inter, ← hC, Set.image_subset_image_iff hf]
    refine and_congr_right fun _ ↦ ?_
    rw [Hypergraph.isStrongIndep_iff, Hypergraph.isStrongIndep_iff]
    constructor
    · rintro hI e ⟨he₂, heC₂⟩ heI
      obtain ⟨e₀, he₀, rfl⟩ := hmap₂ e he₂ (hC ▸ heC₂)
      have he₀C₁ : e₀ ⊆ C₁ := (Set.image_subset_image_iff hf).mp heC₂
      have he₀I : e₀ ⊆ I := (Set.image_subset_image_iff hf).mp heI
      exact hI e₀ ⟨he₀, he₀C₁⟩ he₀I
    · rintro hJ e ⟨he₁, heC₁⟩ heI
      exact hJ (f '' e) ⟨hmap₁ e he₁ heC₁, Set.image_mono heC₁⟩ (Set.image_mono heI)
  have hsets :
      {c : ℕ | ∃ J : Set V, J ⊆ (H₂.induce C₂).vertexSet ∧
          (H₂.induce C₂).IsStrongIndep J ∧ J.ncard = c} =
        {c : ℕ | ∃ I : Set U, I ⊆ (H₁.induce C₁).vertexSet ∧
          (H₁.induce C₁).IsStrongIndep I ∧ I.ncard = c} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨J, hJV, hJind, rfl⟩
      have hJC₂ : J ⊆ C₂ := by simpa [Hypergraph.induce_vertexSet, hV₂] using hJV
      let I : Set U := f ⁻¹' J
      have hJI : f '' I = J := by
        ext v
        simp only [I, Set.mem_image, Set.mem_preimage]
        refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun hv ↦ ?_⟩
        rcases hC ▸ hJC₂ hv with ⟨u, _, rfl⟩
        exact ⟨u, hv, rfl⟩
      have hI := (hiff I).mpr ⟨hJI ▸ hJV, hJI ▸ hJind⟩
      refine ⟨I, hI.1, hI.2, ?_⟩
      rw [← hJI, Set.ncard_image_of_injective I hf]
    · rintro ⟨I, hIV, hIind, rfl⟩
      exact ⟨f '' I, ((hiff I).mp ⟨hIV, hIind⟩).1, ((hiff I).mp ⟨hIV, hIind⟩).2,
        Set.ncard_image_of_injective I hf⟩
  rw [Hypergraph.indepNum_def, Hypergraph.indepNum_def, hsets]

private lemma iso_induce_component_indepNum_eq {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) (C : Set U) :
    (H.toHypergraph.induce (φ '' C)).indepNum = (F.toHypergraph.induce C).indepNum := by
  classical
  refine induce_indepNum_eq_of_inj_image F.toHypergraph H.toHypergraph φ
    (EquivLike.injective φ) C (φ '' C) rfl F.toHypergraph_vertexSet H.toHypergraph_vertexSet
    ?_ ?_
  · intro e he _
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    have hmem : e₀.map φ.toEquiv.toEmbedding ∈ H.edges := φ.map_mem_edges_iff.mpr he₀
    rw [← coe_mem_toHypergraph_edgeSet, Finset.coe_map] at hmem
    exact hmem
  · intro e he _
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    refine ⟨(e₀.map φ.symm.toEquiv.toEmbedding : Finset U),
      coe_mem_toHypergraph_edgeSet.mpr (φ.symm.map_mem_edges_iff.mpr he₀), ?_⟩
    ext v
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe,
      Iso.symm_toEquiv]
    refine ⟨fun ⟨u, ⟨w, hw, huw⟩, huv⟩ ↦ ?_, fun hv ↦ ⟨φ.toEquiv.symm v, ⟨v, hv, rfl⟩,
      by rw [← Iso.coe_toEquiv, φ.toEquiv.apply_symm_apply]⟩⟩
    rw [← huv, ← huw, ← Iso.coe_toEquiv, φ.toEquiv.apply_symm_apply]
    exact hw

/-- Isomorphic finite `r`-uniform hypergraphs have equal independence sequences. -/
theorem iso_indepSeq_eq [Finite U] [Finite V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) :
    indepSeq F = indepSeq H := by
  classical
  let K_F := (F.toHypergraph.finite_components (Set.toFinite _)).toFinset
  let K_H := (H.toHypergraph.finite_components (Set.toFinite _)).toFinset
  let emb : Set U ↪ Set V := ⟨Set.image φ, Set.image_injective.mpr (EquivLike.injective φ)⟩
  have hK : K_H = K_F.map emb := by
    ext D
    simp only [K_H, K_F, Set.Finite.mem_toFinset, Finset.mem_map]
    rw [iso_components_eq_image φ, Set.mem_image]
    rfl
  rw [indepSeq_def, indepSeq_def]
  change (K_F.val.map fun C ↦ (F.toHypergraph.induce C).indepNum) =
    (K_H.val.map fun D ↦ (H.toHypergraph.induce D).indepNum)
  rw [hK, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun C _ ↦ (iso_induce_component_indepNum_eq φ C).symm

/-- The **disjoint union** of a finite family of `r`-uniform hypergraphs `H i` on `V i`,
realized on the sigma vertex type `Σ i, V i`. -/
def disjointUnion {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i)) :
    UniformHypergraph r (Σ i, V i) where
  edges := Finset.univ.biUnion fun i ↦
    (H i).edges.map ⟨Finset.map ⟨Sigma.mk i, sigma_mk_injective⟩,
      Finset.map_injective ⟨Sigma.mk i, sigma_mk_injective⟩⟩
  edge_card e he := by
    rcases mem_biUnion.mp he with ⟨i, _, hie⟩
    rcases Finset.mem_map.mp hie with ⟨f, hf, rfl⟩
    simpa using (H i).edge_card f hf

/-- Definitional unfolding of `Papers.arxiv_2207_10052.disjointUnion`. -/
lemma disjointUnion_def {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i)) :
    disjointUnion H =
      ⟨Finset.univ.biUnion fun i ↦
        (H i).edges.map ⟨Finset.map ⟨Sigma.mk i, sigma_mk_injective⟩,
          Finset.map_injective ⟨Sigma.mk i, sigma_mk_injective⟩⟩,
        fun e he ↦ by
          rcases mem_biUnion.mp he with ⟨i, _, hie⟩
          rcases Finset.mem_map.mp hie with ⟨f, hf, rfl⟩
          simpa using (H i).edge_card f hf⟩ := by rfl

/-- Membership characterization for `(disjointUnion H).edges`. -/
@[simp, grind =]
theorem mem_disjointUnion_edges_iff {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] {H : ∀ i, UniformHypergraph r (V i)}
    {e : Finset (Σ i, V i)} :
    e ∈ (disjointUnion H).edges ↔
      ∃ i : ι, ∃ f ∈ (H i).edges, f.map ⟨Sigma.mk i, sigma_mk_injective⟩ = e := by
  rw [disjointUnion_def]
  simp

/-- When `1 ≤ r`, the edge count of `disjointUnion H` equals `∑ i, #(H i).edges`. -/
theorem card_edges_disjointUnion {r : ℕ} (hr : 1 ≤ r) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i)) :
    #(disjointUnion H).edges = ∑ i : ι, #(H i).edges := by
  rw [disjointUnion_def]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) (fun i ↦
      (H i).edges.map ⟨Finset.map ⟨Sigma.mk i, sigma_mk_injective⟩,
        Finset.map_injective ⟨Sigma.mk i, sigma_mk_injective⟩⟩) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    rcases Finset.mem_map.mp hei with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_map.mp hej with ⟨f₂, _, hEq⟩
    have hcard : #f₁ = r := (H i).edge_card f₁ hf₁
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #f₁)
    have hEq' : f₂.map ⟨Sigma.mk j, sigma_mk_injective⟩ =
        f₁.map ⟨Sigma.mk i, sigma_mk_injective⟩ := hEq
    have hmem : (⟨i, v⟩ : Σ k, V k) ∈ f₂.map ⟨Sigma.mk j, sigma_mk_injective⟩ := by
      rw [hEq']
      exact Finset.mem_map_of_mem _ hv
    rcases Finset.mem_map.mp hmem with ⟨_, _, hmk⟩
    exact hij (congrArg Sigma.fst hmk).symm
  rw [Finset.card_biUnion (fun i hi j hj hij ↦ hdisj hi hj hij)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.card_map _

private lemma disjointUnion_reflTransGen_fst {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i))
    {u v : Σ i, V i}
    (hrel : Relation.ReflTransGen (disjointUnion H).toHypergraph.Adj u v) :
    u.1 = v.1 := by
  induction hrel with
  | refl => rfl
  | @tail z w _ hadj ih =>
    rcases hadj with ⟨e, he, hze, hwe⟩
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    rcases mem_disjointUnion_edges_iff.mp he₀ with ⟨k, f, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hze) with ⟨a, _, hza⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hwe) with ⟨b, _, hwb⟩
    have hza' : (⟨k, a⟩ : Σ m, V m) = z := hza
    have hwb' : (⟨k, b⟩ : Σ m, V m) = w := hwb
    have h1 : k = z.1 := congrArg (Sigma.fst : (Σ m, V m) → ι) hza'
    have h2 : k = w.1 := congrArg (Sigma.fst : (Σ m, V m) → ι) hwb'
    exact ih.trans (h1.symm.trans h2)

private lemma disjointUnion_reflTransGen_lift {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i))
    (i : ι) {u v : Σ k, V k}
    (hrel : Relation.ReflTransGen (disjointUnion H).toHypergraph.Adj u v)
    (hu : u.1 = i) (hv : v.1 = i) :
    Relation.ReflTransGen (H i).toHypergraph.Adj (hu ▸ u.2) (hv ▸ v.2) := by
  induction hrel with
  | refl => exact .refl
  | @tail z w hxz hadj ih =>
    have hz : z.1 = i := (disjointUnion_reflTransGen_fst H hxz).symm.trans hu
    refine (ih hz).tail ?_
    rcases hadj with ⟨e, he, hze, hwe⟩
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    rcases mem_disjointUnion_edges_iff.mp he₀ with ⟨k, f, hf, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hze) with ⟨a, ha, hza⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hwe) with ⟨b, hb, hwb⟩
    have hza0 : (⟨k, a⟩ : Σ m, V m) = z := hza
    have hwb0 : (⟨k, b⟩ : Σ m, V m) = w := hwb
    have hki : k = i := (congrArg (Sigma.fst : (Σ m, V m) → ι) hza0).trans hz
    subst hki
    have hza' : a = hz ▸ z.2 := sigma_mk_injective (by
      calc (⟨k, a⟩ : Σ j, V j) = z := hza0
        _ = ⟨k, hz ▸ z.2⟩ := Sigma.ext hz (by cases hz; rfl))
    have hwb' : b = hv ▸ w.2 := sigma_mk_injective (by
      calc (⟨k, b⟩ : Σ j, V j) = w := hwb0
        _ = ⟨k, hv ▸ w.2⟩ := Sigma.ext hv (by cases hv; rfl))
    exact ⟨(f : Set (V k)), coe_mem_toHypergraph_edgeSet.mpr hf,
      Finset.mem_coe.mpr (hza' ▸ ha), Finset.mem_coe.mpr (hwb' ▸ hb)⟩

private lemma disjointUnion_vertReachable_fst_eq {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i))
    {i j : ι} {x : V i} {y : V j}
    (h : (disjointUnion H).toHypergraph.VertReachable ⟨i, x⟩ ⟨j, y⟩) : i = j :=
  disjointUnion_reflTransGen_fst H h.2.2

private lemma disjointUnion_vertReachable_self_iff {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i))
    {i : ι} {x y : V i} :
    (disjointUnion H).toHypergraph.VertReachable ⟨i, x⟩ ⟨i, y⟩ ↔
      (H i).toHypergraph.VertReachable x y := by
  constructor
  · rintro ⟨-, -, hrel⟩
    exact ⟨by simp, by simp, disjointUnion_reflTransGen_lift H i hrel rfl rfl⟩
  · rintro ⟨-, -, hrel⟩
    refine ⟨by simp, by simp, ?_⟩
    induction hrel with
    | refl => exact .refl
    | @tail u v _ hadj ih =>
      rcases hadj with ⟨e, he, hue, hve⟩
      rw [toHypergraph_edgeSet] at he
      rcases he with ⟨f, hf, rfl⟩
      refine ih.tail ⟨((f.map ⟨Sigma.mk i, sigma_mk_injective⟩ : Finset (Σ k, V k)) :
        Set (Σ k, V k)), coe_mem_toHypergraph_edgeSet.mpr ?_, ?_, ?_⟩
      · exact mem_disjointUnion_edges_iff.mpr ⟨i, f, hf, rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hue))
      · exact Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hve))

private lemma disjointUnion_componentOf_eq {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] (H : ∀ i, UniformHypergraph r (V i))
    (i : ι) (x : V i) :
    (disjointUnion H).toHypergraph.componentOf ⟨i, x⟩ =
      Sigma.mk i '' (H i).toHypergraph.componentOf x := by
  ext ⟨j, y⟩
  rw [Hypergraph.mem_componentOf_iff, Set.mem_image]
  constructor
  · intro h
    obtain rfl : i = j := disjointUnion_vertReachable_fst_eq H h
    exact ⟨y, Hypergraph.mem_componentOf_iff.mpr
      ((disjointUnion_vertReachable_self_iff H).mp h), rfl⟩
  · rintro ⟨y', hy', hEq⟩
    cases hEq
    exact (disjointUnion_vertReachable_self_iff H).mpr
      (Hypergraph.mem_componentOf_iff.mp hy')

private lemma disjointUnion_induce_component_indepNum_eq {r : ℕ} (hr : 1 ≤ r)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*} [∀ i, DecidableEq (V i)]
    (H : ∀ i, UniformHypergraph r (V i)) (i : ι) (C : Set (V i)) :
    ((disjointUnion H).toHypergraph.induce (Sigma.mk i '' C)).indepNum =
      ((H i).toHypergraph.induce C).indepNum := by
  classical
  refine induce_indepNum_eq_of_inj_image (H i).toHypergraph (disjointUnion H).toHypergraph
    (Sigma.mk i) sigma_mk_injective C (Sigma.mk i '' C) rfl
    (H i).toHypergraph_vertexSet (disjointUnion H).toHypergraph_vertexSet ?_ ?_
  · intro e he _
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨f, hf, rfl⟩
    have hmem : f.map ⟨Sigma.mk i, sigma_mk_injective⟩ ∈ (disjointUnion H).edges :=
      mem_disjointUnion_edges_iff.mpr ⟨i, f, hf, rfl⟩
    rw [← coe_mem_toHypergraph_edgeSet] at hmem
    simpa [Finset.coe_map] using hmem
  · intro e he heC
    rw [toHypergraph_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    rcases mem_disjointUnion_edges_iff.mp he₀ with ⟨j, f, hf, rfl⟩
    have hfpos : 0 < #f := by rw [(H j).edge_card f hf]; omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hfpos
    have hu₀C : (⟨j, u₀⟩ : Σ k, V k) ∈ Sigma.mk i '' C :=
      heC (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hu₀))
    rcases hu₀C with ⟨_, _, hEq⟩
    have hji : j = i := (congrArg (Sigma.fst : (Σ k, V k) → ι) hEq).symm
    subst hji
    refine ⟨(f : Set (V j)), coe_mem_toHypergraph_edgeSet.mpr hf, ?_⟩
    simp [Finset.coe_map]

/-- When `1 ≤ r`, `indepSeq` is additive over finite disjoint unions `disjointUnion H`. -/
theorem indepSeq_disjointUnion {r : ℕ} (hr : 1 ≤ r) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)] [∀ i, Finite (V i)]
    (H : ∀ i, UniformHypergraph r (V i)) :
    indepSeq (disjointUnion H) = ∑ i : ι, indepSeq (H i) := by
  classical
  let K : Finset (Set (Σ k, V k)) :=
    ((disjointUnion H).toHypergraph.finite_components (Set.toFinite _)).toFinset
  let Ki : ∀ i : ι, Finset (Set (V i)) := fun i ↦
    ((H i).toHypergraph.finite_components (Set.toFinite _)).toFinset
  let f : (i : ι) → Set (V i) → Set (Σ k, V k) := fun i C ↦ Sigma.mk i '' C
  let Fset : ι → Finset (Set (Σ k, V k)) := fun i ↦
    (Ki i).map ⟨f i, Set.image_injective.mpr sigma_mk_injective⟩
  have hK : K = Finset.univ.biUnion Fset := by
    ext D
    simp only [K, Ki, Fset, Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_map, Function.Embedding.coeFn_mk, f, Hypergraph.mem_components_iff,
      toHypergraph_vertexSet, Set.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact ⟨i, (H i).toHypergraph.componentOf x, ⟨x, rfl⟩,
        (disjointUnion_componentOf_eq H i x).symm⟩
    · rintro ⟨i, C, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨i, x⟩, disjointUnion_componentOf_eq H i x⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι) Fset := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro D hDi hDj
    rcases Finset.mem_map.mp hDi with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_map.mp hDj with ⟨C₂, _, hEq⟩
    have hC₁_mem : C₁ ∈ (H i).toHypergraph.components :=
      ((H i).toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp hC₁
    obtain ⟨x, hx⟩ := (H i).toHypergraph.nonempty_of_mem_components hC₁_mem
    have hEq' : f j C₂ = f i C₁ := hEq
    have hmem : (⟨i, x⟩ : Σ k, V k) ∈ f j C₂ := by
      rw [hEq']
      exact Set.mem_image_of_mem (Sigma.mk i) hx
    rcases hmem with ⟨_, _, hmk⟩
    exact hij (congrArg Sigma.fst hmk).symm
  let g : Set (Σ k, V k) → ℕ := fun D ↦ ((disjointUnion H).toHypergraph.induce D).indepNum
  have hmap_sum : K.val.map g = ∑ i : ι, (Fset i).val.map g := by
    rw [hK, ← Finset.disjiUnion_eq_biUnion _ _ (fun i hi j hj hij ↦ hdisj hi hj hij)]
    have hbind : ∀ s : Finset ι,
        (hs : Set.PairwiseDisjoint (s : Set ι) Fset) →
          (s.disjiUnion Fset hs).val.map g = ∑ i ∈ s, (Fset i).val.map g := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | @cons a s has ih =>
        rw [Finset.disjiUnion_cons, Finset.disjUnion_val, Multiset.map_add,
          Finset.sum_cons]
        exact congrArg (Multiset.map g (Fset a).val + ·) (ih _)
    exact hbind Finset.univ (fun i hi j hj hij ↦ hdisj hi hj hij)
  rw [indepSeq_def]
  change K.val.map g = ∑ i : ι, indepSeq (H i)
  rw [hmap_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [indepSeq_def]
  change ((Ki i).map ⟨f i, Set.image_injective.mpr sigma_mk_injective⟩).val.map g =
    (Ki i).val.map fun C ↦ ((H i).toHypergraph.induce C).indepNum
  rw [Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun C _ ↦ disjointUnion_induce_component_indepNum_eq hr H i C

/-- The **disjoint union** of a family of hypergraphs `H i : UniformHypergraph r (Fin (n i))`
pushed forward along `finSigmaFinEquiv` to `Fin (∑ i, n i)`. -/
def disjointUnionFin {r m : ℕ} {n : Fin m → ℕ}
    (H : ∀ i : Fin m, UniformHypergraph r (Fin (n i))) :
    UniformHypergraph r (Fin (∑ i : Fin m, n i)) :=
  (disjointUnion H).mapEquiv finSigmaFinEquiv

/-- Definitional unfolding of `Papers.arxiv_2207_10052.disjointUnionFin`. -/
lemma disjointUnionFin_def {r m : ℕ} {n : Fin m → ℕ}
    (H : ∀ i : Fin m, UniformHypergraph r (Fin (n i))) :
    disjointUnionFin H = (disjointUnion H).mapEquiv finSigmaFinEquiv := by rfl

/-- When `1 ≤ r`, `#(disjointUnionFin H).edges = ∑ i, #(H i).edges`. -/
theorem card_edges_disjointUnionFin {r m : ℕ} (hr : 1 ≤ r) {n : Fin m → ℕ}
    (H : ∀ i : Fin m, UniformHypergraph r (Fin (n i))) :
    #(disjointUnionFin H).edges = ∑ i : Fin m, #(H i).edges := by
  rw [disjointUnionFin_def, card_edges_mapEquiv, card_edges_disjointUnion hr]

/-- When `1 ≤ r`, `indepSeq (disjointUnionFin H) = ∑ i, indepSeq (H i)`. -/
theorem indepSeq_disjointUnionFin {r m : ℕ} (hr : 1 ≤ r) {n : Fin m → ℕ}
    (H : ∀ i : Fin m, UniformHypergraph r (Fin (n i))) :
    indepSeq (disjointUnionFin H) = ∑ i : Fin m, indepSeq (H i) := by
  rw [disjointUnionFin_def, ← iso_indepSeq_eq ((disjointUnion H).isoMapEquiv finSigmaFinEquiv),
    indepSeq_disjointUnion hr]

/-- The **binary disjoint union** of `H₁` on `Fin n₁` and `H₂` on `Fin n₂` on `Fin (n₁ + n₂)`. -/
def disjointUnionPair {r n₁ n₂ : ℕ} (H₁ : UniformHypergraph r (Fin n₁))
    (H₂ : UniformHypergraph r (Fin n₂)) : UniformHypergraph r (Fin (n₁ + n₂)) :=
  (disjointUnionFin (n := fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₂)
    (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => H₁ | ⟨1, _⟩ => H₂)).mapEquiv
      (finCongr (by simp [Fin.sum_univ_two]))

/-- Definitional unfolding of `Papers.arxiv_2207_10052.disjointUnionPair`. -/
lemma disjointUnionPair_def {r n₁ n₂ : ℕ} (H₁ : UniformHypergraph r (Fin n₁))
    (H₂ : UniformHypergraph r (Fin n₂)) :
    disjointUnionPair H₁ H₂ =
      (disjointUnionFin (n := fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₂)
        (fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => H₁ | ⟨1, _⟩ => H₂)).mapEquiv
          (finCongr (by simp [Fin.sum_univ_two])) := by rfl

/-- When `1 ≤ r`, `#(disjointUnionPair H₁ H₂).edges = #H₁.edges + #H₂.edges`. -/
theorem card_edges_disjointUnionPair {r n₁ n₂ : ℕ} (hr : 1 ≤ r)
    (H₁ : UniformHypergraph r (Fin n₁)) (H₂ : UniformHypergraph r (Fin n₂)) :
    #(disjointUnionPair H₁ H₂).edges = #H₁.edges + #H₂.edges := by
  rw [disjointUnionPair_def, card_edges_mapEquiv, card_edges_disjointUnionFin hr,
    Fin.sum_univ_two]

/-- When `1 ≤ r`, `indepSeq (disjointUnionPair H₁ H₂) = indepSeq H₁ + indepSeq H₂`. -/
theorem indepSeq_disjointUnionPair {r n₁ n₂ : ℕ} (hr : 1 ≤ r)
    (H₁ : UniformHypergraph r (Fin n₁)) (H₂ : UniformHypergraph r (Fin n₂)) :
    indepSeq (disjointUnionPair H₁ H₂) = indepSeq H₁ + indepSeq H₂ := by
  rw [disjointUnionPair_def, ← iso_indepSeq_eq ((disjointUnionFin _).isoMapEquiv _),
    indepSeq_disjointUnionFin hr, Fin.sum_univ_two]

private lemma exists_add_of_multiset_map_eq_add {α β : Type*} {f : α → β} {t : Multiset α}
    {a b : Multiset β} (h : t.map f = a + b) :
    ∃ t₁ t₂ : Multiset α, t = t₁ + t₂ ∧ t₁.map f = a ∧ t₂.map f = b := by
  induction a using Multiset.induction_on generalizing t with
  | empty =>
    exact ⟨0, t, (Multiset.zero_add t).symm, rfl, by simpa using h⟩
  | cons x a ih =>
    have hx : x ∈ t.map f := by
      rw [h, Multiset.cons_add]
      exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_map.mp hx with ⟨y, hy, rfl⟩
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.cons_add, Multiset.cons_inj_right] at h
    obtain ⟨t₁, t₂, ht', hm₁, hm₂⟩ := ih h
    exact ⟨y ::ₘ t₁, t₂, by rw [ht', Multiset.cons_add], by rw [Multiset.map_cons, hm₁], hm₂⟩

private def restrictSubtype {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (A : Finset V) : UniformHypergraph r ↥A where
  edges := (H.edges.filter (· ⊆ A)).image (Finset.subtype (· ∈ A))
  edge_card e he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_filter.mp hf with ⟨hfH, hfA⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    have hmap : (f.subtype (· ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ = f := by
      ext x; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfA hx, hx⟩⟩
    rw [hmap]
    exact H.edge_card f hfH

private lemma card_edges_restrictSubtype {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (A : Finset V) :
    #(restrictSubtype H A).edges = #(H.edges.filter (· ⊆ A)) := by
  refine card_image_of_injOn fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_
  have h1 : (f₁.subtype (· ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ = f₁ := by
    ext x; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨(mem_filter.mp hf₁).2 hx, hx⟩⟩
  have h2 : (f₂.subtype (· ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ = f₂ := by
    ext x; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨(mem_filter.mp hf₂).2 hx, hx⟩⟩
  rw [← h1, ← h2, hEq]

private lemma mem_restrictSubtype_edges_iff {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {A : Finset V} {e : Finset ↥A} :
    e ∈ (restrictSubtype H A).edges ↔ e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges := by
  constructor
  · rintro he
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_filter.mp hf with ⟨hfH, hfA⟩
    have hmap : (f.subtype (· ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ = f := by
      ext x; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfA hx, hx⟩⟩
    rwa [hmap]
  · intro he
    have hsub : e.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ A := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact a.2
    refine mem_image.mpr ⟨e.map ⟨Subtype.val, Subtype.val_injective⟩,
      mem_filter.mpr ⟨he, hsub⟩, ?_⟩
    ext a
    simp

private lemma restrictSubtype_indepSeq_of_biUnion_components {r : ℕ}
    {V : Type*} [Finite V] [DecidableEq V] (H : UniformHypergraph r V)
    {K₀ : Finset (Set V)}
    (hK₀ : K₀ ⊆ (H.toHypergraph.finite_components (Set.toFinite _)).toFinset) :
    let A : Finset V := K₀.biUnion fun C ↦ (Set.toFinite C).toFinset
    indepSeq (restrictSubtype H A) = K₀.val.map fun C ↦ (H.toHypergraph.induce C).indepNum := by
  classical
  intro A
  have hA_mem : ∀ {x : V}, x ∈ A ↔ ∃ C ∈ K₀, x ∈ C := by
    intro x
    simp [A]
  have hcomp_sub : ∀ C ∈ K₀, C ⊆ (A : Set V) := by
    intro C hC x hx
    exact Finset.mem_coe.mpr (hA_mem.mpr ⟨C, hC, hx⟩)
  have hcompOf_mem_of_mem : ∀ x : ↥A, H.toHypergraph.componentOf x.1 ∈ K₀ := by
    intro x
    rcases hA_mem.mp x.2 with ⟨C, hCK₀, hxC⟩
    have hCcomp : C ∈ H.toHypergraph.components :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp (hK₀ hCK₀)
    rwa [H.toHypergraph.componentOf_eq_of_mem_components hCcomp hxC]
  have hreach_iff : ∀ x y : ↥A,
      (restrictSubtype H A).toHypergraph.VertReachable x y ↔
        H.toHypergraph.VertReachable x.1 y.1 := by
    intro x y
    constructor
    · rintro ⟨-, -, hrel⟩
      refine ⟨by simp, by simp, ?_⟩
      induction hrel with
      | refl => exact .refl
      | @tail z w _ hadj ih =>
        rcases hadj with ⟨e, he, hze, hwe⟩
        rw [toHypergraph_edgeSet] at he
        rcases he with ⟨e₀, he₀, rfl⟩
        exact ih.tail ⟨((e₀.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V),
          coe_mem_toHypergraph_edgeSet.mpr (mem_restrictSubtype_edges_iff.mp he₀),
          Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hze)),
          Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_coe.mp hwe))⟩
    · rintro ⟨-, -, hrel⟩
      refine ⟨by simp, by simp, ?_⟩
      have hsub_all : ∀ {z : V},
          Relation.ReflTransGen H.toHypergraph.Adj x.1 z → z ∈ A := by
        intro z hxz
        have hcomp_z : z ∈ H.toHypergraph.componentOf x.1 :=
          Hypergraph.mem_componentOf_iff.mpr ⟨by simp, by simp, hxz⟩
        exact Finset.mem_coe.mp (hcomp_sub _ (hcompOf_mem_of_mem x) hcomp_z)
      have hrel_lift : ∀ {z : V} (hxz : Relation.ReflTransGen H.toHypergraph.Adj x.1 z),
          Relation.ReflTransGen (restrictSubtype H A).toHypergraph.Adj
            x ⟨z, hsub_all hxz⟩ := by
        intro z hxz
        induction hxz with
        | refl => exact .refl
        | @tail w u hxw hadj ih =>
          refine ih.tail ?_
          rcases hadj with ⟨e, he, hwe, hue⟩
          rw [toHypergraph_edgeSet] at he
          rcases he with ⟨e₀, he₀, rfl⟩
          have he₀A : e₀ ⊆ A := fun v hv ↦
            hsub_all (hxw.trans (.single ⟨(e₀ : Set V), coe_mem_toHypergraph_edgeSet.mpr he₀,
              Finset.mem_coe.mp hwe, Finset.mem_coe.mp hv⟩))
          refine ⟨((e₀.subtype (· ∈ A) : Finset ↥A) : Set ↥A),
            coe_mem_toHypergraph_edgeSet.mpr ?_, ?_, ?_⟩
          · rw [mem_restrictSubtype_edges_iff]
            have hmap : (e₀.subtype (· ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ = e₀ := by
              ext v; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk,
                Subtype.exists, exists_and_right, exists_eq_right]
              exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨he₀A hv, hv⟩⟩
            rwa [hmap]
          · exact Finset.mem_coe.mpr (mem_subtype.mpr (Finset.mem_coe.mp hwe))
          · exact Finset.mem_coe.mpr (mem_subtype.mpr (Finset.mem_coe.mp hue))
      exact hrel_lift hrel
  let φC : Set V → Set ↥A := fun C ↦ Subtype.val ⁻¹' C
  have hφC_inj : Set.InjOn φC (K₀ : Set (Set V)) := by
    intro C₁ hC₁ C₂ hC₂ hEq
    ext v
    constructor
    · intro hvC₁
      have hvA : v ∈ A := Finset.mem_coe.mp (hcomp_sub C₁ hC₁ hvC₁)
      exact show (⟨v, hvA⟩ : ↥A) ∈ φC C₂ from hEq ▸ (show (⟨v, hvA⟩ : ↥A) ∈ φC C₁ from hvC₁)
    · intro hvC₂
      have hvA : v ∈ A := Finset.mem_coe.mp (hcomp_sub C₂ hC₂ hvC₂)
      exact show (⟨v, hvA⟩ : ↥A) ∈ φC C₁ from hEq.symm ▸ (show (⟨v, hvA⟩ : ↥A) ∈ φC C₂ from hvC₂)
  have hcomp_eq : ∀ x : ↥A,
      (restrictSubtype H A).toHypergraph.componentOf x = φC (H.toHypergraph.componentOf x.1) := by
    intro x
    ext y
    rw [Hypergraph.mem_componentOf_iff, hreach_iff x y, Set.mem_preimage,
      Hypergraph.mem_componentOf_iff]
  let KA := ((restrictSubtype H A).toHypergraph.finite_components (Set.toFinite _)).toFinset
  have hKA_eq : KA = K₀.image φC := by
    ext D
    simp only [KA, Set.Finite.mem_toFinset, Hypergraph.mem_components_iff, toHypergraph_vertexSet,
      Set.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨H.toHypergraph.componentOf x.1, hcompOf_mem_of_mem x, (hcomp_eq x).symm⟩
    · rintro ⟨C, hCK₀, rfl⟩
      have hCcomp : C ∈ H.toHypergraph.components :=
        (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp (hK₀ hCK₀)
      obtain ⟨v, hvC⟩ := H.toHypergraph.nonempty_of_mem_components hCcomp
      have hvA : v ∈ A := Finset.mem_coe.mp (hcomp_sub C hCK₀ hvC)
      refine ⟨⟨v, hvA⟩, ?_⟩
      rw [hcomp_eq ⟨v, hvA⟩, H.toHypergraph.componentOf_eq_of_mem_components hCcomp hvC]
  have hindep_eq : ∀ C ∈ K₀,
      ((restrictSubtype H A).toHypergraph.induce (φC C)).indepNum =
        (H.toHypergraph.induce C).indepNum := by
    intro C hCK₀
    have hCA : C ⊆ (A : Set V) := hcomp_sub C hCK₀
    have hCimg : Subtype.val '' φC C = C := by
      ext v
      simp only [φC, Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨Finset.mem_coe.mp (hCA hv), hv⟩⟩
    refine (induce_indepNum_eq_of_inj_image (restrictSubtype H A).toHypergraph H.toHypergraph
      Subtype.val Subtype.val_injective (φC C) C hCimg
      (restrictSubtype H A).toHypergraph_vertexSet H.toHypergraph_vertexSet ?_ ?_).symm
    · intro e he _
      rw [toHypergraph_edgeSet] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      have hmem : e₀.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ H.edges :=
        mem_restrictSubtype_edges_iff.mp he₀
      rw [← coe_mem_toHypergraph_edgeSet] at hmem
      simpa [Finset.coe_map] using hmem
    · intro e he heC
      rw [toHypergraph_edgeSet] at he
      rcases he with ⟨e₀, he₀, rfl⟩
      have he₀A : e₀ ⊆ A := fun v hv ↦ Finset.mem_coe.mp (hCA (heC hv))
      have he₀_sub : e₀.subtype (· ∈ A) ∈ (restrictSubtype H A).edges := by
        rw [mem_restrictSubtype_edges_iff]
        have hmap : (e₀.subtype (· ∈ A)).map ⟨Subtype.val, Subtype.val_injective⟩ = e₀ := by
          ext v; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coeFn_mk,
            Subtype.exists, exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨he₀A hv, hv⟩⟩
        rwa [hmap]
      refine ⟨(e₀.subtype (· ∈ A) : Finset ↥A), coe_mem_toHypergraph_edgeSet.mpr he₀_sub, ?_⟩
      ext v
      simp only [Set.mem_image, Finset.mem_coe, mem_subtype, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨he₀A hv, hv⟩⟩
  rw [indepSeq_def]
  change KA.val.map (fun D ↦ ((restrictSubtype H A).toHypergraph.induce D).indepNum) =
    K₀.val.map (fun C ↦ (H.toHypergraph.induce C).indepNum)
  rw [hKA_eq, Finset.image_val_of_injOn hφC_inj, Multiset.map_map]
  exact Multiset.map_congr rfl fun C hC ↦ hindep_eq C (Finset.mem_val.mp hC)

/-- When `1 ≤ r`, if `indepSeq H = S₁ + S₂`, then `H` splits as a disjoint union of hypergraphs
with independence sequences `S₁` and `S₂` summing to `#H.edges` hyperedges. -/
theorem exists_split_of_indepSeq_add {r n : ℕ} (hr : 1 ≤ r) {H : UniformHypergraph r (Fin n)}
    {S₁ S₂ : Multiset ℕ} (hS : indepSeq H = S₁ + S₂) :
    ∃ (n₁ n₂ : ℕ) (_ : n₁ + n₂ = n)
      (H₁ : UniformHypergraph r (Fin n₁)) (H₂ : UniformHypergraph r (Fin n₂)),
      indepSeq H₁ = S₁ ∧ indepSeq H₂ = S₂ ∧ #H.edges = #H₁.edges + #H₂.edges := by
  classical
  let K := (H.toHypergraph.finite_components (Set.toFinite _)).toFinset
  rw [indepSeq_def] at hS
  obtain ⟨t₁, t₂, ht, hm₁, hm₂⟩ := exists_add_of_multiset_map_eq_add hS
  have ht₁_nd : t₁.Nodup :=
    Multiset.nodup_of_le (Multiset.le_iff_exists_add.mpr ⟨t₂, ht⟩) K.nodup
  have ht₂_nd : t₂.Nodup :=
    Multiset.nodup_of_le (Multiset.le_iff_exists_add.mpr ⟨t₁, add_comm t₁ t₂ ▸ ht⟩) K.nodup
  let K₁ : Finset (Set (Fin n)) := ⟨t₁, ht₁_nd⟩
  let K₂ : Finset (Set (Fin n)) := ⟨t₂, ht₂_nd⟩
  have hK₁_sub : K₁ ⊆ K := fun C hC ↦ by
    rw [Finset.mem_def, ht]
    exact Multiset.mem_add.mpr (Or.inl hC)
  have hK₂_sub : K₂ ⊆ K := fun C hC ↦ by
    rw [Finset.mem_def, ht]
    exact Multiset.mem_add.mpr (Or.inr hC)
  have hK_disj : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    have h2 : C ::ₘ C ::ₘ 0 ≤ K.val := by
      have h1 : C ::ₘ 0 ≤ t₁ := Multiset.singleton_le.mpr hC₁
      have h2' : C ::ₘ 0 ≤ t₂ := Multiset.singleton_le.mpr hC₂
      rw [ht]
      simpa [Multiset.singleton_add] using add_le_add h1 h2'
    exact (Multiset.nodup_iff_le.mp K.nodup) C h2
  have hK_union : K₁ ∪ K₂ = K := by
    ext C
    rw [Finset.mem_union]
    change C ∈ t₁ ∨ C ∈ t₂ ↔ C ∈ K.val
    rw [← Multiset.mem_add, ← ht]
  let A : Finset (Fin n) := K₁.biUnion fun C ↦ (Set.toFinite C).toFinset
  let B : Finset (Fin n) := K₂.biUnion fun C ↦ (Set.toFinite C).toFinset
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases mem_biUnion.mp hvA with ⟨C₁, hC₁, hv₁⟩
    rcases mem_biUnion.mp hvB with ⟨C₂, hC₂, hv₂⟩
    have h₁ : C₁ ∈ H.toHypergraph.components :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp (hK₁_sub hC₁)
    have h₂ : C₂ ∈ H.toHypergraph.components :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mp (hK₂_sub hC₂)
    have hEq : C₁ = C₂ :=
      (H.toHypergraph.componentOf_eq_of_mem_components h₁
        ((Set.toFinite C₁).mem_toFinset.mp hv₁)).symm.trans
        (H.toHypergraph.componentOf_eq_of_mem_components h₂
          ((Set.toFinite C₂).mem_toFinset.mp hv₂))
    exact Finset.disjoint_left.mp hK_disj hC₁ (hEq ▸ hC₂)
  have hAB_union : A ∪ B = Finset.univ := by
    ext v
    simp only [mem_union, mem_univ, iff_true, A, B, mem_biUnion, Set.Finite.mem_toFinset]
    have hcomp : H.toHypergraph.componentOf v ∈ K :=
      (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mpr
        (H.toHypergraph.componentOf_mem_components (by simp))
    rcases mem_union.mp (hK_union.symm ▸ hcomp) with h1 | h2
    · exact Or.inl ⟨H.toHypergraph.componentOf v, h1, H.toHypergraph.mem_componentOf_self (by simp)⟩
    · exact Or.inr ⟨H.toHypergraph.componentOf v, h2, H.toHypergraph.mem_componentOf_self (by simp)⟩
  have hpart : #A + #B = n := by
    rw [← card_union_of_disjoint hAB_disj, hAB_union, card_univ, Fintype.card_fin]
  have hedge_split : ∀ e ∈ H.edges, (e ⊆ A ∧ ¬ e ⊆ B) ∨ (e ⊆ B ∧ ¬ e ⊆ A) := by
    intro e he
    have hepos : 0 < #e := by rw [H.edge_card e he]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hepos
    let C := H.toHypergraph.componentOf v
    have hCK : C ∈ K := (H.toHypergraph.finite_components (Set.toFinite _)).mem_toFinset.mpr
      (H.toHypergraph.componentOf_mem_components (by simp))
    have heC : (e : Set (Fin n)) ⊆ C :=
      H.toHypergraph.subset_componentOf_of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr he)
        (Finset.mem_coe.mpr hv)
    rcases mem_union.mp (hK_union.symm ▸ hCK) with h1 | h2
    · left
      have heA : e ⊆ A := fun w hw ↦
        mem_biUnion.mpr ⟨C, h1, (Set.toFinite C).mem_toFinset.mpr (heC (Finset.mem_coe.mpr hw))⟩
      refine ⟨heA, fun heB ↦ Finset.disjoint_left.mp hAB_disj (heA hv) (heB hv)⟩
    · right
      have heB : e ⊆ B := fun w hw ↦
        mem_biUnion.mpr ⟨C, h2, (Set.toFinite C).mem_toFinset.mpr (heC (Finset.mem_coe.mpr hw))⟩
      refine ⟨heB, fun heA ↦ Finset.disjoint_left.mp hAB_disj (heA hv) (heB hv)⟩
  have hfilter_disj : Disjoint (H.edges.filter (· ⊆ A)) (H.edges.filter (· ⊆ B)) := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases hedge_split e (mem_filter.mp heA).1 with ⟨_, hno⟩ | ⟨_, hno⟩
    · exact hno (mem_filter.mp heB).2
    · exact hno (mem_filter.mp heA).2
  have hfilter_union : H.edges.filter (· ⊆ A) ∪ H.edges.filter (· ⊆ B) = H.edges := by
    ext e
    simp only [mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun he ↦ ?_⟩
    rcases hedge_split e he with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact Or.inl ⟨he, hA⟩
    · exact Or.inr ⟨he, hB⟩
  let φA : ↥A ≃ Fin #A := (Fintype.equivFin ↥A).trans (finCongr (Fintype.card_coe A))
  let φB : ↥B ≃ Fin #B := (Fintype.equivFin ↥B).trans (finCongr (Fintype.card_coe B))
  let H₁ : UniformHypergraph r (Fin #A) := (restrictSubtype H A).mapEquiv φA
  let H₂ : UniformHypergraph r (Fin #B) := (restrictSubtype H B).mapEquiv φB
  refine ⟨#A, #B, hpart, H₁, H₂, ?_, ?_, ?_⟩
  · rw [← iso_indepSeq_eq ((restrictSubtype H A).isoMapEquiv φA),
      restrictSubtype_indepSeq_of_biUnion_components H hK₁_sub]
    exact hm₁
  · rw [← iso_indepSeq_eq ((restrictSubtype H B).isoMapEquiv φB),
      restrictSubtype_indepSeq_of_biUnion_components H hK₂_sub]
    exact hm₂
  · rw [← hfilter_union, card_union_of_disjoint hfilter_disj,
      ← card_edges_restrictSubtype H A, ← card_edges_restrictSubtype H B,
      card_edges_mapEquiv, card_edges_mapEquiv]

/-- When `1 ≤ r`, any hypergraph on `Fin n` with `indepSeq H = ∑ i : Fin m, {s i}` decomposes
into `m` hypergraphs on `Fin (n_ i)` with `∑ i, n_ i = n`, `indepSeq (H_ i) = {s i}`, and
`#H.edges = ∑ i, #(H_ i).edges`. -/
theorem exists_family_of_indepSeq_eq_sum {r m n : ℕ} (hr : 1 ≤ r)
    {H : UniformHypergraph r (Fin n)} {s : Fin m → ℕ}
    (hS : indepSeq H = ∑ i : Fin m, {s i}) :
    ∃ (n_ : Fin m → ℕ) (H_ : ∀ i : Fin m, UniformHypergraph r (Fin (n_ i))),
      (∑ i : Fin m, n_ i = n) ∧ (∀ i : Fin m, indepSeq (H_ i) = {s i}) ∧
        #H.edges = ∑ i : Fin m, #(H_ i).edges := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by
      by_contra hne
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
      have hpos : 1 ≤ componentCount H := one_le_componentCount H
      rw [← card_indepSeq, hS] at hpos
      simp at hpos
    subst hn0
    have hE0 : #H.edges = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      have her : #e = r := H.edge_card e he
      have hle : #e ≤ Fintype.card (Fin 0) := Finset.card_le_univ e
      rw [Fintype.card_fin] at hle
      omega
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i, by simp [hE0]⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ] at hS
    obtain ⟨n₁, n₂, hsum, H₁, H₂, hS₁, hS₂, hE⟩ := exists_split_of_indepSeq_add hr hS
    obtain ⟨n', H', hsum', hS', hE'⟩ := ih hS₂
    let n'' : Fin (m + 1) → ℕ := fun i ↦ Fin.cases n₁ n' i
    let H'' : ∀ i : Fin (m + 1), UniformHypergraph r (Fin (n'' i)) :=
      fun i ↦ Fin.cases (motive := fun j ↦ UniformHypergraph r (Fin (n'' j))) H₁ H' i
    refine ⟨n'', H'', ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp [n'', hsum', hsum]
    · intro i
      cases i using Fin.cases with
      | zero => exact hS₁
      | succ j => exact hS' j
    · rw [Fin.sum_univ_succ, hE, hE']
      rfl

end IndepSequence

/-! ### Admissible Multisets and Realizability -/

section Realizability

/-- A multiset `S : Multiset ℕ` is **`r`-admissible** if every entry equals `1` or is at least
`r - 1`, and at least one entry is at least `r - 1`. -/
def IsAdmissibleSeq (r : ℕ) (S : Multiset ℕ) : Prop :=
  (∀ s ∈ S, s = 1 ∨ r - 1 ≤ s) ∧ ∃ s ∈ S, r - 1 ≤ s

/-- Definitional unfolding of `Papers.arxiv_2207_10052.IsAdmissibleSeq`. -/
lemma isAdmissibleSeq_def (r : ℕ) (S : Multiset ℕ) :
    IsAdmissibleSeq r S = ((∀ s ∈ S, s = 1 ∨ r - 1 ≤ s) ∧ ∃ s ∈ S, r - 1 ≤ s) := by rfl

/-- Characterization of `IsAdmissibleSeq r S`. -/
@[simp, grind =]
theorem isAdmissibleSeq_iff {r : ℕ} {S : Multiset ℕ} :
    IsAdmissibleSeq r S ↔ (∀ s ∈ S, s = 1 ∨ r - 1 ≤ s) ∧ ∃ s ∈ S, r - 1 ≤ s := by rfl

/-- Every `r`-admissible multiset is nonempty. -/
theorem IsAdmissibleSeq.ne_zero {r : ℕ} {S : Multiset ℕ} (hS : IsAdmissibleSeq r S) : S ≠ 0 := by
  rcases hS.2 with ⟨_, hs, _⟩
  intro h0
  rw [h0] at hs
  exact Multiset.notMem_zero _ hs

/-- Concatenating a multiset whose entries lie in `{1} ∪ [r - 1, ∞)` preserves `IsAdmissibleSeq`. -/
theorem IsAdmissibleSeq.add {r : ℕ} {S₁ S : Multiset ℕ} (hS₁ : IsAdmissibleSeq r S₁)
    (hS : ∀ s ∈ S, s = 1 ∨ r - 1 ≤ s) : IsAdmissibleSeq r (S₁ + S) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rcases Multiset.mem_add.mp hs with h1 | h2
    · exact hS₁.1 s h1
    · exact hS s h2
  · rcases hS₁.2 with ⟨s, hs, hle⟩
    exact ⟨s, Multiset.mem_add.mpr (Or.inl hs), hle⟩

/-- Appending `c` copies of `1` preserves `IsAdmissibleSeq`. -/
theorem IsAdmissibleSeq.add_replicate_one {r : ℕ} {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) (c : ℕ) :
    IsAdmissibleSeq r (S + Multiset.replicate c 1) :=
  hS.add fun _ hs ↦ Or.inl (Multiset.eq_of_mem_replicate hs)

private lemma isConnected_complete_of_le {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    IsConnected (complete r (Fin n)) := by
  rw [isConnected_def, Hypergraph.isConnected_def]
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ (complete r (Fin n)).toHypergraph.vertexSet := by simp
  refine ⟨⟨⟨0, by omega⟩, h0⟩, fun u _ v _ ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Hypergraph.VertReachable.refl (by simp)
  · have hsub : r - 2 ≤ #(Finset.univ \ ({u, v} : Finset (Fin n))) := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair huv]
      omega
    obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq hsub
    have hu_not : u ∉ e₀ := fun hu ↦ (mem_sdiff.mp (he₀_sub hu)).2 (by simp)
    have hv_not : v ∉ e₀ := fun hv ↦ (mem_sdiff.mp (he₀_sub hv)).2 (by simp)
    let e : Finset (Fin n) := insert u (insert v e₀)
    have he_card : #e = r := by
      rw [card_insert_of_notMem (by simp [huv, hu_not]), card_insert_of_notMem hv_not, he₀_card]
      omega
    exact Hypergraph.VertReachable.of_mem_edgeSet
      (coe_mem_toHypergraph_edgeSet.mpr (mem_edges_complete.mpr he_card))
      (Finset.mem_coe.mpr (by simp [e])) (Finset.mem_coe.mpr (by simp [e]))

/-- For `r ≥ 2`, `s ≥ r - 1`, and `n ≥ max r (s + 1)`, there exists a connected `r`-uniform
hypergraph on `Fin n` with independence number `s`. -/
theorem exists_isConnected_indepNum_eq {r s n : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hn : max r (s + 1) ≤ n) :
    ∃ H : UniformHypergraph r (Fin n), IsConnected H ∧ H.indepNum = s := by
  rcases eq_or_lt_of_le hs with rfl | hgt
  · refine ⟨complete r (Fin n), isConnected_complete_of_le hr (le_trans (le_max_left _ _) hn), ?_⟩
    rw [indepNum_complete (by omega), Fintype.card_fin]
    exact min_eq_right (by omega)
  · have hrs : r ≤ s := by omega
    have hsn : s + 1 ≤ n := le_trans (le_max_right _ _) hn
    let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < s
    have hIcard : #I = s := by
      have hbij : I = (Finset.range s).attach.image
          fun x ↦ ⟨x.1, by have := mem_range.mp x.2; omega⟩ := by
        ext i
        simp only [I, mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists,
          mem_range, Fin.ext_iff]
        exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨k, hk, hki⟩ ↦ hki ▸ hk⟩
      rw [hbij, card_image_of_injective _ (fun x y h ↦ Subtype.ext (Fin.ext_iff.mp h)),
        card_attach, card_range]
    let H : UniformHypergraph r (Fin n) :=
      { edges := (Finset.univ : Finset (Fin n)).powersetCard r |>.filter fun e ↦ ¬ e ⊆ I
        edge_card := fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }
    have hmem_H : ∀ {e : Finset (Fin n)}, e ∈ H.edges ↔ #e = r ∧ ¬ e ⊆ I := fun {e} ↦ by
      simp [H, mem_powersetCard]
    have hconn : IsConnected H := by
      let v₀ : Fin n := ⟨s, by omega⟩
      have hv₀_not : v₀ ∉ I := by simp [I, v₀]
      rw [isConnected_def, Hypergraph.isConnected_def]
      refine ⟨⟨v₀, by simp⟩, fun u _ v _ ↦ ?_⟩
      have hreach_v₀ : ∀ w : Fin n, H.toHypergraph.VertReachable w v₀ := by
        intro w
        by_cases hwv : w = v₀
        · subst hwv; exact Hypergraph.VertReachable.refl (by simp)
        · have hsub : r - 2 ≤ #(Finset.univ \ ({w, v₀} : Finset (Fin n))) := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hwv]
            omega
          obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq hsub
          have hw_not : w ∉ e₀ := fun hw ↦ (mem_sdiff.mp (he₀_sub hw)).2 (by simp)
          have hv₀_not_e : v₀ ∉ e₀ := fun hv ↦ (mem_sdiff.mp (he₀_sub hv)).2 (by simp)
          let e : Finset (Fin n) := insert w (insert v₀ e₀)
          have he_card : #e = r := by
            rw [card_insert_of_notMem (by simp [hwv, hw_not]), card_insert_of_notMem hv₀_not_e,
              he₀_card]
            omega
          have he_notI : ¬ e ⊆ I := fun heI ↦ hv₀_not (heI (by simp [e]))
          exact Hypergraph.VertReachable.of_mem_edgeSet
            (coe_mem_toHypergraph_edgeSet.mpr (hmem_H.mpr ⟨he_card, he_notI⟩))
            (Finset.mem_coe.mpr (by simp [e])) (Finset.mem_coe.mpr (by simp [e]))
      exact (hreach_v₀ u).trans (hreach_v₀ v).symm
    have hindep : H.indepNum = s := by
      refine le_antisymm ?_ ?_
      · rw [indepNum_def]
        refine Finset.sup_le fun J hJ ↦ ?_
        have hJind : H.IsStrongIndep J := (mem_filter.mp hJ).2
        by_contra hgtJ
        have hJs : s + 1 ≤ #J := by omega
        have hnotJ : ¬ J ⊆ I := fun hJI ↦ by
          have := card_le_card hJI
          rw [hIcard] at this
          omega
        obtain ⟨x, hxJ, hxnotI⟩ := not_subset.mp hnotJ
        have hsub : r - 1 ≤ #(J.erase x) := by
          rw [card_erase_of_mem hxJ]
          omega
        obtain ⟨e₀, he₀_sub, he₀_card⟩ := Finset.exists_subset_card_eq hsub
        have hx_not : x ∉ e₀ := fun hx ↦ (mem_erase.mp (he₀_sub hx)).1 rfl
        let e : Finset (Fin n) := insert x e₀
        have he_card : #e = r := by rw [card_insert_of_notMem hx_not, he₀_card]; omega
        have he_notI : ¬ e ⊆ I := fun heI ↦ hxnotI (heI (mem_insert_self x e₀))
        have he_subJ : e ⊆ J := insert_subset hxJ (he₀_sub.trans (erase_subset x J))
        exact isStrongIndep_iff.mp hJind e (hmem_H.mpr ⟨he_card, he_notI⟩) he_subJ
      · have hIind : H.IsStrongIndep I := by
          rw [isStrongIndep_iff]
          intro e he
          exact (hmem_H.mp he).2
        exact hIcard ▸ H.card_le_indepNum_of_isStrongIndep hIind
    exact ⟨H, hconn, hindep⟩

/-- For `r ≥ 2`, `s ≥ r - 1`, and `n ≥ max r (s + 1)`, there exists
`H : UniformHypergraph r (Fin n)` with `indepSeq H = {s}`. -/
theorem exists_indepSeq_eq_singleton {r s n : ℕ} (hr : 2 ≤ r) (hs : r - 1 ≤ s)
    (hn : max r (s + 1) ≤ n) :
    ∃ H : UniformHypergraph r (Fin n), indepSeq H = {s} := by
  obtain ⟨H, hconn, hindep⟩ := exists_isConnected_indepNum_eq hr hs hn
  exact ⟨H, (indepSeq_eq_singleton_iff (by omega)).mpr ⟨hconn, hindep⟩⟩

private lemma empty_fin_one_indepSeq (r : ℕ) :
    indepSeq (empty r (Fin 1)) = {1} := by
  have hconn : IsConnected (empty r (Fin 1)) := by
    rw [isConnected_def, Hypergraph.isConnected_def]
    refine ⟨⟨0, by simp⟩, fun u _ v _ ↦ ?_⟩
    obtain rfl : u = v := Subsingleton.elim u v
    exact Hypergraph.VertReachable.refl (by simp)
  rw [indepSeq_eq_singleton_iff_toHypergraph]
  refine ⟨hconn, ?_⟩
  have htriv : (empty r (Fin 1)).toHypergraph = Hypergraph.trivialOn Set.univ := by
    ext x <;> simp [toHypergraph_edgeSet]
  rw [htriv, Hypergraph.trivialOn_indepNum (Set.toFinite _), Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma exists_indepSeq_eq_of_forall_mem {r : ℕ} (hr : 2 ≤ r) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, s = 1 ∨ r - 1 ≤ s) :
    ∃ (m : ℕ) (H : UniformHypergraph r (Fin m)), indepSeq H = S := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨0, empty r (Fin 0), ?_⟩
    rw [← Multiset.card_eq_zero, card_indepSeq]
    exact Nat.eq_zero_of_le_zero ((componentCount_le_card (empty r (Fin 0))).trans (by simp))
  | @cons a S ih =>
    have hS' : ∀ s ∈ S, s = 1 ∨ r - 1 ≤ s := fun s hs ↦ hS s (Multiset.mem_cons_of_mem hs)
    obtain ⟨m, H, hH⟩ := ih hS'
    rcases hS a (Multiset.mem_cons_self a S) with rfl | ha
    · refine ⟨1 + m, disjointUnionPair (empty r (Fin 1)) H, ?_⟩
      rw [indepSeq_disjointUnionPair (by omega), empty_fin_one_indepSeq, hH, Multiset.singleton_add]
    · obtain ⟨H₀, hH₀⟩ := exists_indepSeq_eq_singleton hr ha (le_refl (max r (a + 1)))
      refine ⟨max r (a + 1) + m, disjointUnionPair H₀ H, ?_⟩
      rw [indepSeq_disjointUnionPair (by omega), hH₀, hH, Multiset.singleton_add]

/-- For `r ≥ 2` and any `r`-admissible multiset `S`, for all sufficiently large `n` there exists an
`r`-uniform hypergraph `H` on `Fin n` with `indepSeq H = S`. -/
theorem exists_indepSeq_eq_of_isAdmissibleSeq {r : ℕ} (hr : 2 ≤ r) {S : Multiset ℕ}
    (hS : IsAdmissibleSeq r S) :
    ∀ᶠ n in atTop, ∃ H : UniformHypergraph r (Fin n), indepSeq H = S := by
  rcases hS.2 with ⟨s₀, hs₀, hs₀_le⟩
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hs₀
  have hS'_mem : ∀ s ∈ S', s = 1 ∨ r - 1 ≤ s := fun s hs ↦
    hS.1 s (hS'.symm ▸ Multiset.mem_cons_of_mem hs)
  obtain ⟨m, H', hH'⟩ := exists_indepSeq_eq_of_forall_mem hr hS'_mem
  rw [eventually_atTop]
  refine ⟨m + max r (s₀ + 1), fun n hn ↦ ?_⟩
  obtain ⟨H₀, hH₀⟩ :=
    exists_indepSeq_eq_singleton hr hs₀_le (show max r (s₀ + 1) ≤ n - m by omega)
  let H : UniformHypergraph r (Fin n) :=
    (disjointUnionPair H₀ H').mapEquiv (finCongr (by omega : n - m + m = n))
  refine ⟨H, ?_⟩
  rw [← iso_indepSeq_eq ((disjointUnionPair H₀ H').isoMapEquiv _),
    indepSeq_disjointUnionPair (by omega), hH₀, hH', Multiset.singleton_add, ← hS']

end Realizability

/-! ### Dual Turán Sequence Numbers and Densities -/

section DualTuranSeq

/-- The **independence-sequence dual Turán number** `\tilde{T}(n, r; S)`: the minimum number of
hyperedges in an `r`-uniform hypergraph on `Fin n` with `indepSeq H = S` (defaulting to `0` if no
such hypergraph exists). -/
noncomputable def dualTuranSeq (r : ℕ) (S : Multiset ℕ) (n : ℕ) : ℕ :=
  sInf {#H.edges | (H : UniformHypergraph r (Fin n)) (_ : indepSeq H = S)}

/-- Definitional unfolding of `Papers.arxiv_2207_10052.dualTuranSeq`. -/
lemma dualTuranSeq_def (r : ℕ) (S : Multiset ℕ) (n : ℕ) :
    dualTuranSeq r S n =
      sInf {#H.edges | (H : UniformHypergraph r (Fin n)) (_ : indepSeq H = S)} := by rfl

/-- Every finite `r`-uniform hypergraph `H` on `V` with `indepSeq H = S` has at least
`dualTuranSeq r S (Fintype.card V)` hyperedges. -/
theorem dualTuranSeq_le_card_edges {r : ℕ} {S : Multiset ℕ} {V : Type*} [Fintype V]
    {H : UniformHypergraph r V} (hH : indepSeq H = S) :
    dualTuranSeq r S (Fintype.card V) ≤ #H.edges := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  rw [dualTuranSeq_def, ← card_edges_mapEquiv φ H]
  exact Nat.sInf_le ⟨H.mapEquiv φ, (iso_indepSeq_eq (H.isoMapEquiv φ)).symm.trans hH, rfl⟩

/-- Whenever some `r`-uniform hypergraph on `Fin n` has independence sequence `S`, some such
hypergraph attains `dualTuranSeq r S n` hyperedges. -/
theorem exists_card_edges_eq_dualTuranSeq {r n : ℕ} {S : Multiset ℕ}
    (hex : ∃ H : UniformHypergraph r (Fin n), indepSeq H = S) :
    ∃ H : UniformHypergraph r (Fin n), indepSeq H = S ∧ #H.edges = dualTuranSeq r S n := by
  rcases hex with ⟨H₀, hH₀⟩
  rw [dualTuranSeq_def]
  have hne : {#H.edges | (H : UniformHypergraph r (Fin n)) (_ : indepSeq H = S)}.Nonempty :=
    ⟨#H₀.edges, ⟨H₀, hH₀, rfl⟩⟩
  have hmem := Nat.sInf_mem hne
  simp only [Set.mem_ofPred_eq] at hmem
  rcases hmem with ⟨H, hH, hcard⟩
  exact ⟨H, hH, hcard⟩

/-- `dualTuranSeq r S n` never exceeds `n.choose r`. -/
theorem dualTuranSeq_le_choose (r : ℕ) (S : Multiset ℕ) (n : ℕ) :
    dualTuranSeq r S n ≤ n.choose r := by
  by_cases hex : ∃ H : UniformHypergraph r (Fin n), indepSeq H = S
  · obtain ⟨H, _, hcard⟩ := exists_card_edges_eq_dualTuranSeq hex
    rw [← hcard]
    simpa [Fintype.card_fin] using H.card_edges_le
  · have hemp : {#H.edges | (H : UniformHypergraph r (Fin n)) (_ : indepSeq H = S)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨H, hH, _⟩
      exact hex ⟨H, hH⟩
    rw [dualTuranSeq_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- The **independence-sequence dual Turán density** `\tilde{t}_r(S)`: the limit of
`(dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)` as `n → ∞`. -/
noncomputable def dualTuranSeqDensity (r : ℕ) (S : Multiset ℕ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2207_10052.dualTuranSeqDensity`. -/
lemma dualTuranSeqDensity_def (r : ℕ) (S : Multiset ℕ) :
    dualTuranSeqDensity r S =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ) := by
  rfl

/-- Evaluation of `dualTuranSeqDensity r S` from convergence of the normalized edge counts. -/
theorem dualTuranSeqDensity_eq_of_tendsto {r : ℕ} {S : Multiset ℕ} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (dualTuranSeq r S n : ℝ) / (n.choose r : ℝ))
      atTop (nhds L)) :
    dualTuranSeqDensity r S = L := by
  rw [dualTuranSeqDensity_def]
  exact h.limUnder_eq

/-- For `2 ≤ r` and `r ≤ n`, `dualTuranSeq r {r - 1} n = n.choose r`. -/
theorem dualTuranSeq_singleton_sub_one {r n : ℕ} (hr : 2 ≤ r) (hn : r ≤ n) :
    dualTuranSeq r {r - 1} n = n.choose r := by
  have hmax : max r ((r - 1) + 1) ≤ n := by rw [Nat.sub_add_cancel (by omega), max_self]; exact hn
  obtain ⟨H, hHseq, hHcard⟩ := exists_card_edges_eq_dualTuranSeq (S := {r - 1})
    (exists_indepSeq_eq_singleton hr (le_refl (r - 1)) hmax)
  have hind : H.indepNum = r - 1 := by
    rw [← sum_indepSeq (by omega), hHseq, Multiset.sum_singleton]
  have hHeq : H = complete r (Fin n) := by
    ext e
    rw [mem_edges_complete]
    refine ⟨fun he ↦ H.edge_card e he, fun her ↦ ?_⟩
    by_contra henot
    have hI : H.IsStrongIndep e := by
      rw [isStrongIndep_iff]
      intro f hf hfe
      have hEq : f = e := eq_of_subset_of_card_le hfe (by rw [H.edge_card f hf, her])
      exact henot (hEq ▸ hf)
    have hle : r ≤ H.indepNum := her ▸ H.card_le_indepNum_of_isStrongIndep hI
    omega
  rw [← hHcard, hHeq, card_edges_complete, Fintype.card_fin]

/-- For `3 ≤ n`, `dualTuranSeq 3 {2} n = n.choose 3`. -/
theorem dualTuranSeq_singleton_two_of_three {n : ℕ} (hn : 3 ≤ n) :
    dualTuranSeq 3 {2} n = n.choose 3 :=
  dualTuranSeq_singleton_sub_one (by decide) hn

/-- For `2 ≤ r`, `dualTuranSeqDensity r {r - 1} = 1`. -/
theorem dualTuranSeqDensity_singleton_sub_one {r : ℕ} (hr : 2 ≤ r) :
    dualTuranSeqDensity r {r - 1} = 1 := by
  refine dualTuranSeqDensity_eq_of_tendsto ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  have hpos : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  rw [dualTuranSeq_singleton_sub_one hr hn, div_self hpos]

/-- `dualTuranSeqDensity 3 {2} = 1`. -/
theorem dualTuranSeqDensity_three_two : dualTuranSeqDensity 3 {2} = 1 :=
  dualTuranSeqDensity_singleton_sub_one (by decide)

end DualTuranSeq

end Papers.arxiv_2207_10052
