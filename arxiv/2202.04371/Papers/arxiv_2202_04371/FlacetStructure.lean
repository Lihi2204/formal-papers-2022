module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.PolytopeSplits
public import Papers.arxiv_2202_04371.CyclicFlats
public import Papers.arxiv_2202_04371.ElementarySplit
public import Papers.arxiv_2202_04371.MinorsAndWheels

import TauCeti.Analysis.Convex.Polyhedron.Boundary
import Mathlib.Tactic.TautoSet

/-!
# Flacet Characterization and Split Compatibility on Connected Matroids

This module formalizes Proposition 5 ( `(a)`, `(b)`, `(c)`) from Bérczi,
Király, Schwarcz, Yamaguchi, and Yokoi, *"Hypergraph characterization of split matroids"*
(`arXiv:2202.04371`):

- `isFlacet_iff_isProperFlat_connected`: on a finite connected matroid `M`, a subset `Z` is a
  flacet if and only if `Z` is a proper flat with `(M ↾ Z).Connected` and `(M ／ Z).Connected`.
- `isSplitFlacet_iff_two_le_ncard`, `isSplitFlacet_iff_isCyclic`: a flacet `Z` of a finite
  connected matroid `M` is a split flacet if and only if `2 ≤ Z.ncard`, equivalently
  `M.IsCyclic Z`.
- `areCompatibleSplitHyperplanes_iff_ncard_inter_le`: for distinct split flacets `F` and `G` of a
  finite connected matroid `M`, `flatHyperplane M F` and `flatHyperplane M G` are compatible with
  respect to `baseHullCube M` if and only if `(F ∩ G).ncard + M.rank ≤ M.rk F + M.rk G`.

## Main declarations

- `ncard_inter_groundFinset_eq`, `rk_pos_of_nonempty_of_connected`: ground-subtype intersection
  cardinality and positive rank of nonempty subsets on connected matroids.
- `isFlacet_iff_isProperFlat_connected`: characterization of flacets on connected matroids via
  proper flats and connected restriction and contraction.
- `isSplitFlacet_iff_two_le_ncard`, `isSplitFlacet_iff_isCyclic`: cardinality and cyclicity
  characterizations of split flacets on connected matroids.
- `coe_affineSpan_baseHullCube_inter_flatHyperplane_eq`,
  `areCompatibleSplitHyperplanes_iff_ncard_inter_le`: affine span of a split-flacet hyperplane
  slice and the rank-intersection compatibility criterion on connected matroids.

## Source correspondence

In `split.tex`:

-  : `isFlacet_iff_isProperFlat_connected`.
-  : `isSplitFlacet_iff_two_le_ncard`,
  `isSplitFlacet_iff_isCyclic`.
-  : `areCompatibleSplitHyperplanes_iff_ncard_inter_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Topology Convex Matroid

/-! ### 1. Flacets on Connected Matroids ( `(a)`) -/

section FlacetCharacterization

variable {α : Type*}

/-- Intersecting a ground-subtype subset `B₀ : Set M.E` with `groundFinset M F` preserves
cardinality under coercion to `α`. -/
lemma ncard_inter_groundFinset_eq (M : Matroid α) [M.Finite]
    (B₀ : Set M.E) (F : Set α) :
    (B₀ ∩ (groundFinset M F : Set M.E)).ncard = (((↑) '' B₀) ∩ F).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext a
  simp only [mem_image, mem_inter_iff, Finset.mem_coe, mem_groundFinset_iff, Subtype.exists]
  exact ⟨fun ⟨b, hbM, ⟨hbB, hbF⟩, hba⟩ ↦ ⟨⟨b, hbM, hbB, hba⟩, hba ▸ hbF⟩,
    fun ⟨⟨b, hbM, hbB, hba⟩, haF⟩ ↦ ⟨b, hbM, ⟨hbB, hba.symm ▸ haF⟩, hba⟩⟩

private lemma card_groundFinset_eq (M : Matroid α) [M.Finite]
    {H : Set α} (hHE : H ⊆ M.E) : (groundFinset M H).card = H.ncard := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    show ((↑) '' (groundFinset M H : Set M.E) : Set α) = H by
      ext a; simp only [mem_image, Finset.mem_coe, mem_groundFinset_iff, Subtype.exists,
        exists_and_left, exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
      exact fun ha ↦ hHE ha]

private lemma isFlat_rk_lt_of_ssubset {M : Matroid α} [RankFinite M] {X Y : Set α}
    (hX : M.IsFlat X) (hYE : Y ⊆ M.E) (hXY : X ⊂ Y) : M.rk X < M.rk Y := by
  obtain ⟨e, heY, heX⟩ := exists_of_ssubset hXY
  have hecl : e ∉ M.closure X := by rwa [hX.closure]
  have hne : M.rk (insert e X) ≠ M.rk X :=
    (mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) (hYE heY)).not.mp hecl
  have := M.rk_mono (subset_insert e X)
  have := M.rk_mono (insert_subset heY hXY.subset)
  omega

private lemma connected_not_isLoop_of_two_le_ncard {M : Matroid α} [M.Connected]
    (hcard : 2 ≤ M.E.ncard) {e : α} : ¬ M.IsLoop e := fun h ↦ by
  rw [h.eq_singleton_of_connected, ncard_singleton] at hcard; omega

private lemma connected_not_isColoop_of_two_le_ncard {M : Matroid α} [M.Connected]
    (hcard : 2 ≤ M.E.ncard) {e : α} : ¬ M.IsColoop e := fun h ↦ by
  rw [h.eq_singleton_of_connected, ncard_singleton] at hcard; omega

/-- Every nonempty subset `X ⊆ M.E` of a finite connected matroid `M` with `2 ≤ M.E.ncard` has
strictly positive rank. -/
lemma rk_pos_of_nonempty_of_connected {M : Matroid α} [M.Finite] [M.Connected]
    (hcard : 2 ≤ M.E.ncard) {X : Set α} (hXE : X ⊆ M.E) (hne : X.Nonempty) : 0 < M.rk X := by
  obtain ⟨e, heX⟩ := hne
  have hind : M.Indep {e} := (not_dep_iff (singleton_subset_iff.mpr (hXE heX))).mp
    (singleton_dep.not.mpr (connected_not_isLoop_of_two_le_ncard hcard))
  have h1 : M.rk {e} = 1 := by rw [hind.rk_eq_ncard, ncard_singleton]
  have := M.rk_mono (singleton_subset_iff.mpr heX)
  omega

private lemma rk_add_rk_compl_ne_of_connected {K : Matroid α} [K.Finite] [K.Connected]
    {X : Set α} (hXE : X ⊆ K.E) (hXne : X.Nonempty) (hXneE : X ≠ K.E) :
    K.rk X + K.rk (K.E \ X) ≠ K.rank := fun heq ↦
  (isSeparator_iff_rk_add_rk_compl_eq_rank.mpr ⟨hXE, heq⟩).eq_empty_or_eq_ground.elim
    (fun h0 ↦ hXne.ne_empty h0) hXneE

private lemma exists_isBase_ncard_inter_ne_of_connected {K : Matroid α} [K.Finite] [K.Connected]
    {X : Set α} (hXE : X ⊆ K.E) (hXne : X.Nonempty) (hXneE : X ≠ K.E) :
    ∃ B₁ B₂, K.IsBase B₁ ∧ K.IsBase B₂ ∧ (B₁ ∩ X).ncard ≠ (B₂ ∩ X).ncard := by
  have hsub := K.rank_le_rk_add_rk_compl X
  have hrk_ne := rk_add_rk_compl_ne_of_connected hXE hXne hXneE
  obtain ⟨I₁, hI₁⟩ := K.exists_isBasis X hXE
  obtain ⟨B₁, hB₁, hI₁B₁⟩ := hI₁.indep.exists_isBase_superset
  have hB₁_inter : B₁ ∩ X = I₁ := Subset.antisymm
    (fun e ⟨heB₁, heX⟩ ↦ hI₁.mem_of_insert_indep heX (hB₁.indep.subset (insert_subset heB₁ hI₁B₁)))
    (subset_inter hI₁B₁ hI₁.subset)
  obtain ⟨I₂, hI₂⟩ := K.exists_isBasis (K.E \ X) sdiff_subset
  obtain ⟨B₂, hB₂, hI₂B₂⟩ := hI₂.indep.exists_isBase_superset
  have hB₂_inter : B₂ ∩ (K.E \ X) = I₂ := Subset.antisymm
    (fun e ⟨heB₂, heC⟩ ↦ hI₂.mem_of_insert_indep heC (hB₂.indep.subset (insert_subset heB₂ hI₂B₂)))
    (subset_inter hI₂B₂ hI₂.subset)
  have hB₂_split : (B₂ ∩ X).ncard + (B₂ ∩ (K.E \ X)).ncard = B₂.ncard := by
    have hunion : (B₂ ∩ X) ∪ (B₂ ∩ (K.E \ X)) = B₂ := by
      ext e; simp only [mem_union, mem_inter_iff, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left And.left, fun he ↦ (em (e ∈ X)).elim
        (fun hx ↦ Or.inl ⟨he, hx⟩) (fun hx ↦ Or.inr ⟨he, hB₂.subset_ground he, hx⟩)⟩
    have hdj : Disjoint (B₂ ∩ X) (B₂ ∩ (K.E \ X)) := disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [mem_inter_iff, mem_sdiff] at h₁ h₂; exact h₂.2.2 h₁.2
    rw [← ncard_union_eq hdj (K.set_finite _ (inter_subset_left.trans hB₂.subset_ground))
      (K.set_finite _ (inter_subset_left.trans hB₂.subset_ground)), hunion]
  have hB₁_card : (B₁ ∩ X).ncard = K.rk X := by rw [hB₁_inter, ← hI₁.rk_eq_ncard]
  rw [hB₂_inter, ← hI₂.rk_eq_ncard, hB₂.ncard_eq_rank] at hB₂_split
  exact ⟨B₁, B₂, hB₁, hB₂, by omega⟩

private lemma flatFace_minimal_of_connected {M : Matroid α} [M.Finite] [M.Connected]
    {Z F' : Set α} (hZne : Z.Nonempty) (hZneE : Z ≠ M.E) (hZE : Z ⊆ M.E)
    (hconnZ : (M ↾ Z).Connected) (hconnC : (M ／ Z).Connected)
    (hF' : M.IsFlat F') (heq : flatFace M F' = flatFace M Z) : Z ⊆ F' := by
  have hfinE : Fintype M.E := M.ground_finite.fintype
  have _ : (M ↾ Z).Finite := ⟨M.set_finite Z hZE⟩
  have _ : (M ／ Z).Finite := ⟨M.ground_finite.sdiff⟩
  have hF'E : F' ⊆ M.E := hF'.subset_ground
  have hbase_const : ∀ J₁ J₂, (M ↾ Z).IsBase J₁ → (M ／ Z).IsBase J₂ →
      (J₁ ∩ F').ncard + (J₂ ∩ F').ncard = M.rk F' := by
    intro J₁ J₂ hJ₁ hJ₂
    have hJ₁Z : J₁ ⊆ Z := by have := hJ₁.subset_ground; rwa [restrict_ground_eq] at this
    have hJ₂C : J₂ ⊆ M.E \ Z := by have := hJ₂.subset_ground; rwa [contract_ground] at this
    have hunionZ : (J₁ ∪ J₂) ∩ Z = J₁ := by
      ext e; simp only [mem_inter_iff, mem_union]
      exact ⟨fun ⟨he, heZ⟩ ↦ he.resolve_right fun heJ₂ ↦ (hJ₂C heJ₂).2 heZ,
        fun he ↦ ⟨Or.inl he, hJ₁Z he⟩⟩
    have hsdiffZ : (J₁ ∪ J₂) ∩ (M.E \ Z) = J₂ := by
      ext e; simp only [mem_inter_iff, mem_union, mem_sdiff]
      exact ⟨fun ⟨he, _, hnZ⟩ ↦ he.resolve_left fun heJ₁ ↦ hnZ (hJ₁Z heJ₁),
        fun he ↦ ⟨Or.inr he, hJ₂C he⟩⟩
    have hB : M.IsBase (J₁ ∪ J₂) := by
      have hsub : J₁ ∪ J₂ ⊆ M.E := union_subset (hJ₁Z.trans hZE) (hJ₂C.trans sdiff_subset)
      refine ((isBase_restrict_disjointSum_contract hZE).mp (disjointSum_isBase_iff.mpr ?_)).1
      rw [restrict_ground_eq, contract_ground, hunionZ, hsdiffZ, union_sdiff_cancel hZE]
      exact ⟨hJ₁, hJ₂, hsub⟩
    let B₀ : Set M.E := (↑) ⁻¹' (J₁ ∪ J₂)
    have hB₀_img : ((↑) '' B₀ : Set α) = J₁ ∪ J₂ :=
      image_preimage_eq_iff.mpr (by simpa using hB.subset_ground)
    have hB₀ : (M.restrictSubtype M.E).IsBase B₀ :=
      restrictSubtype_ground_isBase_iff.mpr (hB₀_img ▸ hB)
    have hmemZ : baseIndicator B₀ ∈ flatFace M Z := by
      rw [mem_flatFace_iff, sum_baseIndicator_finset, ncard_inter_groundFinset_eq, hB₀_img,
        hunionZ, hJ₁.ncard_eq_rank, ← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
      exact ⟨baseIndicator_mem_basePolytope hB₀, rfl⟩
    have hdjF' : Disjoint (J₁ ∩ F') (J₂ ∩ F') := disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [mem_inter_iff] at h₁ h₂; exact (hJ₂C h₂.1).2 (hJ₁Z h₁.1)
    rw [← heq, mem_flatFace_iff, sum_baseIndicator_finset, ncard_inter_groundFinset_eq,
      hB₀_img, union_inter_distrib_right, ncard_union_eq hdjF'
        (M.set_finite _ (inter_subset_right.trans hF'E))
        (M.set_finite _ (inter_subset_right.trans hF'E))] at hmemZ
    exact_mod_cast hmemZ.2
  obtain ⟨J₁₀, hJ₁₀⟩ := (M ↾ Z).exists_isBase
  obtain ⟨J₂₀, hJ₂₀⟩ := (M ／ Z).exists_isBase
  have hFZ_cases : F' ∩ Z = ∅ ∨ F' ∩ Z = Z := by
    by_contra hnot; push Not at hnot
    obtain ⟨B₁, B₂, hB₁, hB₂, hne_card⟩ := exists_isBase_ncard_inter_ne_of_connected
      (by rw [restrict_ground_eq]; exact inter_subset_right : F' ∩ Z ⊆ (M ↾ Z).E)
      hnot.1 (by rw [restrict_ground_eq]; exact hnot.2)
    have hB₁Z : B₁ ⊆ Z := by have := hB₁.subset_ground; rwa [restrict_ground_eq] at this
    have hB₂Z : B₂ ⊆ Z := by have := hB₂.subset_ground; rwa [restrict_ground_eq] at this
    have hc₁ := hbase_const B₁ J₂₀ hB₁ hJ₂₀
    have hc₂ := hbase_const B₂ J₂₀ hB₂ hJ₂₀
    rw [← inter_assoc B₁, ← inter_assoc B₂, inter_right_comm B₁, inter_right_comm B₂,
      inter_eq_self_of_subset_left hB₁Z, inter_eq_self_of_subset_left hB₂Z] at hne_card
    omega
  have hFC_cases : F' \ Z = ∅ ∨ F' \ Z = M.E \ Z := by
    by_contra hnot; push Not at hnot
    obtain ⟨B₁, B₂, hB₁, hB₂, hne_card⟩ := exists_isBase_ncard_inter_ne_of_connected
      (by rw [contract_ground]; exact sdiff_subset_sdiff_left hF'E : F' \ Z ⊆ (M ／ Z).E)
      hnot.1 (by rw [contract_ground]; exact hnot.2)
    have hB₁C : B₁ ⊆ M.E \ Z := by have := hB₁.subset_ground; rwa [contract_ground] at this
    have hB₂C : B₂ ⊆ M.E \ Z := by have := hB₂.subset_ground; rwa [contract_ground] at this
    have hc₁ := hbase_const J₁₀ B₁ hJ₁₀ hB₁
    have hc₂ := hbase_const J₁₀ B₂ hJ₁₀ hB₂
    have hB₁_eq : B₁ ∩ (F' \ Z) = B₁ ∩ F' := by
      ext e; simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂, (hB₁C h₁).2⟩⟩
    have hB₂_eq : B₂ ∩ (F' \ Z) = B₂ ∩ F' := by
      ext e; simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨h₁, h₂, _⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂, (hB₂C h₁).2⟩⟩
    rw [hB₁_eq, hB₂_eq] at hne_card; omega
  rcases hFZ_cases with hFZ0 | hFZZ
  · exfalso
    rcases hFC_cases with hFC0 | hFCE
    · have hF'0 : F' = ∅ := by
        ext e; exact ⟨fun he ↦ (em (e ∈ Z)).elim
          (fun hz ↦ by have : e ∈ F' ∩ Z := ⟨he, hz⟩; simp [hFZ0] at this)
          (fun hz ↦ by have : e ∈ F' \ Z := ⟨he, hz⟩; simp [hFC0] at this), False.elim⟩
      subst hF'0
      have hface0 : flatFace M ∅ = (M.restrictSubtype M.E).basePolytope := by
        ext x; rw [mem_flatFace_iff]; refine and_iff_left_of_imp fun _ ↦ ?_
        have hgf : groundFinset M ∅ = ∅ := by ext e; simp
        simp [hgf]
      rw [hface0] at heq
      have hCne : (M.E \ Z).Nonempty :=
        sdiff_nonempty.mpr fun hsub ↦ hZneE (Subset.antisymm hZE hsub)
      have hdim_eq := congr_arg affineDim heq
      rw [affineDim_flatFace_eq M hZE, affineDim_def, ← basePolytopeDim_def] at hdim_eq
      have _ : (M.restrictSubtype M.E).Connected := (restrictSubtype_connected_iff M).mpr ‹_›
      have hdimP : (M.restrictSubtype M.E).basePolytopeDim = M.E.ncard - 1 := by
        rw [basePolytopeDim_eq_card_sub_one_of_connected, restrictSubtype_ground, ncard_univ,
          Nat.card_coe_set_eq]
      have h1 := (basePolytopeDim_restrictSubtype_le_and_iff Z.ncard (K := M ↾ Z)
        (by rw [restrict_ground_eq]) (by rwa [restrict_ground_eq])).1
      have h2 := (basePolytopeDim_restrictSubtype_le_and_iff (M.E \ Z).ncard (K := M ／ Z)
        (by rw [contract_ground]) (by rwa [contract_ground])).1
      rw [restrict_ground_eq] at h1; rw [contract_ground] at h2
      have := ncard_sdiff_add_ncard_of_subset hZE M.ground_finite
      have := (ncard_pos (M.set_finite Z hZE)).mpr hZne
      have := (ncard_pos M.ground_finite.sdiff).mpr hCne
      omega
    · have hF'C : F' = M.E \ Z := by
        ext e; simp only [mem_sdiff]
        exact ⟨fun he ↦ ⟨hF'E he, fun hz ↦ by
            have : e ∈ F' ∩ Z := ⟨he, hz⟩; simp [hFZ0] at this⟩,
          fun ⟨heE, hnZ⟩ ↦ by
            have : e ∈ M.E \ Z := ⟨heE, hnZ⟩; rw [← hFCE] at this; exact this.1⟩
      have hc := hbase_const J₁₀ J₂₀ hJ₁₀ hJ₂₀
      have hJ₁Z : J₁₀ ⊆ Z := by have := hJ₁₀.subset_ground; rwa [restrict_ground_eq] at this
      have hJ₁F : J₁₀ ∩ F' = ∅ := by
        rw [hF'C]; ext e; simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false]
        exact fun ⟨heJ, _, hnZ⟩ ↦ hnZ (hJ₁Z heJ)
      have hJ₂F : J₂₀ ∩ F' = J₂₀ := inter_eq_left.mpr (by
        rw [hF'C, ← contract_ground]; exact hJ₂₀.subset_ground)
      rw [hJ₁F, hJ₂F, ncard_empty, zero_add, hJ₂₀.ncard_eq_rank, hF'C] at hc
      have hcrk := M.contract_rk_add_rk_eq Z (M.E \ Z)
      rw [sdiff_union_of_subset hZE, rk_ground, ← contract_ground, rk_ground] at hcrk
      exact rk_add_rk_compl_ne_of_connected hZE hZne hZneE (by omega)
  · intro e heZ; rw [← hFZZ] at heZ; exact heZ.1

private lemma flatFace_dim_and_conn_iff {M : Matroid α} [M.Finite] [M.Connected]
    {Z : Set α} (hZE : Z ⊆ M.E) (hZne : Z.Nonempty) (hZneE : Z ≠ M.E) :
    (affineDim (flatFace M Z) + 1 = affineDim (M.restrictSubtype M.E).basePolytope) ↔
      ((M ↾ Z).Connected ∧ (M ／ Z).Connected) := by
  have _ : Finite M.E := M.ground_finite.to_subtype
  have _ : (M.restrictSubtype M.E).Connected := (restrictSubtype_connected_iff M).mpr ‹M.Connected›
  have hdimP : affineDim (M.restrictSubtype M.E).basePolytope = M.E.ncard - 1 := by
    rw [affineDim_def, ← basePolytopeDim_def, basePolytopeDim_eq_card_sub_one_of_connected,
      restrictSubtype_ground, ncard_univ, Nat.card_coe_set_eq]
  have hCne : (M.E \ Z).Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hZneE (Subset.antisymm hZE hsub)
  have := (ncard_pos (M.set_finite Z hZE)).mpr hZne
  have := (ncard_pos M.ground_finite.sdiff).mpr hCne
  have := ncard_sdiff_add_ncard_of_subset hZE M.ground_finite
  have _ : (M ↾ Z).Finite := ⟨M.set_finite Z hZE⟩
  have _ : (M ／ Z).Finite := ⟨M.ground_finite.sdiff⟩
  have h1 := basePolytopeDim_restrictSubtype_le_and_iff Z.ncard (K := M ↾ Z)
    (by rw [restrict_ground_eq]) (by rwa [restrict_ground_eq])
  have h2 := basePolytopeDim_restrictSubtype_le_and_iff (M.E \ Z).ncard (K := M ／ Z)
    (by rw [contract_ground]) (by rwa [contract_ground])
  rw [restrict_ground_eq] at h1; rw [contract_ground] at h2
  rw [affineDim_flatFace_eq M hZE, hdimP]
  exact ⟨fun h ↦ ⟨h1.2.mp (by omega), h2.2.mp (by omega)⟩,
    fun ⟨hc1, hc2⟩ ↦ by rw [h1.2.mpr hc1, h2.2.mpr hc2]; omega⟩

/-- **Proposition 5 ( )**: on a finite connected matroid `M`, a
subset `Z` is a flacet if and only if `Z` is a proper flat such that both `M ↾ Z` and `M ／ Z`
are connected. -/
theorem isFlacet_iff_isProperFlat_connected (M : Matroid α) [M.Finite] [M.Connected]
    (Z : Set α) :
    IsFlacet M Z ↔ IsProperFlat M Z ∧ (M ↾ Z).Connected ∧ (M ／ Z).Connected := by
  let _ : Fintype M.E := M.ground_finite.fintype
  constructor
  · rintro ⟨hZflat, hZfacet, -⟩
    have hZE : Z ⊆ M.E := hZflat.subset_ground
    obtain ⟨_, _, hneP, hdim_eq⟩ := isFacet_iff.mp hZfacet
    have hZne : Z.Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
      apply hneP; ext x; rw [mem_flatFace_iff]; refine and_iff_left_of_imp fun _ ↦ ?_
      have hgf : groundFinset M ∅ = ∅ := by ext e; simp
      simp [hgf]
    have hZneE : Z ≠ M.E := by
      rintro rfl; apply hneP; ext x; rw [mem_flatFace_iff]
      refine and_iff_left_of_imp fun hx ↦ ?_
      have hgf : groundFinset M M.E = Finset.univ := by ext e; simp [e.2]
      rw [hgf, rk_ground]
      simpa [restrictSubtype_rank_eq] using sum_eq_rank_of_mem_basePolytope hx
    have hCne : (M.E \ Z).Nonempty :=
      sdiff_nonempty.mpr fun hsub ↦ hZneE (Subset.antisymm hZE hsub)
    have := (ncard_pos (M.set_finite Z hZE)).mpr hZne
    have := (ncard_pos M.ground_finite.sdiff).mpr hCne
    have := ncard_sdiff_add_ncard_of_subset hZE M.ground_finite
    refine ⟨⟨hZflat, rk_pos_of_nonempty_of_connected (by omega) hZE hZne, hZneE⟩,
      (flatFace_dim_and_conn_iff hZE hZne hZneE).mp hdim_eq⟩
  · rintro ⟨⟨hZflat, hrk_pos, hZneE⟩, hconnZ, hconnC⟩
    have hZE : Z ⊆ M.E := hZflat.subset_ground
    have hZne : Z.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
      rw [h0, rk_empty] at hrk_pos; exact lt_irrefl 0 hrk_pos
    have hdim_face := (flatFace_dim_and_conn_iff hZE hZne hZneE).mpr ⟨hconnZ, hconnC⟩
    have hneP : flatFace M Z ≠ (M.restrictSubtype M.E).basePolytope := fun heq ↦ by
      rw [heq] at hdim_face; omega
    obtain ⟨hface, hface_ne⟩ := isFace_flatFace M Z
    refine ⟨hZflat, isFacet_iff.mpr ⟨hface, hface_ne, hneP, hdim_face⟩,
      fun F' hF' heq ↦ flatFace_minimal_of_connected hZne hZneE hZE hconnZ hconnC hF' heq⟩

end FlacetCharacterization

/-! ### 2. Split Flacet Equivalence ( `(b)`) -/

section SplitFlacetCharacterization

variable {α : Type*}

private lemma isPolytope_hypersimplex {ι : Type*} [Fintype ι] (r : ℕ) (hr : r ≤ Fintype.card ι) :
    IsPolytope (hypersimplex ι r) := by
  have hEq : hypersimplex ι r = (unifOn Set.univ r).basePolytope := by
    rw [basePolytope_unifOn_eq (by simpa [ncard_univ, Nat.card_eq_fintype_card] using hr)]
    ext x; simp [mem_hypersimplex_iff]
  rw [hEq]
  exact ⟨(Set.toFinite _).toFinset, by rw [Set.Finite.coe_toFinset, basePolytope_def]⟩

private lemma perturb_mem_hypersimplex {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {v : ι → ℝ} (hv : v ∈ hypersimplex ι r) {i j : ι} (hji : j ≠ i) {δ s : ℝ}
    (hs : s ∈ ({1, -1} : Set ℝ)) (hδ : 0 < δ)
    (hδi0 : δ ≤ v i / 2) (hδi1 : δ ≤ (1 - v i) / 2)
    (hδj0 : δ ≤ v j / 2) (hδj1 : δ ≤ (1 - v j) / 2) :
    v + (s * δ) • (Pi.single i 1 - Pi.single j 1) ∈ hypersimplex ι r := by
  rw [mem_hypersimplex_iff] at hv ⊢
  have hcoord : ∀ u, 0 ≤ ((v + (s * δ) • (Pi.single i 1 - Pi.single j 1)) : ι → ℝ) u ∧
      ((v + (s * δ) • (Pi.single i 1 - Pi.single j 1)) : ι → ℝ) u ≤ 1 := by
    intro u
    by_cases hui : u = i
    · subst hui; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hji.symm, sub_zero, smul_eq_mul, mul_one]
      rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    · by_cases huj : u = j
      · subst huj; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hji,
          Pi.single_eq_same, zero_sub, smul_eq_mul, mul_neg, mul_one]
        rcases hs with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · simp [hui, huj, hv.1 u, hv.2.1 u]
  exact ⟨fun u ↦ (hcoord u).1, fun u ↦ (hcoord u).2, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv.2.2]⟩

private lemma not_zero_one_of_sum_int {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) {m k : ℤ}
    (h : v + (m : ℝ) = (k : ℝ)) : False := by
  have : (0 : ℤ) < k - m ∧ k - m < 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) < k - m),
    by exact_mod_cast (by linarith : (k - m : ℝ) < 1)⟩
  omega

private lemma extremePoints_hypersimplex_halfspace_le_subset {ι : Type*} [Fintype ι]
    (r : ℕ) (S : Finset ι) (k : ℕ) :
    (hypersimplex ι r ∩ {x : ι → ℝ | ∑ i ∈ S, x i ≤ (k : ℝ)}).extremePoints ℝ ⊆
      (hypersimplex ι r).extremePoints ℝ := by
  classical
  intro v hv
  obtain ⟨⟨hvΔ, hvS⟩, hv_ext⟩ := mem_extremePoints.mp hv
  have hvΔ' := mem_hypersimplex_iff.mp hvΔ
  refine mem_extremePoints_of_zero_one
    (fun _ hx u ↦ ⟨(mem_hypersimplex_iff.mp hx).1 u, (mem_hypersimplex_iff.mp hx).2.1 u⟩)
    hvΔ fun i ↦ ?_
  by_contra hnot01
  have hvi0 : 0 < v i := lt_of_le_of_ne (hvΔ'.1 i) fun h ↦ hnot01 (Or.inl h.symm)
  have hvi1 : v i < 1 := lt_of_le_of_ne (hvΔ'.2.1 i) fun h ↦ hnot01 (Or.inr h)
  have hsum_int : ∀ T : Finset ι, (∀ u ∈ T, v u = 0 ∨ v u = 1) →
      ∃ m : ℤ, ∑ u ∈ T, v u = (m : ℝ) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert a T ha ih =>
      intro hT
      obtain ⟨m, hm⟩ := ih fun u hu ↦ hT u (Finset.mem_insert_of_mem hu)
      rw [Finset.sum_insert ha, hm]
      rcases hT a (Finset.mem_insert_self a T) with ha0 | ha1
      · exact ⟨m, by rw [ha0]; ring⟩
      · exact ⟨m + 1, by rw [ha1]; push_cast; ring⟩
  have hcontr : ∀ {j : ι}, j ≠ i → ∀ {δ : ℝ}, 0 < δ →
      δ ≤ v i / 2 → δ ≤ (1 - v i) / 2 → δ ≤ v j / 2 → δ ≤ (1 - v j) / 2 →
      (∀ s ∈ ({1, -1} : Set ℝ),
        ∑ u ∈ S, (v + (s * δ) • (Pi.single i (1 : ℝ) - Pi.single j 1 : ι → ℝ)) u ≤ k) →
      False := by
    intro j hji δ hδ h1 h2 h3 h4 hS_pm
    let dir : ι → ℝ := Pi.single i (1 : ℝ) - Pi.single j 1
    have hpm : ∀ s ∈ ({1, -1} : Set ℝ),
        v + (s * δ) • dir ∈ hypersimplex ι r ∩ {x : ι → ℝ | ∑ u ∈ S, x u ≤ (k : ℝ)} := fun s hs ↦
      ⟨perturb_mem_hypersimplex hvΔ hji hs hδ h1 h2 h3 h4, hS_pm s hs⟩
    have hcomb : v ∈ openSegment ℝ (v + (1 * δ) • dir) (v + (-1 * δ) • dir) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext u; simp [dir]; ring⟩
    have hci :=
      congr_fun (hv_ext _ (hpm 1 (Or.inl rfl)) _ (hpm (-1) (Or.inr rfl)) hcomb).1 i
    simp only [Pi.add_apply, Pi.smul_apply, dir, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hji.symm, sub_zero, smul_eq_mul, mul_one] at hci
    linarith
  by_cases hsame : ∃ j : ι, j ≠ i ∧ (j ∈ S ↔ i ∈ S) ∧ 0 < v j ∧ v j < 1
  · obtain ⟨j, hji, hiff, hvj0, hvj1⟩ := hsame
    let δ : ℝ := min (min (v i) (1 - v i)) (min (v j) (1 - v j)) / 2
    have hδ : 0 < δ := by
      have := lt_min (lt_min hvi0 (sub_pos.mpr hvi1)) (lt_min hvj0 (sub_pos.mpr hvj1))
      dsimp only [δ]; linarith
    refine hcontr hji hδ
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num))
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num))
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
      fun s _ ↦ ?_
    have hd_S : ∑ u ∈ S, (Pi.single i (1 : ℝ) - Pi.single j 1 : ι → ℝ) u = 0 := by
      by_cases hiS : i ∈ S <;> simp [hiS, show j ∈ S ↔ i ∈ S from hiff]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      smul_eq_mul, hd_S, mul_zero, add_zero]
    exact hvS
  · push Not at hsame
    have huniq : ∀ j : ι, (j ∈ S ↔ i ∈ S) → j ≠ i → v j = 0 ∨ v j = 1 := fun j hiff hji ↦ by
      by_contra hnotj
      have hj0 : 0 < v j := lt_of_le_of_ne (hvΔ'.1 j) fun h ↦ hnotj (Or.inl h.symm)
      have hj1 : v j < 1 := lt_of_le_of_ne (hvΔ'.2.1 j) fun h ↦ hnotj (Or.inr h)
      exact (hsame j hji hiff hj0).not_gt hj1
    have hno : ∀ j : ι, j ≠ i → ¬ (j ∈ S ↔ i ∈ S) → 0 < v j → v j < 1 → False := by
      intro j hji hnotiff hvj0 hvj1
      have hS_strict : ∑ u ∈ S, v u < (k : ℝ) := by
        refine lt_of_le_of_ne hvS fun hEq ↦ ?_
        by_cases hiS : i ∈ S
        · obtain ⟨m, hm⟩ := hsum_int (S.erase i) fun u hu ↦
            huniq u (by simp [hiS, Finset.mem_of_mem_erase hu]) (Finset.ne_of_mem_erase hu)
          rw [← Finset.add_sum_erase S v hiS, hm] at hEq
          exact not_zero_one_of_sum_int hvi0 hvi1 (k := k) hEq
        · have hjS : j ∈ S := by tauto
          obtain ⟨m, hm⟩ := hsum_int (S.erase j) fun u hu ↦ by
            have huS : u ∈ S := Finset.mem_of_mem_erase hu
            by_contra hnotu
            have hu0 : 0 < v u := lt_of_le_of_ne (hvΔ'.1 u) fun h ↦ hnotu (Or.inl h.symm)
            have hu1 : v u < 1 := lt_of_le_of_ne (hvΔ'.2.1 u) fun h ↦ hnotu (Or.inr h)
            have hd_uj : ∑ w ∈ S, (Pi.single u (1 : ℝ) - Pi.single j 1 : ι → ℝ) w = 0 := by
              simp [huS, hjS]
            let δ' : ℝ := min (min (v u) (1 - v u)) (min (v j) (1 - v j)) / 2
            have hδ' : 0 < δ' := by
              have := lt_min (lt_min hu0 (sub_pos.mpr hu1)) (lt_min hvj0 (sub_pos.mpr hvj1))
              dsimp only [δ']; linarith
            let dir' : ι → ℝ := Pi.single u (1 : ℝ) - Pi.single j 1
            have hpm' : ∀ s ∈ ({1, -1} : Set ℝ),
                v + (s * δ') • dir' ∈ hypersimplex ι r ∩ {x : ι → ℝ | ∑ w ∈ S, x w ≤ (k : ℝ)} :=
              fun s hs ↦ ⟨perturb_mem_hypersimplex hvΔ (Finset.ne_of_mem_erase hu).symm hs hδ'
                (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
                  (by norm_num))
                (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
                  (by norm_num))
                (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
                  (by norm_num))
                (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
                  (by norm_num)), by
                change ∑ w ∈ S, (v + (s * δ') • dir') w ≤ ↑k
                rw [Finset.sum_congr rfl fun w _ ↦
                  show (v + (s * δ') • dir') w = v w + (s * δ') * dir' w from rfl,
                  Finset.sum_add_distrib, ← Finset.mul_sum, hd_uj, mul_zero, add_zero]
                exact hvS⟩
            have hcomb' : v ∈ openSegment ℝ (v + (1 * δ') • dir') (v + (-1 * δ') • dir') :=
              ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext w; simp [dir']; ring⟩
            have hcu :=
              congr_fun (hv_ext _ (hpm' 1 (Or.inl rfl)) _ (hpm' (-1) (Or.inr rfl)) hcomb').1 u
            simp only [Pi.add_apply, Pi.smul_apply, dir', Pi.sub_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne (Finset.ne_of_mem_erase hu), sub_zero, smul_eq_mul,
              mul_one] at hcu
            linarith
          rw [← Finset.add_sum_erase S v hjS, hm] at hEq
          exact not_zero_one_of_sum_int hvj0 hvj1 (k := k) hEq
      let δ : ℝ := min (min (min (v i) (1 - v i)) (min (v j) (1 - v j)))
        ((k : ℝ) - ∑ u ∈ S, v u) / 2
      have hδ : 0 < δ := by
        have := lt_min (lt_min (lt_min hvi0 (sub_pos.mpr hvi1)) (lt_min hvj0 (sub_pos.mpr hvj1)))
          (sub_pos.mpr hS_strict)
        dsimp only [δ]; linarith
      refine hcontr hji hδ
        (div_le_div_of_nonneg_right
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) (by norm_num))
        (div_le_div_of_nonneg_right
          (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) (by norm_num))
        (div_le_div_of_nonneg_right
          (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) (by norm_num))
        (div_le_div_of_nonneg_right
          (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) (by norm_num))
        fun s hs ↦ ?_
      have hd_S_abs : |∑ u ∈ S, (Pi.single i (1 : ℝ) - Pi.single j 1 : ι → ℝ) u| ≤ 1 := by
        by_cases hiS : i ∈ S
        · simp [hiS, show j ∉ S from fun h ↦ hnotiff ⟨fun _ ↦ hiS, fun _ ↦ h⟩]
        · have hjS : j ∈ S := by tauto
          simp [hiS, hjS]
      have hδS : δ ≤ ((k : ℝ) - ∑ u ∈ S, v u) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
        smul_eq_mul]
      rcases hs with rfl | rfl
      · have := (abs_le.mp hd_S_abs).2; nlinarith
      · have := (abs_le.mp hd_S_abs).1; nlinarith
    obtain ⟨m, hm⟩ := hsum_int (Finset.univ.erase i) fun j hj ↦ by
      have hji := Finset.ne_of_mem_erase hj
      if hiff : j ∈ S ↔ i ∈ S then exact huniq j hiff hji else
        by_contra hnotj
        have hj0 : 0 < v j := lt_of_le_of_ne (hvΔ'.1 j) fun h ↦ hnotj (Or.inl h.symm)
        have hj1 : v j < 1 := lt_of_le_of_ne (hvΔ'.2.1 j) fun h ↦ hnotj (Or.inr h)
        exact hno j hji hiff hj0 hj1
    have htot := hvΔ'.2.2
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i), hm] at htot
    exact not_zero_one_of_sum_int hvi0 hvi1 (k := r) htot

private lemma flip_mem_extremePoints {ι : Type*} {A : Set (ι → ℝ)} {v : ι → ℝ}
    (hv : v ∈ A.extremePoints ℝ) :
    (fun i ↦ 1 - v i) ∈ ((fun x : ι → ℝ ↦ fun i ↦ 1 - x i) '' A).extremePoints ℝ := by
  obtain ⟨hvA, hv_ext⟩ := mem_extremePoints.mp hv
  refine mem_extremePoints.mpr ⟨mem_image_of_mem _ hvA, ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hv_comb : v ∈ openSegment ℝ x₁ x₂ := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    ext i; have hci := congr_fun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
    linear_combination -hci + hab
  obtain ⟨rfl, rfl⟩ := hv_ext x₁ hx₁ x₂ hx₂ hv_comb
  exact ⟨rfl, rfl⟩

private lemma extremePoints_hypersimplex_halfspace_ge_subset {ι : Type*} [Fintype ι]
    (r : ℕ) (S : Finset ι) (k : ℕ) :
    (hypersimplex ι r ∩ {x : ι → ℝ | (k : ℝ) ≤ ∑ i ∈ S, x i}).extremePoints ℝ ⊆
      (hypersimplex ι r).extremePoints ℝ := by
  intro v hv
  let flip : (ι → ℝ) → (ι → ℝ) := fun x i ↦ 1 - x i
  have hflip_invol : ∀ z : ι → ℝ, flip (flip z) = z := fun z ↦ by ext i; dsimp only [flip]; ring
  have hsum_flip : ∀ z : ι → ℝ, ∑ i : ι, flip z i = (Fintype.card ι : ℝ) - ∑ i : ι, z i :=
    fun z ↦ by simp [flip, Finset.sum_sub_distrib]
  have hsum_flip_S : ∀ z : ι → ℝ, ∑ i ∈ S, flip z i = (S.card : ℝ) - ∑ i ∈ S, z i :=
    fun z ↦ by simp [flip, Finset.sum_sub_distrib]
  obtain ⟨⟨hvΔ, hvS⟩, _⟩ := mem_extremePoints.mp hv
  obtain ⟨_, hy1, hysum⟩ := mem_hypersimplex_iff.mp hvΔ
  have hr_le : r ≤ Fintype.card ι := by
    have : ∑ i : ι, v i ≤ Fintype.card ι := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hy1 i
    exact_mod_cast (hysum ▸ this)
  have hk_le : k ≤ S.card := by
    have : ∑ i ∈ S, v i ≤ S.card := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ S) ↦ hy1 i
    exact_mod_cast (le_trans hvS this)
  have hflip_Δ : flip '' hypersimplex ι r = hypersimplex ι (Fintype.card ι - r) := by
    ext x
    simp only [mem_image, mem_hypersimplex_iff, Nat.cast_sub hr_le]
    constructor
    · rintro ⟨y, ⟨hy0, hy1', hysum'⟩, rfl⟩
      rw [hsum_flip]
      exact ⟨fun i ↦ by linarith [hy1' i], fun i ↦ by linarith [hy0 i], by linarith⟩
    · rintro ⟨hx0, hx1, hxsum⟩
      refine ⟨flip x, ⟨fun i ↦ by linarith [hx1 i], fun i ↦ by linarith [hx0 i], ?_⟩,
        hflip_invol x⟩
      rw [hsum_flip]; linarith
  have hflip_half : flip '' (hypersimplex ι r ∩ {x : ι → ℝ | (k : ℝ) ≤ ∑ i ∈ S, x i}) =
      hypersimplex ι (Fintype.card ι - r) ∩
        {x : ι → ℝ | ∑ i ∈ S, x i ≤ ((S.card - k : ℕ) : ℝ)} := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_hypersimplex_iff, Set.mem_ofPred_eq,
      Nat.cast_sub hr_le, Nat.cast_sub hk_le]
    constructor
    · rintro ⟨y, ⟨⟨hy0, hy1', hysum'⟩, hyS⟩, rfl⟩
      rw [hsum_flip, hsum_flip_S]
      exact ⟨⟨fun i ↦ by linarith [hy1' i], fun i ↦ by linarith [hy0 i], by linarith⟩, by linarith⟩
    · rintro ⟨⟨hx0, hx1, hxsum⟩, hxS⟩
      refine ⟨flip x, ⟨⟨fun i ↦ by linarith [hx1 i], fun i ↦ by linarith [hx0 i], ?_⟩, ?_⟩,
        hflip_invol x⟩
      · rw [hsum_flip]; linarith
      · rw [hsum_flip_S]; linarith
  have h1 : flip v ∈ (hypersimplex ι (Fintype.card ι - r) ∩
      {x : ι → ℝ | ∑ i ∈ S, x i ≤ ((S.card - k : ℕ) : ℝ)}).extremePoints ℝ :=
    hflip_half ▸ flip_mem_extremePoints hv
  have h2 := flip_mem_extremePoints
    (extremePoints_hypersimplex_halfspace_le_subset (Fintype.card ι - r) S (S.card - k) h1)
  have hflip_img : (fun z ↦ flip (flip z)) '' hypersimplex ι r = hypersimplex ι r := by
    ext z; simp [hflip_invol]
  rw [← hflip_Δ, Set.image_image, hflip_img] at h2
  have hv_eq : (fun i ↦ 1 - flip v i) = v := hflip_invol v
  rwa [hv_eq] at h2

private lemma isCyclic_of_two_le_ncard {M : Matroid α} [M.Finite] [M.Connected]
    {Z : Set α} (hZ : IsFlacet M Z) (hZcard : 2 ≤ Z.ncard) : M.IsCyclic Z := by
  obtain ⟨⟨hZflat, _, _⟩, _, _⟩ := (isFlacet_iff_isProperFlat_connected M Z).mp hZ
  have hZE : Z ⊆ M.E := hZflat.subset_ground
  rw [isCyclic_iff_compl_isFlat_dual]
  refine ⟨hZE, ?_⟩
  have hdual_eq : (M ↾ Z)✶ = M✶ ／ (M.E \ Z) := by
    conv_lhs => rw [← sdiff_sdiff_cancel_left hZE, ← delete_eq_restrict, dual_delete]
  have hZ_ground : (M ↾ Z).E.ncard = Z.ncard := by rw [restrict_ground_eq]
  rw [isFlat_iff_closure_eq]
  refine Subset.antisymm (fun e hecl ↦ ?_) (M✶.subset_closure (M.E \ Z) sdiff_subset)
  by_contra heC
  have heE : e ∈ M.E := M✶.closure_subset_ground _ hecl
  have heZ : e ∈ Z := by tauto_set
  have hcol_M : (M✶ ／ (M.E \ Z)).IsLoop e := contract_isLoop_iff_mem_closure.mpr ⟨hecl, heC⟩
  rw [← hdual_eq, dual_isLoop_iff_isColoop] at hcol_M
  exact connected_not_isColoop_of_two_le_ncard (hZ_ground ▸ hZcard) hcol_M

private lemma exists_baseIndicator_inter_card_eq {ι : Type*} [Fintype ι] {r : ℕ}
    (hr : r ≤ Fintype.card ι) (T : Finset ι) :
    ∃ x ∈ hypersimplex ι r, ∑ e ∈ T, x e = (min T.card r : ℝ) := by
  classical
  let m : ℕ := min T.card r
  obtain ⟨A, hAT, hAenc⟩ := exists_subset_encard_eq (show (m : ℕ∞) ≤ (T : Set ι).encard by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr (min_le_left _ _))
  have hAfin : A.Finite := T.finite_toSet.subset hAT
  have hAcard : A.ncard = m := by rw [← hAfin.cast_ncard_eq, Nat.cast_inj] at hAenc; exact hAenc
  obtain ⟨B, hAB, _, hBenc⟩ := exists_superset_subset_encard_eq (subset_univ A)
    (hAenc.trans_le (Nat.cast_le.mpr (min_le_right _ _)))
    (by rw [encard_univ, ENat.card_eq_coe_fintype_card]; exact Nat.cast_le.mpr hr)
  have hBfin : B.Finite := Set.toFinite B
  have hBcard : B.ncard = r := by rw [← hBfin.cast_ncard_eq, Nat.cast_inj] at hBenc; exact hBenc
  have hle : m ≤ (B ∩ (T : Set ι)).ncard := by
    rw [← hAcard]; exact ncard_le_ncard (subset_inter hAB hAT) (hBfin.inter_of_left _)
  have hge : (B ∩ (T : Set ι)).ncard ≤ m := le_min
    (by rw [← Set.ncard_coe_finset]; exact ncard_le_ncard inter_subset_right T.finite_toSet)
    (by rw [← hBcard]; exact ncard_le_ncard inter_subset_left hBfin)
  refine ⟨baseIndicator B, mem_hypersimplex_iff.mpr ⟨fun e ↦ baseIndicator_nonneg B e,
    fun e ↦ baseIndicator_le_one B e, by rw [sum_baseIndicator, hBcard]⟩, ?_⟩
  rw [sum_baseIndicator_finset]; exact_mod_cast le_antisymm hge hle

private lemma exists_mem_hypersimplex_strict_halfspaces {M : Matroid α} [M.Finite] [Fintype M.E]
    [M.Connected] {Z : Set α} (hZ : IsFlacet M Z) (hZcard : 2 ≤ Z.ncard) :
    (∃ x ∈ hypersimplex M.E M.rank, (M.rk Z : ℝ) < ∑ e ∈ groundFinset M Z, x e) ∧
      (∃ x ∈ hypersimplex M.E M.rank, ∑ e ∈ groundFinset M Z, x e < (M.rk Z : ℝ)) := by
  classical
  obtain ⟨⟨hZflat, hrk_pos, hZneE⟩, _, _⟩ := (isFlacet_iff_isProperFlat_connected M Z).mp hZ
  have hZE : Z ⊆ M.E := hZflat.subset_ground
  have hcard_univ : Fintype.card M.E = M.E.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hr_le_E : M.rank ≤ M.E.ncard := by rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  have hZne : Z.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0, rk_empty] at hrk_pos; exact lt_irrefl 0 hrk_pos
  have hrZ_lt_Z : M.rk Z < Z.ncard :=
    isCyclic_rk_lt_ncard_of_nonempty (isCyclic_of_two_le_ncard hZ hZcard) hZne
  have hrZ_lt_r : M.rk Z < M.rank := by
    rw [← rk_ground]; exact isFlat_rk_lt_of_ssubset hZflat Subset.rfl (hZE.ssubset_of_ne hZneE)
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hxΔ, hxsum⟩ := exists_baseIndicator_inter_card_eq (hcard_univ ▸ hr_le_E)
      (groundFinset M Z)
    refine ⟨x, hxΔ, ?_⟩
    rw [hxsum, card_groundFinset_eq M hZE]; exact_mod_cast lt_min hrZ_lt_Z hrZ_lt_r
  · have hC_card : (Finset.univ \ groundFinset M Z).card = (M.E \ Z).ncard := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_univ,
        card_groundFinset_eq M hZE]
      have := ncard_sdiff_add_ncard_of_subset hZE M.ground_finite; omega
    have hsub_rk := M.rank_le_rk_add_rk_compl Z
    have hrk_ne := rk_add_rk_compl_ne_of_connected hZE hZne hZneE
    have hrk_C_le : M.rk (M.E \ Z) ≤ (M.E \ Z).ncard := rk_le_ncard M.ground_finite.sdiff
    obtain ⟨x, hxΔ, hxsum⟩ := exists_baseIndicator_inter_card_eq (hcard_univ ▸ hr_le_E)
      (Finset.univ \ groundFinset M Z)
    have hpart : ∑ e ∈ groundFinset M Z, x e + ∑ e ∈ Finset.univ \ groundFinset M Z, x e =
        (M.rank : ℝ) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ _), (mem_hypersimplex_iff.mp hxΔ).2.2]
    refine ⟨x, hxΔ, ?_⟩
    rw [hxsum, hC_card] at hpart
    have hlt_nat : M.rank - min (M.E \ Z).ncard M.rank < M.rk Z := by omega
    have hlt_real : ((M.rank - min (M.E \ Z).ncard M.rank : ℕ) : ℝ) < (M.rk Z : ℝ) :=
      Nat.cast_lt.mpr hlt_nat
    rw [Nat.cast_sub (min_le_right _ _), Nat.cast_min] at hlt_real
    linarith

/-- **Proposition 5 ( , cardinality form)**: a flacet `Z` of a
finite connected matroid `M` is a split flacet if and only if `2 ≤ Z.ncard`. -/
theorem isSplitFlacet_iff_two_le_ncard (M : Matroid α) [M.Finite] [M.Connected]
    {Z : Set α} (hZ : IsFlacet M Z) :
    IsSplitFlacet M Z ↔ 2 ≤ Z.ncard := by
  have _ : Fintype M.E := M.ground_finite.fintype
  rw [isSplitFlacet_iff_isHypersimplexSplitFlacet, isHypersimplexSplitFlacet_def,
    and_iff_right hZ]
  have hcard_univ : Fintype.card M.E = M.E.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hr_le_E : M.rank ≤ M.E.ncard := by rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  obtain ⟨⟨hZflat, hrk_pos, _⟩, _, _⟩ := (isFlacet_iff_isProperFlat_connected M Z).mp hZ
  have hZE : Z ⊆ M.E := hZflat.subset_ground
  have hZfin : Z.Finite := M.set_finite Z hZE
  constructor
  · intro hsplit; by_contra hlt
    have hZne : Z.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
      rw [h0, rk_empty] at hrk_pos; omega
    have hZ1 : Z.ncard = 1 := by have := (ncard_pos hZfin).mpr hZne; omega
    obtain ⟨z₀, hz₀⟩ := ncard_eq_one.mp hZ1
    have hrk1 : M.rk Z = 1 := by have hle : M.rk Z ≤ Z.ncard := rk_le_ncard hZfin; omega
    have hsub : hypersimplex M.E M.rank ⊆ hypersimplex M.E M.rank ∩ halfspaceLe M Z := by
      intro x hx; refine ⟨hx, ?_⟩
      rw [mem_halfspaceLe_iff, hrk1, Nat.cast_one]
      have hgf : groundFinset M Z = {⟨z₀, hZE (hz₀ ▸ mem_singleton z₀)⟩} := by
        ext e; simp [hz₀, Subtype.ext_iff]
      rw [hgf, Finset.sum_singleton]
      exact (mem_hypersimplex_iff.mp hx).2.1 _
    exact hsplit.2.2.2.1.not_subset hsub
  · intro hZcard
    obtain ⟨g, hg⟩ := flatContinuousAffineMap M Z
    obtain ⟨⟨x_hi, hx_hiΔ, hx_hi_gt⟩, ⟨x_lo, hx_loΔ, hx_lo_lt⟩⟩ :=
      exists_mem_hypersimplex_strict_halfspaces hZ hZcard
    have hΔ_poly : IsPolytope (hypersimplex M.E M.rank) :=
      isPolytope_hypersimplex M.rank (hcard_univ ▸ hr_le_E)
    have hle_eq : hypersimplex M.E M.rank ∩ halfspaceLe M Z =
        hypersimplex M.E M.rank ∩ {x | g x ≤ 0} := by
      ext x; simp [mem_halfspaceLe_iff, hg]
    have hge_eq : hypersimplex M.E M.rank ∩ halfspaceGe M Z =
        hypersimplex M.E M.rank ∩ {x | (-g) x ≤ 0} := by
      ext x; simp [mem_halfspaceGe_iff, hg]
    refine ⟨hΔ_poly, hle_eq ▸ isPolytope_inter_nonpos hΔ_poly g,
      hge_eq ▸ isPolytope_inter_nonpos hΔ_poly (-g),
      ssubset_of_subset_not_subset inter_subset_left fun hsub ↦
        hx_hi_gt.not_ge (mem_halfspaceLe_iff.mp (hsub hx_hiΔ).2),
      ssubset_of_subset_not_subset inter_subset_left fun hsub ↦
        hx_lo_lt.not_ge (mem_halfspaceGe_iff.mp (hsub hx_loΔ).2),
      ?_,
      extremePoints_hypersimplex_halfspace_le_subset M.rank (groundFinset M Z) (M.rk Z),
      extremePoints_hypersimplex_halfspace_ge_subset M.rank (groundFinset M Z) (M.rk Z), ?_, ?_⟩
    · ext x; simp only [mem_union, mem_inter_iff, mem_halfspaceLe_iff, mem_halfspaceGe_iff]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hx ↦ (le_total (∑ e ∈ groundFinset M Z, x e) (M.rk Z : ℝ)).elim
          (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
    · have hinter : (hypersimplex M.E M.rank ∩ halfspaceLe M Z) ∩
          (hypersimplex M.E M.rank ∩ halfspaceGe M Z) =
          (hypersimplex M.E M.rank ∩ halfspaceLe M Z) ∩ {x | g x = 0} := by
        ext x; simp only [mem_inter_iff, mem_halfspaceLe_iff, mem_halfspaceGe_iff,
          Set.mem_ofPred_eq, hg, sub_eq_zero]
        exact ⟨fun ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩ ↦ ⟨⟨hx, hle⟩, le_antisymm hle hge⟩,
          fun ⟨⟨hx, hle⟩, heq⟩ ↦ ⟨⟨hx, hle⟩, ⟨hx, heq.ge⟩⟩⟩
      rw [hinter]
      exact isFace_inter_zero_of_nonpos g fun y hy ↦ by
        rw [hg, sub_nonpos]; exact mem_halfspaceLe_iff.mp hy.2
    · have hinter2 : (hypersimplex M.E M.rank ∩ halfspaceLe M Z) ∩
          (hypersimplex M.E M.rank ∩ halfspaceGe M Z) =
          (hypersimplex M.E M.rank ∩ halfspaceGe M Z) ∩ {x | (-g) x = 0} := by
        ext x; simp only [mem_inter_iff, mem_halfspaceLe_iff, mem_halfspaceGe_iff,
          Set.mem_ofPred_eq, ContinuousAffineMap.neg_apply, neg_eq_zero, hg, sub_eq_zero]
        exact ⟨fun ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩ ↦ ⟨⟨hx, hge⟩, le_antisymm hle hge⟩,
          fun ⟨⟨hx, hge⟩, heq⟩ ↦ ⟨⟨hx, heq.le⟩, ⟨hx, hge⟩⟩⟩
      rw [hinter2]
      exact isFace_inter_zero_of_nonpos (-g) fun y hy ↦ by
        simp only [ContinuousAffineMap.neg_apply, hg, neg_sub, sub_nonpos]
        exact mem_halfspaceGe_iff.mp hy.2

/-- **Proposition 5 ( , cyclicity form)**: a flacet `Z` of a
finite connected matroid `M` is a split flacet if and only if `M.IsCyclic Z`. -/
theorem isSplitFlacet_iff_isCyclic (M : Matroid α) [M.Finite] [M.Connected]
    {Z : Set α} (hZ : IsFlacet M Z) :
    IsSplitFlacet M Z ↔ M.IsCyclic Z := by
  rw [isSplitFlacet_iff_two_le_ncard M hZ]
  obtain ⟨⟨_, hrk_pos, _⟩, _, _⟩ := (isFlacet_iff_isProperFlat_connected M Z).mp hZ
  have hZne : Z.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0, rk_empty] at hrk_pos; omega
  exact ⟨isCyclic_of_two_le_ncard hZ, fun hcyc ↦ by
    have := isCyclic_rk_lt_ncard_of_nonempty hcyc hZne; omega⟩

end SplitFlacetCharacterization

/-! ### 3. Compatibility of Split Flacets ( `(c)`) -/

section CompatibilityCharacterization

variable {α : Type*}

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) :
    Continuous (fun y : ι → ℝ ↦ ∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_apply a).add ih

private lemma convex_hypersimplex {ι : Type*} [Fintype ι] (r : ℕ) :
    Convex ℝ (hypersimplex ι r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_hypersimplex_iff] at hx hy ⊢
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.1 i, hy.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (a + b) * 1 = 1 := by rw [hab, one_mul]
    nlinarith [hx.2.1 i, hy.2.1 i]
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      smul_eq_mul, hx.2.2, hy.2.2]
    linear_combination (r : ℝ) * hab

private lemma mem_intrinsicInterior_hypersimplex_iff {ι : Type*} [Fintype ι] {r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r < Fintype.card ι) {x : ι → ℝ} :
    x ∈ intrinsicInterior ℝ (hypersimplex ι r) ↔
      (∀ i : ι, 0 < x i ∧ x i < 1) ∧ ∑ i : ι, x i = (r : ℝ) := by
  classical
  let mkA (f : (ι → ℝ) → ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ) (hc : Continuous f)
      (hv : ∀ p v, f (v + p) = L v + f p) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := f, linear := L,
      map_vadd' := fun p v ↦ by simpa [vadd_eq_add] using hv p v, cont := hc }
  let g : Sum (Sum ι ι) (Fin 2) → (ι → ℝ) →ᴬ[ℝ] ℝ := fun j ↦ match j with
    | Sum.inl (Sum.inl i) => mkA (fun y ↦ -y i) (-LinearMap.proj (R := ℝ) i)
        (continuous_apply i).neg fun p v ↦ by simp; ring
    | Sum.inl (Sum.inr i) => mkA (fun y ↦ y i - 1) (LinearMap.proj (R := ℝ) i)
        ((continuous_apply i).sub continuous_const) fun p v ↦ by simp; ring
    | Sum.inr 0 => mkA (fun y ↦ ∑ i : ι, y i - (r : ℝ)) (∑ i : ι, LinearMap.proj (R := ℝ) i)
        ((continuous_sum_finset Finset.univ).sub continuous_const)
        fun p v ↦ by simp [Finset.sum_add_distrib]; ring
    | Sum.inr 1 => mkA (fun y ↦ (r : ℝ) - ∑ i : ι, y i) (-(∑ i : ι, LinearMap.proj (R := ℝ) i))
        (continuous_const.sub (continuous_sum_finset Finset.univ))
        fun p v ↦ by simp [Finset.sum_add_distrib]; ring
  have hP : hypersimplex ι r = {y : ι → ℝ | ∀ j, g j y ≤ 0} := by
    ext y; rw [mem_hypersimplex_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h0, h1, hsum⟩ j ↦ ?_, fun hall ↦ ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩⟩
    · rcases j with (i | i) | j₂
      · exact neg_nonpos.mpr (h0 i)
      · exact sub_nonpos.mpr (h1 i)
      · fin_cases j₂ <;> exact sub_nonpos.mpr (by linarith)
    · exact neg_nonpos.mp (hall (Sum.inl (Sum.inl i)))
    · exact sub_nonpos.mp (hall (Sum.inl (Sum.inr i)))
    · exact le_antisymm (sub_nonpos.mp (hall (Sum.inr 0))) (sub_nonpos.mp (hall (Sum.inr 1)))
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt g hP, mem_hypersimplex_iff]
  refine ⟨fun ⟨⟨_, _, hsum⟩, hlt⟩ ↦ ⟨fun i ↦ ⟨?_, ?_⟩, hsum⟩,
    fun ⟨h01, hsum⟩ ↦ ⟨⟨fun i ↦ (h01 i).1.le, fun i ↦ (h01 i).2.le, hsum⟩, fun j ↦ ?_⟩⟩
  · have hr_le : (r : ℕ∞) ≤ (Set.univ : Set ι).encard := by
      rw [encard_univ, ENat.card_eq_coe_fintype_card]; exact Nat.cast_le.mpr hr2.le
    obtain ⟨S, hiS, _, hSenc⟩ := exists_superset_subset_encard_eq (subset_univ ({i} : Set ι))
      (by rw [encard_singleton]; exact Nat.cast_le.mpr hr1) hr_le
    have hScard : S.ncard = r := by
      rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_inj] at hSenc; exact hSenc
    have hlt_i := hlt (Sum.inl (Sum.inl i)) ⟨baseIndicator S, mem_hypersimplex_iff.mpr
      ⟨fun u ↦ baseIndicator_nonneg S u, fun u ↦ baseIndicator_le_one S u,
        by rw [sum_baseIndicator, hScard]⟩,
      by simp [g, mkA, baseIndicator_apply_of_mem (hiS (mem_singleton i))]⟩
    simp only [g, mkA, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, neg_lt_zero] at hlt_i
    exact hlt_i
  · have hle : (r : ℕ∞) ≤ ((Finset.univ.erase i : Finset ι) : Set ι).encard := by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
      exact Nat.cast_le.mpr (by omega)
    obtain ⟨S, hSub, hSenc⟩ := exists_subset_encard_eq hle
    have hScard : S.ncard = r := by
      rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_inj] at hSenc; exact hSenc
    have hlt_i := hlt (Sum.inl (Sum.inr i)) ⟨baseIndicator S, mem_hypersimplex_iff.mpr
      ⟨fun u ↦ baseIndicator_nonneg S u, fun u ↦ baseIndicator_le_one S u,
        by rw [sum_baseIndicator, hScard]⟩,
      by simp [g, mkA,
        baseIndicator_apply_of_notMem fun hi ↦ (Finset.ne_of_mem_erase (hSub hi)) rfl]⟩
    simp only [g, mkA, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, sub_lt_zero] at hlt_i
    exact hlt_i
  · rcases j with (i | i) | j₂
    · intro _; simp only [g, mkA, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, neg_lt_zero]
      exact (h01 i).1
    · intro _; simp only [g, mkA, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, sub_lt_zero]
      exact (h01 i).2
    · fin_cases j₂ <;> rintro ⟨p, hp, hlt⟩
      · have hsp := (mem_hypersimplex_iff.mp hp).2.2
        simp only [g, mkA, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, hsp] at hlt
        linarith
      · have hsp := (mem_hypersimplex_iff.mp hp).2.2
        simp only [g, mkA, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, hsp] at hlt
        linarith

/-- For every split flacet `F` of a finite connected matroid `M`, the affine span of
`baseHullCube M ∩ flatHyperplane M F` is `(affineSpan ℝ (baseHullCube M)) ∩ flatHyperplane M F`. -/
theorem coe_affineSpan_baseHullCube_inter_flatHyperplane_eq (M : Matroid α)
    [M.Finite] [M.Connected] {F : Set α} (hF : IsSplitFlacet M F) :
    (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) : Set (M.E → ℝ)) =
      (affineSpan ℝ (baseHullCube M) : Set (M.E → ℝ)) ∩
        (flatHyperplane M F : Set (M.E → ℝ)) := by
  have _ : Fintype M.E := M.ground_finite.fintype
  have hFcard : 2 ≤ F.ncard := (isSplitFlacet_iff_two_le_ncard M hF.1).mp hF
  obtain ⟨g, hg⟩ := flatContinuousAffineMap M F
  obtain ⟨⟨x_hi, hx_hiΔ, hx_hi_gt⟩, ⟨x_lo, hx_loΔ, hx_lo_lt⟩⟩ :=
    exists_mem_hypersimplex_strict_halfspaces hF.1 hFcard
  have hcube : baseHullCube M = hypersimplex M.E M.rank :=
    baseHullCube_eq_hypersimplex_of_connected M
  have hzero : (flatHyperplane M F : Set (M.E → ℝ)) = {x | g x = 0} := by
    ext x; simp [mem_flatHyperplane_iff, hg, sub_eq_zero]
  rw [hzero]
  refine coe_affineSpan_inter_eq_zero (hcube ▸ convex_hypersimplex M.rank) g
    ⟨x_lo, hcube ▸ hx_loΔ, by rw [hg]; linarith⟩
    ⟨x_hi, hcube ▸ hx_hiΔ, by rw [hg]; linarith⟩

private lemma exists_split_interior_point (M : Matroid α) [M.Finite] [Fintype M.E]
    {F G : Set α} (hFE : F ⊆ M.E) (hGE : G ⊆ M.E)
    (hr_pos : 0 < M.rank) (hr_lt_E : M.rank < M.E.ncard)
    (hcard_univ : Fintype.card M.E = M.E.ncard)
    {t : ℝ}
    (htA : if (F ∩ G).ncard = 0 then t = 0 else 0 < t ∧ t < ((F ∩ G).ncard : ℝ))
    (htB : if (F \ G).ncard = 0 then t = (M.rk F : ℝ) else
      (M.rk F : ℝ) - ((F \ G).ncard : ℝ) < t ∧ t < (M.rk F : ℝ))
    (htC : if (G \ F).ncard = 0 then t = (M.rk G : ℝ) else
      (M.rk G : ℝ) - ((G \ F).ncard : ℝ) < t ∧ t < (M.rk G : ℝ))
    (htD : if (M.E \ (F ∪ G)).ncard = 0 then
        t = (M.rk F : ℝ) + (M.rk G : ℝ) - (M.rank : ℝ)
      else
        (M.rk F : ℝ) + (M.rk G : ℝ) - (M.rank : ℝ) < t ∧
          t < (M.rk F : ℝ) + (M.rk G : ℝ) + ((M.E \ (F ∪ G)).ncard : ℝ) - (M.rank : ℝ)) :
    ∃ x : M.E → ℝ, x ∈ (flatHyperplane M F : Set (M.E → ℝ)) ∧
      x ∈ (flatHyperplane M G : Set (M.E → ℝ)) ∧
      x ∈ intrinsicInterior ℝ (hypersimplex M.E M.rank) := by
  classical
  let FA : Finset M.E := groundFinset M (F ∩ G)
  let FB : Finset M.E := groundFinset M (F \ G)
  let FC : Finset M.E := groundFinset M (G \ F)
  let FD : Finset M.E := groundFinset M (M.E \ (F ∪ G))
  let r : ℝ := M.rank; let rF : ℝ := M.rk F; let rG : ℝ := M.rk G
  let a : ℝ := (F ∩ G).ncard; let b : ℝ := (F \ G).ncard
  let c : ℝ := (G \ F).ncard; let d : ℝ := (M.E \ (F ∪ G)).ncard
  let x : M.E → ℝ := fun e ↦ if e ∈ FA then t / a else if e ∈ FB then (rF - t) / b
    else if e ∈ FC then (rG - t) / c else (r - rF - rG + t) / d
  have hsum_piece : ∀ (S : Finset M.E) (n : ℕ) (num : ℝ),
      (S.card : ℝ) = (n : ℝ) → (∀ e ∈ S, x e = num / (n : ℝ)) →
      (if n = 0 then num = 0 else True) → ∑ e ∈ S, x e = num := by
    intro S n num hcard hval hn0
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hcard]
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte] at hn0; simp [h0, hn0]
    · exact mul_div_cancel₀ num (Nat.cast_ne_zero.mpr h0)
  have hsA : ∑ e ∈ FA, x e = t := hsum_piece FA (F ∩ G).ncard t
    (by exact_mod_cast card_groundFinset_eq M (inter_subset_left.trans hFE))
    (fun e he ↦ by simp [x, a, he])
    (by split_ifs with h0; simp only [h0, ↓reduceIte] at htA; exact htA)
  have hsB : ∑ e ∈ FB, x e = rF - t := hsum_piece FB (F \ G).ncard (rF - t)
    (by exact_mod_cast card_groundFinset_eq M (sdiff_subset.trans hFE))
    (fun e he ↦ by
      have hnA : e ∉ FA := fun h ↦
        ((mem_groundFinset_iff (F := F \ G)).mp he).2 ((mem_groundFinset_iff (F := F ∩ G)).mp h).2
      simp [x, b, hnA, he])
    (by split_ifs with h0; simp only [h0, ↓reduceIte] at htB; dsimp only [rF]; linarith)
  have hsC : ∑ e ∈ FC, x e = rG - t := hsum_piece FC (G \ F).ncard (rG - t)
    (by exact_mod_cast card_groundFinset_eq M (sdiff_subset.trans hGE))
    (fun e he ↦ by
      have hnA : e ∉ FA := fun h ↦
        ((mem_groundFinset_iff (F := G \ F)).mp he).2 ((mem_groundFinset_iff (F := F ∩ G)).mp h).1
      have hnB : e ∉ FB := fun h ↦
        ((mem_groundFinset_iff (F := G \ F)).mp he).2 ((mem_groundFinset_iff (F := F \ G)).mp h).1
      simp [x, c, hnA, hnB, he])
    (by split_ifs with h0; simp only [h0, ↓reduceIte] at htC; dsimp only [rG]; linarith)
  have hsD : ∑ e ∈ FD, x e = r - rF - rG + t := hsum_piece FD (M.E \ (F ∪ G)).ncard
    (r - rF - rG + t) (by exact_mod_cast card_groundFinset_eq M sdiff_subset)
    (fun e he ↦ by
      have he' := ((mem_groundFinset_iff (F := M.E \ (F ∪ G))).mp he).2
      have hnA : e ∉ FA := fun h ↦ he' (Or.inl ((mem_groundFinset_iff (F := F ∩ G)).mp h).1)
      have hnB : e ∉ FB := fun h ↦ he' (Or.inl ((mem_groundFinset_iff (F := F \ G)).mp h).1)
      have hnC : e ∉ FC := fun h ↦ he' (Or.inr ((mem_groundFinset_iff (F := G \ F)).mp h).1)
      simp [x, d, hnA, hnB, hnC])
    (by split_ifs with h0; simp only [h0, ↓reduceIte] at htD; dsimp only [r, rF, rG]; linarith)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_flatHyperplane_iff]
    have hpart : groundFinset M F = FA ∪ FB := by
      ext e; simp only [FA, FB, Finset.mem_union, mem_groundFinset_iff, mem_inter_iff, mem_sdiff]
      tauto
    rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ((mem_groundFinset_iff (F := F \ G)).mp h2).2
        ((mem_groundFinset_iff (F := F ∩ G)).mp h1).2), hsA, hsB]; dsimp only [rF]; ring
  · rw [SetLike.mem_coe, mem_flatHyperplane_iff]
    have hpart : groundFinset M G = FA ∪ FC := by
      ext e; simp only [FA, FC, Finset.mem_union, mem_groundFinset_iff, mem_inter_iff, mem_sdiff]
      tauto
    rw [hpart, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ((mem_groundFinset_iff (F := G \ F)).mp h2).2
        ((mem_groundFinset_iff (F := F ∩ G)).mp h1).1), hsA, hsC]; dsimp only [rG]; ring
  · rw [mem_intrinsicInterior_hypersimplex_iff (by omega) (hcard_univ ▸ hr_lt_E)]
    refine ⟨fun e ↦ ?_, ?_⟩
    · dsimp only [x]; split_ifs with h1 h2 h3
      · have ha0 : (F ∩ G).ncard ≠ 0 := fun h0 ↦ by
          have : FA = ∅ := Finset.card_eq_zero.mp
            (by rw [card_groundFinset_eq M (inter_subset_left.trans hFE), h0])
          simp [this] at h1
        simp only [ha0, ↓reduceIte] at htA
        have ha_pos : 0 < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
        exact ⟨div_pos htA.1 ha_pos, (div_lt_one ha_pos).mpr htA.2⟩
      · have hb0 : (F \ G).ncard ≠ 0 := fun h0 ↦ by
          have : FB = ∅ := Finset.card_eq_zero.mp
            (by rw [card_groundFinset_eq M (sdiff_subset.trans hFE), h0])
          simp [this] at h2
        simp only [hb0, ↓reduceIte] at htB
        have hb_pos : 0 < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
        exact ⟨div_pos (by linarith [htB.2]) hb_pos,
          (div_lt_one hb_pos).mpr (by linarith [htB.1])⟩
      · have hc0 : (G \ F).ncard ≠ 0 := fun h0 ↦ by
          have : FC = ∅ := Finset.card_eq_zero.mp
            (by rw [card_groundFinset_eq M (sdiff_subset.trans hGE), h0])
          simp [this] at h3
        simp only [hc0, ↓reduceIte] at htC
        have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
        exact ⟨div_pos (by linarith [htC.2]) hc_pos,
          (div_lt_one hc_pos).mpr (by linarith [htC.1])⟩
      · have heFD : e ∈ FD := by
          have heE := e.2
          simp only [FA, FB, FC, FD, mem_groundFinset_iff, mem_inter_iff, mem_sdiff, mem_union] at *
          tauto
        have hd0 : (M.E \ (F ∪ G)).ncard ≠ 0 := fun h0 ↦ by
          have : FD = ∅ := Finset.card_eq_zero.mp
            (by rw [card_groundFinset_eq M sdiff_subset, h0])
          simp [this] at heFD
        simp only [hd0, ↓reduceIte] at htD
        have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
        exact ⟨div_pos (by linarith [htD.1]) hd_pos,
          (div_lt_one hd_pos).mpr (by linarith [htD.2])⟩
    · have hpart : Finset.univ = FA ∪ (FB ∪ (FC ∪ FD)) := by
        ext e; simp only [Finset.mem_univ, Finset.mem_union, FA, FB, FC, FD, mem_groundFinset_iff,
          mem_inter_iff, mem_sdiff, mem_union, true_iff]
        by_cases hf : e.1 ∈ F <;> by_cases hg : e.1 ∈ G <;> simp [hf, hg, e.2]
      have hd1 : Disjoint FA (FB ∪ (FC ∪ FD)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_union, FA, FB, FC, FD, mem_groundFinset_iff, mem_inter_iff,
          mem_sdiff, mem_union] at h1 h2; tauto
      have hd2 : Disjoint FB (FC ∪ FD) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_union, FB, FC, FD, mem_groundFinset_iff, mem_sdiff,
          mem_union] at h1 h2; tauto
      have hd3 : Disjoint FC FD := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [FC, FD, mem_groundFinset_iff, mem_sdiff, mem_union] at h1 h2; tauto
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3,
        hsA, hsB, hsC, hsD]; dsimp only [r]; ring

private lemma rk_lt_rk_add_ncard_sdiff_of_connected {M : Matroid α} [M.Finite]
    {F G : Set α} (hFflat : M.IsFlat F) (hGflat : M.IsFlat G) (hFG : F ≠ G)
    (hconnF : (M ↾ F).Connected) (hFcard : 2 ≤ F.ncard) :
    M.rk F < M.rk G + (F \ G).ncard := by
  have hFE : F ⊆ M.E := hFflat.subset_ground
  have hGE : G ⊆ M.E := hGflat.subset_ground
  by_cases hGF : G ⊆ F
  · obtain ⟨e, heF, heG⟩ := exists_of_ssubset (hGF.ssubset_of_ne (Ne.symm hFG))
    have hnot_sep : ¬ (M ↾ F).IsSeparator {e} := fun hsep ↦
      hsep.eq_empty_or_eq_ground.elim (singleton_ne_empty e) fun h1 ↦ by
        rw [restrict_ground_eq] at h1; rw [← h1, ncard_singleton] at hFcard; omega
    have hrk_s : (M ↾ F).rk {e} + (M ↾ F).rk ((M ↾ F).E \ {e}) ≠ (M ↾ F).rank := fun heq ↦
      hnot_sep (isSeparator_iff_rk_add_rk_compl_eq_rank.mpr
        ⟨by rw [restrict_ground_eq]; exact singleton_subset_iff.mpr heF, heq⟩)
    rw [restrict_ground_eq, restrict_rk_eq', restrict_rk_eq', ← rk_ground, restrict_ground_eq,
      restrict_rk_eq', inter_self, inter_eq_self_of_subset_left (singleton_subset_iff.mpr heF),
      inter_eq_self_of_subset_left sdiff_subset] at hrk_s
    have hsm1 := M.rk_submod {e} (F \ {e})
    rw [singleton_union, insert_sdiff_singleton, insert_eq_of_mem heF,
      show ({e} ∩ (F \ {e}) : Set α) = ∅ by ext a; simp, rk_empty, zero_add] at hsm1
    have hrk_e : M.rk {e} ≤ 1 := by
      simpa using rk_le_ncard (M := M) (X := {e}) (finite_singleton e)
    have hrk_del : M.rk (F \ {e}) = M.rk F := by
      have := M.rk_mono (sdiff_subset : F \ {e} ⊆ F); omega
    have hsm2 := M.rk_submod G ((F \ G) \ {e})
    have hun : G ∪ ((F \ G) \ {e}) = F \ {e} := by
      ext a; simp only [mem_union, mem_sdiff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun haG ↦ ⟨hGF haG, fun h ↦ heG (h ▸ haG)⟩)
        (fun ⟨⟨haF, _⟩, hne⟩ ↦ ⟨haF, hne⟩),
        fun ⟨haF, hne⟩ ↦ (em (a ∈ G)).elim Or.inl fun hnG ↦ Or.inr ⟨⟨haF, hnG⟩, hne⟩⟩
    have hdj0 : G ∩ ((F \ G) \ {e}) = ∅ := by ext a; simp; tauto
    rw [hun, hdj0, rk_empty, zero_add] at hsm2
    have hle_c := rk_le_ncard (M := M) (X := (F \ G) \ {e}) ((M.set_finite F hFE).sdiff.sdiff)
    have hc1 := ncard_sdiff_singleton_add_one (⟨heF, heG⟩ : e ∈ F \ G) (M.set_finite F hFE).sdiff
    omega
  · have hsm := M.rk_submod (F ∩ G) (F \ G)
    rw [inter_union_sdiff F G, show (F ∩ G) ∩ (F \ G) = ∅ by ext a; simp, rk_empty, zero_add]
      at hsm
    have hlt := isFlat_rk_lt_of_ssubset (hFflat.inter hGflat) hGE
      (inter_subset_right.ssubset_of_ne fun heq ↦ hGF (inter_eq_right.mp heq))
    have hle_c := rk_le_ncard (M := M) (X := F \ G) (M.set_finite F hFE).sdiff
    omega

/-- **Proposition 5 ( )**: for distinct split flacets `F` and
`G` of a finite connected matroid `M`, the `F`- and `G`-hyperplanes are compatible with respect to
`baseHullCube M` if and only if `(F ∩ G).ncard + M.rank ≤ M.rk F + M.rk G`. -/
theorem areCompatibleSplitHyperplanes_iff_ncard_inter_le (M : Matroid α)
    [M.Finite] [M.Connected] {F G : Set α}
    (hF : IsSplitFlacet M F) (hG : IsSplitFlacet M G) (hFG : F ≠ G) :
    AreCompatibleSplitHyperplanes (baseHullCube M) (flatHyperplane M F) (flatHyperplane M G) ↔
      (F ∩ G).ncard + M.rank ≤ M.rk F + M.rk G := by
  have hfinE : Fintype M.E := M.ground_finite.fintype
  classical
  have hcube : baseHullCube M = hypersimplex M.E M.rank :=
    baseHullCube_eq_hypersimplex_of_connected M
  obtain ⟨⟨hFflat, hrF_pos, hFneE⟩, hconnF, _⟩ :=
    (isFlacet_iff_isProperFlat_connected M F).mp hF.1
  obtain ⟨⟨hGflat, hrG_pos, hGneE⟩, hconnG, _⟩ :=
    (isFlacet_iff_isProperFlat_connected M G).mp hG.1
  have hFE : F ⊆ M.E := hFflat.subset_ground
  have hGE : G ⊆ M.E := hGflat.subset_ground
  have hFne : F.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0, rk_empty] at hrF_pos; omega
  have hGne : G.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
    rw [h0, rk_empty] at hrG_pos; omega
  have hrF_lt_r : M.rk F < M.rank := by
    rw [← rk_ground]; exact isFlat_rk_lt_of_ssubset hFflat Subset.rfl (hFE.ssubset_of_ne hFneE)
  have hrG_lt_r : M.rk G < M.rank := by
    rw [← rk_ground]; exact isFlat_rk_lt_of_ssubset hGflat Subset.rfl (hGE.ssubset_of_ne hGneE)
  have hcard_univ : Fintype.card M.E = M.E.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hrF_lt_F : M.rk F < F.ncard :=
    isCyclic_rk_lt_ncard_of_nonempty ((isSplitFlacet_iff_isCyclic M hF.1).mp hF) hFne
  have hrG_lt_G : M.rk G < G.ncard :=
    isCyclic_rk_lt_ncard_of_nonempty ((isSplitFlacet_iff_isCyclic M hG.1).mp hG) hGne
  have hr_lt_E : M.rank < M.E.ncard := by
    have := M.rank_le_rk_add_rk_compl F
    have := rk_le_ncard (M := M) (X := M.E \ F) M.ground_finite.sdiff
    have := ncard_sdiff_add_ncard_of_subset hFE M.ground_finite; omega
  rw [areCompatibleSplitHyperplanes_iff, hcube, disjoint_left]
  refine ⟨fun hdisj ↦ ?_, fun hle x ⟨hxF, hxG⟩ hxint ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    let r : ℝ := M.rank; let rF : ℝ := M.rk F; let rG : ℝ := M.rk G
    let a : ℝ := (F ∩ G).ncard; let b : ℝ := (F \ G).ncard
    let c : ℝ := (G \ F).ncard; let d : ℝ := (M.E \ (F ∪ G)).ncard
    have hab : (F ∩ G).ncard + (F \ G).ncard = F.ncard :=
      ncard_inter_add_ncard_sdiff_eq_ncard F G (M.set_finite F hFE)
    have hac : (F ∩ G).ncard + (G \ F).ncard = G.ncard := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard G F (M.set_finite G hGE)
      rwa [inter_comm] at this
    have hsubF := M.rank_le_rk_add_rk_compl F
    have hneF := rk_add_rk_compl_ne_of_connected hFE hFne hFneE
    have hsubG := M.rank_le_rk_add_rk_compl G
    have hneG := rk_add_rk_compl_ne_of_connected hGE hGne hGneE
    have hrk_EF_le : M.rk (M.E \ F) ≤ (M.E \ F).ncard := rk_le_ncard M.ground_finite.sdiff
    have hrk_EG_le : M.rk (M.E \ G) ≤ (M.E \ G).ncard := rk_le_ncard M.ground_finite.sdiff
    have hEF_card : (M.E \ F).ncard = (G \ F).ncard + (M.E \ (F ∪ G)).ncard := by
      have := ncard_sdiff_add_ncard_of_subset hFE M.ground_finite
      have := ncard_sdiff_add_ncard_of_subset (union_subset hFE hGE) M.ground_finite
      have h3 := ncard_sdiff_add_ncard_of_subset (subset_union_left : F ⊆ F ∪ G)
        ((M.set_finite F hFE).union (M.set_finite G hGE))
      rw [show (F ∪ G) \ F = G \ F by tauto_set] at h3; omega
    have hEG_card : (M.E \ G).ncard = (F \ G).ncard + (M.E \ (F ∪ G)).ncard := by
      have := ncard_sdiff_add_ncard_of_subset hGE M.ground_finite
      have := ncard_sdiff_add_ncard_of_subset (union_subset hFE hGE) M.ground_finite
      have h3 := ncard_sdiff_add_ncard_of_subset (subset_union_right : G ⊆ F ∪ G)
        ((M.set_finite F hFE).union (M.set_finite G hGE))
      rw [show (F ∪ G) \ G = F \ G by tauto_set] at h3; omega
    have hsub_FG_strict : M.rank + 1 ≤ M.rk F + M.rk G + (M.E \ (F ∪ G)).ncard := by
      have hsm := M.rk_submod (G \ F) (M.E \ (F ∪ G))
      rw [show (G \ F) ∪ (M.E \ (F ∪ G)) = M.E \ F by tauto_set] at hsm
      have := M.rk_mono (sdiff_subset : G \ F ⊆ G)
      have := rk_le_ncard (M := M) (X := M.E \ (F ∪ G)) M.ground_finite.sdiff; omega
    have hrF_lt_FG_b : M.rk F < M.rk G + (F \ G).ncard :=
      rk_lt_rk_add_ncard_sdiff_of_connected hFflat hGflat hFG hconnF
        ((isSplitFlacet_iff_two_le_ncard M hF.1).mp hF)
    have hrG_lt_FG_c : M.rk G < M.rk F + (G \ F).ncard :=
      rk_lt_rk_add_ncard_sdiff_of_connected hGflat hFflat hFG.symm hconnG
        ((isSplitFlacet_iff_two_le_ncard M hG.1).mp hG)
    have hrF_posR : (0 : ℝ) < rF := Nat.cast_pos.mpr hrF_pos
    have hrG_posR : (0 : ℝ) < rG := Nat.cast_pos.mpr hrG_pos
    have hrF_lt_ab : rF < a + b := by
      dsimp only [rF, a, b]; exact_mod_cast (by omega : M.rk F < _)
    have hrG_lt_ac : rG < a + c := by
      dsimp only [rG, a, c]; exact_mod_cast (by omega : M.rk G < _)
    have hrF_lt_rR : rF < r := Nat.cast_lt.mpr hrF_lt_r
    have hrG_lt_rR : rG < r := Nat.cast_lt.mpr hrG_lt_r
    have hr_lt_Fcd : r < rF + c + d := by
      dsimp only [r, rF, c, d]; exact_mod_cast (by omega : M.rank < _)
    have hr_lt_Gbd : r < rG + b + d := by
      dsimp only [r, rG, b, d]; exact_mod_cast (by omega : M.rank < _)
    have hrF_lt_Gb : rF < rG + b := by dsimp only [rF, rG, b]; exact_mod_cast hrF_lt_FG_b
    have hrG_lt_Fc : rG < rF + c := by dsimp only [rG, rF, c]; exact_mod_cast hrG_lt_FG_c
    have hnotR : rF + rG < a + r := by dsimp only [rF, rG, a, r]; exact_mod_cast hnot
    have hU4_pos : 0 < rF + rG + d - r := by
      have : r + 1 ≤ rF + rG + d := by dsimp only [r, rF, rG, d]; exact_mod_cast hsub_FG_strict
      linarith
    have hex_t : ∃ t : ℝ,
        (if (F ∩ G).ncard = 0 then t = 0 else 0 < t ∧ t < a) ∧
        (if (F \ G).ncard = 0 then t = rF else rF - b < t ∧ t < rF) ∧
        (if (G \ F).ncard = 0 then t = rG else rG - c < t ∧ t < rG) ∧
        (if (M.E \ (F ∪ G)).ncard = 0 then t = rF + rG - r else
          rF + rG - r < t ∧ t < rF + rG + d - r) := by
      by_cases ha0 : (F ∩ G).ncard = 0
      · have haR : a = 0 := by simp [a, ha0]
        rw [haR, zero_add] at hnotR hrF_lt_ab hrG_lt_ac
        have hb_ne : (F \ G).ncard ≠ 0 := by omega
        have hc_ne : (G \ F).ncard ≠ 0 := by omega
        have hd_ne : (M.E \ (F ∪ G)).ncard ≠ 0 := by omega
        refine ⟨0, by simp [ha0], ?_, ?_, ?_⟩
        · simp only [hb_ne, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
        · simp only [hc_ne, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
        · simp only [hd_ne, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
      · have haR : 0 < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
        by_cases hb0 : (F \ G).ncard = 0
        · have hbR : b = 0 := by simp [b, hb0]
          rw [hbR, add_zero] at hrF_lt_ab hrF_lt_Gb hr_lt_Gbd
          have hc_ne : (G \ F).ncard ≠ 0 := fun hc0 ↦ hFG (Subset.antisymm
            (sdiff_eq_empty.mp ((ncard_eq_zero (M.set_finite F hFE).sdiff).mp hb0))
            (sdiff_eq_empty.mp ((ncard_eq_zero (M.set_finite G hGE).sdiff).mp hc0)))
          have hd_ne : (M.E \ (F ∪ G)).ncard ≠ 0 := by omega
          refine ⟨rF, ?_, by simp [hb0], ?_, ?_⟩
          · simp only [ha0, ↓reduceIte]; exact ⟨hrF_posR, hrF_lt_ab⟩
          · simp only [hc_ne, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
          · simp only [hd_ne, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
        · by_cases hc0 : (G \ F).ncard = 0
          · have hcR : c = 0 := by simp [c, hc0]
            rw [hcR, add_zero] at hrG_lt_ac hrG_lt_Fc hr_lt_Fcd
            have hd_ne : (M.E \ (F ∪ G)).ncard ≠ 0 := by omega
            refine ⟨rG, ?_, ?_, by simp [hc0], ?_⟩
            · simp only [ha0, ↓reduceIte]; exact ⟨hrG_posR, hrG_lt_ac⟩
            · simp only [hb0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
            · simp only [hd_ne, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
          · by_cases hd0 : (M.E \ (F ∪ G)).ncard = 0
            · have hdR : d = 0 := by simp [d, hd0]
              rw [hdR, add_zero] at hr_lt_Fcd hr_lt_Gbd
              refine ⟨rF + rG - r, ?_, ?_, ?_, by simp [hd0]⟩
              · simp only [ha0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
              · simp only [hb0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
              · simp only [hc0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
            · have hbR : 0 < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
              have hcR : 0 < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
              have hdR : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
              let L : ℝ := max (max 0 (rF - b)) (max (rG - c) (rF + rG - r))
              let U : ℝ := min (min a rF) (min rG (rF + rG + d - r))
              have hLU : L < U := lt_min
                (lt_min (max_lt (max_lt haR (by linarith)) (max_lt (by linarith) (by linarith)))
                  (max_lt (max_lt hrF_posR (by linarith)) (max_lt (by linarith) (by linarith))))
                (lt_min
                  (max_lt (max_lt hrG_posR (by linarith)) (max_lt (by linarith) (by linarith)))
                  (max_lt (max_lt (by linarith) (by linarith))
                    (max_lt (by linarith) (by linarith))))
              have hL0 : 0 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
              have hLb : rF - b ≤ L := (le_max_right _ _).trans (le_max_left _ _)
              have hLc : rG - c ≤ L := (le_max_left _ _).trans (le_max_right _ _)
              have hLd : rF + rG - r ≤ L := (le_max_right _ _).trans (le_max_right _ _)
              have hUa : U ≤ a := (min_le_left _ _).trans (min_le_left _ _)
              have hUb : U ≤ rF := (min_le_left _ _).trans (min_le_right _ _)
              have hUc : U ≤ rG := (min_le_right _ _).trans (min_le_left _ _)
              have hUd : U ≤ rF + rG + d - r := (min_le_right _ _).trans (min_le_right _ _)
              refine ⟨(L + U) / 2, ?_, ?_, ?_, ?_⟩
              · simp only [ha0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
              · simp only [hb0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
              · simp only [hc0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
              · simp only [hd0, ↓reduceIte]; exact ⟨by linarith, by linarith⟩
    obtain ⟨t, htA, htB, htC, htD⟩ := hex_t
    obtain ⟨x, hxF, hxG, hx_int⟩ := exists_split_interior_point M hFE hGE (by omega) hr_lt_E
      hcard_univ htA htB htC htD
    exact hdisj ⟨hxF, hxG⟩ hx_int
  · rw [mem_intrinsicInterior_hypersimplex_iff (by omega) (hcard_univ ▸ hr_lt_E)] at hxint
    rw [SetLike.mem_coe, mem_flatHyperplane_iff] at hxF hxG
    let FA : Finset M.E := groundFinset M (F ∩ G)
    let FB : Finset M.E := groundFinset M (F \ G)
    let FC : Finset M.E := groundFinset M (G \ F)
    let FD : Finset M.E := groundFinset M (M.E \ (F ∪ G))
    have hF_part : groundFinset M F = FA ∪ FB := by
      ext e; simp only [FA, FB, Finset.mem_union, mem_groundFinset_iff, mem_inter_iff, mem_sdiff]
      tauto
    have hF_dj : Disjoint FA FB := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ((mem_groundFinset_iff (F := F \ G)).mp h2).2
        ((mem_groundFinset_iff (F := F ∩ G)).mp h1).2
    have hG_part : groundFinset M G = FA ∪ FC := by
      ext e; simp only [FA, FC, Finset.mem_union, mem_groundFinset_iff, mem_inter_iff, mem_sdiff]
      tauto
    have hG_dj : Disjoint FA FC := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ((mem_groundFinset_iff (F := G \ F)).mp h2).2
        ((mem_groundFinset_iff (F := F ∩ G)).mp h1).1
    have hU_part : Finset.univ = FA ∪ (FB ∪ (FC ∪ FD)) := by
      ext e; simp only [Finset.mem_univ, Finset.mem_union, FA, FB, FC, FD, mem_groundFinset_iff,
        mem_inter_iff, mem_sdiff, mem_union, true_iff]
      by_cases hf : e.1 ∈ F <;> by_cases hg : e.1 ∈ G <;> simp [hf, hg, e.2]
    have hd1 : Disjoint FA (FB ∪ (FC ∪ FD)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_union, FA, FB, FC, FD, mem_groundFinset_iff, mem_inter_iff,
        mem_sdiff, mem_union] at h1 h2; tauto
    have hd2 : Disjoint FB (FC ∪ FD) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_union, FB, FC, FD, mem_groundFinset_iff, mem_sdiff,
        mem_union] at h1 h2; tauto
    have hd3 : Disjoint FC FD := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [FC, FD, mem_groundFinset_iff, mem_sdiff, mem_union] at h1 h2; tauto
    have hsumF : ∑ e ∈ FA, x e + ∑ e ∈ FB, x e = (M.rk F : ℝ) := by
      rw [← Finset.sum_union hF_dj, ← hF_part, hxF]
    have hsumG : ∑ e ∈ FA, x e + ∑ e ∈ FC, x e = (M.rk G : ℝ) := by
      rw [← Finset.sum_union hG_dj, ← hG_part, hxG]
    have hsumU : ∑ e ∈ FA, x e + ∑ e ∈ FB, x e + ∑ e ∈ FC, x e + ∑ e ∈ FD, x e =
        (M.rank : ℝ) := by
      have h1 := hxint.2
      rw [hU_part, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3] at h1
      linarith
    have hle_A : ∑ e ∈ FA, x e ≤ ((F ∩ G).ncard : ℝ) := by
      rw [← card_groundFinset_eq M (inter_subset_left.trans hFE)]
      simpa [FA] using Finset.sum_le_sum fun e (_ : e ∈ FA) ↦ (hxint.1 e).2.le
    have hnonneg_D : (0 : ℝ) ≤ ∑ e ∈ FD, x e :=
      Finset.sum_nonneg fun e _ ↦ (hxint.1 e).1.le
    have hleR : ((F ∩ G).ncard : ℝ) + (M.rank : ℝ) ≤ (M.rk F : ℝ) + (M.rk G : ℝ) := by
      exact_mod_cast hle
    have hA_eq : ∑ e ∈ FA, x e = ((F ∩ G).ncard : ℝ) := by linarith
    have hD_eq : ∑ e ∈ FD, x e = 0 := by linarith
    have hFG_empty : F ∩ G = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hne
      let ez : M.E := ⟨z, hFE hz.1⟩
      have hez : ez ∈ FA := mem_groundFinset_iff.mpr hz
      have hlt_sum : ∑ e ∈ FA, x e < (FA.card : ℝ) := by
        have h1_sum : (FA.card : ℝ) = ∑ e ∈ FA, (1 : ℝ) := by simp
        rw [h1_sum, ← Finset.add_sum_erase FA x hez,
          ← Finset.add_sum_erase FA (fun _ ↦ (1 : ℝ)) hez]
        have hrest : ∑ e ∈ FA.erase ez, x e ≤ ∑ e ∈ FA.erase ez, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ (hxint.1 e).2.le
        linarith [(hxint.1 ez).2]
      rw [card_groundFinset_eq M (inter_subset_left.trans hFE)] at hlt_sum
      linarith
    have hUnion_eq : F ∪ G = M.E := by
      by_contra hne
      obtain ⟨z, hz⟩ :=
        sdiff_nonempty.mpr fun hsub ↦ hne (Subset.antisymm (union_subset hFE hGE) hsub)
      let ez : M.E := ⟨z, hz.1⟩
      have hez : ez ∈ FD := mem_groundFinset_iff.mpr hz
      have hpos_sum : (0 : ℝ) < ∑ e ∈ FD, x e := by
        rw [← Finset.add_sum_erase FD x hez]
        have hrest : (0 : ℝ) ≤ ∑ e ∈ FD.erase ez, x e :=
          Finset.sum_nonneg fun e _ ↦ (hxint.1 e).1.le
        linarith [(hxint.1 ez).1]
      linarith
    have hG_compl : G = M.E \ F := by
      ext z; simp only [mem_sdiff]
      refine ⟨fun hzG ↦ ⟨hGE hzG, fun hzF ↦ ?_⟩, fun ⟨hzE, hnF⟩ ↦ ?_⟩
      · have : z ∈ F ∩ G := ⟨hzF, hzG⟩; simp [hFG_empty] at this
      · rw [← hUnion_eq] at hzE; exact hzE.resolve_left hnF
    have hcard0 : ((F ∩ G).ncard : ℝ) = 0 := by simp [hFG_empty]
    have hrk_sumR : (M.rk F : ℝ) + (M.rk (M.E \ F) : ℝ) = (M.rank : ℝ) := by
      rw [← hG_compl]; linarith
    exact rk_add_rk_compl_ne_of_connected hFE hFne hFneE (by exact_mod_cast hrk_sumR)

end CompatibilityCharacterization

end Papers.arxiv_2202_04371
