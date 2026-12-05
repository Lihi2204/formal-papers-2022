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

public import Papers.arxiv_2202_04371.ExcludedMinorElem
public import Papers.arxiv_2202_04371.FlacetCharacterization
public import Papers.arxiv_2202_04371.SplitExcludedMinors

/-!
# Connected-Component and Direct-Sum Structure of Split Matroids

This module formalizes the connected-component and direct-sum characterization of finite split
matroids used in Section 5.1 (, Joswig–Schröter Proposition 15 / Cameron–Mayhew
Proposition 2.7) of Bérczi, Király, Schwarcz, Yamaguchi, and Yokoi, *"Hypergraph characterization
of split matroids"* (`arXiv:2202.04371`), together with the fact that every finite elementary
split matroid is a split matroid:

1. **Uniform vs. non-uniform split flacets** (`isHyperplaneSplitMatroid_of_isUniform`,
   `exists_isSplitFlacet_of_connected_not_isUniform`): every finite uniform matroid is a split
   matroid, and every finite connected non-uniform matroid admits at least one split flacet.
2. **Separator localization of split flacets**
   (`isSplitFlacet_union_loops_of_isSeparator_left`, `exists_connectedComponent_isSplitFlacet`):
   every split flacet of a finite matroid `M` lies in a single connected component
   `C ∈ M.connectedComponents`, and split flacets of `M ↾ C` lift to split flacets of `M`.
3. **Component and direct-sum characterization**
   (`isHyperplaneSplitMatroid_iff_forall_connectedComponents`, `isHyperplaneSplitMatroid_sum_iff`,
   `IsElementarySplit.isHyperplaneSplitMatroid`): a finite matroid is a split matroid if and only
   if every connected component is a split matroid and at most one connected component is
   non-uniform; in particular, every finite elementary split matroid is a split matroid.

## Main declarations

- `isHyperplaneSplitMatroid_of_isUniform`, `exists_isSplitFlacet_of_connected_not_isUniform`
- `isSplitFlacet_union_loops_of_isSeparator_left`, `exists_connectedComponent_isSplitFlacet`
- `isHyperplaneSplitMatroid_iff_forall_connectedComponents`, `isHyperplaneSplitMatroid_sum_iff`
- `IsElementarySplit.isHyperplaneSplitMatroid`

## Source correspondence

In `split.tex`:
- Line 382 (, Joswig–Schröter Proposition 15 / Cameron–Mayhew Proposition 2.7):
  `isHyperplaneSplitMatroid_iff_forall_connectedComponents`, `isHyperplaneSplitMatroid_sum_iff`,
  `IsElementarySplit.isHyperplaneSplitMatroid`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Filter Topology Convex Matroid

section ComponentStructure

variable {α β : Type*}

/-- Every finite uniform matroid is a split matroid (since it has no split flacets). -/
theorem isHyperplaneSplitMatroid_of_isUniform {M : Matroid α} [M.Finite] (hM : IsUniform M) :
    IsHyperplaneSplitMatroid M :=
  isHyperplaneSplitMatroid_iff.mpr fun F _ hF _ _ ↦ False.elim (isUniform_not_isSplitFlacet hM F hF)

/-- Every finite connected non-uniform matroid has at least one split flacet. -/
theorem exists_isSplitFlacet_of_connected_not_isUniform (M : Matroid α) [M.Finite] [M.Connected]
    (hnot : ¬ IsUniform M) : ∃ F, IsSplitFlacet M F := by
  have hne : M ≠ unifOn M.E M.rank := by rwa [isUniform_def] at hnot
  have hex : ∃ I ⊆ M.E, I.ncard ≤ M.rank ∧ ¬ M.Indep I := by
    by_contra hall; push Not at hall
    apply hne; refine ext_indep rfl fun I hIE ↦ ?_
    rw [unifOn_indep_iff, (M.set_finite I hIE).encard_eq_coe, ← ncard_def, Nat.cast_le,
      and_iff_right hIE]
    exact ⟨fun hI ↦ by rw [← hI.rk_eq_ncard]; exact M.rk_le_rank I, fun hle ↦ hall I hIE hle⟩
  obtain ⟨I, hIE, hIcard, hnotI⟩ := hex
  have hrank_le : M.rank ≤ M.E.ncard := by rw [← rk_ground]; exact rk_le_ncard M.ground_finite
  have hIenc : I.encard ≤ (M.rank : ℕ∞) := by
    rw [(M.set_finite I hIE).encard_eq_coe, ← ncard_def]; exact_mod_cast hIcard
  have hrank_enc : (M.rank : ℕ∞) ≤ M.E.encard := by
    rw [M.ground_finite.encard_eq_coe]; exact_mod_cast hrank_le
  obtain ⟨K, hIK, hKE, hKenc⟩ := Set.exists_superset_subset_encard_eq hIE hIenc hrank_enc
  have hKcard : K.ncard = M.rank := by rw [ncard_def, hKenc]; rfl
  have hnotK : ¬ M.Indep K := fun hK ↦ hnotI (hK.subset hIK)
  obtain ⟨F, hF, hlt⟩ := exists_isFlacet_rk_lt_of_not_indep M hKE hKcard hnotK
  have hFpos := (isFlacet_pos_rk_and_ne_ground hF).1
  have hFle : (K ∩ F).ncard ≤ F.ncard :=
    ncard_le_ncard inter_subset_right (M.set_finite F hF.subset_ground)
  exact ⟨F, (isSplitFlacet_iff_two_le_ncard M hF).mpr (by omega)⟩

private lemma flatFace_ground_eq_basePolytope (K : Matroid α) [K.Finite] :
    flatFace K K.E = (K.restrictSubtype K.E).basePolytope := by
  let _ : Fintype K.E := K.ground_finite.fintype
  ext x; rw [mem_flatFace_iff]; refine and_iff_left_of_imp fun hx ↦ ?_
  rw [show groundFinset K K.E = Finset.univ by ext e; simp [e.2], rk_ground,
    ← restrictSubtype_rank_eq K]
  exact sum_eq_rank_of_mem_basePolytope hx

private lemma flatFace_empty_eq_basePolytope (K : Matroid α) [K.Finite] :
    flatFace K ∅ = (K.restrictSubtype K.E).basePolytope := by
  let _ : Fintype K.E := K.ground_finite.fintype
  ext x; rw [mem_flatFace_iff]; refine and_iff_left_of_imp fun _ ↦ ?_
  have h0 : groundFinset K ∅ = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by simp at he
  rw [h0, Finset.sum_empty, rk_empty, Nat.cast_zero]

private lemma basePolytope_restrictSubtype_nonempty (K : Matroid α) :
    ((K.restrictSubtype K.E).basePolytope).Nonempty := by
  obtain ⟨B, hB⟩ := K.exists_isBase
  refine ⟨baseIndicator ((↑) ⁻¹' B), subset_convexHull ℝ _ ⟨(↑) ⁻¹' B, ?_, rfl⟩⟩
  change (K.restrictSubtype K.E).IsBase ((↑) ⁻¹' B)
  rw [restrictSubtype_ground_isBase_iff,
    image_preimage_eq_iff.mpr (by simpa using hB.subset_ground)]
  exact hB

private lemma baseHullCube_nonempty (K : Matroid α) :
    (baseHullCube K).Nonempty :=
  (basePolytope_restrictSubtype_nonempty K).mono (basePolytope_subset_baseHullCube K)

private lemma baseHullCube_isPolytope (K : Matroid α) [K.Finite] :
    IsPolytope (baseHullCube K) := by
  let _ : Fintype K.E := K.ground_finite.fintype
  have _ : Finite K.connectedComponents :=
    ((K.ground_finite.powerset).subset fun C hC ↦
      subset_ground_of_mem_connectedComponents hC).to_subtype
  have hcomp : IsCompact (baseHullCube K) := by
    rw [baseHullCube_def]
    exact (isCompact_pi_infinite fun _ ↦ isCompact_Icc).inter_left
      (affineSpan ℝ (K.restrictSubtype K.E).basePolytope).isClosed_of_finiteDimensional
  let g1 : K.E → ((K.E → ℝ) →ᴬ[ℝ] ℝ) := fun e ↦
    (ContinuousLinearMap.proj (R := ℝ) e).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (K.E → ℝ) (1 : ℝ)
  let g2 : K.E → ((K.E → ℝ) →ᴬ[ℝ] ℝ) := fun e ↦
    (-ContinuousLinearMap.proj (R := ℝ) e).toContinuousAffineMap
  let g3 : K.connectedComponents → ((K.E → ℝ) →ᴬ[ℝ] ℝ) := fun C ↦
    (flatCoordLM K C.1).toContinuousLinearMap.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (K.E → ℝ) (K.rk C.1 : ℝ)
  let g4 : K.connectedComponents → ((K.E → ℝ) →ᴬ[ℝ] ℝ) := fun C ↦
    (-(flatCoordLM K C.1)).toContinuousLinearMap.toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (K.E → ℝ) (K.rk C.1 : ℝ)
  have hpoly : TauCeti.IsConvexPolyhedron (baseHullCube K) := by
    have heq : baseHullCube K =
        {x : K.E → ℝ | ∀ i : (K.E ⊕ K.E) ⊕ (K.connectedComponents ⊕ K.connectedComponents),
          Sum.elim (Sum.elim g1 g2) (Sum.elim g3 g4) i x ≤ 0} := by
      ext x; rw [mem_baseHullCube_iff_forall_connectedComponents]
      simp only [mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, g1, g2, g3, g4,
        ContinuousAffineMap.sub_apply, ContinuousAffineMap.add_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
        Function.const_apply, ContinuousLinearMap.proj_apply, neg_apply,
        LinearMap.coe_toContinuousLinearMap', flatCoordLM_apply, LinearMap.neg_apply,
        sub_nonpos, neg_nonpos]
      refine ⟨fun ⟨h01, hcc⟩ ↦ ⟨⟨fun e ↦ (h01 e).2, fun e ↦ (h01 e).1⟩,
          ⟨fun ⟨C, hC⟩ ↦ (hcc C hC).le, fun ⟨C, hC⟩ ↦ by linarith [hcc C hC]⟩⟩,
        fun ⟨⟨h1, h0⟩, ⟨hle, hge⟩⟩ ↦ ⟨fun e ↦ ⟨h0 e, h1 e⟩,
          fun C hC ↦ by linarith [hle ⟨C, hC⟩, hge ⟨C, hC⟩]⟩⟩
    rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall _
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    ⟨baseHullCube_nonempty K, hcomp, hpoly⟩).2

private lemma affineDim_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {A : Set E₁} {B : Set E₂} (hA : A.Nonempty) (hB : B.Nonempty) :
    affineDim (A ×ˢ B) = affineDim A + affineDim B := by
  have hne1 : ((affineSpan ℝ A : Set E₁)).Nonempty :=
    ⟨hA.some, subset_affineSpan ℝ A hA.some_mem⟩
  have hne2 : ((affineSpan ℝ B : Set E₂)).Nonempty :=
    ⟨hB.some, subset_affineSpan ℝ B hB.some_mem⟩
  have hne12 : (((affineSpan ℝ A).prod (affineSpan ℝ B) : Set (E₁ × E₂))).Nonempty :=
    ⟨(hA.some, hB.some), (AffineSubspace.mem_prod _ _ _).mpr
      ⟨subset_affineSpan ℝ A hA.some_mem, subset_affineSpan ℝ B hB.some_mem⟩⟩
  have hneA : Nonempty (affineSpan ℝ A) := ⟨⟨hne1.some, hne1.some_mem⟩⟩
  have hneB : Nonempty (affineSpan ℝ B) := ⟨⟨hne2.some, hne2.some_mem⟩⟩
  let p := (affineSpan ℝ A).direction
  let q := (affineSpan ℝ B).direction
  have hdir : ((affineSpan ℝ A).prod (affineSpan ℝ B)).direction = p.prod q := by
    ext ⟨u, v⟩
    rw [Submodule.mem_prod, AffineSubspace.mem_direction_iff_eq_vsub (h := hne12),
      AffineSubspace.mem_direction_iff_eq_vsub (h := hne1),
      AffineSubspace.mem_direction_iff_eq_vsub (h := hne2)]
    constructor
    · rintro ⟨⟨x₁, y₁⟩, hx₁, ⟨x₂, y₂⟩, hx₂, heq⟩
      simp only [AffineSubspace.mem_prod] at hx₁ hx₂
      exact ⟨⟨x₁, hx₁.1, x₂, hx₂.1, congr_arg Prod.fst heq⟩,
        ⟨y₁, hx₁.2, y₂, hx₂.2, congr_arg Prod.snd heq⟩⟩
    · rintro ⟨⟨x₁, hx₁, x₂, hx₂, hu⟩, ⟨y₁, hy₁, y₂, hy₂, hv⟩⟩
      exact ⟨(x₁, y₁), (AffineSubspace.mem_prod _ _ _).mpr ⟨hx₁, hy₁⟩,
        (x₂, y₂), (AffineSubspace.mem_prod _ _ _).mpr ⟨hx₂, hy₂⟩, Prod.ext hu hv⟩
  let eqv : ↥(p.prod q) ≃ₗ[ℝ] ↥p × ↥q :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [affineDim_eq_finrank_direction_affineSpan, affineDim_eq_finrank_direction_affineSpan,
    affineDim_eq_finrank_direction_affineSpan, affineSpan_prod_eq, hdir,
    LinearEquiv.finrank_eq eqv, Module.finrank_prod]

private lemma closure_inter_separator_eq {M : Matroid α} {F C : Set α}
    (hF : M.IsFlat F) (hC : M.IsSeparator C) :
    M.closure (F ∩ C) = (F ∩ C) ∪ M.closure ∅ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (M.subset_closure (F ∩ C) (inter_subset_left.trans hF.subset_ground))
      (M.closure_subset_closure (empty_subset _)))
  have hxF : x ∈ F := hF.closure ▸ M.closure_subset_closure inter_subset_left hx
  by_cases hxC : x ∈ C
  · exact Or.inl ⟨hxF, hxC⟩
  · right
    obtain ⟨D, hDsub, hD, hDx⟩ :=
      (mem_closure_iff_exists_isCircuit (fun (h : x ∈ F ∩ C) ↦ hxC h.2)).mp hx
    have hdj : Disjoint D C :=
      (hC.subset_or_disjoint_of_isCircuit hD).resolve_left fun hDC ↦ hxC (hDC hDx)
    have hD_eq : D = {x} := Subset.antisymm (fun y hy ↦ by
      rcases hDsub hy with rfl | hyFC
      · rfl
      · exact False.elim (hdj.notMem_of_mem_left hy hyFC.2)) (singleton_subset_iff.mpr hDx)
    exact (singleton_dep.mp (hD_eq ▸ hD.dep)).mem_closure (∅ : Set α)

private lemma convex_baseHullCube (K : Matroid α) :
    Convex ℝ (baseHullCube K) := by
  rw [baseHullCube_def]
  refine (affineSpan ℝ (K.restrictSubtype K.E).basePolytope).convex.inter ?_
  rw [ambientCube_def]
  intro x hx y hy a b ha hb hab e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith [(hx e).1, (hy e).1], by nlinarith [(hx e).2, (hy e).2]⟩

private lemma intrinsicInterior_baseHullCube_nonempty (K : Matroid α) [K.Finite] :
    (intrinsicInterior ℝ (baseHullCube K)).Nonempty := by
  let _ : Fintype K.E := K.ground_finite.fintype
  exact (baseHullCube_nonempty K).intrinsicInterior (convex_baseHullCube K)

private lemma connected_restrict_of_mem_connectedComponents {M : Matroid α} [M.Finite]
    {C : Set α} (hC : C ∈ M.connectedComponents) : (M ↾ C).Connected := by
  obtain ⟨e₀, he₀, rfl⟩ := mem_connectedComponents_iff.mp hC
  have hCsep : M.IsSeparator {f ∈ M.E | M.CircuitRel e₀ f} :=
    isSeparator_of_mem_connectedComponents hC
  refine connected_of_forall_circuitRel fun x hx y hy ↦ ?_
  have hx' := hx
  have hy' := hy
  rw [restrict_ground_eq] at hx' hy'
  rcases hx'.2.symm.trans hy'.2 with ⟨rfl, _⟩ | ⟨D, hD, hxD, hyD⟩
  · exact circuitRel_refl hx
  · have hDC : D ⊆ {f ∈ M.E | M.CircuitRel e₀ f} :=
      (hCsep.subset_or_disjoint_of_isCircuit hD).resolve_right
        fun hdj ↦ hdj.notMem_of_mem_left hxD hx'
    exact (hD.isCircuit_restrict_of_subset hDC).circuitRel hxD hyD

private lemma disjoint_of_mem_connectedComponents_ne {M : Matroid α} [M.Finite]
    {C₁ C₂ : Set α} (hC₁ : C₁ ∈ M.connectedComponents) (hC₂ : C₂ ∈ M.connectedComponents)
    (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  obtain ⟨e₁, _, rfl⟩ := mem_connectedComponents_iff.mp hC₁
  obtain ⟨e₂, _, rfl⟩ := mem_connectedComponents_iff.mp hC₂
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  apply hne; ext f; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hfE, h1f⟩ ↦ ⟨hfE, (hx₂.2.trans hx₁.2.symm).trans h1f⟩,
    fun ⟨hfE, h2f⟩ ↦ ⟨hfE, (hx₁.2.trans hx₂.2.symm).trans h2f⟩⟩

private def sepCoordHomeo (M : Matroid α) {C : Set α} [DecidablePred (· ∈ C)] (hC : C ⊆ M.E) :
    (M.E → ℝ) ≃ₜ ((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ) where
  toEquiv := (sepCoordAE M hC).toEquiv
  continuous_toFun :=
    (continuous_pi fun a ↦ continuous_apply (⟨a.1, hC a.2⟩ : M.E)).prodMk
      (continuous_pi fun b ↦ continuous_apply (⟨b.1, b.2.1⟩ : M.E))
  continuous_invFun := continuous_pi fun e ↦ by
    change Continuous fun p : ((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ) ↦
      if h : e.1 ∈ C then p.1 ⟨e.1, by rwa [restrict_ground_eq]⟩
      else p.2 ⟨e.1, by rw [restrict_ground_eq]; exact ⟨e.2, h⟩⟩
    by_cases he : e.1 ∈ C
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply (⟨e.1, by rwa [restrict_ground_eq]⟩ : (M ↾ C).E)).comp continuous_fst
    · simp only [he, ↓reduceDIte]
      exact (continuous_apply
        (⟨e.1, by rw [restrict_ground_eq]; exact ⟨e.2, he⟩⟩ : (M ↾ (M.E \ C)).E)).comp
        continuous_snd

private lemma sepCoordHomeo_apply (M : Matroid α) {C : Set α} [DecidablePred (· ∈ C)]
    (hC : C ⊆ M.E) (x : M.E → ℝ) :
    sepCoordHomeo M hC x = (sepCoordAE M hC).toAffineMap x := rfl

private lemma sepCoordAE_image_intrinsicInterior (M : Matroid α) {C : Set α}
    [DecidablePred (· ∈ C)] (hC : C ⊆ M.E) (P : Set (M.E → ℝ)) :
    (sepCoordAE M hC) '' intrinsicInterior ℝ P =
      intrinsicInterior ℝ ((sepCoordAE M hC) '' P) := by
  have haff_map := AffineSubspace.map_span (sepCoordAE M hC).toAffineMap P
  have haff : (affineSpan ℝ ((sepCoordAE M hC) '' P) :
      Set (((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ))) =
      (sepCoordAE M hC) '' (affineSpan ℝ P : Set (M.E → ℝ)) := by
    have h2 := congr_arg
      (fun A : AffineSubspace ℝ (((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ)) ↦
        (A : Set (((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ))))
      haff_map
    rw [AffineSubspace.coe_map] at h2
    exact h2.symm
  ext y; simp only [mem_image, mem_intrinsicInterior, mem_interior_iff_mem_nhds, mem_nhds_iff,
    isOpen_induced_iff]
  constructor
  · rintro ⟨_, ⟨z, ⟨_, hUP, ⟨U, hUo, rfl⟩, hzU⟩, rfl⟩, rfl⟩
    have hzA : sepCoordAE M hC z ∈ affineSpan ℝ ((sepCoordAE M hC) '' P) := by
      rw [← SetLike.mem_coe, haff]; exact ⟨z, z.2, rfl⟩
    refine ⟨⟨sepCoordAE M hC z, hzA⟩, ⟨_, ?_, ⟨sepCoordHomeo M hC '' U,
      (sepCoordHomeo M hC).isOpenMap U hUo, rfl⟩,
      ⟨z, hzU, sepCoordHomeo_apply M hC z⟩⟩, rfl⟩
    rintro ⟨w, hwA⟩ ⟨u, huU, huw⟩
    rw [← SetLike.mem_coe, haff] at hwA
    obtain ⟨p, hpA, hp⟩ := hwA
    have hpu : p = u := (sepCoordHomeo M hC).injective
      ((sepCoordHomeo_apply M hC p).trans (hp.trans huw.symm))
    exact ⟨p, hUP (a := ⟨p, hpA⟩) (hpu ▸ huU), hp⟩
  · rintro ⟨y₀', ⟨_, hVP, ⟨V, hVo, rfl⟩, hyV⟩, rfl⟩
    have hy₀A : (y₀' : ((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ)) ∈
        affineSpan ℝ ((sepCoordAE M hC) '' P) := y₀'.2
    rw [← SetLike.mem_coe, haff] at hy₀A
    obtain ⟨x₀, hx₀A, hx₀y⟩ := hy₀A
    refine ⟨x₀, ⟨⟨x₀, hx₀A⟩, ⟨_, ?_, ⟨sepCoordHomeo M hC ⁻¹' V,
      hVo.preimage (sepCoordHomeo M hC).continuous, rfl⟩,
      by
        change sepCoordHomeo M hC x₀ ∈ V; rw [sepCoordHomeo_apply]
        change sepCoordAE M hC x₀ ∈ V; rw [hx₀y]; exact hyV⟩,
      rfl⟩, hx₀y⟩
    rintro ⟨p, hpA⟩ hpV
    have hpA' : sepCoordAE M hC p ∈ affineSpan ℝ ((sepCoordAE M hC) '' P) := by
      rw [← SetLike.mem_coe, haff]; exact ⟨p, hpA, rfl⟩
    obtain ⟨q, hqP, hqp⟩ := hVP (by
      change sepCoordHomeo M hC p ∈ V at hpV
      rwa [sepCoordHomeo_apply] at hpV :
      (⟨sepCoordAE M hC p, hpA'⟩ : affineSpan ℝ ((sepCoordAE M hC) '' P)) ∈ _)
    exact ((sepCoordAE M hC).injective hqp) ▸ hqP

private lemma baseHullCube_apply_eq_zero_of_mem_closure_empty {M : Matroid α} [M.Finite]
    {x : M.E → ℝ} (hx : x ∈ baseHullCube M) {e : M.E} (he : e.1 ∈ M.closure ∅) :
    x e = 0 := by
  let _ : Fintype M.E := M.ground_finite.fintype
  have hdep : M.Dep {e.1} := ⟨fun hind ↦ by
    have hle := M.rk_mono (singleton_subset_iff.mpr he)
    rw [hind.rk_eq_ncard, ncard_singleton, rk_closure_eq, rk_empty] at hle; omega,
    singleton_subset_iff.mpr e.2⟩
  have hcirc : M.IsCircuit {e.1} := singleton_isCircuit.mpr (singleton_dep.mp hdep)
  have hrk0 : M.rk {e.1} = 0 := by
    have hle := M.rk_mono (singleton_subset_iff.mpr he)
    rw [rk_closure_eq, rk_empty] at hle; omega
  have he_mem : e.1 ∈ {f ∈ M.E | M.CircuitRel e.1 f} := ⟨e.2, circuitRel_refl e.2⟩
  have hcc : {e.1} ∈ M.connectedComponents := by
    rw [mem_connectedComponents_iff]
    refine ⟨e.1, e.2, Set.Subset.antisymm (singleton_subset_iff.mpr he_mem)
      (fun f (hf : f ∈ {f ∈ M.E | M.CircuitRel e.1 f}) ↦ ?_)⟩
    rcases hf.2 with ⟨rfl, _⟩ | ⟨D, hD, heD, hfD⟩
    · rfl
    · have hDeq : D = {e.1} :=
        (hcirc.eq_of_subset_isCircuit hD (singleton_subset_iff.mpr heD)).symm
      rwa [hDeq] at hfD
  have hsum := (mem_baseHullCube_iff_forall_connectedComponents.mp hx).2 {e.1} hcc
  rw [show groundFinset M {e.1} = {e} by ext a; simp [Subtype.ext_iff],
    Finset.sum_singleton, hrk0, Nat.cast_zero] at hsum
  exact hsum

private lemma sum_groundFinset_union_closure_empty {M : Matroid α} [M.Finite]
    (S : Set α) {x : M.E → ℝ} (hx : x ∈ baseHullCube M) :
    let _ : Fintype M.E := M.ground_finite.fintype
    ∑ e ∈ groundFinset M (S ∪ M.closure ∅), x e = ∑ e ∈ groundFinset M S, x e := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  have hun : groundFinset M (S ∪ M.closure ∅) =
      groundFinset M S ∪ groundFinset M (M.closure ∅) := by
    ext e; simp [mem_groundFinset_iff]
  rw [hun]
  refine (Finset.sum_subset Finset.subset_union_left fun e he henot ↦ ?_).symm
  rcases Finset.mem_union.mp he with heS | he0
  · exact False.elim (henot heS)
  · exact baseHullCube_apply_eq_zero_of_mem_closure_empty hx (mem_groundFinset_iff.mp he0)

private lemma rk_union_closure_empty (M : Matroid α) (S : Set α) :
    M.rk (S ∪ M.closure ∅) = M.rk S := by
  rw [← rk_closure_eq M (S ∪ M.closure ∅), closure_union_closure_right_eq, union_empty,
    rk_closure_eq]

private lemma flatFace_union_closure_empty_eq (M : Matroid α) [M.Finite] (S : Set α) :
    flatFace M (S ∪ M.closure ∅) = flatFace M S := by
  let _ : Fintype M.E := M.ground_finite.fintype
  ext x; simp only [mem_flatFace_iff, rk_union_closure_empty]
  exact and_congr_right fun hxP ↦ by
    rw [sum_groundFinset_union_closure_empty S (basePolytope_subset_baseHullCube M hxP)]

private lemma baseHullCube_inter_halfspaceLe_union_closure_empty (M : Matroid α) [M.Finite]
    (S : Set α) :
    baseHullCube M ∩ halfspaceLe M (S ∪ M.closure ∅) = baseHullCube M ∩ halfspaceLe M S := by
  let _ : Fintype M.E := M.ground_finite.fintype
  ext x; simp only [mem_inter_iff, mem_halfspaceLe_iff, rk_union_closure_empty]
  exact and_congr_right fun hx ↦ by rw [sum_groundFinset_union_closure_empty S hx]

private lemma baseHullCube_inter_halfspaceGe_union_closure_empty (M : Matroid α) [M.Finite]
    (S : Set α) :
    baseHullCube M ∩ halfspaceGe M (S ∪ M.closure ∅) = baseHullCube M ∩ halfspaceGe M S := by
  let _ : Fintype M.E := M.ground_finite.fintype
  ext x; simp only [mem_inter_iff, mem_halfspaceGe_iff, rk_union_closure_empty]
  exact and_congr_right fun hx ↦ by rw [sum_groundFinset_union_closure_empty S hx]

private lemma baseHullCube_inter_flatHyperplane_union_closure_empty (M : Matroid α) [M.Finite]
    (S : Set α) :
    baseHullCube M ∩ (flatHyperplane M (S ∪ M.closure ∅) : Set (M.E → ℝ)) =
      baseHullCube M ∩ (flatHyperplane M S : Set (M.E → ℝ)) := by
  rw [← baseHullCube_halfspaceLe_inter_halfspaceGe, ← baseHullCube_halfspaceLe_inter_halfspaceGe,
    baseHullCube_inter_halfspaceLe_union_closure_empty,
    baseHullCube_inter_halfspaceGe_union_closure_empty]

private lemma isFlat_union_closure_empty_of_isFlat_restrict {M : Matroid α}
    {C F : Set α} (hC : M.IsSeparator C) (hFC : F ⊆ C) (hF : (M ↾ C).IsFlat F) :
    M.IsFlat (F ∪ M.closure ∅) := by
  rw [isFlat_iff_closure_eq, closure_union_closure_right_eq, union_empty]
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (M.subset_closure F (hFC.trans hC.subset_ground))
      (M.closure_subset_closure (empty_subset F)))
  by_cases hxC : x ∈ C
  · left
    have hcl1 := hF.closure
    rw [restrict_closure_eq M hFC hC.subset_ground] at hcl1
    exact hcl1 ▸ ⟨hx, hxC⟩
  · by_cases hxF : x ∈ F
    · exact Or.inl hxF
    · right
      obtain ⟨D, hDsub, hD, hDx⟩ := (mem_closure_iff_exists_isCircuit hxF).mp hx
      have hdj : Disjoint D C :=
        (hC.subset_or_disjoint_of_isCircuit hD).resolve_left fun hDC ↦ hxC (hDC hDx)
      have hD_eq : D = {x} := Subset.antisymm (fun y hy ↦ by
        rcases hDsub hy with rfl | hyF
        · rfl
        · exact False.elim (hdj.notMem_of_mem_left hy (hFC hyF))) (singleton_subset_iff.mpr hDx)
      exact (singleton_dep.mp (hD_eq ▸ hD.dep)).mem_closure (∅ : Set α)

private lemma sepCoordAE_image_baseHullCube_inter_halfspaceLe_of_isSeparator (M : Matroid α)
    [M.Finite] {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ C).Finite] [(M ↾ (M.E \ C)).Finite]
    (hC : M.IsSeparator C) {F : Set α} (hFC : F ⊆ C) :
    (sepCoordAE M hC.subset_ground) '' (baseHullCube M ∩ halfspaceLe M F) =
      (baseHullCube (M ↾ C) ∩ halfspaceLe (M ↾ C) F) ×ˢ baseHullCube (M ↾ (M.E \ C)) := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hFC_inter : F ∩ C = F := inter_eq_left.mpr hFC
  have hcube_prod := sepCoordAE_image_baseHullCube_of_isSeparator M hC
  let emb₁ : (M ↾ C).E ↪ M.E :=
    ⟨fun a ↦ ⟨a.1, hC.subset_ground a.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have himg₁ : (groundFinset (M ↾ C) F).map emb₁ = groundFinset M F := by
    ext e; rw [Finset.mem_map, mem_groundFinset_iff]
    refine ⟨fun ⟨a, ha, hae⟩ ↦ by
        have h1 := mem_groundFinset_iff.mp ha
        rwa [← (congr_arg Subtype.val hae : a.1 = e.1)],
      fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hFC he⟩,
        mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
  ext ⟨u, v⟩; simp only [mem_image, mem_inter_iff, mem_prod, mem_halfspaceLe_iff]
  constructor
  · rintro ⟨x, ⟨hxcube, hxle⟩, hxp⟩
    have hmem := (Set.ext_iff.mp hcube_prod (u, v)).mp ⟨x, hxcube, hxp⟩
    have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
    refine ⟨⟨hmem.1, ?_⟩, hmem.2⟩
    have hsum : ∑ a ∈ groundFinset (M ↾ C) F, (sepCoordAE M hC.subset_ground x).1 a =
        ∑ e ∈ groundFinset M F, x e := by rw [← himg₁, Finset.sum_map]; rfl
    rw [hu_eq, hsum, restrict_rk_eq', hFC_inter]; exact hxle
  · rintro ⟨⟨hucube, hule⟩, hvcube⟩
    obtain ⟨x, hxcube, hxp⟩ := (Set.ext_iff.mp hcube_prod (u, v)).mpr ⟨hucube, hvcube⟩
    have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
    refine ⟨x, ⟨hxcube, ?_⟩, hxp⟩
    have hsum : ∑ e ∈ groundFinset M F, x e =
        ∑ a ∈ groundFinset (M ↾ C) F, (sepCoordAE M hC.subset_ground x).1 a := by
      rw [← himg₁, Finset.sum_map]; rfl
    rw [hsum, ← hu_eq]; exact hule.trans_eq (by rw [restrict_rk_eq', hFC_inter])

private lemma sepCoordAE_image_baseHullCube_inter_halfspaceGe_of_isSeparator (M : Matroid α)
    [M.Finite] {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ C).Finite] [(M ↾ (M.E \ C)).Finite]
    (hC : M.IsSeparator C) {F : Set α} (hFC : F ⊆ C) :
    (sepCoordAE M hC.subset_ground) '' (baseHullCube M ∩ halfspaceGe M F) =
      (baseHullCube (M ↾ C) ∩ halfspaceGe (M ↾ C) F) ×ˢ baseHullCube (M ↾ (M.E \ C)) := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hFC_inter : F ∩ C = F := inter_eq_left.mpr hFC
  have hcube_prod := sepCoordAE_image_baseHullCube_of_isSeparator M hC
  let emb₁ : (M ↾ C).E ↪ M.E :=
    ⟨fun a ↦ ⟨a.1, hC.subset_ground a.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have himg₁ : (groundFinset (M ↾ C) F).map emb₁ = groundFinset M F := by
    ext e; rw [Finset.mem_map, mem_groundFinset_iff]
    refine ⟨fun ⟨a, ha, hae⟩ ↦ by
        have h1 := mem_groundFinset_iff.mp ha
        rwa [← (congr_arg Subtype.val hae : a.1 = e.1)],
      fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hFC he⟩,
        mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
  ext ⟨u, v⟩; simp only [mem_image, mem_inter_iff, mem_prod, mem_halfspaceGe_iff]
  constructor
  · rintro ⟨x, ⟨hxcube, hxge⟩, hxp⟩
    have hmem := (Set.ext_iff.mp hcube_prod (u, v)).mp ⟨x, hxcube, hxp⟩
    have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
    refine ⟨⟨hmem.1, ?_⟩, hmem.2⟩
    have hsum : ∑ a ∈ groundFinset (M ↾ C) F, (sepCoordAE M hC.subset_ground x).1 a =
        ∑ e ∈ groundFinset M F, x e := by rw [← himg₁, Finset.sum_map]; rfl
    rw [hu_eq, hsum, restrict_rk_eq', hFC_inter]; exact hxge
  · rintro ⟨⟨hucube, huge⟩, hvcube⟩
    obtain ⟨x, hxcube, hxp⟩ := (Set.ext_iff.mp hcube_prod (u, v)).mpr ⟨hucube, hvcube⟩
    have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
    refine ⟨x, ⟨hxcube, ?_⟩, hxp⟩
    have hsum : ∑ e ∈ groundFinset M F, x e =
        ∑ a ∈ groundFinset (M ↾ C) F, (sepCoordAE M hC.subset_ground x).1 a := by
      rw [← himg₁, Finset.sum_map]; rfl
    rw [hsum, ← hu_eq]; exact (by rw [restrict_rk_eq', hFC_inter] :
      (M.rk F : ℝ) ≤ ((M ↾ C).rk F : ℝ)).trans huge

/-- If `C` is a separator of a finite matroid `M` and `F ⊆ C` is a split flacet of `M ↾ C`,
then `F ∪ M.closure ∅` is a split flacet of `M`. -/
theorem isSplitFlacet_union_loops_of_isSeparator_left {M : Matroid α} [M.Finite]
    {C : Set α} [(M ↾ C).Finite] (hC : M.IsSeparator C) {F : Set α} (hFC : F ⊆ C)
    (hF : IsSplitFlacet (M ↾ C) F) : IsSplitFlacet M (F ∪ M.closure ∅) := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  have _ : (M ↾ (M.E \ C)).Finite := ⟨M.ground_finite.sdiff⟩
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hFE : F ⊆ M.E := hFC.trans hC.subset_ground
  have hFC_inter : F ∩ C = F := inter_eq_left.mpr hFC
  have hFC_diff : F \ C = ∅ := by
    ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]; tauto
  have hFflat_M : M.IsFlat (F ∪ M.closure ∅) :=
    isFlat_union_closure_empty_of_isFlat_restrict hC hFC hF.1.1
  have hface_prod :
      (sepCoordAE M hC.subset_ground) '' flatFace M F =
        flatFace (M ↾ C) F ×ˢ ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope := by
    rw [sepCoordAE_image_flatFace_of_isSeparator M hC hFE, hFC_inter, hFC_diff,
      flatFace_empty_eq_basePolytope]
  have hP_prod :
      (sepCoordAE M hC.subset_ground) '' (M.restrictSubtype M.E).basePolytope =
        ((M ↾ C).restrictSubtype (M ↾ C).E).basePolytope ×ˢ
          ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope := by
    rw [← flatFace_ground_eq_basePolytope M,
      sepCoordAE_image_flatFace_of_isSeparator M hC Subset.rfl,
      ← flatFace_ground_eq_basePolytope (M ↾ C),
      ← flatFace_ground_eq_basePolytope (M ↾ (M.E \ C))]
    congr 1
    congr 1; exact inter_eq_right.mpr hC.subset_ground
  have hsymm_img : ∀ S : Set (M.E → ℝ),
      (sepCoordAE M hC.subset_ground).symm '' ((sepCoordAE M hC.subset_ground) '' S) = S :=
    fun S ↦ (sepCoordAE M hC.subset_ground).toEquiv.symm_image_image S
  have hfacet_M : IsFacet (M.restrictSubtype M.E).basePolytope (flatFace M (F ∪ M.closure ∅)) := by
    rw [flatFace_union_closure_empty_eq]
    have hf1 := (isFacet_prod_right (basePolytope_restrictSubtype_nonempty (M ↾ (M.E \ C)))).mpr
      hF.1.2.1
    rw [← hP_prod, ← hface_prod] at hf1
    have hf2 := isFacet_image_affineEquiv (sepCoordAE M hC.subset_ground).symm hf1
    rwa [hsymm_img, hsymm_img] at hf2
  have hmin_M : ∀ F', M.IsFlat F' → flatFace M F' = flatFace M (F ∪ M.closure ∅) →
      F ∪ M.closure ∅ ⊆ F' := by
    intro F' hF' hfaceEq
    rw [flatFace_union_closure_empty_eq] at hfaceEq
    have hF'E : F' ⊆ M.E := hF'.subset_ground
    have himgEq := congr_arg ((sepCoordAE M hC.subset_ground) '' ·) hfaceEq
    rw [sepCoordAE_image_flatFace_of_isSeparator M hC hF'E, hface_prod] at himgEq
    have h1 : flatFace (M ↾ C) (F' ∩ C) = flatFace (M ↾ C) F := by
      obtain ⟨q₀, hq₀⟩ := (isFace_flatFace (M ↾ (M.E \ C)) (F' \ C)).2
      obtain ⟨q, hq⟩ := basePolytope_restrictSubtype_nonempty (M ↾ (M.E \ C))
      ext u; exact ⟨fun hu ↦ (Set.ext_iff.mp himgEq (u, q₀) |>.mp ⟨hu, hq₀⟩).1,
        fun hu ↦ (Set.ext_iff.mp himgEq (u, q) |>.mpr ⟨hu, hq⟩).1⟩
    have hF'C_flat : (M ↾ C).IsFlat (F' ∩ C) := by
      rw [isFlat_iff_closure_eq, restrict_closure_eq _ inter_subset_right hC.subset_ground]
      exact Subset.antisymm (inter_subset_inter_left C
        ((M.closure_subset_closure (inter_subset_left (s := F') (t := C))).trans hF'.closure.le))
        (subset_inter (M.subset_closure (F' ∩ C)
          ((inter_subset_left (s := F') (t := C)).trans hF'E)) inter_subset_right)
    exact union_subset ((hF.1.minimal hF'C_flat h1).trans inter_subset_left)
      (hF'.closure ▸ M.closure_subset_closure (empty_subset F'))
  refine ⟨⟨hFflat_M, hfacet_M, hmin_M⟩, ?_⟩
  rw [baseHullCube_inter_halfspaceLe_union_closure_empty,
    baseHullCube_inter_halfspaceGe_union_closure_empty]
  have hsp1 := (isPolytopeSplit_prod_right (baseHullCube_isPolytope (M ↾ (M.E \ C)))
    (baseHullCube_nonempty (M ↾ (M.E \ C)))).mpr hF.2
  rw [← sepCoordAE_image_baseHullCube_of_isSeparator M hC,
    ← sepCoordAE_image_baseHullCube_inter_halfspaceLe_of_isSeparator M hC hFC,
    ← sepCoordAE_image_baseHullCube_inter_halfspaceGe_of_isSeparator M hC hFC] at hsp1
  have hsp2 := isPolytopeSplit_image_affineEquiv (sepCoordAE M hC.subset_ground).symm hsp1
  rwa [hsymm_img, hsymm_img, hsymm_img] at hsp2

/-- Every split flacet `F` of a finite matroid `M` decomposes as `F = (F ∩ C) ∪ M.closure ∅` for
a single connected component `C ∈ M.connectedComponents`, with `F ∩ C` a split flacet of `M ↾ C`. -/
theorem exists_connectedComponent_isSplitFlacet {M : Matroid α} [M.Finite] {F : Set α}
    (hF : IsSplitFlacet M F) :
    ∃ C ∈ M.connectedComponents,
      F = (F ∩ C) ∪ M.closure ∅ ∧ ∀ [(M ↾ C).Finite], IsSplitFlacet (M ↾ C) (F ∩ C) := by
  classical
  have hFE : F ⊆ M.E := hF.isFlacet.subset_ground
  have hrk_pos : 0 < M.rk F := (isFlacet_pos_rk_and_ne_ground hF.isFlacet).1
  have hnot_loops : ¬ (F ⊆ M.closure ∅) := fun hsub ↦ by
    have hle := M.rk_mono hsub
    rw [rk_closure_eq, rk_empty] at hle; omega
  obtain ⟨e₀, he₀F, he₀_not_loop⟩ := not_subset.mp hnot_loops
  let C := {f ∈ M.E | M.CircuitRel e₀ f}
  have hCmem : C ∈ M.connectedComponents :=
    mem_connectedComponents_iff.mpr ⟨e₀, hFE he₀F, rfl⟩
  have hCsep : M.IsSeparator C := isSeparator_of_mem_connectedComponents hCmem
  have hC_disj_loops : Disjoint C (M.closure ∅) := by
    rw [Set.disjoint_left]; intro l hlC hl0
    have hdep : M.Dep {l} := ⟨fun hind ↦ by
      have hle := M.rk_mono (singleton_subset_iff.mpr hl0)
      rw [hind.rk_eq_ncard, ncard_singleton, rk_closure_eq, rk_empty] at hle; omega,
      singleton_subset_iff.mpr hlC.1⟩
    have hcirc : M.IsCircuit {l} := singleton_isCircuit.mpr (singleton_dep.mp hdep)
    have heq : e₀ = l := by
      rcases hlC.2 with ⟨rfl, _⟩ | ⟨D, hD, heD, hlD⟩
      · rfl
      · have hDeq : D = {l} :=
          (hcirc.eq_of_subset_isCircuit hD (singleton_subset_iff.mpr hlD)).symm
        rw [hDeq] at heD; exact heD
    exact he₀_not_loop (heq ▸ hl0)
  have _ : (M ↾ C).Finite := ⟨M.set_finite C hCsep.subset_ground⟩
  have _ : (M ↾ (M.E \ C)).Finite := ⟨M.ground_finite.sdiff⟩
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hP_prod :
      (sepCoordAE M hCsep.subset_ground) '' (M.restrictSubtype M.E).basePolytope =
        ((M ↾ C).restrictSubtype (M ↾ C).E).basePolytope ×ˢ
          ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope := by
    rw [← flatFace_ground_eq_basePolytope M,
      sepCoordAE_image_flatFace_of_isSeparator M hCsep Subset.rfl,
      ← flatFace_ground_eq_basePolytope (M ↾ C),
      ← flatFace_ground_eq_basePolytope (M ↾ (M.E \ C))]
    congr 1
    congr 1; exact inter_eq_right.mpr hCsep.subset_ground
  have hFeq : F = (F ∩ C) ∪ M.closure ∅ := by
    let P₁ := ((M ↾ C).restrictSubtype (M ↾ C).E).basePolytope
    let P₂ := ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope
    let A₁ := flatFace (M ↾ C) (F ∩ C)
    let A₂ := flatFace (M ↾ (M.E \ C)) (F \ C)
    have hA₁face : IsFace P₁ A₁ := (isFace_flatFace (M ↾ C) (F ∩ C)).1
    have hA₁ne : A₁.Nonempty := (isFace_flatFace (M ↾ C) (F ∩ C)).2
    have hA₂face : IsFace P₂ A₂ := (isFace_flatFace (M ↾ (M.E \ C)) (F \ C)).1
    have hA₂ne : A₂.Nonempty := (isFace_flatFace (M ↾ (M.E \ C)) (F \ C)).2
    have hfacet_prod : IsFacet (P₁ ×ˢ P₂) (A₁ ×ˢ A₂) := by
      have hf1 := isFacet_image_affineEquiv (sepCoordAE M hCsep.subset_ground) hF.isFlacet.isFacet
      rwa [hP_prod, sepCoordAE_image_flatFace_of_isSeparator M hCsep hFE] at hf1
    have hdim_eq := (isFacet_iff.mp hfacet_prod).2.2.2
    rw [affineDim_prod hA₁ne hA₂ne,
      affineDim_prod (basePolytope_restrictSubtype_nonempty (M ↾ C))
        (basePolytope_restrictSubtype_nonempty (M ↾ (M.E \ C)))] at hdim_eq
    have hle₁ : affineDim A₁ ≤ affineDim P₁ := affineDim_mono hA₁face.subset
    have hle₂ : affineDim A₂ ≤ affineDim P₂ := affineDim_mono hA₂face.subset
    have hor : affineDim A₁ = affineDim P₁ ∨ affineDim A₂ = affineDim P₂ := by
      dsimp only [P₁, P₂, A₁, A₂] at *; omega
    rcases hor with hd₁ | hd₂
    · exfalso
      have hA₁eq : A₁ = P₁ := isFace_eq_of_affineDim_eq hA₁face hA₁ne hd₁
      have hdiff_eq : F \ C = F ∩ (M.E \ C) := by
        ext x; exact ⟨fun h ↦ ⟨h.1, hFE h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
      have himg_diff :
          (sepCoordAE M hCsep.subset_ground) '' flatFace M (F \ C) =
            (sepCoordAE M hCsep.subset_ground) '' flatFace M F := by
        rw [sepCoordAE_image_flatFace_of_isSeparator M hCsep (Set.sdiff_subset.trans hFE),
          sepCoordAE_image_flatFace_of_isSeparator M hCsep hFE,
          show (F \ C) ∩ C = ∅ by ext x; simp,
          show (F \ C) \ C = F \ C by ext x; simp,
          flatFace_empty_eq_basePolytope]
        exact congr_arg (· ×ˢ A₂) hA₁eq.symm
      have hface_cl : flatFace M (M.closure (F \ C)) = flatFace M F := by
        rw [hdiff_eq, closure_inter_separator_eq hF.isFlacet.isFlat hCsep.compl,
          flatFace_union_closure_empty_eq, ← hdiff_eq]
        exact (sepCoordAE M hCsep.subset_ground).injective.image_injective himg_diff
      have hsub_diff : F ⊆ (F \ C) ∪ M.closure ∅ := by
        have h1 := hF.isFlacet.minimal (M.isFlat_closure (F \ C)) hface_cl
        rw [hdiff_eq, closure_inter_separator_eq hF.isFlacet.isFlat hCsep.compl, ← hdiff_eq] at h1
        exact h1
      rcases hsub_diff he₀F with h1 | h2
      · exact h1.2 ⟨hFE he₀F, circuitRel_refl (hFE he₀F)⟩
      · exact he₀_not_loop h2
    · have hA₂eq : A₂ = P₂ := isFace_eq_of_affineDim_eq hA₂face hA₂ne hd₂
      have himg_inter :
          (sepCoordAE M hCsep.subset_ground) '' flatFace M (F ∩ C) =
            (sepCoordAE M hCsep.subset_ground) '' flatFace M F := by
        rw [sepCoordAE_image_flatFace_of_isSeparator M hCsep (inter_subset_left.trans hFE),
          sepCoordAE_image_flatFace_of_isSeparator M hCsep hFE,
          show (F ∩ C) ∩ C = F ∩ C by ext x; simp,
          show (F ∩ C) \ C = ∅ by ext x; simp,
          flatFace_empty_eq_basePolytope]
        exact congr_arg (A₁ ×ˢ ·) hA₂eq.symm
      have hface_cl : flatFace M (M.closure (F ∩ C)) = flatFace M F := by
        rw [closure_inter_separator_eq hF.isFlacet.isFlat hCsep, flatFace_union_closure_empty_eq]
        exact (sepCoordAE M hCsep.subset_ground).injective.image_injective himg_inter
      have hsub_inter : F ⊆ (F ∩ C) ∪ M.closure ∅ := by
        have h1 := hF.isFlacet.minimal (M.isFlat_closure (F ∩ C)) hface_cl
        rwa [closure_inter_separator_eq hF.isFlacet.isFlat hCsep] at h1
      exact Subset.antisymm hsub_inter
        (union_subset inter_subset_left (hF.isFlacet.isFlat.closure ▸
          M.closure_subset_closure (empty_subset F)))
  let F₀ := F ∩ C
  have hF₀C : F₀ ⊆ C := inter_subset_right
  have hF₀_inter : F₀ ∩ C = F₀ := inter_eq_left.mpr hF₀C
  have hF₀_diff : F₀ \ C = ∅ := by ext x; simp [F₀]
  have hF_un : F = F₀ ∪ M.closure ∅ := hFeq
  refine ⟨C, hCmem, hFeq, fun {hfinC} ↦ ?_⟩
  cases Subsingleton.elim hfinC ‹(M ↾ C).Finite›
  have hFflat_C : (M ↾ C).IsFlat F₀ := by
    rw [isFlat_iff_closure_eq, restrict_closure_eq M hF₀C hCsep.subset_ground,
      closure_inter_separator_eq hF.isFlacet.isFlat hCsep]
    ext x; simp only [F₀, mem_inter_iff, mem_union]
    exact ⟨fun ⟨hx, _⟩ ↦ by
        rcases hx with ⟨hxF, hxC⟩ | hxl0
        · exact ⟨hxF, hxC⟩
        · exact False.elim (hC_disj_loops.notMem_of_mem_left ‹x ∈ C› hxl0),
      fun hx ↦ ⟨Or.inl hx, hx.2⟩⟩
  have hface_prod :
      (sepCoordAE M hCsep.subset_ground) '' flatFace M F₀ =
        flatFace (M ↾ C) F₀ ×ˢ
          ((M ↾ (M.E \ C)).restrictSubtype (M ↾ (M.E \ C)).E).basePolytope := by
    rw [sepCoordAE_image_flatFace_of_isSeparator M hCsep (hF₀C.trans hCsep.subset_ground),
      hF₀_inter, hF₀_diff, flatFace_empty_eq_basePolytope]
  have hfacet_C : IsFacet ((M ↾ C).restrictSubtype (M ↾ C).E).basePolytope
      (flatFace (M ↾ C) F₀) := by
    have hff := hF.isFlacet.isFacet
    rw [hF_un, flatFace_union_closure_empty_eq] at hff
    have hf1 := isFacet_image_affineEquiv (sepCoordAE M hCsep.subset_ground) hff
    rw [hP_prod, hface_prod] at hf1
    exact (isFacet_prod_right (basePolytope_restrictSubtype_nonempty (M ↾ (M.E \ C)))).mp hf1
  have hmin_C : ∀ F', (M ↾ C).IsFlat F' → flatFace (M ↾ C) F' = flatFace (M ↾ C) F₀ →
      F₀ ⊆ F' := by
    intro F' hF' hfaceEq
    have hF'C : F' ⊆ C := by have := hF'.subset_ground; rwa [restrict_ground_eq] at this
    have hF'M : M.IsFlat (F' ∪ M.closure ∅) :=
      isFlat_union_closure_empty_of_isFlat_restrict hCsep hF'C hF'
    have himgEq :
        (sepCoordAE M hCsep.subset_ground) '' flatFace M (F' ∪ M.closure ∅) =
          (sepCoordAE M hCsep.subset_ground) '' flatFace M F := by
      rw [flatFace_union_closure_empty_eq, hF_un, flatFace_union_closure_empty_eq,
        sepCoordAE_image_flatFace_of_isSeparator M hCsep (hF'C.trans hCsep.subset_ground),
        inter_eq_left.mpr hF'C,
        show F' \ C = ∅ by ext x; simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false]; tauto,
        flatFace_empty_eq_basePolytope, hfaceEq, hface_prod]
    have hsub := hF.isFlacet.minimal hF'M
      ((sepCoordAE M hCsep.subset_ground).injective.image_injective himgEq)
    intro x hxF₀
    rcases hsub hxF₀.1 with hxF' | hxl0
    · exact hxF'
    · exact False.elim (hC_disj_loops.notMem_of_mem_left hxF₀.2 hxl0)
  refine ⟨⟨hFflat_C, hfacet_C, hmin_C⟩, ?_⟩
  have hsp := hF.2
  rw [hF_un, baseHullCube_inter_halfspaceLe_union_closure_empty,
    baseHullCube_inter_halfspaceGe_union_closure_empty] at hsp
  have hsp1 := isPolytopeSplit_image_affineEquiv (sepCoordAE M hCsep.subset_ground) hsp
  rw [sepCoordAE_image_baseHullCube_of_isSeparator M hCsep,
    sepCoordAE_image_baseHullCube_inter_halfspaceLe_of_isSeparator M hCsep hF₀C,
    sepCoordAE_image_baseHullCube_inter_halfspaceGe_of_isSeparator M hCsep hF₀C] at hsp1
  exact (isPolytopeSplit_prod_right (baseHullCube_isPolytope (M ↾ (M.E \ C)))
    (baseHullCube_nonempty (M ↾ (M.E \ C)))).mp hsp1

private lemma sepCoordAE_image_splitHyperplane_of_isSeparator (M : Matroid α) [M.Finite]
    {C : Set α} [DecidablePred (· ∈ C)] [(M ↾ C).Finite] [(M ↾ (M.E \ C)).Finite]
    (hC : M.IsSeparator C) {K : Set α} (hKC : K ⊆ C) :
    (sepCoordAE M hC.subset_ground) ''
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M K : Set (M.E → ℝ))) : Set (M.E → ℝ)) =
      (affineSpan ℝ (baseHullCube (M ↾ C) ∩
        (flatHyperplane (M ↾ C) K : Set ((M ↾ C).E → ℝ))) : Set ((M ↾ C).E → ℝ)) ×ˢ
        (affineSpan ℝ (baseHullCube (M ↾ (M.E \ C))) : Set ((M ↾ (M.E \ C)).E → ℝ)) := by
  let _ : Fintype M.E := M.ground_finite.fintype
  let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
  let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
  have hinter_prod :
      (sepCoordAE M hC.subset_ground) ''
          (baseHullCube M ∩ (flatHyperplane M K : Set (M.E → ℝ))) =
        (baseHullCube (M ↾ C) ∩
          (flatHyperplane (M ↾ C) K : Set ((M ↾ C).E → ℝ))) ×ˢ
          baseHullCube (M ↾ (M.E \ C)) := by
    ext ⟨u, v⟩; simp only [mem_image, mem_inter_iff, mem_prod, SetLike.mem_coe,
      mem_flatHyperplane_iff]
    have hcube := sepCoordAE_image_baseHullCube_of_isSeparator M hC
    constructor
    · rintro ⟨x, ⟨hxc, hxh⟩, hxp⟩
      have hmem := (Set.ext_iff.mp hcube (u, v)).mp ⟨x, hxc, hxp⟩
      have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
      refine ⟨⟨hmem.1, ?_⟩, hmem.2⟩
      rw [hu_eq]
      let emb₁ : (M ↾ C).E ↪ M.E :=
        ⟨fun a ↦ ⟨a.1, hC.subset_ground a.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have himg₁ : (groundFinset (M ↾ C) K).map emb₁ = groundFinset M K := by
        ext e; rw [Finset.mem_map, mem_groundFinset_iff]
        refine ⟨fun ⟨a, ha, hae⟩ ↦ by
            have h1 := mem_groundFinset_iff.mp ha
            rwa [← (congr_arg Subtype.val hae : a.1 = e.1)],
          fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hKC he⟩,
            mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
      have hsum : ∑ a ∈ groundFinset (M ↾ C) K, (sepCoordAE M hC.subset_ground x).1 a =
          ∑ e ∈ groundFinset M K, x e := by rw [← himg₁, Finset.sum_map]; rfl
      rw [hsum, restrict_rk_eq', inter_eq_left.mpr hKC]; exact hxh
    · rintro ⟨⟨huc, huh⟩, hvc⟩
      obtain ⟨x, hxc, hxp⟩ := (Set.ext_iff.mp hcube (u, v)).mpr ⟨huc, hvc⟩
      have hu_eq : u = (sepCoordAE M hC.subset_ground x).1 := (congr_arg Prod.fst hxp).symm
      refine ⟨x, ⟨hxc, ?_⟩, hxp⟩
      let emb₁ : (M ↾ C).E ↪ M.E :=
        ⟨fun a ↦ ⟨a.1, hC.subset_ground a.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have himg₁ : (groundFinset (M ↾ C) K).map emb₁ = groundFinset M K := by
        ext e; rw [Finset.mem_map, mem_groundFinset_iff]
        refine ⟨fun ⟨a, ha, hae⟩ ↦ by
            have h1 := mem_groundFinset_iff.mp ha
            rwa [← (congr_arg Subtype.val hae : a.1 = e.1)],
          fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hKC he⟩,
            mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
      have hsum : ∑ e ∈ groundFinset M K, x e =
          ∑ a ∈ groundFinset (M ↾ C) K, (sepCoordAE M hC.subset_ground x).1 a := by
        rw [← himg₁, Finset.sum_map]; rfl
      rw [hsum, ← hu_eq]; exact huh.trans (by rw [restrict_rk_eq', inter_eq_left.mpr hKC])
  have haff := AffineSubspace.map_span (sepCoordAE M hC.subset_ground).toAffineMap
    (baseHullCube M ∩ (flatHyperplane M K : Set (M.E → ℝ)))
  have haff_coe :
      (sepCoordAE M hC.subset_ground) ''
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M K : Set (M.E → ℝ))) : Set (M.E → ℝ)) =
      (affineSpan ℝ ((sepCoordAE M hC.subset_ground) ''
        (baseHullCube M ∩ (flatHyperplane M K : Set (M.E → ℝ)))) :
        Set (((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ))) := by
    have h2 := congr_arg
      (fun A : AffineSubspace ℝ (((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ)) ↦
        (A : Set (((M ↾ C).E → ℝ) × ((M ↾ (M.E \ C)).E → ℝ))))
      haff
    rw [AffineSubspace.coe_map] at h2
    exact h2
  rw [haff_coe, hinter_prod, ← AffineSubspace.coe_prod, ← affineSpan_prod_eq]

private lemma exists_mem_intrinsicInterior_flatHyperplane_of_isSplitFlacet
    (K : Matroid α) [K.Finite] {F : Set α} (hF : IsSplitFlacet K F) :
    ∃ x ∈ intrinsicInterior ℝ (baseHullCube K),
      x ∈ (flatHyperplane K F : Set (K.E → ℝ)) := by
  let _ : Fintype K.E := K.ground_finite.fintype
  obtain ⟨g, hg⟩ := flatContinuousAffineMap K F
  obtain ⟨x₁, hx₁cube, hx₁not⟩ := exists_of_ssubset hF.isPolytopeSplit.2.2.2.1
  obtain ⟨x₂, hx₂cube, hx₂not⟩ := exists_of_ssubset hF.isPolytopeSplit.2.2.2.2.1
  have hx₁pos : 0 < g x₁ := by
    rw [hg]; by_contra hle; push Not at hle
    exact hx₁not ⟨hx₁cube, mem_halfspaceLe_iff.mpr (by linarith)⟩
  have hx₂neg : g x₂ < 0 := by
    rw [hg]; by_contra hge; push Not at hge
    exact hx₂not ⟨hx₂cube, mem_halfspaceGe_iff.mpr (by linarith)⟩
  obtain ⟨y, hyint, hyg0⟩ :=
    exists_mem_intrinsicInterior_eq_zero (convex_baseHullCube K) g ⟨x₂, hx₂cube, hx₂neg⟩
      ⟨x₁, hx₁cube, hx₁pos⟩
  rw [hg] at hyg0
  exact ⟨y, hyint, mem_flatHyperplane_iff.mpr (by linarith)⟩

private lemma isSeparator_restrict_of_subset {M : Matroid α} {X Y : Set α}
    (hX : M.IsSeparator X) (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) :
    (M ↾ Y).IsSeparator X := by
  refine ⟨by rw [restrict_ground_eq]; exact hXY, fun I hIY ↦ ?_⟩
  rw [restrict_ground_eq] at hIY
  rw [restrict_indep_iff, restrict_indep_iff, restrict_indep_iff,
    and_iff_left hIY, and_iff_left (inter_subset_left.trans hIY),
    and_iff_left (Set.sdiff_subset.trans hIY)]
  exact hX.2 (hIY.trans hYE)

/-- **Component Characterization of Split Matroids (Joswig–Schröter Proposition 15 /
Cameron–Mayhew Proposition 2.7)**: a finite matroid `M` is a split matroid if and only if
every connected component `C` of `M` is a split matroid and at most one connected component is
non-uniform. -/
theorem isHyperplaneSplitMatroid_iff_forall_connectedComponents (M : Matroid α) [M.Finite] :
    IsHyperplaneSplitMatroid M ↔
      (∀ C ∈ M.connectedComponents, IsHyperplaneSplitMatroid (M ↾ C)) ∧
        Subsingleton {C ∈ M.connectedComponents | ¬ IsUniform (M ↾ C)} := by
  classical
  let _ : Fintype M.E := M.ground_finite.fintype
  constructor
  · intro hM
    rw [isHyperplaneSplitMatroid_iff] at hM
    have hcomp_split : ∀ C ∈ M.connectedComponents, IsHyperplaneSplitMatroid (M ↾ C) := by
      intro C hC
      have hCsep : M.IsSeparator C := isSeparator_of_mem_connectedComponents hC
      have _ : (M ↾ C).Finite := ⟨M.set_finite C hCsep.subset_ground⟩
      have _ : (M ↾ (M.E \ C)).Finite := ⟨M.ground_finite.sdiff⟩
      let _ : Fintype (M ↾ C).E := (M ↾ C).ground_finite.fintype
      let _ : Fintype (M ↾ (M.E \ C)).E := (M ↾ (M.E \ C)).ground_finite.fintype
      rw [isHyperplaneSplitMatroid_iff]
      intro F G hF hG hHne
      have hFC : F ⊆ C := by have := hF.isFlacet.subset_ground; rwa [restrict_ground_eq] at this
      have hGC : G ⊆ C := by have := hG.isFlacet.subset_ground; rwa [restrict_ground_eq] at this
      have hFM : IsSplitFlacet M (F ∪ M.closure ∅) :=
        isSplitFlacet_union_loops_of_isSeparator_left hCsep hFC hF
      have hGM : IsSplitFlacet M (G ∪ M.closure ∅) :=
        isSplitFlacet_union_loops_of_isSeparator_left hCsep hGC hG
      have hHF_prod := sepCoordAE_image_splitHyperplane_of_isSeparator M hCsep hFC
      have hHG_prod := sepCoordAE_image_splitHyperplane_of_isSeparator M hCsep hGC
      obtain ⟨q₀, hq₀⟩ := baseHullCube_nonempty (M ↾ (M.E \ C))
      have hq₀aff : q₀ ∈ (affineSpan ℝ (baseHullCube (M ↾ (M.E \ C))) :
          Set ((M ↾ (M.E \ C)).E → ℝ)) := subset_affineSpan ℝ _ hq₀
      have hHne_M : affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) ≠
          affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))) := fun hEq ↦
        hHne (SetLike.coe_injective (Set.ext fun u ↦ by
          have himg := congr_arg ((sepCoordAE M hCsep.subset_ground) '' ·)
            (congr_arg (fun A : AffineSubspace ℝ (M.E → ℝ) ↦ (A : Set _)) hEq)
          rw [hHF_prod, hHG_prod] at himg
          exact ⟨fun hu ↦ (Set.ext_iff.mp himg (u, q₀) |>.mp ⟨hu, hq₀aff⟩).1,
            fun hu ↦ (Set.ext_iff.mp himg (u, q₀) |>.mpr ⟨hu, hq₀aff⟩).1⟩))
      have hHne_M' :
          affineSpan ℝ (baseHullCube M ∩
            (flatHyperplane M (F ∪ M.closure ∅) : Set (M.E → ℝ))) ≠
          affineSpan ℝ (baseHullCube M ∩
            (flatHyperplane M (G ∪ M.closure ∅) : Set (M.E → ℝ))) := by
        simpa only [baseHullCube_inter_flatHyperplane_union_closure_empty] using hHne_M
      have hcomp := hM (F ∪ M.closure ∅) (G ∪ M.closure ∅) hFM hGM hHne_M'
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty,
        baseHullCube_inter_flatHyperplane_union_closure_empty] at hcomp
      rw [areCompatibleSplitHyperplanes_iff, Set.disjoint_left] at hcomp ⊢
      intro u ⟨huF, huG⟩ huint
      obtain ⟨v, hvint⟩ := intrinsicInterior_baseHullCube_nonempty (M ↾ (M.E \ C))
      have hvaff : v ∈ (affineSpan ℝ (baseHullCube (M ↾ (M.E \ C))) :
          Set ((M ↾ (M.E \ C)).E → ℝ)) :=
        subset_affineSpan ℝ _ (intrinsicInterior_subset hvint)
      obtain ⟨x, hxF, hxp⟩ := (Set.ext_iff.mp hHF_prod (u, v)).mpr ⟨huF, hvaff⟩
      have hxG : x ∈ (affineSpan ℝ (baseHullCube M ∩
          (flatHyperplane M G : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
        obtain ⟨x', hxG', hxp'⟩ := (Set.ext_iff.mp hHG_prod (u, v)).mpr ⟨huG, hvaff⟩
        exact ((sepCoordAE M hCsep.subset_ground).injective (hxp'.trans hxp.symm)) ▸ hxG'
      have hxint : x ∈ intrinsicInterior ℝ (baseHullCube M) := by
        have hmem_int : sepCoordAE M hCsep.subset_ground x ∈
            intrinsicInterior ℝ ((sepCoordAE M hCsep.subset_ground) '' baseHullCube M) := by
          rw [sepCoordAE_image_baseHullCube_of_isSeparator M hCsep, intrinsicInterior_prod_eq, hxp]
          exact ⟨huint, hvint⟩
        rw [← sepCoordAE_image_intrinsicInterior M hCsep.subset_ground] at hmem_int
        obtain ⟨y, hyint, hyx⟩ := hmem_int
        exact ((sepCoordAE M hCsep.subset_ground).injective hyx) ▸ hyint
      exact hcomp ⟨hxF, hxG⟩ hxint
    refine ⟨hcomp_split, ⟨fun ⟨C₁, hC₁, hnot₁⟩ ⟨C₂, hC₂, hnot₂⟩ ↦ Subtype.ext ?_⟩⟩
    by_contra hC₁₂
    have hC₁sep : M.IsSeparator C₁ := isSeparator_of_mem_connectedComponents hC₁
    have hC₂sep : M.IsSeparator C₂ := isSeparator_of_mem_connectedComponents hC₂
    have _ : (M ↾ C₁).Finite := ⟨M.set_finite C₁ hC₁sep.subset_ground⟩
    have _ : (M ↾ C₂).Finite := ⟨M.set_finite C₂ hC₂sep.subset_ground⟩
    have _ : (M ↾ (M.E \ C₁)).Finite := ⟨M.ground_finite.sdiff⟩
    have _ : (M ↾ C₁).Connected := connected_restrict_of_mem_connectedComponents hC₁
    have _ : (M ↾ C₂).Connected := connected_restrict_of_mem_connectedComponents hC₂
    let _ : Fintype (M ↾ C₁).E := (M ↾ C₁).ground_finite.fintype
    let _ : Fintype (M ↾ (M.E \ C₁)).E := (M ↾ (M.E \ C₁)).ground_finite.fintype
    obtain ⟨F₁, hF₁⟩ := exists_isSplitFlacet_of_connected_not_isUniform (M ↾ C₁) hnot₁
    obtain ⟨F₂, hF₂⟩ := exists_isSplitFlacet_of_connected_not_isUniform (M ↾ C₂) hnot₂
    have hF₁C₁ : F₁ ⊆ C₁ := by have := hF₁.isFlacet.subset_ground; rwa [restrict_ground_eq] at this
    have hF₂C₂ : F₂ ⊆ C₂ := by have := hF₂.isFlacet.subset_ground; rwa [restrict_ground_eq] at this
    have hdisj12 : Disjoint C₁ C₂ := disjoint_of_mem_connectedComponents_ne hC₁ hC₂ hC₁₂
    have hC₂_sub_compl : C₂ ⊆ M.E \ C₁ := fun x hx ↦
      ⟨hC₂sep.subset_ground hx, hdisj12.notMem_of_mem_right hx⟩
    have hC₂sep_compl : (M ↾ (M.E \ C₁)).IsSeparator C₂ :=
      isSeparator_restrict_of_subset hC₂sep hC₂_sub_compl Set.sdiff_subset
    have heq2 : (M ↾ (M.E \ C₁)) ↾ C₂ = M ↾ C₂ := restrict_restrict_eq _ hC₂_sub_compl
    have _ : ((M ↾ (M.E \ C₁)) ↾ C₂).Finite :=
      ⟨M.set_finite C₂ (hC₂_sub_compl.trans Set.sdiff_subset)⟩
    have hF₂_rest : IsSplitFlacet ((M ↾ (M.E \ C₁)) ↾ C₂) F₂ := by
      have : ∀ K : Matroid α, K = M ↾ C₂ → ∀ [K.Finite], IsSplitFlacet K F₂ := by
        rintro _ rfl _; exact hF₂
      exact this _ heq2
    have hF₂_compl : IsSplitFlacet (M ↾ (M.E \ C₁)) (F₂ ∪ (M ↾ (M.E \ C₁)).closure ∅) :=
      isSplitFlacet_union_loops_of_isSeparator_left hC₂sep_compl hF₂C₂ hF₂_rest
    have hF₁M : IsSplitFlacet M (F₁ ∪ M.closure ∅) :=
      isSplitFlacet_union_loops_of_isSeparator_left hC₁sep hF₁C₁ hF₁
    have hF₂M : IsSplitFlacet M (F₂ ∪ M.closure ∅) := by
      have hsub_un : F₂ ∪ (M ↾ (M.E \ C₁)).closure ∅ ⊆ M.E \ C₁ :=
        union_subset (hF₂C₂.trans hC₂_sub_compl) ((M ↾ (M.E \ C₁)).closure_subset_ground ∅ |>.trans
          (by rw [restrict_ground_eq]))
      have h_un_eq : (F₂ ∪ (M ↾ (M.E \ C₁)).closure ∅) ∪ M.closure ∅ = F₂ ∪ M.closure ∅ := by
        rw [union_assoc]
        congr 1
        refine union_eq_right.mpr ?_
        rw [restrict_closure_eq _ (empty_subset _) Set.sdiff_subset]
        exact inter_subset_left
      exact h_un_eq ▸ isSplitFlacet_union_loops_of_isSeparator_left hC₁sep.compl hsub_un hF₂_compl
    obtain ⟨u₁, hu₁int, hu₁H⟩ :=
      exists_mem_intrinsicInterior_flatHyperplane_of_isSplitFlacet (M ↾ C₁) hF₁
    obtain ⟨v₁, hv₁int, hv₁H⟩ :=
      exists_mem_intrinsicInterior_flatHyperplane_of_isSplitFlacet (M ↾ (M.E \ C₁)) hF₂_compl
    have hu₁cube : u₁ ∈ baseHullCube (M ↾ C₁) := intrinsicInterior_subset hu₁int
    have hv₁cube : v₁ ∈ baseHullCube (M ↾ (M.E \ C₁)) := intrinsicInterior_subset hv₁int
    obtain ⟨x, hxcube, hxp⟩ := (Set.ext_iff.mp
      (sepCoordAE_image_baseHullCube_of_isSeparator M hC₁sep) (u₁, v₁)).mpr ⟨hu₁cube, hv₁cube⟩
    have hHF₁_prod := sepCoordAE_image_splitHyperplane_of_isSeparator M hC₁sep hF₁C₁
    have hxF₁ : x ∈ (affineSpan ℝ (baseHullCube M ∩
        (flatHyperplane M (F₁ ∪ M.closure ∅) : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty]
      obtain ⟨x', hxF', hxp'⟩ := (Set.ext_iff.mp hHF₁_prod (u₁, v₁)).mpr
        ⟨subset_affineSpan ℝ _ ⟨hu₁cube, hu₁H⟩, subset_affineSpan ℝ _ hv₁cube⟩
      exact ((sepCoordAE M hC₁sep.subset_ground).injective (hxp'.trans hxp.symm)) ▸ hxF'
    have hxF₂ : x ∈ (affineSpan ℝ (baseHullCube M ∩
        (flatHyperplane M (F₂ ∪ M.closure ∅) : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty]
      refine subset_affineSpan ℝ _ ⟨hxcube, mem_flatHyperplane_iff.mpr ?_⟩
      let emb₂ : (M ↾ (M.E \ C₁)).E ↪ M.E :=
        ⟨fun b ↦ ⟨b.1, b.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have himg₂ : (groundFinset (M ↾ (M.E \ C₁)) F₂).map emb₂ = groundFinset M F₂ := by
        ext e; rw [Finset.mem_map, mem_groundFinset_iff]
        refine ⟨fun ⟨b, hb, hbe⟩ ↦ by
            have h1 := mem_groundFinset_iff.mp hb
            rwa [← (congr_arg Subtype.val hbe : b.1 = e.1)],
          fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hC₂_sub_compl (hF₂C₂ he)⟩,
            mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
      have hsum₂ : ∑ e ∈ groundFinset M F₂, x e =
          ∑ b ∈ groundFinset (M ↾ (M.E \ C₁)) F₂,
            (sepCoordAE M hC₁sep.subset_ground x).2 b := by
        rw [← himg₂, Finset.sum_map]; rfl
      have hv₁H' : v₁ ∈ baseHullCube (M ↾ (M.E \ C₁)) ∩
          (flatHyperplane (M ↾ (M.E \ C₁)) (F₂ ∪ (M ↾ (M.E \ C₁)).closure ∅) :
            Set ((M ↾ (M.E \ C₁)).E → ℝ)) := ⟨hv₁cube, hv₁H⟩
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty] at hv₁H'
      rw [hsum₂, congr_arg Prod.snd hxp]
      exact (mem_flatHyperplane_iff.mp hv₁H'.2).trans
        (by rw [restrict_rk_eq', inter_eq_left.mpr (hF₂C₂.trans hC₂_sub_compl)])
    have hxint : x ∈ intrinsicInterior ℝ (baseHullCube M) := by
      have hmem_int : sepCoordAE M hC₁sep.subset_ground x ∈
          intrinsicInterior ℝ ((sepCoordAE M hC₁sep.subset_ground) '' baseHullCube M) := by
        rw [sepCoordAE_image_baseHullCube_of_isSeparator M hC₁sep, intrinsicInterior_prod_eq, hxp]
        exact ⟨hu₁int, hv₁int⟩
      rw [← sepCoordAE_image_intrinsicInterior M hC₁sep.subset_ground] at hmem_int
      obtain ⟨y, hyint, hyx⟩ := hmem_int
      exact ((sepCoordAE M hC₁sep.subset_ground).injective hyx) ▸ hyint
    have hHne12 : affineSpan ℝ (baseHullCube M ∩
        (flatHyperplane M (F₁ ∪ M.closure ∅) : Set (M.E → ℝ))) ≠
        affineSpan ℝ (baseHullCube M ∩
          (flatHyperplane M (F₂ ∪ M.closure ∅) : Set (M.E → ℝ))) := by
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty,
        baseHullCube_inter_flatHyperplane_union_closure_empty]
      intro hEq
      obtain ⟨v₂, hv₂cube, hv₂not⟩ := exists_of_ssubset hF₂_compl.isPolytopeSplit.2.2.2.1
      rw [baseHullCube_inter_halfspaceLe_union_closure_empty] at hv₂not
      obtain ⟨y, hycube, hyp⟩ := (Set.ext_iff.mp
        (sepCoordAE_image_baseHullCube_of_isSeparator M hC₁sep) (u₁, v₂)).mpr ⟨hu₁cube, hv₂cube⟩
      have hyF₁ : y ∈ (affineSpan ℝ (baseHullCube M ∩
          (flatHyperplane M F₁ : Set (M.E → ℝ))) : Set (M.E → ℝ)) := by
        obtain ⟨y', hyF', hyp'⟩ := (Set.ext_iff.mp hHF₁_prod (u₁, v₂)).mpr
          ⟨subset_affineSpan ℝ _ ⟨hu₁cube, hu₁H⟩, subset_affineSpan ℝ _ hv₂cube⟩
        exact ((sepCoordAE M hC₁sep.subset_ground).injective (hyp'.trans hyp.symm)) ▸ hyF'
      rw [hEq] at hyF₁
      have hy_sum := AffineMap.eqOn_affineSpan (f := (flatCoordLM M F₂).toAffineMap)
        (g := AffineMap.const ℝ (M.E → ℝ) (M.rk F₂ : ℝ))
        (s := baseHullCube M ∩ (flatHyperplane M F₂ : Set (M.E → ℝ)))
        (fun z hz ↦ by simpa [flatCoordLM_apply] using mem_flatHyperplane_iff.mp hz.2) hyF₁
      simp only [AffineMap.const_apply] at hy_sum
      change flatCoordLM M F₂ y = (M.rk F₂ : ℝ) at hy_sum
      rw [flatCoordLM_apply] at hy_sum
      let emb₂ : (M ↾ (M.E \ C₁)).E ↪ M.E :=
        ⟨fun b ↦ ⟨b.1, b.2.1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have himg₂ : (groundFinset (M ↾ (M.E \ C₁)) F₂).map emb₂ = groundFinset M F₂ := by
        ext e; rw [Finset.mem_map, mem_groundFinset_iff]
        refine ⟨fun ⟨b, hb, hbe⟩ ↦ by
            have h1 := mem_groundFinset_iff.mp hb
            rwa [← (congr_arg Subtype.val hbe : b.1 = e.1)],
          fun he ↦ ⟨⟨e.1, by rw [restrict_ground_eq]; exact hC₂_sub_compl (hF₂C₂ he)⟩,
            mem_groundFinset_iff.mpr he, Subtype.ext rfl⟩⟩
      have hsum₂ : ∑ b ∈ groundFinset (M ↾ (M.E \ C₁)) F₂, v₂ b =
          ∑ e ∈ groundFinset M F₂, y e := by
        have hv₂_eq : v₂ = (sepCoordAE M hC₁sep.subset_ground y).2 := (congr_arg Prod.snd hyp).symm
        rw [hv₂_eq, ← himg₂, Finset.sum_map]
        rfl
      refine hv₂not ⟨hv₂cube, mem_halfspaceLe_iff.mpr ?_⟩
      rw [hsum₂, hy_sum, restrict_rk_eq', inter_eq_left.mpr (hF₂C₂.trans hC₂_sub_compl)]
    exact disjoint_left.mp (hM (F₁ ∪ M.closure ∅) (F₂ ∪ M.closure ∅) hF₁M hF₂M hHne12)
      ⟨hxF₁, hxF₂⟩ hxint
  · rintro ⟨hcomp_split, hsub⟩
    rw [isHyperplaneSplitMatroid_iff]
    intro F G hF hG hHne
    obtain ⟨C₁, hC₁, hFC₁_eq, hFC₁_split⟩ := exists_connectedComponent_isSplitFlacet hF
    obtain ⟨C₂, hC₂, hGC₂_eq, hGC₂_split⟩ := exists_connectedComponent_isSplitFlacet hG
    have _ : (M ↾ C₁).Finite := ⟨M.set_finite C₁ (subset_ground_of_mem_connectedComponents hC₁)⟩
    have _ : (M ↾ C₂).Finite := ⟨M.set_finite C₂ (subset_ground_of_mem_connectedComponents hC₂)⟩
    have hnot₁ : ¬ IsUniform (M ↾ C₁) := fun hU ↦ isUniform_not_isSplitFlacet hU (F ∩ C₁) hFC₁_split
    have hnot₂ : ¬ IsUniform (M ↾ C₂) := fun hU ↦ isUniform_not_isSplitFlacet hU (G ∩ C₂) hGC₂_split
    have hCeq : C₁ = C₂ :=
      congr_arg Subtype.val (hsub.elim ⟨C₁, hC₁, hnot₁⟩ ⟨C₂, hC₂, hnot₂⟩)
    subst hCeq
    have hCsep : M.IsSeparator C₁ := isSeparator_of_mem_connectedComponents hC₁
    have _ : (M ↾ (M.E \ C₁)).Finite := ⟨M.ground_finite.sdiff⟩
    let _ : Fintype (M ↾ C₁).E := (M ↾ C₁).ground_finite.fintype
    have hHF_prod :=
      sepCoordAE_image_splitHyperplane_of_isSeparator M hCsep (K := F ∩ C₁) inter_subset_right
    have hHG_prod :=
      sepCoordAE_image_splitHyperplane_of_isSeparator M hCsep (K := G ∩ C₁) inter_subset_right
    have hH_F_eq :
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M F : Set (M.E → ℝ))) : Set (M.E → ℝ)) =
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M (F ∩ C₁) : Set (M.E → ℝ))) :
          Set (M.E → ℝ)) := by
      conv_lhs => rw [hFC₁_eq]
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty]
    have hH_G_eq :
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M G : Set (M.E → ℝ))) : Set (M.E → ℝ)) =
        (affineSpan ℝ (baseHullCube M ∩ (flatHyperplane M (G ∩ C₁) : Set (M.E → ℝ))) :
          Set (M.E → ℝ)) := by
      conv_lhs => rw [hGC₂_eq]
      rw [baseHullCube_inter_flatHyperplane_union_closure_empty]
    have hHne_C : affineSpan ℝ (baseHullCube (M ↾ C₁) ∩
        (flatHyperplane (M ↾ C₁) (F ∩ C₁) : Set ((M ↾ C₁).E → ℝ))) ≠
        affineSpan ℝ (baseHullCube (M ↾ C₁) ∩
          (flatHyperplane (M ↾ C₁) (G ∩ C₁) : Set ((M ↾ C₁).E → ℝ))) := fun hEq ↦
      hHne (SetLike.coe_injective (by
        rw [hH_F_eq, hH_G_eq]
        exact (sepCoordAE M hCsep.subset_ground).injective.image_injective
          (by rw [hHF_prod, hHG_prod, hEq])))
    have hcompC := (isHyperplaneSplitMatroid_iff.mp (hcomp_split C₁ hC₁))
      (F ∩ C₁) (G ∩ C₁) hFC₁_split hGC₂_split hHne_C
    rw [areCompatibleSplitHyperplanes_iff, Set.disjoint_left] at hcompC ⊢
    intro x ⟨hxF, hxG⟩ hxint
    rw [hH_F_eq] at hxF
    rw [hH_G_eq] at hxG
    have hxpF := (Set.ext_iff.mp hHF_prod (sepCoordAE M hCsep.subset_ground x)).mp ⟨x, hxF, rfl⟩
    have hxpG := (Set.ext_iff.mp hHG_prod (sepCoordAE M hCsep.subset_ground x)).mp ⟨x, hxG, rfl⟩
    have hxpint : sepCoordAE M hCsep.subset_ground x ∈
        intrinsicInterior ℝ (baseHullCube (M ↾ C₁)) ×ˢ
          intrinsicInterior ℝ (baseHullCube (M ↾ (M.E \ C₁))) := by
      rw [← intrinsicInterior_prod_eq, ← sepCoordAE_image_baseHullCube_of_isSeparator M hCsep,
        ← sepCoordAE_image_intrinsicInterior M hCsep.subset_ground]
      exact ⟨x, hxint, rfl⟩
    exact hcompC ⟨hxpF.1, hxpG.1⟩ hxpint.1

end ComponentStructure

section DirectSumAndElementary

variable {α β : Type*}

private noncomputable def sumRestrictInlIso' (M₁ : Matroid α) (M₂ : Matroid β) :
    M₁.Iso ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)) := by
  classical
  let f : M₁.E ≃ ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)).E :=
    { toFun := fun a ↦ ⟨Sum.inl a.1, by rw [restrict_ground_eq]; exact ⟨a.1, a.2, rfl⟩⟩
      invFun := fun x ↦
        have hx : x.1 ∈ Sum.inl '' M₁.E := by simpa [restrict_ground_eq] using x.2
        ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
      left_inv := fun a ↦ Subtype.ext (Sum.inl_injective (Classical.choose_spec
        (show Sum.inl a.1 ∈ Sum.inl '' M₁.E from ⟨a.1, a.2, rfl⟩)).2)
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec
        (by simpa [restrict_ground_eq] using x.2 : x.1 ∈ Sum.inl '' M₁.E)).2 }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have hsub : ((↑) '' (f '' I) : Set (α ⊕ β)) ⊆ Sum.inl '' M₁.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; simpa [restrict_ground_eq] using hx
  have hpreL : Sum.inl ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ((↑) '' I : Set α) := by
    ext a; constructor
    · rintro ⟨_, ⟨a', ha'I, rfl⟩, h⟩; exact ⟨a', ha'I, Sum.inl.inj h⟩
    · rintro ⟨a', ha'I, rfl⟩; exact ⟨f a', ⟨a', ha'I, rfl⟩, rfl⟩
  have hpreR : Sum.inr ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ∅ := by
    ext b; simp only [mem_preimage, mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨a', _, rfl⟩, h⟩; dsimp [f] at h; nomatch h
  rw [restrict_indep_iff, and_iff_left hsub, sum_indep_iff, hpreL, hpreR,
    and_iff_left M₂.empty_indep]

private noncomputable def sumRestrictInrIso' (M₁ : Matroid α) (M₂ : Matroid β) :
    M₂.Iso ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)) := by
  classical
  let f : M₂.E ≃ ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)).E :=
    { toFun := fun b ↦ ⟨Sum.inr b.1, by rw [restrict_ground_eq]; exact ⟨b.1, b.2, rfl⟩⟩
      invFun := fun y ↦
        have hy : y.1 ∈ Sum.inr '' M₂.E := by simpa [restrict_ground_eq] using y.2
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun b ↦ Subtype.ext (Sum.inr_injective (Classical.choose_spec
        (show Sum.inr b.1 ∈ Sum.inr '' M₂.E from ⟨b.1, b.2, rfl⟩)).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec
        (by simpa [restrict_ground_eq] using y.2 : y.1 ∈ Sum.inr '' M₂.E)).2 }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have hsub : ((↑) '' (f '' I) : Set (α ⊕ β)) ⊆ Sum.inr '' M₂.E := by
    rintro _ ⟨⟨_, hy⟩, _, rfl⟩; simpa [restrict_ground_eq] using hy
  have hpreL : Sum.inl ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ∅ := by
    ext a; simp only [mem_preimage, mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨b', _, rfl⟩, h⟩; dsimp [f] at h; nomatch h
  have hpreR : Sum.inr ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ((↑) '' I : Set β) := by
    ext b; constructor
    · rintro ⟨_, ⟨b', hb'I, rfl⟩, h⟩; exact ⟨b', hb'I, Sum.inr.inj h⟩
    · rintro ⟨b', hb'I, rfl⟩; exact ⟨f b', ⟨b', hb'I, rfl⟩, rfl⟩
  rw [restrict_indep_iff, and_iff_left hsub, sum_indep_iff, hpreL, hpreR,
    and_iff_right M₁.empty_indep]

private lemma sumRestrictInlIso'_image (M₁ : Matroid α) (M₂ : Matroid β) {C : Set α}
    (hC : C ⊆ M₁.E) : (sumRestrictInlIso' M₁ M₂).image C = Sum.inl '' C := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, haC, rfl⟩, rfl⟩
    exact ⟨a.1, haC, rfl⟩
  · rintro ⟨a, haC, rfl⟩
    exact ⟨(sumRestrictInlIso' M₁ M₂).toEquiv ⟨a, hC haC⟩, ⟨⟨a, hC haC⟩, haC, rfl⟩, rfl⟩

private lemma sumRestrictInrIso'_image (M₁ : Matroid α) (M₂ : Matroid β) {D : Set β}
    (hD : D ⊆ M₂.E) : (sumRestrictInrIso' M₁ M₂).image D = Sum.inr '' D := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨b, hbD, rfl⟩, rfl⟩
    exact ⟨b.1, hbD, rfl⟩
  · rintro ⟨b, hbD, rfl⟩
    exact ⟨(sumRestrictInrIso' M₁ M₂).toEquiv ⟨b, hD hbD⟩, ⟨⟨b, hD hbD⟩, hbD, rfl⟩, rfl⟩

private lemma sum_isSeparator_inl (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂).IsSeparator (Sum.inl '' M₁.E) := by
  refine ⟨by rw [sum_ground]; exact subset_union_left, fun I hIE ↦ ?_⟩
  rw [sum_ground] at hIE
  have h1 : Sum.inl ⁻¹' (I ∩ (Sum.inl '' M₁.E)) = Sum.inl ⁻¹' I := by
    ext a; simp only [mem_preimage, Set.mem_inter_iff, mem_image]
    refine ⟨And.left, fun haI ↦ ⟨haI, ?_⟩⟩
    rcases hIE haI with ⟨x, hx, h⟩ | ⟨y, _, h⟩
    · exact ⟨x, hx, h⟩
    · nomatch h
  have h2 : Sum.inr ⁻¹' (I ∩ (Sum.inl '' M₁.E)) = ∅ := by
    ext b; simp only [mem_preimage, Set.mem_inter_iff, mem_image, mem_empty_iff_false, iff_false]
    rintro ⟨_, x, _, h⟩; nomatch h
  have h3 : Sum.inl ⁻¹' (I \ (Sum.inl '' M₁.E)) = ∅ := by
    ext a; simp only [mem_preimage, Set.mem_sdiff, mem_image, mem_empty_iff_false, iff_false]
    rintro ⟨haI, hnot⟩
    rcases hIE haI with ⟨x, hx, h⟩ | ⟨y, _, h⟩
    · exact hnot ⟨x, hx, h⟩
    · nomatch h
  have h4 : Sum.inr ⁻¹' (I \ (Sum.inl '' M₁.E)) = Sum.inr ⁻¹' I := by
    ext b; simp only [mem_preimage, Set.mem_sdiff, mem_image]
    refine ⟨And.left, fun hbI ↦ ⟨hbI, ?_⟩⟩
    rintro ⟨x, _, h⟩; nomatch h
  rw [sum_indep_iff, sum_indep_iff, sum_indep_iff, h1, h2, h3, h4,
    and_iff_left M₂.empty_indep, and_iff_right M₁.empty_indep]

private lemma iso_isCircuit_image {γ δ : Type*} {K : Matroid γ} {L : Matroid δ} (e : K.Iso L)
    {C : Set γ} (hC : K.IsCircuit C) : L.IsCircuit (e.image C) := by
  have hCE : C ⊆ K.E := hC.subset_ground
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff,
    and_iff_left (e.image_subset_ground C), e.indep_image_iff hCE]
  refine ⟨hC.not_indep, fun y hy ↦ ?_⟩
  obtain ⟨_, ⟨x, hxC, rfl⟩, rfl⟩ := hy
  have hdiff : e.image C \ {(e.toEquiv x).1} = e.image (C \ {x.1}) := by
    ext z
    constructor
    · rintro ⟨⟨_, ⟨a, haC, rfl⟩, rfl⟩, hne⟩
      refine ⟨e.toEquiv a, ⟨a, ⟨haC, fun hax ↦ hne ?_⟩, rfl⟩, rfl⟩
      exact congr_arg (fun u : K.E ↦ (e.toEquiv u).1) (Subtype.ext hax)
    · rintro ⟨_, ⟨a, ⟨haC, hax⟩, rfl⟩, rfl⟩
      refine ⟨⟨e.toEquiv a, ⟨a, haC, rfl⟩, rfl⟩, fun hEq ↦ hax ?_⟩
      exact congr_arg Subtype.val (e.toEquiv.injective (Subtype.ext hEq))
  rw [hdiff, e.indep_image_iff (Set.sdiff_subset.trans hCE)]
  exact hC.sdiff_singleton_indep hxC

private lemma iso_circuitRel {γ δ : Type*} {K : Matroid γ} {L : Matroid δ} (e : K.Iso L)
    {x y : K.E} (h : K.CircuitRel x.1 y.1) :
    L.CircuitRel (e.toEquiv x).1 (e.toEquiv y).1 := by
  rcases h with ⟨hxy, _⟩ | ⟨C, hC, hxC, hyC⟩
  · rw [Subtype.ext hxy]; exact circuitRel_refl (e.toEquiv y).2
  · exact (iso_isCircuit_image e hC).circuitRel
      ⟨e.toEquiv x, ⟨x, hxC, rfl⟩, rfl⟩ ⟨e.toEquiv y, ⟨y, hyC, rfl⟩, rfl⟩

private lemma connectedComponents_of_iso {γ δ : Type*} {K : Matroid γ} {L : Matroid δ}
    (e : K.Iso L) : L.connectedComponents = (fun C ↦ e.image C) '' K.connectedComponents := by
  ext D; simp only [mem_connectedComponents_iff, mem_image]
  constructor
  · rintro ⟨y, hyL, rfl⟩
    let x : K.E := e.toEquiv.symm ⟨y, hyL⟩
    refine ⟨{f ∈ K.E | K.CircuitRel x.1 f}, ⟨x.1, x.2, rfl⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨_, ⟨w, hxw, rfl⟩, rfl⟩
      have hrel := iso_circuitRel e (x := x) (y := w) hxw.2
      have hxy : (e.toEquiv x).1 = y := congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hyL⟩)
      rw [hxy] at hrel
      exact ⟨(e.toEquiv w).2, hrel⟩
    · rintro ⟨hzL, hyz⟩
      let w : K.E := e.toEquiv.symm ⟨z, hzL⟩
      have hrel : K.CircuitRel x.1 w.1 := by
        have h1 := iso_circuitRel e.symm (x := ⟨y, hyL⟩) (y := ⟨z, hzL⟩) hyz
        simpa [x, w] using h1
      refine ⟨e.toEquiv w, ⟨w, ⟨w.2, hrel⟩, rfl⟩, ?_⟩
      exact congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨z, hzL⟩)
  · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    refine ⟨(e.toEquiv ⟨x, hxK⟩).1, (e.toEquiv ⟨x, hxK⟩).2, ?_⟩
    ext z
    constructor
    · rintro ⟨_, ⟨w, hxw, rfl⟩, rfl⟩
      exact ⟨(e.toEquiv w).2, iso_circuitRel e (x := ⟨x, hxK⟩) (y := w) hxw.2⟩
    · rintro ⟨hzL, hxz⟩
      let w : K.E := e.toEquiv.symm ⟨z, hzL⟩
      have hrel : K.CircuitRel x w.1 := by
        have h1 := iso_circuitRel e.symm (x := e.toEquiv ⟨x, hxK⟩) (y := ⟨z, hzL⟩) hxz
        simpa [w] using h1
      refine ⟨e.toEquiv w, ⟨w, ⟨w.2, hrel⟩, rfl⟩, ?_⟩
      exact congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨z, hzL⟩)

private lemma connectedComponents_sum (M₁ : Matroid α) (M₂ : Matroid β) :
    (M₁.sum M₂).connectedComponents =
      ((fun C ↦ Sum.inl '' C) '' M₁.connectedComponents) ∪
        ((fun D ↦ Sum.inr '' D) '' M₂.connectedComponents) := by
  have hsepL := sum_isSeparator_inl M₁ M₂
  have hcompl : (M₁.sum M₂).E \ (Sum.inl '' M₁.E) = Sum.inr '' M₂.E := by
    ext x; cases x <;> simp
  have hsepR : (M₁.sum M₂).IsSeparator (Sum.inr '' M₂.E) := hcompl ▸ hsepL.compl
  ext S; constructor
  · intro hS
    obtain ⟨z, hzE, rfl⟩ := mem_connectedComponents_iff.mp hS
    rw [sum_ground, mem_union] at hzE
    rcases hzE with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · left
      have hsub : {f ∈ (M₁.sum M₂).E | (M₁.sum M₂).CircuitRel (Sum.inl a) f} ⊆
          Sum.inl '' M₁.E := fun f hf ↦ hsepL.mem_of_circuitRel ⟨a, ha, rfl⟩ hf.2
      have hmem : {f ∈ (M₁.sum M₂).E | (M₁.sum M₂).CircuitRel (Sum.inl a) f} ∈
          ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)).connectedComponents := by
        rw [connectedComponents_restrict_separator hsepL]; exact ⟨hS, hsub⟩
      rw [connectedComponents_of_iso (sumRestrictInlIso' M₁ M₂)] at hmem
      obtain ⟨C, hC, hEq⟩ := hmem
      exact ⟨C, hC, (sumRestrictInlIso'_image M₁ M₂
        (subset_ground_of_mem_connectedComponents hC)).symm.trans hEq⟩
    · right
      have hsub : {f ∈ (M₁.sum M₂).E | (M₁.sum M₂).CircuitRel (Sum.inr b) f} ⊆
          Sum.inr '' M₂.E := fun f hf ↦ hsepR.mem_of_circuitRel ⟨b, hb, rfl⟩ hf.2
      have hmem : {f ∈ (M₁.sum M₂).E | (M₁.sum M₂).CircuitRel (Sum.inr b) f} ∈
          ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)).connectedComponents := by
        rw [connectedComponents_restrict_separator hsepR]; exact ⟨hS, hsub⟩
      rw [connectedComponents_of_iso (sumRestrictInrIso' M₁ M₂)] at hmem
      obtain ⟨D, hD, hEq⟩ := hmem
      exact ⟨D, hD, (sumRestrictInrIso'_image M₁ M₂
        (subset_ground_of_mem_connectedComponents hD)).symm.trans hEq⟩
  · rintro (⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩)
    · have hmem : (sumRestrictInlIso' M₁ M₂).image C ∈
          ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)).connectedComponents := by
        rw [connectedComponents_of_iso (sumRestrictInlIso' M₁ M₂)]; exact ⟨C, hC, rfl⟩
      rw [connectedComponents_restrict_separator hsepL] at hmem
      convert hmem.1 using 1
      exact (sumRestrictInlIso'_image M₁ M₂ (subset_ground_of_mem_connectedComponents hC)).symm
    · have hmem : (sumRestrictInrIso' M₁ M₂).image D ∈
          ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)).connectedComponents := by
        rw [connectedComponents_of_iso (sumRestrictInrIso' M₁ M₂)]; exact ⟨D, hD, rfl⟩
      rw [connectedComponents_restrict_separator hsepR] at hmem
      convert hmem.1 using 1
      exact (sumRestrictInrIso'_image M₁ M₂ (subset_ground_of_mem_connectedComponents hD)).symm

private lemma sum_restrict_inl_isIso (M₁ : Matroid α) (M₂ : Matroid β) {C : Set α}
    (hC : C ⊆ M₁.E) : ((M₁.sum M₂) ↾ (Sum.inl '' C)).IsIso (M₁ ↾ C) := by
  let e : ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)).Iso M₁ := (sumRestrictInlIso' M₁ M₂).symm
  have h1 := e.restrict (X := Sum.inl '' C) (by rw [restrict_ground_eq]; exact image_mono hC)
  have himg : e.image (Sum.inl '' C) = C := by
    ext a
    constructor
    · rintro ⟨_, ⟨w, ⟨a', ha'C, hw⟩, rfl⟩, rfl⟩
      have hch := Classical.choose_spec
        (by simpa [restrict_ground_eq] using w.2 : w.1 ∈ Sum.inl '' M₁.E)
      convert ha'C using 1
      exact Sum.inl.inj (hch.2.trans hw.symm)
    · intro haC
      have hwE : (Sum.inl a : α ⊕ β) ∈ ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)).E := by
        rw [restrict_ground_eq]; exact ⟨a, hC haC, rfl⟩
      refine ⟨e.toEquiv ⟨Sum.inl a, hwE⟩, ⟨⟨Sum.inl a, hwE⟩, ⟨a, haC, rfl⟩, rfl⟩, ?_⟩
      have hex : (Sum.inl a : α ⊕ β) ∈ Sum.inl '' M₁.E := ⟨a, hC haC, rfl⟩
      have hch := Classical.choose_spec hex
      exact Sum.inl.inj hch.2
  rw [restrict_restrict_eq _ (image_mono hC), himg] at h1
  exact ⟨h1⟩

private lemma sum_restrict_inr_isIso (M₁ : Matroid α) (M₂ : Matroid β) {D : Set β}
    (hD : D ⊆ M₂.E) : ((M₁.sum M₂) ↾ (Sum.inr '' D)).IsIso (M₂ ↾ D) := by
  let e : ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)).Iso M₂ := (sumRestrictInrIso' M₁ M₂).symm
  have h1 := e.restrict (X := Sum.inr '' D) (by rw [restrict_ground_eq]; exact image_mono hD)
  have himg : e.image (Sum.inr '' D) = D := by
    ext b
    constructor
    · rintro ⟨_, ⟨w, ⟨b', hb'D, hw⟩, rfl⟩, rfl⟩
      have hch := Classical.choose_spec
        (by simpa [restrict_ground_eq] using w.2 : w.1 ∈ Sum.inr '' M₂.E)
      convert hb'D using 1
      exact Sum.inr.inj (hch.2.trans hw.symm)
    · intro hbD
      have hwE : (Sum.inr b : α ⊕ β) ∈ ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)).E := by
        rw [restrict_ground_eq]; exact ⟨b, hD hbD, rfl⟩
      refine ⟨e.toEquiv ⟨Sum.inr b, hwE⟩, ⟨⟨Sum.inr b, hwE⟩, ⟨b, hbD, rfl⟩, rfl⟩, ?_⟩
      have hex : (Sum.inr b : α ⊕ β) ∈ Sum.inr '' M₂.E := ⟨b, hD hbD, rfl⟩
      have hch := Classical.choose_spec hex
      exact Sum.inr.inj hch.2
  rw [restrict_restrict_eq _ (image_mono hD), himg] at h1
  exact ⟨h1⟩

/-- **Direct-Sum Characterization of Split Matroids**: `M₁.sum M₂` is a split matroid if and
only if `M₁` and `M₂` are both split matroids and at least one of them has all connected
components uniform. -/
theorem isHyperplaneSplitMatroid_sum_iff {M₁ : Matroid α} {M₂ : Matroid β}
    [M₁.Finite] [M₂.Finite] :
    IsHyperplaneSplitMatroid (M₁.sum M₂) ↔
      IsHyperplaneSplitMatroid M₁ ∧ IsHyperplaneSplitMatroid M₂ ∧
        ((∀ C ∈ M₁.connectedComponents, IsUniform (M₁ ↾ C)) ∨
          (∀ D ∈ M₂.connectedComponents, IsUniform (M₂ ↾ D))) := by
  have _ : (M₁.sum M₂).Finite := ⟨by
    rw [sum_ground]; exact (M₁.ground_finite.image Sum.inl).union (M₂.ground_finite.image Sum.inr)⟩
  rw [isHyperplaneSplitMatroid_iff_forall_connectedComponents,
    isHyperplaneSplitMatroid_iff_forall_connectedComponents,
    isHyperplaneSplitMatroid_iff_forall_connectedComponents, connectedComponents_sum]
  constructor
  · rintro ⟨hall, hsub⟩
    refine ⟨⟨fun C hC ↦ (isIso_isHyperplaneSplitMatroid_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC))).mp
        (hall _ (Or.inl ⟨C, hC, rfl⟩)),
      ⟨fun ⟨C₁, hC₁, hn₁⟩ ⟨C₂, hC₂, hn₂⟩ ↦ Subtype.ext (Sum.inl_injective.image_injective
        (congr_arg Subtype.val (hsub.elim
          ⟨Sum.inl '' C₁, Or.inl ⟨C₁, hC₁, rfl⟩, fun hU ↦ hn₁ ((isIso_isUniform_iff
            (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC₁))).mp hU)⟩
          ⟨Sum.inl '' C₂, Or.inl ⟨C₂, hC₂, rfl⟩, fun hU ↦ hn₂ ((isIso_isUniform_iff
            (sum_restrict_inl_isIso M₁ M₂
              (subset_ground_of_mem_connectedComponents hC₂))).mp hU)⟩)))⟩⟩,
      ⟨fun D hD ↦ (isIso_isHyperplaneSplitMatroid_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD))).mp
        (hall _ (Or.inr ⟨D, hD, rfl⟩)),
      ⟨fun ⟨D₁, hD₁, hn₁⟩ ⟨D₂, hD₂, hn₂⟩ ↦ Subtype.ext (Sum.inr_injective.image_injective
        (congr_arg Subtype.val (hsub.elim
          ⟨Sum.inr '' D₁, Or.inr ⟨D₁, hD₁, rfl⟩, fun hU ↦ hn₁ ((isIso_isUniform_iff
            (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD₁))).mp hU)⟩
          ⟨Sum.inr '' D₂, Or.inr ⟨D₂, hD₂, rfl⟩, fun hU ↦ hn₂ ((isIso_isUniform_iff
            (sum_restrict_inr_isIso M₁ M₂
              (subset_ground_of_mem_connectedComponents hD₂))).mp hU)⟩)))⟩⟩, ?_⟩
    by_cases h1 : ∀ C ∈ M₁.connectedComponents, IsUniform (M₁ ↾ C)
    · exact Or.inl h1
    · push Not at h1; obtain ⟨C, hC, hnC⟩ := h1
      right; intro D hD; by_contra hnD
      have heq := congr_arg Subtype.val (hsub.elim
        ⟨Sum.inl '' C, Or.inl ⟨C, hC, rfl⟩, fun hU ↦ hnC ((isIso_isUniform_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC))).mp hU)⟩
        ⟨Sum.inr '' D, Or.inr ⟨D, hD, rfl⟩, fun hU ↦ hnD ((isIso_isUniform_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD))).mp hU)⟩)
      obtain ⟨a, ha⟩ := nonempty_of_mem_connectedComponents hC
      obtain ⟨b, _, hab⟩ := (Set.ext_iff.mp heq (Sum.inl a)).mp ⟨a, ha, rfl⟩
      cases hab
  · rintro ⟨⟨h1s, h1u⟩, ⟨h2s, h2u⟩, hor⟩
    refine ⟨?_, ⟨fun ⟨S₁, hS₁, hn₁⟩ ⟨S₂, hS₂, hn₂⟩ ↦ Subtype.ext ?_⟩⟩
    · rintro S (⟨C, hC, rfl⟩ | ⟨D, hD, rfl⟩)
      · exact (isIso_isHyperplaneSplitMatroid_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC))).mpr
          (h1s C hC)
      · exact (isIso_isHyperplaneSplitMatroid_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD))).mpr
          (h2s D hD)
    · rcases hS₁ with ⟨C₁, hC₁, rfl⟩ | ⟨D₁, hD₁, rfl⟩ <;>
        rcases hS₂ with ⟨C₂, hC₂, rfl⟩ | ⟨D₂, hD₂, rfl⟩
      · have hn₁' : ¬ IsUniform (M₁ ↾ C₁) := fun hU ↦ hn₁ ((isIso_isUniform_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC₁))).mpr hU)
        have hn₂' : ¬ IsUniform (M₁ ↾ C₂) := fun hU ↦ hn₂ ((isIso_isUniform_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC₂))).mpr hU)
        have hEq := congr_arg Subtype.val (h1u.elim ⟨C₁, hC₁, hn₁'⟩ ⟨C₂, hC₂, hn₂'⟩)
        dsimp at hEq; exact congr_arg (Sum.inl '' ·) hEq
      · exfalso
        have hn₁' : ¬ IsUniform (M₁ ↾ C₁) := fun hU ↦ hn₁ ((isIso_isUniform_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC₁))).mpr hU)
        have hn₂' : ¬ IsUniform (M₂ ↾ D₂) := fun hU ↦ hn₂ ((isIso_isUniform_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD₂))).mpr hU)
        exact hor.elim (fun h ↦ hn₁' (h C₁ hC₁)) (fun h ↦ hn₂' (h D₂ hD₂))
      · exfalso
        have hn₁' : ¬ IsUniform (M₂ ↾ D₁) := fun hU ↦ hn₁ ((isIso_isUniform_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD₁))).mpr hU)
        have hn₂' : ¬ IsUniform (M₁ ↾ C₂) := fun hU ↦ hn₂ ((isIso_isUniform_iff
          (sum_restrict_inl_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hC₂))).mpr hU)
        exact hor.elim (fun h ↦ hn₂' (h C₂ hC₂)) (fun h ↦ hn₁' (h D₁ hD₁))
      · have hn₁' : ¬ IsUniform (M₂ ↾ D₁) := fun hU ↦ hn₁ ((isIso_isUniform_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD₁))).mpr hU)
        have hn₂' : ¬ IsUniform (M₂ ↾ D₂) := fun hU ↦ hn₂ ((isIso_isUniform_iff
          (sum_restrict_inr_isIso M₁ M₂ (subset_ground_of_mem_connectedComponents hD₂))).mpr hU)
        have hEq := congr_arg Subtype.val (h2u.elim ⟨D₁, hD₁, hn₁'⟩ ⟨D₂, hD₂, hn₂'⟩)
        dsimp at hEq; exact congr_arg (Sum.inr '' ·) hEq

/-- Every finite elementary split matroid is a split matroid. -/
theorem IsElementarySplit.isHyperplaneSplitMatroid {M : Matroid α} [M.Finite]
    (hM : IsElementarySplit M) : IsHyperplaneSplitMatroid M := by
  by_cases hconn : M.Connected
  · exact (isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mpr
      ((isSplitMatroid_iff_isElementarySplit_of_connected M).mpr hM)
  · have hno : ¬ M.HasIsoMinor excludedMinorElem :=
      isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem.mp hM
    have hex : ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧ IsUniform (M ↾ (M.E \ X)) := by
      rcases loopless_clutter_or_separator_of_not_hasIsoMinor_excludedMinorElem hno with
        ⟨_, _, hcl⟩ | ⟨X, hX, hU₁, hr0_or_free⟩
      · exact exists_separator_isUniform_of_not_connected_clutter M hconn hcl
      · have : (M ↾ (M.E \ X)).Finite := ⟨M.ground_finite.sdiff⟩
        exact ⟨X, hX, hU₁, hr0_or_free.elim isUniform_of_rank_eq_zero fun hfree ↦
          isUniform_of_rank_eq_ncard <| by
            rw [restrict_ground_eq, hfree]
            exact ((freeOn_indep_iff.mpr Subset.rfl).isBase_of_forall_insert
              fun _ hx ↦ False.elim (hx.2 hx.1)).ncard_eq_rank.symm⟩
    obtain ⟨X, hX, hU₁, hU₂⟩ := hex
    have hall_unif : ∀ C ∈ M.connectedComponents, IsUniform (M ↾ C) := by
      intro C hC
      obtain ⟨e₀, he₀, rfl⟩ := mem_connectedComponents_iff.mp hC
      by_cases he₀X : e₀ ∈ X
      · have hsub : {f ∈ M.E | M.CircuitRel e₀ f} ⊆ X :=
          fun f hf ↦ hX.mem_of_circuitRel he₀X hf.2
        rw [← restrict_restrict_eq _ hsub]
        exact hU₁.restrict (by rw [restrict_ground_eq]; exact hsub)
      · have hsub : {f ∈ M.E | M.CircuitRel e₀ f} ⊆ M.E \ X :=
          fun f hf ↦ hX.compl.mem_of_circuitRel ⟨he₀, he₀X⟩ hf.2
        rw [← restrict_restrict_eq _ hsub]
        exact hU₂.restrict (by rw [restrict_ground_eq]; exact hsub)
    rw [isHyperplaneSplitMatroid_iff_forall_connectedComponents]
    refine ⟨fun C hC ↦ ?_, ⟨fun ⟨C₁, hC₁, hn₁⟩ _ ↦ False.elim (hn₁ (hall_unif C₁ hC₁))⟩⟩
    have _ : (M ↾ C).Finite := ⟨M.set_finite C (subset_ground_of_mem_connectedComponents hC)⟩
    exact isHyperplaneSplitMatroid_of_isUniform (hall_unif C hC)

end DirectSumAndElementary

end Papers.arxiv_2202_04371
