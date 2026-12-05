module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Frolkina, "All projections of a
   typical Cantor set are Cantor sets", arXiv:2212.02982, https://arxiv.org/abs/2212.02982, DOI:
   https://doi.org/10.1016/j.topol.2020.107192. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02982.Projections

import PaperLib.Topology.Dimension.CoveringDimension
import PaperLib.Topology.Dimension.InductiveDimension
import PaperLib.Topology.Dimension.ZeroDimensional
import PaperLib.Topology.Hyperspace.Polish
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

/-!
# Openness of the Evaluation Map and Countable-Family Typical Projections

Formalization of the Appendix results of Olga Frolkina,
*All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`),
under standard Lean axioms.

We prove that the image evaluation map $\mathcal{E} : \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N) \to
\mathcal{C}(\mathbb{R}^N)$ sending a Cantor embedding $f$ to $f(\mathcal{C})$ is a continuous
open surjection (Lemma 5.3), establish that any nonempty finite union of Cantor sets in a metric
space is a Cantor set and that orthogonal projection $\mathcal{C}(\mathbb{R}^N) \to
\mathcal{K}(L)$ is surjective for every proper subspace $L \subsetneq \mathbb{R}^N$, and prove
that for any single nontrivial proper subspace $L$ (Statement 5.1) and hence any countable family
of nontrivial proper subspaces (Corollary 5.2), the sets of Cantor subsets, nonempty compacta, and
Cantor embeddings whose orthogonal projections onto those subspaces are Cantor sets form dense
$G_\delta$ subsets of their respective Baire spaces.

## Main declarations

- **Openness of evaluation (Lemma 5.3)**: `surjective_embeddingImage`, `isOpenMap_embeddingImage`,
  `lemma_openness`, `isGδ_and_dense_preimage_of_continuous_isOpenMap`.
- **Finite unions and projection surjectivity**: `isCantorSet_biUnion`,
  `exists_cantorSubsets_orthProj_eq`.
- **Single-subspace typicality (Statement 5.1)**: `singleProjCantorSubsets`,
  `singleProjCantorSubsets_def`, `mem_singleProjCantorSubsets_iff`, `singleProjNonemptyCompacts`,
  `singleProjNonemptyCompacts_def`, `mem_singleProjNonemptyCompacts_iff`,
  `singleProjCantorEmbeddings`, `singleProjCantorEmbeddings_def`,
  `mem_singleProjCantorEmbeddings_iff`, `statement_easier_cantorSubsets`,
  `statement_easier_nonemptyCompacts`, `statement_easier_cantorEmbeddings`.
- **Countable-family typicality (Corollary 5.2)**:
  `corollary_countable_projections_cantorSubsets`,
  `corollary_countable_projections_nonemptyCompacts`,
  `corollary_countable_projections_cantorEmbeddings`.

## Source correspondence

- `main.tex` (`arXiv:2212.02982v1`):
  - Section 5, Lemma 5.3 (, lines 1503–1619): `surjective_embeddingImage`,
    `isOpenMap_embeddingImage`, `lemma_openness`.
  - Section 5, Statement 5.1 (, lines 1432–1465, proof lines 1623–1754):
    `isCantorSet_biUnion`, `exists_cantorSubsets_orthProj_eq`, `singleProjCantorSubsets`,
    `singleProjNonemptyCompacts`, `singleProjCantorEmbeddings`,
    `statement_easier_cantorSubsets`, `statement_easier_nonemptyCompacts`,
    `statement_easier_cantorEmbeddings`.
  - Section 5, Corollary 5.2 (lines 1469–1499):
    `corollary_countable_projections_cantorSubsets`,
    `corollary_countable_projections_nonemptyCompacts`,
    `corollary_countable_projections_cantorEmbeddings`.
-/

public section

namespace Papers.arxiv_2212_02982

open Filter Function Metric Set TopologicalSpace Topology
open scoped NNReal Papers.arxiv_2212_02982

/-! ### 1. Openness and Surjectivity of `embeddingImage` (Lemma 5.3) -/

section OpennessOfEvaluation

private lemma isCantorSet_of_isClopen_in {X : Type*} [TopologicalSpace X] [T2Space X]
    {K S : Set X} (hK : Descriptive.IsCantorSet K) (hSK : S ⊆ K) (hSne : S.Nonempty)
    (hSclopen : IsClopen ((Subtype.val : K → X) ⁻¹' S)) :
    Descriptive.IsCantorSet S := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have hS_eq : (Subtype.val : K → X) '' ((Subtype.val : K → X) ⁻¹' S) = S := by
    ext x
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hSK hx, hx⟩⟩
  have hS_comp : IsCompact S := by
    rw [← hS_eq]
    exact hSclopen.isClosed.isCompact.image continuous_subtype_val
  rw [Descriptive.isCantorSet_iff]
  refine ⟨hSne, hS_comp, ⟨hS_comp.isClosed, ?_⟩,
    fun t ht hpre ↦ hK.isTotallyDisconnected t (ht.trans hSK) hpre⟩
  rw [preperfect_iff_nhds]
  intro x hxS U hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hSclopen.isOpen
  have hxW : x ∈ W := by
    have : (⟨x, hSK hxS⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' W := by
      rw [hW_eq]; exact hxS
    exact this
  have hUW : U ∩ W ∈ 𝓝 x := Filter.inter_mem hU (hW_open.mem_nhds hxW)
  obtain ⟨y, ⟨⟨hyU, hyW⟩, hyK⟩, hyx⟩ :=
    (preperfect_iff_nhds.mp hK.preperfect) x (hSK hxS) (U ∩ W) hUW
  have hyS : y ∈ S := by
    have : (⟨y, hyK⟩ : K) ∈ (Subtype.val : K → X) ⁻¹' S := by
      rw [← hW_eq]; exact hyW
    exact this
  exact ⟨y, ⟨hyU, hyS⟩, hyx⟩

private lemma isCantorSet_univ_cantorSet :
    Descriptive.IsCantorSet (Set.univ : Set cantorSet) :=
  Descriptive.isCantorSet_of_homeomorph_cantorSpace
    ⟨(Homeomorph.Set.univ cantorSet).trans cantorSetHomeomorphNatToBool⟩

private lemma isCantorSet_of_isClopen_cantorSet {C : Set cantorSet} (hCne : C.Nonempty)
    (hCclopen : IsClopen C) :
    Descriptive.IsCantorSet C := by
  refine isCantorSet_of_isClopen_in isCantorSet_univ_cantorSet (Set.subset_univ C) hCne ?_
  exact ⟨hCclopen.isClosed.preimage continuous_subtype_val,
    hCclopen.isOpen.preimage continuous_subtype_val⟩

private lemma exists_clopen_partition_diam_le {X : Type*} [MetricSpace X]
    {F : Set X} (hF : Descriptive.IsCantorSet F) {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (I : Finset (Fin m)) (X_part : Fin m → Set X),
      (∀ i ∈ I, (X_part i).Nonempty) ∧
      (∀ i ∈ I, IsCompact (X_part i)) ∧
      (∀ i ∈ I, X_part i ⊆ F) ∧
      (I : Set (Fin m)).PairwiseDisjoint X_part ∧
      (⋃ i ∈ I, X_part i) = F ∧
      (∀ i ∈ I, Metric.diam (X_part i) ≤ r) := by
  classical
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  have : TotallyDisconnectedSpace F :=
    totallyDisconnectedSpace_subtype_iff.mpr hF.isTotallyDisconnected
  have : ZeroDimensionalSpace F :=
    zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr inferInstance
  have hcov : ∀ x : F, ∃ u : Set F, IsClopen u ∧ x ∈ u ∧ Bornology.IsBounded u ∧
      Metric.diam u ≤ r := fun x ↦
    (Metric.zeroDimensionalSpace_iff_forall_pos_exists_isClopen_diam_le.mp inferInstance) x r hr
  choose u hu_clopen hxu hu_bdd hu_diam using hcov
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover u
    (fun x ↦ (hu_clopen x).isOpen) (fun x _ ↦ mem_iUnion.mpr ⟨x, hxu x⟩)
  let e := t.equivFin
  let m : ℕ := t.card
  let U : Fin m → Set F := fun i ↦ u (e.symm i).1
  have hU_clopen : ∀ i, IsClopen (U i) := fun i ↦ hu_clopen (e.symm i).1
  have hU_bdd : ∀ i, Bornology.IsBounded (U i) := fun i ↦ hu_bdd (e.symm i).1
  have hU_diam : ∀ i, Metric.diam (U i) ≤ r := fun i ↦ hu_diam (e.symm i).1
  have hU_cov : (⋃ i : Fin m, U i) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨y, hy_t, hxy⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
    exact ⟨e ⟨y, hy_t⟩, by simpa [U] using hxy⟩
  let V : Fin m → Set F := fun i ↦ U i \ ⋃ (j : Fin m) (_ : j < i), U j
  have hV_clopen : ∀ i, IsClopen (V i) := fun i ↦ by
    have hpre_clopen : IsClopen (⋃ (j : Fin m) (_ : j < i), U j) := by
      refine ⟨?_, isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ (hU_clopen j).isOpen⟩
      exact isClosed_iUnion_of_finite fun j ↦
        isClosed_iUnion_of_finite fun _ ↦ (hU_clopen j).isClosed
    exact (hU_clopen i).diff hpre_clopen
  have hV_disj : Pairwise (Disjoint on V) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hV_cov : (⋃ i : Fin m, V i) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ x ∈ U i
    have hS_ne : S.Nonempty := by
      have hx : x ∈ ⋃ i : Fin m, U i := hU_cov.symm ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin m := S.min' hS_ne
    have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
    refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, ?_⟩
    intro hxprev
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hxprev
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
    exact (not_lt_of_ge (Finset.min'_le S j hj_mem)) hj_lt
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (V i).Nonempty
  let X_part : Fin m → Set X := fun i ↦ (Subtype.val : F → X) '' V i
  refine ⟨m, I, X_part, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.image Subtype.val
  · intro i _
    exact (hV_clopen i).isClosed.isCompact.image continuous_subtype_val
  · rintro i _ _ ⟨x, _, rfl⟩
    exact x.2
  · intro i _ j _ hij
    exact Set.disjoint_image_of_injective Subtype.val_injective (hV_disj hij)
  · ext x
    simp only [mem_iUnion₂, X_part, mem_image]
    refine ⟨?_, fun hxF ↦ ?_⟩
    · rintro ⟨_, _, y, _, rfl⟩; exact y.2
    · have hx : (⟨x, hxF⟩ : F) ∈ ⋃ i : Fin m, V i := hV_cov.symm ▸ mem_univ _
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨⟨x, hxF⟩, hi⟩⟩, ⟨x, hxF⟩, hi, rfl⟩
  · intro i _
    rw [show X_part i = Subtype.val '' V i from rfl,
      isometry_subtype_coe.diam_image]
    exact (Metric.diam_mono Set.sdiff_subset (hU_bdd i)).trans (hU_diam i)

private lemma exists_pos_sep_compact_disjoint {X : Type*} [MetricSpace X]
    {m : ℕ} {I : Finset (Fin m)} {X_part : Fin m → Set X}
    (hX_ne : ∀ i ∈ I, (X_part i).Nonempty)
    (hX_comp : ∀ i ∈ I, IsCompact (X_part i))
    (hX_disj : (I : Set (Fin m)).PairwiseDisjoint X_part)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε / 4 ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ X_part i, ∀ y ∈ X_part j, 3 * δ ≤ dist x y := by
  classical
  let P : Finset (Fin m × Fin m) := (I ×ˢ I).filter fun p ↦ p.1 ≠ p.2
  have hpair : ∀ p : Fin m × Fin m, p ∈ P →
      ∃ d > 0, ∀ x ∈ X_part p.1, ∀ y ∈ X_part p.2, d ≤ dist x y := fun p hp ↦ by
    obtain ⟨hp_prod, hp_ne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_prod
    have hcomp_prod : IsCompact (X_part p.1 ×ˢ X_part p.2) :=
      (hX_comp p.1 hp1).prod (hX_comp p.2 hp2)
    have hne_prod : (X_part p.1 ×ˢ X_part p.2).Nonempty :=
      (hX_ne p.1 hp1).prod (hX_ne p.2 hp2)
    obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
      hcomp_prod.exists_isMinOn hne_prod continuous_dist.continuousOn
    have hne : x₀ ≠ y₀ := fun hxy ↦
      (hX_disj hp1 hp2 hp_ne).notMem_of_mem_left hx₀ (hxy ▸ hy₀)
    exact ⟨dist x₀ y₀, dist_pos.mpr hne, fun x hx y hy ↦ isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩⟩
  by_cases hP : P.Nonempty
  · let d : Fin m × Fin m → ℝ := fun p ↦
      if hp : p ∈ P then Classical.choose (hpair p hp) else 1
    have hd_pos : ∀ p ∈ P, 0 < d p := fun p hp ↦ by
      simp only [d, hp, ↓reduceDIte]
      exact (Classical.choose_spec (hpair p hp)).1
    have hd_le : ∀ p ∈ P, ∀ x ∈ X_part p.1, ∀ y ∈ X_part p.2, d p ≤ dist x y := fun p hp ↦ by
      simp only [d, hp, ↓reduceDIte]
      exact (Classical.choose_spec (hpair p hp)).2
    let m₀ : ℝ := P.inf' hP d
    have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hP).mpr hd_pos
    let δ : ℝ := min (ε / 4) (m₀ / 3)
    refine ⟨δ, by positivity, min_le_left _ _, fun i hi j hj hij x hx y hy ↦ ?_⟩
    have hp : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
    have h1 : 3 * δ ≤ m₀ := by linarith [min_le_right (ε / 4) (m₀ / 3)]
    exact h1.trans ((Finset.inf'_le d hp).trans (hd_le (i, j) hp x hx y hy))
  · refine ⟨ε / 4, by positivity, le_rfl, fun i hi j hj hij _ _ _ _ ↦ False.elim <|
      hP ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩⟩⟩

/-- The image evaluation map $\mathcal{E} : \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N) \to
\mathcal{C}(\mathbb{R}^N)$ is surjective. -/
theorem surjective_embeddingImage {N : ℕ} :
    Function.Surjective (embeddingImage (N := N)) := by
  intro K
  obtain ⟨eK⟩ := K.2.nonempty_homeomorph_cantorSpace
  let φ : cantorSet ≃ₜ (K.1 : Set (EuclideanSpace ℝ (Fin N))) :=
    cantorSetHomeomorphNatToBool.trans eK.symm
  let f : C(cantorSet, EuclideanSpace ℝ (Fin N)) :=
    ⟨fun t ↦ (φ t : EuclideanSpace ℝ (Fin N)), continuous_subtype_val.comp φ.continuous⟩
  have hinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  refine ⟨⟨f, (isEmbedding_cantorSet_iff_injective f).mpr hinj⟩, ?_⟩
  apply Subtype.ext
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [coe_embeddingImage]
  ext x
  simp only [mem_range, ContinuousMap.coe_mk, f]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (φ t).2, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩

/-- The image evaluation map $\mathcal{E} : \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N) \to
\mathcal{C}(\mathbb{R}^N)$ is an open map. -/
theorem isOpenMap_embeddingImage {N : ℕ} :
    IsOpenMap (embeddingImage (N := N)) := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨f, hfU, rfl⟩
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU f hfU
  let F : Set E := Set.range f.1
  have hF_cantor : Descriptive.IsCantorSet F := by
    simpa only [coe_embeddingImage] using (embeddingImage f).2
  obtain ⟨m, I, X, hX_ne, hX_comp, hX_sub, hX_disj, hX_cov, hX_diam⟩ :=
    exists_clopen_partition_diam_le hF_cantor (by positivity : 0 < ε / 4)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_sep⟩ :=
    exists_pos_sep_compact_disjoint hX_ne hX_comp hX_disj hε
  let N_nbhd : Fin m → Set E := fun i ↦ Metric.thickening δ (X i)
  have hN_disj : (I : Set (Fin m)).PairwiseDisjoint N_nbhd := fun i hi j hj hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨x, hx, hzx⟩ := Metric.mem_thickening_iff.mp hzi
    obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.mp hzj
    have hxz : dist x z < δ := by rwa [dist_comm]
    linarith [dist_triangle x z y, hδ_sep i hi j hj hij x hx y hy]
  refine ⟨δ, hδ_pos, fun K hK_ball ↦ ?_⟩
  have hhd : Metric.hausdorffDist (K.1 : Set E) F < δ := by
    have hlt : dist K (embeddingImage f) < δ := Metric.mem_ball.mp hK_ball
    change dist K.1 (embeddingImage f).1 < δ at hlt
    rwa [TopologicalSpace.NonemptyCompacts.dist_eq, coe_embeddingImage] at hlt
  have hfin : Metric.hausdorffEDist (K.1 : Set E) F ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.1.nonempty hF_cantor.nonempty
      K.1.isCompact.isBounded hF_cantor.isCompact.isBounded
  let K_part : Fin m → Set E := fun i ↦ (K.1 : Set E) ∩ N_nbhd i
  have hK_cov : (⋃ i ∈ I, K_part i) = (K.1 : Set E) := by
    ext y
    simp only [mem_iUnion₂, K_part, mem_inter_iff]
    refine ⟨fun ⟨_, _, hyK, _⟩ ↦ hyK, fun hyK ↦ ?_⟩
    obtain ⟨x, hxF, hyx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hyK hhd hfin
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hX_cov.symm ▸ hxF)
    exact ⟨i, hi, hyK, Metric.mem_thickening_iff.mpr ⟨x, hxi, hyx⟩⟩
  have hK_disj : (I : Set (Fin m)).PairwiseDisjoint K_part := fun i hi j hj hij ↦
    (hN_disj hi hj hij).mono inter_subset_right inter_subset_right
  have hK_ne : ∀ i ∈ I, (K_part i).Nonempty := fun i hi ↦ by
    obtain ⟨x, hxi⟩ := hX_ne i hi
    obtain ⟨y, hyK, hyx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' (hX_sub i hi hxi) hhd hfin
    exact ⟨y, hyK, Metric.mem_thickening_iff.mpr ⟨x, hxi, hyx⟩⟩
  have hK_cantor : ∀ i ∈ I, Descriptive.IsCantorSet (K_part i) := fun i hi ↦ by
    refine isCantorSet_of_isClopen_in K.2 inter_subset_left (hK_ne i hi) ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff]
      have hcompl : ((Subtype.val : (K.1 : Set E) → E) ⁻¹' K_part i)ᶜ =
          ⋃ j ∈ I.erase i, (Subtype.val : (K.1 : Set E) → E) ⁻¹' N_nbhd j := by
        ext ⟨y, hyK⟩
        simp only [mem_compl_iff, mem_preimage, K_part, mem_inter_iff, hyK, true_and,
          mem_iUnion₂, Finset.mem_erase]
        refine ⟨fun hyNi ↦ ?_, fun ⟨j, ⟨hji, hjI⟩, hyNj⟩ hyNi ↦
          (hN_disj hjI hi hji).notMem_of_mem_left hyNj hyNi⟩
        obtain ⟨j, hjI, -, hyNj⟩ := mem_iUnion₂.mp (hK_cov.symm ▸ hyK)
        exact ⟨j, ⟨fun hji ↦ hyNi (hji ▸ hyNj), hjI⟩, hyNj⟩
      rw [hcompl]
      exact isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
        Metric.isOpen_thickening.preimage continuous_subtype_val
    · have heq : (Subtype.val : (K.1 : Set E) → E) ⁻¹' K_part i =
          (Subtype.val : (K.1 : Set E) → E) ⁻¹' N_nbhd i := by
        ext ⟨y, hyK⟩; simp [K_part, hyK]
      rw [heq]
      exact Metric.isOpen_thickening.preimage continuous_subtype_val
  let C_part : Fin m → Set cantorSet := fun i ↦ f.1 ⁻¹' X i
  have hC_cov : (⋃ i ∈ I, C_part i) = Set.univ := by
    ext t
    simp only [mem_iUnion₂, C_part, mem_preimage, mem_univ, iff_true]
    have htF : f.1 t ∈ F := mem_range_self t
    exact mem_iUnion₂.mp (hX_cov.symm ▸ htF)
  have hC_disj : (I : Set (Fin m)).PairwiseDisjoint C_part := fun i hi j hj hij ↦
    (hX_disj hi hj hij).preimage f.1
  have hC_ne : ∀ i ∈ I, (C_part i).Nonempty := fun i hi ↦ by
    obtain ⟨x, hxi⟩ := hX_ne i hi
    obtain ⟨t, rfl⟩ := hX_sub i hi hxi
    exact ⟨t, hxi⟩
  have hC_closed : ∀ i ∈ I, IsClosed (C_part i) := fun i hi ↦
    (hX_comp i hi).isClosed.preimage f.1.continuous
  have hC_open : ∀ i ∈ I, IsOpen (C_part i) := fun i hi ↦ by
    rw [← isClosed_compl_iff]
    have hcompl : (C_part i)ᶜ = ⋃ j ∈ I.erase i, C_part j := by
      ext t
      simp only [mem_compl_iff, mem_iUnion₂, Finset.mem_erase]
      refine ⟨fun hti ↦ ?_, fun ⟨j, ⟨hji, hjI⟩, htj⟩ hti ↦
        (hC_disj hjI hi hji).notMem_of_mem_left htj hti⟩
      obtain ⟨j, hjI, htj⟩ := mem_iUnion₂.mp (hC_cov.symm ▸ mem_univ t)
      exact ⟨j, ⟨fun hji ↦ hti (hji ▸ htj), hjI⟩, htj⟩
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_iUnion_of_finite fun hj ↦ hC_closed j (Finset.mem_of_mem_erase hj)
  have hC_cantor : ∀ i ∈ I, Descriptive.IsCantorSet (C_part i) := fun i hi ↦
    isCantorSet_of_isClopen_cantorSet (hC_ne i hi) ⟨hC_closed i hi, hC_open i hi⟩
  have hex_homeo : ∀ i, i ∈ I → Nonempty (C_part i ≃ₜ K_part i) := fun i hi ↦ by
    obtain ⟨eC⟩ := (hC_cantor i hi).nonempty_homeomorph_cantorSpace
    obtain ⟨eK⟩ := (hK_cantor i hi).nonempty_homeomorph_cantorSpace
    exact ⟨eC.trans eK.symm⟩
  let h : ∀ i, i ∈ I → (C_part i ≃ₜ K_part i) := fun i hi ↦ Classical.choice (hex_homeo i hi)
  have hex_idx : ∀ t : cantorSet, ∃ i ∈ I, t ∈ C_part i := fun t ↦ by
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hC_cov.symm ▸ mem_univ t)
    exact ⟨i, hi, hti⟩
  let idx : cantorSet → Fin m := fun t ↦ Classical.choose (hex_idx t)
  have hidx_mem : ∀ t, idx t ∈ I := fun t ↦ (Classical.choose_spec (hex_idx t)).1
  have hidx_in : ∀ t, t ∈ C_part (idx t) := fun t ↦ (Classical.choose_spec (hex_idx t)).2
  have hidx_eq : ∀ {i : Fin m} {t : cantorSet}, i ∈ I → t ∈ C_part i → idx t = i :=
    fun {i t} hi ht ↦ by
      by_contra hne
      exact (hC_disj (hidx_mem t) hi hne).notMem_of_mem_left (hidx_in t) ht
  let g_fun : cantorSet → E := fun t ↦ (h (idx t) (hidx_mem t) ⟨t, hidx_in t⟩ : E)
  have hg_eq : ∀ {i : Fin m} (hi : i ∈ I) {t : cantorSet} (ht : t ∈ C_part i),
      g_fun t = (h i hi ⟨t, ht⟩ : E) := fun {i} hi {t} ht ↦ by
    have heq : idx t = i := hidx_eq hi ht
    dsimp only [g_fun]
    cases heq
    rfl
  have hg_cont : Continuous g_fun := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcontOn : ContinuousOn g_fun (C_part (idx t)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (C_part (idx t)).domRestrict g_fun =
          Subtype.val ∘ h (idx t) (hidx_mem t) :=
        funext fun ⟨s, hs⟩ ↦ hg_eq (hidx_mem t) hs
      rw [hfun]
      exact continuous_subtype_val.comp (h (idx t) (hidx_mem t)).continuous
    exact hcontOn.continuousAt ((hC_open (idx t) (hidx_mem t)).mem_nhds (hidx_in t))
  have hg_inj : Function.Injective g_fun := fun t₁ t₂ hgt ↦ by
    have h1 : g_fun t₁ ∈ K_part (idx t₁) := (h (idx t₁) (hidx_mem t₁) ⟨t₁, hidx_in t₁⟩).2
    have h2 : g_fun t₂ ∈ K_part (idx t₂) := (h (idx t₂) (hidx_mem t₂) ⟨t₂, hidx_in t₂⟩).2
    have hidx_eq' : idx t₁ = idx t₂ := by
      by_contra hne
      exact (hK_disj (hidx_mem t₁) (hidx_mem t₂) hne).notMem_of_mem_left h1 (hgt ▸ h2)
    have ht₂_in : t₂ ∈ C_part (idx t₁) := hidx_eq' ▸ hidx_in t₂
    have hval : (h (idx t₁) (hidx_mem t₁) ⟨t₁, hidx_in t₁⟩ : E) =
        (h (idx t₁) (hidx_mem t₁) ⟨t₂, ht₂_in⟩ : E) := by
      rw [← hg_eq (hidx_mem t₁) (hidx_in t₁), ← hg_eq (hidx_mem t₁) ht₂_in, hgt]
    exact congrArg Subtype.val ((h (idx t₁) (hidx_mem t₁)).injective (Subtype.val_injective hval))
  let g_cm : C(cantorSet, E) := ⟨g_fun, hg_cont⟩
  let g : CantorEmbeddings N := ⟨g_cm, (isEmbedding_cantorSet_iff_injective g_cm).mpr hg_inj⟩
  have hg_range : Set.range g.1 = (K.1 : Set E) := by
    ext y
    simp only [mem_range]
    refine ⟨?_, fun hyK ↦ ?_⟩
    · rintro ⟨t, rfl⟩
      exact (h (idx t) (hidx_mem t) ⟨t, hidx_in t⟩).2.1
    · obtain ⟨i, hi, hyKi⟩ := mem_iUnion₂.mp (hK_cov.symm ▸ hyK)
      let t_sub : C_part i := (h i hi).symm ⟨y, hyKi⟩
      refine ⟨t_sub.1, ?_⟩
      change g_fun t_sub.1 = y
      rw [hg_eq hi t_sub.2]
      simp [t_sub]
  have hg_img : embeddingImage g = K := by
    apply Subtype.ext
    apply TopologicalSpace.NonemptyCompacts.ext
    rw [coe_embeddingImage]
    exact hg_range
  have hg_dist : dist g f < ε := by
    change dist g.1 f.1 < ε
    have hle : dist g.1 f.1 ≤ ε / 2 := by
      rw [ContinuousMap.dist_le (by positivity)]
      intro t
      let i := idx t
      have hi : i ∈ I := hidx_mem t
      have hft : f.1 t ∈ X i := hidx_in t
      have hgt_N : g_fun t ∈ N_nbhd i := (h i hi ⟨t, hidx_in t⟩).2.2
      obtain ⟨x', hx', hgx'⟩ := Metric.mem_thickening_iff.mp hgt_N
      have hx'f : dist x' (f.1 t) ≤ ε / 4 :=
        (Metric.dist_le_diam_of_mem (hX_comp i hi).isBounded hx' hft).trans (hX_diam i hi)
      change dist (g_fun t) (f.1 t) ≤ ε / 2
      linarith [dist_triangle (g_fun t) x' (f.1 t)]
    linarith
  exact ⟨g, hballU (Metric.mem_ball.mpr hg_dist), hg_img⟩

/-- The image evaluation map $\mathcal{E} : \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N) \to
\mathcal{C}(\mathbb{R}^N)$ is a continuous open surjection. -/
theorem lemma_openness (N : ℕ) :
    Continuous (embeddingImage (N := N)) ∧
      IsOpenMap (embeddingImage (N := N)) ∧
      Function.Surjective (embeddingImage (N := N)) :=
  ⟨continuous_embeddingImage, isOpenMap_embeddingImage, surjective_embeddingImage⟩

/-- The preimage of a dense $G_\delta$ set under a continuous open map is again a dense $G_\delta$
set. -/
theorem isGδ_and_dense_preimage_of_continuous_isOpenMap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hcont : Continuous f) (hopen : IsOpenMap f)
    {S : Set Y} (hG : IsGδ S) (hd : Dense S) :
    IsGδ (f ⁻¹' S) ∧ Dense (f ⁻¹' S) := by
  refine ⟨hG.preimage hcont, ?_⟩
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨y, ⟨x, hxU, rfl⟩, hyS⟩ := hd.inter_open_nonempty (f '' U) (hopen U hU) (hUne.image f)
  exact ⟨x, hxU, hyS⟩

end OpennessOfEvaluation

/-! ### 2. Finite Unions of Cantor Sets, Projection Surjectivity, and Statement 5.1 -/

section SingleProjection

/-- Any nonempty finite union of Cantor sets in a metric space is a Cantor set. -/
theorem isCantorSet_biUnion {X : Type*} [MetricSpace X] {ι : Type*}
    {I : Finset ι} (hI : I.Nonempty) {C : ι → Set X}
    (hC : ∀ i ∈ I, Descriptive.IsCantorSet (C i)) :
    Descriptive.IsCantorSet (⋃ i ∈ I, C i) := by
  let U : Set X := ⋃ i ∈ I, C i
  obtain ⟨i₀, hi₀⟩ := hI
  have hU_comp : IsCompact U :=
    I.finite_toSet.isCompact_biUnion fun i hi ↦ (hC i hi).isCompact
  rw [Descriptive.isCantorSet_iff]
  refine ⟨(hC i₀ hi₀).nonempty.mono (subset_biUnion_of_mem hi₀), hU_comp,
    ⟨hU_comp.isClosed, ?_⟩, ?_⟩
  · rw [preperfect_iff_nhds]
    intro x hxV W hW
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxV
    obtain ⟨y, ⟨hyW, hyCi⟩, hyx⟩ :=
      (preperfect_iff_nhds.mp (hC i hi).preperfect) x hxi W hW
    exact ⟨y, ⟨hyW, mem_iUnion₂.mpr ⟨i, hi, hyCi⟩⟩, hyx⟩
  · have : CompactSpace U := isCompact_iff_compactSpace.mp hU_comp
    let F : I → Set U := fun i ↦ (Subtype.val : U → X) ⁻¹' C i.1
    have hF_closed : ∀ i : I, IsClosed (F i) := fun i ↦
      (hC i.1 i.2).isClosed.preimage continuous_subtype_val
    have hF_cov : (⋃ i : I, F i) = Set.univ := by
      ext ⟨x, hx⟩
      simp only [mem_iUnion, mem_preimage, F, mem_univ, iff_true]
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact ⟨⟨i, hi⟩, hxi⟩
    have hF_dim : ∀ i : I, HasCoveringDimLE (F i) 0 := fun i ↦ by
      have : CompactSpace (C i.1) := isCompact_iff_compactSpace.mp (hC i.1 i.2).isCompact
      have : TotallyDisconnectedSpace (C i.1) :=
        totallyDisconnectedSpace_subtype_iff.mpr (hC i.1 i.2).isTotallyDisconnected
      have : ZeroDimensionalSpace (C i.1) :=
        zeroDimensionalSpace_iff_totallyDisconnectedSpace.mpr inferInstance
      have hdimC : HasCoveringDimLE (C i.1) 0 :=
        hasCoveringDimLE_zero_of_lindelofSpace_zeroDimensionalSpace (C i.1)
      exact (Set.subtypePreimageHomeomorph (subset_biUnion_of_mem i.2)).hasCoveringDimLE 0
        |>.mpr hdimC
    have hU_dim : HasCoveringDimLE U 0 :=
      hasCoveringDimLE_of_finite_closed_cover hF_closed hF_cov hF_dim
    have : ZeroDimensionalSpace U := zeroDimensionalSpace_of_hasCoveringDimLE_zero hU_dim
    have : TotallyDisconnectedSpace U :=
      zeroDimensionalSpace_iff_totallyDisconnectedSpace.mp inferInstance
    exact totallyDisconnectedSpace_subtype_iff.mp inferInstance

/-- For every proper linear subspace $L \subsetneq \mathbb{R}^N$, every nonempty compact subset
$Y \subseteq L$ is the orthogonal projection $p_L(X)$ of some Cantor set $X \subseteq
\mathbb{R}^N$. -/
theorem exists_cantorSubsets_orthProj_eq {N : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL_top : L ≠ ⊤)
    (Y : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)))
    (hYL : (Y : Set (EuclideanSpace ℝ (Fin N))) ⊆ (L : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ X : CantorSubsets N, orthProjCompacts L X.1 = Y := by
  let E := EuclideanSpace ℝ (Fin N)
  have hL_orth_ne : Lᗮ ≠ ⊥ := fun hbot ↦ by
    apply hL_top
    calc
      L = Lᗮᗮ := L.orthogonal_orthogonal.symm
      _ = (⊥ : Submodule ℝ E)ᗮ := by rw [hbot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  obtain ⟨v, hv_orth, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_orth_ne
  have hv_proj : orthProj L v = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := L)).mpr hv_orth
  have : Nonempty (Y : Set E) := Y.nonempty.to_subtype
  have : CompactSpace (Y : Set E) := isCompact_iff_compactSpace.mp Y.isCompact
  obtain ⟨q, hq_cont, hq_surj⟩ := exists_nat_bool_continuous_surjective_of_compact (Y : Set E)
  let f : cantorSet → (Y : Set E) := q ∘ cantorSetHomeomorphNatToBool
  have hf_cont : Continuous f := hq_cont.comp cantorSetHomeomorphNatToBool.continuous
  have hf_surj : Function.Surjective f := hq_surj.comp cantorSetHomeomorphNatToBool.surjective
  let φ : cantorSet → E := fun t ↦ (t : ℝ) • v + (f t : E)
  have hφ_cont : Continuous φ :=
    (continuous_subtype_val.smul continuous_const).add (continuous_subtype_val.comp hf_cont)
  have hφ_proj : ∀ t : cantorSet, orthProj L (φ t) = (f t : E) := fun t ↦ by
    simp [φ, map_add, map_smul, hv_proj, orthProj_eq_self_iff.mpr (hYL (f t).2)]
  have hφ_inj : Function.Injective φ := fun t₁ t₂ hEq ↦ by
    have hf_eq : (f t₁ : E) = (f t₂ : E) := by
      have hp := congrArg (orthProj L) hEq
      rwa [hφ_proj t₁, hφ_proj t₂] at hp
    have hv_eq : (t₁ : ℝ) • v = (t₂ : ℝ) • v := by
      dsimp only [φ] at hEq
      rw [hf_eq] at hEq
      exact add_right_cancel hEq
    exact Subtype.ext (smul_left_injective ℝ hv_ne hv_eq)
  have hX_cantor : Descriptive.IsCantorSet (Set.range φ) :=
    isCantorSet_range_of_injective hφ_cont hφ_inj
  let X : CantorSubsets N :=
    ⟨⟨⟨Set.range φ, hX_cantor.isCompact⟩, hX_cantor.nonempty⟩, hX_cantor⟩
  refine ⟨X, ?_⟩
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [coe_orthProjCompacts]
  change orthProj L '' Set.range φ = (Y : Set E)
  ext y
  simp only [mem_image, mem_range, exists_exists_eq_and]
  refine ⟨?_, fun hyY ↦ ?_⟩
  · rintro ⟨t, rfl⟩
    rw [hφ_proj t]
    exact (f t).2
  · obtain ⟨t, ht⟩ := hf_surj ⟨y, hyY⟩
    exact ⟨t, by rw [hφ_proj t, ht]⟩

/-- The set of Cantor subsets $X \in \mathcal{C}(\mathbb{R}^N)$ whose orthogonal projection
$p_L(X)$ is a Cantor set. -/
def singleProjCantorSubsets {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Set (CantorSubsets N) :=
  {X | Descriptive.IsCantorSet (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N))))}

/-- Definitional unfolding of `singleProjCantorSubsets`. -/
theorem singleProjCantorSubsets_def {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    singleProjCantorSubsets L =
      {X : CantorSubsets N |
        Descriptive.IsCantorSet (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N))))} := by
  unfold singleProjCantorSubsets; rfl

/-- Membership characterization for `singleProjCantorSubsets`. -/
@[simp, grind =]
theorem mem_singleProjCantorSubsets_iff {N : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {X : CantorSubsets N} :
    X ∈ singleProjCantorSubsets L ↔
      Descriptive.IsCantorSet (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) := by
  unfold singleProjCantorSubsets; rfl

/-- The set of nonempty compacta $X \in \mathcal{K}(\mathbb{R}^N)$ whose orthogonal projection
$p_L(X)$ is a Cantor set. -/
def singleProjNonemptyCompacts {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Set (TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :=
  {X | Descriptive.IsCantorSet (orthProj L '' (X : Set (EuclideanSpace ℝ (Fin N))))}

/-- Definitional unfolding of `singleProjNonemptyCompacts`. -/
theorem singleProjNonemptyCompacts_def {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    singleProjNonemptyCompacts L =
      {X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
        Descriptive.IsCantorSet (orthProj L '' (X : Set (EuclideanSpace ℝ (Fin N))))} := by
  unfold singleProjNonemptyCompacts; rfl

/-- Membership characterization for `singleProjNonemptyCompacts`. -/
@[simp, grind =]
theorem mem_singleProjNonemptyCompacts_iff {N : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))} :
    X ∈ singleProjNonemptyCompacts L ↔
      Descriptive.IsCantorSet (orthProj L '' (X : Set (EuclideanSpace ℝ (Fin N)))) := by
  unfold singleProjNonemptyCompacts; rfl

/-- The set of Cantor embeddings $f \in \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ whose projected
image $p_L(f(\mathcal{C}))$ is a Cantor set. -/
def singleProjCantorEmbeddings {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Set (CantorEmbeddings N) :=
  {f | Descriptive.IsCantorSet (orthProj L '' Set.range f.1)}

/-- Definitional unfolding of `singleProjCantorEmbeddings`. -/
theorem singleProjCantorEmbeddings_def {N : ℕ} (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    singleProjCantorEmbeddings L =
      {f : CantorEmbeddings N |
        Descriptive.IsCantorSet (orthProj L '' Set.range f.1)} := by
  unfold singleProjCantorEmbeddings; rfl

/-- Membership characterization for `singleProjCantorEmbeddings`. -/
@[simp, grind =]
theorem mem_singleProjCantorEmbeddings_iff {N : ℕ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {f : CantorEmbeddings N} :
    f ∈ singleProjCantorEmbeddings L ↔
      Descriptive.IsCantorSet (orthProj L '' Set.range f.1) := by
  unfold singleProjCantorEmbeddings; rfl

private lemma continuous_orthProjCompacts {N : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Continuous (orthProjCompacts L) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun X Y ↦ by
    simpa using dist_orthProjCompacts_le L X Y).continuous

/-- For $N \ge 1$ and any nonzero linear subspace $L \subseteq \mathbb{R}^N$, the set of
Cantor subsets $X \in \mathcal{C}(\mathbb{R}^N)$ whose orthogonal projection $p_L(X)$ is a Cantor
set is a dense $G_\delta$ subset of $\mathcal{C}(\mathbb{R}^N)$. -/
theorem statement_easier_cantorSubsets {N : ℕ} (hN : 1 ≤ N)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL_bot : L ≠ ⊥) :
    IsGδ (singleProjCantorSubsets L) ∧ Dense (singleProjCantorSubsets L) := by
  classical
  let E := EuclideanSpace ℝ (Fin N)
  have hG : IsGδ (singleProjCantorSubsets L) := by
    have heq : singleProjCantorSubsets L =
        (fun X : CantorSubsets N ↦ orthProjCompacts L X.1) ⁻¹'
          {K : TopologicalSpace.NonemptyCompacts E | Descriptive.IsCantorSet (K : Set E)} := by
      ext X
      rw [mem_singleProjCantorSubsets_iff]
      change Descriptive.IsCantorSet (orthProj L '' (X.1 : Set E)) ↔
        Descriptive.IsCantorSet (orthProjCompacts L X.1 : Set E)
      rw [coe_orthProjCompacts]
    rw [heq]
    exact (isGδ_setOf_isCantorSet N).preimage
      ((continuous_orthProjCompacts L).comp continuous_subtype_val)
  have hd : Dense (singleProjCantorSubsets L) := by
    rw [Metric.dense_iff]
    intro K ε hε
    obtain ⟨A, hA_ne, -, -, hKA⟩ :=
      exists_finset_inGeneralPosition_hausdorffDist_lt hN (half_pos hε) K.1
    let P : Finset (E × E) := (A ×ˢ A).filter fun p ↦ p.1 ≠ p.2
    have hex_r : ∃ r > 0, r < ε / 2 ∧
        (A : Set E).PairwiseDisjoint (fun a ↦ Metric.ball a r) := by
      by_cases hP : P.Nonempty
      · let m₀ : ℝ := P.inf' hP fun p ↦ dist p.1 p.2
        have hm₀_pos : 0 < m₀ := (Finset.lt_inf'_iff hP).mpr fun p hp ↦
          dist_pos.mpr (Finset.mem_filter.mp hp).2
        let r : ℝ := min (ε / 3) (m₀ / 3)
        refine ⟨r, by positivity, lt_of_le_of_lt (min_le_left _ _) (by linarith),
          fun a ha b hb hab ↦ Metric.ball_disjoint_ball ?_⟩
        have hp : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
        linarith [Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hp,
          min_le_right (ε / 3) (m₀ / 3)]
      · refine ⟨ε / 3, by positivity, by linarith, fun a ha b hb hab ↦ False.elim <|
          hP ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩⟩⟩
    obtain ⟨r, hr_pos, hr_lt, hball_disj⟩ := hex_r
    choose C hC_cantor hC_sub hC_proj using
      fun a : E ↦ exists_cantorSet_subset_ball_parallel hL_bot a hr_pos
    have hC_disj : (A : Set E).PairwiseDisjoint C := fun a ha b hb hab ↦
      (hball_disj ha hb hab).mono (hC_sub a) (hC_sub b)
    have hU_cantor : Descriptive.IsCantorSet (⋃ a ∈ A, C a) :=
      isCantorSet_biUnion_of_pairwiseDisjoint hA_ne (fun a _ ↦ hC_cantor a) hC_disj
    have hU_proj : Descriptive.IsCantorSet (orthProj L '' (⋃ a ∈ A, C a)) := by
      rw [Set.image_iUnion₂]
      exact isCantorSet_biUnion hA_ne (fun a _ ↦ hC_proj a)
    let X : CantorSubsets N :=
      ⟨⟨⟨⋃ a ∈ A, C a, hU_cantor.isCompact⟩, hU_cantor.nonempty⟩, hU_cantor⟩
    have hAX : Metric.hausdorffDist (A : Set E) (X.1 : Set E) ≤ r := by
      refine Metric.hausdorffDist_le_of_mem_dist hr_pos.le ?_ ?_
      · intro a ha
        obtain ⟨u, hua⟩ := (hC_cantor a).nonempty
        have hau : dist a u < r := by
          rw [dist_comm]; exact Metric.mem_ball.mp (hC_sub a hua)
        exact ⟨u, mem_iUnion₂.mpr ⟨a, ha, hua⟩, hau.le⟩
      · intro u hu
        obtain ⟨a, haA, hua⟩ := mem_iUnion₂.mp hu
        exact ⟨a, haA, (Metric.mem_ball.mp (hC_sub a hua)).le⟩
    have hKX : dist X K < ε := by
      change dist X.1 K.1 < ε
      rw [TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
      have hfin_KA : Metric.hausdorffEDist (K.1 : Set E) (A : Set E) ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.1.nonempty hA_ne.to_set
          K.1.isCompact.isBounded A.finite_toSet.isCompact.isBounded
      have htri : Metric.hausdorffDist (K.1 : Set E) (X.1 : Set E) ≤
          Metric.hausdorffDist (K.1 : Set E) (A : Set E) +
            Metric.hausdorffDist (A : Set E) (X.1 : Set E) :=
        Metric.hausdorffDist_triangle hfin_KA
      linarith
    exact ⟨X, Metric.mem_ball.mpr hKX, hU_proj⟩
  exact ⟨hG, hd⟩

/-- For $N \ge 1$ and any nonzero linear subspace $L \subseteq \mathbb{R}^N$, the set of
nonempty compacta $X \in \mathcal{K}(\mathbb{R}^N)$ whose orthogonal projection $p_L(X)$ is a
Cantor set is a dense $G_\delta$ subset of $\mathcal{K}(\mathbb{R}^N)$. -/
theorem statement_easier_nonemptyCompacts {N : ℕ} (hN : 1 ≤ N)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL_bot : L ≠ ⊥) :
    IsGδ (singleProjNonemptyCompacts L) ∧ Dense (singleProjNonemptyCompacts L) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hG : IsGδ (singleProjNonemptyCompacts L) := by
    have heq : singleProjNonemptyCompacts L =
        orthProjCompacts L ⁻¹'
          {K : TopologicalSpace.NonemptyCompacts E | Descriptive.IsCantorSet (K : Set E)} := by
      ext X
      rw [mem_singleProjNonemptyCompacts_iff]
      change Descriptive.IsCantorSet (orthProj L '' (X : Set E)) ↔
        Descriptive.IsCantorSet (orthProjCompacts L X : Set E)
      rw [coe_orthProjCompacts]
    rw [heq]
    exact (isGδ_setOf_isCantorSet N).preimage (continuous_orthProjCompacts L)
  have hd : Dense (singleProjNonemptyCompacts L) := by
    rw [Metric.dense_iff]
    intro K ε hε
    obtain ⟨K₁, hK₁_ball, hK₁_cantor⟩ :=
      Metric.dense_iff.mp (dense_setOf_isCantorSet hN) K (ε / 2) (half_pos hε)
    obtain ⟨X, hX_ball, hX_mem⟩ :=
      Metric.dense_iff.mp (statement_easier_cantorSubsets hN hL_bot).2
        ⟨K₁, hK₁_cantor⟩ (ε / 2) (half_pos hε)
    refine ⟨X.1, Metric.mem_ball.mpr ?_, mem_singleProjCantorSubsets_iff.mp hX_mem⟩
    have h1 : dist X.1 K₁ < ε / 2 := Metric.mem_ball.mp hX_ball
    have h2 : dist K₁ K < ε / 2 := Metric.mem_ball.mp hK₁_ball
    linarith [dist_triangle X.1 K₁ K]
  exact ⟨hG, hd⟩

/-- For $N \ge 1$ and any nonzero linear subspace $L \subseteq \mathbb{R}^N$, the set of
Cantor embeddings $f \in \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ whose projected image
$p_L(f(\mathcal{C}))$ is a Cantor set is a dense $G_\delta$ subset of
$\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$. -/
theorem statement_easier_cantorEmbeddings {N : ℕ} (hN : 1 ≤ N)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL_bot : L ≠ ⊥) :
    IsGδ (singleProjCantorEmbeddings L) ∧ Dense (singleProjCantorEmbeddings L) := by
  have heq : singleProjCantorEmbeddings L = embeddingImage ⁻¹' singleProjCantorSubsets L := by
    ext f
    simp [coe_embeddingImage]
  rw [heq]
  have ⟨hG, hd⟩ := statement_easier_cantorSubsets hN hL_bot
  exact isGδ_and_dense_preimage_of_continuous_isOpenMap
    continuous_embeddingImage isOpenMap_embeddingImage hG hd

end SingleProjection

/-! ### 3. Countable Families of Projections (Corollary 5.2) -/

section CountableProjections

/-- For $N \ge 1$ and any countable family of nonzero linear subspaces $L_k \subseteq \mathbb{R}^N$,
the Cantor subsets $X \in \mathcal{C}(\mathbb{R}^N)$ whose orthogonal projection $p_{L_k}(X)$ is a
Cantor set for every $k$ form a dense $G_\delta$ subset of $\mathcal{C}(\mathbb{R}^N)$. -/
theorem corollary_countable_projections_cantorSubsets {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Countable ι]
    (L : ι → Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hL : ∀ k, L k ≠ ⊥) :
    IsGδ {X : CantorSubsets N |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' (X.1 : Set (EuclideanSpace ℝ (Fin N))))} ∧
    Dense {X : CantorSubsets N |
      ∀ k, Descriptive.IsCantorSet
        (orthProj (L k) '' (X.1 : Set (EuclideanSpace ℝ (Fin N))))} := by
  have heq : {X : CantorSubsets N |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' (X.1 : Set (EuclideanSpace ℝ (Fin N))))} =
      ⋂ k : ι, singleProjCantorSubsets (L k) := by
    ext X; simp
  rw [heq]
  refine ⟨IsGδ.iInter fun k ↦ (statement_easier_cantorSubsets hN (hL k)).1,
    dense_iInter_of_Gδ (fun k ↦ (statement_easier_cantorSubsets hN (hL k)).1)
      (fun k ↦ (statement_easier_cantorSubsets hN (hL k)).2)⟩

/-- For $N \ge 1$ and any countable family of nonzero linear subspaces $L_k \subseteq \mathbb{R}^N$,
the nonempty compacta $X \in \mathcal{K}(\mathbb{R}^N)$ whose orthogonal projection $p_{L_k}(X)$ is
a Cantor set for every $k$ form a dense $G_\delta$ subset of $\mathcal{K}(\mathbb{R}^N)$. -/
theorem corollary_countable_projections_nonemptyCompacts {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Countable ι]
    (L : ι → Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hL : ∀ k, L k ≠ ⊥) :
    IsGδ {X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' (X : Set (EuclideanSpace ℝ (Fin N))))} ∧
    Dense {X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' (X : Set (EuclideanSpace ℝ (Fin N))))} := by
  have heq : {X : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N)) |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' (X : Set (EuclideanSpace ℝ (Fin N))))} =
      ⋂ k : ι, singleProjNonemptyCompacts (L k) := by
    ext X; simp
  rw [heq]
  refine ⟨IsGδ.iInter fun k ↦ (statement_easier_nonemptyCompacts hN (hL k)).1,
    dense_iInter_of_Gδ (fun k ↦ (statement_easier_nonemptyCompacts hN (hL k)).1)
      (fun k ↦ (statement_easier_nonemptyCompacts hN (hL k)).2)⟩

/-- For $N \ge 1$ and any countable family of nonzero linear subspaces $L_k \subseteq \mathbb{R}^N$,
the Cantor embeddings $f \in \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ whose projected image
$p_{L_k}(f(\mathcal{C}))$ is a Cantor set for every $k$ form a dense $G_\delta$ subset of
$\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$. -/
theorem corollary_countable_projections_cantorEmbeddings {N : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Countable ι]
    (L : ι → Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hL : ∀ k, L k ≠ ⊥) :
    IsGδ {f : CantorEmbeddings N |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' Set.range f.1)} ∧
    Dense {f : CantorEmbeddings N |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' Set.range f.1)} := by
  have heq : {f : CantorEmbeddings N |
      ∀ k, Descriptive.IsCantorSet (orthProj (L k) '' Set.range f.1)} =
      ⋂ k : ι, singleProjCantorEmbeddings (L k) := by
    ext f; simp
  rw [heq]
  refine ⟨IsGδ.iInter fun k ↦ (statement_easier_cantorEmbeddings hN (hL k)).1,
    dense_iInter_of_Gδ (fun k ↦ (statement_easier_cantorEmbeddings hN (hL k)).1)
      (fun k ↦ (statement_easier_cantorEmbeddings hN (hL k)).2)⟩

end CountableProjections

end Papers.arxiv_2212_02982
