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

public import Papers.arxiv_2212_02982.Appendix
public import Papers.arxiv_2212_02982.IsolatedPoints
public import Papers.arxiv_2212_02982.ZeroDim

import Mathlib.Topology.Baire.Lemmas

/-!
# Main Results: All Projections of a Typical Cantor Set Are Cantor Sets

Assembly of the main theorem and corollaries of Olga Frolkina,
*All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`),
formalized under standard Lean axioms.

Combining Statements 1.4, 1.5, and 1.6 (proved in `IsolatedPoints.lean` and `ZeroDim.lean`), we
define $\mathcal{P} = (\mathcal{Z} \setminus \mathcal{D}) \setminus \mathcal{I} \subseteq
\mathcal{C}(\mathbb{R}^N)$ and establish:

- **Theorem 1.1**: `theorem_main`, proving that $\mathcal{P}$ is a dense
  $G_\delta$ subset of $\mathcal{C}(\mathbb{R}^N)$ whose elements project onto a Cantor set in
  every nonzero linear subspace $L \subseteq \mathbb{R}^N$ (and, via Remark 1.7, under every
  nontrivial oblique projection).
- **Corollary 1.2**: `corollary_space_of_compacta`, transporting
  $\mathcal{P}$ into the hyperspace $\mathcal{K}(\mathbb{R}^N)$ of nonempty compacta.
- **Corollary 1.3**: `corollary_space_of_embeddings`, pulling back
  $\mathcal{P}$ along the continuous open surjection $\mathcal{E} : \mathrm{Emb}(\mathcal{C},
  \mathbb{R}^N) \to \mathcal{C}(\mathbb{R}^N)$ of Lemma 5.3.
- **Non-vacuity witnesses**: `nonempty_typicalCantorProjSet`,
  `nonempty_typicalCantorProjCompacts`, `nonempty_typicalCantorProjEmbeddings`, and explicit
  witnesses in dimension $N = 2$.

## Source correspondence

- `main.tex` (`arXiv:2212.02982v1`):
  - Section 1, Theorem 1.1 (, lines 243–254 & 376–377):
    `typicalCantorProjSet`, `isGδ_typicalCantorProjSet`, `dense_typicalCantorProjSet`,
    `isCantorSet_orthProj_of_mem_typicalCantorProjSet`, `theorem_main`.
  - Section 1, Corollary 1.2 (, lines 280–286):
    `typicalCantorProjCompacts`, `isGδ_typicalCantorProjCompacts`,
    `dense_typicalCantorProjCompacts`, `corollary_space_of_compacta`.
  - Section 1, Corollary 1.3 (, lines 305–317):
    `typicalCantorProjEmbeddings`, `isGδ_typicalCantorProjEmbeddings`,
    `dense_typicalCantorProjEmbeddings`, `corollary_space_of_embeddings`.
  - Section 1, Remark 1.7 (lines 379–391): `isCantorSet_obliqueProj_of_mem_typicalCantorProjSet`.
-/

namespace Papers.arxiv_2212_02982

public section

open Filter Set Topology

/-! ### 1. Theorem 1.1: Typical Cantor Subsets in $\mathcal{C}(\mathbb{R}^N)$ -/

section TheoremMain

/-- The dense $G_\delta$ subset $\mathcal{P} = (\mathcal{Z} \setminus \mathcal{D}) \setminus
\mathcal{I} \subseteq \mathcal{C}(\mathbb{R}^N)$ of Cantor sets all of whose nontrivial
orthogonal projections are Cantor sets. -/
def typicalCantorProjSet (N : ℕ) : Set (CantorSubsets N) :=
  (zeroDimProjSet N \ onePointProjSet N) \ isolatedPointProjSet N

/-- Definitional unfolding of `typicalCantorProjSet`. -/
theorem typicalCantorProjSet_def (N : ℕ) :
    typicalCantorProjSet N =
      (zeroDimProjSet N \ onePointProjSet N) \ isolatedPointProjSet N := by
  unfold typicalCantorProjSet; rfl

/-- Membership characterization for `typicalCantorProjSet`. -/
@[simp, grind =]
theorem mem_typicalCantorProjSet_iff {N : ℕ} {X : CantorSubsets N} :
    X ∈ typicalCantorProjSet N ↔
      X ∈ zeroDimProjSet N ∧ X ∉ onePointProjSet N ∧ X ∉ isolatedPointProjSet N := by
  rw [typicalCantorProjSet_def]
  simp only [Set.mem_sdiff]
  tauto

/-- For every $N \in \mathbb{N}$, `typicalCantorProjSet N` is a $G_\delta$ subset of
`CantorSubsets N`. -/
theorem isGδ_typicalCantorProjSet (N : ℕ) : IsGδ (typicalCantorProjSet N) := by
  have heq : typicalCantorProjSet N =
      zeroDimProjSet N ∩ ((onePointProjSet N)ᶜ ∩ (isolatedPointProjSet N)ᶜ) := by
    ext X
    simp
  rw [heq]
  exact (isGδ_zeroDimProjSet N).inter
    ((isClosed_onePointProjSet N).isOpen_compl.isGδ.inter (isGδ_compl_isolatedPointProjSet N))

/-- For $N \ge 1$, `typicalCantorProjSet N` is dense in `CantorSubsets N`. -/
theorem dense_typicalCantorProjSet {N : ℕ} (hN : 1 ≤ N) : Dense (typicalCantorProjSet N) := by
  have hD_open : IsOpen (onePointProjSet N)ᶜ := (isClosed_onePointProjSet N).isOpen_compl
  have hD_dense : Dense (onePointProjSet N)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl,
      (isClosed_onePointProjSet N).isNowhereDense_iff.mp (isNowhereDense_onePointProjSet hN),
      compl_empty]
  have hI_dense : Dense (isolatedPointProjSet N)ᶜ := by
    rw [isolatedPointProjSet_eq_iUnion, Set.compl_iUnion]
    refine dense_iInter_of_isOpen
      (fun k ↦ (isClosed_isolatedPointProjLayer N k).isOpen_compl) (fun k ↦ ?_)
    rw [dense_iff_closure_eq, closure_compl,
      (isClosed_isolatedPointProjLayer N k).isNowhereDense_iff.mp
        (isNowhereDense_isolatedPointProjLayer hN k),
      compl_empty]
  let F : Fin 3 → Set (CantorSubsets N)
    | 0 => zeroDimProjSet N
    | 1 => (onePointProjSet N)ᶜ
    | 2 => (isolatedPointProjSet N)ᶜ
  have heq : typicalCantorProjSet N = ⋂ i : Fin 3, F i := by
    ext X
    simp [F, Fin.forall_fin_succ]
  rw [heq]
  refine dense_iInter_of_Gδ ?_ ?_
  · intro i
    fin_cases i
    · exact isGδ_zeroDimProjSet N
    · exact hD_open.isGδ
    · exact isGδ_compl_isolatedPointProjSet N
  · intro i
    fin_cases i
    · exact dense_zeroDimProjSet hN
    · exact hD_dense
    · exact hI_dense

/-- Every orthogonal projection of any $X \in \text{typicalCantorProjSet}\,N$ onto a nonzero
linear subspace $L \subseteq \mathbb{R}^N$ is a Cantor set. -/
theorem isCantorSet_orthProj_of_mem_typicalCantorProjSet {N : ℕ}
    {X : CantorSubsets N} (hX : X ∈ typicalCantorProjSet N)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hL : L ≠ ⊥) :
    Descriptive.IsCantorSet (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) := by
  obtain ⟨hZ, hnotD, hnotI⟩ := mem_typicalCantorProjSet_iff.mp hX
  set Y : Set (EuclideanSpace ℝ (Fin N)) :=
    orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))
  have hY_ne : Y.Nonempty := X.1.nonempty.image (orthProj L)
  have hY_compact : IsCompact Y := X.1.isCompact.image (orthProj L).continuous
  have hY_td : IsTotallyDisconnected Y :=
    isTotallyDisconnected_orthProj_of_mem_zeroDimProjSet hZ L
  have hY_nontriv : Y.Nontrivial := by
    by_contra h
    rw [Set.not_nontrivial_iff] at h
    exact hnotD (mem_onePointProjSet_iff.mpr ⟨L, hL, h⟩)
  have hY_preperfect : Preperfect Y := by
    rw [preperfect_iff_nhds]
    intro y hy U hU
    obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU
    by_contra hnone
    push Not at hnone
    have hVY_eq : V ∩ Y = {y} := by
      ext z
      constructor
      · rintro ⟨hzV, hzY⟩
        exact hnone z ⟨hVU hzV, hzY⟩
      · rintro rfl
        exact ⟨hyV, hy⟩
    exact hnotI (mem_isolatedPointProjSet_iff.mpr ⟨L, hL, hY_nontriv, y, hy, V, hV_open, hVY_eq⟩)
  exact Descriptive.isCantorSet_iff.mpr
    ⟨hY_ne, hY_compact, ⟨hY_compact.isClosed, hY_preperfect⟩, hY_td⟩

/-- For every $X \in \text{typicalCantorProjSet}\,N$ and every complementary decomposition
$\mathbb{R}^N = L_1 \oplus L_2$ with $L_1 \ne \{0\}$, the oblique projection of $X$ onto $L_1$
parallel to $L_2$ is a Cantor set. -/
theorem isCantorSet_obliqueProj_of_mem_typicalCantorProjSet {N : ℕ}
    {X : CantorSubsets N} (hX : X ∈ typicalCantorProjSet N)
    {L₁ L₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hCompl : IsCompl L₁ L₂)
    (hL₁ : L₁ ≠ ⊥) :
    Descriptive.IsCantorSet
      (obliqueProj L₁ L₂ hCompl '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hL₂_ne_top : L₂ ≠ ⊤ := by
    rintro rfl
    have hbot : L₁ = ⊥ := hCompl.inf_eq_bot ▸ (inf_top_eq L₁).symm
    exact hL₁ hbot
  have hL₂_orth_ne_bot : L₂ᗮ ≠ ⊥ := by
    intro hbot
    have htop : L₂ = ⊤ := by
      have h := congr_arg Submodule.orthogonal hbot
      simpa [Submodule.orthogonal_orthogonal] using h
    exact hL₂_ne_top htop
  obtain ⟨e, -, he_img, -⟩ :=
    exists_continuousLinearEquiv_obliqueProj_eq_orthProj L₁ L₂ hCompl
      (X.1 : Set (EuclideanSpace ℝ (Fin N)))
  have hcantor_orth :
      Descriptive.IsCantorSet (orthProj L₂ᗮ '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) :=
    isCantorSet_orthProj_of_mem_typicalCantorProjSet hX hL₂_orth_ne_bot
  rw [← he_img] at hcantor_orth
  exact (Homeomorph.isCantorSet_image_iff e.toHomeomorph).mp hcantor_orth

/-- For every $N \ge 1$, there exists a dense $G_\delta$ subset
$\mathcal{P} \subseteq \mathcal{C}(\mathbb{R}^N)$ such that for every $X \in \mathcal{P}$ and
every nonzero linear subspace $L \subseteq \mathbb{R}^N$, the orthogonal projection $p_L(X)$ is a
Cantor set. -/
theorem theorem_main {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : Set (CantorSubsets N),
      IsGδ P ∧ Dense P ∧
      ∀ X ∈ P, ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)), L ≠ ⊥ →
        Descriptive.IsCantorSet (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin N)))) :=
  ⟨typicalCantorProjSet N, isGδ_typicalCantorProjSet N, dense_typicalCantorProjSet hN,
    fun _ hX _ hL ↦ isCantorSet_orthProj_of_mem_typicalCantorProjSet hX hL⟩

end TheoremMain

/-! ### 2. Corollary 1.2: Typical Compacta in $\mathcal{K}(\mathbb{R}^N)$ -/

section CorollaryCompacta

private lemma isGδ_image_val_of_isGδ {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : IsGδ S) {P : Set S} (hP : IsGδ P) :
    IsGδ ((Subtype.val : S → X) '' P) := by
  obtain ⟨ℱ, hℱ_open, hℱ_count, rfl⟩ := hP
  choose U hU_open hU_eq using fun V (hV : V ∈ ℱ) ↦ isOpen_induced_iff.mp (hℱ_open V hV)
  have hU_set : IsGδ (⋂ V : ℱ, U V.1 V.2) :=
    have : Countable ℱ := hℱ_count.to_subtype
    IsGδ.iInter_of_isOpen fun V ↦ hU_open V.1 V.2
  have heq : (Subtype.val : S → X) '' (⋂₀ ℱ) = (⋂ V : ℱ, U V.1 V.2) ∩ S := by
    ext x
    constructor
    · rintro ⟨⟨y, hyS⟩, hyP, rfl⟩
      refine ⟨Set.mem_iInter.mpr fun V ↦ ?_, hyS⟩
      have hyV : (⟨y, hyS⟩ : S) ∈ V.1 := Set.mem_sInter.mp hyP V.1 V.2
      rwa [← hU_eq V.1 V.2] at hyV
    · rintro ⟨hxU, hxS⟩
      refine ⟨⟨x, hxS⟩, Set.mem_sInter.mpr fun V hV ↦ ?_, rfl⟩
      rw [← hU_eq V hV]
      exact Set.mem_iInter.mp hxU ⟨V, hV⟩
  rw [heq]
  exact hU_set.inter hS

private lemma dense_image_val_of_dense {X : Type*} [TopologicalSpace X]
    {S : Set X} (hS : Dense S) {P : Set S} (hP : Dense P) :
    Dense ((Subtype.val : S → X) '' P) := by
  rw [dense_iff_inter_open]
  intro U hU_open hU_ne
  have hUS_ne : (U ∩ S).Nonempty := hS.inter_open_nonempty U hU_open hU_ne
  have hpre_open : IsOpen ((Subtype.val : S → X) ⁻¹' U) :=
    hU_open.preimage continuous_subtype_val
  obtain ⟨x, hxU, hxS⟩ := hUS_ne
  have hpre_ne : ((Subtype.val : S → X) ⁻¹' U).Nonempty := ⟨⟨x, hxS⟩, hxU⟩
  obtain ⟨y, hyU, hyP⟩ := hP.inter_open_nonempty _ hpre_open hpre_ne
  exact ⟨y.1, hyU, Set.mem_image_of_mem Subtype.val hyP⟩

/-- The dense $G_\delta$ subset $\mathcal{A} \subseteq \mathcal{K}(\mathbb{R}^N)$ of nonempty
compacta that are Cantor sets all of whose nontrivial orthogonal projections are Cantor sets. -/
def typicalCantorProjCompacts (N : ℕ) :
    Set (TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))) :=
  Subtype.val '' typicalCantorProjSet N

/-- Definitional unfolding of `typicalCantorProjCompacts`. -/
theorem typicalCantorProjCompacts_def (N : ℕ) :
    typicalCantorProjCompacts N = Subtype.val '' typicalCantorProjSet N := by
  unfold typicalCantorProjCompacts; rfl

/-- Membership characterization for `typicalCantorProjCompacts`. -/
@[simp, grind =]
theorem mem_typicalCantorProjCompacts_iff {N : ℕ}
    {K : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))} :
    K ∈ typicalCantorProjCompacts N ↔
      ∃ hK : Descriptive.IsCantorSet (K : Set (EuclideanSpace ℝ (Fin N))),
        (⟨K, hK⟩ : CantorSubsets N) ∈ typicalCantorProjSet N := by
  rw [typicalCantorProjCompacts_def]
  constructor
  · rintro ⟨⟨K', hK'⟩, hmem, rfl⟩
    exact ⟨hK', hmem⟩
  · rintro ⟨hK, hmem⟩
    exact ⟨⟨K, hK⟩, hmem, rfl⟩

/-- For every $N \in \mathbb{N}$, `typicalCantorProjCompacts N` is a $G_\delta$ subset of
$\mathcal{K}(\mathbb{R}^N)$. -/
theorem isGδ_typicalCantorProjCompacts (N : ℕ) : IsGδ (typicalCantorProjCompacts N) := by
  rw [typicalCantorProjCompacts_def]
  exact isGδ_image_val_of_isGδ (isGδ_setOf_isCantorSet N) (isGδ_typicalCantorProjSet N)

/-- For $N \ge 1$, `typicalCantorProjCompacts N` is dense in $\mathcal{K}(\mathbb{R}^N)$. -/
theorem dense_typicalCantorProjCompacts {N : ℕ} (hN : 1 ≤ N) :
    Dense (typicalCantorProjCompacts N) := by
  rw [typicalCantorProjCompacts_def]
  exact dense_image_val_of_dense (dense_setOf_isCantorSet hN) (dense_typicalCantorProjSet hN)

/-- For every $N \ge 1$, there exists a dense $G_\delta$ subset
$\mathcal{A} \subseteq \mathcal{K}(\mathbb{R}^N)$ such that every $X \in \mathcal{A}$ is a Cantor
set all of whose nontrivial orthogonal projections are Cantor sets. -/
theorem corollary_space_of_compacta {N : ℕ} (hN : 1 ≤ N) :
    ∃ A : Set (TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))),
      IsGδ A ∧ Dense A ∧
      ∀ X ∈ A, Descriptive.IsCantorSet (X : Set (EuclideanSpace ℝ (Fin N))) ∧
        ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)), L ≠ ⊥ →
          Descriptive.IsCantorSet (orthProj L '' (X : Set (EuclideanSpace ℝ (Fin N)))) := by
  refine ⟨typicalCantorProjCompacts N, isGδ_typicalCantorProjCompacts N,
    dense_typicalCantorProjCompacts hN, fun X hX ↦ ?_⟩
  obtain ⟨hX_cantor, hX_mem⟩ := mem_typicalCantorProjCompacts_iff.mp hX
  exact ⟨hX_cantor, fun L hL ↦ isCantorSet_orthProj_of_mem_typicalCantorProjSet hX_mem hL⟩

end CorollaryCompacta

/-! ### 3. Corollary 1.3: Typical Embeddings in $\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ -/

section CorollaryEmbeddings

/-- The dense $G_\delta$ subset $\mathcal{B} = \mathcal{E}^{-1}(\mathcal{P}) \subseteq
\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ of embeddings of the ternary Cantor set whose image has
Cantor-set projections onto every nonzero linear subspace. -/
noncomputable def typicalCantorProjEmbeddings (N : ℕ) : Set (CantorEmbeddings N) :=
  embeddingImage ⁻¹' typicalCantorProjSet N

/-- Definitional unfolding of `typicalCantorProjEmbeddings`. -/
theorem typicalCantorProjEmbeddings_def (N : ℕ) :
    typicalCantorProjEmbeddings N = embeddingImage ⁻¹' typicalCantorProjSet N := by
  unfold typicalCantorProjEmbeddings; rfl

/-- Membership characterization for `typicalCantorProjEmbeddings`. -/
@[simp, grind =]
theorem mem_typicalCantorProjEmbeddings_iff {N : ℕ} {f : CantorEmbeddings N} :
    f ∈ typicalCantorProjEmbeddings N ↔ embeddingImage f ∈ typicalCantorProjSet N := by
  rw [typicalCantorProjEmbeddings_def]
  rfl

/-- For every $N \in \mathbb{N}$, `typicalCantorProjEmbeddings N` is a $G_\delta$ subset of
$\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$. -/
theorem isGδ_typicalCantorProjEmbeddings (N : ℕ) : IsGδ (typicalCantorProjEmbeddings N) := by
  rw [typicalCantorProjEmbeddings_def]
  exact (isGδ_typicalCantorProjSet N).preimage continuous_embeddingImage

/-- For $N \ge 1$, `typicalCantorProjEmbeddings N` is dense in
$\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$. -/
theorem dense_typicalCantorProjEmbeddings {N : ℕ} (hN : 1 ≤ N) :
    Dense (typicalCantorProjEmbeddings N) := by
  rw [typicalCantorProjEmbeddings_def]
  exact (isGδ_and_dense_preimage_of_continuous_isOpenMap
    continuous_embeddingImage isOpenMap_embeddingImage
    (isGδ_typicalCantorProjSet N) (dense_typicalCantorProjSet hN)).2

/-- For every $N \ge 1$, there exists a dense $G_\delta$ subset
$\mathcal{B} \subseteq \mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$ such that for every
$f \in \mathcal{B}$ and every nonzero linear subspace $L \subseteq \mathbb{R}^N$, the orthogonal
projection $p_L(f(\mathcal{C}))$ is a Cantor set. -/
theorem corollary_space_of_embeddings {N : ℕ} (hN : 1 ≤ N) :
    ∃ B : Set (CantorEmbeddings N),
      IsGδ B ∧ Dense B ∧
      ∀ f ∈ B, ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin N)), L ≠ ⊥ →
        Descriptive.IsCantorSet (orthProj L '' Set.range f.1) := by
  refine ⟨typicalCantorProjEmbeddings N, isGδ_typicalCantorProjEmbeddings N,
    dense_typicalCantorProjEmbeddings hN, fun f hf L hL ↦ ?_⟩
  have hmem : embeddingImage f ∈ typicalCantorProjSet N :=
    mem_typicalCantorProjEmbeddings_iff.mp hf
  simpa [coe_embeddingImage] using isCantorSet_orthProj_of_mem_typicalCantorProjSet hmem hL

end CorollaryEmbeddings

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

/-- For every $N \ge 1$, `typicalCantorProjSet N` is nonempty: there exists a Cantor subset
$X \in \mathcal{C}(\mathbb{R}^N)$ all of whose nontrivial orthogonal projections are Cantor
sets. -/
theorem nonempty_typicalCantorProjSet {N : ℕ} (hN : 1 ≤ N) :
    (typicalCantorProjSet N).Nonempty := by
  have : Nonempty (CantorSubsets N) := nonempty_cantorSubsets hN
  exact (dense_typicalCantorProjSet hN).nonempty

/-- For every $N \ge 1$, `typicalCantorProjCompacts N` is nonempty. -/
theorem nonempty_typicalCantorProjCompacts {N : ℕ} (hN : 1 ≤ N) :
    (typicalCantorProjCompacts N).Nonempty :=
  (nonempty_typicalCantorProjSet hN).image Subtype.val

/-- For every $N \ge 1$, `typicalCantorProjEmbeddings N` is nonempty. -/
theorem nonempty_typicalCantorProjEmbeddings {N : ℕ} (hN : 1 ≤ N) :
    (typicalCantorProjEmbeddings N).Nonempty := by
  have : Nonempty (CantorEmbeddings N) := nonempty_cantorEmbeddings hN
  exact (dense_typicalCantorProjEmbeddings hN).nonempty

/-- Concrete non-vacuity witness in dimension $N = 2$: there exists a Cantor subset
$X \subseteq \mathbb{R}^2$ whose orthogonal projection onto every nonzero linear subspace of
$\mathbb{R}^2$ is a Cantor set (so in particular onto both coordinate axes and every line). -/
theorem exists_cantorSet_plane_all_projections_cantor :
    ∃ X : CantorSubsets 2,
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), L ≠ ⊥ →
        Descriptive.IsCantorSet (orthProj L '' (X.1 : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨X, hX⟩ := nonempty_typicalCantorProjSet (N := 2) (by omega)
  exact ⟨X, fun L hL ↦ isCantorSet_orthProj_of_mem_typicalCantorProjSet hX hL⟩

end NonVacuity

end

end Papers.arxiv_2212_02982
