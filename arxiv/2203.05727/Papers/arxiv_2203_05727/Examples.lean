module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamal K. Dey, Michał Lipiński, Marian
   Mrozek, Ryan Slechta, "Tracking Dynamical Features via Continuation and Persistence",
   arXiv:2203.05727, https://arxiv.org/abs/2203.05727v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05727.Persistence

/-!
# Intended-Domain Examples and Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate combinatorial dynamical systems on a finite
1-dimensional simplicial complex $K$ (a path of two edges $0 - 1 - 2$ on vertex set `Fin 3`)
together with multivector fields possessing both critical and regular multivectors, nontrivial
isolated invariant sets with nontrivial Conley index, strictly nested index pairs, atomic
refinements and coarsenings, and explicit runs of the Tracking Protocol (`trackingProtocolStep`).

## Main declarations

- `Papers.arxiv_2203_05727.twoEdgeComplex`: finite simplicial complex on `Fin 3` with vertices
  $\{0\}, \{1\}, \{2\}$ and edges $\{0, 1\}, \{1, 2\}$.
- `Papers.arxiv_2203_05727.gradientMultivectorField`: multivector field
  $\mathcal{V}_0 = \{\{\{0\}\}, \{\{1\}, \{0, 1\}\}, \{\{2\}, \{1, 2\}\}\}$ having one critical
  attracting vertex $\{0\}$ and two regular gradient pairs.
- `Papers.arxiv_2203_05727.refinedMultivectorField`: atomic refinement $\mathcal{V}_1$ splitting
  $\{\{1\}, \{0, 1\}\}$ into singletons $\{\{1\}\}$ and $\{\{0, 1\}\}$.
- `Papers.arxiv_2203_05727.nontrivial_conleyIndex_mv₀`,
  `Papers.arxiv_2203_05727.isCritical_mv₀`, and
  `Papers.arxiv_2203_05727.nonvacuity_tracking_witness`: joint non-vacuity witnesses confirming
  that `IsIsolatedInvariantSet`, `IsIndexPair`, `IsAtomicRefinement`, `IsAtomicCoarsening`,
  `Continues`, and `trackingProtocolStep` are simultaneously inhabited on non-degenerate complexes
  with nontrivial Conley homology.

## Source correspondence

- `2prelim.tex` (Section 2),
  `3trackingprotocol.tex` (Section 3), and
  `4continuation.tex` (Section 4): concrete simplicial multivector
  field examples illustrating critical vs. regular multivectors, index pairs, and atomic
  rearrangements.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace Papers.arxiv_2203_05727

section TwoEdgeWitness

/-- Vertex `0` as a singleton subset of `Fin 3`. -/
def v₀ : Finset (Fin 3) := {0}
/-- Vertex `1` as a singleton subset of `Fin 3`. -/
def v₁ : Finset (Fin 3) := {1}
/-- Vertex `2` as a singleton subset of `Fin 3`. -/
def v₂ : Finset (Fin 3) := {2}
/-- Edge `{0, 1}` as a two-element subset of `Fin 3`. -/
def e₀₁ : Finset (Fin 3) := {0, 1}
/-- Edge `{1, 2}` as a two-element subset of `Fin 3`. -/
def e₁₂ : Finset (Fin 3) := {1, 2}

/-- The finite 1-dimensional simplicial complex $K$ on `Fin 3` consisting of the three vertices
$\{0\}, \{1\}, \{2\}$ and two edges $\{0, 1\}, \{1, 2\}$. -/
def twoEdgeComplex : AbstractSimplicialComplex (Fin 3) where
  faces := {v₀, v₁, v₂, e₀₁, e₁₂}
  isRelLowerSet_faces := by
    intro s hs
    simp only [v₀, v₁, v₂, e₀₁, e₁₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    refine ⟨?_, ?_⟩
    · rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro t hts ht
      simp only [v₀, v₁, v₂, e₀₁, e₁₂, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ((Finset.Nonempty.subset_singleton_iff ht).mp hts)
      · exact Or.inr (Or.inl ((Finset.Nonempty.subset_singleton_iff ht).mp hts))
      · exact Or.inr (Or.inr (Or.inl ((Finset.Nonempty.subset_singleton_iff ht).mp hts)))
      · have hsub : t ⊆ ({0, 1} : Finset (Fin 3)) := hts
        have hne : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ht
        have ht_cases : t = {0} ∨ t = {1} ∨ t = {0, 1} := by
          revert t
          decide
        rcases ht_cases with rfl | rfl | rfl <;> simp
      · have hsub : t ⊆ ({1, 2} : Finset (Fin 3)) := hts
        have hne : t ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ht
        have ht_cases : t = {1} ∨ t = {2} ∨ t = {1, 2} := by
          revert t
          decide
        rcases ht_cases with rfl | rfl | rfl <;> simp
  singleton_mem i := by
    fin_cases i <;> simp [v₀, v₁, v₂]

private lemma mem_twoEdgeComplex_iff (σ : Finset (Fin 3)) :
    σ ∈ twoEdgeComplex.faces ↔ σ = v₀ ∨ σ = v₁ ∨ σ = v₂ ∨ σ = e₀₁ ∨ σ = e₁₂ :=
  Iff.rfl

/-- The critical singleton multivector $\{v_0\}$ of $\mathcal{V}_0$. -/
def mv₀ : Set (Finset (Fin 3)) := {v₀}
/-- The regular gradient pair $\{v_1, e_{01}\}$ of $\mathcal{V}_0$. -/
def mv₁ : Set (Finset (Fin 3)) := {v₁, e₀₁}
/-- The regular gradient pair $\{v_2, e_{12}\}$ of $\mathcal{V}_0$. -/
def mv₂ : Set (Finset (Fin 3)) := {v₂, e₁₂}

private lemma isConvex_mv₁ : IsConvex twoEdgeComplex mv₁ := by
  refine ⟨?_, ?_⟩
  · rintro σ (rfl | rfl) <;> simp [mem_twoEdgeComplex_iff]
  · intro σ τ ρ hσ hτ hρ hσρ hρτ
    simp only [mv₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ hτ ⊢
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact Or.inl (Finset.Subset.antisymm hρτ hσρ)
    · rw [mem_twoEdgeComplex_iff] at hρ
      rcases hρ with rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hσρ; decide
      · exact Or.inl rfl
      · exfalso; revert hσρ; decide
      · exact Or.inr rfl
      · exfalso; revert hρτ; decide
    · have hsub : e₀₁ ⊆ v₁ := hσρ.trans hρτ
      exfalso; revert hsub; decide
    · exact Or.inr (Finset.Subset.antisymm hρτ hσρ)

private lemma isConvex_mv₂ : IsConvex twoEdgeComplex mv₂ := by
  refine ⟨?_, ?_⟩
  · rintro σ (rfl | rfl) <;> simp [mem_twoEdgeComplex_iff]
  · intro σ τ ρ hσ hτ hρ hσρ hρτ
    simp only [mv₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ hτ ⊢
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact Or.inl (Finset.Subset.antisymm hρτ hσρ)
    · rw [mem_twoEdgeComplex_iff] at hρ
      rcases hρ with rfl | rfl | rfl | rfl | rfl
      · exfalso; revert hσρ; decide
      · exfalso; revert hσρ; decide
      · exact Or.inl rfl
      · exfalso; revert hρτ; decide
      · exact Or.inr rfl
    · have hsub : e₁₂ ⊆ v₂ := hσρ.trans hρτ
      exfalso; revert hsub; decide
    · exact Or.inr (Finset.Subset.antisymm hρτ hσρ)

/-- The gradient-like multivector field $\mathcal{V}_0 = \{\{v_0\}, \{v_1, e_{01}\},
\{v_2, e_{12}\}\}$ on `twoEdgeComplex`. -/
def gradientMultivectorField : MultivectorField twoEdgeComplex where
  parts := {mv₀, mv₁, mv₂}
  nonempty_of_mem := by
    rintro V (rfl | rfl | rfl)
    · exact ⟨v₀, Set.mem_singleton v₀⟩
    · exact ⟨v₁, Or.inl rfl⟩
    · exact ⟨v₂, Or.inl rfl⟩
  convex_of_mem := by
    rintro V (rfl | rfl | rfl)
    · exact isConvex_singleton twoEdgeComplex (by simp [mem_twoEdgeComplex_iff])
    · exact isConvex_mv₁
    · exact isConvex_mv₂
  pairwiseDisjoint := by
    rintro U (rfl | rfl | rfl) W (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · simp only [Function.onFun, id, mv₀, mv₁, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ rfl (h | h) <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₀, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ rfl (h | h) <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₀, mv₁, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) h <;> revert h <;> decide
    · exact (hne rfl).elim
    · simp only [Function.onFun, id, mv₁, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) (h | h) <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₀, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) h <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₁, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) (h | h) <;> revert h <;> decide
    · exact (hne rfl).elim
  sUnion_eq := by
    ext σ
    simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, mv₀, mv₁, mv₂, mem_twoEdgeComplex_iff]
    tauto

/-- The atomic refinement $\mathcal{V}_1 = \{\{v_0\}, \{v_1\}, \{e_{01}\}, \{v_2, e_{12}\}\}$
obtained from `gradientMultivectorField` by splitting the regular multivector $\{v_1, e_{01}\}$
into two singletons. -/
def refinedMultivectorField : MultivectorField twoEdgeComplex where
  parts := {mv₀, {v₁}, {e₀₁}, mv₂}
  nonempty_of_mem := by
    rintro V (rfl | rfl | rfl | rfl)
    · exact ⟨v₀, Set.mem_singleton v₀⟩
    · exact ⟨v₁, Set.mem_singleton v₁⟩
    · exact ⟨e₀₁, Set.mem_singleton e₀₁⟩
    · exact ⟨v₂, Or.inl rfl⟩
  convex_of_mem := by
    rintro V (rfl | rfl | rfl | rfl)
    · exact isConvex_singleton twoEdgeComplex (by simp [mem_twoEdgeComplex_iff])
    · exact isConvex_singleton twoEdgeComplex (by simp [mem_twoEdgeComplex_iff])
    · exact isConvex_singleton twoEdgeComplex (by simp [mem_twoEdgeComplex_iff])
    · exact isConvex_mv₂
  pairwiseDisjoint := by
    rintro U (rfl | rfl | rfl | rfl) W (rfl | rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · simp only [Function.onFun, id, mv₀, Set.disjoint_left, Set.mem_singleton_iff]
      rintro _ rfl h; revert h; decide
    · simp only [Function.onFun, id, mv₀, Set.disjoint_left, Set.mem_singleton_iff]
      rintro _ rfl h; revert h; decide
    · simp only [Function.onFun, id, mv₀, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ rfl (h | h) <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₀, Set.disjoint_left, Set.mem_singleton_iff]
      rintro _ rfl h; revert h; decide
    · exact (hne rfl).elim
    · simp only [Function.onFun, id, Set.disjoint_left, Set.mem_singleton_iff]
      rintro _ rfl h; revert h; decide
    · simp only [Function.onFun, id, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ rfl (h | h) <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₀, Set.disjoint_left, Set.mem_singleton_iff]
      rintro _ rfl h; revert h; decide
    · simp only [Function.onFun, id, Set.disjoint_left, Set.mem_singleton_iff]
      rintro _ rfl h; revert h; decide
    · exact (hne rfl).elim
    · simp only [Function.onFun, id, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ rfl (h | h) <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₀, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) h <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) h <;> revert h <;> decide
    · simp only [Function.onFun, id, mv₂, Set.disjoint_left, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rintro _ (rfl | rfl) h <;> revert h <;> decide
    · exact (hne rfl).elim
  sUnion_eq := by
    ext σ
    simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, mv₀, mv₂, mem_twoEdgeComplex_iff]
    tauto

theorem isAtomicRefinement_gradient_refined :
    IsAtomicRefinement twoEdgeComplex gradientMultivectorField refinedMultivectorField := by
  refine ⟨?_, ?_, ?_⟩
  · rintro V' (rfl | rfl | rfl | rfl)
    · exact ⟨mv₀, Or.inl rfl, Set.Subset.refl _⟩
    · exact ⟨mv₁, Or.inr (Or.inl rfl), Set.singleton_subset_iff.mpr (Or.inl rfl)⟩
    · exact ⟨mv₁, Or.inr (Or.inl rfl), Set.singleton_subset_iff.mpr (Or.inr rfl)⟩
    · exact ⟨mv₂, Or.inr (Or.inr rfl), Set.Subset.refl _⟩
  · have hdiff : gradientMultivectorField.parts \ refinedMultivectorField.parts = {mv₁} := by
      ext V
      simp only [gradientMultivectorField, refinedMultivectorField, Set.mem_sdiff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · rfl
        · exact (hnot (Or.inr (Or.inr (Or.inr rfl)))).elim
      · rintro rfl
        refine ⟨Or.inr (Or.inl rfl), ?_⟩
        rintro (h | h | h | h)
        · have hv : v₀ ∈ mv₁ := h ▸ Set.mem_singleton v₀
          rcases hv with h1 | h1 <;> revert h1 <;> decide
        · have he : e₀₁ ∈ ({v₁} : Set (Finset (Fin 3))) := h ▸ Or.inr rfl
          revert he; decide
        · have hv : v₁ ∈ ({e₀₁} : Set (Finset (Fin 3))) := h ▸ Or.inl rfl
          revert hv; decide
        · have hv : v₂ ∈ mv₁ := h ▸ Or.inl rfl
          rcases hv with h1 | h1 <;> revert h1 <;> decide
    rw [hdiff, Set.ncard_singleton]
  · have hdiff :
        refinedMultivectorField.parts \ gradientMultivectorField.parts = {{v₁}, {e₀₁}} := by
      ext V
      simp only [gradientMultivectorField, refinedMultivectorField, Set.mem_sdiff,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hnot (Or.inr (Or.inr rfl))).elim
      · rintro (rfl | rfl)
        · refine ⟨Or.inr (Or.inl rfl), ?_⟩
          rintro (h | h | h)
          · have hv : v₀ ∈ ({v₁} : Set (Finset (Fin 3))) := h ▸ Set.mem_singleton v₀
            revert hv; decide
          · have he : e₀₁ ∈ ({v₁} : Set (Finset (Fin 3))) := h ▸ Or.inr rfl
            revert he; decide
          · have hv : v₂ ∈ ({v₁} : Set (Finset (Fin 3))) := h ▸ Or.inl rfl
            revert hv; decide
        · refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          rintro (h | h | h)
          · have hv : v₀ ∈ ({e₀₁} : Set (Finset (Fin 3))) := h ▸ Set.mem_singleton v₀
            revert hv; decide
          · have hv : v₁ ∈ ({e₀₁} : Set (Finset (Fin 3))) := h ▸ Or.inl rfl
            revert hv; decide
          · have hv : v₂ ∈ ({e₀₁} : Set (Finset (Fin 3))) := h ▸ Or.inl rfl
            revert hv; decide
    have hne : ({v₁} : Set (Finset (Fin 3))) ≠ {e₀₁} := by
      intro h
      have : v₁ ∈ ({e₀₁} : Set (Finset (Fin 3))) := h ▸ Set.mem_singleton v₁
      revert this; decide
    rw [hdiff, Set.ncard_pair hne]

theorem isAtomicCoarsening_refined_gradient :
    IsAtomicCoarsening twoEdgeComplex refinedMultivectorField gradientMultivectorField :=
  isAtomicRefinement_gradient_refined

private lemma closure_singleton_v₀ : closure twoEdgeComplex {v₀} = {v₀} := by
  ext τ
  simp only [mem_closure_iff, mem_twoEdgeComplex_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hτ, σ, rfl, hτσ⟩
    rcases hτ with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; revert hτσ; decide
    · exfalso; revert hτσ; decide
    · exfalso; revert hτσ; decide
    · exfalso; revert hτσ; decide
  · rintro rfl
    exact ⟨Or.inl rfl, v₀, rfl, Finset.Subset.refl _⟩

private lemma mouth_singleton_v₀ : mouth twoEdgeComplex {v₀} = ∅ := by
  rw [mouth_def, closure_singleton_v₀, Set.sdiff_self]

/-- Over any field $\mathbb{F}$, the 0-dimensional relative homology
$H_0(\mathrm{cl}(\{v_0\}), \mathrm{mo}(\{v_0\}); \mathbb{F})$ is nontrivial. -/
theorem nontrivial_conleyIndex_mv₀ (𝔽 : Type*) [Field 𝔽] :
    Nontrivial (RelativeHomology twoEdgeComplex
      (closure twoEdgeComplex {v₀}) (mouth twoEdgeComplex {v₀}) 𝔽
      (isClosedSet_closure twoEdgeComplex {v₀})
      ((isConvex_singleton twoEdgeComplex
        (show v₀ ∈ twoEdgeComplex.faces by simp [mem_twoEdgeComplex_iff])).isClosedSet_mouth)
      0) := by
  let P := closure twoEdgeComplex {v₀}
  let E := mouth twoEdgeComplex {v₀}
  let hP := isClosedSet_closure twoEdgeComplex {v₀}
  let hE := (isConvex_singleton twoEdgeComplex
    (show v₀ ∈ twoEdgeComplex.faces by simp [mem_twoEdgeComplex_iff])).isClosedSet_mouth
  let C := relativeChainComplex twoEdgeComplex P E 𝔽 hP hE
  have hempty1 : IsEmpty (RelativeCell twoEdgeComplex P E 1) := by
    refine ⟨fun d ↦ ?_⟩
    have hdP : d.1.1.1 ∈ P := d.2.1
    change d.1.1.1 ∈ closure twoEdgeComplex {v₀} at hdP
    rw [closure_singleton_v₀, Set.mem_singleton_iff] at hdP
    have hcard := d.1.2
    rw [hdP] at hcard
    revert hcard; decide
  have : Subsingleton (C.sc 0).X₁ := by
    change Subsingleton (RelativeChain twoEdgeComplex P E 𝔽 ((ComplexShape.down ℕ).prev 0))
    rw [ChainComplex.prev ℕ 0]
    infer_instance
  have hz1 : Limits.IsZero (C.sc 0).X₁ := ModuleCat.isZero_of_subsingleton (C.sc 0).X₁
  have hf0 : (C.sc 0).f = 0 := hz1.eq_of_src _ _
  have hg0 : (C.sc 0).g = 0 := C.shape 0 _ (by simp)
  let e : C.homology 0 ≅ C.X 0 :=
    (ShortComplex.HomologyData.ofHasKernel (C.sc 0) hf0).left.homologyIso ≪≫
      Limits.kernelIsoOfEq hg0 ≪≫ Limits.kernelZeroIsoSource
  let c₀ : RelativeCell twoEdgeComplex P E 0 :=
    ⟨AbstractSimplicialComplex.RealizationCell.vertex twoEdgeComplex 0,
      by change _ ∈ closure twoEdgeComplex {v₀}
         rw [closure_singleton_v₀, AbstractSimplicialComplex.RealizationCell.vertex_val]
         rfl,
      by change _ ∉ mouth twoEdgeComplex {v₀}
         rw [mouth_singleton_v₀]
         exact Set.notMem_empty _⟩
  have hne : (0 : RelativeChain twoEdgeComplex P E 𝔽 0) ≠ Finsupp.single c₀ 1 := by
    intro h
    have h0 := DFunLike.congr_fun h c₀
    simp at h0
  have hX0 : Nontrivial (C.X 0) := ⟨⟨0, Finsupp.single c₀ 1, hne⟩⟩
  exact e.toLinearEquiv.toEquiv.nontrivial

/-- Over any field $\mathbb{F}$, the singleton vertex multivector $V_0 = \{v_0\}$ is critical:
$H_0(\mathrm{cl}(V_0), \mathrm{mo}(V_0); \mathbb{F}) \neq 0$, so $S_0 = \{v_0\}$ is an isolated
invariant set with nontrivial $0$-dimensional Conley index. -/
theorem isCritical_mv₀ (𝔽 : Type*) [Field 𝔽] :
    IsCritical twoEdgeComplex 𝔽 (isConvex_singleton twoEdgeComplex
      (show v₀ ∈ twoEdgeComplex.faces by simp [mem_twoEdgeComplex_iff])) :=
  ⟨0, nontrivial_conleyIndex_mv₀ 𝔽⟩

/-- **Joint intended-domain non-vacuity witness**: on `twoEdgeComplex` over any field $\mathbb{F}$,
$S_0 = \{v_0\}$ is an isolated invariant set under `gradientMultivectorField` with nontrivial
$0$-dimensional Conley index (`Nontrivial (ConleyIndex ... 0)`), `trackingProtocolStep` tracks
$S_0$ across `refinedMultivectorField` via `.continuation .refinement`, and $S_0$ continues to
the tracked isolated invariant set under `refinedMultivectorField`. -/
theorem nonvacuity_tracking_witness (𝔽 : Type*) [Field 𝔽] :
    ∃ (S₀ S₁ : Set (Finset (Fin 3)))
      (hS₀ : IsIsolatedInvariantSet twoEdgeComplex 𝔽 gradientMultivectorField S₀),
      Nontrivial
        (ConleyIndex twoEdgeComplex 𝔽 (isIndexPair_closure_mouth twoEdgeComplex 𝔽 hS₀) 0) ∧
      trackingProtocolStep twoEdgeComplex 𝔽
          gradientMultivectorField refinedMultivectorField S₀ =
        .continuation .refinement S₁ ∧
      Continues twoEdgeComplex 𝔽 gradientMultivectorField S₀ refinedMultivectorField S₁ := by
  have hv₀K : v₀ ∈ twoEdgeComplex.faces := by simp [mem_twoEdgeComplex_iff]
  have hS₀_inv : IsInvariantSet twoEdgeComplex 𝔽 gradientMultivectorField {v₀} := by
    refine ⟨Set.singleton_subset_iff.mpr hv₀K, ?_⟩
    apply Set.Subset.antisymm (invPart_subset twoEdgeComplex 𝔽 gradientMultivectorField {v₀})
    rintro σ rfl
    refine ⟨Set.mem_singleton v₀, fun _ ↦ v₀, fun _ ↦ Set.mem_singleton v₀,
      ⟨⟨fun _ ↦ hv₀K,
        fun _ ↦ mem_mvMap_self twoEdgeComplex gradientMultivectorField hv₀K⟩,
       fun i _ hnc ↦ ?_⟩, 0, rfl⟩
    exfalso
    apply hnc
    convert isCritical_mv₀ 𝔽 using 2
    exact multivectorOf_eq_of_mem gradientMultivectorField (Or.inl rfl) (Set.mem_singleton v₀)
  have hS₀ : IsIsolatedInvariantSet twoEdgeComplex 𝔽 gradientMultivectorField {v₀} := by
    rw [hS₀_inv.isIsolatedInvariantSet_iff_isConvex_and_isVCompatible twoEdgeComplex 𝔽]
    refine ⟨isConvex_singleton twoEdgeComplex hv₀K,
      ⟨Set.singleton_subset_iff.mpr hv₀K, fun σ hσ ↦ ?_⟩⟩
    rw [Set.mem_singleton_iff] at hσ
    subst hσ
    have hmv : multivectorOf gradientMultivectorField v₀ = mv₀ :=
      multivectorOf_eq_of_mem gradientMultivectorField (Or.inl rfl) (Set.mem_singleton v₀)
    rw [hmv]
    rfl
  let S₁ := invPart twoEdgeComplex 𝔽 refinedMultivectorField {v₀}
  have hstep : trackingProtocolStep twoEdgeComplex 𝔽
      gradientMultivectorField refinedMultivectorField {v₀} = .continuation .refinement S₁ := by
    rw [trackingProtocolStep_def, dite_eq_left isAtomicRefinement_gradient_refined]
  refine ⟨{v₀}, S₁, hS₀, nontrivial_conleyIndex_mv₀ 𝔽, hstep, ?_⟩
  exact continues_of_trackingProtocolStep_continuation twoEdgeComplex 𝔽
    (Or.inl isAtomicRefinement_gradient_refined) hS₀ hstep

end TwoEdgeWitness

end Papers.arxiv_2203_05727
