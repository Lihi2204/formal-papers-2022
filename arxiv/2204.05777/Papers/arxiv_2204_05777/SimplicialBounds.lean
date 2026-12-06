module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bitsch and Alexandru Constantinescu,
   "The first Cotangent Cohomology Module for Matroids", arXiv:2204.05777 (v1),
   https://arxiv.org/abs/2204.05777. Original paper copyright (c) 2022 William Bitsch and
   Alexandru Constantinescu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2204_05777.CotangentCohomologyCorollaries

/-!
# Upper Bounds on the Dimension of `T^1` for Simplicial Complexes

Formalizes Section 3 of William Bitsch and Alexandru Constantinescu,
*The first Cotangent Cohomology Module for Matroids* (`arXiv:2204.05777v1`):

- `lemma_minimal_elements_nDel` & `lemma_minimal_elements_nDelRed`: Lemma 3.1 (i)–(ii),
  characterizing inclusion-minimal elements of `N_b(Δ)` and `Ñ_b(Δ)` in terms of `C \ b` for
  minimal nonfaces `C ∈ C_Δ`.
- `nDelRed_eq_empty_iff` & `minimal_elements_nDel_eq_of_nDelRed_eq_empty`: Proposition 3.2 (i)–(iii)
  (with the implicit nonemptiness hypothesis `B.Nonempty` made explicit in (iii)).
- `remark_3_3_counterexample`: Remark 3.3 counterexample showing (iii) does not imply (i), via the
  1-skeleton of the tetrahedron on `Fin 4` with `b = {0, 1}`.
- `minNonfacesContaining`, `minNonfacesContainingEquivMinimalNDel`, and
  `minNonfacesContainingToComponent_surjective`: Definition 3.4 and Lemma 3.5 (with `B.Nonempty`).
- `finrank_firstCotangentNeg_le_min_card`, `minNonfaces_link_inter_delete_eq_sdiff`,
  `facets_delete_sdiff_link_eq_sdiff_facets`, and `finrank_firstCotangentNeg_le_min_card_sdiff`:
  Proposition 3.6 and Corollary 3.7 upper bounds for `dim_K T^1_{-b}(Δ)` when `b ∈ Δ`.
- `finrank_firstCotangentNeg_of_notMem`, `eq_complexJoin_complexDelete_simplexBoundary_iff`, and
  `finrank_firstCotangentNeg_of_notMem_join`: Proposition 3.8 exact formula for `dim_K T^1_{-b}(Δ)`
  when `b ∉ Δ`, together with the explicit join characterization `Δ = (Δ \ b) * ∂b` for nonempty
  complexes.
-/

public section

namespace Papers.arxiv_2204_05777

open MvPolynomial

universe u

section MinimalElementsAndProp32

variable {ι : Type*} [DecidableEq ι]

/-- **Lemma 3.1 (i)**: Every inclusion-minimal element of `N_b(Δ)` has the form `C \ b` for some
minimal nonface `C ∈ C_Δ` meeting `b`. -/
theorem lemma_minimal_elements_nDel (Δ : LowerSet (Finset ι)) (B : Finset ι) :
    {X : Finset ι | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} ⊆
      {Y : Finset ι | ∃ C ∈ complexMinNonfaces Δ, (C ∩ B).Nonempty ∧ Y = C \ B} := by
  intro X hX
  rcases hX.prop with ⟨hXΔ, hXdisj, hXBnot⟩
  obtain ⟨C, hCsub, hCmin⟩ := exists_subset_mem_complexMinNonfaces hXBnot
  have hCB : (C ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hCX : C ⊆ X := by
      intro x hxC
      rcases Finset.mem_union.mp (hCsub hxC) with hxX | hxB
      · exact hxX
      · exact absurd (Finset.mem_inter.mpr ⟨hxC, hxB⟩)
          (hempty ▸ Finset.notMem_empty x)
    exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCX hXΔ)
  have hCsdiff_sub : C \ B ⊆ X := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact (Finset.mem_union.mp (hCsub hx.1)).resolve_right hx.2
  have hCsdiff_mem : C \ B ∈ nDel B Δ := by
    refine ⟨Δ.lower hCsdiff_sub hXΔ, Finset.sdiff_disjoint, fun hmem ↦ ?_⟩
    have hCsub' : C ⊆ (C \ B) ∪ B := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCsub' hmem)
  have heq : C \ B = X :=
    le_antisymm hCsdiff_sub (hX.le_of_le hCsdiff_mem hCsdiff_sub)
  exact ⟨C, hCmin, hCB, heq.symm⟩

/-- **Lemma 3.1 (ii)**: Every inclusion-minimal element of `Ñ_b(Δ)` has the form `C \ b` for some
minimal nonface `C ∈ C_Δ` meeting `b` but not containing `b`. -/
theorem lemma_minimal_elements_nDelRed (Δ : LowerSet (Finset ι)) (B : Finset ι) :
    {X : Finset ι | Minimal (fun Y ↦ Y ∈ nDelRed B Δ) X} ⊆
      {Y : Finset ι | ∃ C ∈ complexMinNonfaces Δ,
        (C ∩ B).Nonempty ∧ ¬ (B ⊆ C) ∧ Y = C \ B} := by
  intro X hX
  rcases hX.prop with ⟨⟨hXΔ, hXdisj, hXBnot⟩, B', hB'sub, hXB'not⟩
  obtain ⟨C, hCsub, hCmin⟩ := exists_subset_mem_complexMinNonfaces hXB'not
  have hBnotC : ¬ (B ⊆ C) := by
    intro hBC
    obtain ⟨v, hvB, hvB'⟩ := Finset.exists_of_ssubset hB'sub
    rcases Finset.mem_union.mp (hCsub (hBC hvB)) with hvX | hvB''
    · exact Finset.disjoint_left.mp hXdisj hvX hvB
    · exact hvB' hvB''
  have hCB : (C ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hCX : C ⊆ X := by
      intro x hxC
      rcases Finset.mem_union.mp (hCsub hxC) with hxX | hxB'
      · exact hxX
      · exact absurd (Finset.mem_inter.mpr ⟨hxC, hB'sub.subset hxB'⟩)
          (hempty ▸ Finset.notMem_empty x)
    exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCX hXΔ)
  have hCsdiff_sub : C \ B ⊆ X := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    exact (Finset.mem_union.mp (hCsub hx.1)).resolve_right fun hxB' ↦ hx.2 (hB'sub.subset hxB')
  have hCsdiff_mem : C \ B ∈ nDelRed B Δ := by
    refine ⟨⟨Δ.lower hCsdiff_sub hXΔ, Finset.sdiff_disjoint, fun hmem ↦ ?_⟩,
      B', hB'sub, fun hmem ↦ ?_⟩
    · have hCsub' : C ⊆ (C \ B) ∪ B := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCsub' hmem)
    · have hCsub' : C ⊆ (C \ B) ∪ B' := by
        intro x hx
        by_cases hxB : x ∈ B
        · exact Finset.mem_union_right _
            ((Finset.mem_union.mp (hCsub hx)).resolve_left fun hxX ↦
              Finset.disjoint_left.mp hXdisj hxX hxB)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
      exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCsub' hmem)
  have heq : C \ B = X :=
    le_antisymm hCsdiff_sub (hX.le_of_le hCsdiff_mem hCsdiff_sub)
  exact ⟨C, hCmin, hCB, hBnotC, heq.symm⟩

/-- **Proposition 3.2 (i) ⇔ (ii)**: `Ñ_b(Δ) = ∅` iff every minimal nonface `C ∈ C_Δ` either
contains `b` or is disjoint from `b`. -/
theorem nDelRed_eq_empty_iff (Δ : LowerSet (Finset ι)) (B : Finset ι) :
    nDelRed B Δ = ∅ ↔ ∀ C ∈ complexMinNonfaces Δ, B ⊆ C ∨ Disjoint B C := by
  refine ⟨fun hempty C hCmin ↦ ?_, fun hcond ↦ ?_⟩
  · by_cases hBC : B ⊆ C
    · exact Or.inl hBC
    · right
      rw [Finset.disjoint_left]
      intro v hvB hvC
      obtain ⟨w, hwB, hwC⟩ := Finset.not_subset.mp hBC
      have hCsdiff_mem : C \ B ∈ nDelRed B Δ := by
        refine ⟨⟨?_, Finset.sdiff_disjoint, fun hmem ↦ ?_⟩, B.erase w, Finset.erase_ssubset hwB,
          fun hmem ↦ ?_⟩
        · by_contra hnotΔ
          obtain ⟨C', hC'sub, hC'min⟩ := exists_subset_mem_complexMinNonfaces hnotΔ
          have hC'eq : C' = C := by
            by_contra hne
            exact (mem_complexMinNonfaces_iff.mp hC'min).1
              ((mem_complexMinNonfaces_iff.mp hCmin).2
                (ssubset_of_subset_of_ne (hC'sub.trans Finset.sdiff_subset) hne))
          have hvnot : v ∉ C' := fun hvC' ↦ (Finset.mem_sdiff.mp (hC'sub hvC')).2 hvB
          exact hvnot (hC'eq ▸ hvC)
        · have hCsub' : C ⊆ (C \ B) ∪ B := by
            intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCsub' hmem)
        · have hCsub' : C ⊆ (C \ B) ∪ (B.erase w) := by
            intro x hx
            by_cases hxB : x ∈ B
            · exact Finset.mem_union_right _
                (Finset.mem_erase.mpr ⟨fun hxw ↦ hwC (hxw ▸ hx), hxB⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
          exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCsub' hmem)
      rw [hempty] at hCsdiff_mem
      exact hCsdiff_mem
  · rw [Set.eq_empty_iff_forall_notMem]
    intro X hX
    have hXfin : {Y : Finset ι | Y ⊆ X ∧ Y ∈ nDelRed B Δ}.Finite :=
      (Finset.finite_toSet X.powerset).subset fun Y hY ↦ Finset.mem_powerset.mpr hY.1
    obtain ⟨Y, hYmem, hYmin⟩ := hXfin.exists_minimal ⟨X, Finset.Subset.rfl, hX⟩
    have hY_minimal : Minimal (fun Z ↦ Z ∈ nDelRed B Δ) Y :=
      ⟨hYmem.2, fun Z hZ hZY ↦ hYmin ⟨hZY.trans hYmem.1, hZ⟩ hZY⟩
    obtain ⟨C, hCmin, hCB, hBnotC, _⟩ := lemma_minimal_elements_nDelRed Δ B hY_minimal
    rcases hcond C hCmin with hBC | hdisj
    · exact hBnotC hBC
    · obtain ⟨v, hv⟩ := hCB
      exact Finset.disjoint_right.mp hdisj
        (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

/-- **Proposition 3.2 (i) ⇒ (iii) (repaired with `B.Nonempty`)**: when `B ≠ ∅` and `Ñ_b(Δ) = ∅`,
the inclusion-minimal elements of `N_b(Δ)` are `{C \ b : C ∈ C_Δ, b ⊆ C}`.
(In `arXiv:2204.05777v1` Proposition 3.2 (iii), `b ≠ ∅` was omitted; for `b = ∅`,
`min_⊆ N_∅(Δ) = ∅` whereas `{C \ ∅ : C ∈ C_Δ, ∅ ⊆ C} = C_Δ`.) -/
theorem minimal_elements_nDel_eq_of_nDelRed_eq_empty {Δ : LowerSet (Finset ι)} {B : Finset ι}
    (hB : B.Nonempty) (hempty : nDelRed B Δ = ∅) :
    {X : Finset ι | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} =
      {Y : Finset ι | ∃ C ∈ complexMinNonfaces Δ, B ⊆ C ∧ Y = C \ B} := by
  have hcond := (nDelRed_eq_empty_iff Δ B).mp hempty
  ext X
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · obtain ⟨C, hCmin, hCB, rfl⟩ := lemma_minimal_elements_nDel Δ B hmin
    rcases hcond C hCmin with hBC | hdisj
    · exact ⟨C, hCmin, hBC, rfl⟩
    · obtain ⟨v, hv⟩ := hCB
      exact absurd (Finset.mem_inter.mp hv).2
        (Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hv).1)
  · rintro ⟨C, hCmin, hBC, rfl⟩
    refine ⟨⟨?_, Finset.sdiff_disjoint, fun hmem ↦ ?_⟩, fun Y hYnDel hYsub ↦ ?_⟩
    · by_contra hnotΔ
      obtain ⟨C', hC'sub, hC'min⟩ := exists_subset_mem_complexMinNonfaces hnotΔ
      have hC'eq : C' = C := by
        by_contra hne
        exact (mem_complexMinNonfaces_iff.mp hC'min).1
          ((mem_complexMinNonfaces_iff.mp hCmin).2
            (ssubset_of_subset_of_ne (hC'sub.trans Finset.sdiff_subset) hne))
      obtain ⟨v, hvB⟩ := hB
      have hvnot : v ∉ C' := fun hvC' ↦ (Finset.mem_sdiff.mp (hC'sub hvC')).2 hvB
      exact hvnot (hC'eq ▸ hBC hvB)
    · have hCsub' : C ⊆ (C \ B) ∪ B := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCsub' hmem)
    · by_contra hnot_sub
      have hYB_sub : Y ∪ B ⊆ C :=
        Finset.union_subset (hYsub.trans Finset.sdiff_subset) hBC
      have hYB_ne : Y ∪ B ≠ C := by
        intro heq
        apply hnot_sub
        intro x hx
        rw [Finset.mem_sdiff] at hx
        have hxYB : x ∈ Y ∪ B := heq ▸ hx.1
        exact (Finset.mem_union.mp hxYB).resolve_right hx.2
      exact hYnDel.2.2 ((mem_complexMinNonfaces_iff.mp hCmin).2
        (ssubset_of_subset_of_ne hYB_sub hYB_ne))

/-- **Remark 3.3**: The converse `(iii) ⇒ (i)` in Proposition 3.2 fails in general: for the
1-skeleton `Δ` of the tetrahedron on `Fin 4` and `b = {0, 1}`, `Ñ_b(Δ) ≠ ∅` (it contains `{2, 3}`),
yet `min_⊆ N_b(Δ) = {C \ b : C ∈ C_Δ, b ⊆ C}`. -/
theorem remark_3_3_counterexample :
    let Δ : LowerSet (Finset (Fin 4)) := uniformComplex (Fin 4) 2
    let B : Finset (Fin 4) := {0, 1}
    nDelRed B Δ ≠ ∅ ∧
      {X : Finset (Fin 4) | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} =
        {Y : Finset (Fin 4) | ∃ C ∈ complexMinNonfaces Δ, B ⊆ C ∧ Y = C \ B} := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hempty
    have h23 : ({2, 3} : Finset (Fin 4)) ∈
        nDelRed {0, 1} (uniformComplex (Fin 4) 2) := by
      simp only [mem_nDelRed_iff, mem_nDel_iff, mem_uniformComplex_iff]
      decide
    rw [hempty] at h23
    exact h23
  · ext X
    simp only [Set.mem_ofPred_eq, Minimal, mem_nDel_iff, mem_uniformComplex_iff,
      mem_complexMinNonfaces_iff]
    revert X
    decide

end MinimalElementsAndProp32

section Definition34

variable {ι : Type*}

/-- **Definition 3.4**: `C_Δ(b) = {C ∈ C_Δ | b ⊆ C}`, the set of minimal nonfaces of `Δ`
containing `b`. -/
@[expose, nolint defsWithUnderscore]
def minNonfacesContaining (Δ : LowerSet (Finset ι)) (B : Finset ι) : Set (Finset ι) :=
  {C ∈ complexMinNonfaces Δ | B ⊆ C}

@[simp, grind =] lemma mem_minNonfacesContaining_iff {Δ : LowerSet (Finset ι)}
    {B C : Finset ι} :
    C ∈ minNonfacesContaining Δ B ↔ C ∈ complexMinNonfaces Δ ∧ B ⊆ C := Iff.rfl

end Definition34

section Lemma35AndUpperBounds

variable {ι : Type*} [DecidableEq ι]

/-- **Lemma 3.5 (Part 1, repaired with `B.Nonempty`)**: If `B ≠ ∅` and every minimal nonface `C`
of `Δ` satisfies `B ⊆ C` or `Disjoint B C`, then `C ↦ C \ B` is a bijection from `C_Δ(B)` onto
the inclusion-minimal elements of `N_B(Δ)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def minNonfacesContainingEquivMinimalNDel
    {Δ : LowerSet (Finset ι)} {B : Finset ι}
    (hB : B.Nonempty) (hcond : ∀ C ∈ complexMinNonfaces Δ, B ⊆ C ∨ Disjoint B C) :
    minNonfacesContaining Δ B ≃ {X : Finset ι | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} :=
  have hempty : nDelRed B Δ = ∅ := (nDelRed_eq_empty_iff Δ B).mpr hcond
  have hmin_eq := minimal_elements_nDel_eq_of_nDelRed_eq_empty hB hempty
  Equiv.ofBijective
    (fun C ↦ ⟨C.1 \ B, by rw [hmin_eq]; exact ⟨C.1, C.2.1, C.2.2, rfl⟩⟩)
    ⟨fun C₁ C₂ h ↦ Subtype.ext (by
        have hdiff : C₁.1 \ B = C₂.1 \ B := congrArg Subtype.val h
        calc C₁.1 = (C₁.1 \ B) ∪ B := (Finset.sdiff_union_of_subset C₁.2.2).symm
          _ = (C₂.1 \ B) ∪ B := by rw [hdiff]
          _ = C₂.1 := Finset.sdiff_union_of_subset C₂.2.2),
      fun X ↦ by
        have hX : X.1 ∈ {Y : Finset ι | ∃ C ∈ complexMinNonfaces Δ, B ⊆ C ∧ Y = C \ B} :=
          hmin_eq ▸ X.2
        obtain ⟨C, hCmin, hBC, hXeq⟩ := hX
        exact ⟨⟨C, hCmin, hBC⟩, Subtype.ext hXeq.symm⟩⟩

/-- **Lemma 3.5 (Part 2, repaired with `B.Nonempty`)**: Under the hypotheses of Lemma 3.5, the
map `C ↦ [C \ B]` from `C_Δ(B)` to the connected components of `subsetGraph (nDel B Δ)` (which
coincides with `G^{∅, B}_Δ` since `Ñ_B(Δ) = ∅`) is surjective. -/
theorem minNonfacesContainingToComponent_surjective [Finite ι]
    {Δ : LowerSet (Finset ι)} {B : Finset ι}
    (hB : B.Nonempty) (hcond : ∀ C ∈ complexMinNonfaces Δ, B ⊆ C ∨ Disjoint B C) :
    Function.Surjective (fun C : minNonfacesContaining Δ B ↦
      (subsetGraph (nDel B Δ)).connectedComponentMk
        ⟨C.1 \ B, ((minNonfacesContainingEquivMinimalNDel hB hcond C).2).prop⟩) := by
  intro c
  obtain ⟨X₀, hX₀⟩ := c.nonempty_supp
  obtain ⟨Y₀, hY₀_supp, hY₀_min⟩ := (Set.toFinite c.supp).exists_minimal ⟨X₀, hX₀⟩
  have hY₀_minimal : Minimal (fun Y ↦ Y ∈ nDel B Δ) Y₀.1 := by
    refine ⟨Y₀.2, fun Z hZnDel hZY ↦ ?_⟩
    have hZ_supp : (⟨Z, hZnDel⟩ : nDel B Δ) ∈ c.supp :=
      (connectedComponentMk_subsetGraph_eq_of_subset hZY).trans hY₀_supp
    exact hY₀_min hZ_supp hZY
  obtain ⟨C, hC_eq⟩ := (minNonfacesContainingEquivMinimalNDel hB hcond).surjective
    ⟨Y₀.1, hY₀_minimal⟩
  refine ⟨C, ?_⟩
  dsimp only
  have hval_coe : C.1 \ B = Y₀.1 := congrArg Subtype.val hC_eq
  have hval : (⟨C.1 \ B, ((minNonfacesContainingEquivMinimalNDel hB hcond C).2).prop⟩ :
      nDel B Δ) = Y₀ :=
    Subtype.ext hval_coe
  rw [hval]
  exact hY₀_supp

/-- Characterization of inclusion-minimal elements of `N_B(Δ)` when `B ∈ Δ` (Prop. 3.6 proof). -/
lemma mem_minimal_nDel_iff_of_mem {Δ : LowerSet (Finset ι)} {B : Finset ι}
    (X : Finset ι) :
    Minimal (fun Y ↦ Y ∈ nDel B Δ) X ↔
      X ∈ complexMinNonfaces (complexLink Δ B) ∩ (complexDelete Δ B : Set (Finset ι)) := by
  have hiff : ∀ Y : Finset ι, Y ∈ nDel B Δ ↔
      Y ∈ complexDelete Δ B ∧ Y ∉ complexLink Δ B := by
    intro Y
    rw [mem_nDel_iff, mem_complexDelete_iff, mem_complexLink_iff]
    refine ⟨fun ⟨hYΔ, hdisj, hYB⟩ ↦ ⟨⟨hYΔ, hdisj⟩, fun ⟨_, hYB'⟩ ↦ hYB hYB'⟩,
      fun ⟨⟨hYΔ, hdisj⟩, hnot⟩ ↦ ⟨hYΔ, hdisj, fun hYB ↦ hnot ⟨hdisj, hYB⟩⟩⟩
  rw [Minimal, Set.mem_inter_iff, mem_complexMinNonfaces_iff, SetLike.mem_coe, hiff X]
  refine ⟨fun ⟨⟨hXdel, hXnot⟩, hmin⟩ ↦ ⟨⟨hXnot, fun D hDX ↦ ?_⟩, hXdel⟩,
    fun ⟨⟨hXnot, hXmin⟩, hXdel⟩ ↦ ⟨⟨hXdel, hXnot⟩, fun Y hY hYX ↦ ?_⟩⟩
  · by_contra hDnot
    have hDdel : D ∈ complexDelete Δ B := (complexDelete Δ B).lower hDX.subset hXdel
    have hXD : X ⊆ D := hmin ((hiff D).mpr ⟨hDdel, hDnot⟩) hDX.subset
    exact hDX.not_subset hXD
  · rw [hiff Y] at hY
    by_contra hnot_sub
    have hYX_ne : Y ≠ X := fun h ↦ hnot_sub (h ▸ Finset.Subset.rfl)
    exact hY.2 (hXmin (ssubset_of_subset_of_ne hYX hYX_ne))

/-- Characterization of inclusion-maximal elements of `N_B(Δ)` when `B ∈ Δ` (Prop. 3.6 proof). -/
lemma mem_maximal_nDel_iff_of_mem {Δ : LowerSet (Finset ι)} {B : Finset ι}
    (Y : Finset ι) :
    Maximal (fun Z ↦ Z ∈ nDel B Δ) Y ↔
      Y ∈ complexFacets (complexDelete Δ B) \ (complexLink Δ B : Set (Finset ι)) := by
  have hiff : ∀ Z : Finset ι, Z ∈ nDel B Δ ↔
      Z ∈ complexDelete Δ B ∧ Z ∉ complexLink Δ B := by
    intro Z
    rw [mem_nDel_iff, mem_complexDelete_iff, mem_complexLink_iff]
    refine ⟨fun ⟨hZΔ, hdisj, hZB⟩ ↦ ⟨⟨hZΔ, hdisj⟩, fun ⟨_, hZB'⟩ ↦ hZB hZB'⟩,
      fun ⟨⟨hZΔ, hdisj⟩, hnot⟩ ↦ ⟨hZΔ, hdisj, fun hZB ↦ hnot ⟨hdisj, hZB⟩⟩⟩
  rw [Maximal, Set.mem_sdiff, SetLike.mem_coe, mem_complexFacets_iff, hiff Y]
  refine ⟨fun ⟨⟨hYdel, hYnot⟩, hmax⟩ ↦ ⟨⟨hYdel, fun Z hZdel hYZ ↦ ?_⟩, hYnot⟩,
    fun ⟨⟨hYdel, hYmax⟩, hYnot⟩ ↦ ⟨⟨hYdel, hYnot⟩, fun Z hZ hYZ ↦ ?_⟩⟩
  · have hZnot : Z ∉ complexLink Δ B := fun hZlink ↦
      hYnot ((complexLink Δ B).lower hYZ hZlink)
    exact le_antisymm hYZ (hmax ((hiff Z).mpr ⟨hZdel, hZnot⟩) hYZ)
  · rw [hiff Z] at hZ
    exact (hYmax hZ.1 hYZ).ge

/-- **Corollary 3.7 (Set Identity 1)**: For any simplicial complex `Δ` and `B`,
`C_{link_Δ B} ∩ (Δ \ B) = C_{link_Δ B} \ C_{Δ \ B}`. -/
theorem minNonfaces_link_inter_delete_eq_sdiff (Δ : LowerSet (Finset ι)) (B : Finset ι) :
    complexMinNonfaces (complexLink Δ B) ∩ (complexDelete Δ B : Set (Finset ι)) =
      complexMinNonfaces (complexLink Δ B) \ complexMinNonfaces (complexDelete Δ B) := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, mem_complexMinNonfaces_iff]
  refine ⟨fun ⟨hlink, hdel⟩ ↦ ⟨hlink, fun hmin ↦ hmin.1 hdel⟩,
    fun ⟨⟨hnot_link, hmin_link⟩, hnot_del⟩ ↦ ⟨⟨hnot_link, hmin_link⟩, ?_⟩⟩
  by_contra hX_not_del
  have hXfin : {Y : Finset ι | Y ⊆ X ∧ Y ∉ complexDelete Δ B}.Finite :=
    (Finset.finite_toSet X.powerset).subset fun Y hY ↦ Finset.mem_powerset.mpr hY.1
  obtain ⟨Y, ⟨hYX, hYnot_del⟩, hYmin⟩ :=
    hXfin.exists_minimal ⟨X, Finset.Subset.rfl, hX_not_del⟩
  have hYnot_link : Y ∉ complexLink Δ B := fun hYlink ↦
    hYnot_del ((complexLink_subset_complexDelete Δ B) hYlink)
  have hXY : X ⊆ Y := by
    by_contra hnot_sub
    have hYX_ne : Y ≠ X := fun h ↦ hnot_sub (h ▸ Finset.Subset.rfl)
    exact hYnot_link (hmin_link (ssubset_of_subset_of_ne hYX hYX_ne))
  have hXeqY : X = Y := le_antisymm hXY hYX
  apply hnot_del
  rw [hXeqY]
  refine ⟨hYnot_del, fun D hDY ↦ ?_⟩
  by_contra hD_not_del
  have hYD : Y ⊆ D := hYmin ⟨hDY.subset.trans hYX, hD_not_del⟩ hDY.subset
  exact hDY.not_subset hYD

/-- **Corollary 3.7 (Set Identity 2)**: For any simplicial complex `Δ` and `B`,
`B_{Δ \ B} \ link_Δ B = B_{Δ \ B} \ B_{link_Δ B}`. -/
theorem facets_delete_sdiff_link_eq_sdiff_facets (Δ : LowerSet (Finset ι)) (B : Finset ι) :
    complexFacets (complexDelete Δ B) \ (complexLink Δ B : Set (Finset ι)) =
      complexFacets (complexDelete Δ B) \ complexFacets (complexLink Δ B) := by
  ext Y
  simp only [Set.mem_sdiff, SetLike.mem_coe, mem_complexFacets_iff]
  refine ⟨fun ⟨hfac, hnot⟩ ↦ ⟨hfac, fun hfac_link ↦ hnot hfac_link.1⟩,
    fun ⟨⟨hYdel, hYmax⟩, hnot_fac⟩ ↦ ⟨⟨hYdel, hYmax⟩, fun hYlink ↦ ?_⟩⟩
  apply hnot_fac
  refine ⟨hYlink, fun Z hZlink hYZ ↦ ?_⟩
  exact hYmax ((complexLink_subset_complexDelete Δ B) hZlink) hYZ

end Lemma35AndUpperBounds

section Proposition36AndCorollary37

variable {ι K : Type u} [Field K] [Finite ι] [DecidableEq ι]

/-- **Proposition 3.6**: For every simplicial complex `Δ` and every face `B ∈ Δ`,
`dim_K T^1_{-B}(Δ)` is bounded above by the minimum of `#(C_{link_Δ B} ∩ (Δ \ B))` and
`#(B_{Δ \ B} \ link_Δ B)` (and by `min (...) (...) - 1` when `#B = 1`). -/
theorem finrank_firstCotangentNeg_le_min_card
    {Δ : LowerSet (Finset ι)} {B : Finset ι} (_hBΔ : B ∈ Δ) :
    Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B))) ≤
      (if B.card = 1 then
        min (Nat.card ↑(complexMinNonfaces (complexLink Δ B) ∩
              (complexDelete Δ B : Set (Finset ι))))
            (Nat.card ↑(complexFacets (complexDelete Δ B) \
              (complexLink Δ B : Set (Finset ι)))) - 1
      else
        min (Nat.card ↑(complexMinNonfaces (complexLink Δ B) ∩
              (complexDelete Δ B : Set (Finset ι))))
            (Nat.card ↑(complexFacets (complexDelete Δ B) \
              (complexLink Δ B : Set (Finset ι))))) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (indicatorFinsupp (∅ : Finset ι)).support := by
      simp
    have hsub := subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj0
      (fun h ↦ h.1 (by simp))
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  let _ := Fintype.ofFinite ι
  have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (indicatorFinsupp B).support := by simp
  have hb_ne : indicatorFinsupp B ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff, support_indicatorFinsupp]; exact hB
  have hb01 : ∀ i, indicatorFinsupp B i ≤ 1 := fun i ↦ by
    rw [indicatorFinsupp_apply]; split_ifs <;> omega
  have hdim := finrank_gradedFirstCotangent_eq_card_components K Δ hdisj0 hb_ne hb01
  rw [Finsupp.support_zero, support_indicatorFinsupp, complexLink_empty] at hdim
  let MinSet := {X : Finset ι | Minimal (fun Y ↦ Y ∈ nDel B Δ) X}
  let MaxSet := {Y : Finset ι | Maximal (fun Z ↦ Z ∈ nDel B Δ) Y}
  have hMin_eq : MinSet = complexMinNonfaces (complexLink Δ B) ∩
      (complexDelete Δ B : Set (Finset ι)) := by
    ext X; exact mem_minimal_nDel_iff_of_mem X
  have hMax_eq : MaxSet = complexFacets (complexDelete Δ B) \
      (complexLink Δ B : Set (Finset ι)) := by
    ext Y; exact mem_maximal_nDel_iff_of_mem Y
  have hsurj_min : Function.Surjective (fun X : MinSet ↦
      (subsetGraph (nDel B Δ)).connectedComponentMk ⟨X.1, X.2.prop⟩) := by
    intro c
    obtain ⟨X₀, hX₀⟩ := c.nonempty_supp
    obtain ⟨Y₀, hY₀_supp, hY₀_min⟩ := (Set.toFinite c.supp).exists_minimal ⟨X₀, hX₀⟩
    refine ⟨⟨Y₀.1, ⟨Y₀.2, fun Z hZnDel hZY ↦ ?_⟩⟩, hY₀_supp⟩
    have hZ_supp : (⟨Z, hZnDel⟩ : nDel B Δ) ∈ c.supp :=
      (connectedComponentMk_subsetGraph_eq_of_subset hZY).trans hY₀_supp
    exact hY₀_min hZ_supp hZY
  have hsurj_max : Function.Surjective (fun Y : MaxSet ↦
      (subsetGraph (nDel B Δ)).connectedComponentMk ⟨Y.1, Y.2.prop⟩) := by
    intro c
    obtain ⟨X₀, hX₀⟩ := c.nonempty_supp
    obtain ⟨Y₀, hY₀_supp, hY₀_max⟩ := (Set.toFinite c.supp).exists_maximal ⟨X₀, hX₀⟩
    refine ⟨⟨Y₀.1, ⟨Y₀.2, fun Z hZnDel hYZ ↦ ?_⟩⟩, hY₀_supp⟩
    have hZ_supp : (⟨Z, hZnDel⟩ : nDel B Δ) ∈ c.supp :=
      (connectedComponentMk_subsetGraph_eq_of_subset hYZ).symm.trans hY₀_supp
    exact hY₀_max hZ_supp hYZ
  let _ := Fintype.ofFinite (subsetGraph (nDel B Δ)).ConnectedComponent
  let _ := Fintype.ofFinite MinSet
  let _ := Fintype.ofFinite MaxSet
  obtain ⟨g_min, hg_min⟩ := hsurj_min.hasRightInverse
  obtain ⟨g_max, hg_max⟩ := hsurj_max.hasRightInverse
  have hle_min : Nat.card (subsetGraph (nDel B Δ)).ConnectedComponent ≤ Nat.card MinSet := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective g_min hg_min.injective
  have hle_max : Nat.card (subsetGraph (nDel B Δ)).ConnectedComponent ≤ Nat.card MaxSet := by
    simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective g_max hg_max.injective
  have hle_both : Nat.card (subsetGraph (nDel B Δ)).ConnectedComponent ≤
      min (Nat.card MinSet) (Nat.card MaxSet) := le_min hle_min hle_max
  rw [← hMin_eq, ← hMax_eq, hdim]
  by_cases hB1 : B.card = 1
  · have hnotgt : ¬ (1 < B.card) := by omega
    rw [ite_eq_right hnotgt, ite_eq_left hB1]
    exact Nat.sub_le_sub_right hle_both 1
  · have hgt : 1 < B.card := by
      have hpos : 0 < B.card := Finset.card_pos.mpr hB
      omega
    rw [ite_eq_left hgt, ite_eq_right hB1]
    have hsub_le : Nat.card {c : (subsetGraph (nDel B Δ)).ConnectedComponent //
        ∀ F ∈ c.supp, F.1 ∉ nDelRed B Δ} ≤
        Nat.card (subsetGraph (nDel B Δ)).ConnectedComponent :=
      Finite.card_subtype_le _
    exact hsub_le.trans hle_both

/-- **Corollary 3.7**: For every simplicial complex `Δ` and every face `B ∈ Δ`,
`dim_K T^1_{-B}(Δ)` is bounded above by the minimum of `#(C_{link_Δ B} \ C_{Δ \ B})` and
`#(B_{Δ \ B} \ B_{link_Δ B})` (and by `min (...) (...) - 1` when `#B = 1`). -/
theorem finrank_firstCotangentNeg_le_min_card_sdiff
    {Δ : LowerSet (Finset ι)} {B : Finset ι} (_hBΔ : B ∈ Δ) :
    Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B))) ≤
      (if B.card = 1 then
        min (Nat.card ↑(complexMinNonfaces (complexLink Δ B) \
              complexMinNonfaces (complexDelete Δ B)))
            (Nat.card ↑(complexFacets (complexDelete Δ B) \
              complexFacets (complexLink Δ B))) - 1
      else
        min (Nat.card ↑(complexMinNonfaces (complexLink Δ B) \
              complexMinNonfaces (complexDelete Δ B)))
            (Nat.card ↑(complexFacets (complexDelete Δ B) \
              complexFacets (complexLink Δ B)))) := by
  rw [← minNonfaces_link_inter_delete_eq_sdiff, ← facets_delete_sdiff_link_eq_sdiff_facets]
  exact finrank_firstCotangentNeg_le_min_card _hBΔ

end Proposition36AndCorollary37

section Proposition38

/-- **Proposition 3.8**: If `B ∉ Δ` is a nonface of `Δ`, then `dim_K T^1_{-B}(Δ)` equals `1` if
`#B > 1` and `B` is a minimal nonface disjoint from every other minimal nonface of `Δ`
(equivalently, `Δ = (Δ \ B) * ∂B` when `Δ ≠ ⊥`), and `0` otherwise. -/
theorem finrank_firstCotangentNeg_of_notMem {ι K : Type u} [Field K] [Finite ι]
    {Δ : LowerSet (Finset ι)} {B : Finset ι} (hBnot : B ∉ Δ)
    [Decidable (1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
      ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C)] :
    Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B))) =
      if 1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
          ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C then
        1
      else
        0 := by
  classical
  let _ := Fintype.ofFinite ι
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · have hsub_ring : Subsingleton (StanleyReisnerRing K Δ.toSetLowerSet) := by
      refine ⟨fun x y ↦ ?_⟩
      apply (stanleyReisnerLinearEquiv K Δ.toSetLowerSet).injective
      ext n
      have hx := (mem_faceSupportedSubmodule_iff K).mp
        (stanleyReisnerLinearEquiv K Δ.toSetLowerSet x).2
      have hy := (mem_faceSupportedSubmodule_iff K).mp
        (stanleyReisnerLinearEquiv K Δ.toSetLowerSet y).2
      have hxn : (n.support : Set ι) ∉ (Δ.toSetLowerSet : Set (Set ι)) := fun h ↦
        hBnot (Δ.lower (Finset.empty_subset n.support) (LowerSet.mem_toSetLowerSet_coe.mp h))
      have hx0 : n ∉ (stanleyReisnerLinearEquiv K Δ.toSetLowerSet x).1.support :=
        fun h ↦ hxn (hx n h)
      have hy0 : n ∉ (stanleyReisnerLinearEquiv K Δ.toSetLowerSet y).1.support :=
        fun h ↦ hxn (hy n h)
      rw [MvPolynomial.notMem_support_iff] at hx0 hy0
      exact hx0.trans hy0.symm
    have hsub_hom :
        Subsingleton (gradedIdealHomSubmodule K Δ (degVec 0 (indicatorFinsupp ∅))) :=
      ⟨fun φ₁ φ₂ ↦ Subtype.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
    have hsub_t1 :
        Subsingleton (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp ∅))) :=
      ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun φ₁ φ₂ ↦
        congrArg Submodule.Quotient.mk (Subsingleton.elim φ₁ φ₂)⟩
    rw [Module.finrank_zero_of_subsingleton]
    simp
  have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (indicatorFinsupp B).support := by simp
  have hb_ne : indicatorFinsupp B ≠ 0 := by
    rw [← Finsupp.support_nonempty_iff, support_indicatorFinsupp]; exact hB_ne
  have hb01 : ∀ i, indicatorFinsupp B i ≤ 1 := fun i ↦ by
    rw [indicatorFinsupp_apply]; split_ifs <;> omega
  have hdim := finrank_gradedFirstCotangent_eq_card_components K Δ hdisj0 hb_ne hb01
  rw [Finsupp.support_zero, support_indicatorFinsupp, complexLink_empty,
    nDel_eq_sdiff_of_notMem hBnot] at hdim
  by_cases hemp_mem : (∅ : Finset ι) ∈ Δ
  · have hemp_del : (∅ : Finset ι) ∈ complexDelete Δ B := by
      rw [mem_complexDelete_iff]
      exact ⟨hemp_mem, Finset.disjoint_empty_left B⟩
    have hcomp_card :
        Nat.card (subsetGraph (complexDelete Δ B : Set (Finset ι))).ConnectedComponent = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun c₁ c₂ ↦ ?_⟩,
        ⟨(subsetGraph (complexDelete Δ B : Set (Finset ι))).connectedComponentMk
          ⟨∅, hemp_del⟩⟩⟩
      obtain ⟨F₁, hF₁⟩ := c₁.nonempty_supp
      obtain ⟨F₂, hF₂⟩ := c₂.nonempty_supp
      exact hF₁.symm.trans ((connectedComponentMk_subsetGraph_eq_of_subset
        (F₁ := ⟨∅, hemp_del⟩) (Finset.empty_subset F₁.1)).symm.trans
        ((connectedComponentMk_subsetGraph_eq_of_subset
          (F₁ := ⟨∅, hemp_del⟩) (Finset.empty_subset F₂.1)).trans hF₂))
    rw [hdim]
    by_cases hBgt : 1 < B.card
    · rw [ite_eq_left hBgt]
      by_cases hred : nDelRed B Δ = ∅
      · have hcond_true : 1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
            ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C := by
          have h32 := (nDelRed_eq_empty_iff Δ B).mp hred
          refine ⟨hBgt, ?_, fun C hCmin hCB ↦ ?_⟩
          · obtain ⟨C, hCsub, hCmin⟩ := exists_subset_mem_complexMinNonfaces hBnot
            rcases h32 C hCmin with hBC | hdisj
            · exact le_antisymm hBC hCsub ▸ hCmin
            · obtain ⟨v, hvC⟩ := Finset.nonempty_iff_ne_empty.mpr fun (h : C = ∅) ↦
                (mem_complexMinNonfaces_iff.mp hCmin).1 (h ▸ hemp_mem)
              exact absurd (hCsub hvC) (Finset.disjoint_right.mp hdisj hvC)
          · rcases h32 C hCmin with hBC | hdisj
            · obtain ⟨C₀, hC₀sub, hC₀min⟩ := exists_subset_mem_complexMinNonfaces hBnot
              have hBeq : C₀ = B := by
                rcases h32 C₀ hC₀min with hBC₀ | hdisj₀
                · exact le_antisymm hC₀sub hBC₀
                · obtain ⟨v, hvC₀⟩ := Finset.nonempty_iff_ne_empty.mpr fun (h : C₀ = ∅) ↦
                    (mem_complexMinNonfaces_iff.mp hC₀min).1 (h ▸ hemp_mem)
                  exact absurd (hC₀sub hvC₀) (Finset.disjoint_right.mp hdisj₀ hvC₀)
              have hBmin : B ∈ complexMinNonfaces Δ := hBeq ▸ hC₀min
              exact absurd ((mem_complexMinNonfaces_iff.mp hCmin).2
                (ssubset_of_subset_of_ne hBC hCB.symm))
                (mem_complexMinNonfaces_iff.mp hBmin).1
            · exact hdisj
        rw [ite_eq_left hcond_true, hred]
        have huniv :
            ({c : (subsetGraph (complexDelete Δ B : Set (Finset ι))).ConnectedComponent //
              ∀ F ∈ c.supp, F.1 ∉ (∅ : Set (Finset ι))} : Type _) ≃
              (subsetGraph (complexDelete Δ B : Set (Finset ι))).ConnectedComponent :=
          Equiv.subtypeUnivEquiv fun _ _ _ ↦ Set.notMem_empty _
        rw [Nat.card_congr huniv, hcomp_card]
      · have hcond_false : ¬ (1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
            ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C) := by
          rintro ⟨_, hBmin, hdisj_all⟩
          apply hred
          rw [nDelRed_eq_empty_iff]
          intro C hCmin
          by_cases hCB : C = B
          · exact Or.inl (hCB ▸ Finset.Subset.rfl)
          · exact Or.inr (hdisj_all C hCmin hCB)
        rw [ite_eq_right hcond_false]
        push Not at hred
        obtain ⟨F₀, hF₀red⟩ := hred
        have hF₀del : F₀ ∈ complexDelete Δ B := by
          change F₀ ∈ (complexDelete Δ B : Set (Finset ι))
          rw [← nDel_eq_sdiff_of_notMem hBnot]; exact hF₀red.1
        have hemp_c :
            IsEmpty {c : (subsetGraph (complexDelete Δ B : Set (Finset ι))).ConnectedComponent //
              ∀ F ∈ c.supp, F.1 ∉ nDelRed B Δ} := by
          refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
          have hcomp_eq :
              c = (subsetGraph (complexDelete Δ B : Set (Finset ι))).connectedComponentMk
                ⟨F₀, hF₀del⟩ :=
            (Nat.card_eq_one_iff_unique.mp hcomp_card).1.elim c _
          exact hc ⟨F₀, hF₀del⟩ hcomp_eq.symm hF₀red
        exact Nat.card_of_isEmpty
    · have hcond_false : ¬ (1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
          ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C) := fun h ↦ hBgt h.1
      rw [ite_eq_right hBgt, ite_eq_right hcond_false, hcomp_card]
  · have hemp_del : IsEmpty (complexDelete Δ B : Set (Finset ι)) :=
      ⟨fun F ↦ hemp_mem (Δ.lower (Finset.empty_subset F.1) (mem_complexDelete_iff.mp F.2).1)⟩
    have hemp_comp :
        IsEmpty (subsetGraph (complexDelete Δ B : Set (Finset ι))).ConnectedComponent :=
      ⟨fun c ↦ let ⟨F, _⟩ := c.nonempty_supp; hemp_del.false F⟩
    have hcond_false : ¬ (1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
        ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C) := by
      rintro ⟨_, hBmin, _⟩
      obtain ⟨v, hvB⟩ := hB_ne
      exact hemp_mem
        ((mem_complexMinNonfaces_iff.mp hBmin).2 (Finset.empty_ssubset.mpr ⟨v, hvB⟩))
    rw [hdim, ite_eq_right hcond_false]
    split_ifs <;> simp

/-- **Proposition 3.8 (join equivalence)**: For a nonempty simplicial complex `Δ` (`∅ ∈ Δ`) and
a nonface `B ∉ Δ`, the join decomposition `Δ = (Δ \ B) * ∂B` holds iff `B` is a minimal nonface
of `Δ` disjoint from every other minimal nonface of `Δ`. -/
theorem eq_complexJoin_complexDelete_simplexBoundary_iff {ι : Type*} [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ) {B : Finset ι} (hBnot : B ∉ Δ) :
    Δ = complexJoin (complexDelete Δ B) (simplexBoundary B) ↔
      B ∈ complexMinNonfaces Δ ∧ ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C := by
  refine ⟨fun hjoin ↦ ⟨?_, fun C hCmin hCB ↦ ?_⟩, fun ⟨hBmin, hdisj_all⟩ ↦ ?_⟩
  · refine mem_complexMinNonfaces_iff.mpr ⟨hBnot, fun D hDB ↦ ?_⟩
    rw [hjoin]
    refine mem_complexJoin_iff.mpr ⟨∅, mem_complexDelete_iff.mpr ⟨h0, Finset.disjoint_empty_left B⟩,
      D, mem_simplexBoundary_iff.mpr hDB, Finset.disjoint_empty_left D, (Finset.empty_union D).symm⟩
  · by_contra hnot_disj
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨w, hwB, hwC⟩ := hnot_disj
    exact (mem_complexMinNonfaces_iff.mp hCmin).1 (by
      rw [hjoin]
      refine mem_complexJoin_iff.mpr ⟨C \ B, ?_, C ∩ B, ?_, ?_, ?_⟩
      · rw [mem_complexDelete_iff]
        refine ⟨(mem_complexMinNonfaces_iff.mp hCmin).2 ?_, Finset.sdiff_disjoint⟩
        exact ssubset_of_subset_of_ne Finset.sdiff_subset fun heq ↦
          (Finset.mem_sdiff.mp (heq ▸ hwC)).2 hwB
      · rw [mem_simplexBoundary_iff]
        refine ssubset_of_subset_of_ne Finset.inter_subset_right fun heq ↦ ?_
        have hBC : B ⊆ C := heq ▸ Finset.inter_subset_left
        exact hBnot ((mem_complexMinNonfaces_iff.mp hCmin).2
          (ssubset_of_subset_of_ne hBC hCB.symm))
      · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2
      · ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
  · ext F
    simp only [SetLike.mem_coe, mem_complexJoin_iff, mem_complexDelete_iff,
      mem_simplexBoundary_iff]
    refine ⟨fun hF ↦ ⟨F \ B, ⟨Δ.lower Finset.sdiff_subset hF, Finset.sdiff_disjoint⟩,
      F ∩ B, ssubset_of_subset_of_ne Finset.inter_subset_right fun heq ↦
        hBnot (Δ.lower (heq ▸ Finset.inter_subset_left) hF),
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_inter.mp hx₂).2,
      by ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto⟩, ?_⟩
    rintro ⟨F₁, ⟨hF₁Δ, hdisj₁⟩, F₂, hF₂B, _, rfl⟩
    rw [mem_iff_forall_complexMinNonfaces_not_subset]
    intro C hCmin hCF
    by_cases hCB : C = B
    · subst hCB
      have hCF₂ : C ⊆ F₂ := fun x hxC ↦
        (Finset.mem_union.mp (hCF hxC)).resolve_left fun hxF₁ ↦
          Finset.disjoint_left.mp hdisj₁ hxF₁ hxC
      exact hF₂B.not_subset hCF₂
    · have hdisjBC := hdisj_all C hCmin hCB
      have hCF₁ : C ⊆ F₁ := fun x hxC ↦
        (Finset.mem_union.mp (hCF hxC)).resolve_right fun hxF₂ ↦
          Finset.disjoint_left.mp hdisjBC (hF₂B.subset hxF₂) hxC
      exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCF₁ hF₁Δ)

/-- **Proposition 3.8 (join form, nonempty `Δ`)**: For a nonempty simplicial complex `Δ` (`∅ ∈ Δ`)
and a nonface `B ∉ Δ`, `dim_K T^1_{-B}(Δ)` equals `1` if `Δ = (Δ \ B) * ∂B` and `#B > 1`, and `0`
otherwise. -/
theorem finrank_firstCotangentNeg_of_notMem_join {ι K : Type u} [Field K] [Finite ι]
    [DecidableEq ι] {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ)
    {B : Finset ι} (hBnot : B ∉ Δ)
    [Decidable (Δ = complexJoin (complexDelete Δ B) (simplexBoundary B) ∧ 1 < B.card)] :
    Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B))) =
      if Δ = complexJoin (complexDelete Δ B) (simplexBoundary B) ∧ 1 < B.card then
        1
      else
        0 := by
  classical
  have hiff :
      (Δ = complexJoin (complexDelete Δ B) (simplexBoundary B) ∧ 1 < B.card) ↔
        (1 < B.card ∧ B ∈ complexMinNonfaces Δ ∧
          ∀ C ∈ complexMinNonfaces Δ, C ≠ B → Disjoint B C) := by
    rw [eq_complexJoin_complexDelete_simplexBoundary_iff h0 hBnot, and_comm]
  rw [finrank_firstCotangentNeg_of_notMem hBnot]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact False.elim (h₂ (hiff.mpr h₁))
  · exact False.elim (h₁ (hiff.mp h₂))
  · rfl

end Proposition38

end Papers.arxiv_2204_05777
