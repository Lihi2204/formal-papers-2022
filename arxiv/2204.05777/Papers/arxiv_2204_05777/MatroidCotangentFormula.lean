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

public import Papers.arxiv_2204_05777.SimplicialBounds
public import Mathlib.Data.List.TFAE

import Mathlib.Data.Nat.Choose.Basic

/-!
# Multigraded First Cotangent Cohomology Formula for Matroids

Formalizes Section 4 of William Bitsch and Alexandru Constantinescu,
*The first Cotangent Cohomology Module for Matroids* (`arXiv:2204.05777v1`):

- `IsMatroidComplex.union_mem_iff_of_mem_complexFacets_delete`: Lemma 4.1, showing that for a
  matroid complex `M`, any two facets `B₁, B₂` of `M \ b` satisfy `B₁ ∪ b' ∈ M ↔ B₂ ∪ b' ∈ M`
  for every `b' ⊆ b`.
- `IsMatroidComplex.complexFacets_delete_subset_nDel`,
  `IsMatroidComplex.complexFacets_delete_subset_nDelRed`, and
  `IsMatroidComplex.maximal_nDel_eq_maximal_nDelRed`: Corollary 4.2 (i)–(iii), showing that
  inclusion-maximal elements of `N_b(M)` and `Ñ_b(M)` coincide whenever `Ñ_b(M) ≠ ∅`.
- `isMatroidComplex_iff_unique_minimal_nDel` and
  `isMatroidComplex_iff_unique_minimal_nDel_singleton`: Lemma 4.3 (i) ⇔ (ii) ⇔ (iii),
  characterizing nonempty matroid complexes by uniqueness of inclusion-minimal elements below any
  face in `N_b(Δ)` (or `N_{v}(Δ)`).
- `isMatroidComplex_tfae_connectedComponent`: Proposition 4.5 (i)–(v) (with explicit nonemptiness
  `∅ ∈ Δ`), characterizing matroid complexes via connected components of `subsetGraph (N_b(Δ))`
  and bijectivity of `C ↦ [C \ b]` on `C_Δ(b)`.
- `isMatroidComplex_iff_forall_finrank_gradedFirstCotangent` and
  `isMatroidComplex_iff_forall_finrank_neg_single`: Theorem 4.7 and Corollary 4.8, giving the
  exact circuit-count formula for `dim_K T^1_{a - b}(Δ)` and its `-e_i` specialization.
- `IsMatroidComplex.minNonfacesContainingLinkEquiv`: Proposition 4.9 (with `B.Nonempty`),
  identifying `C_Λ(b)` with `C_{link_Λ b} \ C_{Λ \ b}` for `Λ = link_M A`.
- `remark_4_9_counterexample` and `finrank_gradedFirstCotangent_uniformComplex`: Remark 4.10
  non-matroid counterexample on `Fin 5` and Example 4.11 explicit dimension formula for uniform
  matroids `U_n^k`.
-/

public section

namespace Papers.arxiv_2204_05777

section Lemma41AndCorollary42

private lemma union_mem_imp_of_mem_complexFacets_delete_eq {ι : Type*} [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {B B₁ B₂ : Finset ι}
    (hB₁ : B₁ ∈ complexFacets (complexDelete M B))
    (hB₂ : B₂ ∈ complexFacets (complexDelete M B))
    (hmem : B₁ ∪ B ∈ M) :
    B₂ ∪ B ∈ M := by
  suffices h : ∀ (n : ℕ) {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M)
      {B B₁ B₂ : Finset ι}, B.card = n →
      B₁ ∈ complexFacets (complexDelete M B) →
      B₂ ∈ complexFacets (complexDelete M B) →
      B₁ ∪ B ∈ M → B₂ ∪ B ∈ M from
    h B.card hM rfl hB₁ hB₂ hmem
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hM B B₁ B₂ hcard hB₁ hB₂ hmem
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · simpa using (mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB₂).1).1
    · have hB₁_del := mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB₁).1
      have hB₂_del := mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB₂).1
      have hcard_eq : B₁.card = B₂.card :=
        (hM.delete B).card_eq_of_mem_complexFacets hB₁ hB₂
      have hlt : B₂.card < (B₁ ∪ B).card := by
        rw [← hcard_eq, Finset.card_union_of_disjoint hB₁_del.2]
        have hpos : 0 < B.card := Finset.card_pos.mpr hBne
        omega
      obtain ⟨v, hv, hv_ins⟩ := ((isMatroidComplex_def M).mp hM).2 hmem hB₂_del.1 hlt
      rw [Finset.mem_sdiff, Finset.mem_union] at hv
      have hvB : v ∈ B := by
        by_contra hvB
        have hdisj_ins : Disjoint (insert v B₂) B :=
          Finset.disjoint_insert_left.mpr ⟨hvB, hB₂_del.2⟩
        have heq := (mem_complexFacets_iff.mp hB₂).2
          (mem_complexDelete_iff.mpr ⟨hv_ins, hdisj_ins⟩) (Finset.subset_insert v B₂)
        exact hv.2 (heq ▸ Finset.mem_insert_self v B₂)
      let B₀ := B.erase v
      have hB₀_card : B₀.card < n := hcard ▸ Finset.card_erase_lt_of_mem hvB
      have hB₀_ins : insert v B₀ = B := Finset.insert_erase hvB
      have hfac_ins : ∀ {B' : Finset ι}, B' ∈ complexFacets (complexDelete M B) →
          v ∉ B' → insert v B' ∈ M → insert v B' ∈ complexFacets (complexDelete M B₀) := by
        intro B' hB' hvB' hins_mem
        have hB'_del := mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB').1
        rw [mem_complexFacets_iff, mem_complexDelete_iff]
        refine ⟨⟨hins_mem, Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase v B,
          hB'_del.2.mono_right (Finset.erase_subset v B)⟩⟩, fun F hF hsub ↦ ?_⟩
        rw [mem_complexDelete_iff] at hF
        have herase_del : F.erase v ∈ complexDelete M B := by
          rw [mem_complexDelete_iff]
          refine ⟨M.lower (Finset.erase_subset v F) hF.1,
            Finset.disjoint_left.mpr fun x hx hxB ↦ ?_⟩
          rw [Finset.mem_erase] at hx
          exact Finset.disjoint_left.mp hF.2 hx.2 (Finset.mem_erase.mpr ⟨hx.1, hxB⟩)
        have hB'_sub : B' ⊆ F.erase v := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxv ↦ hvB' (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
        have heq := (mem_complexFacets_iff.mp hB').2 herase_del hB'_sub
        rw [heq, Finset.insert_erase (hsub (Finset.mem_insert_self v B'))]
      have hfac₁ := hfac_ins hB₁ (Finset.disjoint_right.mp hB₁_del.2 hvB)
        (M.lower (Finset.insert_subset (Finset.mem_union_right _ hvB) Finset.subset_union_left)
          hmem)
      have hfac₂ := hfac_ins hB₂ hv.2 hv_ins
      have hunion₁ : (insert v B₁) ∪ B₀ = B₁ ∪ B := by
        rw [Finset.insert_union, ← Finset.union_insert, hB₀_ins]
      have hunion₂ : (insert v B₂) ∪ B₀ = B₂ ∪ B := by
        rw [Finset.insert_union, ← Finset.union_insert, hB₀_ins]
      rw [← hunion₂]
      exact ih B₀.card hB₀_card hM rfl hfac₁ hfac₂ (hunion₁ ▸ hmem)

/-- **Lemma 4.1**: Let `M` be a matroid complex, `B` an arbitrary finset, `B₁, B₂` facets of
`M \ B`, and `B' ⊆ B`. Then `B₁ ∪ B' ∈ M ↔ B₂ ∪ B' ∈ M`. -/
theorem IsMatroidComplex.union_mem_iff_of_mem_complexFacets_delete {ι : Type*} [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {B B' B₁ B₂ : Finset ι}
    (hB₁ : B₁ ∈ complexFacets (complexDelete M B))
    (hB₂ : B₂ ∈ complexFacets (complexDelete M B))
    (hB' : B' ⊆ B) :
    B₁ ∪ B' ∈ M ↔ B₂ ∪ B' ∈ M := by
  have hB_eq : (B \ B') ∪ B' = B := Finset.sdiff_union_of_subset hB'
  have hdel_eq : complexDelete (complexDelete M (B \ B')) B' = complexDelete M B := by
    rw [complexDelete_complexDelete, hB_eq]
  have hB₁' : B₁ ∈ complexFacets (complexDelete (complexDelete M (B \ B')) B') := hdel_eq ▸ hB₁
  have hB₂' : B₂ ∈ complexFacets (complexDelete (complexDelete M (B \ B')) B') := hdel_eq ▸ hB₂
  have hB₁_disj := (mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB₁).1).2
  have hB₂_disj := (mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB₂).1).2
  have hdisj₁ : Disjoint (B₁ ∪ B') (B \ B') :=
    Finset.disjoint_union_left.mpr ⟨hB₁_disj.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  have hdisj₂ : Disjoint (B₂ ∪ B') (B \ B') :=
    Finset.disjoint_union_left.mpr ⟨hB₂_disj.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
  have hiff : B₁ ∪ B' ∈ complexDelete M (B \ B') ↔ B₂ ∪ B' ∈ complexDelete M (B \ B') :=
    ⟨union_mem_imp_of_mem_complexFacets_delete_eq (hM.delete (B \ B')) hB₁' hB₂',
     union_mem_imp_of_mem_complexFacets_delete_eq (hM.delete (B \ B')) hB₂' hB₁'⟩
  simpa only [mem_complexDelete_iff, hdisj₁, hdisj₂, and_true] using hiff

/-- **Corollary 4.2 (i)**: For a matroid complex `M`, if `N_B(M) ≠ ∅`, then every facet of
`M \ B` belongs to `N_B(M)`. -/
theorem IsMatroidComplex.complexFacets_delete_subset_nDel {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {B : Finset ι}
    (hne : (nDel B M).Nonempty) :
    complexFacets (complexDelete M B) ⊆ nDel B M := by
  obtain ⟨F, hFnDel⟩ := hne
  obtain ⟨hFM, hFB_disj, hFB_not⟩ := mem_nDel_iff.mp hFnDel
  obtain ⟨B₁, hB₁, hFB₁⟩ :=
    exists_subset_mem_complexFacets (mem_complexDelete_iff.mpr ⟨hFM, hFB_disj⟩)
  have hB₁B : B₁ ∪ B ∉ M := fun hmem ↦
    hFB_not (M.lower (Finset.union_subset_union_left hFB₁) hmem)
  intro B₂ hB₂
  obtain ⟨hB₂M, hB₂_disj⟩ := mem_complexDelete_iff.mp (mem_complexFacets_iff.mp hB₂).1
  refine mem_nDel_iff.mpr ⟨hB₂M, hB₂_disj, fun hmem ↦ hB₁B ?_⟩
  exact (hM.union_mem_iff_of_mem_complexFacets_delete hB₁ hB₂ Finset.Subset.rfl).mpr hmem

/-- **Corollary 4.2 (ii)**: For a matroid complex `M`, if `Ñ_B(M) ≠ ∅`, then every facet of
`M \ B` belongs to `Ñ_B(M)`. -/
theorem IsMatroidComplex.complexFacets_delete_subset_nDelRed {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {B : Finset ι}
    (hne : (nDelRed B M).Nonempty) :
    complexFacets (complexDelete M B) ⊆ nDelRed B M := by
  obtain ⟨F, hFnDelRed⟩ := hne
  obtain ⟨hFnDel, B', hB'sub, hFB'⟩ := mem_nDelRed_iff.mp hFnDelRed
  obtain ⟨hFM, hFB_disj, _⟩ := mem_nDel_iff.mp hFnDel
  obtain ⟨B₁, hB₁, hFB₁⟩ :=
    exists_subset_mem_complexFacets (mem_complexDelete_iff.mpr ⟨hFM, hFB_disj⟩)
  have hB₁B' : B₁ ∪ B' ∉ M := fun hmem ↦
    hFB' (M.lower (Finset.union_subset_union_left hFB₁) hmem)
  intro B₂ hB₂
  refine mem_nDelRed_iff.mpr
    ⟨hM.complexFacets_delete_subset_nDel ⟨F, hFnDel⟩ hB₂, B', hB'sub, fun hmem ↦ hB₁B' ?_⟩
  exact (hM.union_mem_iff_of_mem_complexFacets_delete hB₁ hB₂ hB'sub.subset).mpr hmem

/-- **Corollary 4.2 (iii)**: For a matroid complex `M`, if `Ñ_B(M) ≠ ∅`, then the
inclusion-maximal elements of `N_B(M)` and `Ñ_B(M)` coincide (both equal `ℬ_{M \ B}`). -/
theorem IsMatroidComplex.maximal_nDel_eq_maximal_nDelRed {ι : Type*} [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {B : Finset ι}
    (hne : (nDelRed B M).Nonempty) :
    {Y : Finset ι | Maximal (fun Z ↦ Z ∈ nDel B M) Y} =
      {Y : Finset ι | Maximal (fun Z ↦ Z ∈ nDelRed B M) Y} := by
  obtain ⟨F₀, hF₀⟩ := hne
  have hmax_eq : ∀ {S : Set (Finset ι)},
      S ⊆ (complexDelete M B : Set (Finset ι)) →
      complexFacets (complexDelete M B) ⊆ S →
      {Y : Finset ι | Maximal (fun Z ↦ Z ∈ S) Y} = complexFacets (complexDelete M B) := by
    intro S hS_sub hfac_sub
    ext Y
    simp only [Set.mem_ofPred_eq, Maximal, mem_complexFacets_iff]
    refine ⟨fun ⟨hYS, hmax⟩ ↦ ⟨hS_sub hYS, fun Z hZ hYZ ↦ ?_⟩,
      fun ⟨hYdel, hmax⟩ ↦ ⟨hfac_sub (mem_complexFacets_iff.mpr ⟨hYdel, hmax⟩), fun Z hZS hYZ ↦
        (hmax (hS_sub hZS) hYZ) ▸ Finset.Subset.rfl⟩⟩
    obtain ⟨B₁, hB₁, hZB₁⟩ := exists_subset_mem_complexFacets hZ
    exact le_antisymm hYZ (hZB₁.trans (hmax (hfac_sub hB₁) (hYZ.trans hZB₁)))
  rw [hmax_eq (fun _ h ↦ mem_complexDelete_iff.mpr ⟨(mem_nDel_iff.mp h).1, (mem_nDel_iff.mp h).2.1⟩)
      (hM.complexFacets_delete_subset_nDel ⟨F₀, (mem_nDelRed_iff.mp hF₀).1⟩),
    hmax_eq (fun _ h ↦ mem_complexDelete_iff.mpr
      ⟨(mem_nDel_iff.mp (mem_nDelRed_iff.mp h).1).1,
       (mem_nDel_iff.mp (mem_nDelRed_iff.mp h).1).2.1⟩)
      (hM.complexFacets_delete_subset_nDelRed ⟨F₀, hF₀⟩)]

end Lemma41AndCorollary42

section Lemma43AndProp44

private lemma circuit_elim_strong_of_weak {ι : Type*} [DecidableEq ι]
    {Δ : LowerSet (Finset ι)}
    (hweak : ∀ ⦃C₁ C₂ : Finset ι⦄, C₁ ∈ complexMinNonfaces Δ → C₂ ∈ complexMinNonfaces Δ →
      C₁ ≠ C₂ → ∀ ⦃i : ι⦄, i ∈ C₁ ∩ C₂ →
        ∃ C₃ ∈ complexMinNonfaces Δ, C₃ ⊆ (C₁ ∪ C₂) \ {i}) :
    ∀ ⦃C₁ C₂ : Finset ι⦄, C₁ ∈ complexMinNonfaces Δ → C₂ ∈ complexMinNonfaces Δ → C₁ ≠ C₂ →
      ∀ ⦃i v : ι⦄, i ∈ C₁ ∩ C₂ → v ∈ C₁ \ C₂ →
        ∃ C₃ ∈ complexMinNonfaces Δ, v ∈ C₃ ∧ C₃ ⊆ (C₁ ∪ C₂) \ {i} := by
  suffices h : ∀ (m : ℕ) ⦃C₁ C₂ : Finset ι⦄, (C₁ ∪ C₂).card = m →
      C₁ ∈ complexMinNonfaces Δ → C₂ ∈ complexMinNonfaces Δ → C₁ ≠ C₂ →
      ∀ ⦃i v : ι⦄, i ∈ C₁ ∩ C₂ → v ∈ C₁ \ C₂ →
        ∃ C₃ ∈ complexMinNonfaces Δ, v ∈ C₃ ∧ C₃ ⊆ (C₁ ∪ C₂) \ {i} from
    fun C₁ C₂ hC₁ hC₂ hne i v hi hv ↦ h (C₁ ∪ C₂).card rfl hC₁ hC₂ hne hi hv
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro C₁ C₂ hm hC₁ hC₂ hne i v hi hv
    obtain ⟨C₃, hC₃, hC₃_sub⟩ := hweak hC₁ hC₂ hne hi
    by_cases hvC₃ : v ∈ C₃
    · exact ⟨C₃, hC₃, hvC₃, hC₃_sub⟩
    · have hC₃_not_sub : ¬ (C₃ ⊆ C₁) := fun hsub ↦ by
        have heq : C₃ = C₁ := by
          by_contra hne'
          exact (mem_complexMinNonfaces_iff.mp hC₃).1
            ((mem_complexMinNonfaces_iff.mp hC₁).2 (ssubset_of_subset_of_ne hsub hne'))
        exact hvC₃ (heq ▸ (Finset.mem_sdiff.mp hv).1)
      obtain ⟨j, hjC₃, hjC₁⟩ := Finset.not_subset.mp hC₃_not_sub
      have hj_union : j ∈ (C₁ ∪ C₂) \ {i} := hC₃_sub hjC₃
      rw [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union] at hj_union
      have hjC₂ : j ∈ C₂ := hj_union.1.resolve_left hjC₁
      have hiC₁ : i ∈ C₁ := (Finset.mem_inter.mp hi).1
      have hiC₂ : i ∈ C₂ := (Finset.mem_inter.mp hi).2
      have hiC₃ : i ∉ C₃ := fun hi₃ ↦
        (Finset.mem_sdiff.mp (hC₃_sub hi₃)).2 (Finset.mem_singleton_self i)
      have hvC₁ : v ∈ C₁ := (Finset.mem_sdiff.mp hv).1
      have hvC₂ : v ∉ C₂ := (Finset.mem_sdiff.mp hv).2
      have hC₂_ne_C₃ : C₂ ≠ C₃ := fun heq ↦ hiC₃ (heq ▸ hiC₂)
      have hsub₂₃ : C₂ ∪ C₃ ⊆ C₁ ∪ C₂ :=
        Finset.union_subset Finset.subset_union_right (hC₃_sub.trans Finset.sdiff_subset)
      have hv_not₂₃ : v ∉ C₂ ∪ C₃ := fun hv' ↦ (Finset.mem_union.mp hv').elim hvC₂ hvC₃
      have hlt₂₃ : (C₂ ∪ C₃).card < m := hm ▸
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub₂₃).mpr
          ⟨v, Finset.mem_union_left _ hvC₁, hv_not₂₃⟩)
      obtain ⟨C₄, hC₄, hiC₄, hC₄_sub⟩ :=
        ih (C₂ ∪ C₃).card hlt₂₃ rfl hC₂ hC₃ hC₂_ne_C₃
          (Finset.mem_inter.mpr ⟨hjC₂, hjC₃⟩) (Finset.mem_sdiff.mpr ⟨hiC₂, hiC₃⟩)
      have hjC₄ : j ∉ C₄ := fun hj₄ ↦
        (Finset.mem_sdiff.mp (hC₄_sub hj₄)).2 (Finset.mem_singleton_self j)
      have hC₄_sub₁₂ : C₄ ⊆ C₁ ∪ C₂ := hC₄_sub.trans (Finset.sdiff_subset.trans hsub₂₃)
      have hvC₄ : v ∉ C₄ := fun hv₄ ↦ hv_not₂₃ (Finset.sdiff_subset (hC₄_sub hv₄))
      have hC₁_ne_C₄ : C₁ ≠ C₄ := fun heq ↦ hvC₄ (heq ▸ hvC₁)
      have hsub₁₄ : C₁ ∪ C₄ ⊆ C₁ ∪ C₂ :=
        Finset.union_subset Finset.subset_union_left hC₄_sub₁₂
      have hj_not₁₄ : j ∉ C₁ ∪ C₄ := fun hj' ↦ (Finset.mem_union.mp hj').elim hjC₁ hjC₄
      have hlt₁₄ : (C₁ ∪ C₄).card < m := hm ▸
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub₁₄).mpr
          ⟨j, Finset.mem_union_right _ hjC₂, hj_not₁₄⟩)
      obtain ⟨C₅, hC₅, hvC₅, hC₅_sub⟩ :=
        ih (C₁ ∪ C₄).card hlt₁₄ rfl hC₁ hC₄ hC₁_ne_C₄
          (Finset.mem_inter.mpr ⟨hiC₁, hiC₄⟩) (Finset.mem_sdiff.mpr ⟨hvC₁, hvC₄⟩)
      exact ⟨C₅, hC₅, hvC₅, hC₅_sub.trans (Finset.sdiff_subset_sdiff hsub₁₄ Finset.Subset.rfl)⟩

/-- **Lemma 4.3 ((i) ⇔ (ii))**: A nonempty simplicial complex `Δ` (`∅ ∈ Δ`) is a matroid complex
iff for every `B` that is contained in or disjoint from every minimal nonface of `Δ`, every
element of `N_B(Δ)` contains a unique inclusion-minimal element of `N_B(Δ)`. -/
theorem isMatroidComplex_iff_unique_minimal_nDel {ι : Type*} [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ) :
    IsMatroidComplex Δ ↔
      ∀ B : Finset ι, (∀ C ∈ complexMinNonfaces Δ, B ⊆ C ∨ Disjoint B C) →
        ∀ F ∈ nDel B Δ, ∃! X, Minimal (fun Y ↦ Y ∈ nDel B Δ) X ∧ X ⊆ F := by
  refine ⟨fun hΔ B hcond F hFnDel ↦ ?_, fun huniv ↦ ?_⟩
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · simp at hFnDel
    · by_cases hBΔ : B ∈ Δ
      · have hfin : {Y : Finset ι | Y ∈ nDel B Δ ∧ Y ⊆ F}.Finite :=
          (Finset.finite_toSet F.powerset).subset fun Y hY ↦ Finset.mem_powerset.mpr hY.2
        obtain ⟨X₀, ⟨hX₀nDel, hX₀F⟩, hX₀min⟩ :=
          Set.Finite.exists_minimalFor id _ hfin ⟨F, ⟨hFnDel, Finset.Subset.rfl⟩⟩
        have hX₀_minimal : Minimal (fun Y ↦ Y ∈ nDel B Δ) X₀ :=
          ⟨hX₀nDel, fun Y hYnDel hYX₀ ↦ hX₀min ⟨hYnDel, hYX₀.trans hX₀F⟩ hYX₀⟩
        refine ⟨X₀, ⟨hX₀_minimal, hX₀F⟩, fun X₁ ⟨hX₁_minimal, hX₁F⟩ ↦ ?_⟩
        by_contra hne
        have hempty : nDelRed B Δ = ∅ := (nDelRed_eq_empty_iff Δ B).mpr hcond
        have hmin_eq := minimal_elements_nDel_eq_of_nDelRed_eq_empty hBne hempty
        have hX₀_mem : X₀ ∈ {X | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} := hX₀_minimal
        have hX₁_mem : X₁ ∈ {X | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} := hX₁_minimal
        rw [hmin_eq] at hX₀_mem hX₁_mem
        obtain ⟨C₀, hC₀min, hBC₀, rfl⟩ := hX₀_mem
        obtain ⟨C₁, hC₁min, hBC₁, rfl⟩ := hX₁_mem
        have hC_ne : C₁ ≠ C₀ := fun heq ↦ hne (heq ▸ rfl)
        have hnot_sub : ¬ (C₁ ⊆ C₀) := fun hsub ↦ by
          have heq : C₁ = C₀ := by
            by_contra hne'
            exact (mem_complexMinNonfaces_iff.mp hC₁min).1
              ((mem_complexMinNonfaces_iff.mp hC₀min).2 (ssubset_of_subset_of_ne hsub hne'))
          exact hC_ne heq
        obtain ⟨w, hwC₁, hwC₀⟩ := Finset.not_subset.mp hnot_sub
        obtain ⟨v, hvB⟩ := hBne
        obtain ⟨C₂, hC₂min, _, hC₂sub⟩ :=
          (isMatroidComplex_iff_strong_circuit_elim h0).mp hΔ hC₁min hC₀min hC_ne
            (Finset.mem_inter.mpr ⟨hBC₁ hvB, hBC₀ hvB⟩) (Finset.mem_sdiff.mpr ⟨hwC₁, hwC₀⟩)
        have hv_not_C₂ : v ∉ C₂ := fun hv₂ ↦
          (Finset.mem_sdiff.mp (hC₂sub hv₂)).2 (Finset.mem_singleton_self v)
        have hdisj_BC₂ : Disjoint B C₂ :=
          (hcond C₂ hC₂min).resolve_left fun hsub ↦ hv_not_C₂ (hsub hvB)
        have hC₂_sub_F : C₂ ⊆ F := by
          intro x hx
          have hx' := hC₂sub hx
          rw [Finset.mem_sdiff, Finset.mem_union] at hx'
          have hxB : x ∉ B := Finset.disjoint_right.mp hdisj_BC₂ hx
          rcases hx'.1 with hx₁ | hx₀
          · exact hX₁F (Finset.mem_sdiff.mpr ⟨hx₁, hxB⟩)
          · exact hX₀F (Finset.mem_sdiff.mpr ⟨hx₀, hxB⟩)
        exact (mem_complexMinNonfaces_iff.mp hC₂min).1
          (Δ.lower hC₂_sub_F (mem_nDel_iff.mp hFnDel).1)
      · have hemp_mem : (∅ : Finset ι) ∈ nDel B Δ := by
          rw [nDel_eq_sdiff_of_notMem hBΔ, SetLike.mem_coe, mem_complexDelete_iff]
          exact ⟨h0, Finset.disjoint_empty_left B⟩
        refine ⟨∅, ⟨⟨hemp_mem, fun Y _ _ ↦ Finset.empty_subset Y⟩, Finset.empty_subset F⟩,
          fun X ⟨hXmin, _⟩ ↦ Finset.eq_empty_of_forall_notMem fun x hx ↦
            Finset.notMem_empty x (hXmin.le_of_le hemp_mem (Finset.empty_subset X) hx)⟩
  · refine (isMatroidComplex_iff_strong_circuit_elim h0).mpr (circuit_elim_strong_of_weak ?_)
    intro C₁ C₂ hC₁ hC₂ hne i hi
    by_contra! hno
    have hF_mem : (C₁ ∪ C₂) \ {i} ∈ Δ :=
      mem_iff_forall_complexMinNonfaces_not_subset.mpr fun C hC hsub ↦ hno C hC hsub
    have hFnDel : (C₁ ∪ C₂) \ {i} ∈ nDel {i} Δ := by
      refine mem_nDel_iff.mpr ⟨hF_mem, Finset.disjoint_singleton_right.mpr (by simp), fun hmem ↦ ?_⟩
      have hC₁_sub : C₁ ⊆ ((C₁ ∪ C₂) \ {i}) ∪ {i} := fun x hx ↦ by
        by_cases hxi : x = i
        · subst hxi; exact Finset.mem_union_right _ (Finset.mem_singleton_self x)
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx, Finset.notMem_singleton.mpr hxi⟩)
      exact (mem_complexMinNonfaces_iff.mp hC₁).1 (Δ.lower hC₁_sub hmem)
    have hmin_eq := minimal_elements_nDel_eq_of_nDelRed_eq_empty
      (Finset.singleton_nonempty i) (nDelRed_singleton i Δ)
    have hmin₁ : Minimal (fun Y ↦ Y ∈ nDel {i} Δ) (C₁ \ {i}) := by
      change C₁ \ {i} ∈ {X | Minimal (fun Y ↦ Y ∈ nDel {i} Δ) X}
      rw [hmin_eq]
      exact ⟨C₁, hC₁, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hi).1, rfl⟩
    have hmin₂ : Minimal (fun Y ↦ Y ∈ nDel {i} Δ) (C₂ \ {i}) := by
      change C₂ \ {i} ∈ {X | Minimal (fun Y ↦ Y ∈ nDel {i} Δ) X}
      rw [hmin_eq]
      exact ⟨C₂, hC₂, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hi).2, rfl⟩
    have hcond_i : ∀ C ∈ complexMinNonfaces Δ, ({i} : Finset ι) ⊆ C ∨ Disjoint {i} C := fun C _ ↦ by
      by_cases hiC : i ∈ C
      · exact Or.inl (Finset.singleton_subset_iff.mpr hiC)
      · exact Or.inr (Finset.disjoint_singleton_left.mpr hiC)
    obtain ⟨_, _, huniq⟩ := huniv {i} hcond_i ((C₁ ∪ C₂) \ {i}) hFnDel
    have hsdiff_eq : C₁ \ {i} = C₂ \ {i} :=
      (huniq (C₁ \ {i}) ⟨hmin₁,
        Finset.sdiff_subset_sdiff Finset.subset_union_left Finset.Subset.rfl⟩).trans
        (huniq (C₂ \ {i}) ⟨hmin₂,
          Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl⟩).symm
    have hC_eq : C₁ = C₂ := by
      calc C₁ = (C₁ \ {i}) ∪ {i} :=
            (Finset.sdiff_union_of_subset
              (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hi).1)).symm
        _ = (C₂ \ {i}) ∪ {i} := by rw [hsdiff_eq]
        _ = C₂ :=
            Finset.sdiff_union_of_subset
              (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hi).2)
    exact hne hC_eq

/-- **Lemma 4.3 ((i) ⇔ (iii))**: A nonempty simplicial complex `Δ` (`∅ ∈ Δ`) is a matroid complex
iff for every vertex `v`, every element of `N_{v}(Δ)` contains a unique inclusion-minimal element
of `N_{v}(Δ)`. -/
theorem isMatroidComplex_iff_unique_minimal_nDel_singleton {ι : Type*} [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ) :
    IsMatroidComplex Δ ↔
      ∀ v : ι, ∀ F ∈ nDel {v} Δ, ∃! X, Minimal (fun Y ↦ Y ∈ nDel {v} Δ) X ∧ X ⊆ F := by
  refine ⟨fun hΔ v ↦ ?_, fun huniv ↦ (isMatroidComplex_iff_unique_minimal_nDel h0).mpr ?_⟩
  · refine (isMatroidComplex_iff_unique_minimal_nDel h0).mp hΔ {v} fun C _ ↦ ?_
    by_cases hvC : v ∈ C
    · exact Or.inl (Finset.singleton_subset_iff.mpr hvC)
    · exact Or.inr (Finset.disjoint_singleton_left.mpr hvC)
  · intro B hcond F hFnDel
    rcases B.eq_empty_or_nonempty with rfl | ⟨v, hvB⟩
    · simp at hFnDel
    · obtain ⟨hFΔ, hFB_disj, hFB_not⟩ := mem_nDel_iff.mp hFnDel
      have hFv : F ∪ (B \ {v}) ∈ nDel {v} Δ := by
        refine mem_nDel_iff.mpr ⟨?_, ?_, ?_⟩
        · by_contra hnotΔ
          obtain ⟨C, hCsub, hCmin⟩ := exists_subset_mem_complexMinNonfaces hnotΔ
          rcases hcond C hCmin with hBC | hdisj
          · have hv_mem : v ∈ F ∪ (B \ {v}) := hCsub (hBC hvB)
            rcases Finset.mem_union.mp hv_mem with hvF | hv_sdiff
            · exact Finset.disjoint_left.mp hFB_disj hvF hvB
            · exact (Finset.mem_sdiff.mp hv_sdiff).2 (Finset.mem_singleton_self v)
          · have hCF : C ⊆ F := fun x hx ↦
              (Finset.mem_union.mp (hCsub hx)).resolve_right fun hxB ↦
                Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hxB).1 hx
            exact (mem_complexMinNonfaces_iff.mp hCmin).1 (Δ.lower hCF hFΔ)
        · rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
          exact ⟨Finset.disjoint_right.mp hFB_disj hvB, by simp⟩
        · rwa [Finset.union_assoc, Finset.sdiff_union_of_subset
            (Finset.singleton_subset_iff.mpr hvB)]
      obtain ⟨_, _, hY₀_uniq⟩ := huniv v (F ∪ (B \ {v})) hFv
      have hfin : {Y : Finset ι | Y ∈ nDel B Δ ∧ Y ⊆ F}.Finite :=
        (Finset.finite_toSet F.powerset).subset fun Y hY ↦ Finset.mem_powerset.mpr hY.2
      obtain ⟨X₁, ⟨hX₁nDel, hX₁F⟩, hX₁min⟩ :=
        Set.Finite.exists_minimalFor id _ hfin ⟨F, ⟨hFnDel, Finset.Subset.rfl⟩⟩
      have hX₁_minimal : Minimal (fun Y ↦ Y ∈ nDel B Δ) X₁ :=
        ⟨hX₁nDel, fun Y hYnDel hYX₁ ↦ hX₁min ⟨hYnDel, hYX₁.trans hX₁F⟩ hYX₁⟩
      refine ⟨X₁, ⟨hX₁_minimal, hX₁F⟩, fun X₂ ⟨hX₂_minimal, hX₂F⟩ ↦ ?_⟩
      have hmin_eq := minimal_elements_nDel_eq_of_nDelRed_eq_empty
        ⟨v, hvB⟩ ((nDelRed_eq_empty_iff Δ B).mpr hcond)
      have hX₁_mem : X₁ ∈ {X | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} := hX₁_minimal
      have hX₂_mem : X₂ ∈ {X | Minimal (fun Y ↦ Y ∈ nDel B Δ) X} := hX₂_minimal
      rw [hmin_eq] at hX₁_mem hX₂_mem
      obtain ⟨C₁, hC₁min, hBC₁, rfl⟩ := hX₁_mem
      obtain ⟨C₂, hC₂min, hBC₂, rfl⟩ := hX₂_mem
      have hmin_v_eq := minimal_elements_nDel_eq_of_nDelRed_eq_empty
        (Finset.singleton_nonempty v) (nDelRed_singleton v Δ)
      have hCv_min : ∀ {C}, C ∈ complexMinNonfaces Δ → v ∈ C →
          Minimal (fun Y ↦ Y ∈ nDel {v} Δ) (C \ {v}) := by
        intro C hCmin hvC
        change C \ {v} ∈ {X | Minimal (fun Y ↦ Y ∈ nDel {v} Δ) X}
        rw [hmin_v_eq]
        exact ⟨C, hCmin, Finset.singleton_subset_iff.mpr hvC, rfl⟩
      have hCv_sub : ∀ {C}, C \ B ⊆ F → C \ {v} ⊆ F ∪ (B \ {v}) := by
        intro C hCF x hx
        rw [Finset.mem_sdiff] at hx
        by_cases hxB : x ∈ B
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hx.2⟩)
        · exact Finset.mem_union_left _ (hCF (Finset.mem_sdiff.mpr ⟨hx.1, hxB⟩))
      have heq_v : C₁ \ {v} = C₂ \ {v} :=
        (hY₀_uniq (C₁ \ {v}) ⟨hCv_min hC₁min (hBC₁ hvB), hCv_sub hX₁F⟩).trans
          (hY₀_uniq (C₂ \ {v}) ⟨hCv_min hC₂min (hBC₂ hvB), hCv_sub hX₂F⟩).symm
      have hC_eq : C₁ = C₂ := by
        calc C₁ = (C₁ \ {v}) ∪ {v} :=
              (Finset.sdiff_union_of_subset
                (Finset.singleton_subset_iff.mpr (hBC₁ hvB))).symm
          _ = (C₂ \ {v}) ∪ {v} := by rw [heq_v]
          _ = C₂ :=
              Finset.sdiff_union_of_subset
                (Finset.singleton_subset_iff.mpr (hBC₂ hvB))
      rw [hC_eq]

private lemma walk_unique_minimal_eq {ι : Type*} [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {B : Finset ι}
    (huniq : ∀ F ∈ nDel B Δ, ∃! X, Minimal (fun Y ↦ Y ∈ nDel B Δ) X ∧ X ⊆ F)
    {Y₁ Y₂ : nDel B Δ} (p : (subsetGraph (nDel B Δ)).Walk Y₁ Y₂)
    {X₁ X₂ : Finset ι}
    (hX₁ : Minimal (fun Y ↦ Y ∈ nDel B Δ) X₁ ∧ X₁ ⊆ Y₁.1)
    (hX₂ : Minimal (fun Y ↦ Y ∈ nDel B Δ) X₂ ∧ X₂ ⊆ Y₂.1) :
    X₁ = X₂ := by
  cases p with
  | nil =>
    obtain ⟨_, _, h⟩ := huniq Y₁.1 Y₁.2
    exact (h X₁ hX₁).trans (h X₂ hX₂).symm
  | @cons _ C D hadj q =>
    have hfinC : {Y : Finset ι | Y ∈ nDel B Δ ∧ Y ⊆ C.1}.Finite :=
      (Finset.finite_toSet C.1.powerset).subset fun Y hY ↦ Finset.mem_powerset.mpr hY.2
    obtain ⟨X_C, ⟨hXC_nDel, hXC_sub⟩, hXC_min⟩ :=
      Set.Finite.exists_minimalFor id _ hfinC ⟨C.1, ⟨C.2, Finset.Subset.rfl⟩⟩
    have hXC_minimal : Minimal (fun Y ↦ Y ∈ nDel B Δ) X_C :=
      ⟨hXC_nDel, fun Y hYnDel hYX ↦ hXC_min ⟨hYnDel, hYX.trans hXC_sub⟩ hYX⟩
    have hX₁_eq : X₁ = X_C := by
      rcases subsetGraph_adj.mp hadj with hAC | hCA
      · obtain ⟨_, _, h⟩ := huniq C.1 C.2
        exact (h X₁ ⟨hX₁.1, hX₁.2.trans hAC.subset⟩).trans (h X_C ⟨hXC_minimal, hXC_sub⟩).symm
      · obtain ⟨_, _, h⟩ := huniq Y₁.1 Y₁.2
        exact (h X₁ hX₁).trans (h X_C ⟨hXC_minimal, hXC_sub.trans hCA.subset⟩).symm
    exact hX₁_eq.trans (walk_unique_minimal_eq huniq q ⟨hXC_minimal, hXC_sub⟩ hX₂)

/-- **Proposition 4.5**: For a nonempty simplicial complex `Δ` (`∅ ∈ Δ`) on a finite ground set,
the following five conditions are equivalent:
1. `Δ` is a matroid complex;
2. for every `B` with `Ñ_B(Δ) = ∅`, inclusion-minimal elements of `N_B(Δ)` are unique in their
   connected component of `subsetGraph (N_B(Δ))`;
3. for every vertex `v`, inclusion-minimal elements of `N_{v}(Δ)` are unique in their connected
   component of `subsetGraph (N_{v}(Δ))`;
4. for every nonempty `B` with `Ñ_B(Δ) = ∅`, the map `C ↦ [C \ B]` from `C_Δ(B)` to
   connected components of `subsetGraph (N_B(Δ))` is injective;
5. for every nonempty `B` with `Ñ_B(Δ) = ∅`, the map `C ↦ [C \ B]` from `C_Δ(B)` to
   connected components of `subsetGraph (N_B(Δ))` is bijective. -/
theorem isMatroidComplex_tfae_connectedComponent {ι : Type*} [Finite ι] [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ) :
    [ IsMatroidComplex Δ,
      ∀ B : Finset ι, nDelRed B Δ = ∅ →
        ∀ ⦃X₁ X₂ : nDel B Δ⦄,
          Minimal (fun Y ↦ Y ∈ nDel B Δ) X₁.1 →
          Minimal (fun Y ↦ Y ∈ nDel B Δ) X₂.1 →
          (subsetGraph (nDel B Δ)).connectedComponentMk X₁ =
            (subsetGraph (nDel B Δ)).connectedComponentMk X₂ →
          X₁ = X₂,
      ∀ (v : ι) ⦃X₁ X₂ : nDel ({v} : Finset ι) Δ⦄,
        Minimal (fun Y ↦ Y ∈ nDel ({v} : Finset ι) Δ) X₁.1 →
        Minimal (fun Y ↦ Y ∈ nDel ({v} : Finset ι) Δ) X₂.1 →
        (subsetGraph (nDel ({v} : Finset ι) Δ)).connectedComponentMk X₁ =
          (subsetGraph (nDel ({v} : Finset ι) Δ)).connectedComponentMk X₂ →
        X₁ = X₂,
      ∀ {B : Finset ι} (hB : B.Nonempty) (hempty : nDelRed B Δ = ∅),
        Function.Injective (fun C : minNonfacesContaining Δ B ↦
          (subsetGraph (nDel B Δ)).connectedComponentMk
            ⟨C.1 \ B, ((minNonfacesContainingEquivMinimalNDel hB
              ((nDelRed_eq_empty_iff Δ B).mp hempty) C).2).prop⟩),
      ∀ {B : Finset ι} (hB : B.Nonempty) (hempty : nDelRed B Δ = ∅),
        Function.Bijective (fun C : minNonfacesContaining Δ B ↦
          (subsetGraph (nDel B Δ)).connectedComponentMk
            ⟨C.1 \ B, ((minNonfacesContainingEquivMinimalNDel hB
              ((nDelRed_eq_empty_iff Δ B).mp hempty) C).2).prop⟩)
    ].TFAE := by
  tfae_have 1 → 2 := by
    intro hΔ B hempty X₁ X₂ hX₁ hX₂ hcomp
    have huniq :=
      (isMatroidComplex_iff_unique_minimal_nDel h0).mp hΔ B ((nDelRed_eq_empty_iff Δ B).mp hempty)
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hcomp
    exact Subtype.ext
      (walk_unique_minimal_eq huniq p ⟨hX₁, Finset.Subset.rfl⟩ ⟨hX₂, Finset.Subset.rfl⟩)
  tfae_have 2 → 3 := fun h2 v ↦ h2 {v} (nDelRed_singleton v Δ)
  tfae_have 3 → 1 := by
    intro h3
    refine (isMatroidComplex_iff_unique_minimal_nDel_singleton h0).mpr fun v F hFnDel ↦ ?_
    have hfin : {Y : Finset ι | Y ∈ nDel {v} Δ ∧ Y ⊆ F}.Finite :=
      (Finset.finite_toSet F.powerset).subset fun Y hY ↦ Finset.mem_powerset.mpr hY.2
    obtain ⟨X₀, ⟨hX₀nDel, hX₀F⟩, hX₀min⟩ :=
      Set.Finite.exists_minimalFor id _ hfin ⟨F, ⟨hFnDel, Finset.Subset.rfl⟩⟩
    have hX₀_minimal : Minimal (fun Y ↦ Y ∈ nDel {v} Δ) X₀ :=
      ⟨hX₀nDel, fun Y hYnDel hYX₀ ↦ hX₀min ⟨hYnDel, hYX₀.trans hX₀F⟩ hYX₀⟩
    refine ⟨X₀, ⟨hX₀_minimal, hX₀F⟩, fun X₁ ⟨hX₁_minimal, hX₁F⟩ ↦ ?_⟩
    have hcomp₁ := connectedComponentMk_subsetGraph_eq_of_subset
      (F₁ := ⟨X₁, hX₁_minimal.prop⟩) (F₂ := ⟨F, hFnDel⟩) hX₁F
    have hcomp₀ := connectedComponentMk_subsetGraph_eq_of_subset
      (F₁ := ⟨X₀, hX₀_minimal.prop⟩) (F₂ := ⟨F, hFnDel⟩) hX₀F
    exact congrArg Subtype.val (h3 v hX₁_minimal hX₀_minimal (hcomp₁.trans hcomp₀.symm))
  tfae_have 2 → 4 := by
    intro h2 B hB hempty C₁ C₂ hcomp
    let e := minNonfacesContainingEquivMinimalNDel hB ((nDelRed_eq_empty_iff Δ B).mp hempty)
    have heq : (⟨C₁.1 \ B, ((e C₁).2).prop⟩ : nDel B Δ) = ⟨C₂.1 \ B, ((e C₂).2).prop⟩ :=
      h2 B hempty (e C₁).2 (e C₂).2 hcomp
    have hval : (e C₁).1 = (e C₂).1 := congrArg (fun x : nDel B Δ ↦ x.1) heq
    exact e.injective (Subtype.ext hval)
  tfae_have 4 → 2 := by
    intro h4 B hempty X₁ X₂ hX₁ hX₂ hcomp
    by_cases hB : B.Nonempty
    · let e := minNonfacesContainingEquivMinimalNDel hB ((nDelRed_eq_empty_iff Δ B).mp hempty)
      let C₁ := e.symm ⟨X₁.1, hX₁⟩
      let C₂ := e.symm ⟨X₂.1, hX₂⟩
      have hC₁_val : C₁.1 \ B = X₁.1 := congrArg Subtype.val (e.apply_symm_apply ⟨X₁.1, hX₁⟩)
      have hC₂_val : C₂.1 \ B = X₂.1 := congrArg Subtype.val (e.apply_symm_apply ⟨X₂.1, hX₂⟩)
      have hsub₁ : (⟨C₁.1 \ B, ((e C₁).2).prop⟩ : nDel B Δ) = X₁ := Subtype.ext hC₁_val
      have hsub₂ : (⟨C₂.1 \ B, ((e C₂).2).prop⟩ : nDel B Δ) = X₂ := Subtype.ext hC₂_val
      have hcomp' :
          (subsetGraph (nDel B Δ)).connectedComponentMk ⟨C₁.1 \ B, ((e C₁).2).prop⟩ =
          (subsetGraph (nDel B Δ)).connectedComponentMk ⟨C₂.1 \ B, ((e C₂).2).prop⟩ := by
        rw [hsub₁, hsub₂]; exact hcomp
      have hC_eq : C₁ = C₂ := h4 hB hempty hcomp'
      exact hsub₁.symm.trans ((congrArg (fun C : minNonfacesContaining Δ B ↦
        (⟨C.1 \ B, ((e C).2).prop⟩ : nDel B Δ)) hC_eq).trans hsub₂)
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      subst hB
      exact False.elim (by simpa [nDel_empty] using X₁.2)
  tfae_have 4 → 5 := fun h4 B hB hempty ↦
    ⟨h4 hB hempty,
      minNonfacesContainingToComponent_surjective hB ((nDelRed_eq_empty_iff Δ B).mp hempty)⟩
  tfae_have 5 → 4 := fun h5 B hB hempty ↦ (h5 hB hempty).injective
  tfae_finish

end Lemma43AndProp44

section Theorem46AndCorollary47

universe u

/-- **Corollary 4.8**: A nonempty simplicial complex `Δ` (`∅ ∈ Δ`) is a matroid complex iff
`dim_K T^1_{-e_i}(Δ) = #C_Δ(i) - 1` for every `i : ι`. -/
theorem isMatroidComplex_iff_forall_finrank_neg_single {ι : Type u} [Finite ι] [DecidableEq ι]
    (K : Type u) [Field K] {Δ : LowerSet (Finset ι)} (h0 : (∅ : Finset ι) ∈ Δ) :
    IsMatroidComplex Δ ↔
      ∀ i : ι,
        Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (Finsupp.single i 1))) =
          Nat.card (minNonfacesContaining Δ {i}) - 1 := by
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hΔ i ↦ ?_, fun hformula ↦ ?_⟩
  · have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (Finsupp.single i 1).support := by simp
    have hb_ne : Finsupp.single i (1 : ℕ) ≠ 0 := by simp
    have hb01 : ∀ j, Finsupp.single i (1 : ℕ) j ≤ 1 := fun j ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    have hdim := finrank_gradedFirstCotangent_eq_card_components K Δ hdisj0 hb_ne hb01
    have hsupp_i : (Finsupp.single i (1 : ℕ)).support = {i} := by simp
    rw [Finsupp.support_zero, hsupp_i,
      complexLink_empty, Finset.card_singleton, ite_eq_right_iff.mpr (by omega)] at hdim
    have hbij_all := ((isMatroidComplex_tfae_connectedComponent h0).out 1 5).mp hΔ
    have hbij := hbij_all (Finset.singleton_nonempty i) (nDelRed_singleton i Δ)
    rw [hdim, Nat.card_congr (Equiv.ofBijective _ hbij)]
  · refine ((isMatroidComplex_tfae_connectedComponent h0).out 3 1).mp fun v X₁ X₂ hX₁ hX₂ hcomp ↦ ?_
    have hcond_v : ∀ C ∈ complexMinNonfaces Δ, ({v} : Finset ι) ⊆ C ∨ Disjoint ({v} : Finset ι) C :=
      fun C _ ↦ by
        by_cases hvC : v ∈ C
        · exact Or.inl (Finset.singleton_subset_iff.mpr hvC)
        · exact Or.inr (Finset.disjoint_singleton_left.mpr hvC)
    let φ : minNonfacesContaining Δ ({v} : Finset ι) →
        (subsetGraph (nDel ({v} : Finset ι) Δ)).ConnectedComponent :=
      fun C ↦ (subsetGraph (nDel ({v} : Finset ι) Δ)).connectedComponentMk
        ⟨C.1 \ ({v} : Finset ι), ((minNonfacesContainingEquivMinimalNDel
          (Finset.singleton_nonempty v) hcond_v C).2).prop⟩
    have hsurj : Function.Surjective φ :=
      minNonfacesContainingToComponent_surjective (Finset.singleton_nonempty v) hcond_v
    have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (Finsupp.single v 1).support := by simp
    have hb_ne : Finsupp.single v (1 : ℕ) ≠ 0 := by simp
    have hb01 : ∀ j, Finsupp.single v (1 : ℕ) j ≤ 1 := fun j ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    have hdim := finrank_gradedFirstCotangent_eq_card_components K Δ hdisj0 hb_ne hb01
    have hsupp_v : (Finsupp.single v (1 : ℕ)).support = {v} := by simp
    rw [Finsupp.support_zero, hsupp_v, complexLink_empty,
      Finset.card_singleton, ite_eq_right_iff.mpr (by omega)] at hdim
    have hcard_sub : Nat.card (subsetGraph (nDel ({v} : Finset ι) Δ)).ConnectedComponent - 1 =
        Nat.card (minNonfacesContaining Δ ({v} : Finset ι)) - 1 := hdim.symm.trans (hformula v)
    have hle : Nat.card (subsetGraph (nDel ({v} : Finset ι) Δ)).ConnectedComponent ≤
        Nat.card (minNonfacesContaining Δ ({v} : Finset ι)) :=
      Nat.card_le_card_of_surjective φ hsurj
    have hcard_eq : Nat.card (subsetGraph (nDel ({v} : Finset ι) Δ)).ConnectedComponent =
        Nat.card (minNonfacesContaining Δ ({v} : Finset ι)) := by
      by_cases hy0 : Nat.card (minNonfacesContaining Δ ({v} : Finset ι)) = 0
      · omega
      · have hy_pos : 0 < Nat.card (minNonfacesContaining Δ ({v} : Finset ι)) :=
          Nat.pos_of_ne_zero hy0
        obtain ⟨C₀⟩ := (Nat.card_pos_iff.mp hy_pos).1
        have : Nonempty (subsetGraph (nDel ({v} : Finset ι) Δ)).ConnectedComponent := ⟨φ C₀⟩
        have hx_pos : 0 < Nat.card (subsetGraph (nDel ({v} : Finset ι) Δ)).ConnectedComponent :=
          Nat.card_pos
        omega
    have hinj : Function.Injective φ :=
      ((Nat.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard_eq.symm⟩).1
    let e := minNonfacesContainingEquivMinimalNDel (Finset.singleton_nonempty v) hcond_v
    let C₁ := e.symm ⟨X₁.1, hX₁⟩
    let C₂ := e.symm ⟨X₂.1, hX₂⟩
    have hC₁_val : C₁.1 \ ({v} : Finset ι) = X₁.1 :=
      congrArg Subtype.val (e.apply_symm_apply ⟨X₁.1, hX₁⟩)
    have hC₂_val : C₂.1 \ ({v} : Finset ι) = X₂.1 :=
      congrArg Subtype.val (e.apply_symm_apply ⟨X₂.1, hX₂⟩)
    have hsub₁ : (⟨C₁.1 \ ({v} : Finset ι), ((e C₁).2).prop⟩ : nDel ({v} : Finset ι) Δ) = X₁ :=
      Subtype.ext hC₁_val
    have hsub₂ : (⟨C₂.1 \ ({v} : Finset ι), ((e C₂).2).prop⟩ : nDel ({v} : Finset ι) Δ) = X₂ :=
      Subtype.ext hC₂_val
    have hcomp' :
        (subsetGraph (nDel ({v} : Finset ι) Δ)).connectedComponentMk
          ⟨C₁.1 \ ({v} : Finset ι), ((e C₁).2).prop⟩ =
        (subsetGraph (nDel ({v} : Finset ι) Δ)).connectedComponentMk
          ⟨C₂.1 \ ({v} : Finset ι), ((e C₂).2).prop⟩ := by
      rw [hsub₁, hsub₂]; exact hcomp
    have hC_eq : C₁ = C₂ := hinj hcomp'
    exact hsub₁.symm.trans ((congrArg (fun C : minNonfacesContaining Δ ({v} : Finset ι) ↦
      (⟨C.1 \ ({v} : Finset ι), ((e C).2).prop⟩ : nDel ({v} : Finset ι) Δ)) hC_eq).trans hsub₂)

/-- For a matroid complex `M`, a face `A ∈ M`, and `B` disjoint from `A`,
`Ñ_B(link_M A) = ∅` if and only if `Ñ_B(M) = ∅`. -/
theorem IsMatroidComplex.nDelRed_complexLink_eq_empty_iff {ι : Type*} [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {A B : Finset ι}
    (hA : A ∈ M) (hdisj : Disjoint A B) :
    nDelRed B (complexLink M A) = ∅ ↔ nDelRed B M = ∅ := by
  rw [nDelRed_eq_empty_iff, nDelRed_eq_empty_iff]
  refine ⟨fun hL ↦ ?_, fun hMred C' hC'min ↦ ?_⟩
  · have hind : ∀ n : ℕ, ∀ C ∈ complexMinNonfaces M, (C \ A).card = n →
        B ⊆ C ∨ Disjoint B C := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro C hCmin hcard
        by_contra hnot
        have hnot_sub : ¬ (B ⊆ C) := fun h ↦ hnot (Or.inl h)
        have hnot_disj : ¬ Disjoint B C := fun h ↦ hnot (Or.inr h)
        rw [Finset.not_disjoint_iff] at hnot_disj
        obtain ⟨y, hyB, hyC⟩ := hnot_disj
        have hCA_not : C \ A ∉ complexLink M A := by
          intro hmem
          have hCsub : C ⊆ (C \ A) ∪ A := by
            intro z hz; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
          exact (mem_complexMinNonfaces_iff.mp hCmin).1
            (M.lower hCsub (mem_complexLink_iff.mp hmem).2)
        obtain ⟨C', hC'sub, hC'min⟩ := exists_subset_mem_complexMinNonfaces hCA_not
        have hBC' : B ⊆ C' ∨ Disjoint B C' := hL C' hC'min
        have hdisjBC' : Disjoint B C' := hBC'.elim
          (fun hsub ↦ absurd (hsub.trans (hC'sub.trans Finset.sdiff_subset)) hnot_sub) id
        have hC'A_disj : Disjoint C' A := Finset.disjoint_left.mpr fun z hz hza ↦
          (Finset.mem_sdiff.mp (hC'sub hz)).2 hza
        have hC'A_not : C' ∪ A ∉ M := fun hmem ↦
          (mem_complexMinNonfaces_iff.mp hC'min).1 (mem_complexLink_iff.mpr ⟨hC'A_disj, hmem⟩)
        obtain ⟨C₁, hC₁sub, hC₁min⟩ := exists_subset_mem_complexMinNonfaces hC'A_not
        have hdisjBC₁ : Disjoint B C₁ := Finset.disjoint_left.mpr fun z hzB hzC₁ ↦ by
          rcases Finset.mem_union.mp (hC₁sub hzC₁) with hzC' | hzA
          · exact Finset.disjoint_left.mp hdisjBC' hzB hzC'
          · exact Finset.disjoint_left.mp hdisj hzA hzB
        have hy_not_C₁ : y ∉ C₁ := Finset.disjoint_left.mp hdisjBC₁ hyB
        have hC_ne : C ≠ C₁ := fun heq ↦ hy_not_C₁ (heq ▸ hyC)
        have hC₁C'_ndisj : ¬ Disjoint C₁ C' := by
          intro hdisj1
          have hC₁A : C₁ ⊆ A := fun z hz ↦ (Finset.mem_union.mp (hC₁sub hz)).resolve_left fun hz' ↦
            Finset.disjoint_left.mp hdisj1 hz hz'
          exact (mem_complexMinNonfaces_iff.mp hC₁min).1 (M.lower hC₁A hA)
        rw [Finset.not_disjoint_iff] at hC₁C'_ndisj
        obtain ⟨x, hxC₁, hxC'⟩ := hC₁C'_ndisj
        have hxCA : x ∈ C \ A := hC'sub hxC'
        have hxC : x ∈ C := (Finset.mem_sdiff.mp hxCA).1
        have h0 : (∅ : Finset ι) ∈ M := ((isMatroidComplex_def _).mp hM).1
        obtain ⟨C₂, hC₂min, hyC₂, hC₂sub⟩ :=
          (isMatroidComplex_iff_strong_circuit_elim h0).mp hM hCmin hC₁min hC_ne
            (Finset.mem_inter.mpr ⟨hxC, hxC₁⟩) (Finset.mem_sdiff.mpr ⟨hyC, hy_not_C₁⟩)
        have hC₂CA : C₂ ⊆ C ∪ A := hC₂sub.trans (Finset.sdiff_subset.trans
          (Finset.union_subset Finset.subset_union_left
            (hC₁sub.trans (Finset.union_subset
              (hC'sub.trans (Finset.sdiff_subset.trans Finset.subset_union_left))
              Finset.subset_union_right))))
        have hnot_sub₂ : ¬ (B ⊆ C₂) := by
          intro hBC₂
          apply hnot_sub
          intro z hzB
          exact (Finset.mem_union.mp (hC₂CA (hBC₂ hzB))).resolve_right fun hzA ↦
            Finset.disjoint_left.mp hdisj hzA hzB
        have hnot_disj₂ : ¬ Disjoint B C₂ := fun hd ↦
          Finset.disjoint_left.mp hd hyB hyC₂
        have hC₂_sdiff_sub : C₂ \ A ⊆ (C \ A).erase x := by
          intro z hz
          rw [Finset.mem_sdiff] at hz
          have hz_erase := hC₂sub hz.1
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hz_erase
          refine Finset.mem_erase.mpr ⟨hz_erase.2, Finset.mem_sdiff.mpr ⟨?_, hz.2⟩⟩
          rcases Finset.mem_union.mp hz_erase.1 with hzC | hzC₁
          · exact hzC
          · rcases Finset.mem_union.mp (hC₁sub hzC₁) with hzC' | hzA
            · exact (Finset.mem_sdiff.mp (hC'sub hzC')).1
            · exact False.elim (hz.2 hzA)
        have hlt : (C₂ \ A).card < n := by
          calc (C₂ \ A).card ≤ ((C \ A).erase x).card := Finset.card_le_card hC₂_sdiff_sub
            _ < (C \ A).card := Finset.card_erase_lt_of_mem hxCA
            _ = n := hcard
        rcases ih (C₂ \ A).card hlt C₂ hC₂min rfl with h1 | h2
        · exact hnot_sub₂ h1
        · exact hnot_disj₂ h2
    exact fun C hCmin ↦ hind (C \ A).card C hCmin rfl
  · by_cases hdisjBC' : Disjoint B C'
    · exact Or.inr hdisjBC'
    · rw [Finset.not_disjoint_iff] at hdisjBC'
      obtain ⟨v, hvB, hvC'⟩ := hdisjBC'
      by_cases hC'A : Disjoint C' A
      · have hC'A_not : C' ∪ A ∉ M := fun hmem ↦
          (mem_complexMinNonfaces_iff.mp hC'min).1 (mem_complexLink_iff.mpr ⟨hC'A, hmem⟩)
        obtain ⟨C, hCsub, hCmin⟩ := exists_subset_mem_complexMinNonfaces hC'A_not
        have hBC : ¬ Disjoint B C := by
          intro hdisjBC
          have hC'sdiff : C' \ B ⊂ C' := ssubset_of_subset_of_ne Finset.sdiff_subset fun heq ↦
            (Finset.mem_sdiff.mp (heq ▸ hvC')).2 hvB
          have hC'sdiff_mem := (mem_complexMinNonfaces_iff.mp hC'min).2 hC'sdiff
          have hCsub' : C ⊆ (C' \ B) ∪ A := fun z hz ↦ by
            rcases Finset.mem_union.mp (hCsub hz) with hzC' | hzA
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨hzC', fun hzB ↦ Finset.disjoint_left.mp hdisjBC hzB hz⟩)
            · exact Finset.mem_union_right _ hzA
          exact (mem_complexMinNonfaces_iff.mp hCmin).1
            (M.lower hCsub' (mem_complexLink_iff.mp hC'sdiff_mem).2)
        have hBsubC : B ⊆ C := (hMred C hCmin).resolve_right hBC
        exact Or.inl fun z hzB ↦ (Finset.mem_union.mp (hCsub (hBsubC hzB))).resolve_right
          fun hzA ↦ Finset.disjoint_left.mp hdisj hzA hzB
      · rw [Finset.not_disjoint_iff] at hC'A
        obtain ⟨a, haC', haA⟩ := hC'A
        have ha_not : ({a} : Finset ι) ∉ complexLink M A := fun hmem ↦
          Finset.disjoint_left.mp (mem_complexLink_iff.mp hmem).1 (Finset.mem_singleton_self a) haA
        have hC'eq : C' = {a} := by
          by_contra hne
          exact ha_not ((mem_complexMinNonfaces_iff.mp hC'min).2
            (ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr haC') (Ne.symm hne)))
        have hva : v = a := Finset.mem_singleton.mp (hC'eq ▸ hvC')
        exact False.elim (Finset.disjoint_left.mp hdisj (hva ▸ haA) hvB)

/-- **Theorem 4.7**: A nonempty simplicial complex `Δ` (`∅ ∈ Δ`) is a matroid complex iff for all
disjointly supported `a, b : ι →₀ ℕ` with `b ∈ {0, 1}^ι`,
`dim_K T^1_{a - b}(Δ)` equals `0` when `supp(a) ∉ Δ`, `b = 0`, or
`Ñ_{supp(b)}(Δ) ≠ ∅`, and otherwise equals `#C_{link_Δ supp(a)}(supp(b)) - 1`
(if `#supp(b) = 1`) or `#C_{link_Δ supp(a)}(supp(b))` (if `#supp(b) > 1`). -/
theorem isMatroidComplex_iff_forall_finrank_gradedFirstCotangent {ι : Type u} [Finite ι]
    [DecidableEq ι] (K : Type u) [Field K] {Δ : LowerSet (Finset ι)}
    (h0 : (∅ : Finset ι) ∈ Δ) :
    IsMatroidComplex Δ ↔
      ∀ (a b : ι →₀ ℕ), Disjoint a.support b.support → (∀ i, b i ≤ 1) →
        Module.finrank K (gradedFirstCotangent K Δ (degVec a b)) =
          (by
            classical
            exact
              if a.support ∉ Δ ∨ b = 0 ∨ nDelRed b.support Δ ≠ ∅ then
                0
              else if b.support.card = 1 then
                (Nat.card (minNonfacesContaining (complexLink Δ a.support) b.support) - 1)
              else
                Nat.card (minNonfacesContaining (complexLink Δ a.support) b.support)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨fun hΔ a b hdisj hb01 ↦ ?_, fun hformula ↦ ?_⟩
  · by_cases hA : a.support ∉ Δ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hA) h]
      have hsub := subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj
        (fun h ↦ hA h.2.2.1)
      exact Module.finrank_zero_of_subsingleton
    · push Not at hA
      by_cases hb0 : b = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl hb0)) h]
        have hsub := subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj
          (fun h ↦ h.1 hb0)
        exact Module.finrank_zero_of_subsingleton
      · have hB_ne : b.support.Nonempty := Finsupp.support_nonempty_iff.mpr hb0
        have hΛ : IsMatroidComplex (complexLink Δ a.support) := hΔ.link hA
        have hΛ0 : (∅ : Finset ι) ∈ complexLink Δ a.support := ((isMatroidComplex_def _).mp hΛ).1
        have hdim := finrank_gradedFirstCotangent_eq_card_components K Δ hdisj hb0 hb01
        have hred_iff := hΔ.nDelRed_complexLink_eq_empty_iff hA hdisj
        by_cases hredΔ : nDelRed b.support Δ = ∅
        · have hred : nDelRed b.support (complexLink Δ a.support) = ∅ := hred_iff.mpr hredΔ
          have hnot : ¬ (a.support ∉ Δ ∨ b = 0 ∨ nDelRed b.support Δ ≠ ∅) := by
            push Not; exact ⟨hA, hb0, hredΔ⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hdim]
          have hbij_all := ((isMatroidComplex_tfae_connectedComponent hΛ0).out 1 5).mp hΛ
          have hbij := hbij_all hB_ne hred
          have hcard_comp :
              Nat.card
                (subsetGraph (nDel b.support (complexLink Δ a.support))).ConnectedComponent =
              Nat.card (minNonfacesContaining (complexLink Δ a.support) b.support) :=
            (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
          by_cases hB1 : b.support.card = 1
          · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega), hcard_comp]
          · have hBgt : 1 < b.support.card := by
              have hpos : 0 < b.support.card := Finset.card_pos.mpr hB_ne; omega
            rw [ite_eq_left_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), hred]
            have huniv :
                ({c : (subsetGraph (nDel b.support (complexLink Δ a.support))).ConnectedComponent //
                  ∀ F ∈ c.supp, F.1 ∉ (∅ : Set (Finset ι))} : Type _) ≃
                (subsetGraph (nDel b.support (complexLink Δ a.support))).ConnectedComponent :=
              Equiv.subtypeUnivEquiv fun _ _ _ ↦ Set.notMem_empty _
            rw [Nat.card_congr huniv, hcard_comp]
        · have hred : nDelRed b.support (complexLink Δ a.support) ≠ ∅ := by
            intro heq; exact hredΔ (hred_iff.mp heq)
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr hredΔ)) h, hdim]
          have hBgt : 1 < b.support.card := by
            have hpos : 0 < b.support.card := Finset.card_pos.mpr hB_ne
            by_contra hle1
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : b.support.card = 1)
            exact hred (hv ▸ nDelRed_singleton v (complexLink Δ a.support))
          rw [ite_eq_left_iff.mpr (by omega)]
          have hmax_eq := hΛ.maximal_nDel_eq_maximal_nDelRed (Set.nonempty_iff_ne_empty.mpr hred)
          have hemp : IsEmpty
              {c : (subsetGraph (nDel b.support (complexLink Δ a.support))).ConnectedComponent //
                ∀ F ∈ c.supp, F.1 ∉ nDelRed b.support (complexLink Δ a.support)} := by
            refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
            obtain ⟨X₀, hX₀⟩ := c.nonempty_supp
            obtain ⟨Y₀, hY₀_supp, hY₀_max⟩ :=
              Set.Finite.exists_maximalFor id _ (Set.toFinite c.supp) ⟨X₀, hX₀⟩
            have hY₀_maximal :
                Maximal (fun Z ↦ Z ∈ nDel b.support (complexLink Δ a.support)) Y₀.1 := by
              refine ⟨Y₀.2, fun Z hZnDel hYZ ↦ ?_⟩
              by_cases hYZ_eq : Z = Y₀.1
              · exact hYZ_eq ▸ Finset.Subset.rfl
              · have hZ_supp :
                    (⟨Z, hZnDel⟩ : nDel b.support (complexLink Δ a.support)) ∈ c.supp := by
                  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hY₀_supp ⊢
                  rw [← hY₀_supp]
                  exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
                    (subsetGraph_adj.mpr (Or.inr (ssubset_of_subset_of_ne hYZ (Ne.symm hYZ_eq))))
                exact hY₀_max hZ_supp hYZ
            have hY₀_red_max :
                Maximal (fun Z ↦ Z ∈ nDelRed b.support (complexLink Δ a.support)) Y₀.1 := by
              change Y₀.1 ∈
                {Y | Maximal (fun Z ↦ Z ∈ nDelRed b.support (complexLink Δ a.support)) Y}
              rw [← hmax_eq]
              exact hY₀_maximal
            exact hc Y₀ hY₀_supp hY₀_red_max.prop
          exact Nat.card_of_isEmpty
  · refine (isMatroidComplex_iff_forall_finrank_neg_single K h0).mpr fun i ↦ ?_
    have hdisj0 : Disjoint (0 : ι →₀ ℕ).support (Finsupp.single i 1).support := by simp
    have hb01 : ∀ j, Finsupp.single i (1 : ℕ) j ≤ 1 := fun j ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    have hf := hformula 0 (Finsupp.single i 1) hdisj0 hb01
    have hsupp_i : (Finsupp.single i (1 : ℕ)).support = {i} := by simp
    rw [Finsupp.support_zero, hsupp_i,
      complexLink_empty, Finset.card_singleton] at hf
    have hnot : ¬ ((∅ : Finset ι) ∉ Δ ∨ Finsupp.single i (1 : ℕ) = 0 ∨
        nDelRed {i} Δ ≠ ∅) := by
      push Not; exact ⟨h0, by simp, nDelRed_singleton i Δ⟩
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr (by omega)] at hf

end Theorem46AndCorollary47

section Proposition48AndExamples

/-- **Proposition 4.9 (repaired with `B.Nonempty`)**: For a matroid complex `M`, a face `A ∈ M`,
`Λ := link_M A`, and a nonempty face `B ∈ Λ` that is contained in or disjoint from every minimal
nonface of `Λ`, the map `C ↦ C \ B` gives a bijection
`C_Λ(B) ≃ C_{link_Λ B} \ C_{Λ \ B}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def IsMatroidComplex.minNonfacesContainingLinkEquiv
    {ι : Type*} [DecidableEq ι]
    {M : LowerSet (Finset ι)} (_hM : IsMatroidComplex M) {A B : Finset ι}
    (_hA : A ∈ M) (_hB : B ∈ complexLink M A) (hBne : B.Nonempty)
    (hcond : ∀ C ∈ complexMinNonfaces (complexLink M A), B ⊆ C ∨ Disjoint B C) :
    minNonfacesContaining (complexLink M A) B ≃
      ↥(complexMinNonfaces (complexLink (complexLink M A) B) \
        complexMinNonfaces (complexDelete (complexLink M A) B)) :=
  (minNonfacesContainingEquivMinimalNDel hBne hcond).trans
    (Equiv.subtypeEquivRight fun X ↦
      (mem_minimal_nDel_iff_of_mem X).trans
        (Set.ext_iff.mp (minNonfaces_link_inter_delete_eq_sdiff (complexLink M A) B) X))

@[simp, grind =] lemma IsMatroidComplex.minNonfacesContainingLinkEquiv_apply_coe {ι : Type*}
    [DecidableEq ι] {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) {A B : Finset ι}
    (hA : A ∈ M) (hB : B ∈ complexLink M A) (hBne : B.Nonempty)
    (hcond : ∀ C ∈ complexMinNonfaces (complexLink M A), B ⊆ C ∨ Disjoint B C)
    (C : minNonfacesContaining (complexLink M A) B) :
    ((hM.minNonfacesContainingLinkEquiv hA hB hBne hcond C : Finset ι)) = C.1 \ B := rfl

/-- Membership predicate defining `remark49Complex` on `Fin 5`. -/
@[expose, nolint defsWithUnderscore] def remark49Pred (F : Finset (Fin 5)) : Prop :=
  ¬ (({0, 1} : Finset (Fin 5)) ⊆ F) ∧
  ¬ (({0, 2} : Finset (Fin 5)) ⊆ F) ∧
  ¬ (({1, 2, 3} : Finset (Fin 5)) ⊆ F) ∧
  ¬ (({1, 2, 4} : Finset (Fin 5)) ⊆ F) ∧
  ¬ (({0, 3, 4} : Finset (Fin 5)) ⊆ F)

private instance : DecidablePred remark49Pred :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- The simplicial complex on `Fin 5` with minimal nonfaces `{01, 02, 123, 124, 034}`
(Remark 4.10 of `arXiv:2204.05777v1`, shifted from `{1..5}` to `Fin 5`). -/
@[expose, nolint defsWithUnderscore] def remark49Complex : LowerSet (Finset (Fin 5)) where
  carrier := {F : Finset (Fin 5) | remark49Pred F}
  lower' _ _ hGF hF := ⟨fun h ↦ hF.1 (h.trans hGF), fun h ↦ hF.2.1 (h.trans hGF),
    fun h ↦ hF.2.2.1 (h.trans hGF), fun h ↦ hF.2.2.2.1 (h.trans hGF),
    fun h ↦ hF.2.2.2.2 (h.trans hGF)⟩

@[simp] private lemma mem_remark49Complex_iff {F : Finset (Fin 5)} :
    F ∈ remark49Complex ↔ remark49Pred F := Iff.rfl

/-- **Remark 4.10**: Unlike matroid complexes, a non-matroidal simplicial complex can have
`dim_K T^1_{-B}(Δ) ≠ 0` even when some minimal nonface `C ∈ C_Δ` satisfies
`¬ (B ⊆ C ∨ Disjoint B C)`: on `Fin 5`, for `Δ` with minimal nonfaces `{01, 02, 123, 124, 034}`
and `B = {3, 4}`, `C = {1, 2, 3}` neither contains nor is disjoint from `B`, yet
`dim_K T^1_{-B}(Δ) = 1`. -/
theorem remark_4_9_counterexample (K : Type) [Field K] :
    let Δ := remark49Complex
    let B : Finset (Fin 5) := {3, 4}
    complexMinNonfaces Δ = {({0, 1} : Finset (Fin 5)), {0, 2}, {1, 2, 3}, {1, 2, 4}, {0, 3, 4}} ∧
      (∃ C ∈ complexMinNonfaces Δ, ¬ (B ⊆ C ∨ Disjoint B C)) ∧
      Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B))) = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext C
    simp only [mem_complexMinNonfaces_iff, mem_remark49Complex_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    revert C
    decide
  · refine ⟨{1, 2, 3}, ?_, by decide⟩
    simp only [mem_complexMinNonfaces_iff, mem_remark49Complex_iff]
    decide
  · have hdisj0 :
        Disjoint (0 : Fin 5 →₀ ℕ).support (indicatorFinsupp ({3, 4} : Finset (Fin 5))).support := by
      simp
    have hb_ne : indicatorFinsupp ({3, 4} : Finset (Fin 5)) ≠ 0 := by
      rw [← Finsupp.support_nonempty_iff, support_indicatorFinsupp]; decide
    have hb01 : ∀ i, indicatorFinsupp ({3, 4} : Finset (Fin 5)) i ≤ 1 := fun i ↦ by
      rw [indicatorFinsupp_apply]; split_ifs <;> omega
    have hdim := finrank_gradedFirstCotangent_eq_card_components K remark49Complex hdisj0 hb_ne hb01
    rw [Finsupp.support_zero, support_indicatorFinsupp, complexLink_empty,
      ite_eq_left_iff.mpr (by decide)] at hdim
    rw [hdim, Nat.card_eq_one_iff_unique]
    have h0_mem : ({0} : Finset (Fin 5)) ∈ nDel {3, 4} remark49Complex := by
      rw [mem_nDel_iff]; simp only [mem_remark49Complex_iff]; decide
    have h12_red : ({1, 2} : Finset (Fin 5)) ∈ nDelRed {3, 4} remark49Complex := by
      rw [mem_nDelRed_iff, mem_nDel_iff]; simp only [mem_remark49Complex_iff]; decide
    have hnDel_cases : ∀ F ∈ nDel {3, 4} remark49Complex, F = {0} ∨ F = {1, 2} := by
      intro F; rw [mem_nDel_iff]; simp only [mem_remark49Complex_iff]; revert F; decide
    have hnDelRed_cases : ∀ F ∈ nDelRed {3, 4} remark49Complex, F = {1, 2} := by
      intro F
      rw [mem_nDelRed_iff, mem_nDel_iff]
      simp only [mem_remark49Complex_iff]
      revert F
      decide
    have hcomp0_eq : ∀ {F : nDel {3, 4} remark49Complex},
        (subsetGraph (nDel {3, 4} remark49Complex)).connectedComponentMk F =
          (subsetGraph (nDel {3, 4} remark49Complex)).connectedComponentMk ⟨{0}, h0_mem⟩ →
        F = ⟨{0}, h0_mem⟩ := by
      intro F hcomp
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hcomp
      suffices hwalk : ∀ {A B : nDel {3, 4} remark49Complex},
          (subsetGraph (nDel {3, 4} remark49Complex)).Walk A B →
          B = ⟨{0}, h0_mem⟩ → A = ⟨{0}, h0_mem⟩ from hwalk p rfl
      intro A B p
      induction p with
      | nil => exact fun h ↦ h
      | @cons U V W hadj _ ih =>
        intro hW
        have hV_val : V.1 = {0} := congrArg Subtype.val (ih hW)
        rcases hnDel_cases U.1 U.2 with hU0 | hU12
        · exact Subtype.ext hU0
        · exfalso
          rw [subsetGraph_adj, hU12, hV_val] at hadj
          revert hadj; decide
    have huniq_elem : ∀ x :
        {c : (subsetGraph (nDel {3, 4} remark49Complex)).ConnectedComponent //
          ∀ F ∈ c.supp, F.1 ∉ nDelRed {3, 4} remark49Complex},
        x = ⟨(subsetGraph (nDel {3, 4} remark49Complex)).connectedComponentMk ⟨{0}, h0_mem⟩,
          fun F hF_supp hF_red ↦ by
            have hF_eq : F = ⟨{0}, h0_mem⟩ :=
              hcomp0_eq ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hF_supp)
            have hF12 := hnDelRed_cases F.1 hF_red
            rw [congrArg Subtype.val hF_eq] at hF12
            have h0_in : (0 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) :=
              hF12 ▸ Finset.mem_singleton_self 0
            exact absurd h0_in (by decide)⟩ := by
      rintro ⟨c, hc⟩
      apply Subtype.ext
      dsimp only
      obtain ⟨F, hF_supp⟩ := c.nonempty_supp
      have hF_not_red := hc F hF_supp
      rcases hnDel_cases F.1 F.2 with hF0 | hF12
      · rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hF_supp,
          (Subtype.ext hF0 : F = ⟨{0}, h0_mem⟩)]
      · exfalso
        rw [hF12] at hF_not_red
        exact hF_not_red h12_red
    exact ⟨⟨fun a b ↦ (huniq_elem a).trans (huniq_elem b).symm⟩,
      ⟨⟨(subsetGraph (nDel {3, 4} remark49Complex)).connectedComponentMk ⟨{0}, h0_mem⟩,
        fun F hF_supp hF_red ↦ by
          have hF_eq : F = ⟨{0}, h0_mem⟩ :=
            hcomp0_eq ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hF_supp)
          have hF12 := hnDelRed_cases F.1 hF_red
          rw [congrArg Subtype.val hF_eq] at hF12
          have h0_in : (0 : Fin 5) ∈ ({1, 2} : Finset (Fin 5)) := hF12 ▸ Finset.mem_singleton_self 0
          exact absurd h0_in (by decide)⟩⟩⟩

private lemma mem_complexMinNonfaces_complexLink_uniformComplex {n k : ℕ} {A C : Finset (Fin n)}
    (hA : A.card ≤ k) :
    C ∈ complexMinNonfaces (complexLink (uniformComplex (Fin n) k) A) ↔
      (Disjoint C A ∧ C.card = k - A.card + 1) ∨ (∃ w ∈ A, C = {w}) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hA
  simp only [Nat.add_sub_cancel_left]
  rw [mem_complexMinNonfaces_iff]
  refine ⟨fun ⟨hCnot, hCsub⟩ ↦ ?_, ?_⟩
  · by_cases hdisj : Disjoint C A
    · left
      refine ⟨hdisj, ?_⟩
      rw [mem_complexLink_iff, mem_uniformComplex_iff, Finset.card_union_of_disjoint hdisj] at hCnot
      push Not at hCnot
      by_contra hne
      have hCne : C ≠ ∅ := by
        rintro rfl
        have hlt := hCnot (Finset.disjoint_empty_left A)
        simp at hlt
      have hCpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hCne)
      obtain ⟨x, hxC⟩ := Finset.card_pos.mp hCpos
      have hmem := hCsub (Finset.erase_ssubset hxC)
      rw [mem_complexLink_iff, mem_uniformComplex_iff,
        Finset.card_union_of_disjoint (hdisj.mono_left (Finset.erase_subset x C)),
        Finset.card_erase_of_mem hxC] at hmem
      have hle : C.card - 1 + A.card ≤ A.card + d := hmem.2
      have hle1 : C.card - 1 ≤ d := by omega
      have hC_eq : C.card = (C.card - 1) + 1 := (Nat.sub_add_cancel hCpos).symm
      have : C.card ≤ d + 1 := by omega
      have hlt := hCnot hdisj
      omega
    · right
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨w, hwC, hwA⟩ := hdisj
      refine ⟨w, hwA, ?_⟩
      by_contra hne
      have hsub := hCsub
        (ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr hwC) (Ne.symm hne))
      rw [mem_complexLink_iff, Finset.disjoint_singleton_left] at hsub
      exact hsub.1 hwA
  · rintro (⟨hdisj, hcard⟩ | ⟨w, hwA, rfl⟩)
    · refine ⟨fun hmem ↦ ?_, fun D hD ↦ ?_⟩
      · rw [mem_complexLink_iff, mem_uniformComplex_iff,
          Finset.card_union_of_disjoint hdisj] at hmem
        omega
      · rw [mem_complexLink_iff, mem_uniformComplex_iff,
          Finset.card_union_of_disjoint (hdisj.mono_left hD.subset)]
        refine ⟨hdisj.mono_left hD.subset, ?_⟩
        have hlt : D.card < C.card := Finset.card_lt_card hD
        omega
    · refine ⟨fun hmem ↦ ?_, fun D hD ↦ ?_⟩
      · rw [mem_complexLink_iff, Finset.disjoint_singleton_left] at hmem
        exact hmem.1 hwA
      · rw [Finset.ssubset_singleton_iff] at hD; subst hD
        rw [mem_complexLink_iff, mem_uniformComplex_iff]; simp

private lemma uniformComplex_nDelRed_eq_empty_iff {n k : ℕ} (hk : k ≤ n) {A B : Finset (Fin n)}
    (hA : A.card ≤ k) (hB : B.Nonempty) (hAB : Disjoint A B) :
    nDelRed B (complexLink (uniformComplex (Fin n) k) A) = ∅ ↔
      B.card = 1 ∨ k = n - 1 ∨ k = n := by
  rw [nDelRed_eq_empty_iff]
  have hcompl_card : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_eq_left.mpr (Finset.subset_univ A)]
  refine ⟨fun hcond ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hB1, hkn1, hkn⟩
    have hB2 : 2 ≤ B.card := by have := Finset.card_pos.mpr hB; omega
    obtain ⟨v, hvB⟩ := hB
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvB]; omega)
    rw [Finset.mem_erase] at hu
    have hv_compl : v ∈ Finset.univ \ A :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_right.mp hAB hvB⟩
    have hu_compl : u ∈ (Finset.univ \ A).erase v :=
      Finset.mem_erase.mpr ⟨hu.1, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ u, Finset.disjoint_right.mp hAB hu.2⟩⟩
    let S₀ := ((Finset.univ \ A).erase v).erase u
    have hS₀_card : S₀.card = n - A.card - 2 := by
      rw [Finset.card_erase_of_mem hu_compl, Finset.card_erase_of_mem hv_compl, hcompl_card]; omega
    obtain ⟨S, hSS₀, hScard⟩ := Finset.exists_subset_card_eq (by omega : k - A.card ≤ S₀.card)
    have hv_not_S : v ∉ S := fun hvS ↦
      Finset.notMem_erase v _ (Finset.mem_of_mem_erase (hSS₀ hvS))
    have hu_not_S : u ∉ S := fun huS ↦ Finset.notMem_erase u _ (hSS₀ huS)
    let C := insert v S
    have hC_disj : Disjoint C A := by
      rw [Finset.disjoint_left]
      intro x hx hxA
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact (Finset.mem_sdiff.mp hv_compl).2 hxA
      · exact (Finset.mem_sdiff.mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSS₀ hxS)))).2 hxA
    have hC_min : C ∈ complexMinNonfaces (complexLink (uniformComplex (Fin n) k) A) :=
      (mem_complexMinNonfaces_complexLink_uniformComplex hA).mpr
        (Or.inl ⟨hC_disj, by rw [Finset.card_insert_of_notMem hv_not_S, hScard]⟩)
    rcases hcond C hC_min with hBC | hdisjBC
    · rcases Finset.mem_insert.mp (hBC hu.2) with h1 | h2
      · exact hu.1 h1
      · exact hu_not_S h2
    · exact Finset.disjoint_left.mp hdisjBC hvB (Finset.mem_insert_self v S)
  · rintro (hB1 | rfl | rfl) C hCmin
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hB1
      by_cases hvC : v ∈ C
      · exact Or.inl (Finset.singleton_subset_iff.mpr hvC)
      · exact Or.inr (Finset.disjoint_singleton_left.mpr hvC)
    · rcases (mem_complexMinNonfaces_complexLink_uniformComplex hA).mp hCmin with
        ⟨hCA, hCcard⟩ | ⟨w, hwA, rfl⟩
      · left
        have hC_sub : C ⊆ Finset.univ \ A := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hCA hx⟩
        have hB_sub : B ⊆ Finset.univ \ A := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hAB hx⟩
        have hC_eq : C = Finset.univ \ A := Finset.eq_of_subset_of_card_le hC_sub (by omega)
        rwa [hC_eq]
      · exact Or.inr (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hAB hwA))
    · rcases (mem_complexMinNonfaces_complexLink_uniformComplex hA).mp hCmin with
        ⟨hCA, hCcard⟩ | ⟨w, hwA, rfl⟩
      · exfalso
        have hC_sub : C ⊆ Finset.univ \ A := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hCA hx⟩
        have := Finset.card_le_card hC_sub; omega
      · exact Or.inr (Finset.disjoint_singleton_right.mpr (Finset.disjoint_left.mp hAB hwA))

private lemma card_minNonfacesContaining_uniformComplex_card_one {n k : ℕ} {A B : Finset (Fin n)}
    (hA : A.card ≤ k) (hB1 : B.card = 1) (hAB : Disjoint A B) :
    Nat.card (minNonfacesContaining (complexLink (uniformComplex (Fin n) k) A) B) =
      Nat.choose (n - A.card - 1) (k - A.card) := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hB1
  have hvA : v ∉ A := Finset.disjoint_right.mp hAB (Finset.mem_singleton_self v)
  let U := (Finset.univ \ A).erase v
  have hU_card : U.card = n - A.card - 1 := by
    have hv_compl : v ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvA⟩
    rw [Finset.card_erase_of_mem hv_compl, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
      Finset.inter_eq_left.mpr (Finset.subset_univ A)]
  let e : minNonfacesContaining (complexLink (uniformComplex (Fin n) k) A) {v} ≃
      U.powersetCard (k - A.card) :=
    { toFun := fun C ↦ ⟨C.1.erase v, by
        rw [Finset.mem_powersetCard]
        rcases (mem_complexMinNonfaces_complexLink_uniformComplex hA).mp C.2.1 with
          ⟨hCA, hCcard⟩ | ⟨w, hwA, hCw⟩
        · have hvC : v ∈ C.1 := Finset.singleton_subset_iff.mp C.2.2
          refine ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hvC, hCcard]; omega⟩
          rw [Finset.mem_erase] at hx
          exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, Finset.disjoint_left.mp hCA hx.2⟩⟩
        · exfalso
          have hvC : v ∈ C.1 := Finset.singleton_subset_iff.mp C.2.2
          rw [hCw, Finset.mem_singleton] at hvC
          exact hvA (hvC ▸ hwA)⟩
      invFun := fun S ↦ ⟨insert v S.1, by
        have hS := Finset.mem_powersetCard.mp S.2
        have hvS : v ∉ S.1 := fun hv ↦ Finset.notMem_erase v _ (hS.1 hv)
        refine ⟨(mem_complexMinNonfaces_complexLink_uniformComplex hA).mpr (Or.inl ⟨?_, ?_⟩),
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v S.1)⟩
        · rw [Finset.disjoint_left]
          intro x hx hxA
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hvA hxA
          · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase (hS.1 hxS))).2 hxA
        · rw [Finset.card_insert_of_notMem hvS, hS.2]⟩
      left_inv := fun C ↦ Subtype.ext
        (Finset.insert_erase (Finset.singleton_subset_iff.mp C.2.2))
      right_inv := fun S ↦ Subtype.ext
        (Finset.erase_insert fun hv ↦ Finset.notMem_erase v _
          ((Finset.mem_powersetCard.mp S.2).1 hv)) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    hU_card]

/-- **Example 4.11**: Dimension of the multigraded component `T^1_{a - b}(U_n^k)` for the uniform
matroid complex `U_n^k` (`k ≤ n`) on `Fin n`, where `a, b : Fin n →₀ ℕ` have disjoint supports
and `b ∈ {0, 1}^n`. -/
theorem finrank_gradedFirstCotangent_uniformComplex (K : Type) [Field K] {n k : ℕ} (hk : k ≤ n)
    {a b : Fin n →₀ ℕ} (hdisj : Disjoint a.support b.support) (hb01 : ∀ i, b i ≤ 1) :
    Module.finrank K (gradedFirstCotangent K (uniformComplex (Fin n) k) (degVec a b)) =
      if 1 < b.support.card ∧ k = n - 1 ∧ a.support.card ≤ k then
        1
      else if b.support.card = 1 ∧ k < n - 1 ∧ a.support.card + b.support.card ≤ k then
        Nat.choose (n - a.support.card - 1) (n - k - 1) - 1
      else
        0 := by
  classical
  have hmat := isMatroidComplex_uniformComplex (Fin n) k
  rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K
    (empty_mem_uniformComplex k)).mp hmat a b hdisj hb01]
  by_cases hA : a.support.card ≤ k
  · have hA_mem : a.support ∈ uniformComplex (Fin n) k := mem_uniformComplex_iff.mpr hA
    by_cases hb0 : b = 0
    · simp [hb0]
    · have hB_ne : b.support.Nonempty := Finsupp.support_nonempty_iff.mpr hb0
      have hred_iff := hmat.nDelRed_complexLink_eq_empty_iff hA_mem hdisj
      have hAB_le : a.support.card + b.support.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      have hcompl_card : (Finset.univ \ a.support).card = n - a.support.card := by
        rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
          Finset.inter_eq_left.mpr (Finset.subset_univ a.support)]
      by_cases hB1 : b.support.card = 1
      · have hred : nDelRed b.support (uniformComplex (Fin n) k) = ∅ :=
          hred_iff.mp ((uniformComplex_nDelRed_eq_empty_iff hk hA hB_ne hdisj).mpr (Or.inl hB1))
        have hnot : ¬ (a.support ∉ uniformComplex (Fin n) k ∨ b = 0 ∨
            nDelRed b.support (uniformComplex (Fin n) k) ≠ ∅) := by
          push Not; exact ⟨hA_mem, hb0, hred⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr (by omega),
          card_minNonfacesContaining_uniformComplex_card_one hA hB1 hdisj]
        split_ifs with h1 h2
        · omega
        · rw [← Nat.choose_symm (by omega : k - a.support.card ≤ n - a.support.card - 1),
            show n - a.support.card - 1 - (k - a.support.card) = n - k - 1 by omega]
        · by_cases hkn : k = n
          · rw [Nat.choose_eq_zero_of_lt (by omega : n - a.support.card - 1 < k - a.support.card)]
          · rcases (by omega : k - a.support.card = n - a.support.card - 1 ∨
                k - a.support.card = 0) with heq | heq0
            · rw [heq, Nat.choose_self]
            · rw [heq0, Nat.choose_zero_right]
      · have hBgt : 1 < b.support.card := by
          have hpos := Finset.card_pos.mpr hB_ne; omega
        by_cases hkn1 : k = n - 1
        · have hred : nDelRed b.support (uniformComplex (Fin n) k) = ∅ :=
            hred_iff.mp
              ((uniformComplex_nDelRed_eq_empty_iff hk hA hB_ne hdisj).mpr (Or.inr (Or.inl hkn1)))
          have hnot : ¬ (a.support ∉ uniformComplex (Fin n) k ∨ b = 0 ∨
              nDelRed b.support (uniformComplex (Fin n) k) ≠ ∅) := by
            push Not; exact ⟨hA_mem, hb0, hred⟩
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr (by omega)]
          split_ifs with h1
          · rw [Nat.card_eq_one_iff_unique]
            have hU_mem : Finset.univ \ a.support ∈
                minNonfacesContaining (complexLink (uniformComplex (Fin n) k) a.support)
                  b.support :=
              ⟨(mem_complexMinNonfaces_complexLink_uniformComplex hA).mpr
                (Or.inl ⟨Finset.sdiff_disjoint, by omega⟩), fun x hx ↦
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩⟩
            have hC_eq : ∀ C : minNonfacesContaining
                (complexLink (uniformComplex (Fin n) k) a.support) b.support,
                C.1 = Finset.univ \ a.support := by
              intro C
              rcases (mem_complexMinNonfaces_complexLink_uniformComplex hA).mp C.2.1 with
                ⟨hCA, hCcard⟩ | ⟨w, hwA, hCw⟩
              · have hC_sub : C.1 ⊆ Finset.univ \ a.support := fun x hx ↦
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hCA hx⟩
                exact Finset.eq_of_subset_of_card_le hC_sub (by omega)
              · obtain ⟨v, hvB⟩ := hB_ne
                have hvC : v ∈ C.1 := C.2.2 hvB
                rw [hCw, Finset.mem_singleton] at hvC
                exact absurd (hvC ▸ hvB) (Finset.disjoint_left.mp hdisj hwA)
            exact ⟨⟨fun C₁ C₂ ↦ Subtype.ext ((hC_eq C₁).trans (hC_eq C₂).symm)⟩,
              Nonempty.intro ⟨Finset.univ \ a.support, hU_mem⟩⟩
          · exact False.elim (h1 ⟨hBgt, hkn1, hA⟩)
          · exact False.elim (h1 ⟨hBgt, hkn1, hA⟩)
        · by_cases hkn : k = n
          · have hred : nDelRed b.support (uniformComplex (Fin n) k) = ∅ :=
              hred_iff.mp
                ((uniformComplex_nDelRed_eq_empty_iff hk hA hB_ne hdisj).mpr (Or.inr (Or.inr hkn)))
            have hnot : ¬ (a.support ∉ uniformComplex (Fin n) k ∨ b = 0 ∨
                nDelRed b.support (uniformComplex (Fin n) k) ≠ ∅) := by
              push Not; exact ⟨hA_mem, hb0, hred⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr (by omega)]
            have hemp : IsEmpty
                (minNonfacesContaining (complexLink (uniformComplex (Fin n) k) a.support)
                  b.support) := by
              refine ⟨fun C ↦ ?_⟩
              rcases (mem_complexMinNonfaces_complexLink_uniformComplex hA).mp C.2.1 with
                ⟨hCA, hCcard⟩ | ⟨w, hwA, hCw⟩
              · have hC_sub : C.1 ⊆ Finset.univ \ a.support := fun x hx ↦
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hCA hx⟩
                have := Finset.card_le_card hC_sub; omega
              · obtain ⟨v, hvB⟩ := hB_ne
                have hvC : v ∈ C.1 := C.2.2 hvB
                rw [hCw, Finset.mem_singleton] at hvC
                exact absurd (hvC ▸ hvB) (Finset.disjoint_left.mp hdisj hwA)
            rw [Nat.card_of_isEmpty]
            split_ifs <;> omega
          · have hred_ne :
                nDelRed b.support (uniformComplex (Fin n) k) ≠ ∅ := by
              intro hred
              rcases (uniformComplex_nDelRed_eq_empty_iff hk hA hB_ne hdisj).mp
                (hred_iff.mpr hred) with h1 | h2 | h3 <;> omega
            rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr hred_ne)) h]
            simp [hkn1, show b.support.card ≠ 1 by omega]
  · have hA_not : a.support ∉ uniformComplex (Fin n) k := fun hm ↦
      hA (mem_uniformComplex_iff.mp hm)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hA_not) h]
    simp [hA, show ¬ (a.support.card + b.support.card ≤ k) by omega]

end Proposition48AndExamples

end Papers.arxiv_2204_05777
