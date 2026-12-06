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

public import Papers.arxiv_2204_05777.GradedRigidity

/-!
# Simplicial Join Decomposition of First Cotangent Cohomology

Formalizes the Altmann–Christophersen join decomposition results (`[AC16, Proposition 2.3]` and
`[AC16, Corollary 2.4]`) used in Section 5 of `arXiv:2204.05777v1` (`BC_T1forMatroids.tex`).

## Main results

- `complexLink_complexSumJoin`, `complexMinNonfaces_complexSumJoin`: link and minimal-nonface
  decompositions of the simplicial join `Δ₁ * Δ₂`.
- `subsingleton_gradedFirstCotangent_complexSumJoin_of_mixed`,
  `finrank_gradedFirstCotangent_complexSumJoin_inl`,
  `finrank_gradedFirstCotangent_complexSumJoin_inr`: multigraded dimension formulas for
  `T^1_{a - b}(Δ₁ * Δ₂)` (`[AC16, Corollary 2.4]`).
- `isAlgebraicallyRigid_complexSumJoin_iff`: for nonempty complexes (`∅ ∈ Δ₁`, `∅ ∈ Δ₂`),
  `Δ₁ * Δ₂` is algebraically rigid iff both `Δ₁` and `Δ₂` are algebraically rigid
  (`[AC16, Proposition 2.3]`).
-/

public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

/-! ### 2. Simplicial join combinatorics (`complexSumJoin`) -/

section SimplicialJoinCombinatorics

variable {ι₁ ι₂ : Type*}

private lemma disjoint_disjSum_iff
    (A : Finset (ι₁ ⊕ ι₂)) (B₁ : Finset ι₁) (B₂ : Finset ι₂) :
    Disjoint A (B₁.disjSum B₂) ↔
      Disjoint (A.preimage Sum.inl Sum.inl_injective.injOn) B₁ ∧
      Disjoint (A.preimage Sum.inr Sum.inr_injective.injOn) B₂ := by
  simp only [Finset.disjoint_left, Finset.mem_preimage, Finset.mem_disjSum]
  refine ⟨fun h ↦ ⟨fun x hxA hx1 ↦ h hxA (Or.inl ⟨x, hx1, rfl⟩),
      fun y hyA hy2 ↦ h hyA (Or.inr ⟨y, hy2, rfl⟩)⟩,
    fun ⟨h1, h2⟩ z hzA hzB ↦ ?_⟩
  rcases hzB with ⟨x, hx1, rfl⟩ | ⟨y, hy2, rfl⟩
  · exact h1 hzA hx1
  · exact h2 hzA hy2

/-- Link of a disjoint-sum face `F₁.disjSum F₂` in `Δ₁ * Δ₂` equals
`(link_{Δ₁} F₁) * (link_{Δ₂} F₂)`. -/
theorem complexLink_complexSumJoin [DecidableEq ι₁] [DecidableEq ι₂]
    (Δ₁ : LowerSet (Finset ι₁)) (Δ₂ : LowerSet (Finset ι₂))
    (F₁ : Finset ι₁) (F₂ : Finset ι₂) :
    complexLink (complexSumJoin Δ₁ Δ₂) (F₁.disjSum F₂) =
      complexSumJoin (complexLink Δ₁ F₁) (complexLink Δ₂ F₂) := by
  ext A
  change A ∈ complexLink (complexSumJoin Δ₁ Δ₂) (F₁.disjSum F₂) ↔
    A ∈ complexSumJoin (complexLink Δ₁ F₁) (complexLink Δ₂ F₂)
  rw [mem_complexLink_iff, mem_complexSumJoin_iff, mem_complexSumJoin_iff,
    mem_complexLink_iff, mem_complexLink_iff, disjoint_disjSum_iff]
  have hpre_inl : (A ∪ F₁.disjSum F₂).preimage Sum.inl Sum.inl_injective.injOn =
      A.preimage Sum.inl Sum.inl_injective.injOn ∪ F₁ := by ext x; simp
  have hpre_inr : (A ∪ F₁.disjSum F₂).preimage Sum.inr Sum.inr_injective.injOn =
      A.preimage Sum.inr Sum.inr_injective.injOn ∪ F₂ := by ext y; simp
  rw [hpre_inl, hpre_inr]
  tauto

/-- Minimal nonfaces of `Δ₁ * Δ₂` (for `∅ ∈ Δ₁`, `∅ ∈ Δ₂`) are the embedded minimal nonfaces of
`Δ₁` and `Δ₂`. -/
theorem complexMinNonfaces_complexSumJoin
    {Δ₁ : LowerSet (Finset ι₁)} {Δ₂ : LowerSet (Finset ι₂)}
    (h0₁ : (∅ : Finset ι₁) ∈ Δ₁) (h0₂ : (∅ : Finset ι₂) ∈ Δ₂) :
    complexMinNonfaces (complexSumJoin Δ₁ Δ₂) =
      (·.map Function.Embedding.inl) '' complexMinNonfaces Δ₁ ∪
        (·.map Function.Embedding.inr) '' complexMinNonfaces Δ₂ := by
  ext C
  simp only [mem_complexMinNonfaces_iff, mem_complexSumJoin_iff, Set.mem_union,
    Set.mem_image, not_and_or]
  let emb₁ : ι₁ ↪ ι₁ ⊕ ι₂ := Function.Embedding.inl
  let emb₂ : ι₂ ↪ ι₁ ⊕ ι₂ := Function.Embedding.inr
  refine ⟨fun ⟨hnot, hsub⟩ ↦ ?_, ?_⟩
  · rcases hnot with h1 | h2
    · left
      let C₁ := C.preimage Sum.inl Sum.inl_injective.injOn
      have hC_eq : C = C₁.map emb₁ := by
        by_contra hne
        have hsub₁ : C₁.map emb₁ ⊆ C := by
          intro z hz; rw [Finset.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
          exact Finset.mem_preimage.mp hx
        have hlt : C₁.map emb₁ ⊂ C := ssubset_of_subset_of_ne hsub₁ (Ne.symm hne)
        have hmem := (hsub hlt).1
        have hpre : (C₁.map emb₁).preimage Sum.inl Sum.inl_injective.injOn = C₁ := by
          ext x; simp [emb₁]
        rw [hpre] at hmem; exact h1 hmem
      refine ⟨C₁, ⟨h1, fun D₁ hD₁ ↦ ?_⟩, hC_eq.symm⟩
      have hD_lt : D₁.map emb₁ ⊂ C := by rw [hC_eq]; exact Finset.map_ssubset_map.mpr hD₁
      have hmem := (hsub hD_lt).1
      have hpre : (D₁.map emb₁).preimage Sum.inl Sum.inl_injective.injOn = D₁ := by
        ext x; simp [emb₁]
      rwa [hpre] at hmem
    · right
      let C₂ := C.preimage Sum.inr Sum.inr_injective.injOn
      have hC_eq : C = C₂.map emb₂ := by
        by_contra hne
        have hsub₂ : C₂.map emb₂ ⊆ C := by
          intro z hz; rw [Finset.mem_map] at hz; obtain ⟨y, hy, rfl⟩ := hz
          exact Finset.mem_preimage.mp hy
        have hlt : C₂.map emb₂ ⊂ C := ssubset_of_subset_of_ne hsub₂ (Ne.symm hne)
        have hmem := (hsub hlt).2
        have hpre : (C₂.map emb₂).preimage Sum.inr Sum.inr_injective.injOn = C₂ := by
          ext y; simp [emb₂]
        rw [hpre] at hmem; exact h2 hmem
      refine ⟨C₂, ⟨h2, fun D₂ hD₂ ↦ ?_⟩, hC_eq.symm⟩
      have hD_lt : D₂.map emb₂ ⊂ C := by rw [hC_eq]; exact Finset.map_ssubset_map.mpr hD₂
      have hmem := (hsub hD_lt).2
      have hpre : (D₂.map emb₂).preimage Sum.inr Sum.inr_injective.injOn = D₂ := by
        ext y; simp [emb₂]
      rwa [hpre] at hmem
  · rintro (⟨C₁, ⟨hC₁, hsub₁⟩, rfl⟩ | ⟨C₂, ⟨hC₂, hsub₂⟩, rfl⟩)
    · have hpre : (C₁.map emb₁).preimage Sum.inl Sum.inl_injective.injOn = C₁ := by
        ext x; simp [emb₁]
      refine ⟨Or.inl (by rw [hpre]; exact hC₁), fun D hD ↦ ?_⟩
      have hD_sub : ∀ z ∈ D, ∃ x ∈ C₁, Sum.inl x = z := fun z hz ↦ by
        simpa [emb₁] using hD.subset hz
      have hD_eq : D = (D.preimage Sum.inl Sum.inl_injective.injOn).map emb₁ := by
        ext z; simp only [Finset.mem_map, Finset.mem_preimage, emb₁, Function.Embedding.inl_apply]
        refine ⟨fun hz ↦ ?_, fun ⟨x, hx, hxz⟩ ↦ hxz ▸ hx⟩
        obtain ⟨x, _, rfl⟩ := hD_sub z hz; exact ⟨x, hz, rfl⟩
      have hD_lt : D.preimage Sum.inl Sum.inl_injective.injOn ⊂ C₁ := by
        rw [← Finset.map_ssubset_map (f := emb₁), ← hD_eq]; exact hD
      have hD_inr : D.preimage Sum.inr Sum.inr_injective.injOn = ∅ := by
        ext y; simp only [Finset.mem_preimage, Finset.notMem_empty, iff_false]
        intro hy; obtain ⟨_, _, hEq⟩ := hD_sub (Sum.inr y) hy; cases hEq
      exact ⟨hsub₁ hD_lt, hD_inr ▸ h0₂⟩
    · have hpre : (C₂.map emb₂).preimage Sum.inr Sum.inr_injective.injOn = C₂ := by
        ext y; simp [emb₂]
      refine ⟨Or.inr (by rw [hpre]; exact hC₂), fun D hD ↦ ?_⟩
      have hD_sub : ∀ z ∈ D, ∃ y ∈ C₂, Sum.inr y = z := fun z hz ↦ by
        simpa [emb₂] using hD.subset hz
      have hD_eq : D = (D.preimage Sum.inr Sum.inr_injective.injOn).map emb₂ := by
        ext z; simp only [Finset.mem_map, Finset.mem_preimage, emb₂, Function.Embedding.inr_apply]
        refine ⟨fun hz ↦ ?_, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ hy⟩
        obtain ⟨y, _, rfl⟩ := hD_sub z hz; exact ⟨y, hz, rfl⟩
      have hD_lt : D.preimage Sum.inr Sum.inr_injective.injOn ⊂ C₂ := by
        rw [← Finset.map_ssubset_map (f := emb₂), ← hD_eq]; exact hD
      have hD_inl : D.preimage Sum.inl Sum.inl_injective.injOn = ∅ := by
        ext x; simp only [Finset.mem_preimage, Finset.notMem_empty, iff_false]
        intro hx; obtain ⟨_, _, hEq⟩ := hD_sub (Sum.inl x) hx; cases hEq
      exact ⟨hD_inl ▸ h0₁, hsub₂ hD_lt⟩

lemma mem_nDel_complexSumJoin_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    {B₁ : Finset ι₁} {B₂ : Finset ι₂} {F : Finset (ι₁ ⊕ ι₂)} :
    F ∈ nDel (B₁.disjSum B₂) (complexSumJoin Λ₁ Λ₂) ↔
      (F.preimage Sum.inl Sum.inl_injective.injOn ∈ nDel B₁ Λ₁ ∧
        F.preimage Sum.inr Sum.inr_injective.injOn ∈ Λ₂ ∧
        Disjoint (F.preimage Sum.inr Sum.inr_injective.injOn) B₂) ∨
      (F.preimage Sum.inl Sum.inl_injective.injOn ∈ Λ₁ ∧
        Disjoint (F.preimage Sum.inl Sum.inl_injective.injOn) B₁ ∧
        F.preimage Sum.inr Sum.inr_injective.injOn ∈ nDel B₂ Λ₂) := by
  simp only [mem_nDel_iff, mem_complexSumJoin_iff, disjoint_disjSum_iff]
  have hpre_inl : (F ∪ B₁.disjSum B₂).preimage Sum.inl Sum.inl_injective.injOn =
      F.preimage Sum.inl Sum.inl_injective.injOn ∪ B₁ := by ext x; simp
  have hpre_inr : (F ∪ B₁.disjSum B₂).preimage Sum.inr Sum.inr_injective.injOn =
      F.preimage Sum.inr Sum.inr_injective.injOn ∪ B₂ := by ext y; simp
  rw [hpre_inl, hpre_inr]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨hd1, hd2⟩, hnot⟩
    by_cases hu1 : F.preimage Sum.inl Sum.inl_injective.injOn ∪ B₁ ∈ Λ₁
    · exact Or.inr ⟨h1, hd1, h2, hd2, fun hu2 ↦ hnot ⟨hu1, hu2⟩⟩
    · exact Or.inl ⟨⟨h1, hd1, hu1⟩, h2, hd2⟩
  · rintro (⟨⟨h1, hd1, hu1⟩, h2, hd2⟩ | ⟨h1, hd1, ⟨h2, hd2, hu2⟩⟩)
    · exact ⟨⟨h1, h2⟩, ⟨hd1, hd2⟩, fun ⟨hu1', _⟩ ↦ hu1 hu1'⟩
    · exact ⟨⟨h1, h2⟩, ⟨hd1, hd2⟩, fun ⟨_, hu2'⟩ ↦ hu2 hu2'⟩

lemma nDelRed_eq_nDel_complexSumJoin_of_nonempty [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    {B₁ : Finset ι₁} {B₂ : Finset ι₂} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) :
    nDelRed (B₁.disjSum B₂) (complexSumJoin Λ₁ Λ₂) =
      nDel (B₁.disjSum B₂) (complexSumJoin Λ₁ Λ₂) := by
  ext F
  refine ⟨fun h ↦ h.1, fun hF ↦ ⟨hF, ?_⟩⟩
  rcases mem_nDel_complexSumJoin_iff.mp hF with ⟨hF₁, _, _⟩ | ⟨_, _, hF₂⟩
  · refine ⟨B₁.disjSum (∅ : Finset ι₂), ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.disjSum_mono Finset.Subset.rfl (Finset.empty_subset B₂), fun heq ↦ ?_⟩
      obtain ⟨y, hy⟩ := hB₂
      have hmem : Sum.inr y ∈ B₁.disjSum B₂ := Finset.mem_disjSum.mpr (Or.inr ⟨y, hy, rfl⟩)
      rw [← heq] at hmem; simp at hmem
    · rw [mem_complexSumJoin_iff]
      have hpre_inl : (F ∪ B₁.disjSum (∅ : Finset ι₂)).preimage Sum.inl Sum.inl_injective.injOn =
          F.preimage Sum.inl Sum.inl_injective.injOn ∪ B₁ := by ext x; simp
      rw [hpre_inl]; exact fun ⟨h1, _⟩ ↦ hF₁.2.2 h1
  · refine ⟨(∅ : Finset ι₁).disjSum B₂, ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.disjSum_mono (Finset.empty_subset B₁) Finset.Subset.rfl, fun heq ↦ ?_⟩
      obtain ⟨x, hx⟩ := hB₁
      have hmem : Sum.inl x ∈ B₁.disjSum B₂ := Finset.mem_disjSum.mpr (Or.inl ⟨x, hx, rfl⟩)
      rw [← heq] at hmem; simp at hmem
    · rw [mem_complexSumJoin_iff]
      have hpre_inr : (F ∪ (∅ : Finset ι₁).disjSum B₂).preimage Sum.inr Sum.inr_injective.injOn =
          F.preimage Sum.inr Sum.inr_injective.injOn ∪ B₂ := by ext y; simp
      rw [hpre_inr]; exact fun ⟨_, h2⟩ ↦ hF₂.2.2 h2

lemma mem_nDel_complexSumJoin_disjSum_empty_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    {B₁ : Finset ι₁} {F : Finset (ι₁ ⊕ ι₂)} :
    F ∈ nDel (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂) ↔
      F.preimage Sum.inl Sum.inl_injective.injOn ∈ nDel B₁ Λ₁ ∧
      F.preimage Sum.inr Sum.inr_injective.injOn ∈ Λ₂ := by
  rw [mem_nDel_complexSumJoin_iff]
  simp only [nDel_empty, Set.mem_empty_iff_false, and_false, or_false,
    Finset.disjoint_empty_right, and_true]

lemma mem_nDelRed_complexSumJoin_disjSum_empty_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    {B₁ : Finset ι₁} {F : Finset (ι₁ ⊕ ι₂)} :
    F ∈ nDelRed (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂) ↔
      F.preimage Sum.inl Sum.inl_injective.injOn ∈ nDelRed B₁ Λ₁ ∧
      F.preimage Sum.inr Sum.inr_injective.injOn ∈ Λ₂ := by
  simp only [mem_nDelRed_iff, mem_nDel_complexSumJoin_disjSum_empty_iff, mem_complexSumJoin_iff]
  refine ⟨fun ⟨⟨hF₁, hF₂⟩, B', hB'sub, hFB'⟩ ↦ ?_,
    fun ⟨⟨hF₁, B₁', hB₁'sub, hF₁B₁'⟩, hF₂⟩ ↦ ?_⟩
  · let B₁' := B'.preimage Sum.inl Sum.inl_injective.injOn
    have hB'_eq : B' = B₁'.disjSum (∅ : Finset ι₂) := by
      ext z; cases z with
      | inl x => simp [B₁']
      | inr y =>
        simp only [Finset.disjSum_empty, Finset.mem_map, Function.Embedding.inl_apply,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro hy
        have hmem := hB'sub.subset hy
        rw [Finset.mem_disjSum] at hmem
        rcases hmem with ⟨_, _, hEq⟩ | ⟨_, hy', _⟩
        · cases hEq
        · exact Finset.notMem_empty _ hy'
    have hB₁'_lt : B₁' ⊂ B₁ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx ↦ ?_, fun heq ↦ hB'sub.ne (hB'_eq.trans (by rw [heq]))⟩
      have hmem : Sum.inl x ∈ B₁.disjSum (∅ : Finset ι₂) :=
        hB'sub.subset (Finset.mem_preimage.mp hx)
      simpa using hmem
    have hpre_inl : (F ∪ B').preimage Sum.inl Sum.inl_injective.injOn =
        F.preimage Sum.inl Sum.inl_injective.injOn ∪ B₁' := by ext x; simp [B₁']
    have hpre_inr : (F ∪ B').preimage Sum.inr Sum.inr_injective.injOn =
        F.preimage Sum.inr Sum.inr_injective.injOn := by
      ext y; simp only [Finset.mem_preimage, Finset.mem_union, or_iff_left_iff_imp]
      intro hy
      have hmem := hB'sub.subset hy
      rw [Finset.mem_disjSum] at hmem
      rcases hmem with ⟨_, _, hEq⟩ | ⟨_, hy', _⟩
      · cases hEq
      · exact False.elim (Finset.notMem_empty _ hy')
    rw [hpre_inl, hpre_inr] at hFB'
    exact ⟨⟨hF₁, B₁', hB₁'_lt, fun h1 ↦ hFB' ⟨h1, hF₂⟩⟩, hF₂⟩
  · refine ⟨⟨hF₁, hF₂⟩, B₁'.disjSum (∅ : Finset ι₂), ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.disjSum_mono hB₁'sub.subset Finset.Subset.rfl, fun heq ↦ hB₁'sub.ne ?_⟩
      ext x; have hx := Finset.ext_iff.mp heq (Sum.inl x); simpa using hx
    · have hpre_inl : (F ∪ B₁'.disjSum (∅ : Finset ι₂)).preimage Sum.inl Sum.inl_injective.injOn =
          F.preimage Sum.inl Sum.inl_injective.injOn ∪ B₁' := by ext x; simp
      rw [hpre_inl]; exact fun ⟨h1, _⟩ ↦ hF₁B₁' h1

lemma mem_nDel_complexSumJoin_empty_disjSum_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    {B₂ : Finset ι₂} {F : Finset (ι₁ ⊕ ι₂)} :
    F ∈ nDel ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂) ↔
      F.preimage Sum.inl Sum.inl_injective.injOn ∈ Λ₁ ∧
      F.preimage Sum.inr Sum.inr_injective.injOn ∈ nDel B₂ Λ₂ := by
  rw [mem_nDel_complexSumJoin_iff]
  simp only [nDel_empty, Set.mem_empty_iff_false, false_and, false_or,
    Finset.disjoint_empty_right, true_and]

lemma mem_nDelRed_complexSumJoin_empty_disjSum_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    {B₂ : Finset ι₂} {F : Finset (ι₁ ⊕ ι₂)} :
    F ∈ nDelRed ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂) ↔
      F.preimage Sum.inl Sum.inl_injective.injOn ∈ Λ₁ ∧
      F.preimage Sum.inr Sum.inr_injective.injOn ∈ nDelRed B₂ Λ₂ := by
  simp only [mem_nDelRed_iff, mem_nDel_complexSumJoin_empty_disjSum_iff, mem_complexSumJoin_iff]
  refine ⟨fun ⟨⟨hF₁, hF₂⟩, B', hB'sub, hFB'⟩ ↦ ?_,
    fun ⟨hF₁, ⟨hF₂, B₂', hB₂'sub, hF₂B₂'⟩⟩ ↦ ?_⟩
  · let B₂' := B'.preimage Sum.inr Sum.inr_injective.injOn
    have hB'_eq : B' = (∅ : Finset ι₁).disjSum B₂' := by
      ext z; cases z with
      | inl x =>
        simp only [Finset.empty_disjSum, Finset.mem_map, Function.Embedding.inr_apply,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro hx
        have hmem := hB'sub.subset hx
        rw [Finset.mem_disjSum] at hmem
        rcases hmem with ⟨_, hx', _⟩ | ⟨_, _, hEq⟩
        · exact Finset.notMem_empty _ hx'
        · cases hEq
      | inr y => simp [B₂']
    have hB₂'_lt : B₂' ⊂ B₂ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun y hy ↦ ?_, fun heq ↦ hB'sub.ne (hB'_eq.trans (by rw [heq]))⟩
      have hmem : Sum.inr y ∈ (∅ : Finset ι₁).disjSum B₂ :=
        hB'sub.subset (Finset.mem_preimage.mp hy)
      simpa using hmem
    have hpre_inl : (F ∪ B').preimage Sum.inl Sum.inl_injective.injOn =
        F.preimage Sum.inl Sum.inl_injective.injOn := by
      ext x; simp only [Finset.mem_preimage, Finset.mem_union, or_iff_left_iff_imp]
      intro hx
      have hmem := hB'sub.subset hx
      rw [Finset.mem_disjSum] at hmem
      rcases hmem with ⟨_, hx', _⟩ | ⟨_, _, hEq⟩
      · exact False.elim (Finset.notMem_empty _ hx')
      · cases hEq
    have hpre_inr : (F ∪ B').preimage Sum.inr Sum.inr_injective.injOn =
        F.preimage Sum.inr Sum.inr_injective.injOn ∪ B₂' := by ext y; simp [B₂']
    rw [hpre_inl, hpre_inr] at hFB'
    exact ⟨hF₁, ⟨hF₂, B₂', hB₂'_lt, fun h2 ↦ hFB' ⟨hF₁, h2⟩⟩⟩
  · refine ⟨⟨hF₁, hF₂⟩, (∅ : Finset ι₁).disjSum B₂', ?_, ?_⟩
    · rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.disjSum_mono Finset.Subset.rfl hB₂'sub.subset, fun heq ↦ hB₂'sub.ne ?_⟩
      ext y; have hy := Finset.ext_iff.mp heq (Sum.inr y); simpa using hy
    · have hpre_inr : (F ∪ (∅ : Finset ι₁).disjSum B₂').preimage Sum.inr Sum.inr_injective.injOn =
          F.preimage Sum.inr Sum.inr_injective.injOn ∪ B₂' := by ext y; simp
      rw [hpre_inr]; exact fun ⟨_, h2⟩ ↦ hF₂B₂' h2

lemma disjSum_empty_mem_nDel {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    [DecidableEq ι₁] [DecidableEq ι₂] (h0₂ : (∅ : Finset ι₂) ∈ Λ₂) {B₁ F₁ : Finset ι₁}
    (hF₁ : F₁ ∈ nDel B₁ Λ₁) :
    F₁.disjSum (∅ : Finset ι₂) ∈ nDel (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂) := by
  rw [mem_nDel_complexSumJoin_disjSum_empty_iff]
  have hpre₁ : (F₁.disjSum (∅ : Finset ι₂)).preimage Sum.inl Sum.inl_injective.injOn = F₁ := by
    ext x; simp
  have hpre₂ : (F₁.disjSum (∅ : Finset ι₂)).preimage Sum.inr Sum.inr_injective.injOn = ∅ := by
    ext y; simp
  rw [hpre₁, hpre₂]; exact ⟨hF₁, h0₂⟩

lemma empty_disjSum_mem_nDel {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    [DecidableEq ι₁] [DecidableEq ι₂] (h0₁ : (∅ : Finset ι₁) ∈ Λ₁) {B₂ F₂ : Finset ι₂}
    (hF₂ : F₂ ∈ nDel B₂ Λ₂) :
    (∅ : Finset ι₁).disjSum F₂ ∈ nDel ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂) := by
  rw [mem_nDel_complexSumJoin_empty_disjSum_iff]
  have hpre₁ : ((∅ : Finset ι₁).disjSum F₂).preimage Sum.inl Sum.inl_injective.injOn = ∅ := by
    ext x; simp
  have hpre₂ : ((∅ : Finset ι₁).disjSum F₂).preimage Sum.inr Sum.inr_injective.injOn = F₂ := by
    ext y; simp
  rw [hpre₁, hpre₂]; exact ⟨h0₁, hF₂⟩

/-- Connected-component equivalence between `subsetGraph (nDel B₁ Λ₁)` and
`subsetGraph (nDel (B₁.disjSum ∅) (complexSumJoin Λ₁ Λ₂))` when `∅ ∈ Λ₂`. -/
@[nolint defsWithUnderscore]
noncomputable def subsetGraphConnectedComponentEquivInl [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    (h0₂ : (∅ : Finset ι₂) ∈ Λ₂) (B₁ : Finset ι₁) :
    (subsetGraph (nDel B₁ Λ₁)).ConnectedComponent ≃
      (subsetGraph
        (nDel (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂))).ConnectedComponent where
  toFun := Quot.lift
    (fun F₁ : nDel B₁ Λ₁ ↦
      (subsetGraph (nDel (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂))).connectedComponentMk
        ⟨F₁.1.disjSum (∅ : Finset ι₂), disjSum_empty_mem_nDel h0₂ F₁.2⟩)
    (fun _ _ hr ↦ by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        refine Eq.trans ?_ ih
        apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        rw [subsetGraph_adj] at hadj ⊢
        rcases hadj with hlt | hgt
        · left; exact Finset.disjSum_ssubset_disjSum_of_ssubset_of_subset hlt Finset.Subset.rfl
        · right; exact Finset.disjSum_ssubset_disjSum_of_ssubset_of_subset hgt Finset.Subset.rfl)
  invFun := Quot.lift
    (fun F : nDel (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂) ↦
      (subsetGraph (nDel B₁ Λ₁)).connectedComponentMk
        ⟨F.1.preimage Sum.inl Sum.inl_injective.injOn,
          (mem_nDel_complexSumJoin_disjSum_empty_iff.mp F.2).1⟩)
    (fun _ _ hr ↦ by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        refine Eq.trans ?_ ih
        rw [subsetGraph_adj] at hadj
        rcases hadj with hlt | hgt
        · exact connectedComponentMk_subsetGraph_eq_of_subset fun _ hx ↦ by
            rw [Finset.mem_preimage] at hx ⊢; exact hlt.subset hx
        · exact (connectedComponentMk_subsetGraph_eq_of_subset fun _ hx ↦ by
            rw [Finset.mem_preimage] at hx ⊢; exact hgt.subset hx).symm)
  left_inv c₁ := c₁.ind fun F₁ ↦
    congrArg (subsetGraph (nDel B₁ Λ₁)).connectedComponentMk (Subtype.ext (by ext x; simp))
  right_inv c := c.ind fun F ↦ connectedComponentMk_subsetGraph_eq_of_subset fun z hz ↦ by
    simp only [Finset.mem_disjSum, Finset.mem_preimage, Finset.notMem_empty] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨_, hy, _⟩
    · exact hx
    · exact hy.elim

lemma subsetGraphConnectedComponentEquivInl_avoids_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    (h0₂ : (∅ : Finset ι₂) ∈ Λ₂) (B₁ : Finset ι₁)
    (c₁ : (subsetGraph (nDel B₁ Λ₁)).ConnectedComponent) :
    (∀ F ∈ (subsetGraphConnectedComponentEquivInl h0₂ B₁ c₁).supp,
      F.1 ∉ nDelRed (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂)) ↔
    (∀ F₁ ∈ c₁.supp, F₁.1 ∉ nDelRed B₁ Λ₁) := by
  refine c₁.ind fun F₁ ↦ ⟨fun h F₁' hF₁' hred₁ ↦ ?_, fun h F hF hred ↦ ?_⟩
  · let F' : nDel (B₁.disjSum (∅ : Finset ι₂)) (complexSumJoin Λ₁ Λ₂) :=
      ⟨F₁'.1.disjSum (∅ : Finset ι₂), disjSum_empty_mem_nDel h0₂ F₁'.2⟩
    refine h F' (congrArg (subsetGraphConnectedComponentEquivInl h0₂ B₁) hF₁') ?_
    rw [mem_nDelRed_complexSumJoin_disjSum_empty_iff]
    have hpre₁ : F'.1.preimage Sum.inl Sum.inl_injective.injOn = F₁'.1 := by ext x; simp [F']
    have hpre₂ : F'.1.preimage Sum.inr Sum.inr_injective.injOn = ∅ := by ext y; simp [F']
    rw [hpre₁, hpre₂]; exact ⟨hred₁, h0₂⟩
  · let F₁' : nDel B₁ Λ₁ :=
      ⟨F.1.preimage Sum.inl Sum.inl_injective.injOn,
        (mem_nDel_complexSumJoin_disjSum_empty_iff.mp F.2).1⟩
    have hF₁'mem : F₁' ∈ ((subsetGraph (nDel B₁ Λ₁)).connectedComponentMk F₁).supp := by
      have hinv := congrArg (subsetGraphConnectedComponentEquivInl h0₂ B₁).symm hF
      rwa [Equiv.symm_apply_apply] at hinv
    exact h F₁' hF₁'mem (mem_nDelRed_complexSumJoin_disjSum_empty_iff.mp hred).1

/-- Connected-component equivalence between `subsetGraph (nDel B₂ Λ₂)` and
`subsetGraph (nDel (∅.disjSum B₂) (complexSumJoin Λ₁ Λ₂))` when `∅ ∈ Λ₁`. -/
@[nolint defsWithUnderscore]
noncomputable def subsetGraphConnectedComponentEquivInr [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    (h0₁ : (∅ : Finset ι₁) ∈ Λ₁) (B₂ : Finset ι₂) :
    (subsetGraph (nDel B₂ Λ₂)).ConnectedComponent ≃
      (subsetGraph
        (nDel ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂))).ConnectedComponent where
  toFun := Quot.lift
    (fun F₂ : nDel B₂ Λ₂ ↦
      (subsetGraph (nDel ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂))).connectedComponentMk
        ⟨(∅ : Finset ι₁).disjSum F₂.1, empty_disjSum_mem_nDel h0₁ F₂.2⟩)
    (fun _ _ hr ↦ by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        refine Eq.trans ?_ ih
        apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        rw [subsetGraph_adj] at hadj ⊢
        rcases hadj with hlt | hgt
        · left; exact Finset.disjSum_ssubset_disjSum_of_subset_of_ssubset Finset.Subset.rfl hlt
        · right; exact Finset.disjSum_ssubset_disjSum_of_subset_of_ssubset Finset.Subset.rfl hgt)
  invFun := Quot.lift
    (fun F : nDel ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂) ↦
      (subsetGraph (nDel B₂ Λ₂)).connectedComponentMk
        ⟨F.1.preimage Sum.inr Sum.inr_injective.injOn,
          (mem_nDel_complexSumJoin_empty_disjSum_iff.mp F.2).2⟩)
    (fun _ _ hr ↦ by
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        refine Eq.trans ?_ ih
        rw [subsetGraph_adj] at hadj
        rcases hadj with hlt | hgt
        · exact connectedComponentMk_subsetGraph_eq_of_subset fun _ hy ↦ by
            rw [Finset.mem_preimage] at hy ⊢; exact hlt.subset hy
        · exact (connectedComponentMk_subsetGraph_eq_of_subset fun _ hy ↦ by
            rw [Finset.mem_preimage] at hy ⊢; exact hgt.subset hy).symm)
  left_inv c₂ := c₂.ind fun F₂ ↦
    congrArg (subsetGraph (nDel B₂ Λ₂)).connectedComponentMk (Subtype.ext (by ext y; simp))
  right_inv c := c.ind fun F ↦ connectedComponentMk_subsetGraph_eq_of_subset fun z hz ↦ by
    simp only [Finset.mem_disjSum, Finset.mem_preimage, Finset.notMem_empty] at hz
    rcases hz with ⟨_, hx, _⟩ | ⟨y, hy, rfl⟩
    · exact hx.elim
    · exact hy

lemma subsetGraphConnectedComponentEquivInr_avoids_iff [DecidableEq ι₁] [DecidableEq ι₂]
    {Λ₁ : LowerSet (Finset ι₁)} {Λ₂ : LowerSet (Finset ι₂)}
    (h0₁ : (∅ : Finset ι₁) ∈ Λ₁) (B₂ : Finset ι₂)
    (c₂ : (subsetGraph (nDel B₂ Λ₂)).ConnectedComponent) :
    (∀ F ∈ (subsetGraphConnectedComponentEquivInr h0₁ B₂ c₂).supp,
      F.1 ∉ nDelRed ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂)) ↔
    (∀ F₂ ∈ c₂.supp, F₂.1 ∉ nDelRed B₂ Λ₂) := by
  refine c₂.ind fun F₂ ↦ ⟨fun h F₂' hF₂' hred₂ ↦ ?_, fun h F hF hred ↦ ?_⟩
  · let F' : nDel ((∅ : Finset ι₁).disjSum B₂) (complexSumJoin Λ₁ Λ₂) :=
      ⟨(∅ : Finset ι₁).disjSum F₂'.1, empty_disjSum_mem_nDel h0₁ F₂'.2⟩
    refine h F' (congrArg (subsetGraphConnectedComponentEquivInr h0₁ B₂) hF₂') ?_
    rw [mem_nDelRed_complexSumJoin_empty_disjSum_iff]
    have hpre₁ : F'.1.preimage Sum.inl Sum.inl_injective.injOn = ∅ := by ext x; simp [F']
    have hpre₂ : F'.1.preimage Sum.inr Sum.inr_injective.injOn = F₂'.1 := by ext y; simp [F']
    rw [hpre₁, hpre₂]; exact ⟨h0₁, hred₂⟩
  · let F₂' : nDel B₂ Λ₂ :=
      ⟨F.1.preimage Sum.inr Sum.inr_injective.injOn,
        (mem_nDel_complexSumJoin_empty_disjSum_iff.mp F.2).2⟩
    have hF₂'mem : F₂' ∈ ((subsetGraph (nDel B₂ Λ₂)).connectedComponentMk F₂).supp := by
      have hinv := congrArg (subsetGraphConnectedComponentEquivInr h0₁ B₂).symm hF
      rwa [Equiv.symm_apply_apply] at hinv
    exact h F₂' hF₂'mem (mem_nDelRed_complexSumJoin_empty_disjSum_iff.mp hred).2

end SimplicialJoinCombinatorics

/-! ### 3. `T^1` join decomposition and rigidity of joins (`[AC16, Prop. 2.3 & Cor. 2.4]`) -/

section JoinCotangentDecomposition

universe u

variable {ι₁ ι₂ : Type u} (K : Type u) [Field K]

private lemma mem_nDelRed_complexSumJoin_of_mixed [DecidableEq ι₁] [DecidableEq ι₂]
    {Δ₁ : LowerSet (Finset ι₁)} {Δ₂ : LowerSet (Finset ι₂)}
    {A B G : Finset (ι₁ ⊕ ι₂)} {A₁ B₁ : Finset ι₁} {A₂ B₂ : Finset ι₂}
    (hA : A = A₁.disjSum A₂) (hB : B = B₁.disjSum B₂)
    (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (hG : G ∈ nDel B (complexLink (complexSumJoin Δ₁ Δ₂) A)) :
    G ∈ nDelRed B (complexLink (complexSumJoin Δ₁ Δ₂) A) := by
  subst hA; subst hB
  rw [complexLink_complexSumJoin] at hG ⊢
  rw [nDelRed_eq_nDel_complexSumJoin_of_nonempty hB₁ hB₂]
  exact hG

/-- Vanishing of `T^1_{a - b}(Δ₁ * Δ₂)` when `b` has both `Sum.inl` and `Sum.inr` support
(`[AC16, Corollary 2.4]`). -/
theorem subsingleton_gradedFirstCotangent_complexSumJoin_of_mixed
    (Δ₁ : LowerSet (Finset ι₁)) (Δ₂ : LowerSet (Finset ι₂))
    {a b : ι₁ ⊕ ι₂ →₀ ℕ} (hdisj : Disjoint a.support b.support)
    (hb₁ : b.comapDomain Sum.inl Sum.inl_injective.injOn ≠ 0)
    (hb₂ : b.comapDomain Sum.inr Sum.inr_injective.injOn ≠ 0) :
    Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) := by
  classical
  have hb_ne : b ≠ 0 := by intro hb0; apply hb₁; ext x; simp [hb0]
  by_cases hb01 : ∀ i, b i ≤ 1
  · let B₁ := b.support.preimage Sum.inl Sum.inl_injective.injOn
    let B₂ := b.support.preimage Sum.inr Sum.inr_injective.injOn
    let A₁ := a.support.preimage Sum.inl Sum.inl_injective.injOn
    let A₂ := a.support.preimage Sum.inr Sum.inr_injective.injOn
    have hB₁_ne : B₁.Nonempty := by
      obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hb₁
      exact ⟨x, Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr (by
        simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hx))⟩
    have hB₂_ne : B₂.Nonempty := by
      obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr hb₂
      exact ⟨y, Finset.mem_preimage.mpr (Finsupp.mem_support_iff.mpr (by
        simpa [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp hy))⟩
    have hB_eq : b.support = B₁.disjSum B₂ := by ext z; cases z <;> simp [B₁, B₂]
    have hA_eq : a.support = A₁.disjSum A₂ := by ext z; cases z <;> simp [A₁, A₂]
    have hBcard : 1 < b.support.card := by
      rw [hB_eq, Finset.card_disjSum]
      have := Finset.card_pos.mpr hB₁_ne; have := Finset.card_pos.mpr hB₂_ne; omega
    have e := gradedFirstCotangentEquivCocycle K (complexSumJoin Δ₁ Δ₂) hdisj hb_ne hb01
    have hsub_cocycle :
        Subsingleton (gradedCotangentCocycleObj K (complexSumJoin Δ₁ Δ₂) a.support b.support) := by
      rw [gradedCotangentCocycleObj_def, ite_eq_left hBcard]
      refine ⟨fun f g ↦ Subtype.ext (funext fun F ↦ ?_)⟩
      have hf := mem_relativeSubsetLocallyConstantSubmodule_iff.mp f.2
      have hg := mem_relativeSubsetLocallyConstantSubmodule_iff.mp g.2
      have hFred := mem_nDelRed_complexSumJoin_of_mixed hA_eq hB_eq hB₁_ne hB₂_ne F.2
      exact (hf.2 F hFred).trans (hg.2 F hFred).symm
    exact Equiv.subsingleton e.toEquiv
  · exact subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
      (fun h ↦ hb01 h.2.1)

private lemma nat_card_avoids_cast {α : Type*} (Γ₁ Γ₂ : Set (Finset α)) (hΓ : Γ₁ = Γ₂)
    (P : Finset α → Prop) :
    Nat.card {c : (subsetGraph Γ₁).ConnectedComponent // ∀ F ∈ c.supp, P F.1} =
      Nat.card {c : (subsetGraph Γ₂).ConnectedComponent // ∀ F ∈ c.supp, P F.1} := by
  subst hΓ; rfl

/-- Dimension formula for `T^1_{a - b}(Δ₁ * Δ₂)` when `b` is supported purely on `Sum.inl`
(`[AC16, Corollary 2.4]`). -/
theorem finrank_gradedFirstCotangent_complexSumJoin_inl [Finite ι₁] [Finite ι₂]
    {Δ₁ : LowerSet (Finset ι₁)} {Δ₂ : LowerSet (Finset ι₂)}
    (a₁ b₁ : ι₁ →₀ ℕ) (a₂ : ι₂ →₀ ℕ) [Decidable (a₂.support ∈ Δ₂)] :
    Module.finrank K
      (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂)
        (degVec (a₁.embDomain Function.Embedding.inl + a₂.embDomain Function.Embedding.inr)
          (b₁.embDomain Function.Embedding.inl))) =
    if a₂.support ∈ Δ₂ then
      Module.finrank K (gradedFirstCotangent K Δ₁ (degVec a₁ b₁))
    else 0 := by
  classical
  let a₁' := posPart (degVec a₁ b₁)
  let b₁' := negPart (degVec a₁ b₁)
  have hdisj₁ : Disjoint a₁'.support b₁'.support := disjoint_support_posPart_negPart (degVec a₁ b₁)
  have hdeg₁ : degVec a₁ b₁ = degVec a₁' b₁' := (degVec_posPart_negPart (degVec a₁ b₁)).symm
  let a : ι₁ ⊕ ι₂ →₀ ℕ := a₁'.embDomain Function.Embedding.inl + a₂.embDomain Function.Embedding.inr
  let b : ι₁ ⊕ ι₂ →₀ ℕ := b₁'.embDomain Function.Embedding.inl
  have hdeg :
      degVec (a₁.embDomain Function.Embedding.inl + a₂.embDomain Function.Embedding.inr)
        (b₁.embDomain Function.Embedding.inl) = degVec a b := by
    ext z; cases z with
    | inl x =>
      have hx := congrFun hdeg₁ x
      have h1 : a (Sum.inl x) = a₁' x := by simp [a]
      have h2 : b (Sum.inl x) = b₁' x := by simp [b]
      have h1' : (a₁.embDomain (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) +
          a₂.embDomain (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂)) (Sum.inl x) = a₁ x := by simp
      have h2' : (b₁.embDomain (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂)) (Sum.inl x) = b₁ x :=
        by simp
      simp only [degVec_apply, h1, h2, h1', h2'] at hx ⊢
      exact hx
    | inr y => simp [a, b, degVec_apply]
  rw [hdeg, hdeg₁]
  have hdisj : Disjoint a.support b.support := by
    rw [Finset.disjoint_left]; intro z hza hzb; cases z with
    | inl x =>
      exact Finset.disjoint_left.mp hdisj₁
        (by simpa [a, Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hza)
        (by simpa [b, Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hzb)
    | inr y => simp [b] at hzb
  by_cases hb₁_ne : b₁' = 0
  · have hb_ne : b = 0 := by simp [b, hb₁_ne]
    have hsub : Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
        (fun h ↦ h.1 hb_ne)
    have hsub₁ : Subsingleton (gradedFirstCotangent K Δ₁ (degVec a₁' b₁')) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ₁ hdisj₁ (fun h ↦ h.1 hb₁_ne)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, ite_self]
  have hb_ne : b ≠ 0 := fun hb0 ↦ hb₁_ne <| Finsupp.ext fun x ↦ by
    have hx := DFunLike.congr_fun hb0 (Sum.inl x); simpa [b] using hx
  by_cases hb₁01 : ∀ x, b₁' x ≤ 1
  · have hb01 : ∀ z, b z ≤ 1 := fun z ↦ by
      cases z with | inl x => simpa [b] using hb₁01 x | inr _ => simp [b]
    have hsupp_a : a.support = a₁'.support.disjSum a₂.support := by
      ext z; cases z <;> simp [a, Finsupp.mem_support_iff]
    have hsupp_b : b.support = b₁'.support.disjSum (∅ : Finset ι₂) := by
      ext z; cases z <;> simp [b, Finsupp.mem_support_iff]
    by_cases ha₂ : a₂.support ∈ Δ₂
    · rw [ite_eq_left ha₂,
        finrank_gradedFirstCotangent_eq_card_components K (complexSumJoin Δ₁ Δ₂) hdisj hb_ne hb01,
        finrank_gradedFirstCotangent_eq_card_components K Δ₁ hdisj₁ hb₁_ne hb₁01]
      have hcard_b : b.support.card = b₁'.support.card := by
        rw [hsupp_b, Finset.card_disjSum, Finset.card_empty, add_zero]
      have hlink_eq : complexLink (complexSumJoin Δ₁ Δ₂) a.support =
          complexSumJoin (complexLink Δ₁ a₁'.support) (complexLink Δ₂ a₂.support) := by
        rw [hsupp_a, complexLink_complexSumJoin]
      have h0_link₂ : (∅ : Finset ι₂) ∈ complexLink Δ₂ a₂.support := by
        rw [mem_complexLink_iff]; exact ⟨Finset.disjoint_empty_left _, by simpa using ha₂⟩
      let eCC := @subsetGraphConnectedComponentEquivInl _ _ _ _
        (complexLink Δ₁ a₁'.support) (complexLink Δ₂ a₂.support) h0_link₂ b₁'.support
      rw [hcard_b]
      split_ifs with hgt
      · have hΓ : nDel b.support (complexLink (complexSumJoin Δ₁ Δ₂) a.support) =
            nDel (b₁'.support.disjSum (∅ : Finset ι₂))
              (complexSumJoin (complexLink Δ₁ a₁'.support) (complexLink Δ₂ a₂.support)) := by
          rw [hsupp_b, hlink_eq]
        rw [nat_card_avoids_cast _ _ hΓ (· ∉ nDelRed b.support
          (complexLink (complexSumJoin Δ₁ Δ₂) a.support))]
        refine Nat.card_congr
          { toFun := fun c ↦ ⟨eCC.symm c.1, fun F₁ hF₁ ↦ by
              have hall : ∀ G ∈ (eCC (eCC.symm c.1)).supp,
                  G.1 ∉ nDelRed (b₁'.support.disjSum (∅ : Finset ι₂))
                    (complexSumJoin (complexLink Δ₁ a₁'.support) (complexLink Δ₂ a₂.support)) := by
                rw [Equiv.apply_symm_apply]
                intro G hG
                have hG' := c.2 G hG
                rw [hsupp_b, hlink_eq] at hG'
                exact hG'
              exact (subsetGraphConnectedComponentEquivInl_avoids_iff h0_link₂
                b₁'.support (eCC.symm c.1)).mp hall F₁ hF₁⟩
            invFun := fun c₁ ↦ ⟨eCC c₁.1, fun G hG ↦ by
              have hG' := (subsetGraphConnectedComponentEquivInl_avoids_iff h0_link₂
                b₁'.support c₁.1).mpr c₁.2 G hG
              set s := G.1
              rw [← hsupp_b, ← hlink_eq] at hG'
              exact hG'⟩
            left_inv := fun c ↦ Subtype.ext (eCC.apply_symm_apply c.1)
            right_inv := fun c₁ ↦ Subtype.ext (eCC.symm_apply_apply c₁.1) }
      · rw [hsupp_b, hlink_eq]; exact congrArg (· - 1) (Nat.card_congr eCC).symm
    · rw [ite_eq_right ha₂]
      have ha_not : a.support ∉ complexSumJoin Δ₁ Δ₂ := by
        rw [hsupp_a, mem_complexSumJoin_iff]
        have hpre : (a₁'.support.disjSum a₂.support).preimage Sum.inr Sum.inr_injective.injOn =
            a₂.support := by ext y; simp
        rw [hpre]; exact fun ⟨_, h2⟩ ↦ ha₂ h2
      have hsub : Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
          (fun h ↦ ha_not h.2.2.1)
      exact Module.finrank_zero_of_subsingleton
  · have hb_not01 : ¬ ∀ z, b z ≤ 1 := fun h01 ↦ hb₁01 fun x ↦ by simpa [b] using h01 (Sum.inl x)
    have hsub : Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
        (fun h ↦ hb_not01 h.2.1)
    have hsub₁ : Subsingleton (gradedFirstCotangent K Δ₁ (degVec a₁' b₁')) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ₁ hdisj₁ (fun h ↦ hb₁01 h.2.1)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, ite_self]

/-- Dimension formula for `T^1_{a - b}(Δ₁ * Δ₂)` when `b` is supported purely on `Sum.inr`
(`[AC16, Corollary 2.4]`). -/
theorem finrank_gradedFirstCotangent_complexSumJoin_inr [Finite ι₁] [Finite ι₂]
    {Δ₁ : LowerSet (Finset ι₁)} {Δ₂ : LowerSet (Finset ι₂)}
    (a₁ : ι₁ →₀ ℕ) (a₂ b₂ : ι₂ →₀ ℕ) [Decidable (a₁.support ∈ Δ₁)] :
    Module.finrank K
      (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂)
        (degVec (a₁.embDomain Function.Embedding.inl + a₂.embDomain Function.Embedding.inr)
          (b₂.embDomain Function.Embedding.inr))) =
    if a₁.support ∈ Δ₁ then
      Module.finrank K (gradedFirstCotangent K Δ₂ (degVec a₂ b₂))
    else 0 := by
  classical
  let a₂' := posPart (degVec a₂ b₂)
  let b₂' := negPart (degVec a₂ b₂)
  have hdisj₂ : Disjoint a₂'.support b₂'.support := disjoint_support_posPart_negPart (degVec a₂ b₂)
  have hdeg₂ : degVec a₂ b₂ = degVec a₂' b₂' := (degVec_posPart_negPart (degVec a₂ b₂)).symm
  let a : ι₁ ⊕ ι₂ →₀ ℕ := a₁.embDomain Function.Embedding.inl + a₂'.embDomain Function.Embedding.inr
  let b : ι₁ ⊕ ι₂ →₀ ℕ := b₂'.embDomain Function.Embedding.inr
  have hdeg :
      degVec (a₁.embDomain Function.Embedding.inl + a₂.embDomain Function.Embedding.inr)
        (b₂.embDomain Function.Embedding.inr) = degVec a b := by
    ext z; cases z with
    | inl x => simp [a, b, degVec_apply]
    | inr y =>
      have hy := congrFun hdeg₂ y
      have h1 : a (Sum.inr y) = a₂' y := by simp [a]
      have h2 : b (Sum.inr y) = b₂' y := by simp [b]
      have h1' : (a₁.embDomain (Function.Embedding.inl : ι₁ ↪ ι₁ ⊕ ι₂) +
          a₂.embDomain (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂)) (Sum.inr y) = a₂ y := by simp
      have h2' : (b₂.embDomain (Function.Embedding.inr : ι₂ ↪ ι₁ ⊕ ι₂)) (Sum.inr y) = b₂ y :=
        by simp
      simp only [degVec_apply, h1, h2, h1', h2'] at hy ⊢
      exact hy
  rw [hdeg, hdeg₂]
  have hdisj : Disjoint a.support b.support := by
    rw [Finset.disjoint_left]; intro z hza hzb; cases z with
    | inl x => simp [b] at hzb
    | inr y =>
      exact Finset.disjoint_left.mp hdisj₂
        (by simpa [a, Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hza)
        (by simpa [b, Finsupp.mem_support_iff] using Finsupp.mem_support_iff.mp hzb)
  by_cases hb₂_ne : b₂' = 0
  · have hb_ne : b = 0 := by simp [b, hb₂_ne]
    have hsub : Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
        (fun h ↦ h.1 hb_ne)
    have hsub₂ : Subsingleton (gradedFirstCotangent K Δ₂ (degVec a₂' b₂')) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ₂ hdisj₂ (fun h ↦ h.1 hb₂_ne)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, ite_self]
  have hb_ne : b ≠ 0 := fun hb0 ↦ hb₂_ne <| Finsupp.ext fun y ↦ by
    have hy := DFunLike.congr_fun hb0 (Sum.inr y); simpa [b] using hy
  by_cases hb₂01 : ∀ y, b₂' y ≤ 1
  · have hb01 : ∀ z, b z ≤ 1 := fun z ↦ by
      cases z with | inl _ => simp [b] | inr y => simpa [b] using hb₂01 y
    have hsupp_a : a.support = a₁.support.disjSum a₂'.support := by
      ext z; cases z <;> simp [a, Finsupp.mem_support_iff]
    have hsupp_b : b.support = (∅ : Finset ι₁).disjSum b₂'.support := by
      ext z; cases z <;> simp [b, Finsupp.mem_support_iff]
    by_cases ha₁ : a₁.support ∈ Δ₁
    · rw [ite_eq_left ha₁,
        finrank_gradedFirstCotangent_eq_card_components K (complexSumJoin Δ₁ Δ₂) hdisj hb_ne hb01,
        finrank_gradedFirstCotangent_eq_card_components K Δ₂ hdisj₂ hb₂_ne hb₂01]
      have hcard_b : b.support.card = b₂'.support.card := by
        rw [hsupp_b, Finset.card_disjSum, Finset.card_empty, zero_add]
      have hlink_eq : complexLink (complexSumJoin Δ₁ Δ₂) a.support =
          complexSumJoin (complexLink Δ₁ a₁.support) (complexLink Δ₂ a₂'.support) := by
        rw [hsupp_a, complexLink_complexSumJoin]
      have h0_link₁ : (∅ : Finset ι₁) ∈ complexLink Δ₁ a₁.support := by
        rw [mem_complexLink_iff]; exact ⟨Finset.disjoint_empty_left _, by simpa using ha₁⟩
      let eCC := @subsetGraphConnectedComponentEquivInr _ _ _ _
        (complexLink Δ₁ a₁.support) (complexLink Δ₂ a₂'.support) h0_link₁ b₂'.support
      rw [hcard_b]
      split_ifs with hgt
      · have hΓ : nDel b.support (complexLink (complexSumJoin Δ₁ Δ₂) a.support) =
            nDel ((∅ : Finset ι₁).disjSum b₂'.support)
              (complexSumJoin (complexLink Δ₁ a₁.support) (complexLink Δ₂ a₂'.support)) := by
          rw [hsupp_b, hlink_eq]
        rw [nat_card_avoids_cast _ _ hΓ (· ∉ nDelRed b.support
          (complexLink (complexSumJoin Δ₁ Δ₂) a.support))]
        refine Nat.card_congr
          { toFun := fun c ↦ ⟨eCC.symm c.1, fun F₂ hF₂ ↦ by
              have hall : ∀ G ∈ (eCC (eCC.symm c.1)).supp,
                  G.1 ∉ nDelRed ((∅ : Finset ι₁).disjSum b₂'.support)
                    (complexSumJoin (complexLink Δ₁ a₁.support) (complexLink Δ₂ a₂'.support)) := by
                rw [Equiv.apply_symm_apply]
                intro G hG
                have hG' := c.2 G hG
                rw [hsupp_b, hlink_eq] at hG'
                exact hG'
              exact (subsetGraphConnectedComponentEquivInr_avoids_iff h0_link₁
                b₂'.support (eCC.symm c.1)).mp hall F₂ hF₂⟩
            invFun := fun c₂ ↦ ⟨eCC c₂.1, fun G hG ↦ by
              have hG' := (subsetGraphConnectedComponentEquivInr_avoids_iff h0_link₁
                b₂'.support c₂.1).mpr c₂.2 G hG
              set s := G.1
              rw [← hsupp_b, ← hlink_eq] at hG'
              exact hG'⟩
            left_inv := fun c ↦ Subtype.ext (eCC.apply_symm_apply c.1)
            right_inv := fun c₂ ↦ Subtype.ext (eCC.symm_apply_apply c₂.1) }
      · rw [hsupp_b, hlink_eq]; exact congrArg (· - 1) (Nat.card_congr eCC).symm
    · rw [ite_eq_right ha₁]
      have ha_not : a.support ∉ complexSumJoin Δ₁ Δ₂ := by
        rw [hsupp_a, mem_complexSumJoin_iff]
        have hpre : (a₁.support.disjSum a₂'.support).preimage Sum.inl Sum.inl_injective.injOn =
            a₁.support := by ext x; simp
        rw [hpre]; exact fun ⟨h1, _⟩ ↦ ha₁ h1
      have hsub : Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
          (fun h ↦ ha_not h.2.2.1)
      exact Module.finrank_zero_of_subsingleton
  · have hb_not01 : ¬ ∀ z, b z ≤ 1 := fun h01 ↦ hb₂01 fun y ↦ by simpa [b] using h01 (Sum.inr y)
    have hsub : Subsingleton (gradedFirstCotangent K (complexSumJoin Δ₁ Δ₂) (degVec a b)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K (complexSumJoin Δ₁ Δ₂) hdisj
        (fun h ↦ hb_not01 h.2.1)
    have hsub₂ : Subsingleton (gradedFirstCotangent K Δ₂ (degVec a₂' b₂')) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ₂ hdisj₂ (fun h ↦ hb₂01 h.2.1)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, ite_self]

lemma subsingleton_gradedFirstCotangent_iff_finrank_eq_zero {ι : Type u} [Finite ι]
    (Δ : LowerSet (Finset ι)) (c : ι → ℤ) :
    Subsingleton (gradedFirstCotangent K Δ c) ↔
      Module.finrank K (gradedFirstCotangent K Δ c) = 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let a := posPart c
  let b := negPart c
  have hdisj : Disjoint a.support b.support := disjoint_support_posPart_negPart c
  have hdeg : degVec a b = c := degVec_posPart_negPart c
  rw [← hdeg]
  by_cases hcond : b ≠ 0 ∧ (∀ i, b i ≤ 1) ∧ a.support ∈ Δ ∧
      ∀ v ∈ b.support, {v} ∈ complexLink Δ a.support
  · obtain ⟨hb_ne, hb01, _, _⟩ := hcond
    have e := gradedFirstCotangentEquivCocycle K Δ hdisj hb_ne hb01
    have hfin : Module.Finite K (gradedCotangentCocycleObj K Δ a.support b.support) := by
      by_cases hgt : 1 < b.support.card
      · rw [gradedCotangentCocycleObj_def, ite_eq_left hgt]
        exact (inferInstance : Module.Finite K
          (relativeSubsetLocallyConstantSubmodule K
            (nDel b.support (complexLink Δ a.support))
            (nDelRed b.support (complexLink Δ a.support))))
      · rw [gradedCotangentCocycleObj_def, ite_eq_right hgt]
        exact (inferInstance : Module.Finite K
          ((subsetLocallyConstantSubmodule K (nDel b.support (complexLink Δ a.support))) ⧸
            LinearMap.range
              (subsetLocallyConstantConstMap K (nDel b.support (complexLink Δ a.support)))))
    have : Module.Finite K (gradedFirstCotangent K Δ (degVec a b)) := Module.Finite.equiv e.symm
    exact Module.finrank_zero_iff.symm
  · have hsub : Subsingleton (gradedFirstCotangent K Δ (degVec a b)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj hcond
    exact ⟨fun _ ↦ Module.finrank_zero_of_subsingleton, fun _ ↦ hsub⟩

/-- **`[AC16, Proposition 2.3]`**: for nonempty simplicial complexes (`∅ ∈ Δ₁`, `∅ ∈ Δ₂`),
the join `Δ₁ * Δ₂` is algebraically rigid over `K` iff both `Δ₁` and `Δ₂` are algebraically
rigid over `K`. -/
theorem isAlgebraicallyRigid_complexSumJoin_iff [Finite ι₁] [Finite ι₂]
    {Δ₁ : LowerSet (Finset ι₁)} {Δ₂ : LowerSet (Finset ι₂)}
    (h0₁ : (∅ : Finset ι₁) ∈ Δ₁) (h0₂ : (∅ : Finset ι₂) ∈ Δ₂) :
    IsAlgebraicallyRigid K (complexSumJoin Δ₁ Δ₂) ↔
      IsAlgebraicallyRigid K Δ₁ ∧ IsAlgebraicallyRigid K Δ₂ := by
  classical
  rw [isAlgebraicallyRigid_iff_forall_graded, isAlgebraicallyRigid_iff_forall_graded,
    isAlgebraicallyRigid_iff_forall_graded]
  simp_rw [subsingleton_gradedFirstCotangent_iff_finrank_eq_zero]
  refine ⟨fun h ↦ ⟨fun c₁ ↦ ?_, fun c₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ c ↦ ?_⟩
  · let a₁ := posPart c₁
    let b₁ := negPart c₁
    have hdeg₁ : degVec a₁ b₁ = c₁ := degVec_posPart_negPart c₁
    have h0_supp : (0 : ι₂ →₀ ℕ).support ∈ Δ₂ := by simpa using h0₂
    have hjoin := finrank_gradedFirstCotangent_complexSumJoin_inl K (Δ₁ := Δ₁) (Δ₂ := Δ₂) a₁ b₁
      (0 : ι₂ →₀ ℕ)
    rw [ite_eq_left h0_supp, hdeg₁] at hjoin
    rw [← hjoin]
    exact h _
  · let a₂ := posPart c₂
    let b₂ := negPart c₂
    have hdeg₂ : degVec a₂ b₂ = c₂ := degVec_posPart_negPart c₂
    have h0_supp : (0 : ι₁ →₀ ℕ).support ∈ Δ₁ := by simpa using h0₁
    have hjoin := finrank_gradedFirstCotangent_complexSumJoin_inr K (Δ₁ := Δ₁) (Δ₂ := Δ₂)
      (0 : ι₁ →₀ ℕ) a₂ b₂
    rw [ite_eq_left h0_supp, hdeg₂] at hjoin
    rw [← hjoin]
    exact h _
  · let a := posPart c
    let b := negPart c
    have hdisj : Disjoint a.support b.support := disjoint_support_posPart_negPart c
    have hdeg : degVec a b = c := degVec_posPart_negPart c
    rw [← hdeg]
    let a₁ := a.comapDomain Sum.inl Sum.inl_injective.injOn
    let a₂ := a.comapDomain Sum.inr Sum.inr_injective.injOn
    let b₁ := b.comapDomain Sum.inl Sum.inl_injective.injOn
    let b₂ := b.comapDomain Sum.inr Sum.inr_injective.injOn
    have ha_eq : a = a₁.embDomain Function.Embedding.inl + a₂.embDomain Function.Embedding.inr := by
      ext z; cases z <;> simp [a₁, a₂, Finsupp.comapDomain_apply]
    have hb_eq : b = b₁.embDomain Function.Embedding.inl + b₂.embDomain Function.Embedding.inr := by
      ext z; cases z <;> simp [b₁, b₂, Finsupp.comapDomain_apply]
    by_cases hb₁0 : b₁ = 0
    · have hb_inr : b = b₂.embDomain Function.Embedding.inr := by
        rw [hb_eq, hb₁0, Finsupp.embDomain_zero, zero_add]
      rw [ha_eq, hb_inr, finrank_gradedFirstCotangent_complexSumJoin_inr K (Δ₁ := Δ₁) (Δ₂ := Δ₂)]
      by_cases ha₁ : a₁.support ∈ Δ₁
      · rw [ite_eq_left ha₁]; exact h₂ (degVec a₂ b₂)
      · rw [ite_eq_right ha₁]
    · by_cases hb₂0 : b₂ = 0
      · have hb_inl : b = b₁.embDomain Function.Embedding.inl := by
          rw [hb_eq, hb₂0, Finsupp.embDomain_zero, add_zero]
        rw [ha_eq, hb_inl, finrank_gradedFirstCotangent_complexSumJoin_inl K (Δ₁ := Δ₁) (Δ₂ := Δ₂)]
        by_cases ha₂ : a₂.support ∈ Δ₂
        · rw [ite_eq_left ha₂]; exact h₁ (degVec a₁ b₁)
        · rw [ite_eq_right ha₂]
      · have hsub := subsingleton_gradedFirstCotangent_complexSumJoin_of_mixed K Δ₁ Δ₂ hdisj
          hb₁0 hb₂0
        exact Module.finrank_zero_of_subsingleton

end JoinCotangentDecomposition


end Papers.arxiv_2204_05777
