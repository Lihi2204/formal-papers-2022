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

public import Papers.arxiv_2204_05777.MatroidCotangentFormula
public import Papers.arxiv_2204_05777.RigidityAndJoin

/-!
# Loops, Coloops, Discrete Matroids, and Link Rank Bounds

Formalizes Lemma 5.1, Corollary 5.2, Eq. (5.2), and Proposition 5.3 of William Bitsch and
Alexandru Constantinescu, *The first Cotangent Cohomology Module for Matroids*
(`arXiv:2204.05777v1`).

## Main results

- `IsMatroidComplex.isComplexLoop_or_isComplexColoop_tfae`: **Lemma 5.1**, characterizing loops and
  coloops of a matroid complex `M` via vanishing of `T^1_c(M)` at degrees with `c v = -1`.
- `IsMatroidComplex.isAlgebraicallyRigid_tfae`: **Corollary 5.2**, showing that for a matroid
  complex `M`, algebraic rigidity (`T^1(M) = 0`), `∅`-rigidity, consisting solely of loops and
  coloops, and decomposing as `U_ℓ^0 * U_c^c` are equivalent.
- `finrank_gradedFirstCotangent_complexLink`: **Eq. (5.2)**, relating `T^1_{c₀}(link_M F)` to
  `T^1_{c₀ + e_F}(M)` for a face `F ∈ M`.
- `card_lt_complexRank_of_not_isAlgebraicallyRigid`, `one_add_sSup_le_complexRank`,
  `IsMatroidComplex.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets`, and
  `IsMatroidComplex.complexRank_eq_one_add_sSup`: **Proposition 5.3** (i)–(iii).
-/

@[expose] public section

open MvPolynomial

namespace Papers.arxiv_2204_05777

/-! ### 1. Loops, coloops, and discrete matroids (Lemma 5.1 and Corollary 5.2) -/

section LoopsColoopsAndDiscrete

universe u

variable {ι : Type u} (K : Type u) [Field K]

private lemma isComplexLoop_complexLink {Δ : LowerSet (Finset ι)} [DecidableEq ι]
    {A : Finset ι} {v : ι} (hv : IsComplexLoop Δ v) :
    IsComplexLoop (complexLink Δ A) v := by
  rw [isComplexLoop_def] at hv ⊢
  intro hmem
  exact hv (mem_complexDelete_iff.mp (complexLink_subset_complexDelete Δ A hmem)).1

private lemma isComplexColoop_complexLink [Finite ι] [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {A : Finset ι} {v : ι}
    (hv : IsComplexColoop Δ v) (hvA : v ∉ A) :
    IsComplexColoop (complexLink Δ A) v := by
  rw [isComplexColoop_iff_forall_insert_mem] at hv ⊢
  intro F hF
  rw [mem_complexLink_iff] at hF ⊢
  refine ⟨Finset.disjoint_insert_left.mpr ⟨hvA, hF.1⟩, ?_⟩
  rw [Finset.insert_union]
  exact hv hF.2

/-- **Lemma 5.1**: For a matroid complex `M` on a finite
ground set `ι` and `v : ι`, the following are equivalent:
1. `v` is a loop or a coloop of `M`.
2. `T^1_c(M) = 0` for every multidegree `c : ι → ℤ` with `c v = -1`.
3. `T^1_{-e_v}(M) = 0` and `T^1_{-e_v - e_i}(M) = 0` for every `i ≠ v`. -/
theorem IsMatroidComplex.isComplexLoop_or_isComplexColoop_tfae [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) (v : ι) :
    List.TFAE [
      IsComplexLoop M v ∨ IsComplexColoop M v,
      ∀ c : ι → ℤ, c v = -1 → Subsingleton (gradedFirstCotangent K M c),
      Subsingleton (gradedFirstCotangent K M (degVec 0 (Finsupp.single v 1))) ∧
        ∀ i : ι, i ≠ v →
          Subsingleton (gradedFirstCotangent K M
            (degVec 0 (Finsupp.single v 1 + Finsupp.single i 1)))
    ] := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hM_empty : (∅ : Finset ι) ∈ M := ((isMatroidComplex_def _).mp hM).1
  tfae_have 1 → 2 := by
    intro hlc c hcv
    let a := posPart c
    let b := negPart c
    have hdisj : Disjoint a.support b.support := disjoint_support_posPart_negPart c
    have hdeg : degVec a b = c := degVec_posPart_negPart c
    rw [← hdeg, subsingleton_gradedFirstCotangent_iff_finrank_eq_zero]
    have hbv : b v = 1 := by simp [b, negPart_apply, hcv]
    have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hbv
    have hv_supp : v ∈ b.support := Finsupp.mem_support_iff.mpr (by omega)
    by_cases hcond : (∀ i, b i ≤ 1) ∧ a.support ∈ M
    · obtain ⟨hb01, haM⟩ := hcond
      rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K hM_empty).mp hM
        a b hdisj hb01]
      by_cases hred : a.support ∉ M ∨ b = 0 ∨
          nDelRed b.support (complexLink M a.support) ≠ ∅
      · exact ite_eq_left hred
      · rw [ite_eq_right hred]
        have hv_not_a : v ∉ a.support := Finset.disjoint_right.mp hdisj hv_supp
        rcases hlc with hloop | hcol
        · have hloop_link : IsComplexLoop (complexLink M a.support) v :=
            isComplexLoop_complexLink hloop
          have hsing_min : ({v} : Finset ι) ∈
              complexMinNonfaces (complexLink M a.support) :=
            (isComplexLoop_iff_singleton_mem_complexMinNonfaces
              ((isMatroidComplex_def _).mp (hM.link haM)).1 v).mp hloop_link
          have hC_eq_sing : ∀ C ∈ minNonfacesContaining (complexLink M a.support) b.support,
              C = {v} := by
            intro C hC
            by_contra hne
            have hssub : ({v} : Finset ι) ⊂ C :=
              ssubset_of_subset_of_ne (Finset.singleton_subset_iff.mpr (hC.2 hv_supp))
                (fun h ↦ hne h.symm)
            exact (mem_complexMinNonfaces_iff.mp hsing_min).1
              ((mem_complexMinNonfaces_iff.mp hC.1).2 hssub)
          by_cases hB1 : b.support.card = 1
          · rw [ite_eq_left hB1]
            have hle1 : Nat.card
                (minNonfacesContaining (complexLink M a.support) b.support) ≤ 1 := by
              rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
              refine ⟨fun C₁ C₂ ↦ Subtype.ext ?_⟩
              rw [hC_eq_sing C₁ C₁.2, hC_eq_sing C₂ C₂.2]
            omega
          · rw [ite_eq_right hB1]
            have hemp : IsEmpty
                (minNonfacesContaining (complexLink M a.support) b.support) := by
              refine ⟨fun C ↦ ?_⟩
              have hCeq := hC_eq_sing C.1 C.2
              have hle := Finset.card_le_card C.2.2
              rw [hCeq, Finset.card_singleton] at hle
              have hpos := Finset.card_pos.mpr ⟨v, hv_supp⟩
              omega
            exact Nat.card_of_isEmpty
        · have hcol_link : IsComplexColoop (complexLink M a.support) v :=
            isComplexColoop_complexLink hcol hv_not_a
          have hemp : IsEmpty
              (minNonfacesContaining (complexLink M a.support) b.support) := by
            refine ⟨fun C ↦ ?_⟩
            exact (isComplexColoop_iff_forall_complexMinNonfaces_notMem v).mp hcol_link
              C.1 C.2.1 (C.2.2 hv_supp)
          rw [Nat.card_of_isEmpty]
          split_ifs <;> rfl
    · push Not at hcond
      have hsub : Subsingleton (gradedFirstCotangent K M (degVec a b)) :=
        subsingleton_gradedFirstCotangent_of_not_support_cond K M hdisj
          (fun h ↦ hcond h.2.1 h.2.2.1)
      exact Module.finrank_zero_of_subsingleton
  tfae_have 2 → 3 := by
    intro h2
    refine ⟨h2 _ (by simp), fun i hiv ↦ h2 _ ?_⟩
    simp [degVec_apply, Ne.symm hiv]
  tfae_have 3 → 1 := by
    rintro ⟨hv0, hvi⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hnloop, hncol⟩ := hnot
    have hv_mem : ({v} : Finset ι) ∈ M := by
      by_contra hnotv
      rw [isComplexLoop_def] at hnloop
      exact hnloop hnotv
    rw [isComplexColoop_iff_forall_complexMinNonfaces_notMem] at hncol
    push Not at hncol
    obtain ⟨C, hCmin, hvC⟩ := hncol
    have hC_ne_v : C ≠ {v} := fun heq ↦ (mem_complexMinNonfaces_iff.mp hCmin).1 (heq ▸ hv_mem)
    have hC_sub_ne : (C.erase v).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hC_ne_v
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨hvC, fun x hx ↦ ?_⟩
      by_contra hxv
      have hmem_erase : x ∈ C.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
      rw [h0] at hmem_erase
      exact Finset.notMem_empty x hmem_erase
    obtain ⟨i, hi_erase⟩ := hC_sub_ne
    obtain ⟨hiv, hiC⟩ := Finset.mem_erase.mp hi_erase
    have hfin_v := (subsingleton_gradedFirstCotangent_iff_finrank_eq_zero K M _).mp hv0
    have hdisj_v : Disjoint (0 : ι →₀ ℕ).support (Finsupp.single v 1).support := by simp
    have hb01_v : ∀ j, Finsupp.single v (1 : ℕ) j ≤ 1 := fun j ↦ by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    have hsupp_v : (Finsupp.single v (1 : ℕ)).support = {v} := by simp
    rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K hM_empty).mp hM
      0 (Finsupp.single v 1) hdisj_v hb01_v,
      Finsupp.support_zero, hsupp_v, complexLink_empty, Finset.card_singleton] at hfin_v
    have hnot_v : ¬ ((∅ : Finset ι) ∉ M ∨ Finsupp.single v (1 : ℕ) = 0 ∨
        nDelRed {v} M ≠ ∅) := by
      push Not; exact ⟨hM_empty, by simp, nDelRed_singleton v M⟩
    rw [ite_eq_right hnot_v, ite_eq_left rfl] at hfin_v
    have hC_uniq : ∀ C' ∈ minNonfacesContaining M {v}, C' = C := by
      intro C' hC'
      have hle1 : Nat.card (minNonfacesContaining M {v}) ≤ 1 := by omega
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hle1
      have hCv : C ∈ minNonfacesContaining M {v} :=
        ⟨hCmin, Finset.singleton_subset_iff.mpr hvC⟩
      exact congrArg Subtype.val ((hle1.elim ⟨C', hC'⟩ ⟨C, hCv⟩ :
        (⟨C', hC'⟩ : minNonfacesContaining M {v}) = ⟨C, hCv⟩))
    let b₂ : ι →₀ ℕ := Finsupp.single v 1 + Finsupp.single i 1
    have hsupp_b₂ : b₂.support = {v, i} := by
      ext j
      simp only [b₂, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hjv : j = v
      · subst hjv
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hiv.symm]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by decide⟩
      · by_cases hji : j = i
        · subst hji
          rw [Finsupp.single_eq_of_ne hiv, Finsupp.single_eq_same]
          exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by decide⟩
        · rw [Finsupp.single_eq_of_ne hjv, Finsupp.single_eq_of_ne hji]
          exact ⟨fun h ↦ absurd rfl h, fun h ↦ by rcases h with h1 | h2 <;> contradiction⟩
    have hdisj_vi : Disjoint (0 : ι →₀ ℕ).support b₂.support := by simp
    have hb01_vi : ∀ j, b₂ j ≤ 1 := fun j ↦ by
      simp only [b₂, Finsupp.add_apply]
      by_cases hjv : j = v
      · subst hjv
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hiv.symm]
        decide
      · by_cases hji : j = i
        · subst hji
          rw [Finsupp.single_eq_of_ne hiv, Finsupp.single_eq_same]
        · rw [Finsupp.single_eq_of_ne hjv, Finsupp.single_eq_of_ne hji]
          decide
    have hfin_vi := (subsingleton_gradedFirstCotangent_iff_finrank_eq_zero K M _).mp (hvi i hiv)
    rw [(isMatroidComplex_iff_forall_finrank_gradedFirstCotangent K hM_empty).mp hM
      0 b₂ hdisj_vi hb01_vi,
      Finsupp.support_zero, complexLink_empty, hsupp_b₂] at hfin_vi
    have hB_card : ({v, i} : Finset ι).card = 2 := Finset.card_pair (Ne.symm hiv)
    have hB_sub_C : ({v, i} : Finset ι) ⊆ C := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hvC
      · rw [Finset.mem_singleton.mp hx']; exact hiC
    have hC_in_vi : C ∈ minNonfacesContaining M {v, i} := ⟨hCmin, hB_sub_C⟩
    have hpos_vi : 0 < Nat.card (minNonfacesContaining M {v, i}) :=
      Nat.card_pos_iff.mpr ⟨⟨C, hC_in_vi⟩, by infer_instance⟩
    have hred_ne : nDelRed {v, i} M ≠ ∅ := by
      by_contra hred0
      have hnot_vi : ¬ ((∅ : Finset ι) ∉ M ∨ b₂ = 0 ∨ nDelRed {v, i} M ≠ ∅) := by
        push Not; exact ⟨hM_empty, fun hb0 ↦ by
          have : ({v, i} : Finset ι) = ∅ := by rw [← hsupp_b₂, hb0, Finsupp.support_zero]
          simp at this, hred0⟩
      rw [ite_eq_right hnot_vi, ite_eq_right (by omega : ¬ ({v, i} : Finset ι).card = 1)] at hfin_vi
      omega
    have hnot_all : ¬ ∀ C' ∈ complexMinNonfaces M, ({v, i} : Finset ι) ⊆ C' ∨
        Disjoint {v, i} C' := by
      rw [← nDelRed_eq_empty_iff]; exact hred_ne
    push Not at hnot_all
    obtain ⟨C', hC'min, hnot_sub, hnot_disj⟩ := hnot_all
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨w, hwB, hwC'⟩ := hnot_disj
    have hv_not_C' : v ∉ C' := by
      intro hvC'
      have hC'eq : C' = C := hC_uniq C' ⟨hC'min, Finset.singleton_subset_iff.mpr hvC'⟩
      exact hnot_sub (hC'eq ▸ hB_sub_C)
    have hi_in_C' : i ∈ C' := by
      rcases Finset.mem_insert.mp hwB with rfl | hwi
      · exact absurd hwC' hv_not_C'
      · rwa [Finset.mem_singleton.mp hwi] at hwC'
    have hC_ne_C' : C ≠ C' := fun heq ↦ hv_not_C' (heq ▸ hvC)
    obtain ⟨C'', hC''min, hvC'', hC''sub⟩ :=
      (isMatroidComplex_iff_strong_circuit_elim hM_empty).mp hM hCmin hC'min hC_ne_C'
        (Finset.mem_inter.mpr ⟨hiC, hi_in_C'⟩) (Finset.mem_sdiff.mpr ⟨hvC, hv_not_C'⟩)
    have hC''eq : C'' = C := hC_uniq C'' ⟨hC''min, Finset.singleton_subset_iff.mpr hvC''⟩
    have hi_in_C'' : i ∈ C'' := hC''eq ▸ hiC
    exact (Finset.mem_sdiff.mp (hC''sub hi_in_C'')).2 (Finset.mem_singleton_self i)
  tfae_finish

private noncomputable def stanleyReisnerIdealMapEquiv {α : Type*} {β : Type*} (e : α ≃ β)
    (Δ : LowerSet (Finset α)) :
    (stanleyReisnerIdeal K Δ.toSetLowerSet) ≃ₗ[K]
      (stanleyReisnerIdeal K (Δ.map (finsetMapOrderIso e)).toSetLowerSet) where
  toFun := fun ⟨x, hx⟩ ↦ ⟨MvPolynomial.rename e x, by
    rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨C, hC, rfl⟩ := hq
      have hrename : MvPolynomial.rename e (squarefreeMonomial K C) =
          squarefreeMonomial K (C.map e.toEmbedding) := by
        rw [squarefreeMonomial_def, squarefreeMonomial_def, map_prod, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      rw [hrename]
      refine Ideal.subset_span ⟨C.map e.toEmbedding, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, LowerSet.isMinimalNonFace_iff] at hC ⊢
      refine ⟨fun hmem ↦ hC.1 ?_, fun D hD ↦ ?_⟩
      · rw [LowerSet.mem_toSetLowerSet_coe, LowerSet.mem_map] at hmem
        change ((C.map e.toEmbedding).map e.symm.toEmbedding) ∈ Δ at hmem
        have hback : (C.map e.toEmbedding).map e.symm.toEmbedding = C := by ext a; simp
        rwa [hback, ← LowerSet.mem_toSetLowerSet_coe] at hmem
      · rw [LowerSet.mem_toSetLowerSet_coe, LowerSet.mem_map]
        change D.map e.symm.toEmbedding ∈ Δ
        rw [← LowerSet.mem_toSetLowerSet_coe]
        apply hC.2
        have hlt : D.map e.symm.toEmbedding ⊂ (C.map e.toEmbedding).map e.symm.toEmbedding :=
          Finset.map_ssubset_map.mpr hD
        have hback : (C.map e.toEmbedding).map e.symm.toEmbedding = C := by ext a; simp
        rwa [hback] at hlt
    | zero => simp
    | add u v hu hv ihu ihv =>
      rw [map_add]; exact Submodule.add_mem _ ihu ihv
    | smul r u hu ihu =>
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ ihu⟩
  invFun := fun ⟨y, hy⟩ ↦ ⟨MvPolynomial.rename e.symm y, by
    rw [stanleyReisnerIdeal_eq_span_isMinimalNonFace] at hy ⊢
    induction hy using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨C, hC, rfl⟩ := hq
      have hrename : MvPolynomial.rename e.symm (squarefreeMonomial K C) =
          squarefreeMonomial K (C.map e.symm.toEmbedding) := by
        rw [squarefreeMonomial_def, squarefreeMonomial_def, map_prod, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      rw [hrename]
      refine Ideal.subset_span ⟨C.map e.symm.toEmbedding, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, LowerSet.isMinimalNonFace_iff] at hC ⊢
      refine ⟨fun hmem ↦ hC.1 ?_, fun D hD ↦ ?_⟩
      · have hmem' : ((C.map e.symm.toEmbedding).map e.toEmbedding : Set β) ∈
            (Δ.map (finsetMapOrderIso e)).toSetLowerSet := by
          rw [LowerSet.mem_toSetLowerSet_coe, LowerSet.mem_map]
          change ((C.map e.symm.toEmbedding).map e.toEmbedding).map e.symm.toEmbedding ∈ Δ
          have hback : ((C.map e.symm.toEmbedding).map e.toEmbedding).map e.symm.toEmbedding =
              C.map e.symm.toEmbedding := by ext a; simp
          rw [hback]
          exact LowerSet.mem_toSetLowerSet_coe.mp hmem
        have hback : (C.map e.symm.toEmbedding).map e.toEmbedding = C := by ext a; simp
        rwa [hback] at hmem'
      · have hmem' : (D.map e.toEmbedding : Set β) ∈
            (Δ.map (finsetMapOrderIso e)).toSetLowerSet := by
          apply hC.2
          have hlt : D.map e.toEmbedding ⊂ (C.map e.symm.toEmbedding).map e.toEmbedding :=
            Finset.map_ssubset_map.mpr hD
          have hback : (C.map e.symm.toEmbedding).map e.toEmbedding = C := by ext a; simp
          rwa [hback] at hlt
        rw [LowerSet.mem_toSetLowerSet_coe, LowerSet.mem_map] at hmem'
        change (D.map e.toEmbedding).map e.symm.toEmbedding ∈ Δ at hmem'
        have hback : (D.map e.toEmbedding).map e.symm.toEmbedding = D := by ext a; simp
        rwa [hback, ← LowerSet.mem_toSetLowerSet_coe] at hmem'
    | zero => simp
    | add u v hu hv ihu ihv =>
      rw [map_add]; exact Submodule.add_mem _ ihu ihv
    | smul r u hu ihu =>
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ ihu⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

private noncomputable def mvPolyRenameAlgEquiv {α : Type*} {β : Type*} (e : α ≃ β) :
    MvPolynomial α K ≃ₐ[K] MvPolynomial β K where
  toFun := MvPolynomial.rename e
  invFun := MvPolynomial.rename e.symm
  left_inv p := by simp
  right_inv p := by simp
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' r := MvPolynomial.rename_C e r

private noncomputable def stanleyReisnerRingMapEquiv {α : Type*} {β : Type*} (e : α ≃ β)
    (Δ : LowerSet (Finset α)) :
    StanleyReisnerRing K Δ.toSetLowerSet ≃ₐ[K]
      StanleyReisnerRing K (Δ.map (finsetMapOrderIso e)).toSetLowerSet :=
  { Ideal.quotientEquiv (stanleyReisnerIdeal K Δ.toSetLowerSet)
      (stanleyReisnerIdeal K (Δ.map (finsetMapOrderIso e)).toSetLowerSet)
      (mvPolyRenameAlgEquiv K e).toRingEquiv
      (Submodule.ext fun p ↦ by
        change p ∈ stanleyReisnerIdeal K (Δ.map (finsetMapOrderIso e)).toSetLowerSet ↔
          p ∈ (stanleyReisnerIdeal K Δ.toSetLowerSet).map (MvPolynomial.rename e)
        refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
        · refine Ideal.subset_span ⟨MvPolynomial.rename e.symm p,
            ((stanleyReisnerIdealMapEquiv K e Δ).symm ⟨p, hp⟩).2, ?_⟩
          simp
        · induction hp using Submodule.span_induction with
          | mem q hq =>
            rcases hq with ⟨r, hr, rfl⟩
            exact ((stanleyReisnerIdealMapEquiv K e Δ) ⟨r, hr⟩).2
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
          | smul s _ _ ih => exact Ideal.mul_mem_left _ s ih) with
    commutes' := fun r ↦ by
      change Ideal.quotientEquiv _ _ _ _ (Ideal.Quotient.mk _ (MvPolynomial.C r)) =
        Ideal.Quotient.mk _ (MvPolynomial.C r)
      rw [Ideal.quotientEquiv_mk]
      change Ideal.Quotient.mk _ (MvPolynomial.rename e (MvPolynomial.C r)) = _
      rw [MvPolynomial.rename_C] }

private lemma stanleyReisnerRingMapEquiv_mk {α : Type*} {β : Type*} (e : α ≃ β)
    (Δ : LowerSet (Finset α)) (p : MvPolynomial α K) :
    stanleyReisnerRingMapEquiv K e Δ (stanleyReisnerMk K Δ.toSetLowerSet p) =
      stanleyReisnerMk K (Δ.map (finsetMapOrderIso e)).toSetLowerSet (MvPolynomial.rename e p) := by
  simp only [stanleyReisnerRingMapEquiv, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk,
    AlgEquiv.coe_mk]
  rfl

private lemma isAlgebraicallyRigid_map_finsetMapOrderIso_of {γ : Type*} {δ : Type*} (f : γ ≃ δ)
    (Γ : LowerSet (Finset γ)) (hrig : IsAlgebraicallyRigid K Γ) :
    IsAlgebraicallyRigid K (Γ.map (finsetMapOrderIso f)) := by
  rw [isAlgebraicallyRigid_def, Submodule.Quotient.subsingleton_iff,
    Submodule.eq_top_iff'] at hrig ⊢
  intro φ
  let ψ : (stanleyReisnerIdeal K Γ.toSetLowerSet) →ₗ[MvPolynomial γ K]
      StanleyReisnerRing K Γ.toSetLowerSet :=
    { toFun := fun x ↦ (stanleyReisnerRingMapEquiv K f Γ).symm
        (φ (stanleyReisnerIdealMapEquiv K f Γ x))
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun s x ↦ by
        have hsmul : stanleyReisnerIdealMapEquiv K f Γ (s • x) =
            MvPolynomial.rename f s • stanleyReisnerIdealMapEquiv K f Γ x := by
          apply Subtype.ext
          change MvPolynomial.rename f (s * x.1) =
            MvPolynomial.rename f s * MvPolynomial.rename f x.1
          exact map_mul _ s x.1
        rw [hsmul, φ.map_smul, RingHom.id_apply]
        have hmk : (stanleyReisnerRingMapEquiv K f Γ).symm
            (stanleyReisnerMk K (Γ.map (finsetMapOrderIso f)).toSetLowerSet
              (MvPolynomial.rename f s)) =
            stanleyReisnerMk K Γ.toSetLowerSet s := by
          apply (stanleyReisnerRingMapEquiv K f Γ).injective
          rw [AlgEquiv.apply_symm_apply, stanleyReisnerRingMapEquiv_mk]
        rw [stanleyReisnerMk_def, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.mkₐ_eq_mk] at hmk
        rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.algebraMap_eq, map_mul, hmk] }
  obtain ⟨D, hD⟩ := hrig ψ
  let D' : Derivation K (MvPolynomial δ K) (MvPolynomial δ K) :=
    { toLinearMap := (mvPolyRenameAlgEquiv K f).toLinearMap.comp
        (D.toLinearMap.comp (mvPolyRenameAlgEquiv K f.symm).toLinearMap)
      map_one_eq_zero' := by simp [mvPolyRenameAlgEquiv]
      leibniz' := fun a b ↦ by
        change MvPolynomial.rename f (D (MvPolynomial.rename f.symm (a * b))) =
          a * MvPolynomial.rename f (D (MvPolynomial.rename f.symm b)) +
            b * MvPolynomial.rename f (D (MvPolynomial.rename f.symm a))
        rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
        simp [MvPolynomial.rename_rename, Equiv.self_comp_symm] }
  refine ⟨D', ?_⟩
  ext y
  have hy := congrArg
    (fun g ↦ stanleyReisnerRingMapEquiv K f Γ (g ((stanleyReisnerIdealMapEquiv K f Γ).symm y))) hD
  dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at hy
  rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, derToIdealHom_apply] at hy
  rw [← hy, stanleyReisnerRingMapEquiv_mk]
  rfl

private lemma isAlgebraicallyRigid_map_finsetMapOrderIso {α : Type*} {β : Type*} (e : α ≃ β)
    (Δ : LowerSet (Finset α)) :
    IsAlgebraicallyRigid K (Δ.map (finsetMapOrderIso e)) ↔ IsAlgebraicallyRigid K Δ :=
  ⟨fun hmap ↦ by
    have hback : (Δ.map (finsetMapOrderIso e)).map (finsetMapOrderIso e.symm) = Δ := by
      ext F
      simp only [SetLike.mem_coe, LowerSet.mem_map]
      change (F.map e.toEmbedding).map e.symm.toEmbedding ∈ Δ ↔ F ∈ Δ
      have heq : (F.map e.toEmbedding).map e.symm.toEmbedding = F := by ext x; simp
      rw [heq]
    rw [← hback]
    exact isAlgebraicallyRigid_map_finsetMapOrderIso_of K e.symm _ hmap,
    isAlgebraicallyRigid_map_finsetMapOrderIso_of K e Δ⟩

/-- **Corollary 5.2**: For a matroid complex `M` on a finite
ground set `ι`, the following are equivalent:
1. `M` is algebraically rigid (`T^1(M) = 0`).
2. `M` is `∅`-rigid (`T^1_{-b}(M) = 0` for all `b : ι →₀ ℕ`).
3. Every vertex of `ι` is either a loop or a coloop of `M`.
4. `M` is isomorphic to `U_ℓ^0 * U_c^c` for some `ℓ, c : ℕ`. -/
theorem IsMatroidComplex.isAlgebraicallyRigid_tfae [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M) :
    List.TFAE [
      IsAlgebraicallyRigid K M,
      IsEmptyRigid K M,
      ∀ v : ι, IsComplexLoop M v ∨ IsComplexColoop M v,
      ∃ (ℓ c : ℕ) (e : Fin ℓ ⊕ Fin c ≃ ι),
        M.map (finsetMapOrderIso e.symm) =
          complexSumJoin (uniformComplex (Fin ℓ) 0) (uniformComplex (Fin c) c)
    ] := by
  tfae_have 1 → 2 := fun hrig b ↦
    (isAlgebraicallyRigid_iff_forall_graded K M).mp hrig (degVec 0 b)
  tfae_have 2 → 3 := by
    intro hempty v
    rw [isEmptyRigid_def] at hempty
    have h31 := (hM.isComplexLoop_or_isComplexColoop_tfae K v).out 3 1
    exact h31.mp ⟨hempty (Finsupp.single v 1), fun i _ ↦
      hempty (Finsupp.single v 1 + Finsupp.single i 1)⟩
  tfae_have 3 ↔ 4 := hM.forall_isComplexLoop_or_isComplexColoop_iff_sumJoin
  tfae_have 4 → 1 := by
    rintro ⟨ℓ, c, e, heq⟩
    let e_lift : ULift.{u} (Fin ℓ) ⊕ ULift.{u} (Fin c) ≃ ι :=
      (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans e
    have hlift_eq : M.map (finsetMapOrderIso e_lift.symm) =
        complexSumJoin (uniformComplex (ULift.{u} (Fin ℓ)) 0)
          (uniformComplex (ULift.{u} (Fin c)) c) := by
      have hcomp : M.map (finsetMapOrderIso e_lift.symm) =
          (M.map (finsetMapOrderIso e.symm)).map
            (finsetMapOrderIso (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm)) := by
        ext F
        simp only [SetLike.mem_coe, LowerSet.mem_map]
        change F.map e_lift.toEmbedding ∈ M ↔
          (F.map (Equiv.sumCongr Equiv.ulift Equiv.ulift).toEmbedding).map e.toEmbedding ∈ M
        have hmap : F.map e_lift.toEmbedding =
            (F.map (Equiv.sumCongr Equiv.ulift Equiv.ulift).toEmbedding).map e.toEmbedding := by
          ext x
          cases h : e.symm x with
          | inl a =>
            have hxa : e (Sum.inl a) = x := by rw [← h, e.apply_symm_apply]
            simp [e_lift, ← hxa]
          | inr b =>
            have hxb : e (Sum.inr b) = x := by rw [← h, e.apply_symm_apply]
            simp [e_lift, ← hxb]
        rw [hmap]
      rw [hcomp, heq]
      ext F
      simp only [SetLike.mem_coe, LowerSet.mem_map, mem_complexSumJoin_iff,
        mem_uniformComplex_iff]
      change ((F.map (Equiv.sumCongr Equiv.ulift Equiv.ulift).toEmbedding).preimage
            Sum.inl Sum.inl_injective.injOn).card ≤ 0 ∧
          ((F.map (Equiv.sumCongr Equiv.ulift Equiv.ulift).toEmbedding).preimage
            Sum.inr Sum.inr_injective.injOn).card ≤ c ↔
        (F.preimage Sum.inl Sum.inl_injective.injOn).card ≤ 0 ∧
          (F.preimage Sum.inr Sum.inr_injective.injOn).card ≤ c
      have h1 : (F.map (Equiv.sumCongr Equiv.ulift Equiv.ulift).toEmbedding).preimage
          Sum.inl Sum.inl_injective.injOn =
          (F.preimage Sum.inl Sum.inl_injective.injOn).map Equiv.ulift.toEmbedding := by
        ext x; simp
      have h2 : (F.map (Equiv.sumCongr Equiv.ulift Equiv.ulift).toEmbedding).preimage
          Sum.inr Sum.inr_injective.injOn =
          (F.preimage Sum.inr Sum.inr_injective.injOn).map Equiv.ulift.toEmbedding := by
        ext y; simp
      rw [h1, h2, Finset.card_map, Finset.card_map]
    apply (isAlgebraicallyRigid_map_finsetMapOrderIso K e_lift.symm M).mp
    rw [hlift_eq, isAlgebraicallyRigid_complexSumJoin_iff K
      (empty_mem_uniformComplex (ι := ULift.{u} (Fin ℓ)) 0)
      (empty_mem_uniformComplex (ι := ULift.{u} (Fin c)) c)]
    refine ⟨isAlgebraicallyRigid_uniformComplex_zero K, ?_⟩
    have hcard_c : Fintype.card (ULift.{u} (Fin c)) = c := by simp
    have htop : IsAlgebraicallyRigid K (uniformComplex (ULift.{u} (Fin c)) c) := by
      convert isAlgebraicallyRigid_uniformComplex_top (ι := ULift.{u} (Fin c)) K
      exact hcard_c.symm
    exact htop
  tfae_finish

end LoopsColoopsAndDiscrete

/-! ### 2. Link multidegree identity Eq. (5.2) and rank bounds (Proposition 5.3) -/

section LinkGradingAndRank

universe u

variable {ι : Type u} (K : Type u) [Field K]

/-- **Eq. (5.2)**: For any simplicial complex `Δ`, face `F ∈ Δ`, and
multidegree `c₀ : ι → ℤ` supported outside `F`, the `c₀`-graded component of `T^1(link_Δ F)` has
the same `K`-dimension as the `(c₀ + e_F)`-graded component of `T^1(Δ)`. -/
theorem finrank_gradedFirstCotangent_complexLink [Finite ι] [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {F : Finset ι} (_hF : F ∈ Δ) {c₀ : ι → ℤ}
    (hc₀_disj : ∀ v ∈ F, c₀ v = 0) :
    Module.finrank K (gradedFirstCotangent K (complexLink Δ F) c₀) =
      Module.finrank K
        (gradedFirstCotangent K Δ (fun i ↦ c₀ i + (indicatorFinsupp F i : ℤ))) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let a₀ := posPart c₀
  let b₀ := negPart c₀
  have hdisj₀ : Disjoint a₀.support b₀.support := disjoint_support_posPart_negPart c₀
  have hdeg₀ : degVec a₀ b₀ = c₀ := degVec_posPart_negPart c₀
  have ha₀_disj : Disjoint F a₀.support := by
    rw [Finset.disjoint_left]
    intro v hvF hva
    rw [Finsupp.mem_support_iff, posPart_apply, hc₀_disj v hvF] at hva
    simp at hva
  have hb₀_disj : Disjoint F b₀.support := by
    rw [Finset.disjoint_left]
    intro v hvF hvb
    rw [Finsupp.mem_support_iff, negPart_apply, hc₀_disj v hvF] at hvb
    simp at hvb
  let a := a₀ + indicatorFinsupp F
  have hdisj : Disjoint a.support b₀.support := by
    rw [Finset.disjoint_left]
    intro v hva hvb
    have hva' : v ∈ a₀.support ∨ v ∈ F := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply] at hva
      by_cases hvF : v ∈ F
      · exact Or.inr hvF
      · left; rw [Finsupp.mem_support_iff]
        simp only [hvF, ↓reduceIte, add_zero, ne_eq] at hva
        exact hva
    rcases hva' with hva₀ | hvF
    · exact Finset.disjoint_left.mp hdisj₀ hva₀ hvb
    · exact Finset.disjoint_left.mp hb₀_disj hvF hvb
  have hdeg_eq : degVec a b₀ = fun i ↦ c₀ i + (indicatorFinsupp F i : ℤ) := by
    ext i
    have hi := congrFun hdeg₀ i
    simp only [a, degVec_apply, Finsupp.add_apply, Nat.cast_add] at hi ⊢
    omega
  conv_lhs => rw [← hdeg₀]
  conv_rhs => rw [← hdeg_eq]
  by_cases hb₀_ne : b₀ = 0
  · have hsub₁ : Subsingleton (gradedFirstCotangent K (complexLink Δ F) (degVec a₀ b₀)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K (complexLink Δ F) hdisj₀
        (fun h ↦ h.1 hb₀_ne)
    have hsub₂ : Subsingleton (gradedFirstCotangent K Δ (degVec a b₀)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj (fun h ↦ h.1 hb₀_ne)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  by_cases hb₀01 : ∀ i, b₀ i ≤ 1
  · rw [finrank_gradedFirstCotangent_eq_card_components K (complexLink Δ F) hdisj₀ hb₀_ne hb₀01,
      finrank_gradedFirstCotangent_eq_card_components K Δ hdisj hb₀_ne hb₀01]
    have ha_supp : a.support = F ∪ a₀.support := by
      ext i
      simp only [a, Finsupp.mem_support_iff, Finsupp.add_apply, indicatorFinsupp_apply,
        Finset.mem_union]
      by_cases hiF : i ∈ F <;> simp [hiF]
    have hlink_eq : complexLink Δ a.support = complexLink (complexLink Δ F) a₀.support := by
      rw [ha_supp, complexLink_complexLink Δ ha₀_disj]
    rw [hlink_eq]
  · have hsub₁ : Subsingleton (gradedFirstCotangent K (complexLink Δ F) (degVec a₀ b₀)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K (complexLink Δ F) hdisj₀
        (fun h ↦ hb₀01 h.2.1)
    have hsub₂ : Subsingleton (gradedFirstCotangent K Δ (degVec a b₀)) :=
      subsingleton_gradedFirstCotangent_of_not_support_cond K Δ hdisj (fun h ↦ hb₀01 h.2.1)
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

/-- If `T^1(link_Δ A) ≠ 0`, then `A ∈ Δ` and `#A < rk(Δ)` (**Proposition 5.3 (i)**). -/
theorem card_lt_complexRank_of_not_isAlgebraicallyRigid [Fintype ι] [DecidableEq ι]
    {Δ : LowerSet (Finset ι)} {A : Finset ι}
    (hnotrig : ¬ IsAlgebraicallyRigid K (complexLink Δ A)) :
    A ∈ Δ ∧ A.card < complexRank Δ := by
  have hA : A ∈ Δ := by
    by_contra hA_not
    have hemp : complexLink Δ A = ⊥ := by
      ext G
      simp only [SetLike.mem_coe, mem_complexLink_iff, LowerSet.notMem_bot, iff_false, not_and]
      intro _ hGA
      exact hA_not (Δ.lower Finset.subset_union_right hGA)
    exact hnotrig (hemp ▸ isAlgebraicallyRigid_bot K)
  refine ⟨hA, ?_⟩
  by_contra hge
  push Not at hge
  have hlink_le_zero : complexLink Δ A ≤ uniformComplex ι 0 := by
    intro G hG
    rw [SetLike.mem_coe, mem_complexLink_iff] at hG
    have hcard : (G ∪ A).card ≤ complexRank Δ := le_complexRank_of_mem hG.2
    rw [Finset.card_union_of_disjoint hG.1] at hcard
    rw [SetLike.mem_coe, mem_uniformComplex_iff]
    omega
  have hlink_eq : complexLink Δ A = uniformComplex ι 0 := by
    refine le_antisymm hlink_le_zero ?_
    intro G hG
    rw [SetLike.mem_coe, mem_uniformComplex_iff, Nat.le_zero, Finset.card_eq_zero] at hG
    subst hG
    rw [SetLike.mem_coe, mem_complexLink_iff]
    exact ⟨Finset.disjoint_empty_left A, by simpa using hA⟩
  exact hnotrig (hlink_eq ▸ isAlgebraicallyRigid_uniformComplex_zero K)

/-- **Proposition 5.3 (i) (repaired with nonemptiness)**: For any simplicial complex `Δ` on `ι`,
whenever `{k : ℕ | ∃ A : Finset ι, A.card = k ∧ ¬ IsAlgebraicallyRigid K (complexLink Δ A)}` is
nonempty, `1 + sSup {...} ≤ complexRank Δ`. -/
theorem one_add_sSup_le_complexRank [Fintype ι] [DecidableEq ι]
    (Δ : LowerSet (Finset ι))
    (hne : {k : ℕ | ∃ A : Finset ι, A.card = k ∧
      ¬ IsAlgebraicallyRigid K (complexLink Δ A)}.Nonempty) :
    1 + sSup {k : ℕ | ∃ A : Finset ι, A.card = k ∧
      ¬ IsAlgebraicallyRigid K (complexLink Δ A)} ≤ complexRank Δ := by
  let S := {k : ℕ | ∃ A : Finset ι, A.card = k ∧ ¬ IsAlgebraicallyRigid K (complexLink Δ A)}
  change 1 + sSup S ≤ complexRank Δ
  have hbdd : BddAbove S := ⟨Fintype.card ι, by rintro k ⟨A, rfl, _⟩; exact Finset.card_le_univ A⟩
  have hsup_lt : sSup S < complexRank Δ := by
    obtain ⟨A, hA_card, hnotrig⟩ := Nat.sSup_mem hne hbdd
    rw [← hA_card]
    exact (card_lt_complexRank_of_not_isAlgebraicallyRigid K hnotrig).2
  omega

/-- If a matroid complex `M` has no coloops and `A ∈ M`, then `link_M A` has no coloops. -/
theorem IsMatroidComplex.no_coloop_complexLink [Finite ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M)
    (hnocol : ∀ v : ι, ¬ IsComplexColoop M v) {A : Finset ι} (hA : A ∈ M) (v : ι) :
    ¬ IsComplexColoop (complexLink M A) v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  intro hv_col
  have hlink_mat := (isMatroidComplex_def _).mp (hM.link hA)
  have hM_mat := (isMatroidComplex_def _).mp hM
  have hv_not_A : v ∉ A := by
    intro hvA
    obtain ⟨B, hB, _⟩ := exists_subset_mem_complexFacets hlink_mat.1
    have hB_mem : B ∈ complexLink M A := (mem_complexFacets_iff.mp hB).1
    rw [mem_complexLink_iff] at hB_mem
    exact Finset.disjoint_right.mp hB_mem.1 hvA ((isComplexColoop_def _ v).mp hv_col hB)
  have hv_mem_M : insert v A ∈ M := by
    have hv_link : ({v} : Finset ι) ∈ complexLink M A := by
      have := (isComplexColoop_iff_forall_insert_mem v).mp hv_col hlink_mat.1
      simpa using this
    rw [mem_complexLink_iff, Finset.singleton_union] at hv_link
    exact hv_link.2
  obtain ⟨B, hB, hAB⟩ := exists_subset_mem_complexFacets hv_mem_M
  have hvB : v ∈ B := hAB (Finset.mem_insert_self v A)
  have hA_sub_B : A ⊆ B := (Finset.subset_insert v A).trans hAB
  have hv_not_M : ¬ IsComplexColoop M v := hnocol v
  rw [isComplexColoop_def] at hv_not_M
  push Not at hv_not_M
  obtain ⟨B', hB', hvB'⟩ := hv_not_M
  have hcard_eq : B.card = B'.card := hM.card_eq_of_mem_complexFacets hB hB'
  have herase_lt : (B.erase v).card < B'.card := by
    rw [Finset.card_erase_of_mem hvB]
    have := Finset.card_pos.mpr ⟨v, hvB⟩
    omega
  obtain ⟨w, hw_sdiff, hins⟩ :=
    hM_mat.2 (mem_complexFacets_iff.mp hB').1
      (M.lower (Finset.erase_subset v B) (mem_complexFacets_iff.mp hB).1) herase_lt
  obtain ⟨hwB', hw_not_erase⟩ := Finset.mem_sdiff.mp hw_sdiff
  have hwv : w ≠ v := fun hweq ↦ hvB' (hweq ▸ hwB')
  let B'' := insert w (B.erase v)
  have hB''_card : B''.card = B.card := by
    rw [Finset.card_insert_of_notMem hw_not_erase, Finset.card_erase_of_mem hvB]
    have := Finset.card_pos.mpr ⟨v, hvB⟩
    omega
  have hB''_facet : B'' ∈ complexFacets M := by
    rw [mem_complexFacets_iff]
    refine ⟨hins, fun G hG hB''G ↦ ?_⟩
    have hGle : G.card ≤ B.card := by
      obtain ⟨F, hF, hGF⟩ := exists_subset_mem_complexFacets hG
      exact (Finset.card_le_card hGF).trans_eq (hM.card_eq_of_mem_complexFacets hF hB)
    exact Finset.eq_of_subset_of_card_le hB''G (hGle.trans_eq hB''_card.symm)
  have hA_sub_B'' : A ⊆ B'' := by
    intro x hxA
    have hxv : x ≠ v := fun hxeq ↦ hv_not_A (hxeq ▸ hxA)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hA_sub_B hxA⟩)
  have hv_not_B'' : v ∉ B'' := by
    simp [B'', hwv.symm]
  have hB''_sdiff_facet : B'' \ A ∈ complexFacets (complexLink M A) := by
    rw [mem_complexFacets_iff]
    refine ⟨?_, fun G hG hsub ↦ ?_⟩
    · rw [mem_complexLink_iff]
      refine ⟨Finset.sdiff_disjoint, ?_⟩
      rw [Finset.sdiff_union_of_subset hA_sub_B'']
      exact (mem_complexFacets_iff.mp hB''_facet).1
    · rw [mem_complexLink_iff] at hG
      have hB''_sub_GA : B'' ⊆ G ∪ A := by
        intro y hy
        by_cases hyA : y ∈ A
        · exact Finset.mem_union_right _ hyA
        · exact Finset.mem_union_left _ (hsub (Finset.mem_sdiff.mpr ⟨hy, hyA⟩))
      have hGA_eq : B'' = G ∪ A :=
        (mem_complexFacets_iff.mp hB''_facet).2 hG.2 hB''_sub_GA
      ext x
      refine ⟨fun hx ↦ hsub hx, fun hx ↦ ?_⟩
      have hxB'' : x ∈ B'' := by rw [hGA_eq]; exact Finset.mem_union_left _ hx
      have hxA : x ∉ A := fun hxA ↦ Finset.disjoint_left.mp hG.1 hx hxA
      exact Finset.mem_sdiff.mpr ⟨hxB'', hxA⟩
  exact hv_not_B''
    (Finset.sdiff_subset ((isComplexColoop_def _ v).mp hv_col hB''_sdiff_facet))

/-- **Proposition 5.3 (ii)**: If `M` is a matroid complex with no coloops
and `A ∈ M`, then `link_M A` is algebraically rigid iff `A` is a basis (`A ∈ complexFacets M`). -/
theorem IsMatroidComplex.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets
    [Finite ι] [DecidableEq ι] {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M)
    (hnocol : ∀ v : ι, ¬ IsComplexColoop M v) {A : Finset ι} (hA : A ∈ M) :
    IsAlgebraicallyRigid K (complexLink M A) ↔ A ∈ complexFacets M := by
  have hlink_mat := hM.link hA
  have hlink_nocol := hM.no_coloop_complexLink hnocol hA
  have h13 := (hlink_mat.isAlgebraicallyRigid_tfae K).out 1 3
  rw [h13]
  refine ⟨fun hlc ↦ ?_, fun hfacet v ↦ ?_⟩
  · rw [mem_complexFacets_iff]
    refine ⟨hA, fun G hG hAG ↦ ?_⟩
    ext x
    refine ⟨fun hxA ↦ hAG hxA, fun hxG ↦ ?_⟩
    by_contra hxA
    have hloop : IsComplexLoop (complexLink M A) x :=
      (hlc x).resolve_right (hlink_nocol x)
    rw [isComplexLoop_def] at hloop
    apply hloop
    rw [mem_complexLink_iff]
    refine ⟨Finset.disjoint_singleton_left.mpr hxA, ?_⟩
    exact M.lower (Finset.insert_subset hxG hAG) hG
  · left
    rw [isComplexLoop_def]
    intro hx_link
    rw [mem_complexLink_iff] at hx_link
    have heq := (mem_complexFacets_iff.mp hfacet).2 hx_link.2 Finset.subset_union_right
    have hxA : v ∈ A := by
      rw [heq]; exact Finset.mem_union_left _ (Finset.mem_singleton_self v)
    exact Finset.disjoint_singleton_left.mp hx_link.1 hxA

/-- **Proposition 5.3 (iii)**: If `M` is a matroid complex that is not
discrete (`¬ IsAlgebraicallyRigid K M`), then
`complexRank M = 1 + sSup {k : ℕ | ∃ A : Finset ι, A.card = k ∧
  ¬ IsAlgebraicallyRigid K (complexLink M A)}`. -/
theorem IsMatroidComplex.complexRank_eq_one_add_sSup [Fintype ι] [DecidableEq ι]
    {M : LowerSet (Finset ι)} (hM : IsMatroidComplex M)
    (hnotdisc : ¬ IsAlgebraicallyRigid K M) :
    complexRank M = 1 + sSup {k : ℕ | ∃ A : Finset ι, A.card = k ∧
      ¬ IsAlgebraicallyRigid K (complexLink M A)} := by
  classical
  have hM_mat := (isMatroidComplex_def _).mp hM
  let C : Finset ι := {v : ι | IsComplexColoop M v}.toFinset
  have hC_mem_iff : ∀ v, v ∈ C ↔ IsComplexColoop M v := fun v ↦ by simp [C]
  have hunion_C_mem : ∀ F ∈ M, F ∪ C ∈ M := by
    intro F hF
    have haux : ∀ S : Finset ι, S ⊆ C → F ∪ S ∈ M := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simpa using hF
      | insert a s ha ih =>
        intro hs
        rw [Finset.insert_subset_iff, hC_mem_iff] at hs
        rw [Finset.union_insert]
        exact (isComplexColoop_iff_forall_insert_mem a).mp hs.1 (ih hs.2)
    exact haux C Finset.Subset.rfl
  have hC_in_M : C ∈ M := by
    simpa using hunion_C_mem ∅ hM_mat.1
  let M' := complexLink M C
  have hM'_mat : IsMatroidComplex M' := hM.link hC_in_M
  have hM'_def := (isMatroidComplex_def _).mp hM'_mat
  have hM'_nocol : ∀ v : ι, ¬ IsComplexColoop M' v := by
    intro v hv_col
    by_cases hvC : v ∈ C
    · obtain ⟨B, hB, _⟩ := exists_subset_mem_complexFacets hM'_def.1
      have hB_mem : B ∈ M' := (mem_complexFacets_iff.mp hB).1
      rw [mem_complexLink_iff] at hB_mem
      exact Finset.disjoint_right.mp hB_mem.1 hvC
        ((isComplexColoop_def _ v).mp hv_col hB)
    · have hv_col_M : IsComplexColoop M v := by
        rw [isComplexColoop_iff_forall_insert_mem v] at hv_col ⊢
        intro F hF
        let F' := F \ C
        have hF'_link : F' ∈ M' := by
          rw [mem_complexLink_iff]
          exact ⟨Finset.sdiff_disjoint,
            M.lower (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
              Finset.subset_union_right) (hunion_C_mem F hF)⟩
        have hins := hv_col hF'_link
        rw [mem_complexLink_iff] at hins
        have hsub : insert v F ⊆ insert v F' ∪ C := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxF
          · exact Finset.mem_union_left _ (Finset.mem_insert_self x F')
          · by_cases hxC : x ∈ C
            · exact Finset.mem_union_right _ hxC
            · exact Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxF, hxC⟩))
        exact M.lower hsub hins.2
      exact hvC ((hC_mem_iff v).mpr hv_col_M)
  have hM'_notrig : ¬ IsAlgebraicallyRigid K M' := by
    intro hrig'
    have h13' := (hM'_mat.isAlgebraicallyRigid_tfae K).out 1 3
    have hlc' := h13'.mp hrig'
    apply hnotdisc
    have h13 := (hM.isAlgebraicallyRigid_tfae K).out 1 3
    rw [h13]
    intro v
    by_cases hvC : v ∈ C
    · exact Or.inr ((hC_mem_iff v).mp hvC)
    · left
      have hloop' : IsComplexLoop M' v := (hlc' v).resolve_right (hM'_nocol v)
      rw [isComplexLoop_def] at hloop' ⊢
      intro hvM
      apply hloop'
      rw [mem_complexLink_iff, Finset.singleton_union]
      refine ⟨Finset.disjoint_singleton_left.mpr hvC, ?_⟩
      simpa [Finset.singleton_union] using hunion_C_mem {v} hvM
  have hM'_rk_pos : 1 ≤ complexRank M' := by
    by_contra h0
    have hrk0 : complexRank M' = 0 := by omega
    have hM'_eq : M' = uniformComplex ι 0 := by
      ext F
      simp only [SetLike.mem_coe, mem_uniformComplex_iff, Nat.le_zero, Finset.card_eq_zero]
      refine ⟨fun hF ↦ ?_, fun hF ↦ hF ▸ hM'_def.1⟩
      have hle := le_complexRank_of_mem (SetLike.mem_coe.mp hF)
      exact Finset.card_eq_zero.mp (by omega)
    exact hM'_notrig (hM'_eq ▸ isAlgebraicallyRigid_uniformComplex_zero K)
  obtain ⟨B', hB'M', hB'card⟩ := exists_mem_card_eq_complexRank hM'_def.1
  obtain ⟨x, hxB'⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
  let B := B'.erase x
  have hBM' : B ∈ M' := M'.lower (Finset.erase_subset x B') hB'M'
  have hB_card : B.card = complexRank M' - 1 := by
    rw [Finset.card_erase_of_mem hxB', hB'card]
  have hB_not_facet : B ∉ complexFacets M' := by
    intro hBfac
    have heq := (mem_complexFacets_iff.mp hBfac).2 hB'M' (Finset.erase_subset x B')
    rw [← heq] at hxB'
    exact Finset.notMem_erase x B' hxB'
  have hlink_B_notrig : ¬ IsAlgebraicallyRigid K (complexLink M' B) := by
    rwa [hM'_mat.isAlgebraicallyRigid_complexLink_iff_mem_complexFacets K hM'_nocol hBM']
  let A := B ∪ C
  have hBC_disj : Disjoint B C := by
    rw [mem_complexLink_iff] at hBM'
    exact hBM'.1
  have hlink_A_eq : complexLink M A = complexLink M' B := by
    dsimp only [A]
    rw [Finset.union_comm, ← complexLink_complexLink M hBC_disj.symm]
  have hlink_A_notrig : ¬ IsAlgebraicallyRigid K (complexLink M A) := by
    rwa [hlink_A_eq]
  have hA_card_add : A.card + 1 = complexRank M := by
    have hA_card : A.card = B.card + C.card := Finset.card_union_of_disjoint hBC_disj
    have hrk_le : A.card + 1 ≤ complexRank M := by
      have hlt := (card_lt_complexRank_of_not_isAlgebraicallyRigid K hlink_A_notrig).2
      omega
    obtain ⟨F, hFM, hFcard⟩ := exists_mem_card_eq_complexRank hM_mat.1
    have hF_sdiff_M' : F \ C ∈ M' := by
      rw [mem_complexLink_iff]
      exact ⟨Finset.sdiff_disjoint,
        M.lower (Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
          Finset.subset_union_right) (hunion_C_mem F hFM)⟩
    have hF_sdiff_le : (F \ C).card ≤ complexRank M' := le_complexRank_of_mem hF_sdiff_M'
    have hF_le : F.card ≤ (F \ C).card + C.card := by
      have hsub : F ⊆ (F \ C) ∪ C := fun y hy ↦ by
        by_cases hyC : y ∈ C <;> simp [hy, hyC]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let S := {k : ℕ | ∃ A : Finset ι, A.card = k ∧ ¬ IsAlgebraicallyRigid K (complexLink M A)}
  change complexRank M = 1 + sSup S
  have hne : S.Nonempty := ⟨A.card, A, rfl, hlink_A_notrig⟩
  have hle1 : 1 + sSup S ≤ complexRank M := one_add_sSup_le_complexRank K M hne
  have hbdd : BddAbove S := ⟨Fintype.card ι, by rintro k ⟨D, rfl, _⟩; exact Finset.card_le_univ D⟩
  have hle2 : A.card ≤ sSup S := le_csSup hbdd ⟨A, rfl, hlink_A_notrig⟩
  omega

end LinkGradingAndRank

end Papers.arxiv_2204_05777
