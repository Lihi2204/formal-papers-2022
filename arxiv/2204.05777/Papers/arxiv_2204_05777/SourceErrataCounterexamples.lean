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

public import Papers.arxiv_2204_05777.MatroidReconstruction

/-!
# Compiling Counterexamples for Source Statement Discrepancies

Formal counterexamples witnessing the minor omitted boundary hypotheses in
`BC_T1forMatroids.tex` (`arXiv:2204.05777v1`), documented in
`README.md#formalization-notes`.

## Main results

- `erratum_remark_2_4_counterexample`: Remark 2.4 omits `F ∩ b = ∅`.
- `erratum_empty_b_counterexample`: Proposition 3.2 (iii), Lemma 3.5, and Proposition 4.9 omit
  `b ≠ ∅`.
- `erratum_prop_3_8_empty_counterexample`: Proposition 3.8 join form fails for `Δ = ⊥`.
- `erratum_empty_complex_counterexample`: Proposition 4.5, Theorem 4.7, and Corollary 4.8 omit
  nonemptiness `∅ ∈ Δ`.
- `erratum_prop_5_3_i_counterexample`: Proposition 5.3 (i) omits nonemptiness of
  `{#A : T^1(link_Δ A) ≠ 0}`.
- `erratum_lemma_5_4_counterexample`: Lemma 5.4 omits non-rigidity `T^1(M) ≠ 0`.
-/

public section

namespace Papers.arxiv_2204_05777

/-! ### 4. Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

universe u

/-- **Erratum 1 counterexample (Remark 2.4)**: On `Δ = ⟨{0, 1}, {1, 2}⟩` over
`Fin 3`, for `b = {0, 1} ∈ Δ` and `F = {1, 2}`, we have `F ∈ Δ \ star_Δ b` yet `F ∉ N_b(Δ)`
because `F ∩ b = {1} ≠ ∅`. -/
theorem erratum_remark_2_4_counterexample :
    let Δ : LowerSet (Finset (Fin 3)) :=
      { carrier := {F : Finset (Fin 3) | F ⊆ {0, 1} ∨ F ⊆ {1, 2}}
        lower' := fun _ _ h hF ↦ hF.imp h.trans h.trans }
    let b : Finset (Fin 3) := {0, 1}
    let F : Finset (Fin 3) := {1, 2}
    b ∈ Δ ∧ F ∈ (Δ : Set (Finset (Fin 3))) \ (complexStar Δ b : Set (Finset (Fin 3))) ∧
      F ∉ nDel b Δ := by
  dsimp only
  refine ⟨Or.inl Finset.Subset.rfl, ⟨Or.inr Finset.Subset.rfl, fun hstar ↦ ?_⟩, fun hnDel ↦ ?_⟩
  · have h3 : ({0, 1, 2} : Finset (Fin 3)) ∈
        ({F : Finset (Fin 3) | F ⊆ {0, 1} ∨ F ⊆ {1, 2}} : Set (Finset (Fin 3))) := by
      have heq : ({0, 1} : Finset (Fin 3)) ∪ {1, 2} = {0, 1, 2} := by decide
      rw [← heq]
      exact (mem_complexStar_iff.mp hstar).2
    revert h3; decide
  · exact Finset.disjoint_left.mp hnDel.2.1
      (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))
      (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))

/-- **Erratum 2 counterexample (Proposition 3.2 (iii), Lemma 3.5, Proposition 4.9)**: For
`M = U_1^0 = {∅}` on `Fin 1` and `b = ∅ ∈ M`, `min_⊆ N_∅(M) = ∅` while
`C_M(∅) = {{0}}` is nonempty, so `C ↦ C \ ∅` is not a bijection `C_M(∅) → min_⊆ N_∅(M)`. -/
theorem erratum_empty_b_counterexample :
    let M : LowerSet (Finset (Fin 1)) := uniformComplex (Fin 1) 0
    IsMatroidComplex M ∧ (∅ : Finset (Fin 1)) ∈ M ∧
      nDel (∅ : Finset (Fin 1)) M = ∅ ∧
      ({0} : Finset (Fin 1)) ∈ minNonfacesContaining M (∅ : Finset (Fin 1)) := by
  dsimp only
  refine ⟨isMatroidComplex_uniformComplex (Fin 1) 0, empty_mem_uniformComplex 0,
    nDel_empty _, ?_⟩
  rw [mem_minNonfacesContaining_iff, complexMinNonfaces_uniformComplex]
  exact ⟨by decide, Finset.empty_subset _⟩

/-- **Erratum 3 counterexample (Proposition 4.5, Theorem 4.7, Corollary 4.8)**: The empty
simplicial complex `Δ = ⊥` on `Fin 1` is not a matroid (`∅ ∉ ⊥`), yet `dim_K T^1_{-e_0}(⊥) = 0`
equals `max{#C_⊥({0}) - 1, 0} = max{0 - 1, 0} = 0`. -/
theorem erratum_empty_complex_counterexample (K : Type) [Field K] :
    let Δ : LowerSet (Finset (Fin 1)) := ⊥
    ¬ IsMatroidComplex Δ ∧
      Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (Finsupp.single 0 1))) =
        Nat.card (minNonfacesContaining Δ ({0} : Finset (Fin 1))) - 1 := by
  dsimp only
  have hsub : Subsingleton (gradedFirstCotangent K (⊥ : LowerSet (Finset (Fin 1)))
      (degVec 0 (Finsupp.single 0 1))) :=
    (isAlgebraicallyRigid_iff_forall_graded K ⊥).mp (isAlgebraicallyRigid_bot K) _
  have hmin : minNonfacesContaining (⊥ : LowerSet (Finset (Fin 1))) ({0} : Finset (Fin 1)) = ∅ := by
    ext C
    simp only [mem_minNonfacesContaining_iff, mem_complexMinNonfaces_iff, LowerSet.notMem_bot,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hminC h0C
    exact hminC.2 (Finset.empty_ssubset.mpr ⟨0, h0C (Finset.mem_singleton_self 0)⟩)
  have hcard : Nat.card (minNonfacesContaining (⊥ : LowerSet (Finset (Fin 1)))
      ({0} : Finset (Fin 1))) = 0 := by
    rw [hmin]
    simp
  refine ⟨fun h ↦ ((isMatroidComplex_def _).mp h).1, ?_⟩
  rw [Module.finrank_zero_of_subsingleton, hcard]

/-- **Erratum 4 counterexample (Proposition 5.3 (i))**: For the rank-0
discrete matroid `M = U_1^0 = {∅}` on `Fin 1`, the set `{#A : T^1(link_M A) ≠ 0}` is empty, so
`1 + sSup ∅ = 1 > 0 = complexRank M`. -/
theorem erratum_prop_5_3_i_counterexample (K : Type) [Field K] :
    let M : LowerSet (Finset (Fin 1)) := uniformComplex (Fin 1) 0
    {k : ℕ | ∃ A : Finset (Fin 1), A.card = k ∧
      ¬ IsAlgebraicallyRigid K (complexLink M A)} = ∅ ∧
      complexRank M < 1 + sSup {k : ℕ | ∃ A : Finset (Fin 1), A.card = k ∧
        ¬ IsAlgebraicallyRigid K (complexLink M A)} := by
  dsimp only
  have hemp : {k : ℕ | ∃ A : Finset (Fin 1), A.card = k ∧
      ¬ IsAlgebraicallyRigid K (complexLink (uniformComplex (Fin 1) 0) A)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
    rintro A rfl
    rcases Finset.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
    · rw [complexLink_empty]; exact isAlgebraicallyRigid_uniformComplex_zero K
    · have hbot : complexLink (uniformComplex (Fin 1) 0) A = ⊥ := by
        ext G
        simp only [SetLike.mem_coe, mem_complexLink_iff, mem_uniformComplex_iff,
          LowerSet.notMem_bot, iff_false, not_and, not_le]
        intro _
        exact Finset.card_pos.mpr ⟨x, Finset.mem_union_right _ hx⟩
      rw [hbot]; exact isAlgebraicallyRigid_bot K
  have hrk0 : complexRank (uniformComplex (Fin 1) 0) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [complexRank_def, complexRankOn_def]
    refine csSup_le' ?_
    rintro n ⟨F, hF, _, rfl⟩
    rw [mem_uniformComplex_iff] at hF
    exact hF
  refine ⟨hemp, ?_⟩
  rw [hemp, csSup_empty, hrk0]
  omega

/-- **Erratum 5 counterexample (Lemma 5.4)**: Two
distinct rank-1 discrete matroids `M₁ = {∅, {0}}` and `M₂ = {∅, {1}}` on `Fin 2` both satisfy
`T^1(M₁) = 0 = T^1(M₂)`, so `dim_K T^1_c(M₁) = dim_K T^1_c(M₂)` for all `c`, yet `M₁ ≠ M₂`. -/
theorem erratum_lemma_5_4_counterexample (K : Type) [Field K] :
    let M₁ : LowerSet (Finset (Fin 2)) :=
      { carrier := {F : Finset (Fin 2) | F ⊆ {0}}
        lower' := fun _ _ h hF ↦ h.trans hF }
    let M₂ : LowerSet (Finset (Fin 2)) :=
      { carrier := {F : Finset (Fin 2) | F ⊆ {1}}
        lower' := fun _ _ h hF ↦ h.trans hF }
    IsMatroidComplex M₁ ∧ IsMatroidComplex M₂ ∧
      complexRank M₁ = 1 ∧ complexRank M₂ = 1 ∧
      (∀ c : Fin 2 → ℤ,
        Module.finrank K (gradedFirstCotangent K M₁ c) =
          Module.finrank K (gradedFirstCotangent K M₂ c)) ∧
      M₁ ≠ M₂ := by
  dsimp only
  let M₁ : LowerSet (Finset (Fin 2)) :=
    { carrier := {F : Finset (Fin 2) | F ⊆ {0}}
      lower' := fun _ _ h hF ↦ h.trans hF }
  let M₂ : LowerSet (Finset (Fin 2)) :=
    { carrier := {F : Finset (Fin 2) | F ⊆ {1}}
      lower' := fun _ _ h hF ↦ h.trans hF }
  have hM₁ : IsMatroidComplex M₁ := by
    rw [isMatroidComplex_def]
    refine ⟨Finset.empty_subset _, fun I J hI hJ hlt ↦ ?_⟩
    have hI1 : I.card ≤ 1 := (Finset.card_le_card hI).trans_eq (Finset.card_singleton 0)
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hJ0
    obtain ⟨v, hvI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvI, by simp⟩, Finset.singleton_subset_iff.mpr (hI hvI)⟩
  have hM₂ : IsMatroidComplex M₂ := by
    rw [isMatroidComplex_def]
    refine ⟨Finset.empty_subset _, fun I J hI hJ hlt ↦ ?_⟩
    have hI1 : I.card ≤ 1 := (Finset.card_le_card hI).trans_eq (Finset.card_singleton 1)
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hJ0
    obtain ⟨v, hvI⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvI, by simp⟩, Finset.singleton_subset_iff.mpr (hI hvI)⟩
  have hrig₁ : IsAlgebraicallyRigid K M₁ := by
    have h13 := (hM₁.isAlgebraicallyRigid_tfae K).out 1 3
    rw [h13]
    intro v; fin_cases v
    · right; rw [isComplexColoop_iff_forall_insert_mem]; intro F hF x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact Finset.mem_singleton_self 0
      · exact hF hxF
    · left; rw [isComplexLoop_def]; intro hmem
      exact absurd (hmem (Finset.mem_singleton_self 1)) (by decide)
  have hrig₂ : IsAlgebraicallyRigid K M₂ := by
    have h13 := (hM₂.isAlgebraicallyRigid_tfae K).out 1 3
    rw [h13]
    intro v; fin_cases v
    · left; rw [isComplexLoop_def]; intro hmem
      exact absurd (hmem (Finset.mem_singleton_self 0)) (by decide)
    · right; rw [isComplexColoop_iff_forall_insert_mem]; intro F hF x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact Finset.mem_singleton_self 1
      · exact hF hxF
  have hrk₁ : complexRank M₁ = 1 := by
    apply le_antisymm
    · rw [complexRank_def, complexRankOn_def]; refine csSup_le' ?_
      rintro n ⟨F, hF, _, rfl⟩
      exact (Finset.card_le_card hF).trans_eq (Finset.card_singleton 0)
    · have hle := le_complexRank_of_mem (Δ := M₁) (F := {0}) Finset.Subset.rfl
      rwa [Finset.card_singleton] at hle
  have hrk₂ : complexRank M₂ = 1 := by
    apply le_antisymm
    · rw [complexRank_def, complexRankOn_def]; refine csSup_le' ?_
      rintro n ⟨F, hF, _, rfl⟩
      exact (Finset.card_le_card hF).trans_eq (Finset.card_singleton 1)
    · have hle := le_complexRank_of_mem (Δ := M₂) (F := {1}) Finset.Subset.rfl
      rwa [Finset.card_singleton] at hle
  refine ⟨hM₁, hM₂, hrk₁, hrk₂, fun c ↦ ?_, fun heq ↦ ?_⟩
  · have hs1 := (isAlgebraicallyRigid_iff_forall_graded K M₁).mp hrig₁ c
    have hs2 := (isAlgebraicallyRigid_iff_forall_graded K M₂).mp hrig₂ c
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]
  · have hmem : ({0} : Finset (Fin 2)) ∈ M₁ := Finset.Subset.rfl
    dsimp only [M₁, M₂] at hmem heq
    rw [heq] at hmem
    exact absurd (hmem (Finset.mem_singleton_self 0)) (by decide)

/-- **Erratum 6 counterexample (Proposition 3.8, empty complex)**: For the empty simplicial
complex `Δ = ⊥` on `Fin 2` and `B = {0, 1}`, we have `B ∉ Δ`, `1 < B.card`, and
`Δ = (Δ \ B) * ∂B` trivially, yet `dim_K T^1_{-B}(⊥) = 0 ≠ 1`. -/
theorem erratum_prop_3_8_empty_counterexample (K : Type) [Field K] :
    let Δ : LowerSet (Finset (Fin 2)) := ⊥
    let B : Finset (Fin 2) := {0, 1}
    B ∉ Δ ∧ Δ = complexJoin (complexDelete Δ B) (simplexBoundary B) ∧ 1 < B.card ∧
      Module.finrank K (gradedFirstCotangent K Δ (degVec 0 (indicatorFinsupp B))) = 0 := by
  dsimp only
  refine ⟨by simp, ?_, by decide, ?_⟩
  · ext F
    simp only [SetLike.mem_coe, LowerSet.notMem_bot, mem_complexJoin_iff,
      mem_complexDelete_iff, false_and, exists_false]
  · have hsub : Subsingleton (gradedFirstCotangent K (⊥ : LowerSet (Finset (Fin 2)))
        (degVec 0 (indicatorFinsupp ({0, 1} : Finset (Fin 2))))) :=
      (isAlgebraicallyRigid_iff_forall_graded K ⊥).mp (isAlgebraicallyRigid_bot K) _
    exact Module.finrank_zero_of_subsingleton

end ErrataCounterexamples

end Papers.arxiv_2204_05777
