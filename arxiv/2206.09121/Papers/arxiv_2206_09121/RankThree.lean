module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Polishchuk, Chen Wang, "Linear
   subspaces in cubic hypersurfaces", arXiv:2206.09121, https://arxiv.org/abs/2206.09121, DOI:
   https://doi.org/10.1007/s11856-024-2675-0. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09121.DisjointRankThree

/-!
# Bounds for Cubics of Slice Rank `3` (`10 ≤ c(3) ≤ 12`, Section 4.2)

This module completes the formalization of Section 4.2 (`main.tex:542-589`) of `arXiv:2206.09121v1`,
handling Case 1.e, Case 2, and Case 3 to prove that every homogeneous cubic polynomial `f` of slice
rank `3` over an arbitrary field `K` satisfies `dim_K L_f ≤ 12` (`c(3) ≤ 12`), and combining this
upper bound with the rank-`3` test cubic `f_4` to conclude `10 ≤ c(3) ≤ 12`.

## Main declarations

* `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_le_twelve_of_sliceRank_three`: for any
  homogeneous cubic `f` of slice rank `3` over `K`, `dim_K L_f ≤ 12`.
* `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_three_le_twelve`: `c(3) ≤ 12`.
* `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_three_bounds`: `10 ≤ c(3) ∧ c(3) ≤ 12`.

## Source correspondence

* Section 1 (`main.tex:236`) and Section 4.2 (`main.tex:583-589`):
  `maxCubicLinearSubspaceDim_three_bounds`.
* Section 4.2 (`main.tex:518-581`):
  `finrank_linearSubspaceSpan_le_twelve_of_sliceRank_three` and
  `maxCubicLinearSubspaceDim_three_le_twelve`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

/-! ### Case 1.e and Case 2 of Section 4.2 -/

private lemma span_triple_eq_of_finrank_three {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {P : Submodule K V} (hP : Module.finrank K P = 3)
    {a b c : V} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (ha0 : a ≠ 0)
    (hb_not : b ∉ Submodule.span K ({a} : Set V))
    (hc_not : c ∉ Submodule.span K ({a, b} : Set V)) :
    P = Submodule.span K ({a, b, c} : Set V) := by
  have hli1 := linearIndependent_snoc_of_notMem_span
    (linearIndependent_unique ![a] ha0) (by simpa using hb_not)
  have hrng1 : Set.range (Fin.snoc ![a] b) = ({a, b} : Set V) := by
    ext z; simp; tauto
  have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
  have hrng2 : Set.range (Fin.snoc (Fin.snoc ![a] b) c) = ({a, b, c} : Set V) := by
    ext z; simp; tauto
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [ha, hb, hc]
  · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hP]

private lemma case_1e_i_bound {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 3)
    {P₁ P₂ P Q : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (hQ : Q ∈ minimalLinearSubspaces f)
    (hP_not : ¬ P ≤ P₁ ⊔ P₂) (hQ_not_W₃ : ¬ Q ≤ P₁ ⊔ P₂ ⊔ P)
    (hW₃_dim : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ P) = 7)
    (hd₁ : Module.finrank K ↥(P ⊓ P₁) = 2)
    (hQP₂_2 : Module.finrank K ↥(Q ⊓ P₂) = 2) :
    Module.finrank K (linearSubspaceSpan f) ≤ 12 := by
  have hdim1 : Module.finrank K P₁ = 3 := (mem_minimalLinearSubspaces.mp hP₁).1.trans hr
  have hdim2 : Module.finrank K P₂ = 3 := (mem_minimalLinearSubspaces.mp hP₂).1.trans hr
  have hdimP : Module.finrank K P = 3 := (mem_minimalLinearSubspaces.mp hP).1.trans hr
  have hdimQ : Module.finrank K Q = 3 := (mem_minimalLinearSubspaces.mp hQ).1.trans hr
  let W₃ : Submodule K ↥(LinearForms σ K) := P₁ ⊔ P₂ ⊔ P
  obtain ⟨x₀, hx₀, hx₀_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := P ⊓ P₁)).mp (by omega))
  obtain ⟨x₁, hx₁, hx₁_not⟩ := exists_mem_notMem_of_not_le
    (show ¬ P ⊓ P₁ ≤ Submodule.span K ({x₀} : Set _) by
      intro hle; have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hx₀_ne, hd₁] at this; omega)
  obtain ⟨x₃, hx₃, hx₃_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := Q ⊓ P₂)).mp (by omega))
  obtain ⟨x₄, hx₄, hx₄_not⟩ := exists_mem_notMem_of_not_le
    (show ¬ Q ⊓ P₂ ≤ Submodule.span K ({x₃} : Set _) by
      intro hle; have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hx₃_ne, hQP₂_2] at this; omega)
  obtain ⟨x₂, hx₂, hP₁_eq⟩ := exists_extend_two_to_three hdim1 hx₀.2 hx₁.2 hx₀_ne hx₁_not
  obtain ⟨x₅, hx₅, hP₂_eq⟩ := exists_extend_two_to_three hdim2 hx₃.2 hx₄.2 hx₃_ne hx₄_not
  obtain ⟨x₆, hx₆P, hx₆_not⟩ := exists_mem_notMem_of_not_le hP_not
  obtain ⟨x₇, hx₇Q, hx₇_not⟩ := exists_mem_notMem_of_not_le hQ_not_W₃
  have hP_eq : P = Submodule.span K ({x₀, x₁, x₆} : Set _) :=
    span_triple_eq_of_finrank_three hdimP hx₀.1 hx₁.1 hx₆P hx₀_ne hx₁_not fun hm ↦
      hx₆_not (Submodule.mem_sup_left (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl); exacts [hx₀.2, hx₁.2]) hm))
  have hQ_eq : Q = Submodule.span K ({x₃, x₄, x₇} : Set _) :=
    span_triple_eq_of_finrank_three hdimQ hx₃.1 hx₄.1 hx₇Q hx₃_ne hx₄_not fun hm ↦
      hx₇_not (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl); exacts [hx₃.2, hx₄.2]) hm)))
  have hW4_dim : Module.finrank K ↥(W₃ ⊔ Q) = 8 := by
    have hlt : Q ⊓ W₃ < Q :=
      lt_of_le_of_ne inf_le_left fun hEq ↦ hQ_not_W₃ (inf_eq_left.mp hEq)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_mono
      (inf_le_inf_left Q (le_sup_right.trans le_sup_left) : Q ⊓ P₂ ≤ Q ⊓ W₃)
    have hs := Submodule.finrank_sup_add_finrank_inf_eq W₃ Q
    rw [inf_comm] at hs; dsimp [W₃] at *; omega
  let w8 : Fin 8 → ↥(LinearForms σ K) := ![x₀, x₁, x₂, x₃, x₄, x₅, x₆, x₇]
  have hw8_span : Submodule.span K (Set.range w8) = W₃ ⊔ Q := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.2))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx₁.2))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx₂))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hx₃.2))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hx₄.2))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hx₅))
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₆P)
      · exact Submodule.mem_sup_right hx₇Q
    · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨2, rfl⟩]
    · rw [hP₂_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨3, rfl⟩, Submodule.subset_span ⟨4, rfl⟩,
        Submodule.subset_span ⟨5, rfl⟩]
    · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨6, rfl⟩]
    · rw [hQ_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨3, rfl⟩, Submodule.subset_span ⟨4, rfl⟩,
        Submodule.subset_span ⟨7, rfl⟩]
  have hw8_li : LinearIndependent K w8 :=
    linearIndependent_fin_of_span_eq_of_finrank_eq hw8_span hW4_dim
  let S8 : Fin 4 → Finset (Fin 8) := ![{0, 1, 2}, {3, 4, 5}, {0, 1, 6}, {3, 4, 7}]
  have hempty8 : ∀ a : Fin 8, ∃ j : Fin 4, a ∉ S8 j := by decide
  have hcard8 : 8 + (validCoordPairs S8).card ≤ 12 := by decide
  refine finrank_linearSubspaceSpan_le_of_dependsOnAtMost
    (dependsOnAtMost_mono hcard8
      (dependsOnAtMost_of_coord_witness hf3 w8 hw8_li S8 hempty8 fun j ↦ ?_))
  fin_cases j <;> dsimp [S8]
  · rw [eq_span_image_three_of_finrank_three hw8_li hdim1 0 1 2
      (by decide) (by decide) (by decide) hx₀.2 hx₁.2 hx₂]
    exact (mem_minimalLinearSubspaces.mp hP₁).2
  · rw [eq_span_image_three_of_finrank_three hw8_li hdim2 3 4 5
      (by decide) (by decide) (by decide) hx₃.2 hx₄.2 hx₅]
    exact (mem_minimalLinearSubspaces.mp hP₂).2
  · rw [eq_span_image_three_of_finrank_three hw8_li hdimP 0 1 6
      (by decide) (by decide) (by decide) hx₀.1 hx₁.1 hx₆P]
    exact (mem_minimalLinearSubspaces.mp hP).2
  · rw [eq_span_image_three_of_finrank_three hw8_li hdimQ 3 4 7
      (by decide) (by decide) (by decide) hx₃.1 hx₄.1 hx₇Q]
    exact (mem_minimalLinearSubspaces.mp hQ).2

private lemma case_1e_ii_same_false {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 3)
    {P₁ P₂ P Q : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (hQ : Q ∈ minimalLinearSubspaces f)
    (h12 : P₁ ⊓ P₂ = ⊥) (hP_not : ¬ P ≤ P₁ ⊔ P₂)
    (hQ_not_W₃ : ¬ Q ≤ P₁ ⊔ P₂ ⊔ P)
    (hW₃_dim : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ P) = 7)
    (hd₁ : Module.finrank K ↥(P ⊓ P₁) = 2)
    (h2 : Module.finrank K ↥((P ⊓ P₁) ⊓ (Q ⊓ P₁)) = 2) : False := by
  have hdim1 : Module.finrank K P₁ = 3 := (mem_minimalLinearSubspaces.mp hP₁).1.trans hr
  have hdim2 : Module.finrank K P₂ = 3 := (mem_minimalLinearSubspaces.mp hP₂).1.trans hr
  have hdimP : Module.finrank K P = 3 := (mem_minimalLinearSubspaces.mp hP).1.trans hr
  let W₃ : Submodule K ↥(LinearForms σ K) := P₁ ⊔ P₂ ⊔ P
  have hPP₁_le_Q : P ⊓ P₁ ≤ Q := by
    have hEq := Submodule.eq_of_le_of_finrank_eq
      (inf_le_left : (P ⊓ P₁) ⊓ (Q ⊓ P₁) ≤ P ⊓ P₁) (h2.trans hd₁.symm)
    exact (hEq ▸ inf_le_right).trans inf_le_left
  obtain ⟨x₀, hx₀, hx₀_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := P ⊓ P₁)).mp (by omega))
  obtain ⟨x₁, hx₁, hx₁_not⟩ := exists_mem_notMem_of_not_le
    (show ¬ P ⊓ P₁ ≤ Submodule.span K ({x₀} : Set _) by
      intro hle; have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hx₀_ne, hd₁] at this; omega)
  obtain ⟨x₂, hx₂, hP₁_eq⟩ := exists_extend_two_to_three hdim1 hx₀.2 hx₁.2 hx₀_ne hx₁_not
  let b₂ : Module.Basis (Fin 3) K P₂ := (Module.finBasis K P₂).reindex (finCongr hdim2)
  obtain ⟨x₆, hx₆P, hx₆_not⟩ := exists_mem_notMem_of_not_le hP_not
  let w7 : Fin 7 → ↥(LinearForms σ K) :=
    ![x₀, x₁, x₂, (b₂ 0).1, (b₂ 1).1, (b₂ 2).1, x₆]
  have hP_eq : P = Submodule.span K ({x₀, x₁, x₆} : Set _) :=
    span_triple_eq_of_finrank_three hdimP hx₀.1 hx₁.1 hx₆P hx₀_ne hx₁_not fun hm ↦
      hx₆_not (Submodule.mem_sup_left (Submodule.span_le.mpr (by
        rintro _ (rfl | rfl); exacts [hx₀.2, hx₁.2]) hm))
  have hw7_span : Submodule.span K (Set.range w7) = W₃ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le ?_ ?_) ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₁.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₂)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ 0).2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ 1).2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ 2).2)
      · exact Submodule.mem_sup_right hx₆P
    · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨2, rfl⟩]
    · intro z hz
      have hb : (⟨z, hz⟩ : P₂) ∈ Submodule.span K (Set.range b₂) := by
        rw [b₂.span_eq]; trivial
      have hm : z ∈ (Submodule.span K (Set.range b₂)).map P₂.subtype := ⟨⟨z, hz⟩, hb, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨j, rfl⟩; fin_cases j; exacts [⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨6, rfl⟩]
  have hw7_li : LinearIndependent K w7 :=
    linearIndependent_fin_of_span_eq_of_finrank_eq hw7_span hW₃_dim
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range w7))
  let e7 := extendLinearIndependentEquiv w7 hw7_li U hWU
  let S7 : Fin 3 → Finset (Fin 7) := ![{0, 1, 2}, {3, 4, 5}, {0, 1, 6}]
  have hempty7 : ∀ a : Fin 7, ∃ j : Fin 3, a ∉ S7 j := by decide
  have hcov7 : ∀ ab ∈ validCoordPairs S7,
      ab.1 ∈ ({0, 1} : Finset (Fin 7)) ∨ ab.2 ∈ ({0, 1} : Finset (Fin 7)) := by decide
  have hI2_coord := homogeneousPart_two_iInf_inl_coordSubspace_le_linearIdeal (K := K)
    (m := Module.finrank K U) S7 {0, 1} hempty7 hcov7
  let fam : Fin 3 → Submodule K ↥(LinearForms σ K) := ![P₁, P₂, P]
  have hfam_inf : (⨅ j : Fin 3, fam j) = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    exact h12 ▸ ⟨(Submodule.mem_iInf fam).mp hz 0, (Submodule.mem_iInf fam).mp hz 1⟩
  have hfI : f ∈ ⨅ j : Fin 3, linearIdeal (fam j) := by
    rw [Ideal.mem_iInf]; intro j; fin_cases j
    · exact (mem_minimalLinearSubspaces.mp hP₁).2
    · exact (mem_minimalLinearSubspaces.mp hP₂).2
    · exact (mem_minimalLinearSubspaces.mp hP).2
  have hmap_S7 : ∀ j : Fin 3,
      (coordSubspace K (Sum.inl '' (S7 j : Set (Fin 7)))).map e7.toLinearMap = fam j := by
    have hcomp : ((e7.toLinearMap ∘ varLinearForm K) ∘ Sum.inl) = w7 :=
      funext (extendLinearIndependentEquiv_inl w7 hw7_li U hWU)
    intro j
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, ← Set.image_comp, hcomp]
    fin_cases j
    · exact eq_span_image_three_of_finrank_three hw7_li hdim1 0 1 2
        (by decide) (by decide) (by decide) hx₀.2 hx₁.2 hx₂
    · exact eq_span_image_three_of_finrank_three hw7_li hdim2 3 4 5
        (by decide) (by decide) (by decide) (b₂ 0).2 (b₂ 1).2 (b₂ 2).2
    · exact eq_span_image_three_of_finrank_three hw7_li hdimP 0 1 6
        (by decide) (by decide) (by decide) hx₀.1 hx₁.1 hx₆P
  have hI2_le_Q : homogeneousPart (⨅ j : Fin 3, linearIdeal (fam j)) 2 ≤
      (linearIdeal Q).restrictScalars K := by
    intro q hq
    rcases mem_homogeneousPart.mp hq with ⟨hqI, hq2⟩
    let q' := (liftLinearEquiv e7).symm q
    have hq'2 : q'.IsHomogeneous 2 := by
      dsimp [q']; rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
      exact isHomogeneous_liftLinearMap e7.symm.toLinearMap hq2
    have hq'I : q' ∈ ⨅ j : Fin 3,
        linearIdeal (coordSubspace K (Sum.inl '' (S7 j : Set (Fin 7)))) := by
      rw [Ideal.mem_iInf]; intro j
      rw [← mem_linearIdeal_map_liftLinearEquiv_iff e7, hmap_S7 j,
        (liftLinearEquiv e7).apply_symm_apply]
      exact Ideal.mem_iInf.mp hqI j
    have hq'_01 := hI2_coord (mem_homogeneousPart.mpr ⟨hq'I, hq'2⟩)
    have hmap01 :
        (coordSubspace K (Sum.inl '' (({0, 1} : Finset (Fin 7)) : Set (Fin 7)))).map
          e7.toLinearMap ≤ Q := by
      rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · rw [Function.comp_apply, LinearEquiv.coe_coe,
          extendLinearIndependentEquiv_inl w7 hw7_li U hWU 0]
        exact hPP₁_le_Q hx₀
      · rw [Function.comp_apply, LinearEquiv.coe_coe,
          extendLinearIndependentEquiv_inl w7 hw7_li U hWU 1]
        exact hPP₁_le_Q hx₁
    have hq_mem : liftLinearEquiv e7 q' ∈ linearIdeal
        ((coordSubspace K (Sum.inl '' (({0, 1} : Finset (Fin 7)) : Set _))).map
          e7.toLinearMap) :=
      (mem_linearIdeal_map_liftLinearEquiv_iff e7 _ _).mpr hq'_01
    rw [(liftLinearEquiv e7).apply_symm_apply] at hq_mem
    exact linearIdeal_mono hmap01 hq_mem
  have hQ_le := le_iSup_of_homogeneousPart_two_le_linearIdeal fam hfam_inf hf3 hfI hQ
    hI2_le_Q
  have hsup_fam : (⨆ j : Fin 3, fam j) ≤ W₃ := by
    refine iSup_le fun j ↦ ?_; fin_cases j
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  exact hQ_not_W₃ (hQ_le.trans hsup_fam)

private lemma case_1e_bound {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 3)
    {P₁ P₂ P : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (h12 : P₁ ⊓ P₂ = ⊥)
    (hP_not : ¬ P ≤ P₁ ⊔ P₂)
    (hd₁ : Module.finrank K ↥(P ⊓ P₁) = 2) :
    Module.finrank K (linearSubspaceSpan f) ≤ 12 := by
  have hdim1 : Module.finrank K P₁ = 3 := (mem_minimalLinearSubspaces.mp hP₁).1.trans hr
  have hdim2 : Module.finrank K P₂ = 3 := (mem_minimalLinearSubspaces.mp hP₂).1.trans hr
  have hdimP : Module.finrank K P = 3 := (mem_minimalLinearSubspaces.mp hP).1.trans hr
  have hd₁₂ : Module.finrank K ↥(P ⊓ (P₁ ⊔ P₂)) = 2 := by
    have hlt : P ⊓ (P₁ ⊔ P₂) < P := lt_of_le_of_ne inf_le_left fun hEq ↦ hP_not (inf_eq_left.mp hEq)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_mono (inf_le_inf_left P le_sup_left : P ⊓ P₁ ≤ P ⊓ (P₁ ⊔ P₂))
    omega
  let W₃ : Submodule K ↥(LinearForms σ K) := P₁ ⊔ P₂ ⊔ P
  have hW₃_dim : Module.finrank K W₃ = 7 := by
    have hs12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, hdim1, hdim2] at hs12
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P
    rw [inf_comm, hd₁₂, hdimP] at hs; dsimp [W₃]; omega
  by_cases hall_W₃ : ∀ Q ∈ minimalLinearSubspaces f, Q ≤ W₃
  · have hLf : linearSubspaceSpan f ≤ W₃ := by rw [linearSubspaceSpan_def]; exact iSup₂_le hall_W₃
    exact (Submodule.finrank_mono hLf).trans (by omega)
  · push Not at hall_W₃
    obtain ⟨Q, hQ, hQ_not_W₃⟩ := hall_W₃
    have hdimQ : Module.finrank K Q = 3 := (mem_minimalLinearSubspaces.mp hQ).1.trans hr
    have hQ_not_12 : ¬ Q ≤ P₁ ⊔ P₂ := fun hle ↦ hQ_not_W₃ (hle.trans le_sup_left)
    by_cases hQ_e : (Module.finrank K ↥(Q ⊓ P₁) = 2 ∧ Q ⊓ P₂ = ⊥) ∨
        (Module.finrank K ↥(Q ⊓ P₂) = 2 ∧ Q ⊓ P₁ = ⊥)
    · rcases hQ_e with ⟨hQP₁_2, _⟩ | ⟨hQP₂_2, _⟩
      · -- Case 1.e.(ii): `dim (Q ⊓ P₁) = 2`
        have hint_dim : Module.finrank K ↥((P ⊓ P₁) ⊓ (Q ⊓ P₁)) = 1 ∨
            Module.finrank K ↥((P ⊓ P₁) ⊓ (Q ⊓ P₁)) = 2 := by
          have hs := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ P₁) (Q ⊓ P₁)
          have hle1 : Module.finrank K ↥((P ⊓ P₁) ⊔ (Q ⊓ P₁)) ≤ 3 :=
            hdim1 ▸ Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
          have hle2 : Module.finrank K ↥((P ⊓ P₁) ⊓ (Q ⊓ P₁)) ≤ 2 :=
            hd₁ ▸ Submodule.finrank_mono inf_le_left
          omega
        rcases hint_dim with h1 | h2
        · obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_ne_zero_of_ne_bot
            ((submodule_finrank_pos_iff (P := (P ⊓ P₁) ⊓ (Q ⊓ P₁))).mp (by omega))
          have hnot_P_x₀ : ¬ P ⊓ P₁ ≤ Submodule.span K ({x₀} : Set _) := by
            intro hle; have := Submodule.finrank_mono hle
            rw [finrank_span_singleton hx₀_ne, hd₁] at this; omega
          obtain ⟨x₁, hx₁, hx₁_not⟩ := exists_mem_notMem_of_not_le hnot_P_x₀
          have hnot_Q_P : ¬ Q ⊓ P₁ ≤ P ⊓ P₁ := by
            intro hle
            have := Submodule.finrank_mono (le_inf hle le_rfl); omega
          obtain ⟨x₂, hx₂, hx₂_not⟩ := exists_mem_notMem_of_not_le hnot_Q_P
          have hPP₁_eq : P ⊓ P₁ = Submodule.span K ({x₀, x₁} : Set _) := by
            have hli := linearIndependent_snoc_of_notMem_span
              (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hx₁_not)
            have hrng : Set.range (Fin.snoc ![x₀] x₁) = ({x₀, x₁} : Set _) := by
              ext z; simp; tauto
            refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
            · rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hx₀.1, hx₁]
            · rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin, hd₁]
          have hx₂_not_0 : x₂ ∉ Submodule.span K ({x₀} : Set _) := fun hm ↦
            hx₂_not (span_singleton_le_of_mem hx₀.1 hm)
          have hP₁_eq : P₁ = Submodule.span K ({x₀, x₁, x₂} : Set _) := by
            have hli1 := linearIndependent_snoc_of_notMem_span
              (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hx₁_not)
            have hrng1 : Set.range (Fin.snoc ![x₀] x₁) = ({x₀, x₁} : Set _) := by
              ext z; simp; tauto
            have hli2 := linearIndependent_snoc_of_notMem_span hli1
              (by rw [hrng1, ← hPP₁_eq]; exact hx₂_not)
            have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₁) x₂) = ({x₀, x₁, x₂} : Set _) := by
              ext z; simp; tauto
            refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
            · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀.1.2, hx₁.2, hx₂.2]
            · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdim1]
          let b₂ : Module.Basis (Fin 3) K P₂ := (Module.finBasis K P₂).reindex (finCongr hdim2)
          obtain ⟨x₆, hx₆P, hx₆_not⟩ := exists_mem_notMem_of_not_le hP_not
          obtain ⟨x₇, hx₇Q, hx₇_not⟩ := exists_mem_notMem_of_not_le hQ_not_W₃
          have hP_eq : P = Submodule.span K ({x₀, x₁, x₆} : Set _) := by
            have hli1 := linearIndependent_snoc_of_notMem_span
              (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hx₁_not)
            have hrng1 : Set.range (Fin.snoc ![x₀] x₁) = ({x₀, x₁} : Set _) := by
              ext z; simp; tauto
            have hx₆_n01 : x₆ ∉ Submodule.span K ({x₀, x₁} : Set _) := fun hm ↦
              hx₆_not (Submodule.mem_sup_left
                (Submodule.span_le.mpr (by rintro _ (rfl | rfl); exacts [hx₀.1.2, hx₁.2]) hm))
            have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
            have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₁) x₆) = ({x₀, x₁, x₆} : Set _) := by
              ext z; simp; tauto
            refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
            · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀.1.1, hx₁.1, hx₆P]
            · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdimP]
          have hQ_eq : Q = Submodule.span K ({x₀, x₂, x₇} : Set _) := by
            have hli1 := linearIndependent_snoc_of_notMem_span
              (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hx₂_not_0)
            have hrng1 : Set.range (Fin.snoc ![x₀] x₂) = ({x₀, x₂} : Set _) := by
              ext z; simp; tauto
            have hx₇_n02 : x₇ ∉ Submodule.span K ({x₀, x₂} : Set _) := fun hm ↦
              hx₇_not (Submodule.mem_sup_left (Submodule.mem_sup_left
                (Submodule.span_le.mpr (by rintro _ (rfl | rfl); exacts [hx₀.1.2, hx₂.2]) hm)))
            have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
            have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₂) x₇) = ({x₀, x₂, x₇} : Set _) := by
              ext z; simp; tauto
            refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
            · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀.2.1, hx₂.1, hx₇Q]
            · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdimQ]
          have hW4_dim : Module.finrank K ↥(W₃ ⊔ Q) = 8 := by
            have hlt : Q ⊓ W₃ < Q :=
              lt_of_le_of_ne inf_le_left fun hEq ↦ hQ_not_W₃ (inf_eq_left.mp hEq)
            have := Submodule.finrank_lt_finrank_of_lt hlt
            have := Submodule.finrank_mono
              (inf_le_inf_left Q (le_sup_left.trans le_sup_left) : Q ⊓ P₁ ≤ Q ⊓ W₃)
            have hs := Submodule.finrank_sup_add_finrank_inf_eq W₃ Q
            rw [inf_comm] at hs; omega
          let w8 : Fin 8 → ↥(LinearForms σ K) :=
            ![x₀, x₁, x₂, (b₂ 0).1, (b₂ 1).1, (b₂ 2).1, x₆, x₇]
          have hw8_span : Submodule.span K (Set.range w8) = W₃ ⊔ Q := by
            refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
            · rintro _ ⟨i, rfl⟩; fin_cases i
              · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.mem_sup_left hx₀.1.2))
              · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.mem_sup_left hx₁.2))
              · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.mem_sup_left hx₂.2))
              · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.mem_sup_right (b₂ 0).2))
              · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.mem_sup_right (b₂ 1).2))
              · exact Submodule.mem_sup_left (Submodule.mem_sup_left
                  (Submodule.mem_sup_right (b₂ 2).2))
              · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₆P)
              · exact Submodule.mem_sup_right hx₇Q
            · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
              exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
                Submodule.subset_span ⟨2, rfl⟩]
            · intro z hz
              have hb : (⟨z, hz⟩ : P₂) ∈ Submodule.span K (Set.range b₂) := by
                rw [b₂.span_eq]; trivial
              have hm : z ∈ (Submodule.span K (Set.range b₂)).map P₂.subtype := ⟨⟨z, hz⟩, hb, rfl⟩
              rw [Submodule.map_span, ← Set.range_comp] at hm
              refine Submodule.span_mono ?_ hm
              rintro _ ⟨j, rfl⟩; fin_cases j; exacts [⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
            · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
              exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
                Submodule.subset_span ⟨6, rfl⟩]
            · rw [hQ_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
              exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨2, rfl⟩,
                Submodule.subset_span ⟨7, rfl⟩]
          have hw8_li : LinearIndependent K w8 :=
            linearIndependent_fin_of_span_eq_of_finrank_eq hw8_span hW4_dim
          let S8 : Fin 4 → Finset (Fin 8) := ![{0, 1, 2}, {3, 4, 5}, {0, 1, 6}, {0, 2, 7}]
          have hempty8 : ∀ a : Fin 8, ∃ j : Fin 4, a ∉ S8 j := by decide
          have hcard8 : 8 + (validCoordPairs S8).card ≤ 12 := by decide
          refine finrank_linearSubspaceSpan_le_of_dependsOnAtMost
            (dependsOnAtMost_mono hcard8
              (dependsOnAtMost_of_coord_witness hf3 w8 hw8_li S8 hempty8 fun j ↦ ?_))
          fin_cases j <;> dsimp [S8]
          · rw [eq_span_image_three_of_finrank_three hw8_li hdim1 0 1 2
              (by decide) (by decide) (by decide) hx₀.1.2 hx₁.2 hx₂.2]
            exact (mem_minimalLinearSubspaces.mp hP₁).2
          · rw [eq_span_image_three_of_finrank_three hw8_li hdim2 3 4 5
              (by decide) (by decide) (by decide) (b₂ 0).2 (b₂ 1).2 (b₂ 2).2]
            exact (mem_minimalLinearSubspaces.mp hP₂).2
          · rw [eq_span_image_three_of_finrank_three hw8_li hdimP 0 1 6
              (by decide) (by decide) (by decide) hx₀.1.1 hx₁.1 hx₆P]
            exact (mem_minimalLinearSubspaces.mp hP).2
          · rw [eq_span_image_three_of_finrank_three hw8_li hdimQ 0 2 7
              (by decide) (by decide) (by decide) hx₀.2.1 hx₂.1 hx₇Q]
            exact (mem_minimalLinearSubspaces.mp hQ).2
        · exact (case_1e_ii_same_false hf3 hr hP₁ hP₂ hP hQ h12 hP_not hQ_not_W₃
            hW₃_dim hd₁ h2).elim
      · exact case_1e_i_bound hf3 hr hP₁ hP₂ hP hQ hP_not hQ_not_W₃ hW₃_dim hd₁ hQP₂_2
    · push Not at hQ_e
      exact finrank_linearSubspaceSpan_le_of_dependsOnAtMost
        (dependsOnAtMost_twelve_of_non_case1e hf3 hr hP₁ hP₂ hQ h12 hQ_not_12
          (fun h ↦ hQ_e.1 h.1 h.2) (fun h ↦ hQ_e.2 h.1 h.2))

private lemma case_2_bound {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 3)
    (hpairs_ne_bot : ∀ Q ∈ minimalLinearSubspaces f, ∀ R ∈ minimalLinearSubspaces f, Q ⊓ R ≠ ⊥)
    {P₁ P₂ : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hL_dim : Module.finrank K ↥(P₁ ⊓ P₂) = 1) :
    Module.finrank K (linearSubspaceSpan f) ≤ 12 := by
  have hdim1 : Module.finrank K P₁ = 3 := (mem_minimalLinearSubspaces.mp hP₁).1.trans hr
  have hdim2 : Module.finrank K P₂ = 3 := (mem_minimalLinearSubspaces.mp hP₂).1.trans hr
  let L := P₁ ⊓ P₂
  have hL_dim' : Module.finrank K L = 1 := hL_dim
  let U := P₁ ⊔ P₂
  have hU_dim : Module.finrank K U = 5 := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [hdim1, hdim2, hL_dim] at hs; dsimp [U]; omega
  by_cases hex_2a : ∃ P ∈ minimalLinearSubspaces f, ¬ P ≤ U ∧ ¬ L ≤ P
  · obtain ⟨P, hP, hP_not_U, hL_not_P⟩ := hex_2a
    have hdimP : Module.finrank K P = 3 := (mem_minimalLinearSubspaces.mp hP).1.trans hr
    have hPL_bot : P ⊓ L = ⊥ := by
      by_contra hne
      have hpos := submodule_finrank_pos_iff.mpr hne
      have hEq := Submodule.eq_of_le_of_finrank_eq (inf_le_right : P ⊓ L ≤ L) (by
        have := Submodule.finrank_mono (inf_le_right : P ⊓ L ≤ L); omega)
      exact hL_not_P (hEq ▸ inf_le_left)
    have hPU_le2 : Module.finrank K ↥(P ⊓ U) ≤ 2 := by
      have hlt : P ⊓ U < P := lt_of_le_of_ne inf_le_left fun hEq ↦ hP_not_U (inf_eq_left.mp hEq)
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hd1 : Module.finrank K ↥(P ⊓ P₁) = 1 := by
      have hpos := submodule_finrank_pos_iff.mpr (hpairs_ne_bot P hP P₁ hP₁)
      by_contra hne1
      have hge2 : 2 ≤ Module.finrank K ↥(P ⊓ P₁) := by omega
      have hEqU : P ⊓ P₁ = P ⊓ U := Submodule.eq_of_le_of_finrank_eq
        (inf_le_inf_left P le_sup_left) (by
          have := Submodule.finrank_mono (inf_le_inf_left P le_sup_left : P ⊓ P₁ ≤ P ⊓ U); omega)
      have hle_bot : P ⊓ P₂ ≤ P ⊓ L := by
        intro x ⟨hxP, hx2⟩
        have hxU : x ∈ P ⊓ P₁ := hEqU.symm ▸ ⟨hxP, Submodule.mem_sup_right hx2⟩
        exact ⟨hxP, hxU.2, hx2⟩
      exact hpairs_ne_bot P hP P₂ hP₂ (eq_bot_iff.mpr (hle_bot.trans (eq_bot_iff.mp hPL_bot)))
    have hd2 : Module.finrank K ↥(P ⊓ P₂) = 1 := by
      have hpos := submodule_finrank_pos_iff.mpr (hpairs_ne_bot P hP P₂ hP₂)
      by_contra hne1
      have hge2 : 2 ≤ Module.finrank K ↥(P ⊓ P₂) := by omega
      have hEqU : P ⊓ P₂ = P ⊓ U := Submodule.eq_of_le_of_finrank_eq
        (inf_le_inf_left P le_sup_right) (by
          have := Submodule.finrank_mono (inf_le_inf_left P le_sup_right : P ⊓ P₂ ≤ P ⊓ U); omega)
      have hle_bot : P ⊓ P₁ ≤ P ⊓ L := by
        intro x ⟨hxP, hx1⟩
        have hxU : x ∈ P ⊓ P₂ := hEqU.symm ▸ ⟨hxP, Submodule.mem_sup_left hx1⟩
        exact ⟨hxP, hx1, hxU.2⟩
      exact hpairs_ne_bot P hP P₁ hP₁ (eq_bot_iff.mpr (hle_bot.trans (eq_bot_iff.mp hPL_bot)))
    have hPU_dim : Module.finrank K ↥(P ⊓ U) = 2 := by
      have hinf0 : (P ⊓ P₁) ⊓ (P ⊓ P₂) = ⊥ := by
        rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩; exact hPL_bot ▸ ⟨hx1.1, hx1.2, hx2.2⟩
      have hs := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ P₁) (P ⊓ P₂)
      rw [hinf0, finrank_bot, add_zero, hd1, hd2] at hs
      have hle := Submodule.finrank_mono
        (sup_le (inf_le_inf_left P le_sup_left) (inf_le_inf_left P le_sup_right) :
          (P ⊓ P₁) ⊔ (P ⊓ P₂) ≤ P ⊓ U)
      omega
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := exists_ne_zero_of_ne_bot (hpairs_ne_bot P₁ hP₁ P₂ hP₂)
    obtain ⟨x₁, hx₁, hx₁_ne⟩ := exists_ne_zero_of_ne_bot (hpairs_ne_bot P hP P₁ hP₁)
    obtain ⟨x₃, hx₃, hx₃_ne⟩ := exists_ne_zero_of_ne_bot (hpairs_ne_bot P hP P₂ hP₂)
    have hx₁_not_x₀ : x₁ ∉ Submodule.span K ({x₀} : Set _) := fun hm ↦
      hx₁_ne ((Submodule.mem_bot K).mp
        (hPL_bot ▸ ⟨hx₁.1, span_singleton_le_of_mem hx₀ hm⟩))
    have hx₃_not_x₀ : x₃ ∉ Submodule.span K ({x₀} : Set _) := fun hm ↦
      hx₃_ne ((Submodule.mem_bot K).mp
        (hPL_bot ▸ ⟨hx₃.1, span_singleton_le_of_mem hx₀ hm⟩))
    have hx₃_not_x₁ : x₃ ∉ Submodule.span K ({x₁} : Set _) := fun hm ↦
      hx₃_ne ((Submodule.mem_bot K).mp
        (hPL_bot ▸ ⟨hx₃.1, span_singleton_le_of_mem hx₁.2 hm, hx₃.2⟩))
    obtain ⟨x₂, hx₂, hP₁_eq⟩ := exists_extend_two_to_three hdim1 hx₀.1 hx₁.2 hx₀_ne hx₁_not_x₀
    obtain ⟨x₄, hx₄, hP₂_eq⟩ := exists_extend_two_to_three hdim2 hx₀.2 hx₃.2 hx₀_ne hx₃_not_x₀
    obtain ⟨x₅, hx₅P, hx₅_not⟩ := exists_mem_notMem_of_not_le hP_not_U
    have hP_eq : P = Submodule.span K ({x₁, x₃, x₅} : Set _) := by
      have hli1 := linearIndependent_snoc_of_notMem_span
        (linearIndependent_unique ![x₁] hx₁_ne) (by simpa using hx₃_not_x₁)
      have hrng1 : Set.range (Fin.snoc ![x₁] x₃) = ({x₁, x₃} : Set _) := by
        ext z; simp; tauto
      have hx₅_n13 : x₅ ∉ Submodule.span K ({x₁, x₃} : Set _) := fun hm ↦
        hx₅_not (Submodule.span_le.mpr (by
          rintro _ (rfl | rfl)
          exacts [Submodule.mem_sup_left hx₁.2, Submodule.mem_sup_right hx₃.2]) hm)
      have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
      have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₁] x₃) x₅) = ({x₁, x₃, x₅} : Set _) := by
        ext z; simp; tauto
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₁.1, hx₃.1, hx₅P]
      · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdimP]
    have hW3_dim : Module.finrank K ↥(U ⊔ P) = 6 := by
      have hs := Submodule.finrank_sup_add_finrank_inf_eq U P
      rw [inf_comm, hPU_dim, hU_dim, hdimP] at hs; omega
    let w6 : Fin 6 → ↥(LinearForms σ K) := ![x₀, x₁, x₂, x₃, x₄, x₅]
    have hw6_span : Submodule.span K (Set.range w6) = U ⊔ P := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le ?_ ?_) ?_)
      · rintro _ ⟨i, rfl⟩; fin_cases i
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.1)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₁.2)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₂)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₃.2)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₄)
        · exact Submodule.mem_sup_right hx₅P
      · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
        exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
          Submodule.subset_span ⟨2, rfl⟩]
      · rw [hP₂_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
        exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨3, rfl⟩,
          Submodule.subset_span ⟨4, rfl⟩]
      · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
        exacts [Submodule.subset_span ⟨1, rfl⟩, Submodule.subset_span ⟨3, rfl⟩,
          Submodule.subset_span ⟨5, rfl⟩]
    have hw6_li : LinearIndependent K w6 :=
      linearIndependent_fin_of_span_eq_of_finrank_eq hw6_span hW3_dim
    let S6 : Fin 3 → Finset (Fin 6) := ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}]
    have hempty6 : ∀ a : Fin 6, ∃ j : Fin 3, a ∉ S6 j := by decide
    have hcard6 : 6 + (validCoordPairs S6).card ≤ 12 := by decide
    refine finrank_linearSubspaceSpan_le_of_dependsOnAtMost
      (dependsOnAtMost_mono hcard6
        (dependsOnAtMost_of_coord_witness hf3 w6 hw6_li S6 hempty6 fun j ↦ ?_))
    fin_cases j <;> dsimp [S6]
    · rw [eq_span_image_three_of_finrank_three hw6_li hdim1 0 1 2
        (by decide) (by decide) (by decide) hx₀.1 hx₁.2 hx₂]
      exact (mem_minimalLinearSubspaces.mp hP₁).2
    · rw [eq_span_image_three_of_finrank_three hw6_li hdim2 0 3 4
        (by decide) (by decide) (by decide) hx₀.2 hx₃.2 hx₄]
      exact (mem_minimalLinearSubspaces.mp hP₂).2
    · rw [eq_span_image_three_of_finrank_three hw6_li hdimP 1 3 5
        (by decide) (by decide) (by decide) hx₁.1 hx₃.1 hx₅P]
      exact (mem_minimalLinearSubspaces.mp hP).2
  · -- Case 2b: every `P ∈ 𝒫_f` satisfies `P ≤ U ∨ L ≤ P`
    have hall_UL : ∀ P ∈ minimalLinearSubspaces f, P ≤ U ∨ L ≤ P := by
      intro P hP; by_contra hnot; push Not at hnot; exact hex_2a ⟨P, hP, hnot.1, hnot.2⟩
    obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
    let f_red := reducedPoly L C hLC f
    have hf_red3 : f_red.IsHomogeneous 3 := isHomogeneous_reducedPoly L C hLC hf3
    have hr_red : sliceRank f_red = 2 := by
      rw [sliceRank_reducedPoly L C hLC hP₁ inf_le_left, hr, hL_dim]
    have hLf_sub : linearSubspaceSpan f ≤ U ⊔ (linearSubspaceSpan f_red).map (quotientIncl C) := by
      rw [linearSubspaceSpan_def]
      refine iSup₂_le fun P hP ↦ ?_
      rcases hall_UL P hP with hPU | hLP
      · exact hPU.trans le_sup_left
      · exact (le_sup_map_quotientIncl_linearSubspaceSpan L C hLC hP hLP).trans
          (sup_le_sup_right (inf_le_left.trans le_sup_left) _)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U
      ((linearSubspaceSpan f_red).map (quotientIncl C))
    rw [finrank_map_quotientIncl] at hsup
    have hred6 := finrank_linearSubspaceSpan_le_six_of_sliceRank_two hf_red3 hr_red
    have hmono := Submodule.finrank_mono hLf_sub
    omega

/-! ### Main Bounds for `c(3)` -/

/-- For every homogeneous cubic polynomial `f` of slice rank `3` over an arbitrary field `K`,
`dim_K L_f ≤ 12`. -/
theorem finrank_linearSubspaceSpan_le_twelve_of_sliceRank_three {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 3) :
    Module.finrank K (linearSubspaceSpan f) ≤ 12 := by
  by_cases hex_disj : ∃ P₁ ∈ minimalLinearSubspaces f, ∃ P₂ ∈ minimalLinearSubspaces f,
      P₁ ⊓ P₂ = ⊥
  · -- Case 1: `∃ P₁, P₂ ∈ 𝒫_f, P₁ ⊓ P₂ = ⊥`
    obtain ⟨P₁, hP₁, P₂, hP₂, h12⟩ := hex_disj
    by_cases hall_12 : ∀ P ∈ minimalLinearSubspaces f, P ≤ P₁ ⊔ P₂
    · have hLf : linearSubspaceSpan f ≤ P₁ ⊔ P₂ := by
        rw [linearSubspaceSpan_def]; exact iSup₂_le hall_12
      have hs := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
      rw [(mem_minimalLinearSubspaces.mp hP₁).1, (mem_minimalLinearSubspaces.mp hP₂).1, hr] at hs
      have := Submodule.finrank_mono hLf; omega
    · push Not at hall_12
      obtain ⟨P, hP, hP_not⟩ := hall_12
      by_cases hP_e : (Module.finrank K ↥(P ⊓ P₁) = 2 ∧ P ⊓ P₂ = ⊥) ∨
          (Module.finrank K ↥(P ⊓ P₂) = 2 ∧ P ⊓ P₁ = ⊥)
      · rcases hP_e with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact case_1e_bound hf3 hr hP₁ hP₂ hP h12 hP_not h1
        · exact case_1e_bound hf3 hr hP₂ hP₁ hP ((inf_comm _ _).trans h12) (by rwa [sup_comm]) h1
      · push Not at hP_e
        exact finrank_linearSubspaceSpan_le_of_dependsOnAtMost
          (dependsOnAtMost_twelve_of_non_case1e hf3 hr hP₁ hP₂ hP h12 hP_not
            (fun h ↦ hP_e.1 h.1 h.2) (fun h ↦ hQ_e_aux hP_e.2 h))
  · push Not at hex_disj
    by_cases hex_dim1 : ∃ P₁ ∈ minimalLinearSubspaces f, ∃ P₂ ∈ minimalLinearSubspaces f,
        Module.finrank K ↥(P₁ ⊓ P₂) = 1
    · -- Case 2: pairwise nontrivial intersections, with some pair meeting in dimension `1`
      obtain ⟨P₁, hP₁, P₂, hP₂, hL1⟩ := hex_dim1
      exact case_2_bound hf3 hr hex_disj hP₁ hP₂ hL1
    · -- Case 3: every distinct pair in `𝒫_f` meets in dimension `2`
      push Not at hex_dim1
      obtain ⟨P₀, hP₀⟩ := exists_mem_minimalLinearSubspaces hf3 (by omega)
      let ι := ↥(minimalLinearSubspaces f)
      have : Nonempty ι := ⟨⟨P₀, hP₀⟩⟩
      have hpairs2 : ∀ x y : ι, x ≠ y → Module.finrank K ↥(x.1 ⊓ y.1) = 2 := by
        intro x y hxy
        have hpos := submodule_finrank_pos_iff.mpr (hex_disj x.1 x.2 y.1 y.2)
        have hne1 := hex_dim1 x.1 x.2 y.1 y.2
        have hlt : x.1 ⊓ y.1 < x.1 := lt_of_le_of_ne inf_le_left fun hEq ↦
          hxy (Subtype.ext (Submodule.eq_of_le_of_finrank_eq
            (inf_eq_left.mp hEq)
            (((mem_minimalLinearSubspaces.mp x.2).1.trans hr).trans
              ((mem_minimalLinearSubspaces.mp y.2).1.trans hr).symm)))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [(mem_minimalLinearSubspaces.mp x.2).1, hr] at this
        omega
      have hdich := two_le_finrank_iInf_or_finrank_iSup_le_four
        (fun x : ι ↦ x.1) (fun x ↦ (mem_minimalLinearSubspaces.mp x.2).1.trans hr) hpairs2
      rcases hdich with hInf_ge2 | hSup_le4
      · let Q₀ : Submodule K ↥(LinearForms σ K) := ⨅ P ∈ minimalLinearSubspaces f, P
        have hQ₀_eq : Q₀ = ⨅ x : ι, x.1 := by
          ext x
          simp only [Submodule.mem_iInf, Q₀]
          exact ⟨fun h ⟨P, hP⟩ ↦ h P hP, fun h P hP ↦ h ⟨P, hP⟩⟩
        have hQ₀_ge2 : 2 ≤ Module.finrank K Q₀ := by rwa [hQ₀_eq]
        have hQP₀ : Q₀ ≤ P₀ := iInf₂_le P₀ hP₀
        have hQ₀_le3 : Module.finrank K Q₀ ≤ 3 :=
          ((mem_minimalLinearSubspaces.mp hP₀).1.trans hr) ▸ Submodule.finrank_mono hQP₀
        obtain ⟨C, hQC⟩ := Submodule.exists_isCompl Q₀
        let f_red := reducedPoly Q₀ C hQC f
        have hf_red3 : f_red.IsHomogeneous 3 := isHomogeneous_reducedPoly Q₀ C hQC hf3
        have hr_red : sliceRank f_red = 3 - Module.finrank K Q₀ := by
          rw [sliceRank_reducedPoly Q₀ C hQC hP₀ hQP₀, hr]
        have hLf_sub :
            linearSubspaceSpan f ≤ Q₀ ⊔ (linearSubspaceSpan f_red).map (quotientIncl C) := by
          rw [linearSubspaceSpan_def]
          exact iSup₂_le fun P hP ↦
            le_sup_map_quotientIncl_linearSubspaceSpan Q₀ C hQC hP (iInf₂_le P hP)
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq Q₀
          ((linearSubspaceSpan f_red).map (quotientIncl C))
        rw [finrank_map_quotientIncl] at hsup
        have hmono := Submodule.finrank_mono hLf_sub
        by_cases hq3 : Module.finrank K Q₀ = 3
        · have hr0 : sliceRank f_red = 0 := by omega
          have hf0 : f_red = 0 :=
            (sliceRank_eq_zero_iff_of_isHomogeneous hf_red3 (by omega)).mp hr0
          have h0_dim : Module.finrank K (linearSubspaceSpan f_red) = 0 := by
            rw [hf0, linearSubspaceSpan_zero, finrank_bot]
          omega
        · have hq2 : Module.finrank K Q₀ = 2 := by omega
          have hr1 : sliceRank f_red = 1 := by omega
          have hred3 := finrank_linearSubspaceSpan_le_three_of_sliceRank_one hf_red3 hr1
          omega
      · have hLf_eq : linearSubspaceSpan f = ⨆ x : ι, x.1 := by
          rw [linearSubspaceSpan_def]
          exact le_antisymm
            (iSup₂_le fun P hP ↦ le_iSup (fun x : ι ↦ x.1) ⟨P, hP⟩)
            (iSup_le fun x ↦ le_iSup₂ (f := fun P _ ↦ P) x.1 x.2)
        rw [hLf_eq]
        omega
where
  hQ_e_aux {A B : Prop} (hn : A → ¬ B) (h : A ∧ B) : False := hn h.1 h.2

/-- Over every field `K`, `c(3) ≤ 12`. -/
theorem maxCubicLinearSubspaceDim_three_le_twelve (K : Type*) [Field K] :
    maxCubicLinearSubspaceDim K 3 ≤ 12 := by
  rw [maxCubicLinearSubspaceDim_def]
  refine csSup_le (cubicLinearSubspaceDims_nonempty K 3) fun d hd ↦ ?_
  rcases mem_cubicLinearSubspaceDims.mp hd with ⟨n, f, hf3, hr3, rfl⟩
  exact finrank_linearSubspaceSpan_le_twelve_of_sliceRank_three hf3 hr3

/-- Over every field `K`, `10 ≤ c(3) ≤ 12`. -/
theorem maxCubicLinearSubspaceDim_three_bounds (K : Type*) [Field K] :
    10 ≤ maxCubicLinearSubspaceDim K 3 ∧ maxCubicLinearSubspaceDim K 3 ≤ 12 := by
  refine ⟨?_, maxCubicLinearSubspaceDim_three_le_twelve K⟩
  have hlo := choose_add_one_le_maxCubicLinearSubspaceDim K (r := 3) (by omega)
  have hc : Nat.choose (3 + 1) 2 = 6 := by decide
  omega

end

end Papers.arxiv_2206_09121
