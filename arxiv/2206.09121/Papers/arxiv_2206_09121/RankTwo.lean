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

public import Papers.arxiv_2206_09121.CubicStructure

/-!
# Exact Dimension Bound `c(2) = 6` for Cubics of Slice Rank `2`

This module proves that every homogeneous cubic polynomial `f` of slice rank `2` over an arbitrary
field `K` satisfies `dim_K L_f ≤ 6`, establishing the exact value `c(2) = 6` (`main.tex:235, 574`,
citing `[KP, Theorem 3.7]`, proved here unconditionally over arbitrary fields).

## Main declarations

* `Papers.arxiv_2206_09121.finrank_linearSubspaceSpan_le_six_of_sliceRank_two`: for any
  homogeneous cubic `f` of slice rank `2` over a field `K`, `dim_K L_f ≤ 6`.
* `Papers.arxiv_2206_09121.maxCubicLinearSubspaceDim_two`: exact value `c(2) = 6`.
* `Papers.arxiv_2206_09121.linearIndependent_unique` and
  `Papers.arxiv_2206_09121.span_singleton_le_of_mem`: singleton linear-independence and span
  containment helpers shared with downstream rank-`3` submodules.

## Source correspondence

* Section 1 (`main.tex:235`) and Section 4.2 (`main.tex:574`): `maxCubicLinearSubspaceDim_two` and
  `finrank_linearSubspaceSpan_le_six_of_sliceRank_two`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

lemma linearIndependent_unique {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : Fin 1 → V) (hf : f 0 ≠ 0) :
    LinearIndependent K f := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
  exact (smul_eq_zero.mp hc).resolve_right hf

lemma span_singleton_le_of_mem {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    {P : Submodule K V} {x : V} (hx : x ∈ P) :
    Submodule.span K ({x} : Set V) ≤ P :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)

private lemma not_sliceRank_two_of_five_coord_caseA {K : Type*} [Field K] {m : ℕ}
    {g : MvPolynomial (Fin 7 ⊕ Fin m) K} (hg_rk : sliceRank g = 2)
    (hg1 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({0, 1} : Set (Fin 7)))))
    (hg2 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({2, 3} : Set (Fin 7)))))
    (hg4 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({2, 5} : Set (Fin 7)))))
    (hg5 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({2, 6} : Set (Fin 7)))))
    (hg_hom : g.IsHomogeneous 3) : False := by
  have hg_x2 : g ∈ linearIdeal
      (coordSubspace K (({Sum.inl 2} : Finset (Fin 7 ⊕ Fin m)) : Set (Fin 7 ⊕ Fin m))) := by
    rw [mem_linearIdeal_coordSubspace_iff]
    intro d hd
    have hcd : g.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hd3 : ∑ z ∈ d.support, d z = 3 := by
      have h1 := hg_hom hcd
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    refine ⟨Sum.inl 2, by simp, ?_⟩
    by_contra hd2_zero
    obtain ⟨_, ⟨a₁, ha₁, rfl⟩, hd_a₁⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg1 d hd
    obtain ⟨_, ⟨a₂, ha₂, rfl⟩, hd_a₂⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg2 d hd
    obtain ⟨_, ⟨a₄, ha₄, rfl⟩, hd_a₄⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg4 d hd
    obtain ⟨_, ⟨a₅, ha₅, rfl⟩, hd_a₅⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg5 d hd
    have ha₂_eq : a₂ = 3 := by
      rcases ha₂ with rfl | rfl
      · exact (hd_a₂ hd2_zero).elim
      · rfl
    have ha₄_eq : a₄ = 5 := by
      rcases ha₄ with rfl | rfl
      · exact (hd_a₄ hd2_zero).elim
      · rfl
    have ha₅_eq : a₅ = 6 := by
      rcases ha₅ with rfl | rfl
      · exact (hd_a₅ hd2_zero).elim
      · rfl
    subst ha₂_eq ha₄_eq ha₅_eq
    have ha₁_lt : a₁.1 ≤ 1 := by rcases ha₁ with rfl | rfl <;> decide
    let S4 : Finset (Fin 7 ⊕ Fin m) := {Sum.inl a₁, Sum.inl 3, Sum.inl 5, Sum.inl 6}
    have hS4_sub : S4 ⊆ d.support := by
      intro z hz
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact Finsupp.mem_support_iff.mpr ‹_›
    have hcard4 : S4.card = 4 := by
      have hne1 : a₁ ≠ 3 ∧ a₁ ≠ 5 ∧ a₁ ≠ 6 := by
        refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; simp at ha₁_lt)
      simp [S4, hne1.1, hne1.2.1, hne1.2.2]
    have hsum4 : 4 ≤ ∑ z ∈ d.support, d z := by
      calc
        4 = ∑ _ ∈ S4, 1 := by simp [hcard4]
        _ ≤ ∑ z ∈ S4, d z := Finset.sum_le_sum fun z hz ↦
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hS4_sub hz))
        _ ≤ ∑ z ∈ d.support, d z := Finset.sum_le_sum_of_subset hS4_sub
    omega
  have hle1 : sliceRank g ≤ 1 :=
    (sliceRank_le_of_mem_linearIdeal hg_x2).trans
      (finrank_coordSubspace ({Sum.inl 2} : Finset (Fin 7 ⊕ Fin m))).le
  omega

private lemma not_sliceRank_two_of_five_coord_caseB {K : Type*} [Field K] {m : ℕ}
    {g : MvPolynomial (Fin 7 ⊕ Fin m) K} (hg_rk : sliceRank g = 2)
    (hg1 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({0, 1} : Set (Fin 7)))))
    (hg3 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({4} ∪ {0} : Set (Fin 7)))))
    (hg4 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({2, 5} : Set (Fin 7)))))
    (hg5 : g ∈ linearIdeal (coordSubspace K (Sum.inl '' ({3, 6} : Set (Fin 7)))))
    (hg_hom : g.IsHomogeneous 3) : False := by
  have hg_x0 : g ∈ linearIdeal
      (coordSubspace K (({Sum.inl 0} : Finset (Fin 7 ⊕ Fin m)) : Set (Fin 7 ⊕ Fin m))) := by
    rw [mem_linearIdeal_coordSubspace_iff]
    intro d hd
    have hcd : g.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hd3 : ∑ z ∈ d.support, d z = 3 := by
      have h1 := hg_hom hcd
      simpa [Finsupp.weight_apply, Finsupp.sum] using h1
    refine ⟨Sum.inl 0, by simp, ?_⟩
    by_contra hd0_zero
    obtain ⟨_, ⟨a₁, ha₁, rfl⟩, hd_a₁⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg1 d hd
    obtain ⟨_, ⟨a₃, ha₃, rfl⟩, hd_a₃⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg3 d hd
    obtain ⟨_, ⟨a₄, ha₄, rfl⟩, hd_a₄⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg4 d hd
    obtain ⟨_, ⟨a₅, ha₅, rfl⟩, hd_a₅⟩ := (mem_linearIdeal_coordSubspace_iff _ g).mp hg5 d hd
    have ha₁_eq : a₁ = 1 := by
      rcases ha₁ with rfl | rfl
      · exact (hd_a₁ hd0_zero).elim
      · rfl
    have ha₃_eq : a₃ = 4 := by
      rcases ha₃ with rfl | rfl
      · rfl
      · exact (hd_a₃ hd0_zero).elim
    subst ha₁_eq ha₃_eq
    let S4_fin7 : Finset (Fin 7) := {1, 4, a₄, a₅}
    let S4 : Finset (Fin 7 ⊕ Fin m) := S4_fin7.map ⟨Sum.inl, Sum.inl_injective⟩
    have hS4_sub : S4 ⊆ d.support := by
      intro z hz
      simp only [S4, S4_fin7, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz with ⟨_, rfl | rfl | rfl | rfl, rfl⟩ <;> exact Finsupp.mem_support_iff.mpr ‹_›
    have ha₄_val : a₄ = 2 ∨ a₄ = 5 := ha₄
    have ha₅_val : a₅ = 3 ∨ a₅ = 6 := ha₅
    have hcard7 : S4_fin7.card = 4 := by
      dsimp only [S4_fin7]
      rcases ha₄_val with rfl | rfl <;> rcases ha₅_val with rfl | rfl <;> decide
    have hcard4 : S4.card = 4 := (Finset.card_map _).trans hcard7
    have hsum4 : 4 ≤ ∑ z ∈ d.support, d z := by
      calc
        4 = ∑ _ ∈ S4, 1 := by simp [hcard4]
        _ ≤ ∑ z ∈ S4, d z := Finset.sum_le_sum fun z hz ↦
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hS4_sub hz))
        _ ≤ ∑ z ∈ d.support, d z := Finset.sum_le_sum_of_subset hS4_sub
    omega
  have hle1 : sliceRank g ≤ 1 :=
    (sliceRank_le_of_mem_linearIdeal hg_x0).trans
      (finrank_coordSubspace ({Sum.inl 0} : Finset (Fin 7 ⊕ Fin m))).le
  omega

private lemma range_pair_eq {α : Type*} (a b : α) :
    Set.range ![a, b] = ({a, b} : Set α) := by
  ext z
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

private lemma span_pair_eq_of_finrank_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : Submodule K V} (hQd : Module.finrank K Q = 2)
    {a b : V} (ha : a ∈ Q) (ha0 : a ≠ 0) (hb : b ∈ Q)
    (hb_not : b ∉ Submodule.span K ({a} : Set V)) :
    Q = Submodule.span K ({a, b} : Set V) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [ha, hb]
  · have hli1 := linearIndependent_snoc_of_notMem_span
      (linearIndependent_unique ![a] ha0) (by simpa using hb_not)
    have hrng : Set.range (Fin.snoc ![a] b) = ({a, b} : Set V) := by
      ext z; simp; tauto
    rw [← hrng, finrank_span_eq_card hli1, Fintype.card_fin, hQd]

private lemma le_map_coordSubspace_pair_of_finrank_two {σ K : Type*} [Field K] [Finite σ]
    {w7 : Fin 7 → ↥(LinearForms σ K)} (hw7_li : LinearIndependent K w7)
    (U : Submodule K ↥(LinearForms σ K))
    (hWU : IsCompl (Submodule.span K (Set.range w7)) U)
    {Q : Submodule K ↥(LinearForms σ K)} (hQd : Module.finrank K Q = 2)
    (i j : Fin 7) (hij : i ≠ j) (hi : w7 i ∈ Q) (hj : w7 j ∈ Q) :
    Q ≤ (coordSubspace K (Sum.inl '' ({i, j} : Set (Fin 7)))).map
      (extendLinearIndependentEquiv w7 hw7_li U hWU).toLinearMap := by
  have hEq : Submodule.span K ({w7 i, w7 j} : Set _) = Q := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ (rfl | rfl); exacts [hi, hj]
    · have hli_ij : LinearIndependent K (w7 ∘ ![i, j]) :=
        hw7_li.comp ![i, j] fun a b hab ↦ by
          fin_cases a <;> fin_cases b
          · rfl
          · exact (hij hab).elim
          · exact (hij hab.symm).elim
          · rfl
      have hrng_ij : Set.range (w7 ∘ ![i, j]) = ({w7 i, w7 j} : Set _) := by
        rw [Set.range_comp, range_pair_eq]; simp
      rw [← hrng_ij, finrank_span_eq_card hli_ij, Fintype.card_fin, hQd]
  rw [← hEq, Submodule.span_le]
  rintro _ (rfl | rfl)
  · exact ⟨varLinearForm K (Sum.inl i),
      varLinearForm_mem_coordSubspace ⟨i, Or.inl rfl, rfl⟩,
      extendLinearIndependentEquiv_inl w7 hw7_li U hWU i⟩
  · exact ⟨varLinearForm K (Sum.inl j),
      varLinearForm_mem_coordSubspace ⟨j, Or.inr rfl, rfl⟩,
      extendLinearIndependentEquiv_inl w7 hw7_li U hWU j⟩

private lemma not_mem_inter_of_not_le_W3 {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 2)
    {P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP₃ : P₃ ∈ minimalLinearSubspaces f) (h12 : P₁ ⊓ P₂ = ⊥)
    (hP₃_not_le : ¬ P₃ ≤ P₁ ⊔ P₂)
    (hW₃_dim : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ P₃) = 5)
    {x₀ : ↥(LinearForms σ K)} (hx₀_31 : x₀ ∈ P₃ ⊓ P₁) (hx₀_ne : x₀ ≠ 0)
    {Q : Submodule K ↥(LinearForms σ K)} (hQ : Q ∈ minimalLinearSubspaces f)
    (hQ_not : ¬ Q ≤ P₁ ⊔ P₂ ⊔ P₃) : x₀ ∉ Q := by
  have hdim1 : Module.finrank K P₁ = 2 := (mem_minimalLinearSubspaces.mp hP₁).1.trans hr
  have hdim2 : Module.finrank K P₂ = 2 := (mem_minimalLinearSubspaces.mp hP₂).1.trans hr
  have hdim3 : Module.finrank K P₃ = 2 := (mem_minimalLinearSubspaces.mp hP₃).1.trans hr
  let W₃ : Submodule K ↥(LinearForms σ K) := P₁ ⊔ P₂ ⊔ P₃
  intro hx₀Q
  obtain ⟨x₁, hx₁P₁, hx₁_not⟩ := exists_mem_notMem_of_not_le
    (show ¬ P₁ ≤ Submodule.span K ({x₀} : Set _) by
      intro hle; have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hx₀_ne, hdim1] at this; omega)
  have hP₁_eq : P₁ = Submodule.span K ({x₀, x₁} : Set _) :=
    span_pair_eq_of_finrank_two hdim1 hx₀_31.2 hx₀_ne hx₁P₁ hx₁_not
  obtain ⟨x₄, hx₄P₃, hx₄_not⟩ := exists_mem_notMem_of_not_le hP₃_not_le
  have hP₃_eq : P₃ = Submodule.span K ({x₀, x₄} : Set _) :=
    span_pair_eq_of_finrank_two hdim3 hx₀_31.1 hx₀_ne hx₄P₃ fun hm ↦
      hx₄_not (Submodule.mem_sup_left (span_singleton_le_of_mem hx₀_31.2 hm))
  let bP₂ : Module.Basis (Fin 2) K P₂ := (Module.finBasis K P₂).reindex (finCongr hdim2)
  let w5 : Fin 5 → ↥(LinearForms σ K) := ![x₀, x₁, (bP₂ 0).1, (bP₂ 1).1, x₄]
  have hw5_span : Submodule.span K (Set.range w5) = W₃ := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀_31.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₁P₁)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (bP₂ 0).2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (bP₂ 1).2)
      · exact Submodule.mem_sup_right hx₄P₃
    · refine sup_le (sup_le ?_ ?_) ?_
      · rw [hP₁_eq, Submodule.span_le]
        rintro _ (rfl | rfl)
        exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
      · intro z hz
        have hb : (⟨z, hz⟩ : P₂) ∈ Submodule.span K (Set.range bP₂) := by
          rw [bP₂.span_eq]; trivial
        have hm : z ∈ (Submodule.span K (Set.range bP₂)).map P₂.subtype := ⟨⟨z, hz⟩, hb, rfl⟩
        rw [Submodule.map_span, ← Set.range_comp] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨j, rfl⟩
        fin_cases j; exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
      · rw [hP₃_eq, Submodule.span_le]
        rintro _ (rfl | rfl)
        exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨4, rfl⟩]
  have hw5_li : LinearIndependent K w5 :=
    linearIndependent_fin_of_span_eq_of_finrank_eq hw5_span hW₃_dim
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range w5))
  let e5 := extendLinearIndependentEquiv w5 hw5_li U hWU
  let S5 : Fin 3 → Finset (Fin 5) := ![{0, 1}, {2, 3}, {0, 4}]
  have hempty5 : ∀ a : Fin 5, ∃ j : Fin 3, a ∉ S5 j := by decide
  have hcov5 : ∀ ab ∈ validCoordPairs S5,
      ab.1 ∈ ({0} : Finset (Fin 5)) ∨ ab.2 ∈ ({0} : Finset (Fin 5)) := by
    decide
  have hI2_coord := homogeneousPart_two_iInf_inl_coordSubspace_le_linearIdeal (K := K)
    (m := Module.finrank K U) S5 {0} hempty5 hcov5
  let fam : Fin 3 → Submodule K ↥(LinearForms σ K) := ![P₁, P₂, P₃]
  have hfam_inf : (⨅ j : Fin 3, fam j) = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    exact h12 ▸ ⟨(Submodule.mem_iInf fam).mp hz 0, (Submodule.mem_iInf fam).mp hz 1⟩
  have hfI : f ∈ ⨅ j : Fin 3, linearIdeal (fam j) := by
    rw [Ideal.mem_iInf]; intro j; fin_cases j
    · exact (mem_minimalLinearSubspaces.mp hP₁).2
    · exact (mem_minimalLinearSubspaces.mp hP₂).2
    · exact (mem_minimalLinearSubspaces.mp hP₃).2
  have hmap_S5 : ∀ j : Fin 3,
      (coordSubspace K (Sum.inl '' (S5 j : Set (Fin 5)))).map e5.toLinearMap = fam j := by
    have hcomp : ((e5.toLinearMap ∘ varLinearForm K) ∘ Sum.inl) = w5 :=
      funext (extendLinearIndependentEquiv_inl w5 hw5_li U hWU)
    intro j
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, ← Set.image_comp, hcomp]
    fin_cases j
    · change Submodule.span K (w5 '' (({0, 1} : Finset (Fin 5)) : Set (Fin 5))) = P₁
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      exact hP₁_eq.symm
    · change Submodule.span K (w5 '' (({2, 3} : Finset (Fin 5)) : Set (Fin 5))) = P₂
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ (rfl | rfl); exacts [(bP₂ 0).2, (bP₂ 1).2]
      · intro z hz
        have hb : (⟨z, hz⟩ : P₂) ∈ Submodule.span K (Set.range bP₂) := by
          rw [bP₂.span_eq]; trivial
        have hm : z ∈ (Submodule.span K (Set.range bP₂)).map P₂.subtype := ⟨⟨z, hz⟩, hb, rfl⟩
        rw [Submodule.map_span, ← Set.range_comp] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨i, rfl⟩
        fin_cases i; exacts [Or.inl rfl, Or.inr rfl]
    · change Submodule.span K (w5 '' (({0, 4} : Finset (Fin 5)) : Set (Fin 5))) = P₃
      rw [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      exact hP₃_eq.symm
  have hI2_le_Q : homogeneousPart (⨅ j : Fin 3, linearIdeal (fam j)) 2 ≤
      (linearIdeal Q).restrictScalars K := by
    intro q hq
    rcases mem_homogeneousPart.mp hq with ⟨hqI, hq2⟩
    let q' := (liftLinearEquiv e5).symm q
    have hq'2 : q'.IsHomogeneous 2 := by
      dsimp [q']; rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
      exact isHomogeneous_liftLinearMap e5.symm.toLinearMap hq2
    have hq'I : q' ∈ ⨅ j : Fin 3, linearIdeal
        (coordSubspace K (Sum.inl '' (S5 j : Set (Fin 5)))) := by
      rw [Ideal.mem_iInf]; intro j
      rw [← mem_linearIdeal_map_liftLinearEquiv_iff e5, hmap_S5 j,
        (liftLinearEquiv e5).apply_symm_apply]
      exact Ideal.mem_iInf.mp hqI j
    have hq'_0 : q' ∈ linearIdeal
        (coordSubspace K (Sum.inl '' (({0} : Finset (Fin 5)) : Set (Fin 5)))) :=
      hI2_coord (mem_homogeneousPart.mpr ⟨hq'I, hq'2⟩)
    have hmap0 :
        (coordSubspace K (Sum.inl '' (({0} : Finset (Fin 5)) : Set (Fin 5)))).map
          e5.toLinearMap ≤ Q := by
      rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_singleton] at ha; subst ha
      rw [Function.comp_apply, LinearEquiv.coe_coe,
        extendLinearIndependentEquiv_inl w5 hw5_li U hWU 0]
      exact hx₀Q
    have hq_mem : liftLinearEquiv e5 q' ∈
        linearIdeal ((coordSubspace K
          (Sum.inl '' (({0} : Finset (Fin 5)) : Set (Fin 5)))).map e5.toLinearMap) :=
      (mem_linearIdeal_map_liftLinearEquiv_iff e5 _ _).mpr hq'_0
    rw [(liftLinearEquiv e5).apply_symm_apply] at hq_mem
    exact linearIdeal_mono hmap0 hq_mem
  have hQ_le := le_iSup_of_homogeneousPart_two_le_linearIdeal fam hfam_inf hf3 hfI hQ hI2_le_Q
  have hsup_fam : (⨆ j : Fin 3, fam j) ≤ W₃ := by
    refine iSup_le fun j ↦ ?_; fin_cases j
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  exact hQ_not (hQ_le.trans hsup_fam)

private lemma finrank_linearSubspaceSpan_le_six_of_disjoint_pair_touching {σ K : Type*}
    [Field K] [Finite σ] {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 2)
    {P₁ P₂ P₃ : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP₃ : P₃ ∈ minimalLinearSubspaces f) (h12 : P₁ ⊓ P₂ = ⊥)
    (hnot_3_disj : ∀ Q ∈ minimalLinearSubspaces f,
      ∀ R₁ ∈ minimalLinearSubspaces f, ∀ R₂ ∈ minimalLinearSubspaces f,
        R₁ ⊓ R₂ = ⊥ → ¬ (Q ⊓ R₁ = ⊥ ∧ Q ⊓ R₂ = ⊥))
    (hP₃_not_le : ¬ P₃ ≤ P₁ ⊔ P₂) (hP₃_P₁ : P₃ ⊓ P₁ ≠ ⊥) :
    Module.finrank K (linearSubspaceSpan f) ≤ 6 := by
  have hdim1 : Module.finrank K P₁ = 2 := (mem_minimalLinearSubspaces.mp hP₁).1.trans hr
  have hdim2 : Module.finrank K P₂ = 2 := (mem_minimalLinearSubspaces.mp hP₂).1.trans hr
  have hdim3 : Module.finrank K P₃ = 2 := (mem_minimalLinearSubspaces.mp hP₃).1.trans hr
  have hP₃_12_le1 : Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂)) ≤ 1 := by
    have hlt : P₃ ⊓ (P₁ ⊔ P₂) < P₃ :=
      lt_of_le_of_ne inf_le_left fun hEq ↦ hP₃_not_le (inf_eq_left.mp hEq)
    have h := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  have hP₃_P₁_dim : Module.finrank K ↥(P₃ ⊓ P₁) = 1 := by
    have hpos := submodule_finrank_pos_iff.mpr hP₃_P₁
    have hle := Submodule.finrank_mono (inf_le_inf_left P₃ le_sup_left : P₃ ⊓ P₁ ≤ P₃ ⊓ (P₁ ⊔ P₂))
    omega
  have hP₃_12_dim : Module.finrank K ↥(P₃ ⊓ (P₁ ⊔ P₂)) = 1 :=
    le_antisymm hP₃_12_le1
      (hP₃_P₁_dim ▸ Submodule.finrank_mono (inf_le_inf_left P₃ le_sup_left))
  have hP₃_P₂_bot : P₃ ⊓ P₂ = ⊥ := by
    have hEq : P₃ ⊓ P₁ = P₃ ⊓ (P₁ ⊔ P₂) :=
      Submodule.eq_of_le_of_finrank_eq (inf_le_inf_left P₃ le_sup_left)
        (hP₃_P₁_dim.trans hP₃_12_dim.symm)
    rw [eq_bot_iff]
    intro x ⟨hx3, hx2⟩
    have hx31 : x ∈ P₃ ⊓ P₁ := hEq.symm ▸ ⟨hx3, Submodule.mem_sup_right hx2⟩
    exact h12 ▸ ⟨hx31.2, hx2⟩
  let W₃ : Submodule K ↥(LinearForms σ K) := P₁ ⊔ P₂ ⊔ P₃
  have hW₃_dim : Module.finrank K W₃ = 5 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, hdim1, hdim2] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P₃
    rw [inf_comm, hP₃_12_dim, hdim3] at h2
    dsimp [W₃]; omega
  by_contra hgt6
  have hnot_le_W₃ : ¬ linearSubspaceSpan f ≤ W₃ := fun hle ↦ by
    have := Submodule.finrank_mono hle; omega
  rw [linearSubspaceSpan_def] at hnot_le_W₃
  have hex_Q₁ : ∃ Q₁ ∈ minimalLinearSubspaces f, ¬ Q₁ ≤ W₃ := by
    by_contra hall; push Not at hall; exact hnot_le_W₃ (iSup₂_le hall)
  obtain ⟨Q₁, hQ₁, hQ₁_not⟩ := hex_Q₁
  have hQ₁_dim : Module.finrank K Q₁ = 2 := (mem_minimalLinearSubspaces.mp hQ₁).1.trans hr
  have hnot_le_W₄ : ¬ linearSubspaceSpan f ≤ W₃ ⊔ Q₁ := fun hle ↦ by
    have hQW₁_pos : 0 < Module.finrank K ↥(W₃ ⊓ Q₁) := by
      rw [submodule_finrank_pos_iff]
      intro hbot
      refine hnot_3_disj Q₁ hQ₁ P₁ hP₁ P₂ hP₂ h12 ⟨?_, ?_⟩
      · rw [eq_bot_iff]; intro z ⟨hzQ, hz1⟩
        exact hbot ▸ ⟨Submodule.mem_sup_left (Submodule.mem_sup_left hz1), hzQ⟩
      · rw [eq_bot_iff]; intro z ⟨hzQ, hz2⟩
        exact hbot ▸ ⟨Submodule.mem_sup_left (Submodule.mem_sup_right hz2), hzQ⟩
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₃ Q₁
    have := Submodule.finrank_mono hle
    omega
  rw [linearSubspaceSpan_def] at hnot_le_W₄
  have hex_Q₂ : ∃ Q₂ ∈ minimalLinearSubspaces f, ¬ Q₂ ≤ W₃ ⊔ Q₁ := by
    by_contra hall; push Not at hall; exact hnot_le_W₄ (iSup₂_le hall)
  obtain ⟨Q₂, hQ₂, hQ₂_not⟩ := hex_Q₂
  have hQ₂_dim : Module.finrank K Q₂ = 2 := (mem_minimalLinearSubspaces.mp hQ₂).1.trans hr
  obtain ⟨x₀, hx₀_31, hx₀_ne⟩ := exists_ne_zero_of_ne_bot hP₃_P₁
  have hx₀_not_Q : ∀ Q ∈ minimalLinearSubspaces f, ¬ Q ≤ W₃ → x₀ ∉ Q :=
    fun _ hQ hQ_not ↦
      not_mem_inter_of_not_le_W3 hf3 hr hP₁ hP₂ hP₃ h12 hP₃_not_le hW₃_dim hx₀_31 hx₀_ne hQ hQ_not
  have hQ_meet_P₂ : ∀ Q ∈ minimalLinearSubspaces f, ¬ Q ≤ W₃ → Q ⊓ P₂ ≠ ⊥ := by
    intro Q hQ hQ_not hQP₂
    have hQ_dim' : Module.finrank K Q = 2 := (mem_minimalLinearSubspaces.mp hQ).1.trans hr
    have hQW_le1 : Module.finrank K ↥(Q ⊓ W₃) ≤ 1 := by
      have hlt : Q ⊓ W₃ < Q := lt_of_le_of_ne inf_le_left fun hEq ↦ hQ_not (inf_eq_left.mp hEq)
      have := Submodule.finrank_lt_finrank_of_lt hlt; omega
    have hQP₁ : Q ⊓ P₁ ≠ ⊥ := fun h0 ↦ hnot_3_disj Q hQ P₁ hP₁ P₂ hP₂ h12 ⟨h0, hQP₂⟩
    have hQP₃ : Q ⊓ P₃ ≠ ⊥ := fun h0 ↦ hnot_3_disj Q hQ P₃ hP₃ P₂ hP₂ hP₃_P₂_bot ⟨h0, hQP₂⟩
    have h1_eq : Q ⊓ P₁ = Q ⊓ W₃ := Submodule.eq_of_le_of_finrank_eq
      (inf_le_inf_left Q (le_sup_left.trans le_sup_left)) (by
        have := submodule_finrank_pos_iff.mpr hQP₁
        have := Submodule.finrank_mono (inf_le_inf_left Q (le_sup_left.trans le_sup_left) :
          Q ⊓ P₁ ≤ Q ⊓ W₃)
        omega)
    have h3_eq : Q ⊓ P₃ = Q ⊓ W₃ := Submodule.eq_of_le_of_finrank_eq
      (inf_le_inf_left Q le_sup_right) (by
        have := submodule_finrank_pos_iff.mpr hQP₃
        have := Submodule.finrank_mono (inf_le_inf_left Q le_sup_right : Q ⊓ P₃ ≤ Q ⊓ W₃)
        omega)
    have hle31 : Q ⊓ W₃ ≤ P₃ ⊓ P₁ :=
      le_inf (h3_eq ▸ inf_le_right) (h1_eq ▸ inf_le_right)
    have hEq31 : Q ⊓ W₃ = P₃ ⊓ P₁ := Submodule.eq_of_le_of_finrank_eq hle31 (by
      have := submodule_finrank_pos_iff.mpr hQP₁
      have := Submodule.finrank_mono (inf_le_inf_left Q (le_sup_left.trans le_sup_left) :
        Q ⊓ P₁ ≤ Q ⊓ W₃)
      omega)
    have hx₀_QW : x₀ ∈ Q ⊓ W₃ := hEq31.symm ▸ hx₀_31
    exact hx₀_not_Q Q hQ hQ_not hx₀_QW.1
  have hQ₁_P₂ : Q₁ ⊓ P₂ ≠ ⊥ := hQ_meet_P₂ Q₁ hQ₁ hQ₁_not
  have hQ₂_not_W₃ : ¬ Q₂ ≤ W₃ := fun hle ↦ hQ₂_not (hle.trans le_sup_left)
  have hQ₂_P₂ : Q₂ ⊓ P₂ ≠ ⊥ := hQ_meet_P₂ Q₂ hQ₂ hQ₂_not_W₃
  have hQ₁_P₂_dim : Module.finrank K ↥(Q₁ ⊓ P₂) = 1 := by
    have hpos := submodule_finrank_pos_iff.mpr hQ₁_P₂
    have hlt : Q₁ ⊓ W₃ < Q₁ := lt_of_le_of_ne inf_le_left fun hEq ↦ hQ₁_not (inf_eq_left.mp hEq)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_mono
      (inf_le_inf_left Q₁ (le_sup_right.trans le_sup_left) : Q₁ ⊓ P₂ ≤ Q₁ ⊓ W₃)
    omega
  have hQ₂_P₂_dim : Module.finrank K ↥(Q₂ ⊓ P₂) = 1 := by
    have hpos := submodule_finrank_pos_iff.mpr hQ₂_P₂
    have hlt : Q₂ ⊓ W₃ < Q₂ :=
      lt_of_le_of_ne inf_le_left fun hEq ↦ hQ₂_not_W₃ (inf_eq_left.mp hEq)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := Submodule.finrank_mono
      (inf_le_inf_left Q₂ (le_sup_right.trans le_sup_left) : Q₂ ⊓ P₂ ≤ Q₂ ⊓ W₃)
    omega
  obtain ⟨x₁, hx₁P₁, hx₁_not⟩ := exists_mem_notMem_of_not_le
    (show ¬ P₁ ≤ Submodule.span K ({x₀} : Set _) by
      intro hle; have := Submodule.finrank_mono hle
      rw [finrank_span_singleton hx₀_ne, hdim1] at this; omega)
  obtain ⟨x₄, hx₄P₃, hx₄_not⟩ := exists_mem_notMem_of_not_le hP₃_not_le
  obtain ⟨x₂, hx₂_12, hx₂_ne⟩ := exists_ne_zero_of_ne_bot hQ₁_P₂
  obtain ⟨x₅, hx₅Q₁, hx₅_not⟩ := exists_mem_notMem_of_not_le hQ₁_not
  obtain ⟨x₆, hx₆Q₂, hx₆_not⟩ := exists_mem_notMem_of_not_le hQ₂_not
  by_cases hsame : Q₁ ⊓ P₂ = Q₂ ⊓ P₂
  · obtain ⟨x₃, hx₃P₂, hx₃_not⟩ := exists_mem_notMem_of_not_le
      (show ¬ P₂ ≤ Submodule.span K ({x₂} : Set _) by
        intro hle; have := Submodule.finrank_mono hle
        rw [finrank_span_singleton hx₂_ne, hdim2] at this; omega)
    let w7 : Fin 7 → ↥(LinearForms σ K) := ![x₀, x₁, x₂, x₃, x₄, x₅, x₆]
    have hw7_span : Submodule.span K (Set.range w7) = W₃ ⊔ Q₁ ⊔ Q₂ := by
      have hP₁_eq := span_pair_eq_of_finrank_two hdim1 hx₀_31.2 hx₀_ne hx₁P₁ hx₁_not
      have hP₂_eq := span_pair_eq_of_finrank_two hdim2 hx₂_12.2 hx₂_ne hx₃P₂ hx₃_not
      have hP₃_eq := span_pair_eq_of_finrank_two hdim3 hx₀_31.1 hx₀_ne hx₄P₃ fun hm ↦
        hx₄_not (Submodule.mem_sup_left (span_singleton_le_of_mem hx₀_31.2 hm))
      have hQ₁_eq := span_pair_eq_of_finrank_two hQ₁_dim hx₂_12.1 hx₂_ne hx₅Q₁ fun hm ↦
        hx₅_not (Submodule.mem_sup_left (Submodule.mem_sup_right
          (span_singleton_le_of_mem hx₂_12.2 hm)))
      have hx₂_Q₂ : x₂ ∈ Q₂ := (hsame ▸ hx₂_12).1
      have hQ₂_eq := span_pair_eq_of_finrank_two hQ₂_dim hx₂_Q₂ hx₂_ne hx₆Q₂ fun hm ↦
        hx₆_not (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
          (span_singleton_le_of_mem hx₂_12.2 hm))))
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_left hx₀_31.2)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_left hx₁P₁)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_right hx₂_12.2)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_right hx₃P₂)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_right hx₄P₃))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₅Q₁)
        · exact Submodule.mem_sup_right hx₆Q₂
      · refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
        · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
        · rw [hP₂_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩]
        · rw [hP₃_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨4, rfl⟩]
        · rw [hQ₁_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨5, rfl⟩]
        · rw [hQ₂_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨6, rfl⟩]
    have hdim_W5 : Module.finrank K ↥(W₃ ⊔ Q₁ ⊔ Q₂) = 7 := by
      have hQW₁_dim : Module.finrank K ↥(W₃ ⊓ Q₁) = 1 := by
        rw [inf_comm]
        have hpos := submodule_finrank_pos_iff.mpr hQ₁_P₂
        have hlt : Q₁ ⊓ W₃ < Q₁ := lt_of_le_of_ne inf_le_left fun hEq ↦ hQ₁_not (inf_eq_left.mp hEq)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := Submodule.finrank_mono
          (inf_le_inf_left Q₁ (le_sup_right.trans le_sup_left) : Q₁ ⊓ P₂ ≤ Q₁ ⊓ W₃)
        omega
      have hs1 := Submodule.finrank_sup_add_finrank_inf_eq W₃ Q₁
      rw [hW₃_dim, hQ₁_dim, hQW₁_dim] at hs1
      have hQW₂_dim : Module.finrank K ↥((W₃ ⊔ Q₁) ⊓ Q₂) = 1 := by
        rw [inf_comm]
        have hx₂_in : x₂ ∈ Q₂ ⊓ (W₃ ⊔ Q₁) :=
          ⟨(hsame ▸ hx₂_12).1, Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_right hx₂_12.2))⟩
        have hpos : 0 < Module.finrank K ↥(Q₂ ⊓ (W₃ ⊔ Q₁)) :=
          submodule_finrank_pos_iff.mpr fun hb ↦ hx₂_ne ((Submodule.mem_bot K).mp (hb ▸ hx₂_in))
        have hlt : Q₂ ⊓ (W₃ ⊔ Q₁) < Q₂ :=
          lt_of_le_of_ne inf_le_left fun hEq ↦ hQ₂_not (inf_eq_left.mp hEq)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      have hs2 := Submodule.finrank_sup_add_finrank_inf_eq (W₃ ⊔ Q₁) Q₂
      rw [hQ₂_dim, hQW₂_dim] at hs2
      omega
    have hw7_li : LinearIndependent K w7 :=
      linearIndependent_fin_of_span_eq_of_finrank_eq hw7_span hdim_W5
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range w7))
    let e7 := extendLinearIndependentEquiv w7 hw7_li U hWU
    let g := (liftLinearEquiv e7).symm f
    have hg_rk : sliceRank g = 2 := by
      have h := sliceRank_liftLinearEquiv e7 g
      rw [(liftLinearEquiv e7).apply_symm_apply, hr] at h
      exact h.symm
    have hg_hom : g.IsHomogeneous 3 := by
      dsimp [g]; rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
      exact isHomogeneous_liftLinearMap e7.symm.toLinearMap hf3
    have hmem_coord : ∀ (S : Set (Fin 7)) {R : Submodule K ↥(LinearForms σ K)},
        f ∈ linearIdeal R →
        R ≤ (coordSubspace K (Sum.inl '' S)).map e7.toLinearMap →
        g ∈ linearIdeal (coordSubspace K (Sum.inl '' S)) := by
      intro S R hfR hR_le
      rw [← mem_linearIdeal_map_liftLinearEquiv_iff e7, (liftLinearEquiv e7).apply_symm_apply]
      exact linearIdeal_mono hR_le hfR
    exact not_sliceRank_two_of_five_coord_caseA hg_rk
      (hmem_coord {0, 1} (mem_minimalLinearSubspaces.mp hP₁).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hdim1 0 1 (by decide)
          hx₀_31.2 hx₁P₁))
      (hmem_coord {2, 3} (mem_minimalLinearSubspaces.mp hP₂).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hdim2 2 3 (by decide)
          hx₂_12.2 hx₃P₂))
      (hmem_coord {2, 5} (mem_minimalLinearSubspaces.mp hQ₁).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hQ₁_dim 2 5 (by decide)
          hx₂_12.1 hx₅Q₁))
      (hmem_coord {2, 6} (mem_minimalLinearSubspaces.mp hQ₂).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hQ₂_dim 2 6 (by decide)
          (hsame ▸ hx₂_12).1 hx₆Q₂))
      hg_hom
  · obtain ⟨x₃, hx₃_22, hx₃_ne⟩ := exists_ne_zero_of_ne_bot hQ₂_P₂
    have hx₃_not_x₂ : x₃ ∉ Submodule.span K ({x₂} : Set _) := by
      intro hm
      have hEq1 : Submodule.span K ({x₂} : Set _) = Q₁ ⊓ P₂ :=
        eq_span_singleton_of_finrank_one hQ₁_P₂_dim hx₂_12 hx₂_ne
      have hEq2 : Submodule.span K ({x₃} : Set _) = Q₂ ⊓ P₂ :=
        eq_span_singleton_of_finrank_one hQ₂_P₂_dim hx₃_22 hx₃_ne
      have hle12 : Q₂ ⊓ P₂ ≤ Q₁ ⊓ P₂ := by
        rw [← hEq1, ← hEq2]; exact span_singleton_le_of_mem hm
      exact hsame (Submodule.eq_of_le_of_finrank_eq hle12 (by omega)).symm
    let w7 : Fin 7 → ↥(LinearForms σ K) := ![x₀, x₁, x₂, x₃, x₄, x₅, x₆]
    have hw7_span : Submodule.span K (Set.range w7) = W₃ ⊔ Q₁ ⊔ Q₂ := by
      have hP₁_eq := span_pair_eq_of_finrank_two hdim1 hx₀_31.2 hx₀_ne hx₁P₁ hx₁_not
      have hP₂_eq := span_pair_eq_of_finrank_two hdim2 hx₂_12.2 hx₂_ne hx₃_22.2 hx₃_not_x₂
      have hP₃_eq := span_pair_eq_of_finrank_two hdim3 hx₀_31.1 hx₀_ne hx₄P₃ fun hm ↦
        hx₄_not (Submodule.mem_sup_left (span_singleton_le_of_mem hx₀_31.2 hm))
      have hQ₁_eq := span_pair_eq_of_finrank_two hQ₁_dim hx₂_12.1 hx₂_ne hx₅Q₁ fun hm ↦
        hx₅_not (Submodule.mem_sup_left (Submodule.mem_sup_right
          (span_singleton_le_of_mem hx₂_12.2 hm)))
      have hQ₂_eq := span_pair_eq_of_finrank_two hQ₂_dim hx₃_22.1 hx₃_ne hx₆Q₂ fun hm ↦
        hx₆_not (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
          (span_singleton_le_of_mem hx₃_22.2 hm))))
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_left hx₀_31.2)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_left hx₁P₁)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_right hx₂_12.2)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_right hx₃_22.2)))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.mem_sup_right hx₄P₃))
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₅Q₁)
        · exact Submodule.mem_sup_right hx₆Q₂
      · refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
        · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
        · rw [hP₂_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩]
        · rw [hP₃_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨4, rfl⟩]
        · rw [hQ₁_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨5, rfl⟩]
        · rw [hQ₂_eq, Submodule.span_le]; rintro _ (rfl | rfl)
          exacts [Submodule.subset_span ⟨3, rfl⟩, Submodule.subset_span ⟨6, rfl⟩]
    have hdim_W5 : Module.finrank K ↥(W₃ ⊔ Q₁ ⊔ Q₂) = 7 := by
      have hQW₁_dim : Module.finrank K ↥(W₃ ⊓ Q₁) = 1 := by
        rw [inf_comm]
        have hpos := submodule_finrank_pos_iff.mpr hQ₁_P₂
        have hlt : Q₁ ⊓ W₃ < Q₁ := lt_of_le_of_ne inf_le_left fun hEq ↦ hQ₁_not (inf_eq_left.mp hEq)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        have := Submodule.finrank_mono
          (inf_le_inf_left Q₁ (le_sup_right.trans le_sup_left) : Q₁ ⊓ P₂ ≤ Q₁ ⊓ W₃)
        omega
      have hs1 := Submodule.finrank_sup_add_finrank_inf_eq W₃ Q₁
      rw [hW₃_dim, hQ₁_dim, hQW₁_dim] at hs1
      have hQW₂_dim : Module.finrank K ↥((W₃ ⊔ Q₁) ⊓ Q₂) = 1 := by
        rw [inf_comm]
        have hx₃_in : x₃ ∈ Q₂ ⊓ (W₃ ⊔ Q₁) :=
          ⟨hx₃_22.1, Submodule.mem_sup_left
            (Submodule.mem_sup_left (Submodule.mem_sup_right hx₃_22.2))⟩
        have hpos : 0 < Module.finrank K ↥(Q₂ ⊓ (W₃ ⊔ Q₁)) :=
          submodule_finrank_pos_iff.mpr fun hb ↦ hx₃_ne ((Submodule.mem_bot K).mp (hb ▸ hx₃_in))
        have hlt : Q₂ ⊓ (W₃ ⊔ Q₁) < Q₂ :=
          lt_of_le_of_ne inf_le_left fun hEq ↦ hQ₂_not (inf_eq_left.mp hEq)
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      have hs2 := Submodule.finrank_sup_add_finrank_inf_eq (W₃ ⊔ Q₁) Q₂
      rw [hQ₂_dim, hQW₂_dim] at hs2
      omega
    have hw7_li : LinearIndependent K w7 :=
      linearIndependent_fin_of_span_eq_of_finrank_eq hw7_span hdim_W5
    obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range w7))
    let e7 := extendLinearIndependentEquiv w7 hw7_li U hWU
    let g := (liftLinearEquiv e7).symm f
    have hg_rk : sliceRank g = 2 := by
      have h := sliceRank_liftLinearEquiv e7 g
      rw [(liftLinearEquiv e7).apply_symm_apply, hr] at h
      exact h.symm
    have hg_hom : g.IsHomogeneous 3 := by
      dsimp [g]; rw [liftLinearEquiv_symm, liftLinearEquiv_apply]
      exact isHomogeneous_liftLinearMap e7.symm.toLinearMap hf3
    have hmem_coord : ∀ (S : Set (Fin 7)) {R : Submodule K ↥(LinearForms σ K)},
        f ∈ linearIdeal R →
        R ≤ (coordSubspace K (Sum.inl '' S)).map e7.toLinearMap →
        g ∈ linearIdeal (coordSubspace K (Sum.inl '' S)) := by
      intro S R hfR hR_le
      rw [← mem_linearIdeal_map_liftLinearEquiv_iff e7, (liftLinearEquiv e7).apply_symm_apply]
      exact linearIdeal_mono hR_le hfR
    exact not_sliceRank_two_of_five_coord_caseB hg_rk
      (hmem_coord {0, 1} (mem_minimalLinearSubspaces.mp hP₁).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hdim1 0 1 (by decide)
          hx₀_31.2 hx₁P₁))
      (hmem_coord ({4} ∪ {0}) (mem_minimalLinearSubspaces.mp hP₃).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hdim3 4 0 (by decide)
          hx₄P₃ hx₀_31.1))
      (hmem_coord {2, 5} (mem_minimalLinearSubspaces.mp hQ₁).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hQ₁_dim 2 5 (by decide)
          hx₂_12.1 hx₅Q₁))
      (hmem_coord {3, 6} (mem_minimalLinearSubspaces.mp hQ₂).2
        (le_map_coordSubspace_pair_of_finrank_two hw7_li U hWU hQ₂_dim 3 6 (by decide)
          hx₃_22.1 hx₆Q₂))
      hg_hom

/-- For every homogeneous cubic polynomial `f` of slice rank `2` over a field `K`,
`dim_K L_f ≤ 6`. -/
theorem finrank_linearSubspaceSpan_le_six_of_sliceRank_two {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 2) :
    Module.finrank K (linearSubspaceSpan f) ≤ 6 := by
  by_cases hex_disj : ∃ P₁ ∈ minimalLinearSubspaces f, ∃ P₂ ∈ minimalLinearSubspaces f,
      P₁ ⊓ P₂ = ⊥
  · obtain ⟨P₁, hP₁, P₂, hP₂, h12⟩ := hex_disj
    by_cases hex_3 : ∃ Q ∈ minimalLinearSubspaces f, ∃ R₁ ∈ minimalLinearSubspaces f,
        ∃ R₂ ∈ minimalLinearSubspaces f, R₁ ⊓ R₂ = ⊥ ∧ Q ⊓ R₁ = ⊥ ∧ Q ⊓ R₂ = ⊥
    · obtain ⟨Q, hQ, R₁, hR₁, R₂, hR₂, hR12, hQR1, hQR2⟩ := hex_3
      have hdep := deg3_trivial_intersect_estimate_general hf3 hR₁ hR₂ hQ hR12
        ((inf_comm _ _).trans hQR1) ((inf_comm _ _).trans hQR2)
      rw [hr] at hdep
      exact (finrank_linearSubspaceSpan_le_of_dependsOnAtMost hdep).trans (by norm_num)
    · have hnot_3 : ∀ Q ∈ minimalLinearSubspaces f, ∀ R₁ ∈ minimalLinearSubspaces f,
          ∀ R₂ ∈ minimalLinearSubspaces f, R₁ ⊓ R₂ = ⊥ → ¬ (Q ⊓ R₁ = ⊥ ∧ Q ⊓ R₂ = ⊥) := by
        intro Q hQ R₁ hR₁ R₂ hR₂ hR12 ⟨h1, h2⟩
        exact hex_3 ⟨Q, hQ, R₁, hR₁, R₂, hR₂, hR12, h1, h2⟩
      by_cases hall_sub : ∀ P ∈ minimalLinearSubspaces f, P ≤ P₁ ⊔ P₂
      · have hLf : linearSubspaceSpan f ≤ P₁ ⊔ P₂ := by
          rw [linearSubspaceSpan_def]; exact iSup₂_le hall_sub
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
        rw [(mem_minimalLinearSubspaces.mp hP₁).1,
          (mem_minimalLinearSubspaces.mp hP₂).1, hr] at hsum
        have := Submodule.finrank_mono hLf
        omega
      · push Not at hall_sub
        obtain ⟨P₃, hP₃, hP₃_not⟩ := hall_sub
        have hmeet : ¬ (P₃ ⊓ P₁ = ⊥ ∧ P₃ ⊓ P₂ = ⊥) := hnot_3 P₃ hP₃ P₁ hP₁ P₂ hP₂ h12
        by_cases h31 : P₃ ⊓ P₁ ≠ ⊥
        · exact finrank_linearSubspaceSpan_le_six_of_disjoint_pair_touching hf3 hr
            hP₁ hP₂ hP₃ h12 hnot_3 hP₃_not h31
        · push Not at h31
          have h32 : P₃ ⊓ P₂ ≠ ⊥ := fun h32 ↦ hmeet ⟨h31, h32⟩
          exact finrank_linearSubspaceSpan_le_six_of_disjoint_pair_touching hf3 hr
            hP₂ hP₁ hP₃ ((inf_comm _ _).trans h12) (by simpa [inf_comm] using hnot_3)
            (by rwa [sup_comm]) h32
  · push Not at hex_disj
    obtain ⟨P₀, hP₀⟩ := exists_mem_minimalLinearSubspaces hf3 (by omega)
    let ι := ↥(minimalLinearSubspaces f)
    have : Nonempty ι := ⟨⟨P₀, hP₀⟩⟩
    have hdich := sub_one_le_finrank_iInf_or_finrank_iSup_le_add_one
      (fun x : ι ↦ x.1) (r := 2) (by omega)
      (fun x ↦ (mem_minimalLinearSubspaces.mp x.2).1.trans hr)
      (fun x y _ ↦ submodule_finrank_pos_iff.mpr (hex_disj x.1 x.2 y.1 y.2))
    rcases hdich with hInf_ge1 | hSup_le3
    · let Q₀ : Submodule K ↥(LinearForms σ K) := ⨅ P ∈ minimalLinearSubspaces f, P
      have hQ₀_eq : Q₀ = ⨅ x : ι, x.1 := by
        ext x
        simp only [Submodule.mem_iInf, Q₀]
        exact ⟨fun h ⟨P, hP⟩ ↦ h P hP, fun h P hP ↦ h ⟨P, hP⟩⟩
      have hQ₀_ge1 : 1 ≤ Module.finrank K Q₀ := by rwa [hQ₀_eq]
      have hQP₀ : Q₀ ≤ P₀ := iInf₂_le P₀ hP₀
      have hQ₀_le2 : Module.finrank K Q₀ ≤ 2 :=
        ((mem_minimalLinearSubspaces.mp hP₀).1.trans hr) ▸ Submodule.finrank_mono hQP₀
      obtain ⟨C, hQC⟩ := Submodule.exists_isCompl Q₀
      let f_red := reducedPoly Q₀ C hQC f
      have hf_red3 : f_red.IsHomogeneous 3 := isHomogeneous_reducedPoly Q₀ C hQC hf3
      have hr_red : sliceRank f_red = 2 - Module.finrank K Q₀ := by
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
      by_cases hq2 : Module.finrank K Q₀ = 2
      · have hr0 : sliceRank f_red = 0 := by omega
        have hf0 : f_red = 0 :=
          (sliceRank_eq_zero_iff_of_isHomogeneous hf_red3 (by omega)).mp hr0
        have h0_dim : Module.finrank K (linearSubspaceSpan f_red) = 0 := by
          rw [hf0, linearSubspaceSpan_zero, finrank_bot]
        omega
      · have hq1 : Module.finrank K Q₀ = 1 := by omega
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

/-- Over every field `K`, `c(2) = 6`. -/
theorem maxCubicLinearSubspaceDim_two (K : Type*) [Field K] :
    maxCubicLinearSubspaceDim K 2 = 6 := by
  refine le_antisymm ?_ ?_
  · rw [maxCubicLinearSubspaceDim_def]
    refine csSup_le (cubicLinearSubspaceDims_nonempty K 2) fun d hd ↦ ?_
    rcases mem_cubicLinearSubspaceDims.mp hd with ⟨n, f, hf3, hr2, rfl⟩
    exact finrank_linearSubspaceSpan_le_six_of_sliceRank_two hf3 hr2
  · have hlo := choose_add_one_le_maxCubicLinearSubspaceDim K (r := 2) (by omega)
    norm_num at hlo
    omega

end

end Papers.arxiv_2206_09121
