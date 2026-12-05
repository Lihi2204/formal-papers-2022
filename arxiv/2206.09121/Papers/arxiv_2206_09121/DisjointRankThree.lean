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

public import Papers.arxiv_2206_09121.RankTwo

/-!
# Variable-Dependence Bounds for Rank-`3` Cubics with a Disjoint Pair (Cases 1.a–1.d)

This module formalizes the coordinate witness machinery and Cases 1.a–1.d (`main.tex:520-541`) of
`\label{c3-prop}` in `arXiv:2206.09121v1`: whenever a homogeneous cubic `f` of slice rank `3` over
a field `K` has two disjoint minimal subspaces `P₁, P₂ ∈ 𝒫_f` (`P₁ ⊓ P₂ = ⊥`) and a third minimal
subspace `P ∉ {Q ≤ P₁ ⊔ P₂}` that is not in the `(2, 0)` / `(0, 2)` configuration of Case 1.e, `f`
depends on at most `12` variables.

## Main declarations

* `Papers.arxiv_2206_09121.dependsOnAtMost_of_coord_witness`: general coordinate-subspace bound
  `DependsOnAtMost (N + (validCoordPairs S).card) f` for linearly independent witnesses in `S_1`.
* `Papers.arxiv_2206_09121.dependsOnAtMost_twelve_of_non_case1e`: proves `DependsOnAtMost 12 f`
  in Cases 1.a, 1.b, 1.c, and 1.d of Section 4.2.

## Source correspondence

* Section 4.2 (`main.tex:520-541`, Cases 1.a–1.d of `\label{c3-prop}`):
  `dependsOnAtMost_twelve_of_non_case1e`.

## Formalization Notes

None in this module (`deg3_trivial_intersect_estimate` is invoked here at `sliceRank f = 3` in
Case 1.a, where `3 * (3 + 3) / 2 = 9` holds unconditionally).
-/

public section

namespace Papers.arxiv_2206_09121

noncomputable section

/-! ### Reusable Coordinate Witness Engine and `3`-Plane Basis Builders -/

/-- If `w : Fin N → LinearForms σ K` is linearly independent and a homogeneous cubic `f` lies in
`linearIdeal (span (w '' S j))` for coordinate subsets `S : Fin t → Finset (Fin N)` with empty
common intersection, then `f` depends on at most `N + (validCoordPairs S).card` variables. -/
lemma dependsOnAtMost_of_coord_witness {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) {N t : ℕ} [NeZero t]
    (w : Fin N → ↥(LinearForms σ K)) (hw : LinearIndependent K w)
    (S : Fin t → Finset (Fin N))
    (hempty : ∀ a : Fin N, ∃ j : Fin t, a ∉ S j)
    (hfS : ∀ j : Fin t, f ∈ linearIdeal (Submodule.span K (w '' (S j : Set (Fin N))))) :
    DependsOnAtMost (N + (validCoordPairs S).card) f := by
  have : Nonempty (Fin t) := ⟨0⟩
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range w))
  let e := extendLinearIndependentEquiv w hw U hWU
  let P : Fin t → Submodule K ↥(LinearForms σ K) := fun j ↦
    Submodule.span K (w '' (S j : Set (Fin N)))
  let P_coord : Fin t → Submodule K ↥(LinearForms (Fin N ⊕ Fin (Module.finrank K U)) K) :=
    fun j ↦ coordSubspace K (Sum.inl '' (S j : Set (Fin N)))
  have hmap : ∀ j : Fin t, (P_coord j).map e.toLinearMap = P j := by
    have hcomp : ((e.toLinearMap ∘ varLinearForm K) ∘ Sum.inl) = w :=
      funext (extendLinearIndependentEquiv_inl w hw U hWU)
    intro j
    dsimp [P_coord, P]
    rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, ← Set.image_comp, hcomp]
  have hcoord_inf : (⨅ j : Fin t, P_coord j) = ⊥ := by
    rw [eq_bot_iff]
    intro ℓ hℓ
    rw [Submodule.mem_bot]
    ext1
    rw [linearForm_eq_sum_X ℓ, Fintype.sum_sum_type]
    have hc0 : ∀ idx : Fin N ⊕ Fin (Module.finrank K U),
        ℓ.1.coeff (Finsupp.single idx 1) = 0 := by
      intro idx
      cases idx with
      | inl a =>
        obtain ⟨j, haj⟩ := hempty a
        have hℓj : ℓ ∈ P_coord j := (Submodule.mem_iInf P_coord).mp hℓ j
        clear hℓ
        dsimp only [P_coord] at hℓj
        rw [coordSubspace_def] at hℓj
        induction hℓj using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨_, ⟨a', ha', rfl⟩, rfl⟩
          have hne : a' ≠ a := fun hEq ↦ haj (hEq ▸ ha')
          simp [MvPolynomial.coeff_X, single_one_eq_iff, hne]
        | zero => rfl
        | add x y _ _ hx hy =>
          have hadd : (x.1 + y.1).coeff (Finsupp.single (Sum.inl a) 1) =
              x.1.coeff (Finsupp.single (Sum.inl a) 1) +
                y.1.coeff (Finsupp.single (Sum.inl a) 1) := rfl
          change (x.1 + y.1).coeff _ = 0; rw [hadd, hx, hy, add_zero]
        | smul c x _ hx =>
          change (c • x.1).coeff _ = 0; rw [MvPolynomial.coeff_smul, hx, smul_zero]
      | inr b =>
        have hℓ0 : ℓ ∈ P_coord 0 := (Submodule.mem_iInf P_coord).mp hℓ 0
        clear hℓ
        dsimp only [P_coord] at hℓ0
        rw [coordSubspace_def] at hℓ0
        induction hℓ0 using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨_, ⟨_, _, rfl⟩, rfl⟩
          simp [MvPolynomial.coeff_X, single_one_eq_iff]
        | zero => rfl
        | add x y _ _ hx hy =>
          have hadd : (x.1 + y.1).coeff (Finsupp.single (Sum.inr b) 1) =
              x.1.coeff (Finsupp.single (Sum.inr b) 1) +
                y.1.coeff (Finsupp.single (Sum.inr b) 1) := rfl
          change (x.1 + y.1).coeff _ = 0; rw [hadd, hx, hy, add_zero]
        | smul c x _ hx =>
          change (c • x.1).coeff _ = 0; rw [MvPolynomial.coeff_smul, hx, smul_zero]
    rw [Finset.sum_eq_zero fun a _ ↦ by simp [hc0 (Sum.inl a)],
      Finset.sum_eq_zero fun b _ ↦ by simp [hc0 (Sum.inr b)], add_zero]
    rfl
  have hP_inf : (⨅ j : Fin t, P j) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hx' : e.symm x ∈ ⨅ j : Fin t, P_coord j := (Submodule.mem_iInf P_coord).mpr fun j ↦ by
      have hxj : x ∈ (P_coord j).map e.toLinearMap := hmap j ▸ (Submodule.mem_iInf P).mp hx j
      rcases hxj with ⟨y, hy, rfl⟩
      simpa using hy
    rw [hcoord_inf, Submodule.mem_bot] at hx'
    rw [Submodule.mem_bot]
    exact e.symm.injective (by simpa using hx')
  have hfI : f ∈ ⨅ j : Fin t, linearIdeal (P j) := Ideal.mem_iInf.mpr hfS
  have hdep := dependsOnAtMost_of_mem_iInf_linearIdeal P hP_inf hf3 hfI
  have hW_le : Module.finrank K ↥(⨆ j : Fin t, P j) ≤ N := by
    have hsub : (⨆ j : Fin t, P j) ≤ Submodule.span K (Set.range w) :=
      iSup_le fun j ↦ Submodule.span_mono (by rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩)
    calc
      Module.finrank K ↥(⨆ j : Fin t, P j) ≤
          Module.finrank K ↥(Submodule.span K (Set.range w)) := Submodule.finrank_mono hsub
      _ = N := by rw [finrank_span_eq_card hw, Fintype.card_fin]
  have hI2_le :
      Module.finrank K (homogeneousPart (⨅ j : Fin t, linearIdeal (P j)) 2) ≤
        (validCoordPairs S).card := by
    have hiInf_map :
        Ideal.map (liftLinearEquiv e).toRingHom (⨅ j : Fin t, linearIdeal (P_coord j)) =
          ⨅ j : Fin t, linearIdeal (P j) := by
      rw [map_liftLinearEquiv_iInf_linearIdeal]
      simp_rw [hmap]
    rw [← hiInf_map, finrank_homogeneousPart_map_liftLinearEquiv]
    exact finrank_homogeneousPart_two_iInf_inl_coordSubspace_le S hempty
  exact dependsOnAtMost_mono (Nat.add_le_add hW_le hI2_le) hdep

lemma eq_span_image_three_of_finrank_three {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {N : ℕ} {w : Fin N → V} (hw : LinearIndependent K w)
    {P : Submodule K V} (hP : Module.finrank K P = 3)
    (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : w i ∈ P) (hj : w j ∈ P) (hk : w k ∈ P) :
    Submodule.span K (w '' (({i, j, k} : Finset (Fin N)) : Set (Fin N))) = P := by
  have : FiniteDimensional K P := Module.finite_of_finrank_pos (by omega)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  · have hli3 : LinearIndependent K (w ∘ ![i, j, k]) := by
      refine hw.comp ![i, j, k] fun a b hab ↦ ?_
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact (hij hab).elim
        | exact (hij hab.symm).elim
        | exact (hik hab).elim
        | exact (hik hab.symm).elim
        | exact (hjk hab).elim
        | exact (hjk hab.symm).elim
    have himg : w '' (({i, j, k} : Finset (Fin N)) : Set (Fin N)) =
        Set.range (w ∘ ![i, j, k]) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨a, rfl | rfl | rfl, rfl⟩
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · rintro ⟨idx, rfl⟩
        fin_cases idx
        exacts [⟨i, Or.inl rfl, rfl⟩, ⟨j, Or.inr (Or.inl rfl), rfl⟩,
          ⟨k, Or.inr (Or.inr rfl), rfl⟩]
    rw [himg, finrank_span_eq_card hli3, Fintype.card_fin, hP]

lemma exists_extend_one_to_three {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P : Submodule K V} (hP : Module.finrank K P = 3)
    {x₀ : V} (hx₀P : x₀ ∈ P) (hx₀_ne : x₀ ≠ 0) :
    ∃ x₁ x₂ : V, x₁ ∈ P ∧ x₂ ∈ P ∧
      P = Submodule.span K ({x₀, x₁, x₂} : Set V) := by
  have hnot1 : ¬ P ≤ Submodule.span K ({x₀} : Set V) := by
    intro hle; have := Submodule.finrank_mono hle
    rw [finrank_span_singleton hx₀_ne, hP] at this; omega
  obtain ⟨x₁, hx₁P, hx₁_not⟩ := exists_mem_notMem_of_not_le hnot1
  have hli1 : LinearIndependent K (Fin.snoc ![x₀] x₁) :=
    linearIndependent_snoc_of_notMem_span (linearIndependent_unique ![x₀] hx₀_ne)
      (by simpa using hx₁_not)
  have hrng1 : Set.range (Fin.snoc ![x₀] x₁) = ({x₀, x₁} : Set V) := by
    ext z; simp; tauto
  have hnot2 : ¬ P ≤ Submodule.span K ({x₀, x₁} : Set V) := by
    intro hle; have := Submodule.finrank_mono hle
    rw [← hrng1, finrank_span_eq_card hli1, Fintype.card_fin, hP] at this; omega
  obtain ⟨x₂, hx₂P, hx₂_not⟩ := exists_mem_notMem_of_not_le hnot2
  have hli2 : LinearIndependent K (Fin.snoc (Fin.snoc ![x₀] x₁) x₂) :=
    linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
  have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₁) x₂) = ({x₀, x₁, x₂} : Set V) := by
    ext z; simp; tauto
  refine ⟨x₁, x₂, hx₁P, hx₂P, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀P, hx₁P, hx₂P]
  · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hP]

lemma exists_extend_two_to_three {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P : Submodule K V} (hP : Module.finrank K P = 3)
    {x₀ x₁ : V} (hx₀P : x₀ ∈ P) (hx₁P : x₁ ∈ P) (hx₀_ne : x₀ ≠ 0)
    (hx₁_not : x₁ ∉ Submodule.span K ({x₀} : Set V)) :
    ∃ x₂ : V, x₂ ∈ P ∧ P = Submodule.span K ({x₀, x₁, x₂} : Set V) := by
  have hli1 : LinearIndependent K (Fin.snoc ![x₀] x₁) :=
    linearIndependent_snoc_of_notMem_span (linearIndependent_unique ![x₀] hx₀_ne)
      (by simpa using hx₁_not)
  have hrng1 : Set.range (Fin.snoc ![x₀] x₁) = ({x₀, x₁} : Set V) := by
    ext z; simp; tauto
  have hnot2 : ¬ P ≤ Submodule.span K ({x₀, x₁} : Set V) := by
    intro hle; have := Submodule.finrank_mono hle
    rw [← hrng1, finrank_span_eq_card hli1, Fintype.card_fin, hP] at this; omega
  obtain ⟨x₂, hx₂P, hx₂_not⟩ := exists_mem_notMem_of_not_le hnot2
  have hli2 : LinearIndependent K (Fin.snoc (Fin.snoc ![x₀] x₁) x₂) :=
    linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
  have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₁) x₂) = ({x₀, x₁, x₂} : Set V) := by
    ext z; simp; tauto
  refine ⟨x₂, hx₂P, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀P, hx₁P, hx₂P]
  · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hP]

/-! ### Cases 1.b, 1.c, and 1.d -/

private lemma minimal_finrank_three_triple {σ K : Type*} [Field K]
    {f : MvPolynomial σ K} {P₁ P₂ P : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (hr : sliceRank f = 3) :
    Module.finrank K P₁ = 3 ∧ Module.finrank K P₂ = 3 ∧ Module.finrank K P = 3 :=
  ⟨(mem_minimalLinearSubspaces.mp hP₁).1.trans hr,
    (mem_minimalLinearSubspaces.mp hP₂).1.trans hr,
    (mem_minimalLinearSubspaces.mp hP).1.trans hr⟩

private lemma case_1b_bound {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    {P₁ P₂ P : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (hr : sliceRank f = 3)
    (h12 : P₁ ⊓ P₂ = ⊥)
    (hd₁ : Module.finrank K ↥(P ⊓ P₁) = 1)
    (hd₁₂ : Module.finrank K ↥(P ⊓ (P₁ ⊔ P₂)) = 1) :
    DependsOnAtMost 12 f := by
  obtain ⟨hdim1, hdim2, hdimP⟩ := minimal_finrank_three_triple hP₁ hP₂ hP hr
  obtain ⟨x₀, hx₀, hx₀_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := P ⊓ P₁)).mp (by omega))
  obtain ⟨x₁, x₂, hx₁, hx₂, hP₁_eq⟩ := exists_extend_one_to_three hdim1 hx₀.2 hx₀_ne
  let b₂ : Module.Basis (Fin 3) K P₂ := (Module.finBasis K P₂).reindex (finCongr hdim2)
  have hnot1 : ¬ P ≤ P₁ ⊔ P₂ := by
    intro hle; have := Submodule.finrank_mono (le_inf le_rfl hle); omega
  obtain ⟨x₆, hx₆P, hx₆_not⟩ := exists_mem_notMem_of_not_le hnot1
  have hdim_sup1 : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ Submodule.span K ({x₀, x₆} : Set _)) = 7 := by
    have hs12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, hdim1, hdim2] at hs12
    have hspan_eq : P₁ ⊔ P₂ ⊔ Submodule.span K ({x₀, x₆} : Set _) =
        (P₁ ⊔ P₂) ⊔ Submodule.span K ({x₆} : Set _) := by
      refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr ?_))
        (sup_le le_sup_left
          ((Submodule.span_mono (Set.singleton_subset_iff.mpr (Or.inr rfl))).trans le_sup_right))
      rintro _ (rfl | rfl)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.2)
      · exact Submodule.mem_sup_right (Submodule.subset_span rfl)
    rw [hspan_eq]
    have hinf0 : (P₁ ⊔ P₂) ⊓ Submodule.span K ({x₆} : Set _) = ⊥ := by
      rw [eq_bot_iff]; intro z ⟨hz12, hz6⟩
      change z ∈ Submodule.span K ({x₆} : Set _) at hz6
      rw [Submodule.mem_span_singleton] at hz6; rcases hz6 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exact (hx₆_not (by simpa [inv_smul_smul₀ hc] using Submodule.smul_mem _ c⁻¹ hz12)).elim
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) (Submodule.span K ({x₆} : Set _))
    have hx₆_ne : x₆ ≠ 0 := fun h0 ↦ hx₆_not (h0 ▸ zero_mem _)
    rw [hinf0, finrank_bot, add_zero, finrank_span_singleton hx₆_ne] at hs
    omega
  have hW3_dim : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ P) = 8 := by
    have hs12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, hdim1, hdim2] at hs12
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P
    rw [inf_comm, hd₁₂, hdimP] at hs; omega
  have hnot_P_sub : ¬ P ≤ P₁ ⊔ P₂ ⊔ Submodule.span K ({x₀, x₆} : Set _) := by
    intro hle
    have hle_W : P₁ ⊔ P₂ ⊔ P ≤ P₁ ⊔ P₂ ⊔ Submodule.span K ({x₀, x₆} : Set _) :=
      sup_le le_sup_left hle
    have := Submodule.finrank_mono hle_W; omega
  obtain ⟨x₇, hx₇P, hx₇_not⟩ := exists_mem_notMem_of_not_le hnot_P_sub
  let w8 : Fin 8 → ↥(LinearForms σ K) :=
    ![x₀, x₁, x₂, (b₂ 0).1, (b₂ 1).1, (b₂ 2).1, x₆, x₇]
  have hP_eq : P = Submodule.span K ({x₀, x₆, x₇} : Set _) := by
    have hx₆_n0 : x₆ ∉ Submodule.span K ({x₀} : Set _) := fun hm ↦
      hx₆_not (Submodule.mem_sup_left (span_singleton_le_of_mem hx₀.2 hm))
    have hli1 := linearIndependent_snoc_of_notMem_span
      (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hx₆_n0)
    have hrng1 : Set.range (Fin.snoc ![x₀] x₆) = ({x₀, x₆} : Set _) := by
      ext z; simp; tauto
    have hx₇_n06 : x₇ ∉ Submodule.span K ({x₀, x₆} : Set _) := fun hm ↦
      hx₇_not (Submodule.mem_sup_right hm)
    have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
    have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₆) x₇) = ({x₀, x₆, x₇} : Set _) := by
      ext z; simp; tauto
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀.1, hx₆P, hx₇P]
    · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdimP]
  have hw8_span : Submodule.span K (Set.range w8) = P₁ ⊔ P₂ ⊔ P := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le ?_ ?_) ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₁)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₂)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ 0).2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ 1).2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right (b₂ 2).2)
      · exact Submodule.mem_sup_right hx₆P
      · exact Submodule.mem_sup_right hx₇P
    · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨2, rfl⟩]
    · intro z hz
      have hb : (⟨z, hz⟩ : P₂) ∈ Submodule.span K (Set.range b₂) := by rw [b₂.span_eq]; trivial
      have hm : z ∈ (Submodule.span K (Set.range b₂)).map P₂.subtype := ⟨⟨z, hz⟩, hb, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨j, rfl⟩; fin_cases j
      exacts [⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
    · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨6, rfl⟩,
        Submodule.subset_span ⟨7, rfl⟩]
  have hw8_li : LinearIndependent K w8 :=
    linearIndependent_fin_of_span_eq_of_finrank_eq hw8_span hW3_dim
  let S8 : Fin 3 → Finset (Fin 8) := ![{0, 1, 2}, {3, 4, 5}, {0, 6, 7}]
  have hempty8 : ∀ a : Fin 8, ∃ j : Fin 3, a ∉ S8 j := by decide
  have hcard8 : 8 + (validCoordPairs S8).card ≤ 12 := by decide
  refine dependsOnAtMost_mono hcard8
    (dependsOnAtMost_of_coord_witness hf3 w8 hw8_li S8 hempty8 fun j ↦ ?_)
  fin_cases j <;> dsimp [S8]
  · rw [eq_span_image_three_of_finrank_three hw8_li hdim1 0 1 2
      (by decide) (by decide) (by decide) hx₀.2 hx₁ hx₂]
    exact (mem_minimalLinearSubspaces.mp hP₁).2
  · rw [eq_span_image_three_of_finrank_three hw8_li hdim2 3 4 5
      (by decide) (by decide) (by decide) (b₂ 0).2 (b₂ 1).2 (b₂ 2).2]
    exact (mem_minimalLinearSubspaces.mp hP₂).2
  · rw [eq_span_image_three_of_finrank_three hw8_li hdimP 0 6 7
      (by decide) (by decide) (by decide) hx₀.1 hx₆P hx₇P]
    exact (mem_minimalLinearSubspaces.mp hP).2

private lemma quadraticPart_case_1c_finrank_le {K : Type*} [Field K] (m : ℕ) :
    Module.finrank K
      (homogeneousPart
        (linearIdeal
            (coordSubspace K (Sum.inl '' (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7)) :
              Set (Fin 7 ⊕ Fin m))) ⊓
          linearIdeal
            (coordSubspace K (Sum.inl '' (({3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)) :
              Set (Fin 7 ⊕ Fin m))) ⊓
          linearIdeal
            (Submodule.span K
              ({varLinearForm K (Sum.inl (0 : Fin 7)),
                varLinearForm K (Sum.inl 1) + varLinearForm K (Sum.inl 3),
                varLinearForm K (Sum.inl 6)} :
                  Set ↥(LinearForms (Fin 7 ⊕ Fin m) K)))) 2) ≤ 3 := by
  classical
  let τ := Fin 7 ⊕ Fin m
  let S₁ : Finset (Fin 7) := {0, 1, 2}
  let S₂ : Finset (Fin 7) := {3, 4, 5}
  let P₃ : Submodule K ↥(LinearForms τ K) :=
    Submodule.span K
      ({varLinearForm K (Sum.inl 0), varLinearForm K (Sum.inl 1) + varLinearForm K (Sum.inl 3),
        varLinearForm K (Sum.inl 6)} : Set _)
  let J₂ : Ideal (MvPolynomial τ K) :=
    ⨅ j : Fin 2, linearIdeal (coordSubspace K (Sum.inl '' ((![S₁, S₂] j : Finset (Fin 7)) : Set _)))
  let g3 : Fin 3 → MvPolynomial τ K :=
    ![MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 3),
      MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 4),
      MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 5)]
  let M : Submodule K (MvPolynomial τ K) := Submodule.span K (Set.range g3)
  have : Module.Finite K M := Module.Finite.span_of_finite K (Set.finite_range g3)
  suffices hsub :
      homogeneousPart
        (linearIdeal (coordSubspace K (Sum.inl '' (S₁ : Set (Fin 7)))) ⊓
          linearIdeal (coordSubspace K (Sum.inl '' (S₂ : Set (Fin 7)))) ⊓
          linearIdeal P₃) 2 ≤ M by
    calc
      Module.finrank K (homogeneousPart _ 2) ≤ Module.finrank K M := Submodule.finrank_mono hsub
      _ ≤ (Set.range g3).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin 3) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = 3 := Fintype.card_fin 3
  intro q hq
  rcases mem_homogeneousPart.mp hq with ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq_hom⟩
  have hempty2 : ∀ a : Fin 7, ∃ j : Fin 2, a ∉ (![S₁, S₂] j) := by decide
  have hqJ₂ : q ∈ homogeneousPart J₂ 2 :=
    mem_homogeneousPart.mpr ⟨Ideal.mem_iInf.mpr fun j ↦ by fin_cases j <;> assumption, hq_hom⟩
  have hspan9 := homogeneousPart_two_iInf_inl_coordSubspace_le_span (K := K) (m := m)
    ![S₁, S₂] hempty2 hqJ₂
  rw [Submodule.mem_span_range_iff_exists_fun] at hspan9
  rcases hspan9 with ⟨c, rfl⟩
  let ψ : MvPolynomial τ K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval fun idx ↦
      match idx with
      | Sum.inl 0 => 0
      | Sum.inl 1 => MvPolynomial.X 0
      | Sum.inl 2 => MvPolynomial.X 1
      | Sum.inl 3 => -MvPolynomial.X 0
      | Sum.inl 4 => MvPolynomial.X 2
      | Sum.inl 5 => MvPolynomial.X 3
      | Sum.inl 6 => 0
      | Sum.inr _ => 0
  have hψ_ker : linearIdeal P₃ ≤ RingHom.ker ψ.toRingHom := by
    rw [linearIdeal_def, Ideal.span_le]
    rintro _ ⟨ℓ, hℓ, rfl⟩
    induction hℓ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl <;> simp [RingHom.mem_ker, ψ]
    | zero => simp
    | add x y _ _ hx hy => rw [Submodule.coe_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ hx
  have hψ0 : ψ (∑ p : ↥(validCoordPairs ![S₁, S₂]),
      c p • MvPolynomial.monomial
        (Finsupp.single (Sum.inl p.1.1) 1 + Finsupp.single (Sum.inl p.1.2) 1) 1) = 0 :=
    hψ_ker hq3
  have hcoeff_neg : ∀ (g : MvPolynomial (Fin 4) K) (d : Fin 4 →₀ ℕ),
      (-g).coeff d = -g.coeff d := fun g d ↦ by
    have h : (g + -g).coeff d = g.coeff d + (-g).coeff d := rfl
    rw [add_neg_cancel] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hc_zero_of_ne0 : ∀ p : ↥(validCoordPairs ![S₁, S₂]), p.1.1 ≠ 0 → c p = 0 := by
    intro p hp0
    have hp_cases :
        p.1 = (1, 3) ∨ p.1 = (1, 4) ∨ p.1 = (1, 5) ∨
        p.1 = (2, 3) ∨ p.1 = (2, 4) ∨ p.1 = (2, 5) := by
      have hp_mem := p.2
      revert hp_mem hp0
      generalize p.1 = ab
      revert ab
      decide
    let targetExp : Fin 7 × Fin 7 → (Fin 4 →₀ ℕ) := fun ab ↦
      if ab = (1, 3) then Finsupp.single 0 1 + Finsupp.single 0 1
      else if ab = (1, 4) then Finsupp.single 0 1 + Finsupp.single 2 1
      else if ab = (1, 5) then Finsupp.single 0 1 + Finsupp.single 3 1
      else if ab = (2, 3) then Finsupp.single 1 1 + Finsupp.single 0 1
      else if ab = (2, 4) then Finsupp.single 1 1 + Finsupp.single 2 1
      else Finsupp.single 1 1 + Finsupp.single 3 1
    let d₀ : Fin 4 →₀ ℕ := targetExp p.1
    have hcoeff0 :
        (ψ (∑ q : ↥(validCoordPairs ![S₁, S₂]),
          c q • MvPolynomial.monomial
            (Finsupp.single (Sum.inl q.1.1) 1 +
              Finsupp.single (Sum.inl q.1.2) 1) 1)).coeff d₀ = 0 := by
      rw [hψ0]; rfl
    rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single p] at hcoeff0
    · have hmon_eq : ∀ a b : Fin 7,
          (MvPolynomial.monomial
            (Finsupp.single (Sum.inl a : τ) 1 + Finsupp.single (Sum.inl b) 1) (1 : K)) =
            MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inl b) := fun a b ↦ by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, hmon_eq] at hcoeff0
      rcases hp_cases with h | h | h | h | h | h <;>
      · rw [h] at hcoeff0
        dsimp [d₀, targetExp] at hcoeff0
        rw [h] at hcoeff0
        simp only [ψ, map_mul, MvPolynomial.aeval_X] at hcoeff0
        try rw [mul_neg, hcoeff_neg] at hcoeff0
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff0
        exact mul_eq_zero.mp hcoeff0 |>.resolve_right (by simp)
    · intro q _ hqp
      have hmon_eq :
          (MvPolynomial.monomial
            (Finsupp.single (Sum.inl q.1.1 : τ) 1 + Finsupp.single (Sum.inl q.1.2) 1) (1 : K)) =
            MvPolynomial.X (Sum.inl q.1.1) * MvPolynomial.X (Sum.inl q.1.2) := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul, hmon_eq]
      have hq_all :
          q.1 = (0, 3) ∨ q.1 = (0, 4) ∨ q.1 = (0, 5) ∨
          q.1 = (1, 3) ∨ q.1 = (1, 4) ∨ q.1 = (1, 5) ∨
          q.1 = (2, 3) ∨ q.1 = (2, 4) ∨ q.1 = (2, 5) := by
        have hqm := q.2
        revert hqm
        generalize q.1 = ab
        revert ab
        decide
      have hne_ab : q.1 ≠ p.1 := fun hEq ↦ hqp (Subtype.ext hEq)
      rcases hq_all with hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq' | hq'
      · rw [hq']; simp [ψ]
      · rw [hq']; simp [ψ]
      · rw [hq']; simp [ψ]
      all_goals
        rcases hp_cases with hp' | hp' | hp' | hp' | hp' | hp'
        all_goals
          rw [hq'] at hne_ab ⊢
          first
          | (rw [hp'] at hne_ab; exact (hne_ab rfl).elim)
          | (dsimp only [d₀, targetExp]
             rw [hp']
             simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
               ↓reduceIte, ψ, map_mul, MvPolynomial.aeval_X]
             try rw [mul_neg, hcoeff_neg]
             simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
               MvPolynomial.coeff_monomial]
             split_ifs with hExp
             · exfalso
               have h0 := DFunLike.congr_fun hExp 0
               have h1 := DFunLike.congr_fun hExp 1
               have h2 := DFunLike.congr_fun hExp 2
               simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1 h2
               simp at h0 h1 h2
             · simp)
    · simp
  refine Submodule.sum_mem M fun p _ ↦ ?_
  by_cases hp0 : p.1.1 = 0
  · have hp2 : p.1 = (0, 3) ∨ p.1 = (0, 4) ∨ p.1 = (0, 5) := by
      have hpm := p.2
      revert hpm hp0
      generalize p.1 = ab
      revert ab
      decide
    have hmon_eq :
        (MvPolynomial.monomial
          (Finsupp.single (Sum.inl p.1.1 : τ) 1 + Finsupp.single (Sum.inl p.1.2) 1) (1 : K)) =
          MvPolynomial.X (Sum.inl p.1.1) * MvPolynomial.X (Sum.inl p.1.2) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hmon_eq]
    rcases hp2 with h | h | h
    · rw [show p.1.1 = 0 from congrArg Prod.fst h, show p.1.2 = 3 from congrArg Prod.snd h]
      exact Submodule.smul_mem M _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [show p.1.1 = 0 from congrArg Prod.fst h, show p.1.2 = 4 from congrArg Prod.snd h]
      exact Submodule.smul_mem M _ (Submodule.subset_span ⟨1, rfl⟩)
    · rw [show p.1.1 = 0 from congrArg Prod.fst h, show p.1.2 = 5 from congrArg Prod.snd h]
      exact Submodule.smul_mem M _ (Submodule.subset_span ⟨2, rfl⟩)
  · rw [hc_zero_of_ne0 p hp0, zero_smul]
    exact zero_mem M

private lemma case_1c_bound {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    {P₁ P₂ P : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (hr : sliceRank f = 3)
    (h12 : P₁ ⊓ P₂ = ⊥)
    (hd₁ : Module.finrank K ↥(P ⊓ P₁) = 1) (hd₂ : P ⊓ P₂ = ⊥)
    (hd₁₂ : Module.finrank K ↥(P ⊓ (P₁ ⊔ P₂)) = 2) :
    DependsOnAtMost 12 f := by
  obtain ⟨hdim1, hdim2, hdimP⟩ := minimal_finrank_three_triple hP₁ hP₂ hP hr
  obtain ⟨x₀, hx₀, hx₀_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := P ⊓ P₁)).mp (by omega))
  have hnot_sub : ¬ P ⊓ (P₁ ⊔ P₂) ≤ P ⊓ P₁ := by
    intro hle; have := Submodule.finrank_mono hle; omega
  obtain ⟨u, ⟨huP, hu12⟩, hu_not⟩ := exists_mem_notMem_of_not_le hnot_sub
  rcases Submodule.mem_sup.mp hu12 with ⟨x₁, hx₁, x₃, hx₃, rfl⟩
  have hx₃_ne : x₃ ≠ 0 := fun h0 ↦ hu_not ⟨huP, by simpa [h0] using hx₁⟩
  have hx₁_not_x₀ : x₁ ∉ Submodule.span K ({x₀} : Set _) := by
    intro hm
    have hx₁P : x₁ ∈ P := span_singleton_le_of_mem hx₀.1 hm
    have hx₃P : x₃ ∈ P ⊓ P₂ := ⟨by simpa using sub_mem huP hx₁P, hx₃⟩
    exact hx₃_ne ((Submodule.mem_bot K).mp (hd₂ ▸ hx₃P))
  obtain ⟨x₂, hx₂, hP₁_eq⟩ := exists_extend_two_to_three hdim1 hx₀.2 hx₁ hx₀_ne hx₁_not_x₀
  obtain ⟨x₄, x₅, hx₄, hx₅, hP₂_eq⟩ := exists_extend_one_to_three hdim2 hx₃ hx₃_ne
  have hP_not_12 : ¬ P ≤ P₁ ⊔ P₂ := by
    intro hle; have := Submodule.finrank_mono (le_inf le_rfl hle); omega
  obtain ⟨x₆, hx₆P, hx₆_not⟩ := exists_mem_notMem_of_not_le hP_not_12
  have hu_not_x₀ : x₁ + x₃ ∉ Submodule.span K ({x₀} : Set _) := fun hm ↦
    hu_not ⟨huP, span_singleton_le_of_mem hx₀.2 hm⟩
  have hx₆_not_0u : x₆ ∉ Submodule.span K ({x₀, x₁ + x₃} : Set _) := by
    intro hm
    refine hx₆_not (Submodule.span_le.mpr ?_ hm)
    rintro _ (rfl | rfl)
    · exact Submodule.mem_sup_left hx₀.2
    · exact Submodule.add_mem_sup hx₁ hx₃
  have hP_eq : P = Submodule.span K ({x₀, x₁ + x₃, x₆} : Set _) := by
    have hli1 := linearIndependent_snoc_of_notMem_span
      (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hu_not_x₀)
    have hrng1 : Set.range (Fin.snoc ![x₀] (x₁ + x₃)) = ({x₀, x₁ + x₃} : Set _) := by
      ext z; simp; tauto
    have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
    have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] (x₁ + x₃)) x₆) =
        ({x₀, x₁ + x₃, x₆} : Set _) := by
      ext z; simp; tauto
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀.1, huP, hx₆P]
    · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdimP]
  let w7 : Fin 7 → ↥(LinearForms σ K) := ![x₀, x₁, x₂, x₃, x₄, x₅, x₆]
  have hW3_dim : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ P) = 7 := by
    have hs12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, hdim1, hdim2] at hs12
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P
    rw [inf_comm, hd₁₂, hdimP] at hs; omega
  have hw7_span : Submodule.span K (Set.range w7) = P₁ ⊔ P₂ ⊔ P := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le ?_ ?_) ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₁)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₂)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₃)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₄)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₅)
      · exact Submodule.mem_sup_right hx₆P
    · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨2, rfl⟩]
    · rw [hP₂_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨3, rfl⟩, Submodule.subset_span ⟨4, rfl⟩,
        Submodule.subset_span ⟨5, rfl⟩]
    · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact add_mem (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨3, rfl⟩)
      · exact Submodule.subset_span ⟨6, rfl⟩
  have hw7_li : LinearIndependent K w7 :=
    linearIndependent_fin_of_span_eq_of_finrank_eq hw7_span hW3_dim
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (Submodule.span K (Set.range w7))
  let e7 := extendLinearIndependentEquiv w7 hw7_li U hWU
  let fam : Fin 3 → Submodule K ↥(LinearForms σ K) := ![P₁, P₂, P]
  have hfam_inf : (⨅ j : Fin 3, fam j) = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    exact h12 ▸ ⟨(Submodule.mem_iInf fam).mp hz 0, (Submodule.mem_iInf fam).mp hz 1⟩
  have hfI : f ∈ ⨅ j : Fin 3, linearIdeal (fam j) := by
    rw [Ideal.mem_iInf]; intro j; fin_cases j
    · exact (mem_minimalLinearSubspaces.mp hP₁).2
    · exact (mem_minimalLinearSubspaces.mp hP₂).2
    · exact (mem_minimalLinearSubspaces.mp hP).2
  have hdep := dependsOnAtMost_of_mem_iInf_linearIdeal fam hfam_inf hf3 hfI
  have hW_sup : (⨆ j : Fin 3, fam j) ≤ P₁ ⊔ P₂ ⊔ P := by
    refine iSup_le fun j ↦ ?_; fin_cases j
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  let fam_c : Fin 3 → Submodule K ↥(LinearForms (Fin 7 ⊕ Fin (Module.finrank K U)) K) :=
    ![coordSubspace K (Sum.inl '' (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7))),
      coordSubspace K (Sum.inl '' (({3, 4, 5} : Finset (Fin 7)) : Set (Fin 7))),
      Submodule.span K
        ({varLinearForm K (Sum.inl 0), varLinearForm K (Sum.inl 1) + varLinearForm K (Sum.inl 3),
          varLinearForm K (Sum.inl 6)} : Set _)]
  have hmap_fam : ∀ j : Fin 3, (fam_c j).map e7.toLinearMap = fam j := by
    have hcomp : ((e7.toLinearMap ∘ varLinearForm K) ∘ Sum.inl) = w7 :=
      funext (extendLinearIndependentEquiv_inl w7 hw7_li U hWU)
    have he7 : ∀ a : Fin 7, e7.toLinearMap (varLinearForm K (Sum.inl a)) = w7 a :=
      extendLinearIndependentEquiv_inl w7 hw7_li U hWU
    intro j; fin_cases j
    · change (coordSubspace K (Sum.inl '' (({0, 1, 2} : Finset (Fin 7)) : Set (Fin 7)))).map
          e7.toLinearMap = P₁
      rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, ← Set.image_comp, hcomp,
        Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      exact hP₁_eq.symm
    · change (coordSubspace K (Sum.inl '' (({3, 4, 5} : Finset (Fin 7)) : Set (Fin 7)))).map
          e7.toLinearMap = P₂
      rw [coordSubspace_def, Submodule.map_span, ← Set.image_comp, ← Set.image_comp, hcomp,
        Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
      exact hP₂_eq.symm
    · change (Submodule.span K
          ({varLinearForm K (Sum.inl 0), varLinearForm K (Sum.inl 1) + varLinearForm K (Sum.inl 3),
            varLinearForm K (Sum.inl 6)} : Set _)).map e7.toLinearMap = P
      rw [Submodule.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
        map_add, he7 0, he7 1, he7 3, he7 6]
      exact hP_eq.symm
  have hiInf_map :
      Ideal.map (liftLinearEquiv e7).toRingHom (⨅ j : Fin 3, linearIdeal (fam_c j)) =
        ⨅ j : Fin 3, linearIdeal (fam j) := by
    rw [map_liftLinearEquiv_iInf_linearIdeal]; simp_rw [hmap_fam]
  have hiInf_eq : (⨅ j : Fin 3, linearIdeal (fam_c j)) =
      linearIdeal (fam_c 0) ⊓ linearIdeal (fam_c 1) ⊓ linearIdeal (fam_c 2) := by
    ext g
    simp only [Ideal.mem_iInf, Ideal.mem_inf]
    exact ⟨fun h ↦ ⟨⟨h 0, h 1⟩, h 2⟩, fun ⟨⟨h0, h1⟩, h2⟩ j ↦ by fin_cases j <;> assumption⟩
  have hI2_le3 : Module.finrank K (homogeneousPart (⨅ j : Fin 3, linearIdeal (fam j)) 2) ≤ 3 := by
    rw [← hiInf_map, finrank_homogeneousPart_map_liftLinearEquiv, hiInf_eq]
    exact quadraticPart_case_1c_finrank_le (Module.finrank K U)
  have hW_le7 : Module.finrank K ↥(⨆ j : Fin 3, fam j) ≤ 7 :=
    hW3_dim ▸ Submodule.finrank_mono hW_sup
  exact dependsOnAtMost_mono (by omega) hdep

private lemma case_1d_bound {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3)
    {P₁ P₂ P : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (hr : sliceRank f = 3)
    (h12 : P₁ ⊓ P₂ = ⊥)
    (hd₁ : Module.finrank K ↥(P ⊓ P₁) = 1) (hd₂ : Module.finrank K ↥(P ⊓ P₂) = 1)
    (hd₁₂ : Module.finrank K ↥(P ⊓ (P₁ ⊔ P₂)) = 2) :
    DependsOnAtMost 12 f := by
  obtain ⟨hdim1, hdim2, hdimP⟩ := minimal_finrank_three_triple hP₁ hP₂ hP hr
  obtain ⟨x₀, hx₀, hx₀_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := P ⊓ P₁)).mp (by omega))
  obtain ⟨x₁, x₂, hx₁, hx₂, hP₁_eq⟩ := exists_extend_one_to_three hdim1 hx₀.2 hx₀_ne
  obtain ⟨x₃, hx₃, hx₃_ne⟩ :=
    exists_ne_zero_of_ne_bot ((submodule_finrank_pos_iff (P := P ⊓ P₂)).mp (by omega))
  obtain ⟨x₄, x₅, hx₄, hx₅, hP₂_eq⟩ := exists_extend_one_to_three hdim2 hx₃.2 hx₃_ne
  have hP_not_12 : ¬ P ≤ P₁ ⊔ P₂ := by
    intro hle; have := Submodule.finrank_mono (le_inf le_rfl hle); omega
  obtain ⟨x₆, hx₆P, hx₆_not⟩ := exists_mem_notMem_of_not_le hP_not_12
  have hx₃_not_x₀ : x₃ ∉ Submodule.span K ({x₀} : Set _) := fun hm ↦
    hx₃_ne ((Submodule.mem_bot K).mp
      (h12 ▸ ⟨span_singleton_le_of_mem hx₀.2 hm, hx₃.2⟩))
  have hx₆_not_03 : x₆ ∉ Submodule.span K ({x₀, x₃} : Set _) := fun hm ↦
    hx₆_not (Submodule.span_le.mpr (by
      rintro _ (rfl | rfl)
      exacts [Submodule.mem_sup_left hx₀.2, Submodule.mem_sup_right hx₃.2]) hm)
  have hP_eq : P = Submodule.span K ({x₀, x₃, x₆} : Set _) := by
    have hli1 := linearIndependent_snoc_of_notMem_span
      (linearIndependent_unique ![x₀] hx₀_ne) (by simpa using hx₃_not_x₀)
    have hrng1 : Set.range (Fin.snoc ![x₀] x₃) = ({x₀, x₃} : Set _) := by
      ext z; simp; tauto
    have hli2 := linearIndependent_snoc_of_notMem_span hli1 (by rwa [hrng1])
    have hrng2 : Set.range (Fin.snoc (Fin.snoc ![x₀] x₃) x₆) = ({x₀, x₃, x₆} : Set _) := by
      ext z; simp; tauto
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl); exacts [hx₀.1, hx₃.1, hx₆P]
    · rw [← hrng2, finrank_span_eq_card hli2, Fintype.card_fin, hdimP]
  let w7 : Fin 7 → ↥(LinearForms σ K) := ![x₀, x₁, x₂, x₃, x₄, x₅, x₆]
  have hW3_dim : Module.finrank K ↥(P₁ ⊔ P₂ ⊔ P) = 7 := by
    have hs12 := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
    rw [h12, finrank_bot, add_zero, hdim1, hdim2] at hs12
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (P₁ ⊔ P₂) P
    rw [inf_comm, hd₁₂, hdimP] at hs; omega
  have hw7_span : Submodule.span K (Set.range w7) = P₁ ⊔ P₂ ⊔ P := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (sup_le ?_ ?_) ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₀.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₁)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx₂)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₃.2)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₄)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx₅)
      · exact Submodule.mem_sup_right hx₆P
    · rw [hP₁_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩,
        Submodule.subset_span ⟨2, rfl⟩]
    · rw [hP₂_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨3, rfl⟩, Submodule.subset_span ⟨4, rfl⟩,
        Submodule.subset_span ⟨5, rfl⟩]
    · rw [hP_eq, Submodule.span_le]; rintro _ (rfl | rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨3, rfl⟩,
        Submodule.subset_span ⟨6, rfl⟩]
  have hw7_li : LinearIndependent K w7 :=
    linearIndependent_fin_of_span_eq_of_finrank_eq hw7_span hW3_dim
  let S7 : Fin 3 → Finset (Fin 7) := ![{0, 1, 2}, {3, 4, 5}, {0, 3, 6}]
  have hempty7 : ∀ a : Fin 7, ∃ j : Fin 3, a ∉ S7 j := by decide
  have hcard7 : 7 + (validCoordPairs S7).card ≤ 12 := by decide
  refine dependsOnAtMost_mono hcard7
    (dependsOnAtMost_of_coord_witness hf3 w7 hw7_li S7 hempty7 fun j ↦ ?_)
  fin_cases j <;> dsimp [S7]
  · rw [eq_span_image_three_of_finrank_three hw7_li hdim1 0 1 2
      (by decide) (by decide) (by decide) hx₀.2 hx₁ hx₂]
    exact (mem_minimalLinearSubspaces.mp hP₁).2
  · rw [eq_span_image_three_of_finrank_three hw7_li hdim2 3 4 5
      (by decide) (by decide) (by decide) hx₃.2 hx₄ hx₅]
    exact (mem_minimalLinearSubspaces.mp hP₂).2
  · rw [eq_span_image_three_of_finrank_three hw7_li hdimP 0 3 6
      (by decide) (by decide) (by decide) hx₀.1 hx₃.1 hx₆P]
    exact (mem_minimalLinearSubspaces.mp hP).2

/-- Unified variable-dependence bound covering Cases 1.a–1.d: if `sliceRank f = 3`,
`P₁, P₂, P ∈ 𝒫_f` satisfy `P₁ ⊓ P₂ = ⊥` and `¬ P ≤ P₁ ⊔ P₂`, and `P` is in neither of the two
`(2, 0)` / `(0, 2)` configurations of Case 1.e, then `f` depends on at most `12` variables. -/
theorem dependsOnAtMost_twelve_of_non_case1e {σ K : Type*} [Field K] [Finite σ]
    {f : MvPolynomial σ K} (hf3 : f.IsHomogeneous 3) (hr : sliceRank f = 3)
    {P₁ P₂ P : Submodule K ↥(LinearForms σ K)}
    (hP₁ : P₁ ∈ minimalLinearSubspaces f) (hP₂ : P₂ ∈ minimalLinearSubspaces f)
    (hP : P ∈ minimalLinearSubspaces f) (h12 : P₁ ⊓ P₂ = ⊥)
    (hP_not : ¬ P ≤ P₁ ⊔ P₂)
    (hnot_e1 : ¬ (Module.finrank K ↥(P ⊓ P₁) = 2 ∧ P ⊓ P₂ = ⊥))
    (hnot_e2 : ¬ (Module.finrank K ↥(P ⊓ P₂) = 2 ∧ P ⊓ P₁ = ⊥)) :
    DependsOnAtMost 12 f := by
  have hdimP : Module.finrank K P = 3 := (mem_minimalLinearSubspaces.mp hP).1.trans hr
  let d₁ := Module.finrank K ↥(P ⊓ P₁)
  let d₂ := Module.finrank K ↥(P ⊓ P₂)
  let d₁₂ := Module.finrank K ↥(P ⊓ (P₁ ⊔ P₂))
  have hd₁₂_le2 : d₁₂ ≤ 2 := by
    have hlt : P ⊓ (P₁ ⊔ P₂) < P := lt_of_le_of_ne inf_le_left fun hEq ↦ hP_not (inf_eq_left.mp hEq)
    have := Submodule.finrank_lt_finrank_of_lt hlt; omega
  have hd_sum : d₁ + d₂ ≤ d₁₂ := by
    have hinf0 : (P ⊓ P₁) ⊓ (P ⊓ P₂) = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩; exact h12 ▸ ⟨hx1.2, hx2.2⟩
    have hs := Submodule.finrank_sup_add_finrank_inf_eq (P ⊓ P₁) (P ⊓ P₂)
    rw [hinf0, finrank_bot, add_zero] at hs
    have hle := Submodule.finrank_mono
      (sup_le (inf_le_inf_left P le_sup_left) (inf_le_inf_left P le_sup_right) :
        (P ⊓ P₁) ⊔ (P ⊓ P₂) ≤ P ⊓ (P₁ ⊔ P₂))
    dsimp [d₁, d₂, d₁₂] at *; omega
  by_cases h00 : d₁ = 0 ∧ d₂ = 0
  · have hP1_bot : P₁ ⊓ P = ⊥ := by rw [inf_comm]; exact Submodule.finrank_eq_zero.mp h00.1
    have hP2_bot : P₂ ⊓ P = ⊥ := by rw [inf_comm]; exact Submodule.finrank_eq_zero.mp h00.2
    have h9 := deg3_trivial_intersect_estimate hf3 (by omega) hP₁ hP₂ hP h12 hP1_bot hP2_bot
    rw [hr] at h9
    exact dependsOnAtMost_mono (by norm_num) h9
  · by_cases hb1 : d₁ = 1 ∧ d₂ = 0 ∧ d₁₂ = 1
    · exact case_1b_bound hf3 hP₁ hP₂ hP hr h12 hb1.1 hb1.2.2
    · by_cases hb2 : d₁ = 0 ∧ d₂ = 1 ∧ d₁₂ = 1
      · exact case_1b_bound hf3 hP₂ hP₁ hP hr ((inf_comm _ _).trans h12) hb2.2.1
          (by rw [sup_comm]; exact hb2.2.2)
      · by_cases hc1 : d₁ = 1 ∧ d₂ = 0 ∧ d₁₂ = 2
        · exact case_1c_bound hf3 hP₁ hP₂ hP hr h12 hc1.1
            (Submodule.finrank_eq_zero.mp hc1.2.1) hc1.2.2
        · by_cases hc2 : d₁ = 0 ∧ d₂ = 1 ∧ d₁₂ = 2
          · exact case_1c_bound hf3 hP₂ hP₁ hP hr ((inf_comm _ _).trans h12) hc2.2.1
              (Submodule.finrank_eq_zero.mp hc2.1) (by rw [sup_comm]; exact hc2.2.2)
          · by_cases hd11 : d₁ = 1 ∧ d₂ = 1 ∧ d₁₂ = 2
            · exact case_1d_bound hf3 hP₁ hP₂ hP hr h12 hd11.1 hd11.2.1 hd11.2.2
            · by_cases he1 : d₁ = 2 ∧ d₂ = 0
              · exact (hnot_e1 ⟨he1.1, Submodule.finrank_eq_zero.mp he1.2⟩).elim
              · have he2 : d₁ = 0 ∧ d₂ = 2 := by omega
                exact (hnot_e2 ⟨he2.2, Submodule.finrank_eq_zero.mp he2.1⟩).elim

end

end Papers.arxiv_2206_09121
