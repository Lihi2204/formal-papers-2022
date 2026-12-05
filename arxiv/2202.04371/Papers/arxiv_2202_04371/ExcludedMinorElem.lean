module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Tamás Király, Tamás Schwarcz, Yutaro Yamaguchi, and Yu Yokoi,
"Hypergraph characterization of split matroids", arXiv:2202.04371,
https://arxiv.org/abs/2202.04371 (DOI: 10.1016/j.jcta.2022.105697).
Original paper copyright (c) 2022–2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04371.CyclicFlats
public import Papers.arxiv_2202_04371.ElementarySplit
public import Papers.arxiv_2202_04371.MinorsAndWheels

/-!
# Combinatorial Excluded-Minor Theory of Elementary Split Matroids

This module formalizes the combinatorial excluded-minor theory of elementary split matroids from
Sections 3, 4, and 5.1 of Bérczi, Király, Schwarcz, Yamaguchi, and Yokoi, *"Hypergraph
characterization of split matroids"* (`arXiv:2202.04371`): the single forbidden minor
$U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$, the clutter property of proper cyclic flats and
loop/coloop separator decomposition of $U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$-minor-free finite
matroids, the uniform direct-sum decomposition in the disconnected loopless coloopless clutter
regime, hypergraph representability of direct sums of uniform matroids and of loopless coloopless
clutter matroids, the Section 3 connected 3-truncation witness
$(U_{1,2} \oplus U_{1,2} \oplus U_{1,2} \oplus U_{1,2})_3$, and the four disconnected obstructions
to being nearly-elementary-split used in Section 5.1.

## Main declarations

- Forbidden minor $U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$:
  `excludedMinorElem`, `excludedMinorElem_def`, `excludedMinorElem_ground`,
  `instFiniteExcludedMinorElem`, `excludedMinorElem_ncard_ground`,
  `excludedMinorElem_rank`, `excludedMinorElemIsoAssoc`,
  `excludedMinorElemDualIso`, `excludedMinorElem_dual_isIso`,
  `hasIsoMinor_excludedMinorElem_dual_iff`,
  `not_isElementarySplit_excludedMinorElem`, `IsElementarySplit.of_hasIsoMinor`,
  `IsElementarySplit.not_hasIsoMinor_excludedMinorElem`.
- Clutter and loop/coloop structure of $U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$-minor-free matroids:
  `isAntichain_isProperCyclicFlat_of_not_hasIsoMinor_excludedMinorElem`,
  `exists_separator_isUniform_of_not_loopless_coloopless`,
  `loopless_clutter_or_separator_of_not_hasIsoMinor_excludedMinorElem`.
- Disconnected clutter decomposition, uniform direct sums, and combinatorial characterization:
  `isProperCyclicFlat_eq_or_compl_of_isSeparator_clutter`,
  `exists_separator_isUniform_of_not_connected_clutter`,
  `isElementarySplit_of_isSeparator_isUniform`,
  `isElementarySplit_sum_of_isUniform`,
  `isElementarySplit_of_loopless_coloopless_clutter`,
  `isElementarySplit_of_not_hasIsoMinor_excludedMinorElem`,
  `isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem`.
- Section 3 truncation witness $(U_{1,2} \oplus U_{1,2} \oplus U_{1,2} \oplus U_{1,2})_3$:
  `truncFourUnifOneTwo`, `truncFourUnifOneTwo_def`,
  `truncFourUnifOneTwo_ground`, `instFiniteTruncFourUnifOneTwo`,
  `truncFourUnifOneTwo_connected`,
  `truncFourUnifOneTwo_hasIsoMinor_excludedMinorElem`,
  `not_isElementarySplit_truncFourUnifOneTwo`.
- Nearly-elementary-split minor-closedness and Section 5.1 disconnected obstructions:
  `isIsoMinorClosed_isElementarySplit`,
  `isIsoMinorClosed_isNearly_isElementarySplit`,
  `isNearly_finite_imp_isElementarySplit_iff`,
  `isNearly_isElementarySplit_of_hasIsoMinor`,
  `not_nearly_isElementarySplit_wheelTwo_sum_unif_one_two`,
  `not_nearly_isElementarySplit_three_unif_one_two`,
  `not_nearly_isElementarySplit_unif_zero_two_sum_wheelTwo`,
  `not_nearly_isElementarySplit_unif_zero_two_sum_two_unif_one_two`.

## Source correspondence

In `split.tex`:
- Section 3: `truncFourUnifOneTwo`,
  `truncFourUnifOneTwo_connected`,
  `truncFourUnifOneTwo_hasIsoMinor_excludedMinorElem`,
  `not_isElementarySplit_truncFourUnifOneTwo`.
- : `excludedMinorElem`,
  `not_isElementarySplit_excludedMinorElem`,
  `IsElementarySplit.not_hasIsoMinor_excludedMinorElem`,
  `isAntichain_isProperCyclicFlat_of_not_hasIsoMinor_excludedMinorElem`,
  `exists_separator_isUniform_of_not_loopless_coloopless`,
  `loopless_clutter_or_separator_of_not_hasIsoMinor_excludedMinorElem`,
  `isProperCyclicFlat_eq_or_compl_of_isSeparator_clutter`,
  `exists_separator_isUniform_of_not_connected_clutter`,
  `isElementarySplit_of_isSeparator_isUniform`,
  `isElementarySplit_sum_of_isUniform`,
  `isElementarySplit_of_loopless_coloopless_clutter`,
  `isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem`.
- Section 5.1: `isIsoMinorClosed_isElementarySplit`,
  `isIsoMinorClosed_isNearly_isElementarySplit`,
  `isNearly_finite_imp_isElementarySplit_iff`,
  `isNearly_isElementarySplit_of_hasIsoMinor`,
  `not_nearly_isElementarySplit_wheelTwo_sum_unif_one_two`,
  `not_nearly_isElementarySplit_three_unif_one_two`,
  `not_nearly_isElementarySplit_unif_zero_two_sum_wheelTwo`,
  `not_nearly_isElementarySplit_unif_zero_two_sum_two_unif_one_two`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Matroid Set Function

/-! ### 1. The Forbidden Minor $U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$ -/

section ForbiddenMinor

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The single forbidden minor $U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$ characterizing elementary
split matroids, left-associated on `(Fin 1 ⊕ Fin 2) ⊕ Fin 1`. -/
def excludedMinorElem : Matroid ((Fin 1 ⊕ Fin 2) ⊕ Fin 1) :=
  ((unif 0 1).sum (unif 1 2)).sum (unif 1 1)

/-- Unfolded definition of `excludedMinorElem`. -/
theorem excludedMinorElem_def :
    excludedMinorElem = ((unif 0 1).sum (unif 1 2)).sum (unif 1 1) := rfl

private lemma sum_ground_univ {γ δ : Type*} {M₁ : Matroid γ} {M₂ : Matroid δ}
    (h₁ : M₁.E = univ) (h₂ : M₂.E = univ) : (M₁.sum M₂).E = univ := by
  ext x; cases x <;> simp [h₁, h₂]

/-- The ground set of `excludedMinorElem` is `Set.univ`. -/
@[simp, grind =] theorem excludedMinorElem_ground : excludedMinorElem.E = univ := by
  rw [excludedMinorElem_def]
  exact sum_ground_univ (sum_ground_univ (unif_ground 0 1) (unif_ground 1 2)) (unif_ground 1 1)

/-- `excludedMinorElem` is a finite matroid. -/
instance instFiniteExcludedMinorElem : excludedMinorElem.Finite := ⟨Set.toFinite _⟩

/-- `excludedMinorElem` has `4` elements in its ground set. -/
theorem excludedMinorElem_ncard_ground : excludedMinorElem.E.ncard = 4 := by
  rw [excludedMinorElem_ground, ncard_univ, Nat.card_eq_fintype_card]; decide

private lemma sum_rank_eq {γ δ : Type*} (M₁ : Matroid γ) (M₂ : Matroid δ)
    [M₁.Finite] [M₂.Finite] : (M₁.sum M₂).rank = M₁.rank + M₂.rank := by
  obtain ⟨B₁, hB₁⟩ := M₁.exists_isBase; obtain ⟨B₂, hB₂⟩ := M₂.exists_isBase
  set B : Set (γ ⊕ δ) := Sum.inl '' B₁ ∪ Sum.inr '' B₂
  have hB : (M₁.sum M₂).IsBase B := sum_isBase_iff.mpr
    ⟨by rwa [show Sum.inl ⁻¹' B = B₁ by ext a; simp [B]],
      by rwa [show Sum.inr ⁻¹' B = B₂ by ext b; simp [B]]⟩
  have hdj : Disjoint (Sum.inl '' B₁ : Set (γ ⊕ δ)) (Sum.inr '' B₂) := by
    rw [disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, hab⟩; cases hab
  rw [← hB.ncard_eq_rank, ← hB₁.ncard_eq_rank, ← hB₂.ncard_eq_rank,
    ncard_union_eq hdj ((M₁.set_finite B₁ hB₁.subset_ground).image _)
      ((M₂.set_finite B₂ hB₂.subset_ground).image _),
    ncard_image_of_injective B₁ Sum.inl_injective, ncard_image_of_injective B₂ Sum.inr_injective]

/-- The rank of `excludedMinorElem` is `2`. -/
@[simp] theorem excludedMinorElem_rank : excludedMinorElem.rank = 2 := by
  have : ((unif 0 1).sum (unif 1 2)).Finite := ⟨Set.toFinite _⟩
  rw [excludedMinorElem_def, sum_rank_eq, sum_rank_eq, unif_rank_eq, unif_rank_eq, unif_rank_eq]
  decide

/-- Canonical associativity isomorphism between `excludedMinorElem` and the right-associated direct
sum `(unif 0 1).sum ((unif 1 2).sum (unif 1 1))`. -/
def excludedMinorElemIsoAssoc :
    excludedMinorElem.Iso ((unif 0 1).sum ((unif 1 2).sum (unif 1 1))) :=
  sumAssocIso (unif 0 1) (unif 1 2) (unif 1 1)

/-- Self-duality isomorphism of `excludedMinorElem`: its dual
`(U_{1,1} ⊕ U_{1,2}) ⊕ U_{0,1}` is isomorphic to `excludedMinorElem`. -/
def excludedMinorElemDualIso : excludedMinorElem✶.Iso excludedMinorElem := by
  have hd : excludedMinorElem✶ = ((unif 1 1).sum (unif 1 2)).sum (unif 0 1) := by
    rw [excludedMinorElem_def, sum_dual, sum_dual, unif_dual_eq (by omega : 0 ≤ 1),
      unif_dual_eq (by omega : 1 ≤ 2), unif_dual_eq (by omega : 1 ≤ 1)]
  rw [hd]
  exact (sumCommIso ((unif 1 1).sum (unif 1 2)) (unif 0 1)).trans <|
    (iso_sum (Iso.refl (unif 0 1)) (sumCommIso (unif 1 1) (unif 1 2))).trans
      excludedMinorElemIsoAssoc.symm

/-- `excludedMinorElem` is self-dual up to isomorphism. -/
theorem excludedMinorElem_dual_isIso : excludedMinorElem✶.IsIso excludedMinorElem :=
  ⟨excludedMinorElemDualIso⟩

/-- Having `excludedMinorElem` as an isomorphic minor is invariant under Whitney duality. -/
theorem hasIsoMinor_excludedMinorElem_dual_iff :
    M✶.HasIsoMinor excludedMinorElem ↔ M.HasIsoMinor excludedMinorElem := by
  rw [← excludedMinorElemDualIso.hasIsoMinor_iff_right, hasIsoMinor_dual_iff]

/-- The matroid `excludedMinorElem` ($U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$) is not an elementary
split matroid. -/
theorem not_isElementarySplit_excludedMinorElem : ¬ IsElementarySplit excludedMinorElem := by
  intro hM
  obtain ⟨q, H, rH, hnr, hEq⟩ := hM.exists_nonRedundantSplitRep
  rw [isNonRedundantSplitRep_iff, hypergraphSplitH1_iff, hypergraphSplitH2_iff,
    hypergraphSplitH3_iff, hypergraphSplitH4_iff, excludedMinorElem_ground,
    excludedMinorElem_rank] at hnr
  obtain ⟨⟨_, _, hH_inter⟩, _, h3, _⟩ := hnr
  have hind_iff (X : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) :
      excludedMinorElem.Indep X ↔ X.ncard ≤ 2 ∧ ∀ i, (X ∩ H i).ncard ≤ rH i := by
    conv_lhs => rw [hEq]
    simp only [elementarySplitOfHypergraph_indep_iff, excludedMinorElem_ground,
      excludedMinorElem_rank, subset_univ, true_and]
  let e₀ : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 := Sum.inl (Sum.inl 0)
  let e₁ : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 := Sum.inl (Sum.inr 0)
  let e₂ : (Fin 1 ⊕ Fin 2) ⊕ Fin 1 := Sum.inl (Sum.inr 1)
  have he₀_dep : ¬ excludedMinorElem.Indep {e₀} := by
    rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, unif_indep_iff]
    rintro ⟨⟨h0, _⟩, _⟩
    have hpre : Sum.inl ⁻¹' (Sum.inl ⁻¹' ({e₀} : Set _)) = {0} := by ext x; fin_cases x; simp [e₀]
    rw [hpre, encard_singleton] at h0; exact absurd h0 (by decide)
  obtain ⟨i₀, hrH0⟩ : ∃ i : Fin q, rH i = 0 := by
    have hnot : ¬ ∀ i, ({e₀} ∩ H i).ncard ≤ rH i := fun hall ↦
      he₀_dep ((hind_iff {e₀}).mpr ⟨by rw [ncard_singleton]; omega, hall⟩)
    push Not at hnot; obtain ⟨i, hi⟩ := hnot
    have hle1 : ({e₀} ∩ H i).ncard ≤ 1 :=
      (ncard_le_ncard inter_subset_left (finite_singleton e₀)).trans_eq (ncard_singleton e₀)
    exact ⟨i, by omega⟩
  have huniq : ∀ j : Fin q, j = i₀ := fun j ↦ by
    by_contra hji; have := hH_inter i₀ j (Ne.symm hji); have := h3 j; omega
  have he_singleton_ind (b : Fin 2) : excludedMinorElem.Indep {Sum.inl (Sum.inr b)} := by
    rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, unif_indep_iff, unif_indep_iff,
      unif_indep_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [show Sum.inl ⁻¹' (Sum.inl ⁻¹' ({Sum.inl (Sum.inr b)} : Set _)) = ∅ by ext x; simp]; simp
    · rw [show Sum.inr ⁻¹' (Sum.inl ⁻¹' ({Sum.inl (Sum.inr b)} : Set _)) = {b} by
        ext x; simp [eq_comm]]; simp
    · rw [show Sum.inr ⁻¹' ({Sum.inl (Sum.inr b)} : Set _) = ∅ by ext x; simp]; simp
  have he_not_Hi₀ (b : Fin 2) : Sum.inl (Sum.inr b) ∉ H i₀ := fun hmem ↦ by
    have hle := ((hind_iff _).mp (he_singleton_ind b)).2 i₀
    rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr hmem), ncard_singleton, hrH0] at hle
    omega
  have h12_ind : excludedMinorElem.Indep {e₁, e₂} := by
    rw [hind_iff]
    refine ⟨(ncard_pair (by decide : e₁ ≠ e₂)).le, fun j ↦ ?_⟩
    rw [huniq j, show ({e₁, e₂} ∩ H i₀ : Set _) = ∅ by
      ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro (rfl | rfl); exacts [he_not_Hi₀ 0, he_not_Hi₀ 1], ncard_empty]
    exact Nat.zero_le _
  rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, unif_indep_iff,
    unif_indep_iff] at h12_ind
  have hpre12 : Sum.inr ⁻¹' (Sum.inl ⁻¹' ({e₁, e₂} : Set _)) = (univ : Set (Fin 2)) := by
    ext x; fin_cases x <;> simp [e₁, e₂]
  have hbad := h12_ind.1.2
  rw [hpre12, show (univ : Set (Fin 2)).encard = 2 by
    rw [← (Set.toFinite _).cast_ncard_eq, ncard_univ, Nat.card_eq_fintype_card]; rfl] at hbad
  exact absurd hbad (by decide)

/-- The class of elementary split matroids is closed under isomorphic minors across arbitrary
types. -/
theorem IsElementarySplit.of_hasIsoMinor (hM : IsElementarySplit M) (hMN : M.HasIsoMinor N) :
    IsElementarySplit N := by
  obtain ⟨M', hM', ⟨e⟩⟩ := hasIsoMinor_iff.mp hMN
  exact (hM.isMinor hM').iso e

/-- Necessity `(i) → (ii)`: no elementary split matroid contains `excludedMinorElem`
($U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$) as an isomorphic minor. -/
theorem IsElementarySplit.not_hasIsoMinor_excludedMinorElem (hM : IsElementarySplit M) :
    ¬ M.HasIsoMinor excludedMinorElem := fun hmin ↦
  not_isElementarySplit_excludedMinorElem (hM.of_hasIsoMinor hmin)

end ForbiddenMinor

/-! ### 2. Implication `(ii) → (iii)`: Clutter Property and Loop/Coloop Decomposition -/

section MinorFreeStructure

variable {α : Type*} {M : Matroid α}

private lemma isColoop_of_dual_isLoop {N : Matroid α} {e : α} (h : N✶.IsLoop e) : N.IsColoop e := by
  refine (singleton_isSeparator_iff.mp
    (dual_isSeparator_iff.mp h.isSeparator_singleton)).resolve_left fun hl ↦ h.dep.not_indep ?_
  obtain ⟨B, hB⟩ := N.exists_isBase
  have heB : e ∉ B := fun hm ↦ hl.dep.not_indep (hB.indep.subset (singleton_subset_iff.mpr hm))
  have hBd : N✶.IsBase (N.E \ B) :=
    (dual_isBase_iff sdiff_subset).mpr (by rwa [sdiff_sdiff_cancel_left hB.subset_ground])
  exact hBd.indep.subset (singleton_subset_iff.mpr ⟨by simpa using h.mem_ground, heB⟩)

private lemma restrict_contract_isMinor {R C : Set α} (hRE : R ⊆ M.E) (hCR : C ⊆ R) :
    (M ↾ R) ／ C ≤m M := by
  have hrest : M ↾ R = M ＼ (M.E \ R) := by rw [delete_eq_restrict, sdiff_sdiff_cancel_left hRE]
  rw [hrest, ← contract_delete_comm M (disjoint_sdiff_right.mono_left hCR)]
  exact contract_delete_isMinor M C (M.E \ R)

/-- Clutter lemma (`(ii) → (iii)`, first half): if a matroid `M` has no
`excludedMinorElem`-minor, then its proper cyclic flats form an antichain under inclusion. -/
theorem isAntichain_isProperCyclicFlat_of_not_hasIsoMinor_excludedMinorElem
    (h : ¬ M.HasIsoMinor excludedMinorElem) :
    IsAntichain (· ⊆ ·) {Z | IsProperCyclicFlat M Z} := by
  intro X hX Y hY hne hsub
  apply h
  have hXY : X ⊂ Y := ssubset_of_subset_of_ne hsub hne
  obtain ⟨x, hxX⟩ := nonempty_iff_ne_empty.mpr hX.ne_empty
  obtain ⟨z, hz⟩ : (M.E \ Y).Nonempty :=
    sdiff_nonempty.mpr fun hEY ↦ hY.ne_ground (Subset.antisymm hY.subset_ground hEY)
  have hins_sub : insert z Y ⊆ M.E := insert_subset hz.1 hY.subset_ground
  have hXx_sub : X \ {x} ⊆ insert z Y := sdiff_subset.trans (hsub.trans (subset_insert z Y))
  set M' : Matroid α := (M ↾ insert z Y) ／ (X \ {x})
  have hM'_minor : M' ≤m M := restrict_contract_isMinor hins_sub hXx_sub
  have hx_loop : M'.IsLoop x := by
    have hrest : M ↾ insert z Y = M ＼ (M.E \ insert z Y) := by
      rw [delete_eq_restrict, sdiff_sdiff_cancel_left hins_sub]
    have hM'_eq : M' = (M ／ (X \ {x})) ＼ (M.E \ insert z Y) := by
      rw [show M' = (M ↾ insert z Y) ／ (X \ {x}) from rfl, hrest,
        ← contract_delete_comm M (disjoint_sdiff_right.mono_left hXx_sub)]
    rw [hM'_eq, delete_isLoop_iff]
    exact ⟨isCyclic_isLoop_contract_sdiff_singleton hX.isCyclic hxX,
      fun hmem ↦ hmem.2 (mem_insert_of_mem z (hsub hxX))⟩
  have hx_sep : M'.IsSeparator {x} := hx_loop.isSeparator_singleton
  have hx_u01 : (M' ↾ {x}).HasIsoMinor (unif 0 1) := by
    refine hasIsoMinor_unif_zero_one_of_isLoop (e := x) ?_
    rw [← singleton_dep, dep_iff, restrict_ground_eq, restrict_indep_iff,
      and_iff_left Subset.rfl, and_iff_left Subset.rfl]
    exact hx_loop.dep.not_indep
  set M'' : Matroid α := (M ↾ insert z Y) ／ X
  have hM'_del_eq : M' ＼ {x} = M'' := by
    have hX_eq : X \ {x} ∪ {x} = X := Subset.antisymm
      (union_subset sdiff_subset (singleton_subset_iff.mpr hxX))
      fun y hy ↦ by by_cases hyx : y = x <;> simp [hy, hyx]
    rw [hx_sep.delete_eq_contract, show M' ／ {x} = ((M ↾ insert z Y) ／ (X \ {x})) ／ {x} from rfl,
      contract_contract, hX_eq]
  have hz_coloop : M''.IsColoop z := by
    refine isColoop_of_dual_isLoop ?_
    rw [show M'' = (M ↾ insert z Y) ／ X from rfl, dual_contract, delete_isLoop_iff]
    exact ⟨(isFlat_isColoop_restrict_insert hY.isFlat hz).dual_isLoop, fun hzX ↦ hz.2 (hsub hzX)⟩
  have hz_sep_compl : M''.IsSeparator (M''.E \ {z}) := hz_coloop.isSeparator_singleton.compl
  have hz_u11 : (M'' ＼ (M''.E \ {z})).HasIsoMinor (unif 1 1) := by
    have hz_sub : ({z} : Set α) ⊆ M''.E := singleton_subset_iff.mpr hz_coloop.mem_ground
    rw [delete_eq_restrict, sdiff_sdiff_cancel_left hz_sub]
    refine hasIsoMinor_unif_one_one_of_isColoop (e := z)
      ((isColoop_iff_forall_notMem_isCircuit (mem_singleton z)).mpr fun C hC hzC ↦ ?_)
    exact hz_coloop.notMem_isCircuit ((restrict_isCircuit_iff hz_sub).mp hC).1 hzC
  have hM''_rest_eq : M'' ↾ (M''.E \ {z}) = (M ↾ Y) ／ X := by
    have hdisj : Disjoint X {z} := disjoint_singleton_right.mpr fun hzX ↦ hz.2 (hsub hzX)
    rw [← delete_eq_restrict, show M'' ＼ {z} = ((M ↾ insert z Y) ／ X) ＼ {z} from rfl,
      contract_delete_comm (M ↾ insert z Y) hdisj]
    congr 1
    rw [delete_eq_restrict, restrict_ground_eq, restrict_restrict_eq _ sdiff_subset]
    congr 1; ext w; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hw, hwz⟩ ↦ hw.resolve_left hwz, fun hwY ↦ ⟨Or.inr hwY, fun h ↦ hz.2 (h ▸ hwY)⟩⟩
  obtain ⟨_, _, _⟩ := restrict_contract_loopless_coloopless_of_ssubset hX.isFlat hY.isCyclic hXY
  have hy_u12 : (M'' ↾ (M''.E \ {z})).HasIsoMinor (unif 1 2) := by
    rw [hM''_rest_eq]; exact hasIsoMinor_unif_one_two_of_loopless_coloopless _
  exact hM'_minor.hasIsoMinor.trans <| excludedMinorElemIsoAssoc.hasIsoMinor_iff_right.mpr
    (isSeparator_hasIsoMinor_sum hx_sep hx_u01
      (hM'_del_eq.symm ▸ isSeparator_hasIsoMinor_sum hz_sep_compl hy_u12 hz_u11))

private lemma restrict_loopless_of_loopless [M.Loopless] {R : Set α} (hR : R ⊆ M.E) :
    (M ↾ R).Loopless := by
  rw [loopless_iff_forall_not_isLoop]; intro e heR hl; rw [restrict_ground_eq] at heR
  have hdep : ¬ M.Indep {e} := fun hi ↦
    hl.dep.not_indep (restrict_indep_iff.mpr ⟨hi, singleton_subset_iff.mpr heR⟩)
  exact (loopless_iff_forall_not_isLoop.mp ‹M.Loopless›) e (hR heR)
    (singleton_dep.mp ⟨hdep, singleton_subset_iff.mpr (hR heR)⟩)

private lemma isSeparator_restrict_loopless_coloopless [M.Loopless] [M✶.Loopless]
    {X : Set α} (hX : M.IsSeparator X) : (M ↾ X).Loopless ∧ (M ↾ X)✶.Loopless :=
  ⟨restrict_loopless_of_loopless hX.subset_ground,
    hX.restrict_dual_eq.symm ▸ restrict_loopless_of_loopless (M := M✶)
      (by simpa only [dual_ground] using hX.subset_ground)⟩

private lemma exists_separator_rank_zero_of_not_loopless [M.Finite]
    (hno : ¬ M.HasIsoMinor excludedMinorElem) (hnl : ¬ M.Loopless) :
    ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧ (M ↾ (M.E \ X)).rank = 0 := by
  set L : Set α := {e ∈ M.E | M.IsLoop e}
  set K : Set α := {e ∈ M.E | M.IsColoop e}
  have hL_sep : M.IsSeparator L := by
    rw [show L = ⋃₀ {S | ∃ e ∈ L, S = {e}} by ext x; simp]
    exact IsSeparator.sUnion fun S ⟨_, heL, hS⟩ ↦ hS ▸ heL.2.isSeparator_singleton
  have hK_sep : M.IsSeparator K := by
    rw [show K = ⋃₀ {S | ∃ e ∈ K, S = {e}} by ext x; simp]
    exact IsSeparator.sUnion fun S ⟨_, heK, hS⟩ ↦ hS ▸ heK.2.isSeparator_singleton
  have hLK_disj : Disjoint L K := disjoint_left.mpr fun e heL heK ↦
    heK.2.notMem_isCircuit (singleton_isCircuit.mpr heL.2) (mem_singleton e)
  have hL_rk0 : (M ↾ L).rank = 0 := by
    obtain ⟨B, hB⟩ := (M ↾ L).exists_isBase
    have hB_emp : B = ∅ := eq_empty_iff_forall_notMem.mpr fun e heB ↦ by
      have heL : e ∈ L := (restrict_ground_eq (M := M) (R := L)) ▸ hB.subset_ground heB
      exact heL.2.dep.not_indep
        (restrict_indep_iff.mp (hB.indep.subset (singleton_subset_iff.mpr heB))).1
    rw [← hB.ncard_eq_rank, hB_emp, ncard_empty]
  obtain ⟨e₀, he₀L⟩ : L.Nonempty := by
    rw [loopless_iff_forall_not_isLoop] at hnl; push Not at hnl
    obtain ⟨e, heE, heL⟩ := hnl; exact ⟨e, heE, heL⟩
  have hL_u01 : (M ↾ L).HasIsoMinor (unif 0 1) := by
    refine hasIsoMinor_unif_zero_one_of_isLoop (e := e₀) ?_
    rw [← singleton_dep, dep_iff, restrict_ground_eq, restrict_indep_iff,
      and_iff_left (singleton_subset_iff.mpr he₀L), and_iff_left (singleton_subset_iff.mpr he₀L)]
    exact he₀L.2.dep.not_indep
  have hno_delL : ¬ (M ＼ L).HasIsoMinor ((unif 1 2).sum (unif 1 1)) := fun hmin ↦
    hno (excludedMinorElemIsoAssoc.hasIsoMinor_iff_right.mpr
      (isSeparator_hasIsoMinor_sum hL_sep hL_u01 hmin))
  set S' : Set α := M.E \ (L ∪ K)
  have hS'_sep : M.IsSeparator S' := (hL_sep.union hK_sep).compl
  set M' : Matroid α := M ↾ S'
  have : M'.Finite := ⟨M.ground_finite.subset sdiff_subset⟩
  have : M'.Loopless := by
    rw [loopless_iff_forall_not_isLoop]; intro e heS' hl; rw [restrict_ground_eq] at heS'
    have hdep : ¬ M.Indep {e} := fun hi ↦
      hl.dep.not_indep (restrict_indep_iff.mpr ⟨hi, singleton_subset_iff.mpr heS'⟩)
    exact heS'.2 (Or.inl ⟨heS'.1, singleton_dep.mp ⟨hdep, singleton_subset_iff.mpr heS'.1⟩⟩)
  have : M'✶.Loopless := by
    rw [show M' = M ↾ S' from rfl, hS'_sep.restrict_dual_eq, loopless_iff_forall_not_isLoop]
    intro e heS' hl; rw [restrict_ground_eq] at heS'
    have hdep : ¬ M✶.Indep {e} := fun hi ↦
      hl.dep.not_indep (restrict_indep_iff.mpr ⟨hi, singleton_subset_iff.mpr heS'⟩)
    exact heS'.2 (Or.inr ⟨heS'.1, isColoop_of_dual_isLoop
      (singleton_dep.mp ⟨hdep, singleton_subset_iff.mpr (by simpa using heS'.1)⟩)⟩)
  rcases S'.eq_empty_or_nonempty with hS'_emp | hS'_ne
  · refine ⟨K, hK_sep, ?_, ?_⟩
    · have hK_free : M ↾ K = freeOn K := ext_indep rfl fun I hIK ↦ by
        rw [restrict_ground_eq] at hIK
        rw [restrict_indep_iff, freeOn_indep_iff, and_iff_left hIK, iff_true_intro hIK, iff_true]
        by_contra hnot
        obtain ⟨C, hCI, hC⟩ :=
          ((not_indep_iff (hIK.trans hK_sep.subset_ground)).mp hnot).exists_isCircuit_subset
        obtain ⟨c, hcC⟩ := hC.nonempty
        exact (hIK (hCI hcC)).2.notMem_isCircuit hC hcC
      have : (M ↾ K).Finite := ⟨M.ground_finite.subset hK_sep.subset_ground⟩
      refine isUniform_of_rank_eq_ncard ?_
      rw [restrict_ground_eq, hK_free]
      exact ((freeOn_indep_iff.mpr Subset.rfl).isBase_of_forall_insert
        fun _ hx ↦ False.elim (hx.2 hx.1)).ncard_eq_rank.symm
    · have hsub_LK : M.E ⊆ L ∪ K := fun x hxE ↦
        by_contra fun hnot ↦ notMem_empty x (hS'_emp ▸ ⟨hxE, hnot⟩)
      rwa [show M.E \ K = L from Set.ext fun x ↦
        ⟨fun ⟨hxE, hxK⟩ ↦ (hsub_LK hxE).resolve_right hxK,
          fun hxL ↦ ⟨hxL.1, hLK_disj.notMem_of_mem_left hxL⟩⟩]
  · have : M'.Nonempty := ⟨by rwa [restrict_ground_eq]⟩
    have hM'_u12 : M'.HasIsoMinor (unif 1 2) := hasIsoMinor_unif_one_two_of_loopless_coloopless M'
    have hK_emp : K = ∅ := by_contra fun hKne ↦ by
      obtain ⟨k₀, hk₀K⟩ := nonempty_iff_ne_empty.mpr hKne
      apply hno_delL
      have hS'_sub : S' ⊆ M.E \ L := fun x hx ↦ ⟨hx.1, fun hxL ↦ hx.2 (Or.inl hxL)⟩
      have hsep_delL : (M ＼ L).IsSeparator S' := by
        rw [delete_eq_restrict]
        simpa only [inter_eq_self_of_subset_left hS'_sub] using
          hS'_sep.restrict (sdiff_subset : M.E \ L ⊆ M.E)
      have hrest1 : (M ＼ L) ↾ S' = M' := by rw [delete_eq_restrict, restrict_restrict_eq _ hS'_sub]
      have hrest2 : (M ＼ L) ＼ S' = M ↾ K := by
        rw [delete_delete, delete_eq_restrict]; congr 1; ext x; simp only [S', mem_sdiff, mem_union]
        exact ⟨fun ⟨hxE, hnot⟩ ↦ by_contra fun hxK ↦
            (em (x ∈ L)).elim (fun hxL ↦ hnot (Or.inl hxL))
              (fun hxL ↦ hnot (Or.inr ⟨hxE, fun h ↦ h.elim hxL hxK⟩)),
          fun hxK ↦ ⟨hxK.1, fun h ↦ h.elim (hLK_disj.notMem_of_mem_right hxK)
            (fun hxS ↦ hxS.2 (Or.inr hxK))⟩⟩
      have hk₀_col : (M ↾ K).IsColoop k₀ :=
        (isColoop_iff_forall_notMem_isCircuit hk₀K).mpr fun C hC hk₀C ↦
          hk₀K.2.notMem_isCircuit ((restrict_isCircuit_iff hK_sep.subset_ground).mp hC).1 hk₀C
      exact isSeparator_hasIsoMinor_sum hsep_delL (hrest1 ▸ hM'_u12)
        (hrest2 ▸ hasIsoMinor_unif_one_one_of_isColoop hk₀_col)
    have hS'_eq : S' = M.E \ L := by simp [S', hK_emp]
    have hM'_eq_delL : M' = M ＼ L := by rw [delete_eq_restrict, ← hS'_eq]
    have hM'_conn : M'.Connected := by_contra fun hnc ↦ by
      rw [connected_iff] at hnc; push Not at hnc; obtain ⟨A, hAsep, hAne, hAneE⟩ := hnc
      apply hno_delL; rw [← hM'_eq_delL]
      obtain ⟨_, _⟩ := isSeparator_restrict_loopless_coloopless hAsep
      obtain ⟨_, _⟩ := isSeparator_restrict_loopless_coloopless hAsep.compl
      have : (M' ↾ A).Nonempty := ⟨by rwa [restrict_ground_eq]⟩
      have hB_ne : (M'.E \ A).Nonempty :=
        sdiff_nonempty.mpr fun hsub ↦ hAneE (Subset.antisymm hAsep.subset_ground hsub)
      have : (M' ↾ (M'.E \ A)).Nonempty := ⟨by rwa [restrict_ground_eq]⟩
      have hB_u12 : (M' ＼ A).HasIsoMinor (unif 1 2) := by
        rw [delete_eq_restrict]; exact hasIsoMinor_unif_one_two_of_loopless_coloopless _
      have hu12_u11 : (unif 1 2).HasIsoMinor (unif 1 1) :=
        (unif_hasIsoMinor_unif_iff (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)).mpr ⟨le_rfl, by omega⟩
      exact isSeparator_hasIsoMinor_sum hAsep (hasIsoMinor_unif_one_two_of_loopless_coloopless _)
        (hB_u12.trans hu12_u11)
    have hM'_unif : IsUniform M' := by_contra fun hnu ↦ hno_delL
      (hM'_eq_delL ▸
        (@connected_hasIsoMinor_wheelTwo_of_not_isUniform _ M' _ hM'_conn hnu).trans
          wheelTwo_hasIsoMinor_u12_u11)
    exact ⟨S', hS'_sep, hM'_unif, by
      rw [hS'_eq, sdiff_sdiff_cancel_left hL_sep.subset_ground]; exact hL_rk0⟩

/-- Loop/coloop decomposition (`(ii) → (iii)`, second half): if a finite matroid `M` has no
`excludedMinorElem`-minor and is not both loopless and coloopless, then `M` has a separator `X`
such that `M ↾ X` is uniform and `M ↾ (M.E \ X)` has rank `0` or equals `freeOn (M.E \ X)`. -/
theorem exists_separator_isUniform_of_not_loopless_coloopless [M.Finite]
    (hno : ¬ M.HasIsoMinor excludedMinorElem) (hnl : ¬ (M.Loopless ∧ M✶.Loopless)) :
    ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧
      ((M ↾ (M.E \ X)).rank = 0 ∨ M ↾ (M.E \ X) = freeOn (M.E \ X)) := by
  by_cases hM_ll : M.Loopless
  · obtain ⟨X, hX_d, hU_d, hr0_d⟩ := exists_separator_rank_zero_of_not_loopless
      (hasIsoMinor_excludedMinorElem_dual_iff.not.mpr hno) (fun hd ↦ hnl ⟨hM_ll, hd⟩)
    have hX : M.IsSeparator X := dual_isSeparator_iff.mp hX_d
    have : (M ↾ X).Finite := ⟨M.ground_finite.subset hX.subset_ground⟩
    have hU : IsUniform (M ↾ X) := by
      have hUd2 := (hX.restrict_dual_eq.symm ▸ hU_d).dual; rwa [dual_dual] at hUd2
    refine ⟨X, hX, hU, Or.inr ?_⟩
    set R := M.E \ X
    have : (M ↾ R).Finite := ⟨M.ground_finite.sdiff⟩
    have hMR_drk : (M ↾ R)✶.rank = 0 := by
      rw [hX.compl.restrict_dual_eq]; simpa only [dual_ground, R] using hr0_d
    have hMR_rk : (M ↾ R).rank = R.ncard := by
      have hsum := (M ↾ R).rank_add_dual_rank; rwa [hMR_drk, restrict_ground_eq, add_zero] at hsum
    have hMR_unif : IsUniform (M ↾ R) := isUniform_of_rank_eq_ncard (by rwa [restrict_ground_eq])
    rw [(isUniform_def (M ↾ R)).mp hMR_unif, restrict_ground_eq, hMR_rk]
    refine ext_indep rfl fun I hIR ↦ ?_
    rw [unifOn_ground] at hIR
    rw [unifOn_indep_iff, freeOn_indep_iff, and_iff_right hIR, iff_true_intro hIR, iff_true,
      ← (M.ground_finite.sdiff.subset hIR).cast_ncard_eq, Nat.cast_le]
    exact ncard_le_ncard hIR M.ground_finite.sdiff
  · obtain ⟨X, hX, hU, hr0⟩ := exists_separator_rank_zero_of_not_loopless hno hM_ll
    exact ⟨X, hX, hU, Or.inl hr0⟩

/-- Complete `(ii) → (iii)` implication of the excluded-minor characterization: every finite
`excludedMinorElem`-minor-free matroid is either loopless and coloopless with its proper cyclic
flats forming an antichain, or decomposes along a separator into a uniform matroid and a rank-`0`
or free matroid. -/
theorem loopless_clutter_or_separator_of_not_hasIsoMinor_excludedMinorElem [M.Finite]
    (h : ¬ M.HasIsoMinor excludedMinorElem) :
    (M.Loopless ∧ M✶.Loopless ∧ IsAntichain (· ⊆ ·) {Z | IsProperCyclicFlat M Z}) ∨
      ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧
        ((M ↾ (M.E \ X)).rank = 0 ∨ M ↾ (M.E \ X) = freeOn (M.E \ X)) := by
  by_cases hlc : M.Loopless ∧ M✶.Loopless
  · exact Or.inl ⟨hlc.1, hlc.2,
      isAntichain_isProperCyclicFlat_of_not_hasIsoMinor_excludedMinorElem h⟩
  · exact Or.inr (exists_separator_isUniform_of_not_loopless_coloopless h hlc)

end MinorFreeStructure

/-! ### 3. Disconnected `(iii) → (iv)`, Uniform Sums `(iv) → (i)`, and `(i) ↔ (ii)` -/

section DisconnectedAndUniformSum

variable {α β : Type*} {M : Matroid α}

private lemma cyclicFlat_inf_sup_of_incomparable [M.Finite] [M.Loopless]
    (hcl : IsAntichain (· ⊆ ·) {W | IsProperCyclicFlat M W}) {A B : Set α}
    (hA : IsProperCyclicFlat M A) (hB : IsProperCyclicFlat M B) (hne : A ≠ B) :
    M.rank + (A ∩ B).ncard ≤ M.rk A + M.rk B := by
  let A' : M.CyclicFlat := ⟨A, hA.isCyclicFlat⟩
  let B' : M.CyclicFlat := ⟨B, hB.isCyclicFlat⟩
  have hinf_emp : ((A' ⊓ B' : M.CyclicFlat) : Set α) = ∅ := by_contra fun hL_ne0 ↦ by
    set L : Set α := ((A' ⊓ B' : M.CyclicFlat) : Set α)
    have hLA : L ⊆ A := show (A' ⊓ B' : M.CyclicFlat) ≤ A' from inf_le_left
    have hLB : L ⊆ B := show (A' ⊓ B' : M.CyclicFlat) ≤ B' from inf_le_right
    have hL_neE : L ≠ M.E := fun hEq ↦ hA.ne_ground (Subset.antisymm hA.subset_ground (hEq ▸ hLA))
    have hL_prop : IsProperCyclicFlat M L := isProperCyclicFlat_iff_ne_empty_ne_ground.mpr
      ⟨(A' ⊓ B' : M.CyclicFlat).isCyclicFlat, hL_ne0, hL_neE⟩
    have hLA_eq : L = A := by_contra fun hLA_ne ↦ hcl hL_prop hA hLA_ne hLA
    exact hcl hA hB hne (hLA_eq ▸ hLB)
  have hsup_gr : ((A' ⊔ B' : M.CyclicFlat) : Set α) = M.E := by_contra fun hU_neE ↦ by
    set U : Set α := ((A' ⊔ B' : M.CyclicFlat) : Set α)
    have hAU : A ⊆ U := show A' ≤ (A' ⊔ B' : M.CyclicFlat) from le_sup_left
    have hBU : B ⊆ U := show B' ≤ (A' ⊔ B' : M.CyclicFlat) from le_sup_right
    have hU_ne0 : U ≠ ∅ := fun hEq ↦ hA.ne_empty (eq_empty_of_subset hAU hEq)
    have hU_prop : IsProperCyclicFlat M U := isProperCyclicFlat_iff_ne_empty_ne_ground.mpr
      ⟨(A' ⊔ B' : M.CyclicFlat).isCyclicFlat, hU_ne0, hU_neE⟩
    have hAU_eq : A = U := by_contra fun hAU_ne ↦ hcl hA hU_prop hAU_ne hAU
    exact hcl hB hA hne.symm (hAU_eq.symm ▸ hBU)
  have hsub := cyclicFlat_rk_sup_add_rk_inf_add_ncard_le A' B'
  rwa [hsup_gr, hinf_emp, rk_ground, rk_empty, add_zero, sdiff_empty] at hsub

/-- In a finite loopless coloopless matroid whose proper cyclic flats form an antichain, if `X` is
a nonempty proper separator, then `X` and `M.E \ X` are the only proper cyclic flats of `M`. -/
theorem isProperCyclicFlat_eq_or_compl_of_isSeparator_clutter (M : Matroid α) [M.Finite]
    [M.Loopless] [M✶.Loopless] {X Z : Set α} (hX : M.IsSeparator X) (hXne : X.Nonempty)
    (hXneE : X ≠ M.E) (hcl : IsAntichain (· ⊆ ·) {W | IsProperCyclicFlat M W})
    (hZ : IsProperCyclicFlat M Z) : Z = X ∨ Z = M.E \ X := by
  by_contra hnot; push Not at hnot; obtain ⟨hZX, hZc⟩ := hnot
  set Y := M.E \ X
  have hY : M.IsSeparator Y := hX.compl
  have hYne : Y.Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hXneE (Subset.antisymm hX.subset_ground hsub)
  have hYneE : Y ≠ M.E := fun hEq ↦ by
    obtain ⟨x, hxX⟩ := hXne; exact (hEq.symm ▸ hX.subset_ground hxX : x ∈ Y).2 hxX
  have h1 := cyclicFlat_inf_sup_of_incomparable hcl hZ
    (isSeparator_isProperCyclicFlat_of_loopless_coloopless M hX hXne hXneE) hZX
  have h2 := cyclicFlat_inf_sup_of_incomparable hcl hZ
    (isSeparator_isProperCyclicFlat_of_loopless_coloopless M hY hYne hYneE) hZc
  have hrk_sum : M.rk X + M.rk Y = M.rank := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hX).2
  have hZ_part : (Z ∩ X).ncard + (Z ∩ Y).ncard = Z.ncard := by
    rw [show Z ∩ Y = Z \ X from Set.ext fun e ↦
      ⟨fun ⟨heZ, _, heX⟩ ↦ ⟨heZ, heX⟩, fun ⟨heZ, heX⟩ ↦ ⟨heZ, hZ.subset_ground heZ, heX⟩⟩]
    exact ncard_inter_add_ncard_sdiff_eq_ncard Z X (M.set_finite Z hZ.subset_ground)
  have hZ_lt_card :=
    isCyclic_rk_lt_ncard_of_nonempty hZ.isCyclic (nonempty_iff_ne_empty.mpr hZ.ne_empty)
  have hZ_lt_rank : M.rk Z < M.rank := by
    rw [← rk_ground]
    exact isCyclicFlat_rk_lt_of_ssubset hZ.isCyclicFlat
      (isSeparator_isCyclicFlat_of_loopless_coloopless M M.ground_isSeparator)
      (ssubset_of_subset_of_ne hZ.subset_ground hZ.ne_ground)
  omega

private lemma isSeparator_isProperCyclicFlat_of_restrict [M.Finite] [M.Loopless] {X W : Set α}
    (hX : M.IsSeparator X) (hW : IsProperCyclicFlat (M ↾ X) W) : IsProperCyclicFlat M W := by
  have hWX : W ⊆ X := by simpa only [restrict_ground_eq] using hW.subset_ground
  have hW_neX : W ≠ X := by simpa only [restrict_ground_eq] using hW.ne_ground
  have hW_neE : W ≠ M.E := fun hEq ↦ hW_neX (Subset.antisymm hWX (hEq ▸ hX.subset_ground))
  have hW_flat : M.IsFlat W := by
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun e hecl ↦ by_contra fun heW ↦ ?_)
      (M.subset_closure W (hWX.trans hX.subset_ground))
    obtain ⟨C, hCss, hC, heC⟩ := exists_isCircuit_of_mem_closure hecl heW
    rcases hX.subset_or_disjoint_of_isCircuit hC with hCX | hdisj
    · have hC_r : (M ↾ X).IsCircuit C := (restrict_isCircuit_iff hX.subset_ground).mpr ⟨hC, hCX⟩
      exact heW (hW.isFlat.closure ▸ (M ↾ X).closure_mono (sdiff_singleton_subset_iff.mpr hCss)
        (hC_r.mem_closure_sdiff_singleton_of_mem heC))
    · have hC_eq : C = {e} := Subset.antisymm
        (fun x hxC ↦ (hCss hxC).elim id fun hxW ↦
          False.elim (hdisj.notMem_of_mem_left hxC (hWX hxW)))
        (singleton_subset_iff.mpr heC)
      exact (loopless_iff_forall_not_isLoop.mp ‹M.Loopless›) e (hC.subset_ground heC)
        (singleton_isCircuit.mp (hC_eq ▸ hC))
  have hW_cyc : M.IsCyclic W := by
    rw [isCyclic_iff_subset_cyclicCore]
    refine ⟨hWX.trans hX.subset_ground, fun e heW ↦ ?_⟩
    obtain ⟨C, hC_r, hCW, heC⟩ := mem_cyclicCore_iff.mp (hW.isCyclic.cyclicCore_eq.symm ▸ heW)
    exact mem_cyclicCore_iff.mpr
      ⟨C, ((restrict_isCircuit_iff hX.subset_ground).mp hC_r).1, hCW, heC⟩
  exact isProperCyclicFlat_iff_ne_empty_ne_ground.mpr ⟨⟨hW_flat, hW_cyc⟩, hW.ne_empty, hW_neE⟩

/-- Disconnected `(iii) → (iv)`: if a finite loopless and coloopless disconnected matroid `M` has
proper cyclic flats forming an antichain, then `M` decomposes along a separator into two uniform
matroids. -/
theorem exists_separator_isUniform_of_not_connected_clutter (M : Matroid α) [M.Finite]
    [M.Loopless] [M✶.Loopless] (hconn : ¬ M.Connected)
    (hcl : IsAntichain (· ⊆ ·) {Z | IsProperCyclicFlat M Z}) :
    ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧ IsUniform (M ↾ (M.E \ X)) := by
  rw [connected_iff] at hconn; push Not at hconn; obtain ⟨X, hX, hXne, hXneE⟩ := hconn
  have hunif_sep {S : Set α} (hS : M.IsSeparator S) (hSne : S.Nonempty) (hSneE : S ≠ M.E) :
      IsUniform (M ↾ S) := by
    have : (M ↾ S).Finite := ⟨M.ground_finite.subset hS.subset_ground⟩
    have : (M ↾ S).Loopless := restrict_loopless_of_loopless hS.subset_ground
    rw [isUniform_def]
    refine eq_unifOn_of_no_isProperCyclicFlat fun W hW ↦ ?_
    rcases isProperCyclicFlat_eq_or_compl_of_isSeparator_clutter M hS hSne hSneE hcl
      (isSeparator_isProperCyclicFlat_of_restrict hS hW) with rfl | rfl
    · exact hW.ne_ground restrict_ground_eq.symm
    · obtain ⟨w, hwW⟩ := nonempty_iff_ne_empty.mpr hW.ne_empty
      exact hwW.2 (by simpa only [restrict_ground_eq] using hW.subset_ground hwW)
  set Y := M.E \ X
  have hYne : Y.Nonempty :=
    sdiff_nonempty.mpr fun hsub ↦ hXneE (Subset.antisymm hX.subset_ground hsub)
  have hYneE : Y ≠ M.E := fun hEq ↦ by
    obtain ⟨x, hxX⟩ := hXne; exact (hEq.symm ▸ hX.subset_ground hxX : x ∈ Y).2 hxX
  exact ⟨X, hX, hunif_sep hX hXne hXneE, hunif_sep hX.compl hYne hYneE⟩

/-- Uniform-separator `(iv) → (i)`: if a finite matroid `M` has a separator `X` such that both
`M ↾ X` and `M ↾ (M.E \ X)` are uniform, then `M` is an elementary split matroid (represented by
the `2`-edge hypergraph `{X, M.E \ X}`). -/
theorem isElementarySplit_of_isSeparator_isUniform [M.Finite] {X : Set α}
    (hX : M.IsSeparator X) (hU₁ : IsUniform (M ↾ X)) (hU₂ : IsUniform (M ↾ (M.E \ X))) :
    IsElementarySplit M := by
  have hS : M.E.Finite := M.ground_finite
  set Y : Set α := M.E \ X
  let H : Fin 2 → Set α := fun i ↦ if i = 0 then X else Y
  let rH : Fin 2 → ℕ := fun i ↦ if i = 0 then M.rk X else M.rk Y
  have hrk_sum : M.rk X + M.rk Y = M.rank := (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hX).2
  have h1 : HypergraphSplitH1 M.E H M.rank rH := by
    rw [hypergraphSplitH1_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [H, Y, hX.subset_ground, sdiff_subset],
      by rw [← rk_ground]; exact rk_le_ncard hS, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · change (X ∩ (M.E \ X)).ncard + M.rank ≤ M.rk X + M.rk Y
      rw [disjoint_sdiff_right.inter_eq, ncard_empty, zero_add, hrk_sum]
    · change ((M.E \ X) ∩ X).ncard + M.rank ≤ M.rk Y + M.rk X
      rw [disjoint_sdiff_left.inter_eq, ncard_empty, zero_add, add_comm, hrk_sum]
    · exact False.elim (hij rfl)
  refine ⟨inferInstance, 2, H, M.rank, rH, h1, ext_indep rfl fun I hIE ↦ ?_⟩
  rw [elementarySplitOfHypergraph_indep_iff, and_iff_right hIE, hX.indep_iff]
  have hIfin : I.Finite := hS.subset hIE
  have hunif_iff {S : Set α} (hU : IsUniform (M ↾ S)) :
      M.Indep (I ∩ S) ↔ (I ∩ S).ncard ≤ M.rk S := by
    have hrest : M.Indep (I ∩ S) ↔ (M ↾ S).Indep (I ∩ S) := by
      rw [restrict_indep_iff, and_iff_left inter_subset_right]
    rw [hrest]; conv_lhs => rw [(isUniform_def (M ↾ S)).mp hU]
    rw [unifOn_indep_iff, restrict_ground_eq, and_iff_right inter_subset_right,
      ← rk_ground, restrict_ground_eq, restrict_rk_eq _ Subset.rfl,
      ← (hIfin.inter_of_left S).cast_ncard_eq, Nat.cast_le]
  have hIY_eq : I \ X = I ∩ Y := Set.ext fun e ↦
    ⟨fun ⟨heI, heX⟩ ↦ ⟨heI, hIE heI, heX⟩, fun ⟨heI, _, heX⟩ ↦ ⟨heI, heX⟩⟩
  rw [hIY_eq, hunif_iff hU₁, hunif_iff hU₂]
  have hpart : (I ∩ X).ncard + (I ∩ Y).ncard = I.ncard := by
    rw [← hIY_eq]; exact ncard_inter_add_ncard_sdiff_eq_ncard I X hIfin
  exact ⟨fun ⟨hIX, hIY⟩ ↦ ⟨by omega, fun i ↦ by fin_cases i <;> simpa [H, rH]⟩,
    fun ⟨_, hall⟩ ↦ ⟨by simpa [H, rH] using hall 0, by simpa [H, rH] using hall 1⟩⟩

private noncomputable def sumRestrictInlIso (M₁ : Matroid α) (M₂ : Matroid β) :
    M₁.Iso ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)) := by
  classical
  let f : M₁.E ≃ ((M₁.sum M₂) ↾ (Sum.inl '' M₁.E)).E :=
    { toFun := fun a ↦ ⟨Sum.inl a.1, by rw [restrict_ground_eq]; exact ⟨a.1, a.2, rfl⟩⟩
      invFun := fun x ↦
        have hx : x.1 ∈ Sum.inl '' M₁.E := by simpa [restrict_ground_eq] using x.2
        ⟨Classical.choose hx, (Classical.choose_spec hx).1⟩
      left_inv := fun a ↦ Subtype.ext (Sum.inl_injective (Classical.choose_spec
        (show Sum.inl a.1 ∈ Sum.inl '' M₁.E from ⟨a.1, a.2, rfl⟩)).2)
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec
        (by simpa [restrict_ground_eq] using x.2 : x.1 ∈ Sum.inl '' M₁.E)).2 }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have hsub : ((↑) '' (f '' I) : Set (α ⊕ β)) ⊆ Sum.inl '' M₁.E := by
    rintro _ ⟨⟨_, hx⟩, _, rfl⟩; simpa [restrict_ground_eq] using hx
  rw [restrict_indep_iff, and_iff_left hsub, sum_indep_iff]
  have hpre1 : Sum.inl ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ((↑) '' I : Set α) := Set.ext fun a ↦
    ⟨fun ⟨_, ⟨⟨a', ha'⟩, ha'I, rfl⟩, h⟩ ↦ ⟨⟨a', ha'⟩, ha'I, Sum.inl.inj h⟩,
      fun ⟨⟨a', ha'⟩, ha'I, h⟩ ↦ by subst h; exact ⟨f ⟨a', ha'⟩, ⟨⟨a', ha'⟩, ha'I, rfl⟩, rfl⟩⟩
  have hpre2 : Sum.inr ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ∅ := by
    ext b; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨_, _, rfl⟩, h⟩; cases h
  rw [hpre1, hpre2, and_iff_left M₂.empty_indep]

private noncomputable def sumRestrictInrIso (M₁ : Matroid α) (M₂ : Matroid β) :
    M₂.Iso ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)) := by
  classical
  let f : M₂.E ≃ ((M₁.sum M₂) ↾ (Sum.inr '' M₂.E)).E :=
    { toFun := fun b ↦ ⟨Sum.inr b.1, by rw [restrict_ground_eq]; exact ⟨b.1, b.2, rfl⟩⟩
      invFun := fun y ↦
        have hy : y.1 ∈ Sum.inr '' M₂.E := by simpa [restrict_ground_eq] using y.2
        ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
      left_inv := fun b ↦ Subtype.ext (Sum.inr_injective (Classical.choose_spec
        (show Sum.inr b.1 ∈ Sum.inr '' M₂.E from ⟨b.1, b.2, rfl⟩)).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec
        (by simpa [restrict_ground_eq] using y.2 : y.1 ∈ Sum.inr '' M₂.E)).2 }
  refine Iso.ofForallIndep f fun I ↦ ?_
  have hsub : ((↑) '' (f '' I) : Set (α ⊕ β)) ⊆ Sum.inr '' M₂.E := by
    rintro _ ⟨⟨_, hy⟩, _, rfl⟩; simpa [restrict_ground_eq] using hy
  rw [restrict_indep_iff, and_iff_left hsub, sum_indep_iff,
    (show Sum.inl ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ∅ by
      ext; simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨_, _, rfl⟩, h⟩; cases h),
    show Sum.inr ⁻¹' ((↑) '' (f '' I) : Set (α ⊕ β)) = ((↑) '' I : Set β) from Set.ext fun b ↦
      ⟨fun ⟨_, ⟨⟨b', hb'⟩, hb'I, rfl⟩, h⟩ ↦ ⟨⟨b', hb'⟩, hb'I, Sum.inr.inj h⟩,
        fun ⟨⟨b', hb'⟩, hb'I, h⟩ ↦ by subst h; exact ⟨f ⟨b', hb'⟩, ⟨⟨b', hb'⟩, hb'I, rfl⟩, rfl⟩⟩,
    and_iff_right M₁.empty_indep]

/-- Direct sum `(iv) → (i)`: the direct sum `M₁.sum M₂` of any two finite uniform matroids is an
elementary split matroid. -/
theorem isElementarySplit_sum_of_isUniform {M₁ : Matroid α} {M₂ : Matroid β}
    [M₁.Finite] [M₂.Finite] (h₁ : IsUniform M₁) (h₂ : IsUniform M₂) :
    IsElementarySplit (M₁.sum M₂) := by
  have : (M₁.sum M₂).Finite := ⟨by
    rw [sum_ground]; exact (M₁.ground_finite.image Sum.inl).union (M₂.ground_finite.image Sum.inr)⟩
  set X : Set (α ⊕ β) := Sum.inl '' M₁.E
  have hX_sep : (M₁.sum M₂).IsSeparator X := ⟨by rw [sum_ground]; exact subset_union_left,
    fun I hIE ↦ by
      rw [sum_ground] at hIE; rw [sum_indep_iff, sum_indep_iff, sum_indep_iff,
        show Sum.inl ⁻¹' (I ∩ X) = Sum.inl ⁻¹' I from Set.ext fun _ ↦
          ⟨And.left, fun haI ↦ ⟨haI, (hIE haI).elim (fun ⟨x, hx, hxa⟩ ↦ ⟨x, hx, hxa⟩)
            fun ⟨_, _, hya⟩ ↦ by cases hya⟩⟩,
        (show Sum.inr ⁻¹' (I ∩ X) = ∅ by
          ext; simp only [mem_preimage, mem_inter_iff, X, mem_image, mem_empty_iff_false, iff_false]
          rintro ⟨_, _, _, h⟩; cases h),
        (show Sum.inl ⁻¹' (I \ X) = ∅ by
          ext; simp only [mem_preimage, mem_sdiff, X, mem_image, mem_empty_iff_false, iff_false]
          rintro ⟨haI, hnot⟩
          exact (hIE haI).elim (fun ⟨x, hx, hxa⟩ ↦ hnot ⟨x, hx, hxa⟩) fun ⟨_, _, h⟩ ↦ by cases h),
        show Sum.inr ⁻¹' (I \ X) = Sum.inr ⁻¹' I from Set.ext fun _ ↦
          ⟨And.left, fun hbI ↦ ⟨hbI, fun ⟨_, _, hxb⟩ ↦ by cases hxb⟩⟩]
      simp [M₁.empty_indep, M₂.empty_indep]⟩
  have hcompl_eq : (M₁.sum M₂).E \ X = Sum.inr '' M₂.E := by ext z; cases z <;> simp [X]
  exact isElementarySplit_of_isSeparator_isUniform hX_sep
    (h₁.iso (sumRestrictInlIso M₁ M₂)) (hcompl_eq ▸ h₂.iso (sumRestrictInrIso M₁ M₂))

/-- Every finite loopless and coloopless matroid whose proper cyclic flats form an antichain is an
elementary split matroid (with hyperedges given by its proper cyclic flats). -/
theorem isElementarySplit_of_loopless_coloopless_clutter (M : Matroid α) [M.Finite] [M.Loopless]
    [M✶.Loopless] (hcl : IsAntichain (· ⊆ ·) {Z | IsProperCyclicFlat M Z}) :
    IsElementarySplit M := by
  classical
  have hS : M.E.Finite := M.ground_finite
  let pcf : Set (Set α) := {Z | IsProperCyclicFlat M Z}
  have : Finite pcf :=
    (hS.powerset.subset (show pcf ⊆ powerset M.E from fun _ hZ ↦ hZ.subset_ground)).to_subtype
  let e : Fin pcf.ncard ≃ pcf := (Finite.equivFinOfCardEq (by simp)).symm
  let H : Fin pcf.ncard → Set α := fun i ↦ (e i).1
  let rH : Fin pcf.ncard → ℕ := fun i ↦ M.rk (H i)
  have h1 : HypergraphSplitH1 M.E H M.rank rH := by
    rw [hypergraphSplitH1_iff]
    refine ⟨fun i ↦ (e i).2.subset_ground, by rw [← rk_ground]; exact rk_le_ncard hS,
      fun i j hij ↦ ?_⟩
    have hsub := cyclicFlat_inf_sup_of_incomparable hcl (e i).2 (e j).2
      fun hEq ↦ hij (e.injective (Subtype.ext hEq))
    dsimp only [H, rH] at hsub ⊢; omega
  refine ⟨inferInstance, pcf.ncard, H, M.rank, rH, h1, ext_indep rfl fun I hIE ↦ ?_⟩
  rw [indep_iff_forall_isCyclicFlat, elementarySplitOfHypergraph_indep_iff,
    and_iff_right hIE, and_iff_right hIE]
  refine ⟨fun hall ↦ ⟨?_, fun i ↦ hall (H i) (e i).2.isCyclicFlat⟩, fun ⟨hIr, hIH⟩ Z hZ ↦ ?_⟩
  · have hle := hall M.E (isSeparator_isCyclicFlat_of_loopless_coloopless M M.ground_isSeparator)
    rwa [inter_eq_self_of_subset_left hIE, rk_ground] at hle
  · by_cases hZ0 : Z = ∅
    · subst hZ0; simp
    · by_cases hZE : Z = M.E
      · subst hZE; rwa [inter_eq_self_of_subset_left hIE, rk_ground]
      · let i : Fin pcf.ncard :=
          e.symm ⟨Z, isProperCyclicFlat_iff_ne_empty_ne_ground.mpr ⟨hZ, hZ0, hZE⟩⟩
        simpa [H, rH, show H i = Z by simp [H, i]] using hIH i

/-- Combinatorial sufficiency `(ii) → (i)`: every finite matroid with no `excludedMinorElem`-minor
is an elementary split matroid. -/
theorem isElementarySplit_of_not_hasIsoMinor_excludedMinorElem [M.Finite]
    (h : ¬ M.HasIsoMinor excludedMinorElem) : IsElementarySplit M := by
  rcases loopless_clutter_or_separator_of_not_hasIsoMinor_excludedMinorElem h with
    ⟨_, _, hcl⟩ | ⟨X, hX, hU₁, hr0_or_free⟩
  · exact isElementarySplit_of_loopless_coloopless_clutter M hcl
  · have : (M ↾ (M.E \ X)).Finite := ⟨M.ground_finite.sdiff⟩
    have hU₂ : IsUniform (M ↾ (M.E \ X)) := hr0_or_free.elim isUniform_of_rank_eq_zero
      fun hfree ↦ isUniform_of_rank_eq_ncard <| by
        rw [restrict_ground_eq, hfree]
        exact ((freeOn_indep_iff.mpr Subset.rfl).isBase_of_forall_insert
          fun _ hx ↦ False.elim (hx.2 hx.1)).ncard_eq_rank.symm
    exact isElementarySplit_of_isSeparator_isUniform hX hU₁ hU₂

/-- Excluded-minor characterization of finite elementary split matroids (`(i) ↔ (ii)`): a finite
matroid `M` is elementary split if and only if `M` has no `excludedMinorElem`-minor
($U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$). -/
theorem isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem [M.Finite] :
    IsElementarySplit M ↔ ¬ M.HasIsoMinor excludedMinorElem :=
  ⟨IsElementarySplit.not_hasIsoMinor_excludedMinorElem,
    isElementarySplit_of_not_hasIsoMinor_excludedMinorElem⟩

end DisconnectedAndUniformSum

/-! ### 4. Section 3 Truncation Sharpness Witness -/

section TruncationWitness

/-- The rank-`3` truncation $(U_{1,2} \oplus U_{1,2} \oplus U_{1,2} \oplus U_{1,2})_3$ of the
direct sum of four copies of $U_{1,2}$, showing in Section 3 that general split matroids are not
closed under truncation. -/
def truncFourUnifOneTwo : Matroid (((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2) :=
  ((((unif 1 2).sum (unif 1 2)).sum (unif 1 2)).sum (unif 1 2)).truncation 3

/-- Unfolded definition of `truncFourUnifOneTwo`. -/
theorem truncFourUnifOneTwo_def :
    truncFourUnifOneTwo =
      ((((unif 1 2).sum (unif 1 2)).sum (unif 1 2)).sum (unif 1 2)).truncation 3 := rfl

/-- The ground set of `truncFourUnifOneTwo` is `Set.univ`. -/
@[simp, grind =] theorem truncFourUnifOneTwo_ground : truncFourUnifOneTwo.E = univ := by
  rw [truncFourUnifOneTwo_def, truncation_ground]
  exact sum_ground_univ (sum_ground_univ (sum_ground_univ (unif_ground 1 2) (unif_ground 1 2))
    (unif_ground 1 2)) (unif_ground 1 2)

/-- `truncFourUnifOneTwo` is a finite matroid. -/
instance instFiniteTruncFourUnifOneTwo : truncFourUnifOneTwo.Finite := ⟨Set.toFinite _⟩

private abbrev Carrier42 := ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ⊕ Fin 2

private def elem42 : Fin 4 → Fin 2 → Carrier42
  | 0, b => Sum.inl (Sum.inl (Sum.inl b))
  | 1, b => Sum.inl (Sum.inl (Sum.inr b))
  | 2, b => Sum.inl (Sum.inr b)
  | 3, b => Sum.inr b

private lemma elem42_injective : Injective2 elem42 := by
  intro i₁ b₁ i₂ b₂ h
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> revert h <;> decide

private lemma fin2_encard_le_one_iff (S : Set (Fin 2)) :
    S.encard ≤ 1 ↔ ¬ ({(0 : Fin 2), 1} ⊆ S) := by
  rw [← (Set.toFinite S).cast_ncard_eq]
  change (S.ncard : ℕ∞) ≤ (1 : ℕ) ↔ _
  rw [Nat.cast_le]
  have hp : ({(0 : Fin 2), 1} : Set (Fin 2)).ncard = 2 := ncard_pair (by decide)
  refine ⟨fun h hsub ↦ ?_, fun hnot ↦ ?_⟩
  · have hle := ncard_le_ncard hsub (Set.toFinite S); omega
  · by_contra hgt
    have hEq : S = univ := eq_of_subset_of_ncard_le (subset_univ S)
      (by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; omega) (Set.toFinite _)
    exact hnot (hEq ▸ subset_univ _)

private lemma truncFourUnifOneTwo_indep_iff_blocks {I : Set Carrier42} :
    truncFourUnifOneTwo.Indep I ↔
      (∀ i : Fin 4, ¬ ({elem42 i 0, elem42 i 1} ⊆ I)) ∧ I.encard ≤ 3 := by
  rw [truncFourUnifOneTwo_def, truncation_indep_iff, sum_indep_iff, sum_indep_iff, sum_indep_iff,
    unif_indep_iff, unif_indep_iff, unif_indep_iff, unif_indep_iff, Nat.cast_one,
    fin2_encard_le_one_iff, fin2_encard_le_one_iff, fin2_encard_le_one_iff, fin2_encard_le_one_iff]
  refine and_congr_left fun _ ↦ ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ i ↦ ?_, fun hall ↦ ?_⟩
  · fin_cases i
    · exact fun hs ↦ h0 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))
    · exact fun hs ↦ h1 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))
    · exact fun hs ↦ h2 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))
    · exact fun hs ↦ h3 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))
  · exact ⟨⟨⟨fun hs ↦ hall 0 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl))),
      fun hs ↦ hall 1 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))⟩,
      fun hs ↦ hall 2 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))⟩,
      fun hs ↦ hall 3 (pair_subset (hs (Or.inl rfl)) (hs (Or.inr rfl)))⟩

/-- `truncFourUnifOneTwo` is connected. -/
theorem truncFourUnifOneTwo_connected : truncFourUnifOneTwo.Connected := by
  refine connected_of_forall_circuitRel fun x _ y _ ↦ ?_
  have hpair_circ (i : Fin 4) : truncFourUnifOneTwo.IsCircuit {elem42 i 0, elem42 i 1} := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, truncFourUnifOneTwo_ground,
      and_iff_left (subset_univ _), truncFourUnifOneTwo_indep_iff_blocks]
    have hne01 : elem42 i 0 ≠ elem42 i 1 := fun h ↦ absurd (elem42_injective h).2 (by decide)
    refine ⟨fun h ↦ h.1 i Subset.rfl, fun e he ↦ ?_⟩
    rw [truncFourUnifOneTwo_indep_iff_blocks]
    refine ⟨fun j hsub ↦ ?_,
      (encard_mono sdiff_subset).trans ((encard_pair hne01).trans_le (by decide))⟩
    by_cases hji : j = i
    · subst hji; exact (hsub he).2 rfl
    · rcases (hsub (Or.inl rfl)).1 with h0 | h1 <;> exact hji (elem42_injective ‹_›).1
  set T : Set Carrier42 := range (fun i : Fin 4 ↦ elem42 i 0)
  have hT_card : T.ncard = 4 := by
    rw [ncard_range_of_injective (fun i j h ↦ (elem42_injective h).1),
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hT_circ : truncFourUnifOneTwo.IsCircuit T := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, truncFourUnifOneTwo_ground,
      and_iff_left (subset_univ _), truncFourUnifOneTwo_indep_iff_blocks]
    refine ⟨fun h ↦ absurd (show (4 : ℕ∞) ≤ 3 by
        simpa [← (Set.toFinite T).cast_ncard_eq, hT_card] using h.2) (by decide), fun e heT ↦ ?_⟩
    rw [truncFourUnifOneTwo_indep_iff_blocks]
    refine ⟨fun i hsub ↦ ?_, ?_⟩
    · obtain ⟨_, hk⟩ := (hsub (Or.inr rfl)).1
      exact absurd (elem42_injective hk).2 (by decide)
    · have h3 : (T \ {e}).ncard = 3 := by
        have := ncard_sdiff_singleton_add_one heT (Set.toFinite T); omega
      rw [← (Set.toFinite _).cast_ncard_eq, h3]; rfl
  have hto0 (z : Carrier42) : truncFourUnifOneTwo.CircuitRel z (elem42 0 0) := by
    obtain ⟨i, b, rfl⟩ : ∃ i b, elem42 i b = z := by
      rcases z with ((b | b) | b) | b
      exacts [⟨0, b, rfl⟩, ⟨1, b, rfl⟩, ⟨2, b, rfl⟩, ⟨3, b, rfl⟩]
    have hb0 : truncFourUnifOneTwo.CircuitRel (elem42 i b) (elem42 i 0) := by
      fin_cases b
      · exact circuitRel_refl (by simp)
      · exact (hpair_circ i).circuitRel (Or.inr rfl) (Or.inl rfl)
    exact hb0.trans (hT_circ.circuitRel (mem_range_self i) (mem_range_self 0))
  exact (hto0 x).trans (hto0 y).symm

/-- `truncFourUnifOneTwo` contains `excludedMinorElem` ($U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$) as
an isomorphic minor. -/
theorem truncFourUnifOneTwo_hasIsoMinor_excludedMinorElem :
    truncFourUnifOneTwo.HasIsoMinor excludedMinorElem := by
  let U3 := ((unif 1 2).sum (unif 1 2)).sum (unif 1 2)
  let R : Set Carrier42 := Sum.inl '' U3.E
  have : ((unif 1 2).sum (unif 1 2)).Finite := ⟨Set.toFinite _⟩
  have : U3.Finite := ⟨Set.toFinite _⟩
  have : ((U3.sum (unif 1 2)) ↾ R).Finite := ⟨Set.toFinite _⟩
  have hR_min : truncFourUnifOneTwo ↾ R ≤m truncFourUnifOneTwo := by
    have hEq : truncFourUnifOneTwo ↾ R = truncFourUnifOneTwo ＼ (truncFourUnifOneTwo.E \ R) := by
      rw [delete_eq_restrict, sdiff_sdiff_cancel_left (by simp)]
    rw [hEq]; exact ⟨∅, truncFourUnifOneTwo.E \ R, by rw [contract_empty]⟩
  have hiso : U3.Iso ((U3.sum (unif 1 2)) ↾ R) := sumRestrictInlIso U3 (unif 1 2)
  have hrk3 : ((U3.sum (unif 1 2)) ↾ R).rank ≤ 3 := by
    rw [← hiso.rank_eq, sum_rank_eq, sum_rank_eq, unif_rank_eq]; decide
  have htr_eq : truncFourUnifOneTwo ↾ R = (U3.sum (unif 1 2)) ↾ R := by
    rw [truncFourUnifOneTwo_def, truncation_restrict]
    exact truncation_eq_self ((U3.sum (unif 1 2)) ↾ R) hrk3
  have hU3_min : truncFourUnifOneTwo.HasIsoMinor U3 :=
    ⟨truncFourUnifOneTwo ↾ R, hR_min, ⟨htr_eq ▸ hiso.symm⟩⟩
  have hu12_u01 : (unif 1 2).HasIsoMinor (unif 0 1) :=
    (unif_hasIsoMinor_unif_iff (by omega : 0 ≤ 1) (by omega : 1 ≤ 2)).mpr ⟨Nat.zero_le _, by omega⟩
  have hu12_u11 : (unif 1 2).HasIsoMinor (unif 1 1) :=
    (unif_hasIsoMinor_unif_iff (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)).mpr ⟨le_rfl, by omega⟩
  exact hU3_min.trans
    (hasIsoMinor_sum (hasIsoMinor_sum hu12_u01 (hasIsoMinor_refl (unif 1 2))) hu12_u11)

/-- `truncFourUnifOneTwo` is not an elementary split matroid. -/
theorem not_isElementarySplit_truncFourUnifOneTwo : ¬ IsElementarySplit truncFourUnifOneTwo :=
  fun h ↦ h.not_hasIsoMinor_excludedMinorElem truncFourUnifOneTwo_hasIsoMinor_excludedMinorElem

end TruncationWitness

/-! ### 5. Nearly-Elementary-Split Minor-Closedness and Section 5.1 Obstructions -/

section NearlyElementarySplit

universe u

/-- `IsElementarySplit` is closed under isomorphic minors (`IsIsoMinorClosed`). -/
theorem isIsoMinorClosed_isElementarySplit : IsIsoMinorClosed (@IsElementarySplit) := by
  rw [isIsoMinorClosed_def]; intro _ _ _ _ hM hMN; exact hM.of_hasIsoMinor hMN

/-- The class `IsNearly (@IsElementarySplit)` of nearly-elementary-split matroids is closed under
isomorphic minors. -/
theorem isIsoMinorClosed_isNearly_isElementarySplit :
    IsIsoMinorClosed (IsNearly (@IsElementarySplit)) :=
  isIsoMinorClosed_isElementarySplit.isNearly

/-- On any finite matroid `M`, `IsNearly (fun K ↦ K.Finite → IsElementarySplit K) M` is equivalent
to `∀ e ∈ M.E, IsElementarySplit (M ／ {e}) ∨ IsElementarySplit (M ＼ {e})`. -/
theorem isNearly_finite_imp_isElementarySplit_iff {α : Type u} {M : Matroid α} [M.Finite] :
    IsNearly (fun {γ} (K : Matroid γ) ↦ K.Finite → IsElementarySplit K) M ↔
      ∀ e ∈ M.E, IsElementarySplit (M ／ {e}) ∨ IsElementarySplit (M ＼ {e}) := by
  rw [isNearly_def]
  exact forall₂_congr fun _ _ ↦ or_congr
    ⟨fun h ↦ h inferInstance, fun h _ ↦ h⟩ ⟨fun h ↦ h inferInstance, fun h _ ↦ h⟩

private lemma iso_image_singleton_eq' {α β : Type*} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) {x : α} (hx : x ∈ M.E) : e.image {x} = {(e.toEquiv ⟨x, hx⟩ : β)} := by
  ext y; simp only [Iso.image_def, mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
  exact ⟨fun ⟨_, _, ⟨_, _, rfl, hab⟩, rfl⟩ ↦ congr_arg Subtype.val hab.symm,
    fun h ↦ h ▸ ⟨_, (e.toEquiv ⟨x, hx⟩).2, ⟨x, hx, rfl, rfl⟩, rfl⟩⟩

/-- Universe-polymorphic minor-closedness of nearly-elementary-split matroids across arbitrary
carrier universes. -/
theorem isNearly_isElementarySplit_of_hasIsoMinor {α β : Type*} {M : Matroid α} {N : Matroid β}
    (hM : ∀ e ∈ M.E, IsElementarySplit (M ／ {e}) ∨ IsElementarySplit (M ＼ {e}))
    (hMN : M.HasIsoMinor N) :
    ∀ f ∈ N.E, IsElementarySplit (N ／ {f}) ∨ IsElementarySplit (N ＼ {f}) := by
  obtain ⟨M', hM'M, ⟨eIso⟩⟩ := hasIsoMinor_iff.mp hMN
  have hmc : IsMinorClosedOn (@IsElementarySplit (α := α)) := fun _ _ h hmin ↦ h.isMinor hmin
  have hM' : IsNearlyOn (@IsElementarySplit (α := α)) M' :=
    hmc.isNearlyOn ((isNearlyOn_def _ M).mpr hM) hM'M
  intro f hfN
  let x : M'.E := eIso.toEquiv.symm ⟨f, hfN⟩
  have himg : eIso.image {x.1} = {f} := by rw [iso_image_singleton_eq' eIso x.2]; simp [x]
  have hxsub : ({x.1} : Set α) ⊆ M'.E := singleton_subset_iff.mpr x.2
  exact ((isNearlyOn_def _ M').mp hM' x.1 x.2).imp
    (fun hc ↦ hc.iso (by simpa [himg] using eIso.contract hxsub))
    (fun hd ↦ hd.iso (by simpa [himg] using eIso.delete hxsub))

private lemma sum_deleteElem_inl {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) (a : α) :
    (M₁.sum M₂) ＼ {Sum.inl a} = (M₁ ＼ {a}).sum M₂ :=
  ext_indep (by ext x; cases x <;> simp) fun I _ ↦ by
    rw [delete_indep_iff, sum_indep_iff, sum_indep_iff, delete_indep_iff,
      disjoint_singleton_right, disjoint_singleton_right, mem_preimage]; tauto

private lemma sum_deleteElem_inr {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) (b : β) :
    (M₁.sum M₂) ＼ {Sum.inr b} = M₁.sum (M₂ ＼ {b}) :=
  ext_indep (by ext x; cases x <;> simp) fun I _ ↦ by
    rw [delete_indep_iff, sum_indep_iff, sum_indep_iff, delete_indep_iff,
      disjoint_singleton_right, disjoint_singleton_right, mem_preimage]; tauto

private lemma sum_contractElem_inl {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) (a : α) :
    (M₁.sum M₂) ／ {Sum.inl a} = (M₁ ／ {a}).sum M₂ := by
  rw [← dual_delete_dual, sum_dual, sum_deleteElem_inl, sum_dual, dual_delete_dual, dual_dual]

private lemma sum_contractElem_inr {α β : Type*} (M₁ : Matroid α) (M₂ : Matroid β) (b : β) :
    (M₁.sum M₂) ／ {Sum.inr b} = M₁.sum (M₂ ／ {b}) := by
  rw [← dual_delete_dual, sum_dual, sum_deleteElem_inr, sum_dual, dual_delete_dual, dual_dual]

private lemma u12_u11_sum_u01_hasIsoMinor_excludedMinorElem :
    (((unif 1 2).sum (unif 1 1)).sum (unif 0 1)).HasIsoMinor excludedMinorElem :=
  ((sumCommIso ((unif 1 2).sum (unif 1 1)) (unif 0 1)).trans
    excludedMinorElemIsoAssoc.symm).hasIsoMinor_iff_left.mpr (hasIsoMinor_refl _)

private lemma unif_zero_two_contract_zero_eq_delete :
    (unif 0 2) ／ {(0 : Fin 2)} = (unif 0 2) ＼ {(0 : Fin 2)} :=
  (singleton_isCircuit.mp (unif_isCircuit_iff.mpr (by simp)) :
    (unif 0 2).IsLoop (0 : Fin 2)).isSeparator_singleton.delete_eq_contract.symm

/-- First Section 5.1 obstruction: $M(\mathcal{W}_2) \oplus U_{1,2}$ is not
nearly-elementary-split. -/
theorem not_nearly_isElementarySplit_wheelTwo_sum_unif_one_two :
    ¬ ∀ e ∈ (wheelTwo.sum (unif 1 2)).E,
      IsElementarySplit ((wheelTwo.sum (unif 1 2)) ／ {e}) ∨
        IsElementarySplit ((wheelTwo.sum (unif 1 2)) ＼ {e}) := by
  intro hall
  rcases hall (Sum.inr 0) (by simp) with hc | hd
  · rw [sum_contractElem_inr] at hc
    exact hc.not_hasIsoMinor_excludedMinorElem <|
      (hasIsoMinor_sum wheelTwo_hasIsoMinor_u12_u11
        (unif_contractElem_isIso 0 1 0).hasIsoMinor).trans
        u12_u11_sum_u01_hasIsoMinor_excludedMinorElem
  · rw [sum_deleteElem_inr] at hd
    exact hd.not_hasIsoMinor_excludedMinorElem <|
      hasIsoMinor_sum wheelTwo_hasIsoMinor_u01_u12 (unif_deleteElem_isIso 1 1 0).hasIsoMinor

private lemma hu12_u11_aux : (unif 1 2).HasIsoMinor (unif 1 1) :=
  (unif_hasIsoMinor_unif_iff (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)).mpr ⟨le_rfl, by omega⟩

/-- Second Section 5.1 obstruction: $U_{1,2} \oplus U_{1,2} \oplus U_{1,2}$ is not
nearly-elementary-split. -/
theorem not_nearly_isElementarySplit_three_unif_one_two :
    ¬ ∀ e ∈ (((unif 1 2).sum (unif 1 2)).sum (unif 1 2)).E,
      IsElementarySplit ((((unif 1 2).sum (unif 1 2)).sum (unif 1 2)) ／ {e}) ∨
        IsElementarySplit ((((unif 1 2).sum (unif 1 2)).sum (unif 1 2)) ＼ {e}) := by
  intro hall
  have hu12_u01 : (unif 1 2).HasIsoMinor (unif 0 1) :=
    (unif_hasIsoMinor_unif_iff (by omega : 0 ≤ 1) (by omega : 1 ≤ 2)).mpr ⟨Nat.zero_le _, by omega⟩
  rcases hall (Sum.inr 0) (by simp) with hc | hd
  · rw [sum_contractElem_inr] at hc
    exact hc.not_hasIsoMinor_excludedMinorElem <|
      (hasIsoMinor_sum (hasIsoMinor_sum (hasIsoMinor_refl (unif 1 2)) hu12_u11_aux)
        (unif_contractElem_isIso 0 1 0).hasIsoMinor).trans
        u12_u11_sum_u01_hasIsoMinor_excludedMinorElem
  · rw [sum_deleteElem_inr] at hd
    exact hd.not_hasIsoMinor_excludedMinorElem <|
      hasIsoMinor_sum (hasIsoMinor_sum hu12_u01 (hasIsoMinor_refl (unif 1 2)))
        (unif_deleteElem_isIso 1 1 0).hasIsoMinor

/-- Third Section 5.1 obstruction: $U_{0,2} \oplus M(\mathcal{W}_2)$ is not
nearly-elementary-split. -/
theorem not_nearly_isElementarySplit_unif_zero_two_sum_wheelTwo :
    ¬ ∀ e ∈ ((unif 0 2).sum wheelTwo).E,
      IsElementarySplit (((unif 0 2).sum wheelTwo) ／ {e}) ∨
        IsElementarySplit (((unif 0 2).sum wheelTwo) ＼ {e}) := by
  intro hall
  have hmin : (((unif 0 2) ＼ {(0 : Fin 2)}).sum wheelTwo).HasIsoMinor excludedMinorElem :=
    excludedMinorElemIsoAssoc.hasIsoMinor_iff_right.mpr
      (hasIsoMinor_sum (unif_deleteElem_isIso 0 1 0).hasIsoMinor wheelTwo_hasIsoMinor_u12_u11)
  rcases hall (Sum.inl 0) (by simp) with hc | hd
  · rw [sum_contractElem_inl, unif_zero_two_contract_zero_eq_delete] at hc
    exact hc.not_hasIsoMinor_excludedMinorElem hmin
  · rw [sum_deleteElem_inl] at hd; exact hd.not_hasIsoMinor_excludedMinorElem hmin

/-- Fourth Section 5.1 obstruction: $U_{0,2} \oplus U_{1,2} \oplus U_{1,2}$ is not
nearly-elementary-split. -/
theorem not_nearly_isElementarySplit_unif_zero_two_sum_two_unif_one_two :
    ¬ ∀ e ∈ ((unif 0 2).sum ((unif 1 2).sum (unif 1 2))).E,
      IsElementarySplit (((unif 0 2).sum ((unif 1 2).sum (unif 1 2))) ／ {e}) ∨
        IsElementarySplit (((unif 0 2).sum ((unif 1 2).sum (unif 1 2))) ＼ {e}) := by
  intro hall
  have hmin : (((unif 0 2) ＼ {(0 : Fin 2)}).sum
      ((unif 1 2).sum (unif 1 2))).HasIsoMinor excludedMinorElem :=
    excludedMinorElemIsoAssoc.hasIsoMinor_iff_right.mpr
      (hasIsoMinor_sum (unif_deleteElem_isIso 0 1 0).hasIsoMinor
        (hasIsoMinor_sum (hasIsoMinor_refl (unif 1 2)) hu12_u11_aux))
  rcases hall (Sum.inl 0) (by simp) with hc | hd
  · rw [sum_contractElem_inl, unif_zero_two_contract_zero_eq_delete] at hc
    exact hc.not_hasIsoMinor_excludedMinorElem hmin
  · rw [sum_deleteElem_inl] at hd; exact hd.not_hasIsoMinor_excludedMinorElem hmin

end NearlyElementarySplit

end Papers.arxiv_2202_04371
