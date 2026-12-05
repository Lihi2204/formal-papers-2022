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

public import Papers.arxiv_2202_04371.BinarySplitClassification
public import Papers.arxiv_2202_04371.SplitDualityAndMinors

/-!
# Four-Way Equivalence for Elementary Split Matroids and Disconnected Excluded Minor

This module proves the four-way equivalence of Section 4, the split-matroid
formulations of Theorem 13, and the unique disconnected excluded minor
$M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ from Section 5.1 of Bérczi,
Király, Schwarcz, Yamaguchi, and Yokoi, *"Hypergraph characterization of split matroids"*
(`arXiv:2202.04371`):

- **Theorem 11**: `elementarySplit_four_equiv`,
  `elementarySplit_four_equiv_isSplitMatroid`, and `not_isSplitMatroid_truncFourUnifOneTwo`.
- **Paving and sparse paving specialization (Section 3, `split.tex:266`)**:
  `isPaving_iff_exists_nonRedundantSplitRep`,
  `isSparsePaving_iff_exists_nonRedundantSplitRep`.
- **Theorem 13**: `connected_binary_isSplitMatroid_iff` and
  `connected_binary_isHyperplaneSplitMatroid_iff`.
- **Unique disconnected excluded minor $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$**:
  `not_isHyperplaneSplitMatroid_wheelTwo_sum_wheelTwo`,
  `isHyperplaneSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo`,
  `disconnected_excludedMinor_isHyperplaneSplitMatroid_iff`, and their `IsSplitMatroid`
  counterparts.

## Source correspondence

In `split.tex`:
- Line 266 (Section 3, paving and sparse paving hypergraph specializations):
  `isPaving_iff_exists_nonRedundantSplitRep`,
  `isSparsePaving_iff_exists_nonRedundantSplitRep`.
- Line 272 (Section 3, truncation non-split witness): `not_isSplitMatroid_truncFourUnifOneTwo`,
  `not_isHyperplaneSplitMatroid_truncFourUnifOneTwo`.
- Lines 331–367 (, Theorem 11): `elementarySplit_four_equiv`,
  `elementarySplit_four_equiv_isSplitMatroid`.
- Line 382 (, unique disconnected excluded minor
  $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$):
  `not_isHyperplaneSplitMatroid_wheelTwo_sum_wheelTwo`,
  `isHyperplaneSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo`,
  `disconnected_excludedMinor_isHyperplaneSplitMatroid_iff`,
  `not_isSplitMatroid_wheelTwo_sum_wheelTwo`,
  `isSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo`,
  `disconnected_excludedMinor_isSplitMatroid_iff`.
- Lines 464–470 (, Theorem 13):
  `connected_binary_isSplitMatroid_iff`, `connected_binary_isHyperplaneSplitMatroid_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Matroid

section FourWayEquivalence

variable {α : Type*}

/-- **Theorem 11 ( — Four-Way Characterization of Elementary Split Matroids)**:
for any finite matroid `M`, the following four conditions are equivalent:
- `(i)` `M` is an elementary split matroid (`IsElementarySplit M`);
- `(ii)` `M` has no $U_{0,1} \oplus U_{1,2} \oplus U_{1,1}$-minor
  (`¬ M.HasIsoMinor excludedMinorElem`);
- `(iii)` `M` is loopless and coloopless and its proper cyclic flats form a clutter, or `M`
  decomposes along a separator into a uniform matroid and a rank-`0` or free matroid;
- `(iv)` `M` is a connected split matroid (`M.Connected ∧ IsHyperplaneSplitMatroid M`) or `M`
  decomposes along a separator into two uniform matroids. -/
theorem elementarySplit_four_equiv (M : Matroid α) [M.Finite] :
    [ IsElementarySplit M,
      ¬ M.HasIsoMinor excludedMinorElem,
      (M.Loopless ∧ M✶.Loopless ∧ IsAntichain (· ⊆ ·) {Z | IsProperCyclicFlat M Z}) ∨
        ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧
          ((M ↾ (M.E \ X)).rank = 0 ∨ M ↾ (M.E \ X) = freeOn (M.E \ X)),
      (M.Connected ∧ IsHyperplaneSplitMatroid M) ∨
        ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧ IsUniform (M ↾ (M.E \ X)) ].TFAE := by
  tfae_have 1 ↔ 2 := isElementarySplit_iff_not_hasIsoMinor_excludedMinorElem
  tfae_have 2 → 3 := loopless_clutter_or_separator_of_not_hasIsoMinor_excludedMinorElem
  tfae_have 3 → 4 := by
    rintro (⟨_, _, hcl⟩ | ⟨X, hX, hU₁, hr0_or_free⟩)
    · by_cases hconn : M.Connected
      · exact Or.inl ⟨hconn,
          (isElementarySplit_of_loopless_coloopless_clutter M hcl).isHyperplaneSplitMatroid⟩
      · exact Or.inr (exists_separator_isUniform_of_not_connected_clutter M hconn hcl)
    · have : (M ↾ (M.E \ X)).Finite := ⟨M.ground_finite.sdiff⟩
      exact Or.inr ⟨X, hX, hU₁, hr0_or_free.elim isUniform_of_rank_eq_zero fun hfree ↦
        isUniform_of_rank_eq_ncard <| by
          rw [restrict_ground_eq, hfree]
          exact ((freeOn_indep_iff.mpr Subset.rfl).isBase_of_forall_insert
            fun _ hx ↦ False.elim (hx.2 hx.1)).ncard_eq_rank.symm⟩
  tfae_have 4 → 1 := by
    rintro (⟨hconn, hsp⟩ | ⟨X, hX, hU₁, hU₂⟩)
    · exact (isSplitMatroid_iff_isElementarySplit_of_connected M).mp
        ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mp hsp)
    · exact isElementarySplit_of_isSeparator_isUniform hX hU₁ hU₂
  tfae_finish

/-- Variant of Theorem 11 phrased with `IsSplitMatroid` in `(iv)`. -/
theorem elementarySplit_four_equiv_isSplitMatroid (M : Matroid α) [M.Finite] :
    [ IsElementarySplit M,
      ¬ M.HasIsoMinor excludedMinorElem,
      (M.Loopless ∧ M✶.Loopless ∧ IsAntichain (· ⊆ ·) {Z | IsProperCyclicFlat M Z}) ∨
        ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧
          ((M ↾ (M.E \ X)).rank = 0 ∨ M ↾ (M.E \ X) = freeOn (M.E \ X)),
      (M.Connected ∧ IsSplitMatroid M) ∨
        ∃ X, M.IsSeparator X ∧ IsUniform (M ↾ X) ∧ IsUniform (M ↾ (M.E \ X)) ].TFAE := by
  have ht := elementarySplit_four_equiv M
  tfae_have 1 → 2 := (ht.out 1 2).mp
  tfae_have 2 → 3 := (ht.out 2 3).mp
  tfae_have 3 → 4 := by
    intro h3
    rcases (ht.out 3 4).mp h3 with ⟨hconn, hsp⟩ | hsep
    · exact Or.inl ⟨hconn,
        (isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mp hsp⟩
    · exact Or.inr hsep
  tfae_have 4 → 1 := by
    intro h4
    refine (ht.out 4 1).mp ?_
    rcases h4 with ⟨hconn, hsp⟩ | hsep
    · exact Or.inl ⟨hconn,
        (isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mpr hsp⟩
    · exact Or.inr hsep
  tfae_finish

/-- **Theorem 13 ( — Split-Matroid Form)**: classification of connected
binary split matroids on at least `2` elements. -/
theorem connected_binary_isSplitMatroid_iff {M : Matroid α} [M.Finite] (hcard : 2 ≤ M.E.ncard) :
    (M.Connected ∧ M.IsBinary ∧ IsSplitMatroid M) ↔
      (∃ r k : ℕ, 2 ≤ r ∧ M.IsIso (parallelExtUnif r k)) ∨
      ((M.Loopless ∧ M.rank = 2 ∧ (parallelClasses M).ncard = 3) ∨
       (M✶.Loopless ∧ M✶.rank = 2 ∧ (parallelClasses M✶).ncard = 3)) ∨
      (M.IsIso matroidK4 ∨ M.IsIso fanoMatroid ∨
        M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2) := by
  rw [← connected_binary_elementarySplit_iff hcard]
  exact ⟨fun ⟨hconn, hbin, hsp⟩ ↦ ⟨hconn, hbin,
      (isSplitMatroid_iff_isElementarySplit_of_connected M).mp hsp⟩,
    fun ⟨hconn, hbin, hes⟩ ↦ ⟨hconn, hbin,
      (isSplitMatroid_iff_isElementarySplit_of_connected M).mpr hes⟩⟩

/-- **Theorem 13 ( — Hyperplane-Split Form)**: classification of connected
binary split matroids on at least `2` elements. -/
theorem connected_binary_isHyperplaneSplitMatroid_iff {M : Matroid α} [M.Finite]
    (hcard : 2 ≤ M.E.ncard) :
    (M.Connected ∧ M.IsBinary ∧ IsHyperplaneSplitMatroid M) ↔
      (∃ r k : ℕ, 2 ≤ r ∧ M.IsIso (parallelExtUnif r k)) ∨
      ((M.Loopless ∧ M.rank = 2 ∧ (parallelClasses M).ncard = 3) ∨
       (M✶.Loopless ∧ M✶.rank = 2 ∧ (parallelClasses M✶).ncard = 3)) ∨
      (M.IsIso matroidK4 ∨ M.IsIso fanoMatroid ∨
        M.IsIso fanoMatroid✶ ∨ M.IsIso affineGeomZMod2) := by
  rw [← connected_binary_isSplitMatroid_iff hcard]
  exact ⟨fun ⟨hconn, hbin, hsp⟩ ↦ ⟨hconn, hbin,
      (isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mp hsp⟩,
    fun ⟨hconn, hbin, hsp⟩ ↦ ⟨hconn, hbin,
      (isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected M).mpr hsp⟩⟩

end FourWayEquivalence

section DisconnectedExcludedMinor

variable {α : Type*}

private lemma iso_ncard_eq {γ δ : Type*} {A : Matroid γ} {B : Matroid δ} (e : A.Iso B) :
    A.E.ncard = B.E.ncard :=
  ncard_congr (fun x hx ↦ (e.toEquiv ⟨x, hx⟩).1) (fun x hx ↦ (e.toEquiv ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ Subtype.mk.inj (e.toEquiv.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.toEquiv.symm ⟨y, hy⟩).1, (e.toEquiv.symm ⟨y, hy⟩).2,
      congr_arg Subtype.val (e.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩)

private instance instFiniteWheelTwo : wheelTwo.Finite := ⟨Set.toFinite _⟩
private instance instConnectedWheelTwo : wheelTwo.Connected := wheelTwo_connected

private lemma isHyperplaneSplitMatroid_wheelTwo : IsHyperplaneSplitMatroid wheelTwo := by
  have hes : IsElementarySplit wheelTwo :=
    isElementarySplit_of_not_hasIsoMinor_excludedMinorElem fun h ↦ by
      obtain ⟨M', hM'w, ⟨e⟩⟩ := h
      have hcard : M'.E.ncard = wheelTwo.E.ncard := by
        rw [iso_ncard_eq e, excludedMinorElem_ground, wheelTwo_ground]; simp
      have hM'eq : M' = wheelTwo :=
        (hM'w.eq_of_ground_subset
          (eq_of_subset_of_ncard_le hM'w.subset (by omega) (Set.toFinite _)).symm.subset).symm
      rw [hM'eq] at e
      have hconn : excludedMinorElem.Connected := e.connected_iff.mp wheelTwo_connected
      rw [connected_iff] at hconn
      have hsep : excludedMinorElem.IsSeparator {Sum.inl (Sum.inl (0 : Fin 1))} :=
        ⟨by rw [excludedMinorElem_ground]; exact subset_univ _, fun I _ ↦ by
          rw [excludedMinorElem_def, sum_indep_iff, sum_indep_iff, sum_indep_iff, sum_indep_iff,
            sum_indep_iff, sum_indep_iff]
          have h0 : Sum.inl ⁻¹' (Sum.inl ⁻¹' (I ∩ {Sum.inl (Sum.inl (0 : Fin 1))})) =
              Sum.inl ⁻¹' (Sum.inl ⁻¹' I) := by
            ext x; fin_cases x; simp
          have h1 : Sum.inr ⁻¹' (Sum.inl ⁻¹' (I ∩ {Sum.inl (Sum.inl (0 : Fin 1))})) = ∅ := by
            ext x; simp
          have h2 : Sum.inr ⁻¹' (I ∩ {Sum.inl (Sum.inl (0 : Fin 1))}) = ∅ := by
            ext x; simp
          have h3 : Sum.inl ⁻¹' (Sum.inl ⁻¹' (I \ {Sum.inl (Sum.inl (0 : Fin 1))})) = ∅ := by
            ext x; fin_cases x; simp
          have h4 : Sum.inr ⁻¹' (Sum.inl ⁻¹' (I \ {Sum.inl (Sum.inl (0 : Fin 1))})) =
              Sum.inr ⁻¹' (Sum.inl ⁻¹' I) := by
            ext x; simp [Sum.inl.injEq]
          have h5 : Sum.inr ⁻¹' (I \ {Sum.inl (Sum.inl (0 : Fin 1))}) = Sum.inr ⁻¹' I := by
            ext x; simp
          rw [h0, h1, h2, h3, h4, h5]; simp [and_assoc]⟩
      rcases hconn hsep with h0 | hgr
      · exact singleton_ne_empty _ h0
      · have : (Sum.inr (0 : Fin 1) : (Fin 1 ⊕ Fin 2) ⊕ Fin 1) ∈
            ({Sum.inl (Sum.inl (0 : Fin 1))} : Set ((Fin 1 ⊕ Fin 2) ⊕ Fin 1)) :=
          hgr ▸ (by rw [excludedMinorElem_ground]; exact mem_univ _)
        simp at this
  exact hes.isHyperplaneSplitMatroid

/-- $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ is not a split matroid. -/
theorem not_isHyperplaneSplitMatroid_wheelTwo_sum_wheelTwo :
    ¬ IsHyperplaneSplitMatroid (wheelTwo.sum wheelTwo) := by
  rw [isHyperplaneSplitMatroid_sum_iff]
  rintro ⟨_, _, hall | hall⟩
  · have hmem : wheelTwo.E ∈ wheelTwo.connectedComponents := by
      rw [connectedComponents_of_connected (K := wheelTwo) (by simp [wheelTwo_ground])]
      exact mem_singleton _
    have hU := hall wheelTwo.E hmem
    rw [restrict_ground_eq_self] at hU
    exact wheelTwo_not_isUniform hU
  · have hmem : wheelTwo.E ∈ wheelTwo.connectedComponents := by
      rw [connectedComponents_of_connected (K := wheelTwo) (by simp [wheelTwo_ground])]
      exact mem_singleton _
    have hU := hall wheelTwo.E hmem
    rw [restrict_ground_eq_self] at hU
    exact wheelTwo_not_isUniform hU

private lemma sum_delete_eq {γ δ : Type*} (M₁ : Matroid γ) (M₂ : Matroid δ) (D : Set (γ ⊕ δ)) :
    (M₁.sum M₂) ＼ D = (M₁ ＼ (Sum.inl ⁻¹' D)).sum (M₂ ＼ (Sum.inr ⁻¹' D)) :=
  ext_indep (by ext x; cases x <;> simp) fun I _ ↦ by
    rw [delete_indep_iff, sum_indep_iff, sum_indep_iff, delete_indep_iff, delete_indep_iff,
      Set.disjoint_left, Set.disjoint_left, Set.disjoint_left]
    constructor
    · rintro ⟨⟨hi₁, hi₂⟩, hdisj⟩
      exact ⟨⟨hi₁, fun a haI haD ↦ hdisj haI haD⟩, ⟨hi₂, fun b hbI hbD ↦ hdisj hbI hbD⟩⟩
    · rintro ⟨⟨hi₁, h1⟩, ⟨hi₂, h2⟩⟩
      exact ⟨⟨hi₁, hi₂⟩, fun x hxI hxD ↦ by
        cases x with | inl a => exact h1 hxI hxD | inr b => exact h2 hxI hxD⟩

private lemma sum_contract_eq {γ δ : Type*} (M₁ : Matroid γ) (M₂ : Matroid δ) (C : Set (γ ⊕ δ)) :
    (M₁.sum M₂) ／ C = (M₁ ／ (Sum.inl ⁻¹' C)).sum (M₂ ／ (Sum.inr ⁻¹' C)) := by
  rw [← dual_delete_dual, sum_dual, sum_delete_eq, sum_dual, dual_delete_dual, dual_delete_dual]

/-- Every proper minor of $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ is a split matroid. -/
theorem isHyperplaneSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo
    {N : Matroid (Fin 4 ⊕ Fin 4)} (hNM : N ≤m wheelTwo.sum wheelTwo)
    (hne : N ≠ wheelTwo.sum wheelTwo) : IsHyperplaneSplitMatroid N := by
  obtain ⟨C, D, hCE, hDE, _, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  let C₁ : Set (Fin 4) := Sum.inl ⁻¹' C
  let C₂ : Set (Fin 4) := Sum.inr ⁻¹' C
  let D₁ : Set (Fin 4) := Sum.inl ⁻¹' D
  let D₂ : Set (Fin 4) := Sum.inr ⁻¹' D
  have hCD_eq : ((wheelTwo.sum wheelTwo) ／ C) ＼ D =
      ((wheelTwo ／ C₁) ＼ D₁).sum ((wheelTwo ／ C₂) ＼ D₂) := by
    rw [sum_contract_eq, sum_delete_eq]
  rw [hCD_eq]
  have _ : ((wheelTwo ／ C₁) ＼ D₁).Finite := ⟨Set.toFinite _⟩
  have _ : ((wheelTwo ／ C₂) ＼ D₂).Finite := ⟨Set.toFinite _⟩
  have hm₁ : (wheelTwo ／ C₁) ＼ D₁ ≤m wheelTwo := contract_delete_isMinor wheelTwo C₁ D₁
  have hm₂ : (wheelTwo ／ C₂) ＼ D₂ ≤m wheelTwo := contract_delete_isMinor wheelTwo C₂ D₂
  have hs₁ : IsHyperplaneSplitMatroid ((wheelTwo ／ C₁) ＼ D₁) :=
    isHyperplaneSplitMatroid_isMinor isHyperplaneSplitMatroid_wheelTwo hm₁
  have hs₂ : IsHyperplaneSplitMatroid ((wheelTwo ／ C₂) ＼ D₂) :=
    isHyperplaneSplitMatroid_isMinor isHyperplaneSplitMatroid_wheelTwo hm₂
  rw [isHyperplaneSplitMatroid_sum_iff]
  refine ⟨hs₁, hs₂, ?_⟩
  have hCD_ne : (C ∪ D).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hC0 : C = ∅ := subset_empty_iff.mp (subset_union_left.trans hemp.subset)
    have hD0 : D = ∅ := subset_empty_iff.mp (subset_union_right.trans hemp.subset)
    exact hne (by rw [hC0, hD0, contract_empty, delete_empty])
  obtain ⟨z, hzCD⟩ := hCD_ne
  rcases z with a | b
  · left
    intro K hK
    have _ : (((wheelTwo ／ C₁) ＼ D₁) ↾ K).Finite := ⟨Set.toFinite _⟩
    have _ : (((wheelTwo ／ C₁) ＼ D₁) ↾ K).Connected :=
      restrict_connected_of_mem_connectedComponents hK
    have hKsub : K ⊆ ((wheelTwo ／ C₁) ＼ D₁).E := subset_ground_of_mem_connectedComponents hK
    have hKcard : K.ncard ≤ 3 := by
      have ha : a ∈ C₁ ∪ D₁ := hzCD
      have ha_not : a ∉ ((wheelTwo ／ C₁) ＼ D₁).E := by
        rw [delete_ground, contract_ground]; simp only [mem_sdiff, C₁, D₁, mem_preimage]
        rcases ha with haC | haD <;> tauto
      have hss : K ⊂ (univ : Set (Fin 4)) := ssubset_of_subset_of_ne (subset_univ K)
        fun hEq ↦ ha_not (hKsub (hEq ▸ mem_univ a))
      have hlt := ncard_lt_ncard hss (Set.toFinite _)
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
      omega
    exact isUniform_of_connected_ncard_le_three hKcard
  · right
    intro K hK
    have _ : (((wheelTwo ／ C₂) ＼ D₂) ↾ K).Finite := ⟨Set.toFinite _⟩
    have _ : (((wheelTwo ／ C₂) ＼ D₂) ↾ K).Connected :=
      restrict_connected_of_mem_connectedComponents hK
    have hKsub : K ⊆ ((wheelTwo ／ C₂) ＼ D₂).E := subset_ground_of_mem_connectedComponents hK
    have hKcard : K.ncard ≤ 3 := by
      have hb : b ∈ C₂ ∪ D₂ := hzCD
      have hb_not : b ∉ ((wheelTwo ／ C₂) ＼ D₂).E := by
        rw [delete_ground, contract_ground]; simp only [mem_sdiff, C₂, D₂, mem_preimage]
        rcases hb with hbC | hbD <;> tauto
      have hss : K ⊂ (univ : Set (Fin 4)) := ssubset_of_subset_of_ne (subset_univ K)
        fun hEq ↦ hb_not (hKsub (hEq ▸ mem_univ b))
      have hlt := ncard_lt_ncard hss (Set.toFinite _)
      rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt
      omega
    exact isUniform_of_connected_ncard_le_three hKcard

private lemma restrict_union_sum_isIso {M : Matroid α} {C₁ C₂ : Set α}
    (hC₁sep : M.IsSeparator C₁) (hC₂ : C₂ ⊆ M.E) (hdisj : Disjoint C₁ C₂) :
    ((M ↾ C₁).sum (M ↾ C₂)).IsIso (M ↾ (C₁ ∪ C₂)) := by
  classical
  let e : ((M ↾ C₁).sum (M ↾ C₂)).E ≃ (M ↾ (C₁ ∪ C₂)).E :=
    { toFun := fun z ↦
        ⟨Sum.elim Subtype.val Subtype.val
          (match z with
          | ⟨Sum.inl a, hz⟩ => Sum.inl ⟨a, by
              rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, ha, h⟩ | ⟨_, _, h⟩
              · exact Sum.inl.inj h ▸ ha
              · cases h⟩
          | ⟨Sum.inr b, hz⟩ => Sum.inr ⟨b, by
              rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, _, h⟩ | ⟨_, hb, h⟩
              · cases h
              · exact Sum.inr.inj h ▸ hb⟩),
          by
            rw [restrict_ground_eq]
            rcases z with ⟨a | b, hz⟩
            · rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, ha, h⟩ | ⟨_, _, h⟩
              · exact Or.inl (Sum.inl.inj h ▸ ha)
              · cases h
            · rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
                (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
                ⟨_, _, h⟩ | ⟨_, hb, h⟩
              · cases h
              · exact Or.inr (Sum.inr.inj h ▸ hb)⟩
      invFun := fun x ↦
        if hx : x.1 ∈ C₁ then
          ⟨Sum.inl x.1, by rw [sum_ground, restrict_ground_eq]; exact Or.inl ⟨x.1, hx, rfl⟩⟩
        else
          ⟨Sum.inr x.1, by
            rw [sum_ground, restrict_ground_eq]
            have hx2 : x.1 ∈ C₂ := ((by simpa [restrict_ground_eq] using x.2 :
              x.1 ∈ C₁ ∪ C₂)).resolve_left hx
            exact Or.inr ⟨x.1, hx2, rfl⟩⟩
      left_inv := fun z ↦ by
        rcases z with ⟨a | b, hz⟩
        · have ha : a ∈ C₁ := by
            rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
              (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
              ⟨_, ha, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ ha
            · cases h
          simp [ha]
        · have hb : b ∈ C₂ := by
            rcases (by simpa [sum_ground, restrict_ground_eq] using hz :
              (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
              ⟨_, _, h⟩ | ⟨_, hb, h⟩
            · cases h
            · exact Sum.inr.inj h ▸ hb
          have hb1 : b ∉ C₁ := hdisj.notMem_of_mem_right hb
          simp [hb1]
      right_inv := fun x ↦ Subtype.ext (by
        by_cases hx : x.1 ∈ C₁ <;> simp [hx]) }
  refine ⟨Iso.ofForallIndep e fun I ↦ ?_⟩
  let J : Set α := (↑) '' (e '' I)
  have hJsub : J ⊆ C₁ ∪ C₂ := by
    rintro _ ⟨y, _, rfl⟩; simpa [restrict_ground_eq] using y.2
  have hJE : J ⊆ M.E := hJsub.trans (union_subset hC₁sep.subset_ground hC₂)
  have hJ1 : J ∩ C₁ = Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ α)) := by
    ext a
    constructor
    · rintro ⟨⟨⟨a', hx⟩, hzI, rfl⟩, ha1⟩
      rcases hzI with ⟨⟨u | v, hu⟩, huI, heq⟩
      · have hua : u = a' := congr_arg Subtype.val heq
        subst hua; exact ⟨⟨Sum.inl u, hu⟩, huI, rfl⟩
      · have hva : v = a' := congr_arg Subtype.val heq
        subst hva
        have hv2 : v ∈ C₂ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inr v : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, _, h⟩ | ⟨_, hb, h⟩
          · cases h
          · exact Sum.inr.inj h ▸ hb
        exact False.elim (hdisj.notMem_of_mem_left ha1 hv2)
    · rintro ⟨⟨u | v, hu⟩, huI, h⟩
      · cases h
        have ha1 : a ∈ C₁ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inl a : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, ha, h'⟩ | ⟨_, _, h'⟩
          · exact Sum.inl.inj h' ▸ ha
          · cases h'
        exact ⟨⟨e ⟨Sum.inl a, hu⟩, ⟨⟨Sum.inl a, hu⟩, huI, rfl⟩, rfl⟩, ha1⟩
      · cases h
  have hJ2 : J \ C₁ = Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ α)) := by
    ext b
    constructor
    · rintro ⟨⟨⟨b', hx⟩, hzI, rfl⟩, hb1⟩
      rcases hzI with ⟨⟨u | v, hu⟩, huI, heq⟩
      · have hub : u = b' := congr_arg Subtype.val heq
        subst hub
        have hu1 : u ∈ C₁ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inl u : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, ha, h'⟩ | ⟨_, _, h'⟩
          · exact Sum.inl.inj h' ▸ ha
          · cases h'
        exact False.elim (hb1 hu1)
      · have hvb : v = b' := congr_arg Subtype.val heq
        subst hvb; exact ⟨⟨Sum.inr v, hu⟩, huI, rfl⟩
    · rintro ⟨⟨u | v, hu⟩, huI, h⟩
      · cases h
      · cases h
        have hb2 : b ∈ C₂ := by
          rcases (by simpa [sum_ground, restrict_ground_eq] using hu :
            (Sum.inr b : α ⊕ α) ∈ Sum.inl '' C₁ ∪ Sum.inr '' C₂) with
            ⟨_, _, h'⟩ | ⟨_, hb, h'⟩
          · cases h'
          · exact Sum.inr.inj h' ▸ hb
        exact ⟨⟨e ⟨Sum.inr b, hu⟩, ⟨⟨Sum.inr b, hu⟩, huI, rfl⟩, rfl⟩,
          hdisj.notMem_of_mem_right hb2⟩
  have h1sub : Sum.inl ⁻¹' ((↑) '' I : Set (α ⊕ α)) ⊆ C₁ := by
    rw [← hJ1]; exact inter_subset_right
  have h2sub : Sum.inr ⁻¹' ((↑) '' I : Set (α ⊕ α)) ⊆ C₂ := by
    rw [← hJ2]; rintro x ⟨hxJ, hx1⟩; exact (hJsub hxJ).resolve_left hx1
  rw [sum_indep_iff, restrict_indep_iff, restrict_indep_iff, restrict_indep_iff,
    and_iff_left h1sub, and_iff_left h2sub, and_iff_left hJsub, ← hJ1, ← hJ2, hC₁sep.2 hJE]

/-- **Unique Disconnected Excluded Minor**: a finite disconnected matroid `M`
is a minor-minimal non-split matroid if and only if `M` is isomorphic to
$M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$. -/
theorem disconnected_excludedMinor_isHyperplaneSplitMatroid_iff {α : Type*}
    {M : Matroid α} [M.Finite] (hdisc : ¬ M.Connected) :
    (¬ IsHyperplaneSplitMatroid M ∧
        ∀ N : Matroid α, N ≤m M → N ≠ M → IsHyperplaneSplitMatroid N) ↔
      M.IsIso (wheelTwo.sum wheelTwo) := by
  constructor
  · rintro ⟨hnot, hprop⟩
    have hcomp : ∀ C ∈ M.connectedComponents, IsHyperplaneSplitMatroid (M ↾ C) := by
      intro C hC
      have hCsep : M.IsSeparator C := isSeparator_of_mem_connectedComponents hC
      have hCconn : (M ↾ C).Connected := restrict_connected_of_mem_connectedComponents hC
      have hCneE : C ≠ M.E := by
        rintro rfl
        rw [restrict_ground_eq_self] at hCconn
        exact hdisc hCconn
      have hmin : M ↾ C ≤m M := by
        have h1 := contract_delete_isMinor M ∅ (M.E \ C)
        rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left hCsep.subset_ground] at h1
      exact hprop (M ↾ C) hmin fun hEq ↦ hCneE (by
        have h1 := congr_arg Matroid.E hEq; rwa [restrict_ground_eq] at h1)
    have hnot_sub : ¬ Subsingleton {C ∈ M.connectedComponents | ¬ IsUniform (M ↾ C)} := fun hsub ↦
      hnot ((isHyperplaneSplitMatroid_iff_forall_connectedComponents M).mpr ⟨hcomp, hsub⟩)
    obtain ⟨⟨C₁, hC₁, hn₁⟩, ⟨C₂, hC₂, hn₂⟩, hne12⟩ :=
      nontrivial_iff.mp (not_subsingleton_iff_nontrivial.mp hnot_sub)
    have hC₁₂ : C₁ ≠ C₂ := fun hEq ↦ hne12 (Subtype.ext hEq)
    have hC₁sep : M.IsSeparator C₁ := isSeparator_of_mem_connectedComponents hC₁
    have hC₂sep : M.IsSeparator C₂ := isSeparator_of_mem_connectedComponents hC₂
    have _ : (M ↾ C₁).Finite := ⟨M.set_finite C₁ hC₁sep.subset_ground⟩
    have _ : (M ↾ C₂).Finite := ⟨M.set_finite C₂ hC₂sep.subset_ground⟩
    have _ : (M ↾ C₁).Connected := restrict_connected_of_mem_connectedComponents hC₁
    have _ : (M ↾ C₂).Connected := restrict_connected_of_mem_connectedComponents hC₂
    have hw₁ : (M ↾ C₁).HasIsoMinor wheelTwo :=
      connected_hasIsoMinor_wheelTwo_of_not_isUniform hn₁
    have hw₂ : (M ↾ C₂).HasIsoMinor wheelTwo :=
      connected_hasIsoMinor_wheelTwo_of_not_isUniform hn₂
    have hdisj12 : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      obtain ⟨e₁, _, rfl⟩ := mem_connectedComponents_iff.mp hC₁
      obtain ⟨e₂, _, rfl⟩ := mem_connectedComponents_iff.mp hC₂
      apply hC₁₂
      ext w
      exact ⟨fun hw ↦ ⟨hw.1, hz2.2.trans (hz1.2.symm.trans hw.2)⟩,
        fun hw ↦ ⟨hw.1, hz1.2.trans (hz2.2.symm.trans hw.2)⟩⟩
    have hsum_iso : ((M ↾ C₁).sum (M ↾ C₂)).IsIso (M ↾ (C₁ ∪ C₂)) :=
      restrict_union_sum_isIso hC₁sep hC₂sep.subset_ground hdisj12
    have hmin12 : M ↾ (C₁ ∪ C₂) ≤m M := by
      have h1 := contract_delete_isMinor M ∅ (M.E \ (C₁ ∪ C₂))
      rwa [contract_empty, delete_eq_restrict, sdiff_sdiff_cancel_left
        (union_subset hC₁sep.subset_ground hC₂sep.subset_ground)] at h1
    have hhas : M.HasIsoMinor (wheelTwo.sum wheelTwo) :=
      hmin12.hasIsoMinor.trans (hsum_iso.symm.hasIsoMinor.trans (hasIsoMinor_sum hw₁ hw₂))
    obtain ⟨M', hM'M, hM'iso⟩ := hasIsoMinor_iff.mp hhas
    have hM'not : ¬ IsHyperplaneSplitMatroid M' :=
      (isIso_isHyperplaneSplitMatroid_iff hM'iso).not.mpr
        not_isHyperplaneSplitMatroid_wheelTwo_sum_wheelTwo
    have hM'eq : M' = M := by_contra fun hneM' ↦ hM'not (hprop M' hM'M hneM')
    rwa [← hM'eq]
  · intro hIso
    refine ⟨(isIso_isHyperplaneSplitMatroid_iff hIso).not.mpr
        not_isHyperplaneSplitMatroid_wheelTwo_sum_wheelTwo, fun N hNM hneN ↦ ?_⟩
    obtain ⟨e⟩ := hIso
    have hhas : (wheelTwo.sum wheelTwo).HasIsoMinor N :=
      HasIsoMinor.trans ⟨wheelTwo.sum wheelTwo, IsMinor.refl, ⟨e.symm⟩⟩ hNM.hasIsoMinor
    obtain ⟨N', hN'w, hN'iso⟩ := hasIsoMinor_iff.mp hhas
    have hne' : N' ≠ wheelTwo.sum wheelTwo := by
      rintro rfl
      apply hneN
      obtain ⟨e'⟩ := hN'iso
      have hcard : N.E.ncard = M.E.ncard := by
        rw [← iso_ncard_eq e', iso_ncard_eq e]
      exact (hNM.eq_of_ground_subset
        (eq_of_subset_of_ncard_le hNM.subset (by omega) M.ground_finite).symm.subset).symm
    exact (isIso_isHyperplaneSplitMatroid_iff hN'iso).mp
      (isHyperplaneSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo hN'w hne')

/-- `truncFourUnifOneTwo` ($U_{1,2}^{\oplus 4}$ truncated to rank `3`) is not a split matroid
(`IsSplitMatroid`), witnessing that split matroids are not closed under truncation
(`split.tex:272`). -/
theorem not_isSplitMatroid_truncFourUnifOneTwo :
    ¬ IsSplitMatroid truncFourUnifOneTwo := fun hsp ↦ by
  have _ : truncFourUnifOneTwo.Connected := truncFourUnifOneTwo_connected
  exact not_isElementarySplit_truncFourUnifOneTwo
    ((isSplitMatroid_iff_isElementarySplit_of_connected truncFourUnifOneTwo).mp hsp)

/-- `truncFourUnifOneTwo` is not a split matroid (`IsHyperplaneSplitMatroid`). -/
theorem not_isHyperplaneSplitMatroid_truncFourUnifOneTwo :
    ¬ IsHyperplaneSplitMatroid truncFourUnifOneTwo := by
  rw [isHyperplaneSplitMatroid_iff_isSplitMatroid]
  exact not_isSplitMatroid_truncFourUnifOneTwo

/-- $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ does not satisfy `IsSplitMatroid`. -/
theorem not_isSplitMatroid_wheelTwo_sum_wheelTwo :
    ¬ IsSplitMatroid (wheelTwo.sum wheelTwo) := by
  rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid]
  exact not_isHyperplaneSplitMatroid_wheelTwo_sum_wheelTwo

/-- Every proper minor of $M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$ satisfies `IsSplitMatroid`. -/
theorem isSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo
    {N : Matroid (Fin 4 ⊕ Fin 4)} (hNM : N ≤m wheelTwo.sum wheelTwo)
    (hne : N ≠ wheelTwo.sum wheelTwo) : IsSplitMatroid N :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid N).mp
    (isHyperplaneSplitMatroid_of_properMinor_wheelTwo_sum_wheelTwo hNM hne)

/-- **Unique Disconnected Excluded Minor (, `IsSplitMatroid` Form)**: a finite
disconnected matroid `M` is a minor-minimal non-split matroid if and only if `M` is isomorphic to
$M(\mathcal{W}_2) \oplus M(\mathcal{W}_2)$. -/
theorem disconnected_excludedMinor_isSplitMatroid_iff {α : Type*}
    {M : Matroid α} [M.Finite] (hdisc : ¬ M.Connected) :
    (¬ IsSplitMatroid M ∧
        ∀ N : Matroid α, N ≤m M → N ≠ M → IsSplitMatroid N) ↔
      M.IsIso (wheelTwo.sum wheelTwo) := by
  simp_rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid]
  exact disconnected_excludedMinor_isHyperplaneSplitMatroid_iff hdisc

end DisconnectedExcludedMinor

section PavingAndSparsePaving

variable {α : Type*}

private lemma isPaving_of_exists_hypergraph_rank_sub_one {M : Matroid α} [M.Finite]
    {q : ℕ} {H : Fin q → Set α} {rH : Fin q → ℕ}
    (h1 : HypergraphSplitH1 M.E H M.rank rH)
    (hEq : M = elementarySplitOfHypergraph M.ground_finite H M.rank rH h1)
    (hrH : ∀ i, rH i = M.rank - 1) : M.IsPaving := by
  rw [isPaving_iff_forall_indep]
  intro I hIE hlt
  have hIfin : I.Finite := M.ground_finite.subset hIE
  rw [← hIfin.cast_ncard_eq, ← M.cast_rank_eq, Nat.cast_lt] at hlt
  have hI_ind : (elementarySplitOfHypergraph M.ground_finite H M.rank rH h1).Indep I := by
    rw [elementarySplitOfHypergraph_indep_iff]
    refine ⟨hIE, hlt.le, fun i ↦ ?_⟩
    have hle : (I ∩ H i).ncard ≤ I.ncard := ncard_le_ncard inter_subset_left hIfin
    rw [hrH i]; omega
  rwa [hEq]

private lemma isHyperplane_compl_dual_isCircuit {M : Matroid α} [M.Finite]
    {F : Set α} (hF : M.IsHyperplane F) : M✶.IsCircuit (M.E \ F) := by
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, dual_ground,
    and_iff_left sdiff_subset]
  have hrkF : M.rk F + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hF).2
  refine ⟨fun hind ↦ ?_, fun e he ↦ ?_⟩
  · have hd := M.dual_rk_add_rank (X := M.E \ F) sdiff_subset
    rw [sdiff_sdiff_cancel_left hF.subset_ground, hind.rk_eq_ncard] at hd
    have hpos : (M.E \ F).Nonempty :=
      sdiff_nonempty.mpr fun hsub ↦ hF.ssubset_ground.ne (Subset.antisymm hF.subset_ground hsub)
    have _ := (ncard_pos M.ground_finite.sdiff).mpr hpos
    omega
  · have hcompl : M.E \ ((M.E \ F) \ {e}) = insert e F := by
      ext x; simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro ⟨hxE, hnot⟩
        by_cases hxF : x ∈ F
        · exact Or.inr hxF
        · by_cases hxe : x = e
          · exact Or.inl hxe
          · exfalso; exact hnot ⟨⟨hxE, hxF⟩, hxe⟩
      · rintro (rfl | hxF)
        · exact ⟨he.1, fun h ↦ h.2 rfl⟩
        · exact ⟨hF.subset_ground hxF, fun h ↦ h.1.2 hxF⟩
    have hecl : e ∉ M.closure F := by rw [hF.isFlat.closure]; exact he.2
    have hrk_ins : M.rk (insert e F) = M.rank := by
      have hne := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set F) he.1).not.mp hecl
      have h1 := M.rk_mono (subset_insert e F)
      have h2 := M.rk_le_rank (insert e F)
      omega
    have hd := M.dual_rk_add_rank (X := (M.E \ F) \ {e}) (sdiff_subset.trans sdiff_subset)
    rw [hcompl, hrk_ins] at hd
    rw [← nullity_eq_zero_iff_indep (by rw [dual_ground]; exact sdiff_subset.trans sdiff_subset)
      (M.ground_finite.sdiff.subset sdiff_subset), nullity_def, dual_ground,
      inter_eq_self_of_subset_left (sdiff_subset.trans sdiff_subset)]
    omega

private lemma isPaving_exists_nonRedundantSplitRep_hyperplanes {M : Matroid α} [M.Finite]
    (hP : M.IsPaving) :
    ∃ (q : ℕ) (H : Fin q → Set α) (rH : Fin q → ℕ)
      (hnr : IsNonRedundantSplitRep M.E H M.rank rH),
      M = elementarySplitOfHypergraph M.ground_finite H M.rank rH hnr.1 ∧
        (∀ i, rH i = M.rank - 1) ∧ ∀ i, M.IsHyperplane (H i) := by
  classical
  let deps : Set (Set α) := {F | M.IsHyperplane F ∧ M.Dep F}
  have hdeps_fin : deps.Finite := M.ground_finite.powerset.subset fun _ hF ↦ hF.1.subset_ground
  have _ : Finite deps := hdeps_fin.to_subtype
  let e : Fin deps.ncard ≃ deps := (Finite.equivFinOfCardEq (by simp)).symm
  let H : Fin deps.ncard → Set α := fun i ↦ (e i).1
  let rH : Fin deps.ncard → ℕ := fun _ ↦ M.rank - 1
  have h1 : HypergraphSplitH1 M.E H M.rank rH := by
    refine ⟨fun i ↦ (e i).2.1.subset_ground, ?_, fun i j hij ↦ ?_⟩
    · rw [← rk_ground]; exact rk_le_ncard M.ground_finite
    · have hne : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
      have hle := hP.ncard_inter_le_rank_sub_two (e i).2.1 (e j).2.1 hne
      change ((e i).1 ∩ (e j).1).ncard + M.rank ≤ (M.rank - 1) + (M.rank - 1)
      omega
  have h2 : HypergraphSplitH2 M.E H M.rank rH := fun i ↦ by
    have hHyp := (e i).2.1
    have hrkH := (isHyperplane_iff_rk_add_one_eq_rank.mp hHyp).2
    have hne : (M.E \ H i).Nonempty := sdiff_nonempty.mpr fun hsub ↦
      hHyp.ssubset_ground.ne (Subset.antisymm hHyp.subset_ground hsub)
    have hpos := (ncard_pos M.ground_finite.sdiff).mpr hne
    dsimp only [rH]; omega
  have h3 : HypergraphSplitH3 M.rank rH := fun i ↦ by
    have hrkH := (isHyperplane_iff_rk_add_one_eq_rank.mp (e i).2.1).2
    dsimp only [rH]; omega
  have h4 : HypergraphSplitH4 H rH := fun i ↦ by
    have hHyp := (e i).2.1
    have hDep := (e i).2.2
    have hrkH : M.rk (H i) + 1 = M.rank := (isHyperplane_iff_rk_add_one_eq_rank.mp hHyp).2
    have hne_rk : M.rk (H i) ≠ (H i).ncard := fun hEq ↦ hDep.not_indep <| by
      rw [← nullity_eq_zero_iff_indep hHyp.subset_ground (M.set_finite _ hHyp.subset_ground),
        nullity_def, inter_eq_self_of_subset_left hHyp.subset_ground, hEq, Nat.sub_self]
    have hle := M.rk_le_ncard (M.set_finite (H i) hHyp.subset_ground)
    dsimp only [rH]; omega
  refine ⟨deps.ncard, H, rH, ⟨h1, h2, h3, h4⟩, ?_, fun _ ↦ rfl, fun i ↦ (e i).2.1⟩
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [elementarySplitOfHypergraph_indep_iff, and_iff_right hIE]
  have hIfin : I.Finite := M.ground_finite.subset hIE
  constructor
  · intro hI
    refine ⟨by rw [← hI.rk_eq_ncard]; exact M.rk_le_rank I, fun i ↦ ?_⟩
    have hrkH : M.rk (H i) + 1 = M.rank :=
      (isHyperplane_iff_rk_add_one_eq_rank.mp (e i).2.1).2
    have hle : (I ∩ H i).ncard ≤ M.rk (H i) := by
      rw [← (hI.subset inter_subset_left).rk_eq_ncard]; exact M.rk_mono inter_subset_right
    dsimp only [rH]; omega
  · rintro ⟨hIcard, hIH⟩
    by_cases hlt : I.ncard < M.rank
    · exact hP.indep_of_ncard_lt_rank hIE hIfin hlt
    · have hIeq : I.ncard = M.rank := by omega
      by_contra hnot
      obtain ⟨F, hFhyp, hFdep, hIF⟩ :=
        (hP.dep_iff_exists_isHyperplane hIE hIfin hIeq).mp ((not_indep_iff hIE).mp hnot)
      let i : Fin deps.ncard := e.symm ⟨F, hFhyp, hFdep⟩
      have hHi : H i = F := by simp [H, i]
      have hle := hIH i
      rw [hHi, inter_eq_self_of_subset_left hIF, hIeq] at hle
      dsimp only [rH] at hle
      have hrkH := (isHyperplane_iff_rk_add_one_eq_rank.mp hFhyp).2
      omega

/-- **Section 3 Remark (`split.tex:266`, Paving Specialization)**: a finite matroid `M` is paving
if and only if it admits a non-redundant hypergraph split representation `(H, M.rank, rH)` with
`rH i = M.rank - 1` for every `i`. -/
theorem isPaving_iff_exists_nonRedundantSplitRep {M : Matroid α} [M.Finite] :
    M.IsPaving ↔
      ∃ (q : ℕ) (H : Fin q → Set α) (rH : Fin q → ℕ)
        (hnr : IsNonRedundantSplitRep M.E H M.rank rH),
        M = elementarySplitOfHypergraph M.ground_finite H M.rank rH hnr.1 ∧
          ∀ i, rH i = M.rank - 1 := by
  constructor
  · intro hP
    obtain ⟨q, H, rH, hnr, hEq, hrH, _⟩ := isPaving_exists_nonRedundantSplitRep_hyperplanes hP
    exact ⟨q, H, rH, hnr, hEq, hrH⟩
  · rintro ⟨q, H, rH, hnr, hEq, hrH⟩
    exact isPaving_of_exists_hypergraph_rank_sub_one hnr.1 hEq hrH

/-- **Section 3 Remark (`split.tex:266`, Sparse Paving Specialization)**: a finite matroid `M` is
sparse paving if and only if it admits a non-redundant hypergraph split representation
`(H, M.rank, rH)` with `rH i = M.rank - 1` and `(H i).ncard = M.rank` for every `i`. -/
theorem isSparsePaving_iff_exists_nonRedundantSplitRep {M : Matroid α} [M.Finite] :
    IsSparsePaving M ↔
      ∃ (q : ℕ) (H : Fin q → Set α) (rH : Fin q → ℕ)
        (hnr : IsNonRedundantSplitRep M.E H M.rank rH),
        M = elementarySplitOfHypergraph M.ground_finite H M.rank rH hnr.1 ∧
          ∀ i, rH i = M.rank - 1 ∧ (H i).ncard = M.rank := by
  constructor
  · rintro ⟨hP, hPd⟩
    obtain ⟨q, H, rH, hnr, hEq, hrH, hHyp⟩ := isPaving_exists_nonRedundantSplitRep_hyperplanes hP
    refine ⟨q, H, rH, hnr, hEq, fun i ↦ ⟨hrH i, ?_⟩⟩
    have hC := isHyperplane_compl_dual_isCircuit (hHyp i)
    have _ : M✶.Finite := ⟨M✶.ground_finite⟩
    have hdual_ge : M✶.rank ≤ (M.E \ H i).ncard :=
      (isPaving_iff_forall_ncard_ge_rank.mp hPd) _ hC
    have hpart := ncard_sdiff_add_ncard_of_subset (hHyp i).subset_ground M.ground_finite
    have hsum := M.rank_add_dual_rank
    have h3i := hnr.2.2.1 i
    have h4i := hnr.2.2.2 i
    rw [hrH i] at h3i h4i
    omega
  · rintro ⟨q, H, rH, hnr, hEq, hspec⟩
    refine ⟨isPaving_of_exists_hypergraph_rank_sub_one hnr.1 hEq fun i ↦ (hspec i).1, ?_⟩
    have _ : M✶.Finite := ⟨M✶.ground_finite⟩
    have hdual_eq : M✶ =
        elementarySplitOfHypergraph M.ground_finite (fun i ↦ M.E \ H i) (M.E.ncard - M.rank)
          (fun i ↦ (M.E \ H i).ncard + rH i - M.rank) (hnr.1.dual M.ground_finite hnr.2.1) := by
      conv_lhs => rw [hEq]
      exact elementarySplitOfHypergraph_dual M.ground_finite H M.rank rH hnr.1 hnr.2.1
    have hsum := M.rank_add_dual_rank
    have hrk_d : M.E.ncard - M.rank = M✶.rank := by omega
    have h1d : HypergraphSplitH1 M✶.E (fun i ↦ M.E \ H i) M✶.rank
        (fun i ↦ (M.E \ H i).ncard + rH i - M.rank) := by
      have h0 := hnr.1.dual M.ground_finite hnr.2.1
      rw [hrk_d] at h0
      rwa [dual_ground (M := M)]
    have hdual_eq' : M✶ = elementarySplitOfHypergraph M✶.ground_finite (fun i ↦ M.E \ H i)
        M✶.rank (fun i ↦ (M.E \ H i).ncard + rH i - M.rank) h1d := by
      refine ext_indep rfl fun I hIE ↦ ?_
      conv_lhs => rw [hdual_eq]
      rw [elementarySplitOfHypergraph_indep_iff, elementarySplitOfHypergraph_indep_iff,
        dual_ground, hrk_d]
    refine isPaving_of_exists_hypergraph_rank_sub_one h1d hdual_eq' fun i ↦ ?_
    have hpart := ncard_sdiff_add_ncard_of_subset (hnr.1.1 i) M.ground_finite
    have h2i := hnr.2.1 i
    have h3i := hnr.2.2.1 i
    have ⟨hrHi, hHicard⟩ := hspec i
    omega

end PavingAndSparsePaving

end Papers.arxiv_2202_04371
