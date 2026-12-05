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

public import Papers.arxiv_2202_04371.SplitComponentStructure

/-!
# Duality and Minor-Closedness of Split Matroids

This module establishes that the class of finite split matroids is closed under duality and
taking minors (`isHyperplaneSplitMatroid_dual_iff`, `isHyperplaneSplitMatroid_deleteElem`,
`isHyperplaneSplitMatroid_delete`, `isHyperplaneSplitMatroid_contract`,
`isHyperplaneSplitMatroid_isMinor`, `isIsoMinorClosed_isHyperplaneSplitMatroid`).

## Main declarations

- `isHyperplaneSplitMatroid_dual_iff`: `IsHyperplaneSplitMatroid M✶ ↔ IsHyperplaneSplitMatroid M`
- `isHyperplaneSplitMatroid_deleteElem`, `isHyperplaneSplitMatroid_delete`,
  `isHyperplaneSplitMatroid_contract`, `isHyperplaneSplitMatroid_isMinor`
- `isIsoMinorClosed_isHyperplaneSplitMatroid`
-/

@[expose] public section

namespace Papers.arxiv_2202_04371

open Set Function Matroid

section DualityAndMinors

variable {α : Type*}

private lemma isHyperplaneSplitMatroid_dual_iff_of_connected (N : Matroid α)
    [N.Finite] [N.Connected] :
    IsHyperplaneSplitMatroid N✶ ↔ IsHyperplaneSplitMatroid N := by
  have _ : N✶.Finite := ⟨N✶.ground_finite⟩
  rw [isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected N✶,
    isSplitMatroid_iff_isElementarySplit_of_connected N✶,
    isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected N,
    isSplitMatroid_iff_isElementarySplit_of_connected N]
  exact ⟨fun h ↦ by simpa only [dual_dual] using h.dual, fun h ↦ h.dual⟩

private lemma subset_dual_connectedComponents (K : Matroid α) [K.Finite] :
    K.connectedComponents ⊆ K✶.connectedComponents := by
  intro C hC
  obtain ⟨e, heC⟩ := nonempty_of_mem_connectedComponents hC
  have hCsep : K.IsSeparator C := isSeparator_of_mem_connectedComponents hC
  have hCsepD : K✶.IsSeparator C := dual_isSeparator_iff.mpr hCsep
  have _ : (K ↾ C).Finite := ⟨K.set_finite C hCsep.subset_ground⟩
  have _ : (K ↾ C).Connected := restrict_connected_of_mem_connectedComponents hC
  have _ : (K✶ ↾ C).Finite := ⟨K✶.set_finite C hCsep.subset_ground⟩
  have hconnD : (K✶ ↾ C).Connected := by
    rw [← hCsep.restrict_dual_eq]; infer_instance
  rw [mem_connectedComponents_iff]
  refine ⟨e, hCsep.subset_ground heC, Set.Subset.antisymm (fun f hfC ↦ ?_)
    (fun f hf ↦ hCsepD.mem_of_circuitRel heC hf.2)⟩
  refine ⟨hCsep.subset_ground hfC, ?_⟩
  have heC' : e ∈ (K✶ ↾ C).E := by rwa [restrict_ground_eq]
  have hfC' : f ∈ (K✶ ↾ C).E := by rwa [restrict_ground_eq]
  rcases (connected_iff_forall_circuitRel.mp hconnD) e heC' f hfC' with
    ⟨rfl, _⟩ | ⟨D, hD, heD, hfD⟩
  · exact circuitRel_refl (hCsep.subset_ground heC)
  · exact Or.inr ⟨D, ((restrict_isCircuit_iff (by rw [dual_ground]; exact hCsep.subset_ground)).mp
      hD).1, heD, hfD⟩

private lemma dual_connectedComponents (M : Matroid α) [M.Finite] :
    M✶.connectedComponents = M.connectedComponents := by
  have _ : M✶.Finite := ⟨M✶.ground_finite⟩
  exact Set.Subset.antisymm
    (by simpa only [dual_dual] using subset_dual_connectedComponents M✶)
    (subset_dual_connectedComponents M)

/-- Duality preserves and reflects `IsHyperplaneSplitMatroid` on finite matroids. -/
theorem isHyperplaneSplitMatroid_dual_iff (M : Matroid α) [M.Finite] :
    IsHyperplaneSplitMatroid M✶ ↔ IsHyperplaneSplitMatroid M := by
  have _ : M✶.Finite := ⟨M✶.ground_finite⟩
  rw [isHyperplaneSplitMatroid_iff_forall_connectedComponents M✶,
    isHyperplaneSplitMatroid_iff_forall_connectedComponents M,
    dual_connectedComponents M]
  refine and_congr ?_ ?_
  · refine forall₂_congr fun C hC ↦ ?_
    have hCsep : M.IsSeparator C := isSeparator_of_mem_connectedComponents hC
    have _ : (M ↾ C).Finite := ⟨M.set_finite C hCsep.subset_ground⟩
    have _ : (M ↾ C).Connected := restrict_connected_of_mem_connectedComponents hC
    rw [← hCsep.restrict_dual_eq]
    exact isHyperplaneSplitMatroid_dual_iff_of_connected (M ↾ C)
  · have hiff : ∀ C (hC : C ∈ M.connectedComponents),
        ¬ IsUniform (M✶ ↾ C) ↔ ¬ IsUniform (M ↾ C) := by
      intro C hC
      have hCsep : M.IsSeparator C := isSeparator_of_mem_connectedComponents hC
      have _ : (M ↾ C).Finite := ⟨M.set_finite C hCsep.subset_ground⟩
      have _ : (M ↾ C)✶.Finite := ⟨(M ↾ C)✶.ground_finite⟩
      rw [← hCsep.restrict_dual_eq]
      exact ⟨fun hn hU ↦ hn hU.dual, fun hn hU ↦ hn (by simpa only [dual_dual] using hU.dual)⟩
    refine ⟨fun hsub ↦ ⟨fun ⟨C₁, hC₁, hn₁⟩ ⟨C₂, hC₂, hn₂⟩ ↦ ?_⟩,
      fun hsub ↦ ⟨fun ⟨C₁, hC₁, hn₁⟩ ⟨C₂, hC₂, hn₂⟩ ↦ ?_⟩⟩
    · have hEq : (⟨C₁, hC₁, (hiff C₁ hC₁).mpr hn₁⟩ :
          {C ∈ M.connectedComponents | ¬ IsUniform (M✶ ↾ C)}) =
          ⟨C₂, hC₂, (hiff C₂ hC₂).mpr hn₂⟩ := hsub.elim _ _
      exact Subtype.ext (Subtype.mk.inj hEq)
    · have hEq : (⟨C₁, hC₁, (hiff C₁ hC₁).mp hn₁⟩ :
          {C ∈ M.connectedComponents | ¬ IsUniform (M ↾ C)}) =
          ⟨C₂, hC₂, (hiff C₂ hC₂).mp hn₂⟩ := hsub.elim _ _
      exact Subtype.ext (Subtype.mk.inj hEq)

private lemma isSeparator_delete_of_isSeparator {M : Matroid α} {X D : Set α}
    (hX : M.IsSeparator X) : (M ＼ D).IsSeparator (X \ D) := by
  refine isSeparator_iff_forall_isCircuit.mpr
    ⟨sdiff_subset_sdiff_left hX.subset_ground, fun C hC ↦ ?_⟩
  rw [delete_isCircuit_iff] at hC
  rcases hX.subset_or_disjoint_of_isCircuit hC.1 with hsub | hdisj
  · exact Or.inl (subset_sdiff.mpr ⟨hsub, hC.2⟩)
  · exact Or.inr (hdisj.mono_right sdiff_subset)

/-- Deleting a single element from a finite split matroid yields a split matroid. -/
theorem isHyperplaneSplitMatroid_deleteElem {M : Matroid α} [M.Finite]
    (hM : IsHyperplaneSplitMatroid M) (e : α) : IsHyperplaneSplitMatroid (M ＼ {e}) := by
  by_cases heE : e ∈ M.E
  · have _ : (M ＼ {e}).Finite := ⟨M.ground_finite.sdiff⟩
    obtain ⟨hcomp, hsub⟩ := (isHyperplaneSplitMatroid_iff_forall_connectedComponents M).mp hM
    let C₀ := {f ∈ M.E | M.CircuitRel e f}
    have hC₀mem : C₀ ∈ M.connectedComponents := mem_connectedComponents_iff.mpr ⟨e, heE, rfl⟩
    have hC₀sep : M.IsSeparator C₀ := isSeparator_of_mem_connectedComponents hC₀mem
    have heC₀ : e ∈ C₀ := ⟨heE, circuitRel_refl heE⟩
    have hC₀_compl_sep : (M ＼ {e}).IsSeparator (M.E \ C₀) := by
      have h1 := isSeparator_delete_of_isSeparator (D := {e}) hC₀sep.compl
      have hdiff : (M.E \ C₀) \ {e} = M.E \ C₀ := sdiff_eq_left.mpr
        (disjoint_singleton_right.mpr fun h ↦ h.2 heC₀)
      rwa [hdiff] at h1
    have hC₀_del_sep : (M ＼ {e}).IsSeparator (C₀ \ {e}) :=
      isSeparator_delete_of_isSeparator (D := {e}) hC₀sep
    have hcc_other : ∀ D ∈ (M ＼ {e}).connectedComponents, D ⊆ M.E \ C₀ →
        D ∈ M.connectedComponents ∧ (M ＼ {e}) ↾ D = M ↾ D := by
      intro D hD hDsub
      have hD_compl : D ∈ ((M ＼ {e}) ↾ (M.E \ C₀)).connectedComponents := by
        rw [connectedComponents_restrict_separator hC₀_compl_sep]; exact ⟨hD, hDsub⟩
      have hrest_eq : (M ＼ {e}) ↾ (M.E \ C₀) = M ↾ (M.E \ C₀) := by
        rw [delete_eq_restrict,
          restrict_restrict_eq M (sdiff_subset_sdiff_right (singleton_subset_iff.mpr heC₀))]
      rw [hrest_eq, connectedComponents_restrict_separator hC₀sep.compl] at hD_compl
      refine ⟨hD_compl.1, ?_⟩
      rw [delete_eq_restrict, restrict_restrict_eq M
        (hDsub.trans (sdiff_subset_sdiff_right (singleton_subset_iff.mpr heC₀)))]
    have hcc_in_C₀ : ∀ D ∈ (M ＼ {e}).connectedComponents, ¬ (D ⊆ M.E \ C₀) → D ⊆ C₀ \ {e} := by
      intro D hD hnot
      obtain ⟨d₀, hd₀, rfl⟩ := mem_connectedComponents_iff.mp hD
      have hd₀_in : d₀ ∈ C₀ \ {e} := by
        by_contra hnot_in
        apply hnot; intro f hf
        have hd₀_compl : d₀ ∈ M.E \ C₀ := ⟨hd₀.1, fun h ↦ hnot_in ⟨h, hd₀.2⟩⟩
        exact hC₀_compl_sep.mem_of_circuitRel hd₀_compl hf.2
      exact fun f hf ↦ hC₀_del_sep.mem_of_circuitRel hd₀_in hf.2
    have hrestC₀ : (M ＼ {e}) ↾ (C₀ \ {e}) = (M ↾ C₀) ＼ {e} := by
      rw [delete_eq_restrict, delete_eq_restrict, restrict_ground_eq,
        restrict_restrict_eq M (sdiff_subset_sdiff_left hC₀sep.subset_ground),
        restrict_restrict_eq M sdiff_subset]
    have _ : ((M ＼ {e}) ↾ (C₀ \ {e})).Finite := ⟨(M ＼ {e}).ground_finite.subset
      (sdiff_subset_sdiff_left hC₀sep.subset_ground)⟩
    rw [isHyperplaneSplitMatroid_iff_forall_connectedComponents]
    by_cases hU₀ : IsUniform (M ↾ C₀)
    · have _ : (M ↾ C₀).Finite := ⟨M.set_finite C₀ hC₀sep.subset_ground⟩
      have hdel_unif : IsUniform ((M ＼ {e}) ↾ (C₀ \ {e})) := by
        rw [hrestC₀]; exact hU₀.delete {e}
      refine ⟨fun D hD ↦ ?_, ⟨fun ⟨D₁, hD₁, hn₁⟩ ⟨D₂, hD₂, hn₂⟩ ↦ Subtype.ext ?_⟩⟩
      · by_cases hDsub : D ⊆ M.E \ C₀
        · obtain ⟨hDM, hEq⟩ := hcc_other D hD hDsub
          rw [hEq]; exact hcomp D hDM
        · have hDC₀ := hcc_in_C₀ D hD hDsub
          have _ : (((M ＼ {e}) ↾ (C₀ \ {e})) ↾ D).Finite :=
            ⟨((M ＼ {e}) ↾ (C₀ \ {e})).set_finite D (by rw [restrict_ground_eq]; exact hDC₀)⟩
          rw [← restrict_restrict_eq (M ＼ {e}) hDC₀]
          exact isHyperplaneSplitMatroid_of_isUniform
            (hdel_unif.restrict (by rw [restrict_ground_eq]; exact hDC₀))
      · have hD₁sub : D₁ ⊆ M.E \ C₀ := by
          by_contra hnot
          have hDC₀ := hcc_in_C₀ D₁ hD₁ hnot
          apply hn₁; rw [← restrict_restrict_eq (M ＼ {e}) hDC₀]
          exact hdel_unif.restrict (by rw [restrict_ground_eq]; exact hDC₀)
        have hD₂sub : D₂ ⊆ M.E \ C₀ := by
          by_contra hnot
          have hDC₀ := hcc_in_C₀ D₂ hD₂ hnot
          apply hn₂; rw [← restrict_restrict_eq (M ＼ {e}) hDC₀]
          exact hdel_unif.restrict (by rw [restrict_ground_eq]; exact hDC₀)
        obtain ⟨hD₁M, hEq₁⟩ := hcc_other D₁ hD₁ hD₁sub
        obtain ⟨hD₂M, hEq₂⟩ := hcc_other D₂ hD₂ hD₂sub
        have hEq : (⟨D₁, hD₁M, by rwa [← hEq₁]⟩ :
            {C ∈ M.connectedComponents | ¬ IsUniform (M ↾ C)}) =
            ⟨D₂, hD₂M, by rwa [← hEq₂]⟩ := hsub.elim _ _
        exact Subtype.mk.inj hEq
    · have _ : (M ↾ C₀).Finite := ⟨M.set_finite C₀ hC₀sep.subset_ground⟩
      have _ : (M ↾ C₀).Connected := restrict_connected_of_mem_connectedComponents hC₀mem
      have hes₀ : IsElementarySplit (M ↾ C₀) :=
        (isSplitMatroid_iff_isElementarySplit_of_connected (M ↾ C₀)).mp
          ((isHyperplaneSplitMatroid_iff_isSplitMatroid_of_connected (M ↾ C₀)).mp
            (hcomp C₀ hC₀mem))
      have hdel_split : IsHyperplaneSplitMatroid ((M ＼ {e}) ↾ (C₀ \ {e})) := by
        have _ : ((M ↾ C₀) ＼ {e}).Finite := ⟨(M ↾ C₀).ground_finite.sdiff⟩
        rw [hrestC₀]; exact (hes₀.delete {e}).isHyperplaneSplitMatroid
      have hall_other_unif : ∀ D ∈ M.connectedComponents, D ⊆ M.E \ C₀ → IsUniform (M ↾ D) := by
        intro D hD hDsub; by_contra hnD
        have hEq : (⟨D, hD, hnD⟩ : {C ∈ M.connectedComponents | ¬ IsUniform (M ↾ C)}) =
            ⟨C₀, hC₀mem, hU₀⟩ := hsub.elim _ _
        have hDC₀ : D = C₀ := Subtype.mk.inj hEq
        obtain ⟨d, hd⟩ := nonempty_of_mem_connectedComponents hD
        have hdC₀ : d ∈ C₀ := hDC₀ ▸ hd
        exact (hDsub hd).2 hdC₀
      obtain ⟨hcomp₀, hsub₀⟩ := (isHyperplaneSplitMatroid_iff_forall_connectedComponents
        ((M ＼ {e}) ↾ (C₀ \ {e}))).mp hdel_split
      refine ⟨fun D hD ↦ ?_, ⟨fun ⟨D₁, hD₁, hn₁⟩ ⟨D₂, hD₂, hn₂⟩ ↦ Subtype.ext ?_⟩⟩
      · by_cases hDsub : D ⊆ M.E \ C₀
        · obtain ⟨hDM, hEq⟩ := hcc_other D hD hDsub
          rw [hEq]; exact hcomp D hDM
        · have hDC₀ := hcc_in_C₀ D hD hDsub
          have hmem₀ : D ∈ ((M ＼ {e}) ↾ (C₀ \ {e})).connectedComponents := by
            rw [connectedComponents_restrict_separator hC₀_del_sep]; exact ⟨hD, hDC₀⟩
          have h1 := hcomp₀ D hmem₀
          rwa [restrict_restrict_eq (M ＼ {e}) hDC₀] at h1
      · have hD₁n : ¬ (D₁ ⊆ M.E \ C₀) := fun hD₁sub ↦ by
          obtain ⟨hD₁M, hEq₁⟩ := hcc_other D₁ hD₁ hD₁sub
          rw [hEq₁] at hn₁; exact hn₁ (hall_other_unif D₁ hD₁M hD₁sub)
        have hD₂n : ¬ (D₂ ⊆ M.E \ C₀) := fun hD₂sub ↦ by
          obtain ⟨hD₂M, hEq₂⟩ := hcc_other D₂ hD₂ hD₂sub
          rw [hEq₂] at hn₂; exact hn₂ (hall_other_unif D₂ hD₂M hD₂sub)
        have hD₁C₀ := hcc_in_C₀ D₁ hD₁ hD₁n
        have hD₂C₀ := hcc_in_C₀ D₂ hD₂ hD₂n
        have hmem₁ : D₁ ∈ ((M ＼ {e}) ↾ (C₀ \ {e})).connectedComponents := by
          rw [connectedComponents_restrict_separator hC₀_del_sep]; exact ⟨hD₁, hD₁C₀⟩
        have hmem₂ : D₂ ∈ ((M ＼ {e}) ↾ (C₀ \ {e})).connectedComponents := by
          rw [connectedComponents_restrict_separator hC₀_del_sep]; exact ⟨hD₂, hD₂C₀⟩
        have hn₁' : ¬ IsUniform (((M ＼ {e}) ↾ (C₀ \ {e})) ↾ D₁) := by
          rwa [restrict_restrict_eq (M ＼ {e}) hD₁C₀]
        have hn₂' : ¬ IsUniform (((M ＼ {e}) ↾ (C₀ \ {e})) ↾ D₂) := by
          rwa [restrict_restrict_eq (M ＼ {e}) hD₂C₀]
        have hEq : (⟨D₁, hmem₁, hn₁'⟩ :
            {C ∈ ((M ＼ {e}) ↾ (C₀ \ {e})).connectedComponents |
              ¬ IsUniform (((M ＼ {e}) ↾ (C₀ \ {e})) ↾ C)}) =
            ⟨D₂, hmem₂, hn₂'⟩ := hsub₀.elim _ _
        exact Subtype.mk.inj hEq
  · rwa [delete_eq_self_iff.mpr (disjoint_singleton_left.mpr heE)]

/-- Deleting any subset from a finite split matroid yields a split matroid. -/
theorem isHyperplaneSplitMatroid_delete {M : Matroid α} [M.Finite]
    (hM : IsHyperplaneSplitMatroid M) (D : Set α) : IsHyperplaneSplitMatroid (M ＼ D) := by
  have hfin : (D ∩ M.E).Finite := M.ground_finite.inter_of_right D
  have hEq : M ＼ D = M ＼ (D ∩ M.E) := by
    rw [delete_eq_restrict, delete_eq_restrict]; congr 1; ext x; simp
  rw [hEq]
  refine Set.Finite.induction_on (s := D ∩ M.E)
    (motive := fun S _ ↦ ∀ (K : Matroid α) [K.Finite],
      IsHyperplaneSplitMatroid K → IsHyperplaneSplitMatroid (K ＼ S))
    hfin (fun K _ hK ↦ by simpa using hK)
    (fun {a S} _ _ ih K _ hK ↦ ?_) M hM
  rw [← union_singleton, ← delete_delete]
  have _ : (K ＼ S).Finite := ⟨K.ground_finite.sdiff⟩
  exact isHyperplaneSplitMatroid_deleteElem (ih K hK) a

/-- Contracting any subset from a finite split matroid yields a split matroid. -/
theorem isHyperplaneSplitMatroid_contract {M : Matroid α} [M.Finite]
    (hM : IsHyperplaneSplitMatroid M) (C : Set α) : IsHyperplaneSplitMatroid (M ／ C) := by
  rw [← dual_delete_dual]
  have _ : (M✶ ＼ C).Finite := ⟨M✶.ground_finite.sdiff⟩
  exact (isHyperplaneSplitMatroid_dual_iff (M✶ ＼ C)).mpr
    (isHyperplaneSplitMatroid_delete ((isHyperplaneSplitMatroid_dual_iff M).mpr hM) C)

/-- Every minor of a finite split matroid is a split matroid. -/
theorem isHyperplaneSplitMatroid_isMinor {M N : Matroid α} [M.Finite]
    (hM : IsHyperplaneSplitMatroid M) (hNM : N ≤m M) : IsHyperplaneSplitMatroid N := by
  obtain ⟨C, D, -, -, -, rfl⟩ := hNM.exists_eq_contract_delete_disjoint
  have _ : (M ／ C).Finite := ⟨M.ground_finite.sdiff⟩
  exact isHyperplaneSplitMatroid_delete (isHyperplaneSplitMatroid_contract hM C) D

/-- The class of finite split matroids is closed under isomorphic minors across arbitrary carrier
universes. -/
theorem isIsoMinorClosed_isHyperplaneSplitMatroid :
    IsIsoMinorClosed (fun {γ} (K : Matroid γ) ↦ IsHyperplaneSplitMatroid K) := by
  intro γ δ M N hM hMN
  have _ : M.Finite := hM.finite
  obtain ⟨M', hM'M, ⟨e⟩⟩ := hasIsoMinor_iff.mp hMN
  exact (iso_isHyperplaneSplitMatroid_iff e).mp (isHyperplaneSplitMatroid_isMinor hM hM'M)

/-- Every finite uniform matroid satisfies `IsSplitMatroid`. -/
theorem isSplitMatroid_of_isUniform {M : Matroid α} [M.Finite] (hM : IsUniform M) :
    IsSplitMatroid M :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid M).mp (isHyperplaneSplitMatroid_of_isUniform hM)

/-- Every finite elementary split matroid satisfies `IsSplitMatroid`. -/
theorem IsElementarySplit.isSplitMatroid {M : Matroid α} (hM : IsElementarySplit M) :
    IsSplitMatroid M := by
  have _ : M.Finite := hM.finite
  exact (isHyperplaneSplitMatroid_iff_isSplitMatroid M).mp hM.isHyperplaneSplitMatroid

/-- Component characterization of `IsSplitMatroid` on finite matroids. -/
theorem isSplitMatroid_iff_forall_connectedComponents (M : Matroid α) [M.Finite] :
    IsSplitMatroid M ↔
      (∀ C ∈ M.connectedComponents, IsSplitMatroid (M ↾ C)) ∧
        Subsingleton {C ∈ M.connectedComponents | ¬ IsUniform (M ↾ C)} := by
  rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid,
    isHyperplaneSplitMatroid_iff_forall_connectedComponents]
  simp_rw [isHyperplaneSplitMatroid_iff_isSplitMatroid]

/-- Direct-sum characterization of `IsSplitMatroid` on finite matroids. -/
theorem isSplitMatroid_sum_iff {β : Type*} (M₁ : Matroid α) (M₂ : Matroid β)
    [M₁.Finite] [M₂.Finite] :
    IsSplitMatroid (M₁.sum M₂) ↔
      IsSplitMatroid M₁ ∧ IsSplitMatroid M₂ ∧
        ((∀ C ∈ M₁.connectedComponents, IsUniform (M₁ ↾ C)) ∨
         (∀ C ∈ M₂.connectedComponents, IsUniform (M₂ ↾ C))) := by
  rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid, isHyperplaneSplitMatroid_sum_iff,
    isHyperplaneSplitMatroid_iff_isSplitMatroid, isHyperplaneSplitMatroid_iff_isSplitMatroid]

/-- Duality preserves and reflects `IsSplitMatroid` on finite matroids. -/
theorem isSplitMatroid_dual_iff (M : Matroid α) [M.Finite] :
    IsSplitMatroid M✶ ↔ IsSplitMatroid M := by
  rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid,
    ← isHyperplaneSplitMatroid_iff_isSplitMatroid]
  exact isHyperplaneSplitMatroid_dual_iff M

/-- Deleting a single element from a finite split matroid preserves `IsSplitMatroid`. -/
theorem isSplitMatroid_deleteElem {M : Matroid α} [M.Finite]
    (hM : IsSplitMatroid M) (e : α) : IsSplitMatroid (M ＼ {e}) :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid _).mp
    (isHyperplaneSplitMatroid_deleteElem ((isHyperplaneSplitMatroid_iff_isSplitMatroid M).mpr hM) e)

/-- Deleting any subset from a finite split matroid preserves `IsSplitMatroid`. -/
theorem isSplitMatroid_delete {M : Matroid α} [M.Finite]
    (hM : IsSplitMatroid M) (D : Set α) : IsSplitMatroid (M ＼ D) :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid _).mp
    (isHyperplaneSplitMatroid_delete ((isHyperplaneSplitMatroid_iff_isSplitMatroid M).mpr hM) D)

/-- Contracting any subset from a finite split matroid preserves `IsSplitMatroid`. -/
theorem isSplitMatroid_contract {M : Matroid α} [M.Finite]
    (hM : IsSplitMatroid M) (C : Set α) : IsSplitMatroid (M ／ C) :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid _).mp
    (isHyperplaneSplitMatroid_contract ((isHyperplaneSplitMatroid_iff_isSplitMatroid M).mpr hM) C)

/-- Every minor of a finite split matroid satisfies `IsSplitMatroid`. -/
theorem isSplitMatroid_isMinor {M N : Matroid α} [M.Finite]
    (hM : IsSplitMatroid M) (hNM : N ≤m M) : IsSplitMatroid N :=
  (isHyperplaneSplitMatroid_iff_isSplitMatroid N).mp
    (isHyperplaneSplitMatroid_isMinor ((isHyperplaneSplitMatroid_iff_isSplitMatroid M).mpr hM) hNM)

/-- `IsSplitMatroid` is closed under isomorphic minors across arbitrary carrier universes. -/
theorem isIsoMinorClosed_isSplitMatroid :
    IsIsoMinorClosed (fun {γ} (K : Matroid γ) ↦ IsSplitMatroid K) := by
  intro γ δ M N hM hMN
  rw [← isHyperplaneSplitMatroid_iff_isSplitMatroid] at hM ⊢
  exact isIsoMinorClosed_isHyperplaneSplitMatroid hM hMN

end DualityAndMinors

end Papers.arxiv_2202_04371
