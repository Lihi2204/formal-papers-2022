module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Donagi, "Valid Widgets Contain Legal
   Subwidgets", arXiv:2208.03866 (v1), https://arxiv.org/abs/2208.03866, DOI:
   https://doi.org/10.1016/j.geomphys.2023.104766. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03866.Perturbation

import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Generic-Parameter Avoidance & Basis Lemmas for Section 4

Dimension-counting, basis-extraction, and generic-parameter avoidance lemmas supporting the
inductive shear-perturbation reduction in Nathan Donagi, *Valid Widgets Contain Legal Subwidgets*
(`arXiv:2208.03866`, Section 4, lines 109–117).

## Main declarations

* `Papers.arxiv_2208_03866.finrank_puncturedPosSection_ge_of_not_all_deficient`: when fewer than
  `n` punctured positive sections are deficient, every punctured positive section has span
  dimension at least `n - 2`.
* `Papers.arxiv_2208_03866.exists_replacePos_deficientPosCount_lt`: over an infinite field, a
  shear at `j` strictly reduces `deficientPosCount` whenever `(w j).1` is dependent in `gᵢ` and
  `(w j).2 ∉ span gᵢ`.
* `Papers.arxiv_2208_03866.exists_replacePos_avoiding`: over an infinite field, existence of a
  nonzero shear parameter avoiding any finite bad set while preserving validity and not increasing
  `deficientPosCount`.
* `Papers.arxiv_2208_03866.witnessFourRat`,
  `Papers.arxiv_2208_03866.witnessFourRat_replacePos_hypotheses`: concrete valid widget of `4`
  nonzero pairs in `Fin 4 → ℚ` witnessing joint satisfiability of all hypotheses of
  `exists_replacePos_deficientPosCount_lt`.

## Source correspondence

* `main.tex`, Section 4 (`\section{Proof}`, lines 109–117).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03866

section RankAndBasisHelpers

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma mem_span_sdiff_of_forall_mem_span_erase {α : Type*} [DecidableEq α]
    {v : α → V} {B F : Finset α} (hB_ind : LinearIndependent K (fun r : B ↦ v r.1))
    {x : V} (hxB : x ∈ Submodule.span K (v '' (B : Set α)))
    (hall : ∀ j ∈ F, x ∈ Submodule.span K (v '' ((B.erase j : Finset α) : Set α))) :
    x ∈ Submodule.span K (v '' ((B \ F : Finset α) : Set α)) := by
  classical
  have hx_range : x ∈ Submodule.span K (Set.range (fun r : B ↦ v r.1)) := by
    have hset : Set.range (fun r : B ↦ v r.1) = v '' (B : Set α) := by
      ext y; simp
    rwa [hset]
  let b := Module.Basis.span hB_ind
  have hcoord : ∀ z : B, z.1 ∈ F → b.repr ⟨x, hx_range⟩ z = 0 := by
    intro z hzF
    have hxj := hall z.1 hzF
    have hsub_range : v '' ((B.erase z.1 : Finset α) : Set α) ⊆ Set.range (fun r : B ↦ v r.1) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, Finset.mem_of_mem_erase (Finset.mem_coe.mp hu)⟩, rfl⟩
    have h_ind : ∀ y (hy : y ∈ Submodule.span K (v '' ((B.erase z.1 : Finset α) : Set α))),
        b.repr ⟨y, Submodule.span_mono hsub_range hy⟩ z = 0 := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨u, hu, rfl⟩
        have hu' : u ∈ B.erase z.1 := Finset.mem_coe.mp hu
        let uB : B := ⟨u, Finset.mem_of_mem_erase hu'⟩
        have huz : uB ≠ z := fun h ↦ (Finset.ne_of_mem_erase hu') (congrArg Subtype.val h)
        have hb_eq : (⟨v u, Submodule.span_mono hsub_range
            (Submodule.subset_span ⟨u, hu, rfl⟩)⟩ :
            Submodule.span K (Set.range (fun r : B ↦ v r.1))) = b uB := by
          apply Subtype.ext
          simp [b, uB, Module.Basis.span_apply]
        rw [hb_eq, b.repr_self, Finsupp.single_eq_of_ne huz.symm]
      · change (b.repr 0) z = 0
        rw [map_zero, Finsupp.zero_apply]
      · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
        have hsum : (⟨y₁ + y₂, Submodule.span_mono hsub_range
            (Submodule.add_mem _ hy₁ hy₂)⟩ :
            Submodule.span K (Set.range (fun r : B ↦ v r.1))) =
            ⟨y₁, Submodule.span_mono hsub_range hy₁⟩ +
            ⟨y₂, Submodule.span_mono hsub_range hy₂⟩ := rfl
        rw [hsum, map_add, Finsupp.add_apply, ih₁, ih₂, add_zero]
      · intro a y₁ hy₁ ih₁
        have hsmul : (⟨a • y₁, Submodule.span_mono hsub_range
            (Submodule.smul_mem _ a hy₁)⟩ :
            Submodule.span K (Set.range (fun r : B ↦ v r.1))) =
            a • ⟨y₁, Submodule.span_mono hsub_range hy₁⟩ := rfl
        rw [hsmul, map_smul, Finsupp.smul_apply, ih₁, smul_zero]
    exact h_ind x hxj
  have hval : x = ∑ z : B, b.repr ⟨x, hx_range⟩ z • v z.1 := by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨x, hx_range⟩)
    simpa [Module.Basis.span_apply, b] using h1.symm
  rw [hval]
  refine Submodule.sum_mem _ fun z _ ↦ ?_
  by_cases hzF : z.1 ∈ F
  · simp [hcoord z hzF]
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨z.1, ?_, rfl⟩)
    exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨z.2, hzF⟩)

end RankAndBasisHelpers

section PuncturedSectionHelpers

variable {V : Type*}

lemma puncturedPosSection_eq_insert_of_ne {n : ℕ} (w : Fin n → V × V)
    {i j : Fin n} (hji : j ≠ i) :
    puncturedPosSection w i =
      insert (w j).1 ((fun r ↦ (w r).1) '' {r | r ≠ i ∧ r ≠ j}) := by
  ext x
  simp only [mem_puncturedPosSection_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hri, rfl⟩
    by_cases hrj : r = j
    · subst hrj; exact Or.inl rfl
    · exact Or.inr ⟨r, ⟨hri, hrj⟩, rfl⟩
  · rintro (rfl | ⟨r, ⟨hri, _⟩, rfl⟩)
    · exact ⟨j, hji, rfl⟩
    · exact ⟨r, hri, rfl⟩

end PuncturedSectionHelpers

section ShearAvoidance

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

lemma puncturedPosSection_replacePos_eq_insert_of_ne {n : ℕ} (w : Fin n → V × V)
    {i j : Fin n} (hji : j ≠ i) (c : K) :
    puncturedPosSection (replacePos K w j c) i =
      insert ((w j).1 + c • (w j).2) ((fun r ↦ (w r).1) '' {r | r ≠ i ∧ r ≠ j}) := by
  ext x
  simp only [mem_puncturedPosSection_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hri, rfl⟩
    by_cases hrj : r = j
    · subst hrj; exact Or.inl (by simp)
    · exact Or.inr ⟨r, ⟨hri, hrj⟩, by simp [hrj]⟩
  · rintro (rfl | ⟨r, ⟨hri, hrj⟩, rfl⟩)
    · exact ⟨j, hji, by simp⟩
    · exact ⟨r, hri, by simp [hrj]⟩

lemma puncturedPosSection_replacePos_self {n : ℕ} (w : Fin n → V × V)
    (j : Fin n) (c : K) :
    puncturedPosSection (replacePos K w j c) j = puncturedPosSection w j := by
  ext x
  simp only [mem_puncturedPosSection_iff]
  constructor <;> rintro ⟨r, hrj, rfl⟩ <;> exact ⟨r, hrj, by simp [hrj]⟩

lemma finrank_puncturedPosSection_ge_of_not_all_deficient {n : ℕ} (w : Fin n → V × V)
    (hnot_all : deficientPosCount K w < n) (i : Fin n) :
    n ≤ Module.finrank K (Submodule.span K (puncturedPosSection w i)) + 2 := by
  have hex : ∃ i₀ : Fin n, i₀ ∉ deficientPosIndices K w := by
    by_contra hall
    push Not at hall
    have heq : deficientPosIndices K w = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    have hcard : deficientPosCount K w = n := by
      rw [deficientPosCount_def, heq, Finset.card_univ, Fintype.card_fin]
    omega
  rcases hex with ⟨i₀, hi₀⟩
  simp only [mem_deficientPosIndices_iff, not_lt, Fintype.card_fin] at hi₀
  by_cases hii₀ : i = i₀
  · subst hii₀; omega
  · set g₀ : Set V := (fun r ↦ (w r).1) '' {r | r ≠ i₀ ∧ r ≠ i}
    have hg₀_fin : g₀.Finite := Set.toFinite g₀
    have h_i₀ : puncturedPosSection w i₀ = insert (w i).1 g₀ :=
      puncturedPosSection_eq_insert_of_ne w hii₀
    have h_i : puncturedPosSection w i = insert (w i₀).1 g₀ := by
      rw [puncturedPosSection_eq_insert_of_ne w (Ne.symm hii₀)]
      congr 1
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩ <;> exact ⟨x, ⟨hx2, hx1⟩, rfl⟩
    have hle1 : Module.finrank K (Submodule.span K (puncturedPosSection w i₀)) ≤
        Module.finrank K (Submodule.span K g₀) + 1 := by
      rw [h_i₀]
      exact finrank_span_insert_le hg₀_fin (w i).1
    have hsub : Submodule.span K g₀ ≤ Submodule.span K (puncturedPosSection w i) := by
      rw [h_i]
      exact Submodule.span_mono (Set.subset_insert _ _)
    have _ : FiniteDimensional K (Submodule.span K (puncturedPosSection w i)) :=
      FiniteDimensional.span_of_finite K (finite_puncturedPosSection w i)
    have hle2 := Submodule.finrank_mono hsub
    omega

private lemma bad_replacePos_subsingleton {n : ℕ} (w : Fin n → V × V)
    (j m : Fin n) (hm : m ∉ deficientPosIndices K w) :
    Set.Subsingleton {c : K | m ∈ deficientPosIndices K (replacePos K w j c)} := by
  intro c₁ hc₁ c₂ hc₂
  simp only [Set.mem_ofPred_eq, mem_deficientPosIndices_iff, not_lt,
    Fintype.card_fin] at hm hc₁ hc₂
  by_cases hmj : m = j
  · subst hmj
    rw [puncturedPosSection_replacePos_self] at hc₁
    omega
  · set g_mj : Set V := (fun r ↦ (w r).1) '' {r | r ≠ m ∧ r ≠ j}
    have hg_mj_fin : g_mj.Finite := Set.toFinite g_mj
    have hg_m_eq : puncturedPosSection w m = insert (w j).1 g_mj :=
      puncturedPosSection_eq_insert_of_ne w (Ne.symm hmj)
    have hj1_notMem_gmj : (w j).1 ∉ Submodule.span K g_mj := by
      intro hmem
      rw [hg_m_eq, Submodule.span_insert_eq_span hmem] at hm
      have hsub : Submodule.span K g_mj ≤
          Submodule.span K (puncturedPosSection (replacePos K w j c₁) m) := by
        rw [puncturedPosSection_replacePos_eq_insert_of_ne K w (Ne.symm hmj) c₁]
        exact Submodule.span_mono (Set.subset_insert _ _)
      have _ : FiniteDimensional K
          (Submodule.span K (puncturedPosSection (replacePos K w j c₁) m)) :=
        FiniteDimensional.span_of_finite K (finite_puncturedPosSection _ _)
      have hmono := Submodule.finrank_mono hsub
      omega
    have hc1_mem : (w j).1 + c₁ • (w j).2 ∈ Submodule.span K g_mj := by
      by_contra hnot
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K w (Ne.symm hmj) c₁,
        finrank_span_insert_of_notMem hg_mj_fin hnot] at hc₁
      rw [hg_m_eq, finrank_span_insert_of_notMem hg_mj_fin hj1_notMem_gmj] at hm
      omega
    have hc2_mem : (w j).1 + c₂ • (w j).2 ∈ Submodule.span K g_mj := by
      by_contra hnot
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K w (Ne.symm hmj) c₂,
        finrank_span_insert_of_notMem hg_mj_fin hnot] at hc₂
      rw [hg_m_eq, finrank_span_insert_of_notMem hg_mj_fin hj1_notMem_gmj] at hm
      omega
    by_contra hne
    have hdiff : (c₁ - c₂) • (w j).2 ∈ Submodule.span K g_mj := by
      have hsub := Submodule.sub_mem _ hc1_mem hc2_mem
      have heq : ((w j).1 + c₁ • (w j).2) - ((w j).1 + c₂ • (w j).2) =
          (c₁ - c₂) • (w j).2 := by
        rw [sub_smul]
        abel
      rwa [heq] at hsub
    have hne0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    have hj2_mem : (w j).2 ∈ Submodule.span K g_mj := by
      have h := Submodule.smul_mem (Submodule.span K g_mj) (c₁ - c₂)⁻¹ hdiff
      simpa [hne0] using h
    have hj1_mem : (w j).1 ∈ Submodule.span K g_mj := by
      have h := Submodule.sub_mem _ hc1_mem (Submodule.smul_mem _ c₁ hj2_mem)
      simpa using h
    exact hj1_notMem_gmj hj1_mem

/-- Over an infinite field, if a valid widget `w` has fewer than `n` deficient positive sections
and a deficient `gᵢ` has a dependent generator `(w j).1` whose opposite `(w j).2` lies outside
`span gᵢ`, then there is a shear `replacePos K w j c` strictly decreasing `k`
(Section 4, lines 109–117). -/
theorem exists_replacePos_deficientPosCount_lt [Infinite K] {n : ℕ} (w : Fin n → V × V)
    (hw : IsValid K w) (hnot_all : deficientPosCount K w < n)
    {i j : Fin n} (hi : i ∈ deficientPosIndices K w) (hji : j ≠ i)
    (hj_notMem : (w j).2 ∉ Submodule.span K (puncturedPosSection w i))
    (hj_dep : (w j).1 ∈ Submodule.span K ((fun r ↦ (w r).1) '' {r | r ≠ i ∧ r ≠ j})) :
    ∃ c : K,
      IsValid K (replacePos K w j c) ∧
      deficientPosCount K (replacePos K w j c) < deficientPosCount K w := by
  have hdim_i_ge : n ≤ Module.finrank K (Submodule.span K (puncturedPosSection w i)) + 2 :=
    finrank_puncturedPosSection_ge_of_not_all_deficient K w hnot_all i
  set g_ij : Set V := (fun r ↦ (w r).1) '' {r | r ≠ i ∧ r ≠ j}
  have hg_ij_fin : g_ij.Finite := Set.toFinite g_ij
  have hg_i_eq : puncturedPosSection w i = insert (w j).1 g_ij :=
    puncturedPosSection_eq_insert_of_ne w hji
  have hj1_mem_gi : (w j).1 ∈ Submodule.span K (puncturedPosSection w i) := by
    rw [hg_i_eq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hg_ij_le_gi : Submodule.span K g_ij ≤ Submodule.span K (puncturedPosSection w i) := by
    rw [hg_i_eq]
    exact Submodule.span_mono (Set.subset_insert _ _)
  have h_good_i : ∀ c : K, c ≠ 0 → i ∉ deficientPosIndices K (replacePos K w j c) := by
    intro c hc0
    have hnotMem_c : (w j).1 + c • (w j).2 ∉ Submodule.span K g_ij := by
      intro hmem
      have hmem_gi : (w j).1 + c • (w j).2 ∈ Submodule.span K (puncturedPosSection w i) :=
        hg_ij_le_gi hmem
      have hsmul : c • (w j).2 ∈ Submodule.span K (puncturedPosSection w i) := by
        have hsub := Submodule.sub_mem _ hmem_gi hj1_mem_gi
        simpa using hsub
      have hj2 : (w j).2 ∈ Submodule.span K (puncturedPosSection w i) := by
        have h := Submodule.smul_mem (Submodule.span K (puncturedPosSection w i)) c⁻¹ hsmul
        simpa [hc0] using h
      exact hj_notMem hj2
    have hdim_c :
        Module.finrank K (Submodule.span K (puncturedPosSection (replacePos K w j c) i)) =
          Module.finrank K (Submodule.span K g_ij) + 1 := by
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K w hji c]
      exact finrank_span_insert_of_notMem hg_ij_fin hnotMem_c
    have hdim_gij_eq :
        Module.finrank K (Submodule.span K (puncturedPosSection w i)) =
          Module.finrank K (Submodule.span K g_ij) := by
      rw [hg_i_eq, Submodule.span_insert_eq_span hj_dep]
    simp only [mem_deficientPosIndices_iff, not_lt, Fintype.card_fin]
    omega
  set bad : Set K :=
    insert 0 (⋃ m ∈ (Finset.univ \ deficientPosIndices K w),
      {c : K | m ∈ deficientPosIndices K (replacePos K w j c)})
  have hbad_fin : bad.Finite := by
    refine Set.Finite.insert 0 ?_
    refine (Finset.finite_toSet _).biUnion ?_
    intro m hm
    exact (bad_replacePos_subsingleton K w j m (Finset.mem_sdiff.mp hm).2).finite
  rcases (Set.Infinite.nonempty (Set.infinite_univ.sdiff hbad_fin)) with ⟨c, _, hc_not_bad⟩
  have hc0 : c ≠ 0 := fun h ↦ hc_not_bad (Or.inl h)
  have hsub_ss :
      deficientPosIndices K (replacePos K w j c) ⊂ deficientPosIndices K w := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, hi, h_good_i c hc0⟩
    · intro m hm
      by_contra hm_not
      apply hc_not_bad
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨m, ?_, hm⟩)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm_not⟩
  exact ⟨c, isValid_replacePos K hw j c, Finset.card_lt_card hsub_ss⟩

lemma exists_replacePos_avoiding [Infinite K] {n : ℕ} (w : Fin n → V × V)
    (hw : IsValid K w) (hnot_all : deficientPosCount K w < n) (j : Fin n)
    {S_bad : Set K} (hS_bad : S_bad.Finite) :
    ∃ c : K, c ≠ 0 ∧ c ∉ S_bad ∧
      IsValid K (replacePos K w j c) ∧
      deficientPosIndices K (replacePos K w j c) ⊆ deficientPosIndices K w ∧
      deficientPosCount K (replacePos K w j c) ≤ deficientPosCount K w ∧
      deficientPosCount K (replacePos K w j c) < n := by
  set bad : Set K :=
    insert 0 (S_bad ∪ (⋃ m ∈ (Finset.univ \ deficientPosIndices K w),
      {c : K | m ∈ deficientPosIndices K (replacePos K w j c)}))
  have hbad_fin : bad.Finite := by
    refine Set.Finite.insert 0 (hS_bad.union ?_)
    refine (Finset.finite_toSet _).biUnion ?_
    intro m hm
    exact (bad_replacePos_subsingleton K w j m (Finset.mem_sdiff.mp hm).2).finite
  rcases (Set.Infinite.nonempty (Set.infinite_univ.sdiff hbad_fin)) with ⟨c, _, hc_not_bad⟩
  have hc0 : c ≠ 0 := fun h ↦ hc_not_bad (Or.inl h)
  have hcS : c ∉ S_bad := fun h ↦ hc_not_bad (Or.inr (Or.inl h))
  have hsub : deficientPosIndices K (replacePos K w j c) ⊆ deficientPosIndices K w := by
    intro m hm
    by_contra hm_not
    apply hc_not_bad
    refine Or.inr (Or.inr (Set.mem_iUnion₂.mpr ⟨m, ?_, hm⟩))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm_not⟩
  have hle : deficientPosCount K (replacePos K w j c) ≤ deficientPosCount K w := by
    rw [deficientPosCount_def, deficientPosCount_def]
    exact Finset.card_le_card hsub
  exact ⟨c, hc0, hcS, isValid_replacePos K hw j c, hsub, hle, lt_of_le_of_lt hle hnot_all⟩

lemma exists_deficient_basis_data {n : ℕ} (w : Fin n → V × V)
    (hnot_all : deficientPosCount K w < n)
    {i : Fin n} (hi : i ∈ deficientPosIndices K w) :
    ∃ (B : Finset (Fin n)) (j₀ : Fin n),
      B ⊆ Finset.univ.erase i ∧
      B.card = n - 2 ∧
      LinearIndependent K (fun r : B ↦ (w r.1).1) ∧
      Submodule.span K ((fun r ↦ (w r).1) '' (B : Set (Fin n))) =
        Submodule.span K (puncturedPosSection w i) ∧
      Finset.univ.erase i \ B = {j₀} ∧
      j₀ ≠ i ∧
      j₀ ∉ B ∧
      (w j₀).1 ∈ Submodule.span K (puncturedPosSection w i) := by
  classical
  set Q : Submodule K V := Submodule.span K (puncturedPosSection w i)
  have hdim_q_ge : n ≤ Module.finrank K Q + 2 :=
    finrank_puncturedPosSection_ge_of_not_all_deficient K w hnot_all i
  have hdim_q_lt : Module.finrank K Q + 1 < n := by
    simpa [Q, mem_deficientPosIndices_iff] using hi
  have hdim_q : Module.finrank K Q + 2 = n := by omega
  set S_i : Finset (Fin n) := Finset.univ.erase i
  have hSi_card : S_i.card = n - 1 := by simp [S_i]
  have hnot_ind : ¬ LinearIndependent K (fun r : S_i ↦ (w r.1).1) := by
    intro hind
    have hrange : Set.range (fun r : S_i ↦ (w r.1).1) = puncturedPosSection w i := by
      ext x; simp [S_i, mem_puncturedPosSection_iff]
    have hfin := finrank_span_eq_card hind
    rw [hrange, Fintype.card_coe, hSi_card] at hfin
    change Module.finrank K Q = n - 1 at hfin
    omega
  rw [linearIndependent_iff_notMem_span, not_forall] at hnot_ind
  rcases hnot_ind with ⟨⟨j₀, hj₀S⟩, hj₀_mem⟩
  rw [Classical.not_not] at hj₀_mem
  set B : Finset (Fin n) := S_i.erase j₀
  have hB_sub : B ⊆ S_i := Finset.erase_subset _ _
  have hB_card : B.card = n - 2 := by
    rw [Finset.card_erase_of_mem hj₀S, hSi_card]
    omega
  have hj₀_ne : j₀ ≠ i := (Finset.mem_erase.mp hj₀S).1
  have hj₀_notB : j₀ ∉ B := Finset.notMem_erase _ _
  have hj₀_eq : S_i \ B = {j₀} := by
    ext x
    simp only [B, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, hnot⟩
      by_contra hxj₀
      exact hnot ⟨hxj₀, hxS⟩
    · rintro rfl
      exact ⟨hj₀S, fun h ↦ h.1 rfl⟩
  have hj₀_in_B :
      (w j₀).1 ∈ Submodule.span K ((fun r ↦ (w r).1) '' (B : Set (Fin n))) := by
    have himg_eq :
        ((fun r : S_i ↦ (w r.1).1) '' (Set.univ \ {⟨j₀, hj₀S⟩})) =
          ((fun r ↦ (w r).1) '' (B : Set (Fin n))) := by
      ext x
      simp only [B, Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
        true_and, Subtype.exists, Finset.mem_coe, Finset.mem_erase]
      constructor
      · rintro ⟨r, hrS, hrj₀, rfl⟩
        exact ⟨r, ⟨fun h ↦ hrj₀ (Subtype.ext h), hrS⟩, rfl⟩
      · rintro ⟨r, ⟨hrj₀, hrS⟩, rfl⟩
        exact ⟨r, hrS, fun h ↦ hrj₀ (congrArg Subtype.val h), rfl⟩
    rwa [himg_eq] at hj₀_mem
  have hB_span :
      Submodule.span K ((fun r ↦ (w r).1) '' (B : Set (Fin n))) = Q := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨r, hrB, rfl⟩
      have hrS : r ∈ S_i := hB_sub (Finset.mem_coe.mp hrB)
      exact Submodule.subset_span
        (mem_puncturedPosSection_iff.mpr ⟨r, (Finset.mem_erase.mp hrS).1, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ hx
      rcases mem_puncturedPosSection_iff.mp hx with ⟨r, hri, rfl⟩
      by_cases hrj₀ : r = j₀
      · subst hrj₀; exact hj₀_in_B
      · have hrB : r ∈ B :=
          Finset.mem_erase.mpr ⟨hrj₀, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩⟩
        exact Submodule.subset_span ⟨r, Finset.mem_coe.mpr hrB, rfl⟩
  have hB_ind : LinearIndependent K (fun r : B ↦ (w r.1).1) := by
    rw [linearIndependent_iff_notMem_span]
    intro r hr_mem
    have hspan_er :
        Submodule.span K ((fun u ↦ (w u).1) '' ((B.erase r.1 : Finset (Fin n)) : Set (Fin n))) =
          Q := by
      rw [← hB_span]
      apply le_antisymm
      · exact Submodule.span_mono
          (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
      · rw [Submodule.span_le]
        rintro _ ⟨u, huB, rfl⟩
        have huB' : u ∈ B := Finset.mem_coe.mp huB
        by_cases hur : u = r.1
        · subst hur
          refine Submodule.span_mono ?_ hr_mem
          rintro _ ⟨v, hv_ne, rfl⟩
          refine ⟨v.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, v.2⟩), rfl⟩
          intro hvr
          exact hv_ne.2 (Subtype.ext hvr)
        · exact Submodule.subset_span
            ⟨u, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hur, huB'⟩), rfl⟩
    have _ : FiniteDimensional K Q :=
      FiniteDimensional.span_of_finite K (finite_puncturedPosSection w i)
    have hle_er : Module.finrank K Q ≤ (B.erase r.1).card := by
      calc Module.finrank K Q
          = Module.finrank K (Submodule.span K
              ((fun u ↦ (w u).1) '' ((B.erase r.1 : Finset (Fin n)) : Set (Fin n)))) := by
            rw [hspan_er]
        _ ≤ (((fun u ↦ (w u).1) ''
              ((B.erase r.1 : Finset (Fin n)) : Set (Fin n))).toFinset).card :=
            finrank_span_le_card _
        _ = ((B.erase r.1).image (fun u ↦ (w u).1)).card := by
            congr 1; ext x; simp [and_comm]
        _ ≤ (B.erase r.1).card := Finset.card_image_le
    rw [Finset.card_erase_of_mem r.2, hB_card] at hle_er
    have hrB : r.1 ∈ B := r.2
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨r.1, hrB⟩
    omega
  have hj₀_1_mem : (w j₀).1 ∈ Q := by
    rw [← hB_span]; exact hj₀_in_B
  exact ⟨B, j₀, hB_sub, hB_card, hB_ind, hB_span, hj₀_eq, hj₀_ne, hj₀_notB, hj₀_1_mem⟩

lemma mem_span_erase_of_notMem_span_gij {n : ℕ} (w : Fin n → V × V)
    {i j₀ t : Fin n} {B : Finset (Fin n)} (hB_sub : B ⊆ Finset.univ.erase i)
    (hB_card : B.card = n - 2)
    (hB_ind : LinearIndependent K (fun r : B ↦ (w r.1).1))
    (hB_span : Submodule.span K ((fun r ↦ (w r).1) '' (B : Set (Fin n))) =
      Submodule.span K (puncturedPosSection w i))
    (hj₀_eq : Finset.univ.erase i \ B = {j₀})
    (htB : t ∈ B)
    (ht_not : (w t).1 ∉ Submodule.span K ((fun s ↦ (w s).1) '' {s | s ≠ i ∧ s ≠ t})) :
    (w j₀).1 ∈ Submodule.span K
      ((fun s ↦ (w s).1) '' ((B.erase t : Finset (Fin n)) : Set (Fin n))) := by
  classical
  by_contra hj₀_not
  set Q := Submodule.span K (puncturedPosSection w i)
  set G0 : Set V := (fun s ↦ (w s).1) '' ((B.erase t : Finset (Fin n)) : Set (Fin n))
  have hG0_fin : G0.Finite := Set.toFinite G0
  have hG0_dim : Module.finrank K (Submodule.span K G0) = n - 3 := by
    have hlin_er : LinearIndependent K (fun r : B.erase t ↦ (w r.1).1) :=
      hB_ind.comp (fun r : B.erase t ↦ (⟨r.1, Finset.mem_of_mem_erase r.2⟩ : B))
        (fun a b (h : (⟨a.1, Finset.mem_of_mem_erase a.2⟩ : B) =
          ⟨b.1, Finset.mem_of_mem_erase b.2⟩) ↦
          Subtype.ext (congrArg (Subtype.val : B → Fin n) h))
    have hrange_er : Set.range (fun r : B.erase t ↦ (w r.1).1) = G0 := by
      ext x; simp [G0, and_comm]
    have hfin1 := finrank_span_eq_card hlin_er
    rw [hrange_er, Fintype.card_coe, Finset.card_erase_of_mem htB, hB_card] at hfin1
    exact hfin1
  have hins_eq : insert (w j₀).1 G0 = (fun s ↦ (w s).1) '' {s | s ≠ i ∧ s ≠ t} := by
    ext x
    simp only [Set.mem_insert_iff, G0, Set.mem_image, Finset.mem_coe, Finset.mem_erase,
      Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨s, ⟨hst, hsB⟩, rfl⟩)
      · have hj₀_sdiff : j₀ ∈ Finset.univ.erase i \ B := by simp [hj₀_eq]
        have hj₀_ne : j₀ ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hj₀_sdiff).1).1
        have hj₀_notB : j₀ ∉ B := (Finset.mem_sdiff.mp hj₀_sdiff).2
        exact ⟨j₀, ⟨hj₀_ne, fun h ↦ hj₀_notB (h ▸ htB)⟩, rfl⟩
      · exact ⟨s, ⟨(Finset.mem_erase.mp (hB_sub hsB)).1, hst⟩, rfl⟩
    · rintro ⟨s, ⟨hsi, hst⟩, rfl⟩
      by_cases hsB : s ∈ B
      · exact Or.inr ⟨s, ⟨hst, hsB⟩, rfl⟩
      · have hs_sdiff : s ∈ Finset.univ.erase i \ B :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hsi, Finset.mem_univ s⟩, hsB⟩
        rw [hj₀_eq, Finset.mem_singleton] at hs_sdiff
        exact Or.inl (by simp [hs_sdiff])
  have hspan_le_Q : Submodule.span K ((fun s ↦ (w s).1) '' {s | s ≠ i ∧ s ≠ t}) ≤ Q := by
    rw [Submodule.span_le]
    rintro _ ⟨s, ⟨hsi, _⟩, rfl⟩
    exact Submodule.subset_span (mem_puncturedPosSection_iff.mpr ⟨s, hsi, rfl⟩)
  have _ : FiniteDimensional K Q :=
    FiniteDimensional.span_of_finite K (finite_puncturedPosSection w i)
  have hQ_dim : Module.finrank K Q = n - 2 := by
    have hrange_B : Set.range (fun r : B ↦ (w r.1).1) =
        (fun r ↦ (w r).1) '' (B : Set (Fin n)) := by ext x; simp
    have hfin := finrank_span_eq_card hB_ind
    rw [hrange_B, hB_span, Fintype.card_coe, hB_card] at hfin
    exact hfin
  have hdim_g : Module.finrank K
      (Submodule.span K ((fun s ↦ (w s).1) '' {s | s ≠ i ∧ s ≠ t})) = n - 2 := by
    rw [← hins_eq, finrank_span_insert_of_notMem hG0_fin hj₀_not, hG0_dim]
    have hn3 : 3 ≤ n := by have := Finset.card_pos.mpr ⟨t, htB⟩; omega
    omega
  have heq_Q : Submodule.span K ((fun s ↦ (w s).1) '' {s | s ≠ i ∧ s ≠ t}) = Q :=
    Submodule.eq_of_le_of_finrank_eq hspan_le_Q (hdim_g.trans hQ_dim.symm)
  apply ht_not
  rw [heq_Q]
  exact Submodule.subset_span
    (mem_puncturedPosSection_iff.mpr ⟨t, (Finset.mem_erase.mp (hB_sub htB)).1, rfl⟩)

lemma exists_replacePos_out_subsingleton {n : ℕ} (w : Fin n → V × V)
    {i j j' : Fin n} (hji : j ≠ i)
    (hj1_notMem_gij : (w j).1 ∉ Submodule.span K ((fun r ↦ (w r).1) '' {r | r ≠ i ∧ r ≠ j}))
    (hj2_notMem_Q : (w j).2 ∉ Submodule.span K (puncturedPosSection w i))
    (hj'2_notMem_Q : (w j').2 ∉ Submodule.span K (puncturedPosSection w i)) :
    Set.Subsingleton
      {c : K | (w j').2 ∈ Submodule.span K (puncturedPosSection (replacePos K w j c) i)} := by
  intro c₁ hc₁ c₂ hc₂
  set Q : Submodule K V := Submodule.span K (puncturedPosSection w i)
  set g_ij : Set V := (fun r ↦ (w r).1) '' {r | r ≠ i ∧ r ≠ j}
  have hg_i_eq : puncturedPosSection w i = insert (w j).1 g_ij :=
    puncturedPosSection_eq_insert_of_ne w hji
  have hj1_Q : (w j).1 ∈ Q := by
    rw [show Q = Submodule.span K (puncturedPosSection w i) from rfl, hg_i_eq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hg_ij_le_Q : Submodule.span K g_ij ≤ Q := by
    rw [show Q = Submodule.span K (puncturedPosSection w i) from rfl, hg_i_eq]
    exact Submodule.span_mono (Set.subset_insert _ _)
  have hex_rep : ∀ c : K,
      (w j').2 ∈ Submodule.span K (puncturedPosSection (replacePos K w j c) i) →
      ∃ a : K, ∃ y ∈ Submodule.span K g_ij,
        a ≠ 0 ∧ (w j').2 = a • ((w j).1 + c • (w j).2) + y := by
    intro c hc
    rw [puncturedPosSection_replacePos_eq_insert_of_ne K w hji c,
      Submodule.mem_span_insert] at hc
    rcases hc with ⟨a, y, hy, h_eq⟩
    refine ⟨a, y, hy, ?_, h_eq⟩
    intro ha0
    rw [ha0, zero_smul, zero_add] at h_eq
    exact hj'2_notMem_Q (h_eq ▸ hg_ij_le_Q hy)
  rcases hex_rep c₁ hc₁ with ⟨a₁, y₁, hy₁, ha₁, h_eq₁⟩
  rcases hex_rep c₂ hc₂ with ⟨a₂, y₂, hy₂, ha₂, h_eq₂⟩
  have hdiff_1 : (a₁ - a₂) • (w j).1 =
      (y₂ - y₁) + (a₂ * c₂ - a₁ * c₁) • (w j).2 := by
    have h0 : a₁ • ((w j).1 + c₁ • (w j).2) + y₁ = a₂ • ((w j).1 + c₂ • (w j).2) + y₂ :=
      h_eq₁.symm.trans h_eq₂
    calc (a₁ - a₂) • (w j).1
        = (a₁ • ((w j).1 + c₁ • (w j).2) + y₁) - (a₂ • ((w j).1 + c₂ • (w j).2) + y₂) +
            (y₂ - y₁) + (a₂ * c₂ - a₁ * c₁) • (w j).2 := by
          simp only [sub_smul, smul_add, mul_smul]
          abel
      _ = (y₂ - y₁) + (a₂ * c₂ - a₁ * c₁) • (w j).2 := by
          rw [h0, sub_self, zero_add]
  have hcoeff2 : a₂ * c₂ - a₁ * c₁ = 0 := by
    by_contra hne_2
    have hmem2 : (a₂ * c₂ - a₁ * c₁) • (w j).2 ∈ Q := by
      have h1 : (a₁ - a₂) • (w j).1 - (y₂ - y₁) ∈ Q :=
        Submodule.sub_mem Q (Submodule.smul_mem Q (a₁ - a₂) hj1_Q)
          (hg_ij_le_Q (Submodule.sub_mem _ hy₂ hy₁))
      have heq2 : (a₁ - a₂) • (w j).1 - (y₂ - y₁) = (a₂ * c₂ - a₁ * c₁) • (w j).2 := by
        rw [hdiff_1]
        abel
      rwa [heq2] at h1
    have hj2_Q : (w j).2 ∈ Q := by
      have h := Submodule.smul_mem Q (a₂ * c₂ - a₁ * c₁)⁻¹ hmem2
      rw [inv_smul_smul₀ hne_2] at h
      exact h
    exact hj2_notMem_Q hj2_Q
  have ha_eq : a₁ = a₂ := by
    by_contra hne_a
    have hmem_s : (a₁ - a₂) • (w j).1 ∈ Submodule.span K g_ij := by
      rw [hdiff_1, hcoeff2, zero_smul, add_zero]
      exact Submodule.sub_mem _ hy₂ hy₁
    have h := Submodule.smul_mem (Submodule.span K g_ij) (a₁ - a₂)⁻¹ hmem_s
    rw [inv_smul_smul₀ (sub_ne_zero.mpr hne_a)] at h
    exact hj1_notMem_gij h
  subst ha_eq
  have hmul_eq : a₁ * c₁ = a₁ * c₂ := (sub_eq_zero.mp hcoeff2).symm
  exact mul_left_cancel₀ ha₁ hmul_eq

end ShearAvoidance

section IntendedDomainWitness

/-- Concrete valid widget of `4` nonzero pairs in `Fin 4 → ℚ`:
`p₀ = (e₀, e₀)`, `p₁ = (e₁, e₀)`, `p₂ = (e₁, e₁)`, `p₃ = (e₂, e₃)`. -/
def witnessFourRat : Fin 4 → (Fin 4 → ℚ) × (Fin 4 → ℚ) :=
  fun i ↦
    if i = 0 then (Pi.single 0 1, Pi.single 0 1)
    else if i = 1 then (Pi.single 1 1, Pi.single 0 1)
    else if i = 2 then (Pi.single 1 1, Pi.single 1 1)
    else (Pi.single 2 1, Pi.single 3 1)

@[simp]
private lemma witnessFourRat_zero :
    witnessFourRat 0 = (Pi.single 0 1, Pi.single 0 1) := rfl

@[simp]
private lemma witnessFourRat_one :
    witnessFourRat 1 = (Pi.single 1 1, Pi.single 0 1) := rfl

@[simp]
private lemma witnessFourRat_two :
    witnessFourRat 2 = (Pi.single 1 1, Pi.single 1 1) := rfl

@[simp]
private lemma witnessFourRat_three :
    witnessFourRat 3 = (Pi.single 2 1, Pi.single 3 1) := rfl

private lemma witnessFourRat_points_eq :
    points witnessFourRat =
      {Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1} := by
  ext x
  simp only [mem_points_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i <;>
      simp [witnessFourRat_zero, witnessFourRat_one, witnessFourRat_two,
        witnessFourRat_three] at hi ⊢ <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨1, Or.inl rfl⟩
    · exact ⟨3, Or.inl rfl⟩
    · exact ⟨3, Or.inr rfl⟩

private lemma isValid_witnessFourRat : IsValid ℚ witnessFourRat := by
  refine ⟨?_, ?_⟩
  · rw [isLegal_iff_forall_fullSection]
    intro ε
    let U : Set (Fin 4 → ℚ) :=
      {Pi.single 0 (1 : ℚ), Pi.single 1 (1 : ℚ), signPoint (witnessFourRat 3) (ε 3)}
    have hsub : Submodule.span ℚ (fullSectionSet witnessFourRat ε) ≤ Submodule.span ℚ U := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · change signPoint (witnessFourRat 0) (ε 0) ∈ Submodule.span ℚ U
        cases ε 0 <;> exact Submodule.subset_span (by simp [U, witnessFourRat_zero])
      · change signPoint (witnessFourRat 1) (ε 1) ∈ Submodule.span ℚ U
        cases ε 1 <;> exact Submodule.subset_span (by simp [U, witnessFourRat_one])
      · change signPoint (witnessFourRat 2) (ε 2) ∈ Submodule.span ℚ U
        cases ε 2 <;> exact Submodule.subset_span (by simp [U, witnessFourRat_two])
      · change signPoint (witnessFourRat 3) (ε 3) ∈ Submodule.span ℚ U
        exact Submodule.subset_span (by simp [U])
    have hle : Module.finrank ℚ (Submodule.span ℚ (fullSectionSet witnessFourRat ε)) ≤ 3 := by
      calc Module.finrank ℚ (Submodule.span ℚ (fullSectionSet witnessFourRat ε))
          ≤ Module.finrank ℚ (Submodule.span ℚ U) := Submodule.finrank_mono hsub
        _ ≤ U.toFinset.card := finrank_span_le_card _
        _ ≤ 3 := by
            simp only [U, Set.toFinset_insert, Set.toFinset_singleton]
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    simpa using Nat.add_le_add_right hle 1
  · have htop : (⊤ : Submodule ℚ (Fin 4 → ℚ)) ≤
        Submodule.span ℚ (points witnessFourRat) := by
      rw [top_le_iff, eq_top_iff]
      intro v _
      have hv :
          v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 +
            v 2 • Pi.single 2 1 + v 3 • Pi.single 3 1 := by
        ext j
        fin_cases j <;> simp
      rw [hv]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessFourRat_points_eq]; simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessFourRat_points_eq]; simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessFourRat_points_eq]; simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (by rw [witnessFourRat_points_eq]; simp))
    have hfin : Module.finrank ℚ (Submodule.span ℚ (points witnessFourRat)) = 4 := by
      have heq : Submodule.span ℚ (points witnessFourRat) = ⊤ := top_unique htop
      rw [heq, finrank_top, Module.finrank_pi]
      simp
    rw [isFull_def, Fintype.card_fin, hfin]

private lemma witnessFourRat_one_notMem_deficient :
    (1 : Fin 4) ∉ deficientPosIndices ℚ witnessFourRat := by
  rw [mem_deficientPosIndices_iff, Fintype.card_fin]
  have hmem0 : Pi.single 0 (1 : ℚ) ∈
      Submodule.span ℚ (puncturedPosSection witnessFourRat 1) :=
    Submodule.subset_span (mem_puncturedPosSection_iff.mpr ⟨0, by decide, rfl⟩)
  have hmem1 : Pi.single 1 (1 : ℚ) ∈
      Submodule.span ℚ (puncturedPosSection witnessFourRat 1) :=
    Submodule.subset_span (mem_puncturedPosSection_iff.mpr ⟨2, by decide, rfl⟩)
  have hmem2 : Pi.single 2 (1 : ℚ) ∈
      Submodule.span ℚ (puncturedPosSection witnessFourRat 1) :=
    Submodule.subset_span (mem_puncturedPosSection_iff.mpr ⟨3, by decide, rfl⟩)
  let f : (Fin 3 → ℚ) →ₗ[ℚ] Submodule.span ℚ (puncturedPosSection witnessFourRat 1) :=
    { toFun := fun v ↦
        ⟨v 0 • Pi.single 0 (1 : ℚ) + v 1 • Pi.single 1 (1 : ℚ) + v 2 • Pi.single 2 (1 : ℚ),
          Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1))
            (Submodule.smul_mem _ _ hmem2)⟩
      map_add' := fun u v ↦ by
        ext i
        simp [add_smul]
        ring
      map_smul' := fun c v ↦ by
        ext i
        simp [mul_smul] }
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hval : (f u).1 = (f v).1 := congrArg Subtype.val huv
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk] at hval
    ext i
    fin_cases i
    · simpa using congrFun hval 0
    · simpa using congrFun hval 1
    · simpa using congrFun hval 2
  have hge : 3 ≤ Module.finrank ℚ (Submodule.span ℚ (puncturedPosSection witnessFourRat 1)) := by
    have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
    rw [Module.finrank_pi] at hle
    simpa using hle
  omega

private lemma witnessFourRat_zero_mem_deficient :
    (0 : Fin 4) ∈ deficientPosIndices ℚ witnessFourRat := by
  rw [mem_deficientPosIndices_iff, Fintype.card_fin]
  let U : Set (Fin 4 → ℚ) := {Pi.single 1 (1 : ℚ), Pi.single 2 (1 : ℚ)}
  have hspan : Submodule.span ℚ (puncturedPosSection witnessFourRat 0) ≤ Submodule.span ℚ U := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe]
    rcases mem_puncturedPosSection_iff.mp hx with ⟨j, hjne, rfl⟩
    fin_cases j
    · exact (hjne rfl).elim
    · exact Submodule.subset_span (by simp [U, witnessFourRat_one])
    · exact Submodule.subset_span (by simp [U, witnessFourRat_two])
    · exact Submodule.subset_span (by simp [U, witnessFourRat_three])
  have hle : Module.finrank ℚ (Submodule.span ℚ (puncturedPosSection witnessFourRat 0)) ≤ 2 := by
    calc Module.finrank ℚ (Submodule.span ℚ (puncturedPosSection witnessFourRat 0))
        ≤ Module.finrank ℚ (Submodule.span ℚ U) := Submodule.finrank_mono hspan
      _ ≤ U.toFinset.card := finrank_span_le_card _
      _ ≤ 2 := by
          simp only [U, Set.toFinset_insert, Set.toFinset_singleton]
          exact le_trans (Finset.card_insert_le _ _) (by simp)
  omega

private lemma witnessFourRat_one_snd_notMem :
    (witnessFourRat 1).2 ∉ Submodule.span ℚ (puncturedPosSection witnessFourRat 0) := by
  intro hmem
  have hzero : ∀ x ∈ Submodule.span ℚ (puncturedPosSection witnessFourRat 0), x (0 : Fin 4) =
    0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rcases mem_puncturedPosSection_iff.mp hy with ⟨j, hjne, rfl⟩
      fin_cases j
      · exact (hjne rfl).elim
      · simp [witnessFourRat_one]
      · simp [witnessFourRat_two]
      · simp [witnessFourRat_three]
    · simp
    · intro a b _ _ ha hb
      simp [ha, hb]
    · intro c a _ ha
      simp [ha]
  have h0 := hzero _ hmem
  simp [witnessFourRat_one] at h0

/-- `witnessFourRat` is a non-degenerate valid widget of `4` nonzero pairs in `Fin 4 → ℚ`
jointly satisfying all hypotheses of `exists_replacePos_deficientPosCount_lt` (and
`exists_deficient_basis_data`) at `i = 0` and `j = 1`. -/
theorem witnessFourRat_replacePos_hypotheses :
    IsValid ℚ witnessFourRat ∧
      deficientPosCount ℚ witnessFourRat < 4 ∧
      (0 : Fin 4) ∈ deficientPosIndices ℚ witnessFourRat ∧
      (1 : Fin 4) ≠ 0 ∧
      (witnessFourRat 1).2 ∉ Submodule.span ℚ (puncturedPosSection witnessFourRat 0) ∧
      (witnessFourRat 1).1 ∈
        Submodule.span ℚ ((fun r ↦ (witnessFourRat r).1) '' {r | r ≠ 0 ∧ r ≠ 1}) := by
  have hcount : deficientPosCount ℚ witnessFourRat < 4 := by
    rw [deficientPosCount_def]
    have hss : deficientPosIndices ℚ witnessFourRat ⊂ Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro hEq
      exact witnessFourRat_one_notMem_deficient (hEq ▸ Finset.mem_univ 1)
    simpa using Finset.card_lt_card hss
  have hdep :
      (witnessFourRat 1).1 ∈
        Submodule.span ℚ ((fun r ↦ (witnessFourRat r).1) '' {r | r ≠ 0 ∧ r ≠ 1}) :=
    Submodule.subset_span ⟨2, ⟨by decide, by decide⟩, rfl⟩
  exact ⟨isValid_witnessFourRat, hcount, witnessFourRat_zero_mem_deficient,
    by decide, witnessFourRat_one_snd_notMem, hdep⟩

end IntendedDomainWitness

end Papers.arxiv_2208_03866
