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

public import Papers.arxiv_2208_03866.PerturbationAvoid

import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 4 Inductive Shear-Reduction Step

Case analysis for the inductive shear-perturbation reduction in Nathan Donagi,
*Valid Widgets Contain Legal Subwidgets* (`arXiv:2208.03866`, Section 4, lines 109–121).

## Main declarations

* `Papers.arxiv_2208_03866.exists_legal_subwidget_or_replacePos_step`: over an infinite field,
  any valid widget with `0 < deficientPosCount K w < n` either contains a legal subwidget or admits
  a shear-transformed valid widget preserving legality of every subwidget while strictly decreasing
  `deficientPosCount`.

## Source correspondence

* `main.tex`, Section 4 (`\section{Proof}`, lines 109–121).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03866

section ShearStep

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private lemma replacePos_snd {n : ℕ} (w : Fin n → V × V) (j r : Fin n) (c : K) :
    (replacePos K w j c r).2 = (w r).2 := by
  by_cases hrj : r = j
  · subst hrj; simp
  · simp [hrj]

private lemma exists_replacePos_step_case2 [Infinite K] {n : ℕ} (u : Fin n → V × V)
    (hu_val : IsValid K u) (hu_na : deficientPosCount K u < n)
    {i j₀ j : Fin n} (hu_hi : i ∈ deficientPosIndices K u)
    {B : Finset (Fin n)} (hB_sub : B ⊆ Finset.univ.erase i)
    (hj1_indep : (u j).1 ∉ Submodule.span K ((fun r ↦ (u r).1) '' {r | r ≠ i ∧ r ≠ j}))
    (hB_span : Submodule.span K ((fun r ↦ (u r).1) '' (B : Set (Fin n))) =
      Submodule.span K (puncturedPosSection u i))
    (hj₀_eq : Finset.univ.erase i \ B = {j₀}) (hj₀_ne : j₀ ≠ i) (hj₀_notB : j₀ ∉ B)
    (hj₀_2 : (u j₀).2 ∈ Submodule.span K (puncturedPosSection u i))
    (hjB : j ∈ B) (hj2_notMem : (u j).2 ∉ Submodule.span K (puncturedPosSection u i))
    (hj₀1_in_er : (u j₀).1 ∈ Submodule.span K
      ((fun r ↦ (u r).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n))))
    (hj₀2_not_er : (u j₀).2 ∉ Submodule.span K
      ((fun r ↦ (u r).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n)))) :
    ∃ (j₁ : Fin n) (c₁ : K) (j₂ : Fin n) (c₂ : K),
      IsValid K (replacePos K (replacePos K u j₁ c₁) j₂ c₂) ∧
      deficientPosCount K (replacePos K (replacePos K u j₁ c₁) j₂ c₂) <
        deficientPosCount K u := by
  classical
  set Q : Submodule K V := Submodule.span K (puncturedPosSection u i)
  have hji : j ≠ i := (Finset.mem_erase.mp (hB_sub hjB)).1
  rcases exists_replacePos_avoiding K u hu_val hu_na j Set.finite_empty with
    ⟨c, hc0, _, hu'_val, _, hu'_le, hu'_na⟩
  set u' := replacePos K u j c
  set g_ij_u : Set V := (fun r ↦ (u r).1) '' {r | r ≠ i ∧ r ≠ j}
  have hg_ij_u_fin : g_ij_u.Finite := Set.toFinite g_ij_u
  have hg_i_u_eq : puncturedPosSection u i = insert (u j).1 g_ij_u :=
    puncturedPosSection_eq_insert_of_ne u hji
  have hj1_Q : (u j).1 ∈ Q := by
    rw [show Q = Submodule.span K (puncturedPosSection u i) from rfl, hg_i_u_eq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hg_ij_le_Q : Submodule.span K g_ij_u ≤ Q := by
    rw [show Q = Submodule.span K (puncturedPosSection u i) from rfl, hg_i_u_eq]
    exact Submodule.span_mono (Set.subset_insert _ _)
  have hv_new_notMem_gij : (u j).1 + c • (u j).2 ∉ Submodule.span K g_ij_u := by
    intro hmem
    have hmemQ : (u j).1 + c • (u j).2 ∈ Q := hg_ij_le_Q hmem
    have hsmul : c • (u j).2 ∈ Q := by
      have hsub := Submodule.sub_mem _ hmemQ hj1_Q
      simpa using hsub
    have hj2Q : (u j).2 ∈ Q := by
      have h := Submodule.smul_mem Q c⁻¹ hsmul
      rw [inv_smul_smul₀ hc0] at h
      exact h
    exact hj2_notMem hj2Q
  have hi' : i ∈ deficientPosIndices K u' := by
    simp only [mem_deficientPosIndices_iff, Fintype.card_fin] at hu_hi ⊢
    change Module.finrank K Q + 1 < n at hu_hi
    have hdim_c :
        Module.finrank K (Submodule.span K (puncturedPosSection u' i)) =
          Module.finrank K (Submodule.span K g_ij_u) + 1 := by
      dsimp only [u']
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K u hji c]
      exact finrank_span_insert_of_notMem hg_ij_u_fin hv_new_notMem_gij
    have hdim_q' :
        Module.finrank K Q = Module.finrank K (Submodule.span K g_ij_u) + 1 := by
      rw [show Q = Submodule.span K (puncturedPosSection u i) from rfl, hg_i_u_eq]
      exact finrank_span_insert_of_notMem hg_ij_u_fin hj1_indep
    omega
  have hj₀1_dep' :
      (u' j₀).1 ∈ Submodule.span K ((fun r ↦ (u' r).1) '' {r | r ≠ i ∧ r ≠ j₀}) := by
    have hj₀_ne_j : j₀ ≠ j := fun h ↦ hj₀_notB (h ▸ hjB)
    have heq_j₀ : (u' j₀).1 = (u j₀).1 := by dsimp only [u']; simp [hj₀_ne_j]
    rw [heq_j₀]
    refine Submodule.span_mono ?_ hj₀1_in_er
    rintro _ ⟨r, hr_er, rfl⟩
    have hr_er' : r ∈ B.erase j := Finset.mem_coe.mp hr_er
    have hrj : r ≠ j := Finset.ne_of_mem_erase hr_er'
    have hrB : r ∈ B := Finset.mem_of_mem_erase hr_er'
    have hri : r ≠ i := (Finset.mem_erase.mp (hB_sub hrB)).1
    have hrj₀ : r ≠ j₀ := fun h ↦ hj₀_notB (h ▸ hrB)
    exact ⟨r, ⟨hri, hrj₀⟩, by dsimp only [u']; simp [hrj]⟩
  have hj₀2_notMem' : (u' j₀).2 ∉ Submodule.span K (puncturedPosSection u' i) := by
    rw [replacePos_snd]
    set G0 : Set V :=
      (fun r ↦ (u r).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n))
    have hG0_le_Q : Submodule.span K G0 ≤ Q := by
      rw [← hB_span]
      exact Submodule.span_mono
        (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have hqi_le : Submodule.span K (puncturedPosSection u' i) ≤
        Submodule.span K (insert ((u j).1 + c • (u j).2) G0) := by
      dsimp only [u']
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K u hji c, Submodule.span_le]
      rintro _ (rfl | ⟨r, ⟨hri, hrj⟩, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · by_cases hrB : r ∈ B
        · refine Submodule.subset_span (Set.mem_insert_of_mem _ ?_)
          exact ⟨r, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hrj, hrB⟩), rfl⟩
        · have hrS : r ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
          have hr_eq : r = j₀ := by
            have hmem' : r ∈ Finset.univ.erase i \ B :=
              Finset.mem_sdiff.mpr ⟨hrS, hrB⟩
            rw [hj₀_eq, Finset.mem_singleton] at hmem'
            exact hmem'
          subst hr_eq
          exact Submodule.span_mono (Set.subset_insert _ _) hj₀1_in_er
    intro hmem
    have hmem1 := hqi_le hmem
    rw [Submodule.mem_span_insert] at hmem1
    rcases hmem1 with ⟨a, y, hy, h_eq⟩
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul, zero_add] at h_eq
      exact hj₀2_not_er (h_eq ▸ hy)
    · have hyQ : y ∈ Q := hG0_le_Q hy
      have hsmul : (a * c) • (u j).2 ∈ Q := by
        have hsub := Submodule.sub_mem _ (Submodule.sub_mem _ hj₀_2 hyQ)
          (Submodule.smul_mem Q a hj1_Q)
        have heq : (u j₀).2 - y - a • (u j).1 = (a * c) • (u j).2 := by
          rw [h_eq, smul_add, mul_smul]
          abel
        rwa [heq] at hsub
      have hj2Q : (u j).2 ∈ Q := by
        have h := Submodule.smul_mem Q (a * c)⁻¹ hsmul
        rw [inv_smul_smul₀ (mul_ne_zero ha0 hc0)] at h
        exact h
      exact hj2_notMem hj2Q
  rcases exists_replacePos_deficientPosCount_lt K u' hu'_val hu'_na hi' hj₀_ne
    hj₀2_notMem' hj₀1_dep' with ⟨c', hu''_val, hu''_lt⟩
  exact ⟨j, c, j₀, c', hu''_val, lt_of_lt_of_le hu''_lt hu'_le⟩

private lemma exists_replacePos_step_case3_increase [Infinite K] {n : ℕ} (u : Fin n → V × V)
    (hu_val : IsValid K u) (hu_na : deficientPosCount K u < n)
    {i j₀ r j : Fin n}
    [∀ w : Fin n → V × V,
      DecidablePred fun t ↦ (w t).2 ∉ Submodule.span K (puncturedPosSection w i)]
    (hu_hi : i ∈ deficientPosIndices K u)
    {B B_out : Finset (Fin n)} (hB_sub : B ⊆ Finset.univ.erase i) (hB_card : B.card = n - 2)
    (hBout_def : B_out = B.filter (fun t ↦ (u t).2 ∉ Submodule.span K (puncturedPosSection u i)))
    (hj1_indep : (u j).1 ∉ Submodule.span K ((fun t ↦ (u t).1) '' {t | t ≠ i ∧ t ≠ j}))
    (hB_span : Submodule.span K ((fun t ↦ (u t).1) '' (B : Set (Fin n))) =
      Submodule.span K (puncturedPosSection u i))
    (hj₀_eq : Finset.univ.erase i \ B = {j₀})
    (hj₀_2 : (u j₀).2 ∈ Submodule.span K (puncturedPosSection u i))
    (hj₀1_in_er : (u j₀).1 ∈ Submodule.span K
      ((fun s ↦ (u s).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n))))
    (hrB : r ∈ B) (hr_not_Bout : r ∉ B_out)
    (hjBout : j ∈ B_out)
    (hr2_not_er : (u r).2 ∉ Submodule.span K
      ((fun t ↦ (u t).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n)))) :
    ∃ (j₁ : Fin n) (c₁ : K),
      IsValid K (replacePos K u j₁ c₁) ∧
      deficientPosCount K (replacePos K u j₁ c₁) ≤ deficientPosCount K u ∧
      deficientPosCount K (replacePos K u j₁ c₁) < n ∧
      i ∈ deficientPosIndices K (replacePos K u j₁ c₁) ∧
      (n - 2) - ((Finset.univ.erase i).filter (fun t ↦
        (replacePos K u j₁ c₁ t).2 ∉
          Submodule.span K (puncturedPosSection (replacePos K u j₁ c₁) i))).card <
        (n - 2) - ((Finset.univ.erase i).filter (fun t ↦
          (u t).2 ∉ Submodule.span K (puncturedPosSection u i))).card := by
  set Q : Submodule K V := Submodule.span K (puncturedPosSection u i)
  have hdim_q_ge : n ≤ Module.finrank K Q + 2 :=
    finrank_puncturedPosSection_ge_of_not_all_deficient K u hu_na i
  have hr2_Q : (u r).2 ∈ Q := by
    by_contra hnot
    apply hr_not_Bout
    rw [hBout_def]
    exact Finset.mem_filter.mpr ⟨hrB, by simpa [Q] using hnot⟩
  have hjBout' : j ∈ B.filter (fun t ↦ (u t).2 ∉ Q) := by rwa [← hBout_def]
  have hjB : j ∈ B := (Finset.mem_filter.mp hjBout').1
  have hj2_notMem : (u j).2 ∉ Q := (Finset.mem_filter.mp hjBout').2
  have hji : j ≠ i := (Finset.mem_erase.mp (hB_sub hjB)).1
  set S_bad : Set K := ⋃ j' ∈ B_out.erase j,
    {c : K | (u j').2 ∈ Submodule.span K (puncturedPosSection (replacePos K u j c) i)}
  have hS_bad : S_bad.Finite := by
    refine (Finset.finite_toSet _).biUnion ?_
    intro j' hj'
    have hj'Bout : j' ∈ B_out := Finset.mem_of_mem_erase hj'
    have hj'Bout' : j' ∈ B.filter (fun t ↦ (u t).2 ∉ Q) := by rwa [← hBout_def]
    have hj'2_notMem : (u j').2 ∉ Submodule.span K (puncturedPosSection u i) :=
      (Finset.mem_filter.mp hj'Bout').2
    exact (exists_replacePos_out_subsingleton K u hji hj1_indep hj2_notMem hj'2_notMem).finite
  rcases exists_replacePos_avoiding K u hu_val hu_na j hS_bad with
    ⟨c, hc0, hc_not_S, hu'_val, _, hu'_le, hu'_na⟩
  set u' := replacePos K u j c
  set g_ij_u : Set V := (fun t ↦ (u t).1) '' {t | t ≠ i ∧ t ≠ j}
  have hg_ij_u_fin : g_ij_u.Finite := Set.toFinite g_ij_u
  have hg_i_u_eq : puncturedPosSection u i = insert (u j).1 g_ij_u :=
    puncturedPosSection_eq_insert_of_ne u hji
  have hj1_Q : (u j).1 ∈ Q := by
    rw [show Q = Submodule.span K (puncturedPosSection u i) from rfl, hg_i_u_eq]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hg_ij_le_Q : Submodule.span K g_ij_u ≤ Q := by
    rw [show Q = Submodule.span K (puncturedPosSection u i) from rfl, hg_i_u_eq]
    exact Submodule.span_mono (Set.subset_insert _ _)
  have hv_new_notMem_gij : (u j).1 + c • (u j).2 ∉ Submodule.span K g_ij_u := by
    intro hmem
    have hmemQ : (u j).1 + c • (u j).2 ∈ Q := hg_ij_le_Q hmem
    have hsmul : c • (u j).2 ∈ Q := by
      have hsub := Submodule.sub_mem _ hmemQ hj1_Q
      simpa using hsub
    have hj2Q : (u j).2 ∈ Q := by
      have h := Submodule.smul_mem Q c⁻¹ hsmul
      rw [inv_smul_smul₀ hc0] at h
      exact h
    exact hj2_notMem hj2Q
  have hi' : i ∈ deficientPosIndices K u' := by
    simp only [mem_deficientPosIndices_iff, Fintype.card_fin] at hu_hi ⊢
    change Module.finrank K Q + 1 < n at hu_hi
    have hdim_c :
        Module.finrank K (Submodule.span K (puncturedPosSection u' i)) =
          Module.finrank K (Submodule.span K g_ij_u) + 1 := by
      dsimp only [u']
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K u hji c]
      exact finrank_span_insert_of_notMem hg_ij_u_fin hv_new_notMem_gij
    have hdim_q' :
        Module.finrank K Q = Module.finrank K (Submodule.span K g_ij_u) + 1 := by
      rw [show Q = Submodule.span K (puncturedPosSection u i) from rfl, hg_i_u_eq]
      exact finrank_span_insert_of_notMem hg_ij_u_fin hj1_indep
    omega
  set Q' : Submodule K V := Submodule.span K (puncturedPosSection u' i)
  have hj2_notMem_Q' : (u' j).2 ∉ Q' := by
    rw [replacePos_snd]
    intro hmem
    dsimp only [Q', u'] at hmem
    rw [puncturedPosSection_replacePos_eq_insert_of_ne K u hji c,
      Submodule.mem_span_insert] at hmem
    rcases hmem with ⟨a, y, hy, h_eq⟩
    have hyQ : y ∈ Q := hg_ij_le_Q hy
    have heq_s : (1 - a * c) • (u j).2 = a • (u j).1 + y := by
      have h1 : (u j).2 - a • (c • (u j).2) = a • (u j).1 + y := by
        rw [sub_eq_iff_eq_add]
        conv_lhs => rw [h_eq]
        rw [smul_add]
        abel
      calc (1 - a * c) • (u j).2
          = (u j).2 - a • (c • (u j).2) := by rw [sub_smul, one_smul, mul_smul]
        _ = a • (u j).1 + y := h1
    have hsmul : (1 - a * c) • (u j).2 ∈ Q := by
      rw [heq_s]
      exact Submodule.add_mem Q (Submodule.smul_mem Q a hj1_Q) hyQ
    have hac1 : 1 - a * c = 0 := by
      by_contra hne1
      have hj2Q : (u j).2 ∈ Q := by
        have h := Submodule.smul_mem Q (1 - a * c)⁻¹ hsmul
        rw [inv_smul_smul₀ hne1] at h
        exact h
      exact hj2_notMem hj2Q
    have ha0 : a ≠ 0 := by
      intro ha0; rw [ha0, zero_mul, sub_zero] at hac1; exact one_ne_zero hac1
    have hy_eq : y = (-a) • (u j).1 := by
      have h0 : a • (u j).1 + y = 0 := by
        rw [← heq_s, hac1, zero_smul]
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_right h0
    have hj1_gij : (u j).1 ∈ Submodule.span K g_ij_u := by
      have h := Submodule.smul_mem (Submodule.span K g_ij_u) (-a)⁻¹ (hy_eq ▸ hy)
      rw [inv_smul_smul₀ (neg_ne_zero.mpr ha0)] at h
      exact h
    exact hj1_indep hj1_gij
  have hr2_notMem_Q' : (u' r).2 ∉ Q' := by
    rw [replacePos_snd]
    set G0 : Set V :=
      (fun t ↦ (u t).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n))
    have hG0_le_Q : Submodule.span K G0 ≤ Q := by
      rw [← hB_span]
      exact Submodule.span_mono
        (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
    have hqi_le : Q' ≤ Submodule.span K (insert ((u j).1 + c • (u j).2) G0) := by
      dsimp only [Q', u']
      rw [puncturedPosSection_replacePos_eq_insert_of_ne K u hji c, Submodule.span_le]
      rintro _ (rfl | ⟨t, ⟨hti, htj⟩, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · by_cases htB : t ∈ B
        · refine Submodule.subset_span (Set.mem_insert_of_mem _ ?_)
          exact ⟨t, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨htj, htB⟩), rfl⟩
        · have htS : t ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨hti, Finset.mem_univ t⟩
          have ht_eq : t = j₀ := by
            have hmem' : t ∈ Finset.univ.erase i \ B :=
              Finset.mem_sdiff.mpr ⟨htS, htB⟩
            rw [hj₀_eq, Finset.mem_singleton] at hmem'
            exact hmem'
          subst ht_eq
          exact Submodule.span_mono (Set.subset_insert _ _) hj₀1_in_er
    intro hmem
    have hmem1 := hqi_le hmem
    rw [Submodule.mem_span_insert] at hmem1
    rcases hmem1 with ⟨a, y, hy, h_eq⟩
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul, zero_add] at h_eq
      exact hr2_not_er (h_eq ▸ hy)
    · have hyQ : y ∈ Q := hG0_le_Q hy
      have hsmul : (a * c) • (u j).2 ∈ Q := by
        have hsub := Submodule.sub_mem _ (Submodule.sub_mem _ hr2_Q hyQ)
          (Submodule.smul_mem Q a hj1_Q)
        have heq : (u r).2 - y - a • (u j).1 = (a * c) • (u j).2 := by
          rw [h_eq, smul_add, mul_smul]
          abel
        rwa [heq] at hsub
      have hj2Q : (u j).2 ∈ Q := by
        have h := Submodule.smul_mem Q (a * c)⁻¹ hsmul
        rw [inv_smul_smul₀ (mul_ne_zero ha0 hc0)] at h
        exact h
      exact hj2_notMem hj2Q
  set F_out' := (Finset.univ.erase i).filter (fun t ↦ (u' t).2 ∉ Q')
  set F_out := (Finset.univ.erase i).filter (fun t ↦ (u t).2 ∉ Q)
  have hins_sub : insert r B_out ⊆ F_out' := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | htBout
    · exact Finset.mem_filter.mpr ⟨hB_sub hrB, hr2_notMem_Q'⟩
    · by_cases htj : t = j
      · subst htj
        exact Finset.mem_filter.mpr ⟨hB_sub hjB, hj2_notMem_Q'⟩
      · have ht_er : t ∈ B_out.erase j := Finset.mem_erase.mpr ⟨htj, htBout⟩
        have ht2_notMem : (u' t).2 ∉ Q' := by
          rw [replacePos_snd]
          intro hmem
          apply hc_not_S
          exact Set.mem_iUnion₂.mpr ⟨t, ht_er, hmem⟩
        have htBout' : t ∈ B.filter (fun s ↦ (u s).2 ∉ Q) := by rwa [← hBout_def]
        have htB : t ∈ B := (Finset.mem_filter.mp htBout').1
        exact Finset.mem_filter.mpr ⟨hB_sub htB, ht2_notMem⟩
  have hF_out'_card : B_out.card + 1 ≤ F_out'.card := by
    rw [← Finset.card_insert_of_notMem hr_not_Bout]
    exact Finset.card_le_card hins_sub
  have hF_out_card : B_out.card ≤ F_out.card := by
    refine Finset.card_le_card ?_
    intro t ht
    have ht' : t ∈ B.filter (fun s ↦ (u s).2 ∉ Q) := by rwa [← hBout_def]
    rcases Finset.mem_filter.mp ht' with ⟨htB, htQ⟩
    exact Finset.mem_filter.mpr ⟨hB_sub htB, htQ⟩
  have hBout_sub_B : B_out ⊆ B := by rw [hBout_def]; exact Finset.filter_subset _ _
  have hBout_lt : B_out.card < n - 2 := by
    rw [← hB_card]
    exact Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset hBout_sub_B).mpr ⟨r, hrB, hr_not_Bout⟩)
  have hF_out_le_Bout : F_out.card ≤ B_out.card := by
    rw [hBout_def]
    refine Finset.card_le_card ?_
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htS, htQ⟩
    have htj₀ : t ≠ j₀ := fun h ↦ htQ (h ▸ hj₀_2)
    have htB : t ∈ B := by
      by_contra ht_notB
      have hmem : t ∈ Finset.univ.erase i \ B := Finset.mem_sdiff.mpr ⟨htS, ht_notB⟩
      rw [hj₀_eq, Finset.mem_singleton] at hmem
      exact htj₀ hmem
    exact Finset.mem_filter.mpr ⟨htB, htQ⟩
  refine ⟨j, c, hu'_val, hu'_le, hu'_na, hi', ?_⟩
  change (n - 2) - F_out'.card < (n - 2) - F_out.card
  omega

private lemma isLegal_subwidget_replacePos_iff {n : ℕ} (u : Fin n → V × V)
    (j : Fin n) (c : K) (s : Finset (Fin n)) :
    IsLegal K (subwidget (replacePos K u j c) s) ↔ IsLegal K (subwidget u s) := by
  by_cases hjs : j ∈ s
  · have heq : subwidget (replacePos K u j c) s =
        replacePos K (subwidget u s) ⟨j, hjs⟩ c := by
      ext ⟨r, hrs⟩ : 1
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    rw [heq]
    exact isLegal_replacePos_iff K (subwidget u s) ⟨j, hjs⟩ c
  · have heq : subwidget (replacePos K u j c) s = subwidget u s := by
      ext ⟨r, hrs⟩ : 1
      have hrj : r ≠ j := fun h ↦ hjs (h ▸ hrs)
      simp [hrj]
    rw [heq]

/-- Over an infinite field, any valid widget `w` with `0 < deficientPosCount K w < n` either
contains a legal subwidget or admits a shear-transformed valid widget `w'` preserving legality
of every subwidget while strictly decreasing `deficientPosCount`
(Section 4, lines 109–121). -/
theorem exists_legal_subwidget_or_replacePos_step [Infinite K] {n : ℕ} (w : Fin n → V × V)
    (hw : IsValid K w)
    (hna : deficientPosCount K w < n) {i : Fin n} (hi : i ∈ deficientPosIndices K w) :
    (∃ s : Finset (Fin n), s.card < n ∧ IsLegal K (subwidget w s)) ∨
    (∃ w' : Fin n → V × V,
      IsValid K w' ∧
      (∀ s : Finset (Fin n), IsLegal K (subwidget w' s) ↔ IsLegal K (subwidget w s)) ∧
      deficientPosCount K w' < deficientPosCount K w) := by
  classical
  by_cases hleg : ∃ s : Finset (Fin n), s.card < n ∧ IsLegal K (subwidget w s)
  · exact Or.inl hleg
  · right
    push Not at hleg
    have hno_replace : ∀ (u : Fin n → V × V),
        (∀ s : Finset (Fin n), s.card < n → ¬ IsLegal K (subwidget u s)) →
        ∀ (j : Fin n) (c : K) (s : Finset (Fin n)), s.card < n →
          ¬ IsLegal K (subwidget (replacePos K u j c) s) := by
      intro u hu_no j c s hs h
      exact hu_no s hs ((isLegal_subwidget_replacePos_iff K u j c s).mp h)
    have hstep_slack : ∀ (m : ℕ) (u : Fin n → V × V),
        IsValid K u →
        (∀ s : Finset (Fin n), s.card < n → ¬ IsLegal K (subwidget u s)) →
        deficientPosCount K u < n →
        i ∈ deficientPosIndices K u →
        (n - 2) - ((Finset.univ.erase i).filter (fun r ↦
          (u r).2 ∉ Submodule.span K (puncturedPosSection u i))).card ≤ m →
        ∃ w' : Fin n → V × V,
          IsValid K w' ∧
          (∀ s : Finset (Fin n), IsLegal K (subwidget w' s) ↔ IsLegal K (subwidget u s)) ∧
          deficientPosCount K w' < deficientPosCount K u := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih_m =>
        intro u hu_val hu_no hu_na hu_hi hm_le
        rcases exists_deficient_basis_data K u hu_na hu_hi with
          ⟨B, j₀, hB_sub, hB_card, hB_ind, hB_span, hj₀_eq, hj₀_ne, hj₀_notB, hj₀_1_mem⟩
        set Q : Submodule K V := Submodule.span K (puncturedPosSection u i)
        have hdim_q_ge : n ≤ Module.finrank K Q + 2 :=
          finrank_puncturedPosSection_ge_of_not_all_deficient K u hu_na i
        have hdim_q_lt : Module.finrank K Q + 1 < n := by
          simpa [Q, mem_deficientPosIndices_iff] using hu_hi
        have hdim_q : Module.finrank K Q + 2 = n := by omega
        set C : Finset (Fin n) := (Finset.univ.erase i).filter (fun r ↦
          (u r).1 ∈ Submodule.span K ((fun s ↦ (u s).1) '' {s | s ≠ i ∧ s ≠ r}))
        by_cases hC_out : ∃ j ∈ C, (u j).2 ∉ Q
        · rcases hC_out with ⟨j, hjC, hj2_notMem⟩
          have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hjC).1).1
          have hj1_dep :
              (u j).1 ∈ Submodule.span K ((fun s ↦ (u s).1) '' {s | s ≠ i ∧ s ≠ j}) :=
            (Finset.mem_filter.mp hjC).2
          rcases exists_replacePos_deficientPosCount_lt K u hu_val hu_na hu_hi hji hj2_notMem
            hj1_dep with ⟨c, hw'_val, hw'_lt⟩
          exact ⟨replacePos K u j c, hw'_val, isLegal_subwidget_replacePos_iff K u j c, hw'_lt⟩
        · push Not at hC_out
          have hj₀_C : j₀ ∈ C := by
            refine Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩, ?_⟩
            rw [← hB_span] at hj₀_1_mem
            refine Submodule.span_mono ?_ hj₀_1_mem
            rintro _ ⟨r, hrB, rfl⟩
            have hrB' : r ∈ B := Finset.mem_coe.mp hrB
            have hri : r ≠ i := (Finset.mem_erase.mp (hB_sub hrB')).1
            have hrj₀ : r ≠ j₀ := fun h ↦ hj₀_notB (h ▸ hrB')
            exact ⟨r, ⟨hri, hrj₀⟩, rfl⟩
          have hj₀_2 : (u j₀).2 ∈ Q := hC_out j₀ hj₀_C
          set B_out : Finset (Fin n) := B.filter (fun r ↦ (u r).2 ∉ Q)
          have hBout_indep_gij : ∀ t ∈ B_out,
              (u t).1 ∉ Submodule.span K ((fun s ↦ (u s).1) '' {s | s ≠ i ∧ s ≠ t}) := by
            intro t htBout hdep
            have htB : t ∈ B := (Finset.mem_filter.mp htBout).1
            have ht2 : (u t).2 ∉ Q := (Finset.mem_filter.mp htBout).2
            have htC : t ∈ C := Finset.mem_filter.mpr ⟨hB_sub htB, hdep⟩
            exact ht2 (hC_out t htC)
          have hcase1 : ∀ t ∈ B_out, (u j₀).1 ∈ Submodule.span K
              ((fun s ↦ (u s).1) '' ((B.erase t : Finset (Fin n)) : Set (Fin n))) := by
            intro t htBout
            have htB : t ∈ B := (Finset.mem_filter.mp htBout).1
            exact mem_span_erase_of_notMem_span_gij K u hB_sub hB_card hB_ind hB_span hj₀_eq
              htB (hBout_indep_gij t htBout)
          have hBout_ne : B_out.Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hSi_card : (Finset.univ.erase i).card = n - 1 := by
              simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
            have hSi_lt : (Finset.univ.erase i).card < n := by omega
            apply hu_no (Finset.univ.erase i) hSi_lt
            intro S hS
            have hS_sub : S ⊆ (Q : Set V) := by
              rcases hS with ⟨I, ε, rfl⟩
              rintro _ ⟨r, _, rfl⟩
              have hri : r.1 ≠ i := (Finset.mem_erase.mp r.2).1
              have hr_both : (u r.1).1 ∈ Q ∧ (u r.1).2 ∈ Q := by
                by_cases hrB : r.1 ∈ B
                · have hr1 : (u r.1).1 ∈ Q := by
                    rw [← hB_span]
                    exact Submodule.subset_span ⟨r.1, Finset.mem_coe.mpr hrB, rfl⟩
                  have hr2 : (u r.1).2 ∈ Q := by
                    by_contra hnot
                    have hmem : r.1 ∈ B_out := Finset.mem_filter.mpr ⟨hrB, hnot⟩
                    simp [hemp] at hmem
                  exact ⟨hr1, hr2⟩
                · have hrS : r.1 ∈ Finset.univ.erase i :=
                    Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r.1⟩
                  have hr_eq : r.1 = j₀ := by
                    have hmem : r.1 ∈ Finset.univ.erase i \ B :=
                      Finset.mem_sdiff.mpr ⟨hrS, hrB⟩
                    rw [hj₀_eq, Finset.mem_singleton] at hmem
                    exact hmem
                  subst hr_eq
                  exact ⟨hj₀_1_mem, hj₀_2⟩
              simp only [subwidget_apply]
              cases ε r
              · exact hr_both.2
              · exact hr_both.1
            have _ : FiniteDimensional K Q :=
              FiniteDimensional.span_of_finite K (finite_puncturedPosSection u i)
            have hmono := Submodule.finrank_mono (Submodule.span_le.mpr hS_sub)
            rw [Fintype.card_coe, hSi_card]
            omega
          have hBout_card_pos : 1 ≤ B_out.card := Finset.card_pos.mpr hBout_ne
          have hBout_card_le : B_out.card ≤ n - 2 := by
            rw [← hB_card]
            exact Finset.card_le_card (Finset.filter_subset _ _)
          have hn3 : 3 ≤ n := by omega
          by_cases hcase2 : ∃ j ∈ B_out,
              (u j₀).2 ∉ Submodule.span K
                ((fun r ↦ (u r).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n)))
          · rcases hcase2 with ⟨j, hjBout, hj₀2_not_er⟩
            have hjB : j ∈ B := (Finset.mem_filter.mp hjBout).1
            have hj2_notMem : (u j).2 ∉ Q := (Finset.mem_filter.mp hjBout).2
            rcases exists_replacePos_step_case2 K u hu_val hu_na hu_hi hB_sub
              (hBout_indep_gij j hjBout) hB_span hj₀_eq hj₀_ne hj₀_notB hj₀_2 hjB
              hj2_notMem (hcase1 j hjBout) hj₀2_not_er with
              ⟨j₁, c₁, j₂, c₂, hw''_val, hw''_lt⟩
            exact ⟨replacePos K (replacePos K u j₁ c₁) j₂ c₂, hw''_val,
              fun s ↦
                (isLegal_subwidget_replacePos_iff K (replacePos K u j₁ c₁) j₂ c₂ s).trans
                  (isLegal_subwidget_replacePos_iff K u j₁ c₁ s),
              hw''_lt⟩
          · push Not at hcase2
            have hj₀1_in_B : (u j₀).1 ∈ Submodule.span K
                ((fun r ↦ (u r).1) '' (B : Set (Fin n))) := by
              rw [hB_span]; exact hj₀_1_mem
            have hj₀2_in_B : (u j₀).2 ∈ Submodule.span K
                ((fun r ↦ (u r).1) '' (B : Set (Fin n))) := by
              rw [hB_span]; exact hj₀_2
            set L_Q : Submodule K V := Submodule.span K
              ((fun r ↦ (u r).1) '' ((B \ B_out : Finset (Fin n)) : Set (Fin n)))
            have hj₀1_LQ : (u j₀).1 ∈ L_Q :=
              mem_span_sdiff_of_forall_mem_span_erase hB_ind hj₀1_in_B hcase1
            have hj₀2_LQ : (u j₀).2 ∈ L_Q :=
              mem_span_sdiff_of_forall_mem_span_erase hB_ind hj₀2_in_B hcase2
            set M_Q : Submodule K V := Submodule.span K
              (((fun r ↦ (u r).1) '' ((B \ B_out : Finset (Fin n)) : Set (Fin n))) ∪
               ((fun r ↦ (u r).2) '' ((B \ B_out : Finset (Fin n)) : Set (Fin n))))
            have hLQ_le_MQ : L_Q ≤ M_Q := Submodule.span_mono Set.subset_union_left
            have hMQ_le_Q : M_Q ≤ Q := by
              rw [Submodule.span_le]
              rintro x (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
              · have hrB : r ∈ B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hr)).1
                rw [← hB_span]
                exact Submodule.subset_span ⟨r, Finset.mem_coe.mpr hrB, rfl⟩
              · have hr_not : r ∉ B_out := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hr)).2
                have hrB : r ∈ B := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hr)).1
                by_contra hnot
                exact hr_not (Finset.mem_filter.mpr ⟨hrB, hnot⟩)
            have _ : FiniteDimensional K L_Q :=
              FiniteDimensional.span_of_finite K (Set.toFinite _)
            have hLQ_dim : Module.finrank K L_Q ≤ (B \ B_out).card := by
              calc Module.finrank K L_Q
                  ≤ (((fun r ↦ (u r).1) ''
                      ((B \ B_out : Finset (Fin n)) : Set (Fin n))).toFinset).card :=
                    finrank_span_le_card _
                _ = ((B \ B_out).image (fun r ↦ (u r).1)).card := by
                    congr 1; ext x; simp
                _ ≤ (B \ B_out).card := Finset.card_image_le
            by_cases hMQ_eq_LQ : M_Q = L_Q
            · set S_Q : Finset (Fin n) := insert j₀ (B \ B_out)
              have hj₀_not_diff : j₀ ∉ B \ B_out :=
                fun h ↦ hj₀_notB (Finset.mem_sdiff.mp h).1
              have hSQ_card : S_Q.card = (B \ B_out).card + 1 :=
                Finset.card_insert_of_notMem hj₀_not_diff
              have hSQ_sub : S_Q ⊆ Finset.univ.erase i := by
                intro s hs
                rcases Finset.mem_insert.mp hs with rfl | hs_diff
                · exact Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ s⟩
                · exact hB_sub (Finset.mem_sdiff.mp hs_diff).1
              have hSQ_lt : S_Q.card < n := by
                have hle_s : S_Q.card ≤ (Finset.univ.erase i).card :=
                  Finset.card_le_card hSQ_sub
                have hSi_card : (Finset.univ.erase i).card = n - 1 := by
                  simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                    Fintype.card_fin]
                omega
              exfalso
              apply hu_no S_Q hSQ_lt
              intro S hS
              have hS_sub : S ⊆ (M_Q : Set V) := by
                rcases hS with ⟨I, ε, rfl⟩
                rintro _ ⟨r, _, rfl⟩
                simp only [subwidget_apply]
                rcases Finset.mem_insert.mp r.2 with hrj₀ | hr_diff
                · rw [hrj₀]
                  cases ε r
                  · exact hLQ_le_MQ hj₀2_LQ
                  · exact hLQ_le_MQ hj₀1_LQ
                · cases ε r
                  · exact Submodule.subset_span
                      (Or.inr ⟨r.1, Finset.mem_coe.mpr hr_diff, rfl⟩)
                  · exact Submodule.subset_span
                      (Or.inl ⟨r.1, Finset.mem_coe.mpr hr_diff, rfl⟩)
              have _ : FiniteDimensional K M_Q := by rw [hMQ_eq_LQ]; infer_instance
              have hmono := Submodule.finrank_mono (Submodule.span_le.mpr hS_sub)
              rw [hMQ_eq_LQ] at hmono
              rw [Fintype.card_coe]
              omega
            · have hex_r : ∃ r ∈ B \ B_out, (u r).2 ∉ L_Q := by
                by_contra hall_LQ
                push Not at hall_LQ
                have hMQ_le_LQ : M_Q ≤ L_Q := by
                  rw [Submodule.span_le]
                  rintro _ (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
                  · exact Submodule.subset_span ⟨r, hr, rfl⟩
                  · exact hall_LQ r (Finset.mem_coe.mp hr)
                exact hMQ_eq_LQ (le_antisymm hMQ_le_LQ hLQ_le_MQ)
              rcases hex_r with ⟨r, hr_diff, hr2_not_LQ⟩
              have hrB : r ∈ B := (Finset.mem_sdiff.mp hr_diff).1
              have hr_not_Bout : r ∉ B_out := (Finset.mem_sdiff.mp hr_diff).2
              have hr2_Q : (u r).2 ∈ Q := by
                by_contra hnot
                exact hr_not_Bout (Finset.mem_filter.mpr ⟨hrB, hnot⟩)
              have hr2_in_B : (u r).2 ∈ Submodule.span K
                  ((fun t ↦ (u t).1) '' (B : Set (Fin n))) := by
                rw [hB_span]; exact hr2_Q
              have hex_j : ∃ j ∈ B_out, (u r).2 ∉ Submodule.span K
                  ((fun t ↦ (u t).1) '' ((B.erase j : Finset (Fin n)) : Set (Fin n))) := by
                by_contra hall_er
                push Not at hall_er
                exact hr2_not_LQ
                  (mem_span_sdiff_of_forall_mem_span_erase hB_ind hr2_in_B hall_er)
              rcases hex_j with ⟨j, hjBout, hr2_not_er⟩
              rcases exists_replacePos_step_case3_increase K u hu_val hu_na hu_hi hB_sub
                hB_card rfl (hBout_indep_gij j hjBout) hB_span hj₀_eq hj₀_2 (hcase1 j hjBout)
                hrB hr_not_Bout hjBout hr2_not_er with
                ⟨j₁, c₁, hu'_val, hu'_le, hu'_na, hi', hm_lt_base⟩
              have hm_lt :
                  (n - 2) - ((Finset.univ.erase i).filter (fun t ↦
                    (replacePos K u j₁ c₁ t).2 ∉
                      Submodule.span K
                        (puncturedPosSection (replacePos K u j₁ c₁) i))).card < m :=
                lt_of_lt_of_le hm_lt_base hm_le
              rcases ih_m _ hm_lt (replacePos K u j₁ c₁) hu'_val
                (hno_replace u hu_no j₁ c₁) hu'_na hi' (le_refl _) with
                ⟨w', hw'_val, hw'_iff, hw'_lt⟩
              exact ⟨w', hw'_val,
                fun s ↦ (hw'_iff s).trans (isLegal_subwidget_replacePos_iff K u j₁ c₁ s),
                lt_of_lt_of_le hw'_lt hu'_le⟩
    exact hstep_slack (n - 2) w hw hleg hna hi (Nat.sub_le _ _)

end ShearStep

end Papers.arxiv_2208_03866
