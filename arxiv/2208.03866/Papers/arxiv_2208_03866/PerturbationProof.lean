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

public import Papers.arxiv_2208_03866.PerturbationSupport

import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Section 4 Inductive Shear-Perturbation Reduction

Formalization of the Section 4 reduction argument from Nathan Donagi, *Valid Widgets Contain Legal
Subwidgets* (`arXiv:2208.03866`, Section 4, lines 109–127): hyperplane collapse at `k = 0` and the
inductive shear-perturbation proof of Theorem 1 over infinite ground fields `[Infinite K]`.

## Main declarations

* `Papers.arxiv_2208_03866.deficientPosCount_pos_of_isValid`: every valid widget has at least one
  deficient punctured positive section (`0 < deficientPosCount K w`).
* `Papers.arxiv_2208_03866.valid_exists_legal_subwidget_via_perturbation`: Donagi's inductive
  shear-perturbation proof of Theorem 1 over infinite ground fields.

## Source correspondence

* `main.tex`, Section 4 (`\section{Proof}`, lines 109–127):
  induction on the number `k` of deficient positive sections `g_i` and hyperplane collapse at
  `k = 0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03866

section FlipHelpers

variable {V : Type*}

private def flipSigns {ι : Type*} (w : ι → V × V) (ε : ι → Bool) : ι → V × V :=
  fun i ↦ if ε i then w i else ((w i).2, (w i).1)

private lemma points_flipSigns {ι : Type*} (w : ι → V × V) (ε : ι → Bool) :
    points (flipSigns w ε) = points w := by
  ext x
  simp only [mem_points_iff, flipSigns]
  constructor
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    by_cases hε : ε i <;> simp only [hε, ↓reduceIte] at h
    · exact h
    · rcases h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro ⟨i, h⟩
    refine ⟨i, ?_⟩
    by_cases hε : ε i <;> simp only [hε, ↓reduceIte]
    · exact h
    · rcases h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl

end FlipHelpers

section PerturbationReduction

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- For every valid widget `w`, at least one punctured positive section `gᵢ` spans a subspace of
dimension strictly less than `n - 1` (`0 < deficientPosCount K w`); otherwise all `gᵢ` would
span the same `(n - 1)`-dimensional hyperplane containing all points of `w`, contradicting
fullness (Section 4, line 125). -/
theorem deficientPosCount_pos_of_isValid {n : ℕ} {w : Fin n → V × V} (hw : IsValid K w) :
    0 < deficientPosCount K w := by
  by_contra h0
  have hzero : deficientPosCount K w = 0 := by omega
  have hn2 : 2 ≤ n := by simpa [Fintype.card_fin] using hw.two_le_card
  have hn_pos : 0 < n := by omega
  have hall_dim : ∀ i : Fin n,
      Module.finrank K (Submodule.span K (puncturedPosSection w i)) + 1 = n := by
    intro i
    have hi_not : i ∉ deficientPosIndices K w := by
      rw [deficientPosCount_def, Finset.card_eq_zero] at hzero
      rw [hzero]
      simp
    simp only [mem_deficientPosIndices_iff, not_lt, Fintype.card_fin] at hi_not
    have hsec_i : IsSection w (puncturedPosSection w i) :=
      ⟨Finset.univ.erase i, fun _ ↦ true, by
        refine Set.ext fun x ↦ ?_
        simp⟩
    have hle := hw.isLegal (puncturedPosSection w i) hsec_i
    rw [Fintype.card_fin] at hle
    omega
  have hpos_span_eq : ∀ i : Fin n,
      Submodule.span K (puncturedPosSection w i) = Submodule.span K (posSection w) := by
    intro i
    have hpos_eq : posSection w = insert (w i).1 (puncturedPosSection w i) := by
      ext x
      simp only [mem_posSection_iff, Set.mem_insert_iff, mem_puncturedPosSection_iff]
      constructor
      · rintro ⟨r, rfl⟩
        by_cases hri : r = i
        · subst hri; exact Or.inl rfl
        · exact Or.inr ⟨r, hri, rfl⟩
      · rintro (rfl | ⟨r, _, rfl⟩)
        · exact ⟨i, rfl⟩
        · exact ⟨r, rfl⟩
    have hwi1 : (w i).1 ∈ Submodule.span K (puncturedPosSection w i) := by
      by_contra hnot
      have _ : FiniteDimensional K (Submodule.span K (puncturedPosSection w i)) :=
        FiniteDimensional.span_of_finite K (finite_puncturedPosSection w i)
      have hins := finrank_span_insert_of_notMem (finite_puncturedPosSection w i) hnot
      have hle := hw.isLegal (posSection w) (isSection_fullSectionSet w (fun _ ↦ true))
      have hdim := hall_dim i
      rw [Fintype.card_fin] at hle
      rw [hpos_eq, hins] at hle
      omega
    rw [hpos_eq, Submodule.span_insert_eq_span hwi1]
  have hpts_sub : points w ⊆ Submodule.span K (posSection w) := by
    intro x hx
    rcases mem_points_iff.mp hx with ⟨j, rfl | rfl⟩
    · exact Submodule.subset_span ⟨j, rfl⟩
    · have hsec_j : fullSectionSet w (Function.update (fun _ ↦ true) j false) =
          insert (w j).2 (puncturedPosSection w j) := by
        ext y
        simp only [mem_fullSectionSet_iff, Set.mem_insert_iff, mem_puncturedPosSection_iff]
        constructor
        · rintro ⟨r, rfl⟩
          by_cases hrj : r = j
          · subst hrj; exact Or.inl (by simp)
          · exact Or.inr ⟨r, hrj, by simp [hrj]⟩
        · rintro (rfl | ⟨r, hrj, rfl⟩)
          · exact ⟨j, by simp⟩
          · exact ⟨r, by simp [hrj]⟩
      have hwj2 : (w j).2 ∈ Submodule.span K (puncturedPosSection w j) := by
        by_contra hnot
        have _ : FiniteDimensional K (Submodule.span K (puncturedPosSection w j)) :=
          FiniteDimensional.span_of_finite K (finite_puncturedPosSection w j)
        have hins := finrank_span_insert_of_notMem (finite_puncturedPosSection w j) hnot
        have hle :=
          hw.isLegal _ (isSection_fullSectionSet w (Function.update (fun _ ↦ true) j false))
        have hdim := hall_dim j
        rw [Fintype.card_fin] at hle
        rw [hsec_j, hins] at hle
        omega
      rwa [← hpos_span_eq j]
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have _ : FiniteDimensional K (Submodule.span K (posSection w)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  have hpts_le := Submodule.finrank_mono (Submodule.span_le.mpr hpts_sub)
  have hdim0 := hall_dim i₀
  rw [hpos_span_eq i₀] at hdim0
  have hfull := hw.isFull
  rw [isFull_def, Fintype.card_fin] at hfull
  omega

private lemma isLegal_flipSigns_iff {ι : Type*} [Fintype ι] (w : ι → V × V) (ε : ι → Bool) :
    IsLegal K (flipSigns w ε) ↔ IsLegal K w := by
  rw [isLegal_iff_forall_fullSection, isLegal_iff_forall_fullSection]
  constructor
  · intro h δ
    have hset : fullSectionSet (flipSigns w ε) (fun i ↦ !(Bool.xor (ε i) (δ i))) =
        fullSectionSet w δ := by
      ext x
      simp only [mem_fullSectionSet_iff, flipSigns]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        cases hε : ε i <;> cases hδ : δ i <;> simp_all
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        cases hε : ε i <;> cases hδ : δ i <;> simp_all
    have h1 := h (fun i ↦ !(Bool.xor (ε i) (δ i)))
    rwa [hset] at h1
  · intro h δ
    have hset : fullSectionSet (flipSigns w ε) δ =
        fullSectionSet w (fun i ↦ if ε i then δ i else !δ i) := by
      ext x
      simp only [mem_fullSectionSet_iff, flipSigns]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        cases hε : ε i <;> cases hδ : δ i <;> simp_all
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        cases hε : ε i <;> cases hδ : δ i <;> simp_all
    rw [hset]
    exact h _

private lemma isValid_flipSigns_iff {ι : Type*} [Fintype ι] (w : ι → V × V) (ε : ι → Bool) :
    IsValid K (flipSigns w ε) ↔ IsValid K w := by
  rw [isValid_def, isValid_def, isFull_def, isFull_def, points_flipSigns, isLegal_flipSigns_iff]

/-- Donagi's Section 4 proof of Theorem 1 over an infinite field `[Infinite K]`: every valid
widget contains a legal subwidget. -/
theorem valid_exists_legal_subwidget_via_perturbation [Infinite K] {n : ℕ}
    {w : Fin n → V × V} (hw : IsValid K w) :
    ∃ (s : Finset (Fin n)), s.card < n ∧ IsLegal K (subwidget w s) := by
  have hn2 : 2 ≤ n := by simpa [Fintype.card_fin] using hw.two_le_card
  have hn_pos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hcard_lt0 : (Finset.univ.erase i₀).card < n := by
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hleg0 : IsLegal K (subwidget w (Finset.univ.erase i₀))
  · exact ⟨Finset.univ.erase i₀, hcard_lt0, hleg0⟩
  · rw [isLegal_iff_forall_fullSection] at hleg0
    push Not at hleg0
    rcases hleg0 with ⟨ε₀, hε₀⟩
    let ε : Fin n → Bool := fun i ↦ if h : i ∈ Finset.univ.erase i₀ then ε₀ ⟨i, h⟩ else true
    have hflip_valid : IsValid K (flipSigns w ε) := (isValid_flipSigns_iff K w ε).mpr hw
    have h_i₀_good : i₀ ∉ deficientPosIndices K (flipSigns w ε) := by
      have hsec_eq : puncturedPosSection (flipSigns w ε) i₀ =
          fullSectionSet (subwidget w (Finset.univ.erase i₀)) ε₀ := by
        refine Set.ext fun x ↦ ?_
        simp only [mem_puncturedPosSection_iff, mem_fullSectionSet_iff,
          subwidget_apply, Subtype.exists, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨r, hri, rfl⟩
          have hmem_er : r ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
          refine ⟨r, hri, ?_⟩
          simp only [flipSigns, ε, dite_eq_left hmem_er]
          cases ε₀ ⟨r, hmem_er⟩ <;> simp
        · rintro ⟨r, hri, rfl⟩
          have hmem_er : r ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩
          refine ⟨r, hri, ?_⟩
          simp only [flipSigns, ε, dite_eq_left hmem_er]
          cases ε₀ ⟨r, hmem_er⟩ <;> simp
      simp only [mem_deficientPosIndices_iff, not_lt, Fintype.card_fin]
      rw [hsec_eq]
      simp only [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin] at hε₀
      omega
    have hnot_all : deficientPosCount K (flipSigns w ε) < n := by
      have hss : deficientPosIndices K (flipSigns w ε) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr (fun h ↦ h_i₀_good (h ▸ Finset.mem_univ i₀))
      rw [deficientPosCount_def]
      simpa using Finset.card_lt_card hss
    have hind : ∀ (k : ℕ) (w' : Fin n → V × V),
        IsValid K w' →
        deficientPosCount K w' < n →
        deficientPosCount K w' = k →
        ∃ s : Finset (Fin n), s.card < n ∧ IsLegal K (subwidget w' s) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih_k =>
        intro w' hw' hna' hk
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · exfalso
          have := deficientPosCount_pos_of_isValid K hw'
          omega
        · have hex_def : (deficientPosIndices K w').Nonempty := by
            rw [← Finset.card_pos, ← deficientPosCount_def, hk]
            exact hk_pos
          rcases hex_def with ⟨i, hi⟩
          rcases exists_legal_subwidget_or_replacePos_step K w' hw' hna' hi with
            hleg | ⟨w'', hw'', hiff, hlt⟩
          · exact hleg
          · rcases ih_k (deficientPosCount K w'') (hk ▸ hlt) w'' hw'' (lt_trans hlt hna') rfl with
              ⟨s, hs_lt, hs_leg⟩
            exact ⟨s, hs_lt, (hiff s).mp hs_leg⟩
    rcases hind (deficientPosCount K (flipSigns w ε)) (flipSigns w ε)
      hflip_valid hnot_all rfl with ⟨s, hs_lt, hs_leg⟩
    have heq : subwidget (flipSigns w ε) s = flipSigns (subwidget w s) (fun i : s ↦ ε i.1) := rfl
    rw [heq, isLegal_flipSigns_iff] at hs_leg
    exact ⟨s, hs_lt, hs_leg⟩

end PerturbationReduction

end Papers.arxiv_2208_03866
