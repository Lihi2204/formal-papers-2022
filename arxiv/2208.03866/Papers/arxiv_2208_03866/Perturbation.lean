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

public import Papers.arxiv_2208_03866.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Invariance Under Shear Replacement (Lemma 2)

Formalization of Lemma 2 from Section 4 of Nathan Donagi, *Valid Widgets Contain Legal
Subwidgets* (`arXiv:2208.03866`, Section 4): replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` leaves the total
span of a widget unchanged and preserves fullness, legality, and validity over an arbitrary ground
field `K`.

## Main declarations

* `Papers.arxiv_2208_03866.span_points_replacePos`: invariance of the linear span of all points
  under `replacePos K w i c`.
* `Papers.arxiv_2208_03866.replacePos_replacePos_neg`: invertibility of `replacePos K w i c` via
  `-c`.
* `Papers.arxiv_2208_03866.isFull_replacePos_iff`: invariance of fullness under
  `replacePos K w i c`.
* `Papers.arxiv_2208_03866.isLegal_replacePos`,
  `Papers.arxiv_2208_03866.isLegal_replacePos_iff`: preservation and invariance of legality under
  `replacePos K w i c`.
* `Papers.arxiv_2208_03866.isValid_replacePos`,
  `Papers.arxiv_2208_03866.isValid_replacePos_iff`: preservation and invariance of validity under
  `replacePos K w i c` (Lemma 2).

## Source correspondence

* `main.tex`, Section 4 (`\section{Proof}`, lines 97–105):
  Lemma 2 (`\begin{lemma}`) on preserving validity under replacing `p_i^+` by `p_i^+ + c * p_i^-`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03866

section RankInsert

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma finrank_span_insert_le {s : Set V} (hs : s.Finite) (v : V) :
    Module.finrank K (Submodule.span K (insert v s)) ≤
      Module.finrank K (Submodule.span K s) + 1 := by
  have _ : FiniteDimensional K (Submodule.span K s) := FiniteDimensional.span_of_finite K hs
  have h1 : Module.finrank K (K ∙ v) ≤ 1 := by
    by_cases hv : v = 0
    · subst hv
      rw [Submodule.span_zero_singleton, finrank_bot]
      exact zero_le
    · rw [finrank_span_singleton hv]
  rw [Submodule.span_insert]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) (Submodule.span K s)
  omega

lemma finrank_span_insert_of_notMem {s : Set V} (hs : s.Finite) {v : V}
    (hv : v ∉ Submodule.span K s) :
    Module.finrank K (Submodule.span K (insert v s)) =
      Module.finrank K (Submodule.span K s) + 1 := by
  have _ : FiniteDimensional K (Submodule.span K s) := FiniteDimensional.span_of_finite K hs
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv (Submodule.zero_mem _)
  have hdisj : (K ∙ v) ⊓ Submodule.span K s = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    change x ∈ K ∙ v at hx1
    rw [Submodule.mem_span_singleton] at hx1
    rcases hx1 with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      have hvmem : v ∈ Submodule.span K s := by
        have hsmul := Submodule.smul_mem (Submodule.span K s) a⁻¹ hx2
        simpa [ha] using hsmul
      exact hv hvmem
  rw [Submodule.span_insert]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ v) (Submodule.span K s)
  rw [hdisj, finrank_bot, finrank_span_singleton hv0, add_zero] at hdim
  omega

end RankInsert

section SectionNoDecidable

variable {ι V : Type*}

private lemma fullSectionSet_eq_insert_of_true (w : ι → V × V) (i : ι)
    {ε : ι → Bool} (hε : ε i = true) :
    fullSectionSet w ε =
      insert (w i).1 ((fun j ↦ signPoint (w j) (ε j)) '' {j | j ≠ i}) := by
  ext x
  simp only [mem_fullSectionSet_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl (by simp [hε])
    · exact Or.inr ⟨j, hji, rfl⟩
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact ⟨i, by simp [hε]⟩
    · exact ⟨j, rfl⟩

end SectionNoDecidable

section SectionWithDecidable

variable {ι V : Type*} [DecidableEq ι]

private lemma fullSectionSet_update_false_eq_insert (w : ι → V × V) (i : ι) (ε : ι → Bool) :
    fullSectionSet w (Function.update ε i false) =
      insert (w i).2 ((fun j ↦ signPoint (w j) (ε j)) '' {j | j ≠ i}) := by
  ext x
  simp only [mem_fullSectionSet_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl (by simp)
    · exact Or.inr ⟨j, hji, by simp [hji]⟩
  · rintro (rfl | ⟨j, hji, rfl⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simp [hji]⟩

end SectionWithDecidable

section ReplacePosSpan

variable (K : Type*) [Field K] {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module K V]

private lemma fullSectionSet_replacePos_of_false (w : ι → V × V) (i : ι) (c : K)
    {ε : ι → Bool} (hε : ε i = false) :
    fullSectionSet (replacePos K w i c) ε = fullSectionSet w ε := by
  ext x
  simp only [mem_fullSectionSet_iff]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hε]
    · simp [hji]
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    by_cases hji : j = i
    · subst hji; simp [hε]
    · simp [hji]

private lemma fullSectionSet_replacePos_eq_insert_of_true (w : ι → V × V) (i : ι) (c : K)
    {ε : ι → Bool} (hε : ε i = true) :
    fullSectionSet (replacePos K w i c) ε =
      insert ((w i).1 + c • (w i).2) ((fun j ↦ signPoint (w j) (ε j)) '' {j | j ≠ i}) := by
  ext x
  simp only [mem_fullSectionSet_iff, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl (by simp [hε])
    · exact Or.inr ⟨j, hji, by simp [hji]⟩
  · rintro (rfl | ⟨j, hji, rfl⟩)
    · exact ⟨i, by simp [hε]⟩
    · exact ⟨j, by simp [hji]⟩

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` leaves the linear span of all widget points invariant. -/
theorem span_points_replacePos (w : ι → V × V) (i : ι) (c : K) :
    Submodule.span K (points (replacePos K w i c)) = Submodule.span K (points w) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe]
    rcases mem_points_iff.mp hx with ⟨j, rfl | rfl⟩
    · by_cases hji : j = i
      · subst hji
        rw [replacePos_apply_self]
        exact Submodule.add_mem _
          (Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inl rfl⟩))
          (Submodule.smul_mem _ c (Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inr rfl⟩)))
      · rw [replacePos_apply_of_ne K w hji c]
        exact Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inl rfl⟩)
    · by_cases hji : j = i
      · subst hji
        rw [replacePos_apply_self]
        exact Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inr rfl⟩)
      · rw [replacePos_apply_of_ne K w hji c]
        exact Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inr rfl⟩)
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe]
    rcases mem_points_iff.mp hx with ⟨j, rfl | rfl⟩
    · by_cases hji : j = i
      · subst hji
        have h1 : (w j).1 + c • (w j).2 ∈ Submodule.span K (points (replacePos K w j c)) :=
          Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inl (by simp)⟩)
        have h2 : (w j).2 ∈ Submodule.span K (points (replacePos K w j c)) :=
          Submodule.subset_span (mem_points_iff.mpr ⟨j, Or.inr (by simp)⟩)
        have heq : (w j).1 = ((w j).1 + c • (w j).2) - c • (w j).2 := by abel
        rw [heq]
        exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ c h2)
      · exact Submodule.subset_span
          (mem_points_iff.mpr ⟨j, Or.inl (by simp [hji])⟩)
    · by_cases hji : j = i
      · subst hji
        exact Submodule.subset_span
          (mem_points_iff.mpr ⟨j, Or.inr (by simp)⟩)
      · exact Submodule.subset_span
          (mem_points_iff.mpr ⟨j, Or.inr (by simp [hji])⟩)

/-- Applying `replacePos` with `-c` inverts `replacePos` with `c`. -/
lemma replacePos_replacePos_neg (w : ι → V × V) (i : ι) (c : K) :
    replacePos K (replacePos K w i c) i (-c) = w := by
  ext j : 1
  by_cases hji : j = i
  · subst hji
    simp [add_assoc]
  · simp [hji]

end ReplacePosSpan

section ReplacePos

variable (K : Type*) [Field K] {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module K V]

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` preserves fullness of a widget. -/
theorem isFull_replacePos_iff (w : ι → V × V) (i : ι) (c : K) :
    IsFull K (replacePos K w i c) ↔ IsFull K w := by
  rw [isFull_def, isFull_def, span_points_replacePos]

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` preserves legality of a widget (Lemma 2). -/
theorem isLegal_replacePos {w : ι → V × V} (hw : IsLegal K w) (i : ι) (c : K) :
    IsLegal K (replacePos K w i c) := by
  rw [isLegal_iff_forall_fullSection] at hw ⊢
  intro ε
  cases hε : ε i
  · rw [fullSectionSet_replacePos_of_false K w i c hε]
    exact hw ε
  · set S₀ : Set V := (fun j ↦ signPoint (w j) (ε j)) '' {j | j ≠ i}
    have hS₀_fin : S₀.Finite := Set.toFinite S₀
    have h1 : fullSectionSet w ε = insert (w i).1 S₀ :=
      fullSectionSet_eq_insert_of_true w i hε
    have h2 : fullSectionSet w (Function.update ε i false) = insert (w i).2 S₀ :=
      fullSectionSet_update_false_eq_insert w i ε
    have h3 : fullSectionSet (replacePos K w i c) ε = insert ((w i).1 + c • (w i).2) S₀ :=
      fullSectionSet_replacePos_eq_insert_of_true K w i c hε
    have hw1 := hw ε
    have hw2 := hw (Function.update ε i false)
    rw [h1] at hw1
    rw [h2] at hw2
    rw [h3]
    by_cases hmem1 : (w i).1 ∈ Submodule.span K S₀
    · by_cases hmem2 : (w i).2 ∈ Submodule.span K S₀
      · have hmem3 : (w i).1 + c • (w i).2 ∈ Submodule.span K S₀ :=
          Submodule.add_mem _ hmem1 (Submodule.smul_mem _ c hmem2)
        rw [Submodule.span_insert_eq_span hmem3]
        have hsub : Submodule.span K S₀ ≤ Submodule.span K (insert (w i).1 S₀) :=
          Submodule.span_mono (Set.subset_insert _ _)
        have _ : FiniteDimensional K (Submodule.span K (insert (w i).1 S₀)) :=
          FiniteDimensional.span_of_finite K (hS₀_fin.insert _)
        exact le_trans (Nat.add_le_add_right (Submodule.finrank_mono hsub) 1) hw1
      · rw [finrank_span_insert_of_notMem hS₀_fin hmem2] at hw2
        have hle := finrank_span_insert_le (K := K) hS₀_fin ((w i).1 + c • (w i).2)
        omega
    · rw [finrank_span_insert_of_notMem hS₀_fin hmem1] at hw1
      have hle := finrank_span_insert_le (K := K) hS₀_fin ((w i).1 + c • (w i).2)
      omega

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` keeps a valid widget valid (Lemma 2). -/
theorem isValid_replacePos {w : ι → V × V} (hw : IsValid K w) (i : ι) (c : K) :
    IsValid K (replacePos K w i c) :=
  ⟨isLegal_replacePos K hw.isLegal i c, (isFull_replacePos_iff K w i c).mpr hw.isFull⟩

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` preserves legality in both directions. -/
theorem isLegal_replacePos_iff (w : ι → V × V) (i : ι) (c : K) :
    IsLegal K (replacePos K w i c) ↔ IsLegal K w := by
  refine ⟨fun h ↦ ?_, fun h ↦ isLegal_replacePos K h i c⟩
  have h' := isLegal_replacePos K h i (-c)
  rwa [replacePos_replacePos_neg K w i c] at h'

/-- Replacing `pᵢ⁺` by `pᵢ⁺ + c • pᵢ⁻` preserves validity in both directions. -/
theorem isValid_replacePos_iff (w : ι → V × V) (i : ι) (c : K) :
    IsValid K (replacePos K w i c) ↔ IsValid K w := by
  rw [isValid_def, isValid_def, isLegal_replacePos_iff, isFull_replacePos_iff]

end ReplacePos

end Papers.arxiv_2208_03866
