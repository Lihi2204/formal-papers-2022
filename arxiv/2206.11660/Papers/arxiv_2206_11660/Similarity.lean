module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Aguilera, C. Cabrelli, D. Carbajal, V.
   Paternostro, "Frames by orbits of two operators that commute", arXiv:2206.11660,
   https://arxiv.org/abs/2206.11660, DOI: https://doi.org/10.1016/j.acha.2023.04.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11660.Defs

/-!
# Similarity Preservation of Frames and Unitary Rigidity of Parseval Tuples

Formalizes Lemma 3.1 and Lemma 3.2 of Aguilera, Cabrelli, Carbajal, and
Paternostro, *Frames by orbits of two operators that commute* (`arXiv:2206.11660`), together with
the transfer of Bessel, Riesz, and Parseval properties across bounded linear and unitary
equivalences, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11660.isBesselFamily_map_continuousLinearEquiv_iff`,
  `Papers.arxiv_2206_11660.isHilbertFrame_map_continuousLinearEquiv_iff`,
  `Papers.arxiv_2206_11660.isRieszBasis_map_continuousLinearEquiv_iff`: bounded linear
  equivalences preserve Bessel families, Hilbert frames, and Riesz bases.
* `Papers.arxiv_2206_11660.AreSimilar.isUnilateralFrame_iff`,
  `Papers.arxiv_2206_11660.AreSimilar.isBilateralFrame_iff`: similarity preserves the unilateral
  and bilateral frame properties.
* `Papers.arxiv_2206_11660.AreSimilar.isUnilateralRiesz_iff`,
  `Papers.arxiv_2206_11660.AreSimilar.isBilateralRiesz_iff`,
  `Papers.arxiv_2206_11660.AreUnitarilyEquivalent.isUnilateralParseval_iff`,
  `Papers.arxiv_2206_11660.AreUnitarilyEquivalent.isBilateralParseval_iff`.
* `Papers.arxiv_2206_11660.linearIsometryEquiv_of_map_isParsevalFrame`,
  `Papers.arxiv_2206_11660.AreSimilar.areUnitarilyEquivalent_of_isUnilateralParseval`,
  `Papers.arxiv_2206_11660.AreSimilar.areUnitarilyEquivalent_of_isBilateralParseval`: similar
  Parseval-tuples are unitarily equivalent.

## Source correspondence

* `main.tex` (`arXiv:2206.11660`):
  * `\label{similar_frames}` (L376–390):
    `Papers.arxiv_2206_11660.isHilbertFrame_map_continuousLinearEquiv_iff`,
    `Papers.arxiv_2206_11660.AreSimilar.isUnilateralFrame_iff`,
    `Papers.arxiv_2206_11660.AreSimilar.isBilateralFrame_iff`.
  * `\label{lem:similar-parseval-unitarilyequivalent}` (L392–406):
    `Papers.arxiv_2206_11660.linearIsometryEquiv_of_map_isParsevalFrame`,
    `Papers.arxiv_2206_11660.AreSimilar.areUnitarilyEquivalent_of_isUnilateralParseval`,
    `Papers.arxiv_2206_11660.AreSimilar.areUnitarilyEquivalent_of_isBilateralParseval`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11660

open InnerProductSpace
open scoped ComplexConjugate InnerProductSpace

section MapEquivHelpers

private lemma isBesselFamily_map_continuousLinearEquiv {E₁ E₂ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (D : E₁ ≃L[ℂ] E₂) {u : ι → E₁} (hu : ∃ B : ℝ, IsBesselFamily ℂ u B) :
    ∃ B : ℝ, IsBesselFamily ℂ (fun p ↦ D (u p)) B := by
  rcases hu with ⟨B, hB⟩
  let D' : E₁ →L[ℂ] E₂ := D.toContinuousLinearMap
  refine ⟨B * ‖D'.adjoint‖ ^ 2, isBesselFamily_iff.mpr ⟨mul_nonneg hB.nonneg (sq_nonneg _),
    fun y ↦ ?_⟩⟩
  have hinner : (fun p ↦ ‖⟪D (u p), y⟫_ℂ‖ ^ 2) = fun p ↦ ‖⟪u p, D'.adjoint y⟫_ℂ‖ ^ 2 := by
    ext p
    change ‖⟪D' (u p), y⟫_ℂ‖ ^ 2 = ‖⟪u p, D'.adjoint y⟫_ℂ‖ ^ 2
    rw [ContinuousLinearMap.adjoint_inner_right D' (u p) y]
  rw [hinner]
  refine ⟨hB.summable (D'.adjoint y), (hB.tsum_le (D'.adjoint y)).trans ?_⟩
  have hle : ‖D'.adjoint y‖ ^ 2 ≤ ‖D'.adjoint‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D'.adjoint.le_opNorm y) 2
  calc B * ‖D'.adjoint y‖ ^ 2 ≤ B * (‖D'.adjoint‖ ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hle hB.nonneg
    _ = B * ‖D'.adjoint‖ ^ 2 * ‖y‖ ^ 2 := by ring

private lemma isHilbertFrame_map_continuousLinearEquiv {E₁ E₂ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (D : E₁ ≃L[ℂ] E₂) {u : ι → E₁} (hu : ∃ A B : ℝ, IsHilbertFrame ℂ u A B) :
    ∃ A B : ℝ, IsHilbertFrame ℂ (fun p ↦ D (u p)) A B := by
  rcases hu with ⟨A, B, hf⟩
  rw [isHilbertFrame_iff] at hf
  rcases hf with ⟨hA, hAB, hf⟩
  let D' : E₁ →L[ℂ] E₂ := D.toContinuousLinearMap
  let E' : E₂ →L[ℂ] E₁ := D.symm.toContinuousLinearMap
  by_cases hnt : Nontrivial E₁
  · have hEpos : 0 < ‖E'.adjoint‖ := by
      obtain ⟨x, y, hxy⟩ := hnt
      have hne : E'.adjoint (x - y) ≠ 0 := fun h0 ↦ by
        have hid : D'.adjoint (E'.adjoint (x - y)) = x - y := by
          have hcomp : D'.adjoint ∘L E'.adjoint = 1 := by
            rw [← ContinuousLinearMap.adjoint_comp]
            have h1 : E' ∘L D' = 1 := by ext z; simp [D', E']
            rw [h1, ContinuousLinearMap.adjoint_one]
          exact congrArg (fun M : E₁ →L[ℂ] E₁ ↦ M (x - y)) hcomp
        rw [h0, map_zero] at hid
        exact hxy (sub_eq_zero.mp hid.symm)
      exact pos_of_mul_pos_left
        (lt_of_lt_of_le (norm_pos_iff.mpr hne) (E'.adjoint.le_opNorm (x - y)))
        (norm_nonneg (x - y))
    let A' : ℝ := A / ‖E'.adjoint‖ ^ 2
    let B' : ℝ := max A' (B * ‖D'.adjoint‖ ^ 2)
    have hA' : 0 < A' := div_pos hA (sq_pos_of_pos hEpos)
    refine ⟨A', B', isHilbertFrame_iff.mpr ⟨hA', le_max_left _ _, fun y ↦ ?_⟩⟩
    have hinner : (fun p ↦ ‖⟪D (u p), y⟫_ℂ‖ ^ 2) = fun p ↦ ‖⟪u p, D'.adjoint y⟫_ℂ‖ ^ 2 := by
      ext p
      change ‖⟪D' (u p), y⟫_ℂ‖ ^ 2 = ‖⟪u p, D'.adjoint y⟫_ℂ‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right D' (u p) y]
    rw [hinner]
    have hy := hf (D'.adjoint y)
    refine ⟨hy.1, ?_, ?_⟩
    · have hid : E'.adjoint (D'.adjoint y) = y := by
        have hcomp : E'.adjoint ∘L D'.adjoint = 1 := by
          rw [← ContinuousLinearMap.adjoint_comp]
          have h1 : D' ∘L E' = 1 := by ext z; simp [D', E']
          rw [h1, ContinuousLinearMap.adjoint_one]
        exact congrArg (fun M : E₂ →L[ℂ] E₂ ↦ M y) hcomp
      have hnorm : ‖y‖ ≤ ‖E'.adjoint‖ * ‖D'.adjoint y‖ :=
        calc ‖y‖ = ‖E'.adjoint (D'.adjoint y)‖ := congrArg norm hid.symm
          _ ≤ ‖E'.adjoint‖ * ‖D'.adjoint y‖ := E'.adjoint.le_opNorm (D'.adjoint y)
      have hsq : ‖y‖ ^ 2 ≤ ‖E'.adjoint‖ ^ 2 * ‖D'.adjoint y‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hdiv : ‖y‖ ^ 2 / ‖E'.adjoint‖ ^ 2 ≤ ‖D'.adjoint y‖ ^ 2 :=
        (div_le_iff₀' (sq_pos_of_pos hEpos)).mpr hsq
      calc A' * ‖y‖ ^ 2 = A * (‖y‖ ^ 2 / ‖E'.adjoint‖ ^ 2) := by ring
        _ ≤ A * ‖D'.adjoint y‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hA.le
        _ ≤ ∑' p, ‖⟪u p, D'.adjoint y⟫_ℂ‖ ^ 2 := hy.2.1
    · have hle : ‖D'.adjoint y‖ ^ 2 ≤ ‖D'.adjoint‖ ^ 2 * ‖y‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (D'.adjoint.le_opNorm y) 2
      calc (∑' p, ‖⟪u p, D'.adjoint y⟫_ℂ‖ ^ 2) ≤ B * ‖D'.adjoint y‖ ^ 2 := hy.2.2
        _ ≤ B * (‖D'.adjoint‖ ^ 2 * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hle (hA.le.trans hAB)
        _ = B * ‖D'.adjoint‖ ^ 2 * ‖y‖ ^ 2 := by ring
        _ ≤ B' * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsub₂ : Subsingleton E₂ := D.toEquiv.symm.subsingleton
    refine ⟨1, 1, isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun y ↦ ?_⟩⟩
    have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    simp

private lemma isRieszBasis_map_continuousLinearEquiv {E₁ E₂ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    (D : E₁ ≃L[ℂ] E₂) {u : ι → E₁} (hu : ∃ A B : ℝ, IsRieszBasis ℂ u A B) :
    ∃ A B : ℝ, IsRieszBasis ℂ (fun p ↦ D (u p)) A B := by
  rcases hu with ⟨A, B, hrb⟩
  rcases isRieszBasis_iff.mp hrb with ⟨hr, hdense⟩
  rcases isRieszSequence_iff_finset.mp hr with ⟨hA, hAB, hrfin⟩
  let D' : E₁ →L[ℂ] E₂ := D.toContinuousLinearMap
  let E' : E₂ →L[ℂ] E₁ := D.symm.toContinuousLinearMap
  have hdense' : Dense (Submodule.span ℂ (Set.range fun p ↦ D (u p)) : Set E₂) := by
    have himg : (Submodule.span ℂ (Set.range fun p ↦ D (u p)) : Set E₂) =
        D '' (Submodule.span ℂ (Set.range u) : Set E₁) := by
      have hrange : (Set.range fun p ↦ D (u p)) = D.toLinearEquiv.toLinearMap '' Set.range u := by
        ext y; simp
      rw [hrange, ← LinearMap.map_span]
      rfl
    rw [himg]
    exact D.surjective.denseRange.dense_image D.continuous hdense
  by_cases hnt : Nontrivial E₁
  · have hEpos : 0 < ‖E'‖ := by
      obtain ⟨x, y, hxy⟩ := hnt
      have hne : E' (D x - D y) ≠ 0 := by
        rw [map_sub]
        change D.symm (D x) - D.symm (D y) ≠ 0
        simp [sub_ne_zero, hxy]
      exact pos_of_mul_pos_left
        (lt_of_lt_of_le (norm_pos_iff.mpr hne) (E'.le_opNorm (D x - D y)))
        (norm_nonneg (D x - D y))
    let A' : ℝ := A / ‖E'‖ ^ 2
    let B' : ℝ := max A' (B * ‖D'‖ ^ 2)
    refine ⟨A', B', isRieszBasis_iff.mpr ⟨isRieszSequence_iff_finset.mpr
      ⟨div_pos hA (sq_pos_of_pos hEpos), le_max_left _ _, fun s c ↦ ?_⟩, hdense'⟩⟩
    have hmap : (∑ p ∈ s, c p • D (u p)) = D' (∑ p ∈ s, c p • u p) := by
      simp [D', map_sum, map_smul]
    rw [hmap]
    constructor
    · have hid : E' (D' (∑ p ∈ s, c p • u p)) = ∑ p ∈ s, c p • u p :=
        D.symm_apply_apply _
      have hnorm : ‖∑ p ∈ s, c p • u p‖ ≤ ‖E'‖ * ‖D' (∑ p ∈ s, c p • u p)‖ :=
        calc ‖∑ p ∈ s, c p • u p‖ = ‖E' (D' (∑ p ∈ s, c p • u p))‖ := congrArg norm hid.symm
          _ ≤ ‖E'‖ * ‖D' (∑ p ∈ s, c p • u p)‖ := E'.le_opNorm _
      have hsq : ‖∑ p ∈ s, c p • u p‖ ^ 2 ≤ ‖E'‖ ^ 2 * ‖D' (∑ p ∈ s, c p • u p)‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h1 : A * (∑ p ∈ s, ‖c p‖ ^ 2) ≤ ‖E'‖ ^ 2 * ‖D' (∑ p ∈ s, c p • u p)‖ ^ 2 :=
        (hrfin s c).1.trans hsq
      have hdiv := (div_le_iff₀' (sq_pos_of_pos hEpos)).mpr h1
      linarith [show A' * (∑ p ∈ s, ‖c p‖ ^ 2) = A * (∑ p ∈ s, ‖c p‖ ^ 2) / ‖E'‖ ^ 2 by ring]
    · have hsq : ‖D' (∑ p ∈ s, c p • u p)‖ ^ 2 ≤ ‖D'‖ ^ 2 * ‖∑ p ∈ s, c p • u p‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (D'.le_opNorm _) 2
      calc ‖D' (∑ p ∈ s, c p • u p)‖ ^ 2
          ≤ ‖D'‖ ^ 2 * (B * ∑ p ∈ s, ‖c p‖ ^ 2) :=
            hsq.trans (mul_le_mul_of_nonneg_left (hrfin s c).2 (sq_nonneg _))
        _ = B * ‖D'‖ ^ 2 * ∑ p ∈ s, ‖c p‖ ^ 2 := by ring
        _ ≤ B' * ∑ p ∈ s, ‖c p‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hnt2 : Subsingleton E₂ := D.toEquiv.symm.subsingleton
    refine ⟨1, 1, isRieszBasis_iff.mpr
      ⟨isRieszSequence_iff_finset.mpr ⟨zero_lt_one, le_rfl, fun s c ↦ ?_⟩, hdense'⟩⟩
    refine ⟨?_, ?_⟩
    · have hsc := (hrfin s c).1
      have hsum_zero : ‖∑ p ∈ s, c p • u p‖ ^ 2 = 0 := by
        rw [Subsingleton.elim (∑ p ∈ s, c p • u p) 0, norm_zero, sq, mul_zero]
      rw [hsum_zero] at hsc
      have hc0 : ∑ p ∈ s, ‖c p‖ ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hsc hA)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      simp [hc0]
    · rw [Subsingleton.elim (∑ p ∈ s, c p • D (u p)) 0, norm_zero, sq, mul_zero]
      exact mul_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end MapEquivHelpers

section SimilarityLemmas

variable {H₁ H₂ I ι : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Bounded linear isomorphisms preserve Bessel sequences. -/
theorem isBesselFamily_map_continuousLinearEquiv_iff (C : H₁ ≃L[ℂ] H₂) (f : ι → H₁) :
    (∃ B : ℝ, IsBesselFamily ℂ (fun p ↦ C (f p)) B) ↔ ∃ B : ℝ, IsBesselFamily ℂ f B :=
  ⟨fun h ↦ by simpa using isBesselFamily_map_continuousLinearEquiv C.symm h,
    isBesselFamily_map_continuousLinearEquiv C⟩

/-- Bounded linear isomorphisms preserve Hilbert frames. -/
theorem isHilbertFrame_map_continuousLinearEquiv_iff (C : H₁ ≃L[ℂ] H₂) (f : ι → H₁) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (fun p ↦ C (f p)) A B) ↔
      ∃ A B : ℝ, IsHilbertFrame ℂ f A B :=
  ⟨fun h ↦ by simpa using isHilbertFrame_map_continuousLinearEquiv C.symm h,
    isHilbertFrame_map_continuousLinearEquiv C⟩

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Bounded linear isomorphisms preserve Riesz bases. -/
theorem isRieszBasis_map_continuousLinearEquiv_iff (C : H₁ ≃L[ℂ] H₂) (f : ι → H₁) :
    (∃ A B : ℝ, IsRieszBasis ℂ (fun p ↦ C (f p)) A B) ↔
      ∃ A B : ℝ, IsRieszBasis ℂ f A B :=
  ⟨fun h ↦ by simpa using isRieszBasis_map_continuousLinearEquiv C.symm h,
    isRieszBasis_map_continuousLinearEquiv C⟩

/-- **Lemma 3.1 (unilateral case)**: similarity between unilateral
tuples preserves the frame property. -/
theorem AreSimilar.isUnilateralFrame_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂}
    {hT₁ : IsUnit T₁} {hT₂ : IsUnit T₂} {v : I → H₁} {w : I → H₂}
    (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    IsUnilateralFrame T₁ hT₁ L₁ v ↔ IsUnilateralFrame T₂ hT₂ L₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  have horb : (fun p ↦ C (unilateralOrbit T₁ hT₁ L₁ v p)) = unilateralOrbit T₂ hT₂ L₂ w :=
    funext (map_unilateralOrbit hT₁ hT₂ C.toContinuousLinearMap hv hT hL)
  rw [isUnilateralFrame_def, isUnilateralFrame_def, ← horb,
    isHilbertFrame_map_continuousLinearEquiv_iff]

/-- **Lemma 3.1 (bilateral case)**: similarity between bilateral
tuples preserves the frame property. -/
theorem AreSimilar.isBilateralFrame_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂}
    {hT₁ : IsUnit T₁} {hL₁ : IsUnit L₁} {hT₂ : IsUnit T₂} {hL₂ : IsUnit L₂}
    {v : I → H₁} {w : I → H₂} (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    IsBilateralFrame T₁ hT₁ L₁ hL₁ v ↔ IsBilateralFrame T₂ hT₂ L₂ hL₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  have horb : (fun p ↦ C (bilateralOrbit T₁ hT₁ L₁ hL₁ v p)) = bilateralOrbit T₂ hT₂ L₂ hL₂ w :=
    funext (map_bilateralOrbit hT₁ hL₁ hT₂ hL₂ C.toContinuousLinearMap hv hT hL)
  rw [isBilateralFrame_def, isBilateralFrame_def, ← horb,
    isHilbertFrame_map_continuousLinearEquiv_iff]

/-- Similarity preserves unilateral Bessel tuples. -/
theorem AreSimilar.isUnilateralBessel_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂}
    {hT₁ : IsUnit T₁} {hT₂ : IsUnit T₂} {v : I → H₁} {w : I → H₂}
    (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    IsUnilateralBessel T₁ hT₁ L₁ v ↔ IsUnilateralBessel T₂ hT₂ L₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  have horb : (fun p ↦ C (unilateralOrbit T₁ hT₁ L₁ v p)) = unilateralOrbit T₂ hT₂ L₂ w :=
    funext (map_unilateralOrbit hT₁ hT₂ C.toContinuousLinearMap hv hT hL)
  rw [isUnilateralBessel_def, isUnilateralBessel_def, ← horb,
    isBesselFamily_map_continuousLinearEquiv_iff]

/-- Similarity preserves bilateral Bessel tuples. -/
theorem AreSimilar.isBilateralBessel_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂}
    {hT₁ : IsUnit T₁} {hL₁ : IsUnit L₁} {hT₂ : IsUnit T₂} {hL₂ : IsUnit L₂}
    {v : I → H₁} {w : I → H₂} (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    IsBilateralBessel T₁ hT₁ L₁ hL₁ v ↔ IsBilateralBessel T₂ hT₂ L₂ hL₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  have horb : (fun p ↦ C (bilateralOrbit T₁ hT₁ L₁ hL₁ v p)) = bilateralOrbit T₂ hT₂ L₂ hL₂ w :=
    funext (map_bilateralOrbit hT₁ hL₁ hT₂ hL₂ C.toContinuousLinearMap hv hT hL)
  rw [isBilateralBessel_def, isBilateralBessel_def, ← horb,
    isBesselFamily_map_continuousLinearEquiv_iff]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Similarity preserves unilateral Riesz-tuples. -/
theorem AreSimilar.isUnilateralRiesz_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂}
    {hT₁ : IsUnit T₁} {hT₂ : IsUnit T₂} {v : I → H₁} {w : I → H₂}
    (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    IsUnilateralRiesz T₁ hT₁ L₁ v ↔ IsUnilateralRiesz T₂ hT₂ L₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  have horb : (fun p ↦ C (unilateralOrbit T₁ hT₁ L₁ v p)) = unilateralOrbit T₂ hT₂ L₂ w :=
    funext (map_unilateralOrbit hT₁ hT₂ C.toContinuousLinearMap hv hT hL)
  rw [isUnilateralRiesz_def, isUnilateralRiesz_def, ← horb,
    isRieszBasis_map_continuousLinearEquiv_iff]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Similarity preserves bilateral Riesz-tuples. -/
theorem AreSimilar.isBilateralRiesz_iff {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂}
    {hT₁ : IsUnit T₁} {hL₁ : IsUnit L₁} {hT₂ : IsUnit T₂} {hL₂ : IsUnit L₂}
    {v : I → H₁} {w : I → H₂} (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    IsBilateralRiesz T₁ hT₁ L₁ hL₁ v ↔ IsBilateralRiesz T₂ hT₂ L₂ hL₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  have horb : (fun p ↦ C (bilateralOrbit T₁ hT₁ L₁ hL₁ v p)) = bilateralOrbit T₂ hT₂ L₂ hL₂ w :=
    funext (map_bilateralOrbit hT₁ hL₁ hT₂ hL₂ C.toContinuousLinearMap hv hT hL)
  rw [isBilateralRiesz_def, isBilateralRiesz_def, ← horb,
    isRieszBasis_map_continuousLinearEquiv_iff]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Unitary equivalence preserves unilateral Parseval-tuples. -/
theorem AreUnitarilyEquivalent.isUnilateralParseval_iff {T₁ L₁ : H₁ →L[ℂ] H₁}
    {T₂ L₂ : H₂ →L[ℂ] H₂} {hT₁ : IsUnit T₁} {hT₂ : IsUnit T₂} {v : I → H₁} {w : I → H₂}
    (hUnit : AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w) :
    IsUnilateralParseval T₁ hT₁ L₁ v ↔ IsUnilateralParseval T₂ hT₂ L₂ w := by
  rcases areUnitarilyEquivalent_iff.mp hUnit with ⟨U, hv, hT, hL⟩
  have horb : (fun p ↦ U (unilateralOrbit T₁ hT₁ L₁ v p)) = unilateralOrbit T₂ hT₂ L₂ w :=
    funext (map_unilateralOrbit hT₁ hT₂ U.toContinuousLinearEquiv.toContinuousLinearMap hv hT hL)
  rw [isUnilateralParseval_def, isUnilateralParseval_def, isParsevalFrame_def, isParsevalFrame_def,
    ← horb, isHilbertFrame_map_linearIsometryEquiv_iff]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Unitary equivalence preserves bilateral Parseval-tuples. -/
theorem AreUnitarilyEquivalent.isBilateralParseval_iff {T₁ L₁ : H₁ →L[ℂ] H₁}
    {T₂ L₂ : H₂ →L[ℂ] H₂} {hT₁ : IsUnit T₁} {hL₁ : IsUnit L₁}
    {hT₂ : IsUnit T₂} {hL₂ : IsUnit L₂} {v : I → H₁} {w : I → H₂}
    (hUnit : AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w) :
    IsBilateralParseval T₁ hT₁ L₁ hL₁ v ↔ IsBilateralParseval T₂ hT₂ L₂ hL₂ w := by
  rcases areUnitarilyEquivalent_iff.mp hUnit with ⟨U, hv, hT, hL⟩
  have horb : (fun p ↦ U (bilateralOrbit T₁ hT₁ L₁ hL₁ v p)) = bilateralOrbit T₂ hT₂ L₂ hL₂ w :=
    funext (map_bilateralOrbit hT₁ hL₁ hT₂ hL₂
      U.toContinuousLinearEquiv.toContinuousLinearMap hv hT hL)
  rw [isBilateralParseval_def, isBilateralParseval_def, isParsevalFrame_def, isParsevalFrame_def,
    ← horb, isHilbertFrame_map_linearIsometryEquiv_iff]

/-- A bounded linear isomorphism sending a Parseval frame of $\mathcal{H}_1$ to a Parseval frame of
$\mathcal{H}_2$ is a surjective linear isometry (`\label{lem:similar-parseval-unitarilyequivalent}`,
L399–405). -/
def linearIsometryEquiv_of_map_isParsevalFrame (C : H₁ ≃L[ℂ] H₂) {f : ι → H₁} {g : ι → H₂}
    (hf : IsParsevalFrame ℂ f) (hg : IsParsevalFrame ℂ g) (hfg : ∀ p, C (f p) = g p) :
    H₁ ≃ₗᵢ[ℂ] H₂ := by
  rw [isParsevalFrame_iff, isHilbertFrame_iff] at hf hg
  let C' : H₁ →L[ℂ] H₂ := C.toContinuousLinearMap
  have hnorm_adj : ∀ y : H₂, ‖C'.adjoint y‖ = ‖y‖ := fun y ↦ by
    have hsq : ‖C'.adjoint y‖ ^ 2 = ‖y‖ ^ 2 := by
      have h1 := le_antisymm (hf.2.2 (C'.adjoint y)).2.2 (hf.2.2 (C'.adjoint y)).2.1
      have h2 := le_antisymm (hg.2.2 y).2.2 (hg.2.2 y).2.1
      have hinner : (fun p ↦ ‖⟪f p, C'.adjoint y⟫_ℂ‖ ^ 2) = fun p ↦ ‖⟪g p, y⟫_ℂ‖ ^ 2 := by
        ext p
        rw [ContinuousLinearMap.adjoint_inner_right C' (f p) y]
        change ‖⟪C (f p), y⟫_ℂ‖ ^ 2 = ‖⟪g p, y⟫_ℂ‖ ^ 2
        rw [hfg p]
      linarith [h1, h2, congrArg tsum hinner]
    nlinarith [norm_nonneg (C'.adjoint y), norm_nonneg y]
  let U : H₂ ≃ₗᵢ[ℂ] H₁ :=
    { toLinearEquiv :=
        LinearEquiv.ofLinearMap C'.adjoint.toLinearMap
          C.symm.toContinuousLinearMap.adjoint.toLinearMap
          (LinearMap.ext fun x ↦ by
            have hcomp : C'.adjoint ∘L C.symm.toContinuousLinearMap.adjoint = 1 := by
              rw [← ContinuousLinearMap.adjoint_comp]
              have h1 : C.symm.toContinuousLinearMap ∘L C' = 1 := by
                ext z; simp [C']
              rw [h1, ContinuousLinearMap.adjoint_one]
            exact congrArg (fun M : H₁ →L[ℂ] H₁ ↦ M x) hcomp)
          (LinearMap.ext fun y ↦ by
            have hcomp : C.symm.toContinuousLinearMap.adjoint ∘L C'.adjoint = 1 := by
              rw [← ContinuousLinearMap.adjoint_comp]
              have h1 : C' ∘L C.symm.toContinuousLinearMap = 1 := by
                ext z; simp [C']
              rw [h1, ContinuousLinearMap.adjoint_one]
            exact congrArg (fun M : H₂ →L[ℂ] H₂ ↦ M y) hcomp)
      norm_map' := hnorm_adj }
  have hCU : ∀ x : H₁, C x = U.symm x := fun x ↦ by
    apply ext_inner_right ℂ fun y ↦ ?_
    have hadj : ⟪C' x, y⟫_ℂ = ⟪x, C'.adjoint y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right C' x y).symm
    calc ⟪C x, y⟫_ℂ = ⟪C' x, y⟫_ℂ := rfl
      _ = ⟪x, C'.adjoint y⟫_ℂ := hadj
      _ = ⟪x, U y⟫_ℂ := rfl
      _ = ⟪U (U.symm x), U y⟫_ℂ := by rw [U.apply_symm_apply]
      _ = ⟪U.symm x, y⟫_ℂ := U.inner_map_map (U.symm x) y
  exact
    { toLinearEquiv := C.toLinearEquiv
      norm_map' := fun x ↦ by
        change ‖C x‖ = ‖x‖
        rw [hCU x, U.symm.norm_map] }

@[simp]
theorem coe_linearIsometryEquiv_of_map_isParsevalFrame (C : H₁ ≃L[ℂ] H₂) {f : ι → H₁} {g : ι → H₂}
    (hf : IsParsevalFrame ℂ f) (hg : IsParsevalFrame ℂ g) (hfg : ∀ p, C (f p) = g p) (x : H₁) :
    linearIsometryEquiv_of_map_isParsevalFrame C hf hg hfg x = C x := by
  rfl

/-- **Lemma 3.2 (unilateral case)**: if two
unilateral Parseval-tuples are similar, then they are unitarily equivalent. -/
theorem AreSimilar.areUnitarilyEquivalent_of_isUnilateralParseval
    {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂} {hT₁ : IsUnit T₁} {hT₂ : IsUnit T₂}
    {v : I → H₁} {w : I → H₂} (hP₁ : IsUnilateralParseval T₁ hT₁ L₁ v)
    (hP₂ : IsUnilateralParseval T₂ hT₂ L₂ w) (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  let U := linearIsometryEquiv_of_map_isParsevalFrame C (isUnilateralParseval_iff.mp hP₁)
    (isUnilateralParseval_iff.mp hP₂)
    (map_unilateralOrbit hT₁ hT₂ C.toContinuousLinearMap hv hT hL)
  refine areUnitarilyEquivalent_iff.mpr ⟨U, fun i ↦ hv i, ?_, ?_⟩
  · ext x; exact congrArg (fun A : H₁ →L[ℂ] H₂ ↦ A x) hT
  · ext x; exact congrArg (fun A : H₁ →L[ℂ] H₂ ↦ A x) hL

/-- **Lemma 3.2 (bilateral case)**: if two
bilateral Parseval-tuples are similar, then they are unitarily equivalent. -/
theorem AreSimilar.areUnitarilyEquivalent_of_isBilateralParseval
    {T₁ L₁ : H₁ →L[ℂ] H₁} {T₂ L₂ : H₂ →L[ℂ] H₂} {hT₁ : IsUnit T₁} {hL₁ : IsUnit L₁}
    {hT₂ : IsUnit T₂} {hL₂ : IsUnit L₂} {v : I → H₁} {w : I → H₂}
    (hP₁ : IsBilateralParseval T₁ hT₁ L₁ hL₁ v) (hP₂ : IsBilateralParseval T₂ hT₂ L₂ hL₂ w)
    (hSim : AreSimilar T₁ L₁ v T₂ L₂ w) :
    AreUnitarilyEquivalent T₁ L₁ v T₂ L₂ w := by
  rcases areSimilar_iff.mp hSim with ⟨C, hv, hT, hL⟩
  let U := linearIsometryEquiv_of_map_isParsevalFrame C (isBilateralParseval_iff.mp hP₁)
    (isBilateralParseval_iff.mp hP₂)
    (map_bilateralOrbit hT₁ hL₁ hT₂ hL₂ C.toContinuousLinearMap hv hT hL)
  refine areUnitarilyEquivalent_iff.mpr ⟨U, fun i ↦ hv i, ?_, ?_⟩
  · ext x; exact congrArg (fun A : H₁ →L[ℂ] H₂ ↦ A x) hT
  · ext x; exact congrArg (fun A : H₁ →L[ℂ] H₂ ↦ A x) hL

end SimilarityLemmas

end Papers.arxiv_2206_11660
