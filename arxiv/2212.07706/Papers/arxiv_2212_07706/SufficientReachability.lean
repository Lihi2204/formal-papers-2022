/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellison, Bertrand Jouve, Lewi Stone,
   "Switching checkerboards in (0,1)-matrices", arXiv:2212.07706,
   https://arxiv.org/abs/2212.07706, DOI: https://doi.org/10.1016/j.laa.2023.10.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07706.OrientedReachability

/-!
# Contour Motif Cropping, Sufficient Reachability Condition, and Conjecture

Formalization of Section 2.2 (Theorem 3 / `\label{SC}` and Conjecture 1) and Appendix A.2
(Figure 7 / `\label{pans}`, Lemma 5 / `\label{shadok}`, and proof of `\label{SC}`) of Ellison,
Jouve, and Stone, *Switching Checkerboards* (`arXiv:2212.07706`):

1. **Contour motif definitions and existence (`IsContourMotif1`, `IsContourMotif2`,
   `IsContourMotif3`, `IsContourMotif`, `exists_contourMotif_of_isSimplyConnectedPolyomino`)**:
   every simply connected polyomino contains a nonempty lattice rectangle satisfying one of the
   three contour motifs of Figure 7 (`IsContourMotif1`, `IsContourMotif2`, `IsContourMotif3`) whose
   removal either exhausts the polyomino or leaves a simply connected polyomino.
2. **Sufficient condition for oriented reachability
   (`reflTransGen_posSwitchStep_of_simplyConnected_lipschitz`,
   `reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz`)**:
   if `A, A' ∈ binaryMatrixSet R C` and `M = A' - A` admits a nonnegative unitary switching
   decomposition `T` whose nonempty level sets `levelCells T ℓ` (`ℓ ≥ 1`) have simply connected
   connected components (`IsLevelSimplyConnected T`) and whose adjacent entries differ by at most
   `1` (`IsChebyshevLipschitz T`), then `A` reaches `A'` by a directed sequence of positive
   checkerboard switches in `orientedMatrixDigraph R C`.
3. **Oriented Reachability Conjecture (`OrientedReachabilityConjecture`)**:
   open conjecture of Section 2.2 asserting that Conditions (i) and (ii) alone characterize
   directed reachability across all marginal classes `(R, C)` and binary pairs `A, A' ∈
   binaryMatrixSet R C` realizing `M = A' - A ∈ {-1, 0, 1}^{p × q}`, together with
   `not_orientedReachabilityConjecture_fixed_marginals` disproving the fixed-`(R, C)` literal
   reading.

## Main declarations

* `Papers.arxiv_2212_07706.IsContourMotif1`, `Papers.arxiv_2212_07706.IsContourMotif2`,
  `Papers.arxiv_2212_07706.IsContourMotif3`, `Papers.arxiv_2212_07706.IsContourMotif`,
  `Papers.arxiv_2212_07706.exists_contourMotif_of_isSimplyConnectedPolyomino`
* `Papers.arxiv_2212_07706.reflTransGen_posSwitchStep_of_simplyConnected_lipschitz`
* `Papers.arxiv_2212_07706.reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz`
* `Papers.arxiv_2212_07706.ex1_simplyConnected_lipschitz_witness`
* `Papers.arxiv_2212_07706.OrientedReachabilityConjecture`,
  `Papers.arxiv_2212_07706.not_orientedReachabilityConjecture_fixed_marginals`

## Source correspondence

Corresponds to `Chb_Arxiv.tex`, Section 2.2 (lines 578–599) and
Appendix A.2 (lines 845–933):

* Figure 7 `\label{pans}` (lines 860–899) and `\label{shadok}` (Appendix Lemma 5, lines 902–922):
  `IsContourMotif1`, `IsContourMotif2`, `IsContourMotif3`, `IsContourMotif`,
  `exists_contourMotif_of_isSimplyConnectedPolyomino`.
* `\label{SC}` (Theorem 3, lines 578–586, and Appendix proof, lines 926–933):
  `reflTransGen_posSwitchStep_of_simplyConnected_lipschitz`,
  `reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz`.
* Conjecture 1 (`\begin{conj}`, lines 593–599): `OrientedReachabilityConjecture`,
  `not_orientedReachabilityConjecture_fixed_marginals`.

## Formalization Notes

See `README.md#formalization-notes` (Conjecture 1 marginal-quantification note and
counterexample `not_orientedReachabilityConjecture_fixed_marginals`).
-/

@[expose] public section

namespace Papers.arxiv_2212_07706

open Finset Relation Matrix Combinatorics.Grid

/-! ### 1. Figure 7 contour motifs and Lemma 5 for simply connected polyominoes -/

/-- **Contour Motif 1** (Figure 7): `P` consists of a single nonempty lattice rectangle
`[x₁, x₂) × [y₁, y₂)`. -/
def IsContourMotif1 (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  x₁ < x₂ ∧ y₁ < y₂ ∧ P = rectFinset x₁ x₂ y₁ y₂

/-- Definitional unfolding of `IsContourMotif1`. -/
lemma isContourMotif1_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsContourMotif1 P x₁ x₂ y₁ y₂ = (x₁ < x₂ ∧ y₁ < y₂ ∧ P = rectFinset x₁ x₂ y₁ y₂) := rfl

/-- Logical characterization of `IsContourMotif1`. -/
@[simp, grind =] lemma isContourMotif1_iff {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsContourMotif1 P x₁ x₂ y₁ y₂ ↔ x₁ < x₂ ∧ y₁ < y₂ ∧ P = rectFinset x₁ x₂ y₁ y₂ := Iff.rfl

/-- Combined contour-motif predicate: `[x₁, x₂) × [y₁, y₂)` is either all of `P` (Motif 1) or a
3-side-exposed attached rectangle (`IsExposedRect`) along its bottom, top, left, or right side. -/
def IsContourMotif (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  IsContourMotif1 P x₁ x₂ y₁ y₂ ∨ IsExposedRect P x₁ x₂ y₁ y₂

/-- Definitional unfolding of `IsContourMotif`. -/
lemma isContourMotif_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsContourMotif P x₁ x₂ y₁ y₂ =
      (IsContourMotif1 P x₁ x₂ y₁ y₂ ∨ IsExposedRect P x₁ x₂ y₁ y₂) := rfl

/-- Logical characterization of `IsContourMotif`. -/
@[simp, grind =] lemma isContourMotif_iff {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsContourMotif P x₁ x₂ y₁ y₂ ↔
      IsContourMotif1 P x₁ x₂ y₁ y₂ ∨ IsExposedRect P x₁ x₂ y₁ y₂ := Iff.rfl

/-- **Contour Motif 2** (Figure 7): `[x₁, x₂) × [y₁, y₂) ⊂ P` is a 3-side-exposed attached
rectangle both of whose inner corners adjacent to the attached side belong to `P`. -/
def IsContourMotif2 (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  (IsExposedRectBottom P x₁ x₂ y₁ y₂ ∧ (x₁ - 1, y₁ - 1) ∈ P ∧ (x₂, y₁ - 1) ∈ P) ∨
    (IsExposedRectTop P x₁ x₂ y₁ y₂ ∧ (x₁ - 1, y₂) ∈ P ∧ (x₂, y₂) ∈ P) ∨
    (IsExposedRectLeft P x₁ x₂ y₁ y₂ ∧ (x₁ - 1, y₁ - 1) ∈ P ∧ (x₁ - 1, y₂) ∈ P) ∨
    (IsExposedRectRight P x₁ x₂ y₁ y₂ ∧ (x₂, y₁ - 1) ∈ P ∧ (x₂, y₂) ∈ P)

/-- Definitional unfolding of `IsContourMotif2`. -/
lemma isContourMotif2_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsContourMotif2 P x₁ x₂ y₁ y₂ =
      ((IsExposedRectBottom P x₁ x₂ y₁ y₂ ∧ (x₁ - 1, y₁ - 1) ∈ P ∧ (x₂, y₁ - 1) ∈ P) ∨
        (IsExposedRectTop P x₁ x₂ y₁ y₂ ∧ (x₁ - 1, y₂) ∈ P ∧ (x₂, y₂) ∈ P) ∨
        (IsExposedRectLeft P x₁ x₂ y₁ y₂ ∧ (x₁ - 1, y₁ - 1) ∈ P ∧ (x₁ - 1, y₂) ∈ P) ∨
        (IsExposedRectRight P x₁ x₂ y₁ y₂ ∧ (x₂, y₁ - 1) ∈ P ∧ (x₂, y₂) ∈ P)) := rfl

/-- **Contour Motif 3** (Figure 7): `[x₁, x₂) × [y₁, y₂) ⊂ P` is a 3-side-exposed attached
rectangle with precisely one of its two inner corners adjacent to the attached side in `P`. -/
def IsContourMotif3 (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) : Prop :=
  (IsExposedRectBottom P x₁ x₂ y₁ y₂ ∧
      (((x₁ - 1, y₁ - 1) ∈ P ∧ (x₂, y₁ - 1) ∉ P) ∨
       ((x₁ - 1, y₁ - 1) ∉ P ∧ (x₂, y₁ - 1) ∈ P))) ∨
    (IsExposedRectTop P x₁ x₂ y₁ y₂ ∧
      (((x₁ - 1, y₂) ∈ P ∧ (x₂, y₂) ∉ P) ∨
       ((x₁ - 1, y₂) ∉ P ∧ (x₂, y₂) ∈ P))) ∨
    (IsExposedRectLeft P x₁ x₂ y₁ y₂ ∧
      (((x₁ - 1, y₁ - 1) ∈ P ∧ (x₁ - 1, y₂) ∉ P) ∨
       ((x₁ - 1, y₁ - 1) ∉ P ∧ (x₁ - 1, y₂) ∈ P))) ∨
    (IsExposedRectRight P x₁ x₂ y₁ y₂ ∧
      (((x₂, y₁ - 1) ∈ P ∧ (x₂, y₂) ∉ P) ∨
       ((x₂, y₁ - 1) ∉ P ∧ (x₂, y₂) ∈ P)))

/-- Definitional unfolding of `IsContourMotif3`. -/
lemma isContourMotif3_def (P : Finset (ℤ × ℤ)) (x₁ x₂ y₁ y₂ : ℤ) :
    IsContourMotif3 P x₁ x₂ y₁ y₂ =
      ((IsExposedRectBottom P x₁ x₂ y₁ y₂ ∧
          (((x₁ - 1, y₁ - 1) ∈ P ∧ (x₂, y₁ - 1) ∉ P) ∨
           ((x₁ - 1, y₁ - 1) ∉ P ∧ (x₂, y₁ - 1) ∈ P))) ∨
        (IsExposedRectTop P x₁ x₂ y₁ y₂ ∧
          (((x₁ - 1, y₂) ∈ P ∧ (x₂, y₂) ∉ P) ∨
           ((x₁ - 1, y₂) ∉ P ∧ (x₂, y₂) ∈ P))) ∨
        (IsExposedRectLeft P x₁ x₂ y₁ y₂ ∧
          (((x₁ - 1, y₁ - 1) ∈ P ∧ (x₁ - 1, y₂) ∉ P) ∨
           ((x₁ - 1, y₁ - 1) ∉ P ∧ (x₁ - 1, y₂) ∈ P))) ∨
        (IsExposedRectRight P x₁ x₂ y₁ y₂ ∧
          (((x₂, y₁ - 1) ∈ P ∧ (x₂, y₂) ∉ P) ∨
           ((x₂, y₁ - 1) ∉ P ∧ (x₂, y₂) ∈ P)))) := rfl

/-- Partition of any whole-rectangle or 3-side-exposed attached subrectangle into Contour Motifs
1, 2, and 3. -/
theorem isContourMotif_iff_one_or_two_or_three {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ} :
    IsContourMotif P x₁ x₂ y₁ y₂ ↔
      IsContourMotif1 P x₁ x₂ y₁ y₂ ∨
      IsContourMotif2 P x₁ x₂ y₁ y₂ ∨
      IsContourMotif3 P x₁ x₂ y₁ y₂ := by
  rw [isContourMotif_iff, isExposedRect_iff, isContourMotif2_def, isContourMotif3_def]
  constructor
  · rintro (h1 | hB | hT | hL | hR)
    · exact Or.inl h1
    · rcases hB.2.2.2.2.2.2.2 with hc1 | hc2
      · by_cases hc2' : (x₂, y₁ - 1) ∈ P
        · exact Or.inr (Or.inl (Or.inl ⟨hB, hc1, hc2'⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hB, Or.inl ⟨hc1, hc2'⟩⟩))
      · by_cases hc1' : (x₁ - 1, y₁ - 1) ∈ P
        · exact Or.inr (Or.inl (Or.inl ⟨hB, hc1', hc2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hB, Or.inr ⟨hc1', hc2⟩⟩))
    · rcases hT.2.2.2.2.2.2.2 with hc1 | hc2
      · by_cases hc2' : (x₂, y₂) ∈ P
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hT, hc1, hc2'⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, Or.inl ⟨hc1, hc2'⟩⟩)))
      · by_cases hc1' : (x₁ - 1, y₂) ∈ P
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hT, hc1', hc2⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, Or.inr ⟨hc1', hc2⟩⟩)))
    · rcases hL.2.2.2.2.2.2.2 with hc1 | hc2
      · by_cases hc2' : (x₁ - 1, y₂) ∈ P
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hL, hc1, hc2'⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL, Or.inl ⟨hc1, hc2'⟩⟩))))
      · by_cases hc1' : (x₁ - 1, y₁ - 1) ∈ P
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨hL, hc1', hc2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL, Or.inr ⟨hc1', hc2⟩⟩))))
    · rcases hR.2.2.2.2.2.2.2 with hc1 | hc2
      · by_cases hc2' : (x₂, y₂) ∈ P
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hR, hc1, hc2'⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hR, Or.inl ⟨hc1, hc2'⟩⟩))))
      · by_cases hc1' : (x₂, y₁ - 1) ∈ P
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hR, hc1', hc2⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hR, Or.inr ⟨hc1', hc2⟩⟩))))
  · rintro (h1 | (hB | hT | hL | hR) | (hB | hT | hL | hR))
    · exact Or.inl h1
    · exact Or.inr (Or.inl hB.1)
    · exact Or.inr (Or.inr (Or.inl hT.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hL.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hR.1)))
    · exact Or.inr (Or.inl hB.1)
    · exact Or.inr (Or.inr (Or.inl hT.1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hL.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hR.1)))

/-- Contour Motifs 1 and 2 are mutually exclusive. -/
lemma IsContourMotif1.not_isContourMotif2 {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ}
    (h1 : IsContourMotif1 P x₁ x₂ y₁ y₂) : ¬ IsContourMotif2 P x₁ x₂ y₁ y₂ := by
  rw [isContourMotif1_iff] at h1
  rw [isContourMotif2_def]
  rintro (hB | hT | hL | hR)
  · exact hB.1.2.2.1.ne h1.2.2.symm
  · exact hT.1.2.2.1.ne h1.2.2.symm
  · exact hL.1.2.2.1.ne h1.2.2.symm
  · exact hR.1.2.2.1.ne h1.2.2.symm

/-- Contour Motifs 1 and 3 are mutually exclusive. -/
lemma IsContourMotif1.not_isContourMotif3 {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ}
    (h1 : IsContourMotif1 P x₁ x₂ y₁ y₂) : ¬ IsContourMotif3 P x₁ x₂ y₁ y₂ := by
  rw [isContourMotif1_iff] at h1
  rw [isContourMotif3_def]
  rintro (hB | hT | hL | hR)
  · exact hB.1.2.2.1.ne h1.2.2.symm
  · exact hT.1.2.2.1.ne h1.2.2.symm
  · exact hL.1.2.2.1.ne h1.2.2.symm
  · exact hR.1.2.2.1.ne h1.2.2.symm

/-- Contour Motifs 2 and 3 are mutually exclusive. -/
lemma IsContourMotif2.not_isContourMotif3 {P : Finset (ℤ × ℤ)} {x₁ x₂ y₁ y₂ : ℤ}
    (h2 : IsContourMotif2 P x₁ x₂ y₁ y₂) : ¬ IsContourMotif3 P x₁ x₂ y₁ y₂ := by
  rw [isContourMotif2_def] at h2
  rw [isContourMotif3_def]
  rcases h2 with ⟨hB, hb1, hb2⟩ | ⟨hT, ht1, ht2⟩ | ⟨hL, hl1, hl2⟩ | ⟨hR, hr1, hr2⟩
  · rintro (⟨_, (⟨_, hn⟩ | ⟨hn, _⟩)⟩ | ⟨hT, _⟩ | ⟨hL, _⟩ | ⟨hR, _⟩)
    · exact hn hb2
    · exact hn hb1
    · exact hT.2.2.2.2.1 x₁ le_rfl hB.1 (hB.2.2.2.1 x₁ le_rfl hB.1)
    · exact hL.2.2.2.2.2.1 x₁ le_rfl hB.1 (hB.2.2.2.1 x₁ le_rfl hB.1)
    · exact hR.2.2.2.2.2.1 x₁ le_rfl hB.1 (hB.2.2.2.1 x₁ le_rfl hB.1)
  · rintro (⟨hB, _⟩ | ⟨_, (⟨_, hn⟩ | ⟨hn, _⟩)⟩ | ⟨hL, _⟩ | ⟨hR, _⟩)
    · exact hB.2.2.2.2.1 x₁ le_rfl hT.1 (hT.2.2.2.1 x₁ le_rfl hT.1)
    · exact hn ht2
    · exact hn ht1
    · exact hL.2.2.2.2.2.2.1 x₁ le_rfl hT.1 (hT.2.2.2.1 x₁ le_rfl hT.1)
    · exact hR.2.2.2.2.2.2.1 x₁ le_rfl hT.1 (hT.2.2.2.1 x₁ le_rfl hT.1)
  · rintro (⟨hB, _⟩ | ⟨hT, _⟩ | ⟨_, (⟨_, hn⟩ | ⟨hn, _⟩)⟩ | ⟨hR, _⟩)
    · exact hB.2.2.2.2.2.1 y₁ le_rfl hL.2.1 (hL.2.2.2.1 y₁ le_rfl hL.2.1)
    · exact hT.2.2.2.2.2.1 y₁ le_rfl hL.2.1 (hL.2.2.2.1 y₁ le_rfl hL.2.1)
    · exact hn hl2
    · exact hn hl1
    · exact hR.2.2.2.2.1 y₁ le_rfl hL.2.1 (hL.2.2.2.1 y₁ le_rfl hL.2.1)
  · rintro (⟨hB, _⟩ | ⟨hT, _⟩ | ⟨hL, _⟩ | ⟨_, (⟨_, hn⟩ | ⟨hn, _⟩)⟩)
    · exact hB.2.2.2.2.2.2.1 y₁ le_rfl hR.2.1 (hR.2.2.2.1 y₁ le_rfl hR.2.1)
    · exact hT.2.2.2.2.2.2.1 y₁ le_rfl hR.2.1 (hR.2.2.2.1 y₁ le_rfl hR.2.1)
    · exact hL.2.2.2.2.1 y₁ le_rfl hR.2.1 (hR.2.2.2.1 y₁ le_rfl hR.2.1)
    · exact hn hr2
    · exact hn hr1

/-- **Contour Motif Lemma** (Lemma 5 / `\label{shadok}`): on the contour of any simply connected
polyomino `P`, there exists a nonempty lattice rectangle `rectFinset x₁ x₂ y₁ y₂ ⊆ P` realizing
Contour Motif 1, 2, or 3 (disjointly) such that either `P = rectFinset x₁ x₂ y₁ y₂` or
`P \ rectFinset x₁ x₂ y₁ y₂` is again a simply connected polyomino. -/
theorem exists_contourMotif_of_isSimplyConnectedPolyomino {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) :
    ∃ x₁ x₂ y₁ y₂ : ℤ, x₁ < x₂ ∧ y₁ < y₂ ∧
      rectFinset x₁ x₂ y₁ y₂ ⊆ P ∧
      (rectFinset x₁ x₂ y₁ y₂).Nonempty ∧
      (IsContourMotif1 P x₁ x₂ y₁ y₂ ∨
        IsContourMotif2 P x₁ x₂ y₁ y₂ ∨
        IsContourMotif3 P x₁ x₂ y₁ y₂) ∧
      (P = rectFinset x₁ x₂ y₁ y₂ ∨
        IsSimplyConnectedPolyomino (P \ rectFinset x₁ x₂ y₁ y₂)) := by
  obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hsub, hne, hleaf, hrem⟩ := hP.exists_leaf_rect_crop
  have hM : IsContourMotif P x₁ x₂ y₁ y₂ := by
    rcases hleaf with heq | hexp
    · exact Or.inl ⟨hx, hy, heq⟩
    · exact Or.inr hexp
  exact ⟨x₁, x₂, y₁, y₂, hx, hy, hsub, hne, isContourMotif_iff_one_or_two_or_three.mp hM, hrem⟩

/-! ### 2. Corner evaluation and cropping invariance for maximum-level motifs -/

section SufficientReachabilityProof

variable {p q : ℕ}

private lemma extCoeff_eq_max_or_pred_of_adj {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    (hLip : IsChebyshevLipschitz T) {m : ℕ} (hm : 1 ≤ m)
    (hmax : ∀ a b, T a b ≤ m)
    {C : (polyominoGraph (levelCells T m)).ConnectedComponent}
    {x y u v : ℤ} (hxy : (x, y) ∈ componentCells (levelCells T m) C)
    (hdx : (u - x).natAbs ≤ 1) (hdy : (v - y).natAbs ≤ 1) :
    ((u, v) ∈ componentCells (levelCells T m) C →
      extCoeff (fun a b ↦ (T a b : ℤ)) u v = (m : ℤ)) ∧
    ((u, v) ∉ componentCells (levelCells T m) C →
      (u, v) ∉ levelCells T m ∧
        (0 ≤ u ∧ u < p - 1 ∧ 0 ≤ v ∧ v < q - 1 →
          extCoeff (fun a b ↦ (T a b : ℤ)) u v = (m : ℤ) - 1) ∧
        (¬(0 ≤ u ∧ u < p - 1 ∧ 0 ≤ v ∧ v < q - 1) →
          extCoeff (fun a b ↦ (T a b : ℤ)) u v = 0)) := by
  have hxyL : (x, y) ∈ levelCells T m := componentCells_subset _ _ hxy
  obtain ⟨⟨hx0, hxp⟩, ⟨hy0, hyq⟩⟩ := bounds_of_mem_levelCells hxyL
  have hTxy : extCoeff (fun a b ↦ (T a b : ℤ)) x y = (m : ℤ) := by
    have hge := (mem_levelCells_iff_extCoeff hm).mp hxyL
    let ax : Fin (p - 1) := ⟨x.toNat, by omega⟩
    let by_ : Fin (q - 1) := ⟨y.toNat, by omega⟩
    have hx_eq : (ax.1 : ℤ) = x := by dsimp [ax]; omega
    have hy_eq : (by_.1 : ℤ) = y := by dsimp [by_]; omega
    have hle : T ax by_ ≤ m := hmax ax by_
    rw [← hx_eq, ← hy_eq, extCoeff_of_mem] at hge ⊢
    omega
  constructor
  · intro huv
    have huvL : (u, v) ∈ levelCells T m := componentCells_subset _ _ huv
    obtain ⟨⟨hu0, hup⟩, ⟨hv0, hvq⟩⟩ := bounds_of_mem_levelCells huvL
    have hge := (mem_levelCells_iff_extCoeff hm).mp huvL
    let au : Fin (p - 1) := ⟨u.toNat, by omega⟩
    let bv : Fin (q - 1) := ⟨v.toNat, by omega⟩
    have hu_eq : (au.1 : ℤ) = u := by dsimp [au]; omega
    have hv_eq : (bv.1 : ℤ) = v := by dsimp [bv]; omega
    have hle := hmax au bv
    rw [← hu_eq, ← hv_eq, extCoeff_of_mem] at hge ⊢
    omega
  · intro hnotC
    have hnotL : (u, v) ∉ levelCells T m := by
      intro huvL
      have hsame := not_corner_touching_connectedComponents_levelCells hA hA' hT hm
        ⟨(u, v), huvL⟩ ⟨(x, y), hxyL⟩ hdx hdy
      have hC_eq : (polyominoGraph (levelCells T m)).connectedComponentMk ⟨(x, y), hxyL⟩ = C :=
        (mem_componentCells.mp hxy).2
      exact hnotC (mem_componentCells.mpr ⟨huvL, hsame.trans hC_eq⟩)
    refine ⟨hnotL, fun hin ↦ ?_, fun hout ↦ ?_⟩
    · let ax : Fin (p - 1) := ⟨x.toNat, by omega⟩
      let by_ : Fin (q - 1) := ⟨y.toNat, by omega⟩
      let au : Fin (p - 1) := ⟨u.toNat, by omega⟩
      let bv : Fin (q - 1) := ⟨v.toNat, by omega⟩
      have hx_eq : (ax.1 : ℤ) = x := by dsimp [ax]; omega
      have hy_eq : (by_.1 : ℤ) = y := by dsimp [by_]; omega
      have hu_eq : (au.1 : ℤ) = u := by dsimp [au]; omega
      have hv_eq : (bv.1 : ℤ) = v := by dsimp [bv]; omega
      have hlt : extCoeff (fun a b ↦ (T a b : ℤ)) u v < (m : ℤ) := by
        have := (mem_levelCells_iff_extCoeff hm).not.mp hnotL; omega
      have hlip := hLip ax au by_ bv (by omega) (by omega)
      rw [← hx_eq, ← hy_eq, extCoeff_of_mem] at hTxy
      rw [← hu_eq, ← hv_eq, extCoeff_of_mem] at hlt ⊢
      omega
    · exact extCoeff_of_not_mem (fun a b ↦ (T a b : ℤ)) (by omega)

/-- Exact corner evaluation of `M = A' - A` at any grid intersection `(r, c)` adjacent to a cell
`(x, y) ∈ P`, where `P = componentCells (levelCells T m) C`: `M r c` depends solely on the
indicator values of the four incident cells in `P`, even along the outer boundary of the matrix. -/
private lemma diff_corner_eq_indicator_sum {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    (hLip : IsChebyshevLipschitz T) {m : ℕ} (hm : 1 ≤ m) (hmax : ∀ a b, T a b ≤ m)
    {C : (polyominoGraph (levelCells T m)).ConnectedComponent}
    {x y : ℤ} (hxy : (x, y) ∈ componentCells (levelCells T m) C)
    (r : Fin p) (c : Fin q)
    (hr : (r.1 : ℤ) = x ∨ (r.1 : ℤ) = x + 1) (hc : (c.1 : ℤ) = y ∨ (c.1 : ℤ) = y + 1) :
    (A'.map Int.ofNat - A.map Int.ofNat) r c =
      (if ((r.1 : ℤ), (c.1 : ℤ)) ∈ componentCells (levelCells T m) C then (1 : ℤ) else 0) +
      (if ((r.1 : ℤ) - 1, (c.1 : ℤ) - 1) ∈ componentCells (levelCells T m) C then 1 else 0) -
      (if ((r.1 : ℤ), (c.1 : ℤ) - 1) ∈ componentCells (levelCells T m) C then 1 else 0) -
      (if ((r.1 : ℤ) - 1, (c.1 : ℤ)) ∈ componentCells (levelCells T m) C then 1 else 0) := by
  have heq := entry_eq_extCoeff_diff hT r c
  dsimp only at heq
  have hdiff_bnd : -1 ≤ (A'.map Int.ofNat - A.map Int.ofNat) r c ∧
      (A'.map Int.ofNat - A.map Int.ofNat) r c ≤ 1 := by
    simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast]
    rcases hA r c with ha | ha <;> rcases hA' r c with ha' | ha' <;> omega
  obtain ⟨⟨hx0, hxp⟩, ⟨hy0, hyq⟩⟩ := bounds_of_mem_levelCells (componentCells_subset _ _ hxy)
  have eval_in : ∀ u v : ℤ, (u - x).natAbs ≤ 1 → (v - y).natAbs ≤ 1 →
      0 ≤ u ∧ u < p - 1 ∧ 0 ≤ v ∧ v < q - 1 →
      extCoeff (fun a b ↦ (T a b : ℤ)) u v =
        ((m : ℤ) - 1) +
          (if (u, v) ∈ componentCells (levelCells T m) C then (1 : ℤ) else 0) := by
    intro u v hdu hdv hin
    have h := extCoeff_eq_max_or_pred_of_adj hA hA' hT hLip hm hmax hxy hdu hdv
    by_cases hmem : (u, v) ∈ componentCells (levelCells T m) C
    · rw [h.1 hmem]; simp [hmem]
    · rw [(h.2 hmem).2.1 hin]; simp [hmem]
  have eval_out : ∀ u v : ℤ, ¬(0 ≤ u ∧ u < p - 1 ∧ 0 ≤ v ∧ v < q - 1) →
      extCoeff (fun a b ↦ (T a b : ℤ)) u v = 0 ∧
        (u, v) ∉ componentCells (levelCells T m) C := by
    intro u v hout
    refine ⟨extCoeff_of_not_mem (fun a b ↦ (T a b : ℤ)) (by omega), fun hm' ↦ ?_⟩
    obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := bounds_of_mem_levelCells (componentCells_subset _ _ hm')
    omega
  set P := componentCells (levelCells T m) C
  set i₁ : ℤ := if ((r.1 : ℤ), (c.1 : ℤ)) ∈ P then 1 else 0
  set i₂ : ℤ := if ((r.1 : ℤ) - 1, (c.1 : ℤ) - 1) ∈ P then 1 else 0
  set i₃ : ℤ := if ((r.1 : ℤ), (c.1 : ℤ) - 1) ∈ P then 1 else 0
  set i₄ : ℤ := if ((r.1 : ℤ) - 1, (c.1 : ℤ)) ∈ P then 1 else 0
  -- Split `(r.1, c.1)` into the 9 grid zones (interior, 4 edges, 4 corners).
  by_cases hr0 : (r.1 : ℤ) = 0
  · have h2 := eval_out ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega)
    have h4 := eval_out ((r.1 : ℤ) - 1) c.1 (by omega)
    have hi2 : i₂ = 0 := by simp [i₂, h2.2]
    have hi4 : i₄ = 0 := by simp [i₄, h4.2]
    by_cases hc0 : (c.1 : ℤ) = 0
    · have h3 := eval_out r.1 ((c.1 : ℤ) - 1) (by omega)
      have h1 := eval_in r.1 c.1 (by omega) (by omega) (by omega)
      have hi3 : i₃ = 0 := by simp [i₃, h3.2]
      have h1mem : ((r.1 : ℤ), (c.1 : ℤ)) ∈ P := by
        have hx0' : (r.1 : ℤ) = x := by omega
        have hy0' : (c.1 : ℤ) = y := by omega
        rwa [hx0', hy0']
      have hi1 : i₁ = 1 := by simp [i₁, h1mem]
      rw [h1, h2.1, h3.1, h4.1] at heq
      change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
      omega
    · by_cases hcq : (c.1 : ℤ) = q - 1
      · have h1 := eval_out r.1 c.1 (by omega)
        have h3 := eval_in r.1 ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
        have hi1 : i₁ = 0 := by simp [i₁, h1.2]
        have h3mem : ((r.1 : ℤ), (c.1 : ℤ) - 1) ∈ P := by
          have hx0' : (r.1 : ℤ) = x := by omega
          have hy0' : (c.1 : ℤ) - 1 = y := by omega
          rwa [hx0', hy0']
        have hi3 : i₃ = 1 := by simp [i₃, h3mem]
        rw [h1.1, h2.1, h3, h4.1] at heq
        change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
        omega
      · have h1 := eval_in r.1 c.1 (by omega) (by omega) (by omega)
        have h3 := eval_in r.1 ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
        rw [h1, h2.1, h3, h4.1] at heq
        change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
        omega
  · by_cases hrp : (r.1 : ℤ) = p - 1
    · have h1 := eval_out r.1 c.1 (by omega)
      have h3 := eval_out r.1 ((c.1 : ℤ) - 1) (by omega)
      have hi1 : i₁ = 0 := by simp [i₁, h1.2]
      have hi3 : i₃ = 0 := by simp [i₃, h3.2]
      by_cases hc0 : (c.1 : ℤ) = 0
      · have h2 := eval_out ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega)
        have h4 := eval_in ((r.1 : ℤ) - 1) c.1 (by omega) (by omega) (by omega)
        have hi2 : i₂ = 0 := by simp [i₂, h2.2]
        have h4mem : ((r.1 : ℤ) - 1, (c.1 : ℤ)) ∈ P := by
          have hx0' : (r.1 : ℤ) - 1 = x := by omega
          have hy0' : (c.1 : ℤ) = y := by omega
          rwa [hx0', hy0']
        have hi4 : i₄ = 1 := by simp [i₄, h4mem]
        rw [h1.1, h2.1, h3.1, h4] at heq
        change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
        omega
      · by_cases hcq : (c.1 : ℤ) = q - 1
        · have h4 := eval_out ((r.1 : ℤ) - 1) c.1 (by omega)
          have h2 := eval_in ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
          have hi4 : i₄ = 0 := by simp [i₄, h4.2]
          have h2mem : ((r.1 : ℤ) - 1, (c.1 : ℤ) - 1) ∈ P := by
            have hx0' : (r.1 : ℤ) - 1 = x := by omega
            have hy0' : (c.1 : ℤ) - 1 = y := by omega
            rwa [hx0', hy0']
          have hi2 : i₂ = 1 := by simp [i₂, h2mem]
          rw [h1.1, h2, h3.1, h4.1] at heq
          change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
          omega
        · have h2 := eval_in ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
          have h4 := eval_in ((r.1 : ℤ) - 1) c.1 (by omega) (by omega) (by omega)
          rw [h1.1, h2, h3.1, h4] at heq
          change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
          omega
    · by_cases hc0 : (c.1 : ℤ) = 0
      · have h2 := eval_out ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega)
        have h3 := eval_out r.1 ((c.1 : ℤ) - 1) (by omega)
        have h1 := eval_in r.1 c.1 (by omega) (by omega) (by omega)
        have h4 := eval_in ((r.1 : ℤ) - 1) c.1 (by omega) (by omega) (by omega)
        have hi2 : i₂ = 0 := by simp [i₂, h2.2]
        have hi3 : i₃ = 0 := by simp [i₃, h3.2]
        rw [h1, h2.1, h3.1, h4] at heq
        change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
        omega
      · by_cases hcq : (c.1 : ℤ) = q - 1
        · have h1 := eval_out r.1 c.1 (by omega)
          have h4 := eval_out ((r.1 : ℤ) - 1) c.1 (by omega)
          have h2 := eval_in ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
          have h3 := eval_in r.1 ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
          have hi1 : i₁ = 0 := by simp [i₁, h1.2]
          have hi4 : i₄ = 0 := by simp [i₄, h4.2]
          rw [h1.1, h2, h3, h4.1] at heq
          change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
          omega
        · have h1 := eval_in r.1 c.1 (by omega) (by omega) (by omega)
          have h2 := eval_in ((r.1 : ℤ) - 1) ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
          have h3 := eval_in r.1 ((c.1 : ℤ) - 1) (by omega) (by omega) (by omega)
          have h4 := eval_in ((r.1 : ℤ) - 1) c.1 (by omega) (by omega) (by omega)
          rw [h1, h2, h3, h4] at heq
          change (A'.map Int.ofNat - A.map Int.ofNat) r c = i₁ + i₂ - i₃ - i₄
          omega

/-- If `M = A' - A` has the sign pattern `(+1, +1, -1, -1)` at corners `(i, k), (j, l), (i, l),
(j, k)` with at most one of the four entries relaxed to `0`, then either `A` has a negative
checkerboard at `(i, j, k, l)` or `A'` has a positive checkerboard at `(i, j, k, l)`. -/
private lemma checkerboard_of_corner_signs {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {i j : Fin p} {k l : Fin q} (hij : i < j) (hkl : k < l)
    (hpat :
      ((A'.map Int.ofNat - A.map Int.ofNat) i k = 1 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) i k = 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) j l = 1 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) j l = 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) i l = -1 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) i l = 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) j k = -1 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) j k = 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) i k ≠ 0 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) j l ≠ 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) i k ≠ 0 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) i l ≠ 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) i k ≠ 0 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) j k ≠ 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) j l ≠ 0 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) i l ≠ 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) j l ≠ 0 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) j k ≠ 0) ∧
      ((A'.map Int.ofNat - A.map Int.ofNat) i l ≠ 0 ∨
        (A'.map Int.ofNat - A.map Int.ofNat) j k ≠ 0)) :
    IsNegCheckerboardAt A i j k l ∨ IsPosCheckerboardAt A' i j k l := by
  simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast] at hpat
  rcases hA i k with ha1 | ha1 <;> rcases hA' i k with hb1 | hb1 <;>
    rcases hA j l with ha2 | ha2 <;> rcases hA' j l with hb2 | hb2 <;>
    rcases hA i l with ha3 | ha3 <;> rcases hA' i l with hb3 | hb3 <;>
    rcases hA j k with ha4 | ha4 <;> rcases hA' j k with hb4 | hb4 <;>
    first
      | exact Or.inl ⟨hij, hkl, ha1, ha2, ha3, ha4⟩
      | exact Or.inr ⟨hij, hkl, hb1, hb2, hb3, hb4⟩
      | omega

private lemma ind_eq_one_of_mem {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} (h : z ∈ P) :
    (if z ∈ P then (1 : ℤ) else 0) = 1 := by simp [h]

private lemma ind_eq_zero_of_not_mem {P : Finset (ℤ × ℤ)} {z : ℤ × ℤ} (h : z ∉ P) :
    (if z ∈ P then (1 : ℤ) else 0) = 0 := by simp [h]

private lemma ind_eq_zero_or_one (P : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    (if z ∈ P then (1 : ℤ) else 0) = 0 ∨ (if z ∈ P then (1 : ℤ) else 0) = 1 := by
  by_cases h : z ∈ P <;> simp [h]

/-- Given any contour motif `rectFinset x₁ x₂ y₁ y₂ ⊆ P` of a simply connected component `P` of the
maximum level set `levelCells T m`, either `A` has a negative checkerboard or `A'` has a positive
checkerboard on the rectangle's four corner indices `(x₁, x₂, y₁, y₂)`. -/
private lemma checkerboard_of_contourMotif {A A' : Matrix (Fin p) (Fin q) ℕ}
    (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    (hLip : IsChebyshevLipschitz T) {m : ℕ} (hm : 1 ≤ m) (hmax : ∀ a b, T a b ≤ m)
    {C : (polyominoGraph (levelCells T m)).ConnectedComponent}
    (hSC : IsSimplyConnectedPolyomino (componentCells (levelCells T m) C))
    {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hsub : rectFinset x₁ x₂ y₁ y₂ ⊆ componentCells (levelCells T m) C)
    (hM : IsContourMotif (componentCells (levelCells T m) C) x₁ x₂ y₁ y₂) :
    ∃ (i j : Fin p) (k l : Fin q),
      (i.1 : ℤ) = x₁ ∧ (j.1 : ℤ) = x₂ ∧ (k.1 : ℤ) = y₁ ∧ (l.1 : ℤ) = y₂ ∧
      (IsNegCheckerboardAt A i j k l ∨ IsPosCheckerboardAt A' i j k l) := by
  set P := componentCells (levelCells T m) C
  have h00 : (x₁, y₁) ∈ P := hsub (mem_rectFinset.mpr ⟨le_rfl, hx, le_rfl, hy⟩)
  have h10 : (x₂ - 1, y₁) ∈ P := hsub (mem_rectFinset.mpr ⟨by omega, by omega, le_rfl, hy⟩)
  have h01 : (x₁, y₂ - 1) ∈ P := hsub (mem_rectFinset.mpr ⟨le_rfl, hx, by omega, by omega⟩)
  have h11 : (x₂ - 1, y₂ - 1) ∈ P :=
    hsub (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩)
  obtain ⟨⟨hx1_0, _⟩, ⟨hy1_0, _⟩⟩ := bounds_of_mem_levelCells (componentCells_subset _ _ h00)
  obtain ⟨⟨_, hx2_p⟩, ⟨_, hy2_q⟩⟩ := bounds_of_mem_levelCells (componentCells_subset _ _ h11)
  let i : Fin p := ⟨x₁.toNat, by omega⟩
  let j : Fin p := ⟨x₂.toNat, by omega⟩
  let k : Fin q := ⟨y₁.toNat, by omega⟩
  let l : Fin q := ⟨y₂.toNat, by omega⟩
  have hi : (i.1 : ℤ) = x₁ := by dsimp [i]; omega
  have hj : (j.1 : ℤ) = x₂ := by dsimp [j]; omega
  have hk : (k.1 : ℤ) = y₁ := by dsimp [k]; omega
  have hl : (l.1 : ℤ) = y₂ := by dsimp [l]; omega
  have hij : i < j := by rw [Fin.lt_def]; omega
  have hkl : k < l := by rw [Fin.lt_def]; omega
  have hMik := diff_corner_eq_indicator_sum hA hA' hT hLip hm hmax h00 i k
    (Or.inl hi) (Or.inl hk)
  have hMil := diff_corner_eq_indicator_sum hA hA' hT hLip hm hmax h01 i l
    (Or.inl hi) (Or.inr (by omega))
  have hMjk := diff_corner_eq_indicator_sum hA hA' hT hLip hm hmax h10 j k
    (Or.inr (by omega)) (Or.inl hk)
  have hMjl := diff_corner_eq_indicator_sum hA hA' hT hLip hm hmax h11 j l
    (Or.inr (by omega)) (Or.inr (by omega))
  rw [hi, hk] at hMik
  rw [hi, hl] at hMil
  rw [hj, hk] at hMjk
  rw [hj, hl] at hMjl
  rw [ind_eq_one_of_mem h00] at hMik
  rw [ind_eq_one_of_mem h01] at hMil
  rw [ind_eq_one_of_mem h10] at hMjk
  rw [ind_eq_one_of_mem h11] at hMjl
  refine ⟨i, j, k, l, hi, hj, hk, hl, checkerboard_of_corner_signs hA hA' hij hkl ?_⟩
  rw [isContourMotif_iff, isExposedRect_iff] at hM
  rcases hM with h1 | (hB | hT_ | hL | hR)
  · have hPeq := h1.2.2
    have hz : ∀ a b : ℤ, ¬(x₁ ≤ a ∧ a < x₂ ∧ y₁ ≤ b ∧ b < y₂) →
        (if (a, b) ∈ P then (1 : ℤ) else 0) = 0 := fun a b h ↦
      ind_eq_zero_of_not_mem fun hm ↦ by rw [hPeq, mem_rectFinset] at hm; exact h hm
    rw [hz (x₁ - 1) (y₁ - 1) (by omega), hz x₁ (y₁ - 1) (by omega),
      hz (x₁ - 1) y₁ (by omega)] at hMik
    rw [hz x₁ y₂ (by omega), hz (x₁ - 1) (y₂ - 1) (by omega),
      hz (x₁ - 1) y₂ (by omega)] at hMil
    rw [hz x₂ y₁ (by omega), hz (x₂ - 1) (y₁ - 1) (by omega),
      hz x₂ (y₁ - 1) (by omega)] at hMjk
    rw [hz x₂ y₂ (by omega), hz x₂ (y₂ - 1) (by omega),
      hz (x₂ - 1) y₂ (by omega)] at hMjl
    omega
  · have hout := hB.not_mem_outer_corners hSC
    rcases hB with ⟨_, _, _, hbot, htop, hleft, hright, hcor⟩
    rw [ind_eq_one_of_mem (hbot x₁ le_rfl hx),
      ind_eq_zero_of_not_mem (hleft y₁ le_rfl hy)] at hMik
    rw [ind_eq_zero_of_not_mem (htop x₁ le_rfl hx),
      ind_eq_zero_of_not_mem (hleft (y₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem hout.1] at hMil
    rw [ind_eq_zero_of_not_mem (hright y₁ le_rfl hy),
      ind_eq_one_of_mem (hbot (x₂ - 1) (by omega) (by omega))] at hMjk
    rw [ind_eq_zero_of_not_mem hout.2,
      ind_eq_zero_of_not_mem (hright (y₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem (htop (x₂ - 1) (by omega) (by omega))] at hMjl
    have hc1 := ind_eq_zero_or_one P (x₁ - 1, y₁ - 1)
    have hc2 := ind_eq_zero_or_one P (x₂, y₁ - 1)
    rcases hcor with hc | hc
    · rw [ind_eq_one_of_mem hc] at hMik; omega
    · rw [ind_eq_one_of_mem hc] at hMjk; omega
  · have hout := hT_.not_mem_outer_corners hSC
    rcases hT_ with ⟨_, _, _, htop, hbot, hleft, hright, hcor⟩
    rw [ind_eq_zero_of_not_mem hout.1,
      ind_eq_zero_of_not_mem (hbot x₁ le_rfl hx),
      ind_eq_zero_of_not_mem (hleft y₁ le_rfl hy)] at hMik
    rw [ind_eq_one_of_mem (htop x₁ le_rfl hx),
      ind_eq_zero_of_not_mem (hleft (y₂ - 1) (by omega) (by omega))] at hMil
    rw [ind_eq_zero_of_not_mem (hright y₁ le_rfl hy),
      ind_eq_zero_of_not_mem (hbot (x₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem hout.2] at hMjk
    rw [ind_eq_zero_of_not_mem (hright (y₂ - 1) (by omega) (by omega)),
      ind_eq_one_of_mem (htop (x₂ - 1) (by omega) (by omega))] at hMjl
    have hc1 := ind_eq_zero_or_one P (x₁ - 1, y₂)
    have hc2 := ind_eq_zero_or_one P (x₂, y₂)
    rcases hcor with hc | hc
    · rw [ind_eq_one_of_mem hc] at hMil; omega
    · rw [ind_eq_one_of_mem hc] at hMjl; omega
  · have hout := hL.not_mem_outer_corners hSC
    rcases hL with ⟨_, _, _, hleft, hright, hbot, htop, hcor⟩
    rw [ind_eq_zero_of_not_mem (hbot x₁ le_rfl hx),
      ind_eq_one_of_mem (hleft y₁ le_rfl hy)] at hMik
    rw [ind_eq_zero_of_not_mem (htop x₁ le_rfl hx),
      ind_eq_one_of_mem (hleft (y₂ - 1) (by omega) (by omega))] at hMil
    rw [ind_eq_zero_of_not_mem (hright y₁ le_rfl hy),
      ind_eq_zero_of_not_mem (hbot (x₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem hout.1] at hMjk
    rw [ind_eq_zero_of_not_mem hout.2,
      ind_eq_zero_of_not_mem (hright (y₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem (htop (x₂ - 1) (by omega) (by omega))] at hMjl
    have hc1 := ind_eq_zero_or_one P (x₁ - 1, y₁ - 1)
    have hc2 := ind_eq_zero_or_one P (x₁ - 1, y₂)
    rcases hcor with hc | hc
    · rw [ind_eq_one_of_mem hc] at hMik; omega
    · rw [ind_eq_one_of_mem hc] at hMil; omega
  · have hout := hR.not_mem_outer_corners hSC
    rcases hR with ⟨_, _, _, hright, hleft, hbot, htop, hcor⟩
    rw [ind_eq_zero_of_not_mem hout.1,
      ind_eq_zero_of_not_mem (hbot x₁ le_rfl hx),
      ind_eq_zero_of_not_mem (hleft y₁ le_rfl hy)] at hMik
    rw [ind_eq_zero_of_not_mem (htop x₁ le_rfl hx),
      ind_eq_zero_of_not_mem (hleft (y₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem hout.2] at hMil
    rw [ind_eq_one_of_mem (hright y₁ le_rfl hy),
      ind_eq_zero_of_not_mem (hbot (x₂ - 1) (by omega) (by omega))] at hMjk
    rw [ind_eq_one_of_mem (hright (y₂ - 1) (by omega) (by omega)),
      ind_eq_zero_of_not_mem (htop (x₂ - 1) (by omega) (by omega))] at hMjl
    have hc1 := ind_eq_zero_or_one P (x₂, y₁ - 1)
    have hc2 := ind_eq_zero_or_one P (x₂, y₂)
    rcases hcor with hc | hc
    · rw [ind_eq_one_of_mem hc] at hMjk; omega
    · rw [ind_eq_one_of_mem hc] at hMjl; omega

/-- Decrementing `T` by `1` on a rectangle `[i, j) × [k, l)` contained in the maximum level set
`levelCells T m` preserves `IsChebyshevLipschitz`. -/
private lemma isChebyshevLipschitz_crop_rect {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hLip : IsChebyshevLipschitz T) {m : ℕ} (hmax : ∀ a b, T a b ≤ m)
    {i j : Fin p} {k l : Fin q}
    (hrect : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
      i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → T a b = m) :
    IsChebyshevLipschitz
      (fun a b ↦
        if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b) := by
  intro a a' b b' ha hb
  dsimp only
  have horig := hLip a a' b b' ha hb
  have hm1 := hmax a b; have hm2 := hmax a' b'
  by_cases h1 : (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) <;>
    by_cases h2 : (i.1 ≤ a'.1 ∧ a'.1 < j.1) ∧ (k.1 ≤ b'.1 ∧ b'.1 < l.1)
  · have ht1 := hrect a b h1.1.1 h1.1.2 h1.2.1 h1.2.2
    have ht2 := hrect a' b' h2.1.1 h2.1.2 h2.2.1 h2.2.2
    simp only [h1, h2, ht1, ht2, sub_self, Int.natAbs_zero, Nat.zero_le]
  · have ht1 := hrect a b h1.1.1 h1.1.2 h1.2.1 h1.2.2
    simp only [h1, h2, and_self, ite_true, ite_false]
    omega
  · have ht2 := hrect a' b' h2.1.1 h2.1.2 h2.2.1 h2.2.2
    simp only [h1, h2, and_self, ite_true, ite_false]
    omega
  · simpa only [h1, h2, ite_false] using horig

/-- Every connected component of `S \ R`, when `R` is a subset of a single connected component
`P = componentCells S C₀` with `P = R ∨ IsPolyomino (P \ R)`, equals either `P \ R` or another
original connected component `componentCells S C` (`C ≠ C₀`). -/
private lemma componentCells_sdiff_eq {S R : Finset (ℤ × ℤ)}
    {C₀ : (polyominoGraph S).ConnectedComponent}
    (hsub : R ⊆ componentCells S C₀)
    (hrem : componentCells S C₀ = R ∨ IsPolyomino (componentCells S C₀ \ R))
    (D : (polyominoGraph (S \ R)).ConnectedComponent) :
    componentCells (S \ R) D = componentCells S C₀ \ R ∨
      ∃ C : (polyominoGraph S).ConnectedComponent,
        componentCells (S \ R) D = componentCells S C := by
  let incl : polyominoGraph (S \ R) →g polyominoGraph S :=
    { toFun := fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
      map_rel' := fun h ↦ polyominoGraph_adj.mpr (polyominoGraph_adj.mp h) }
  obtain ⟨u₀, hu₀⟩ := D.nonempty_supp
  let C : (polyominoGraph S).ConnectedComponent := (polyominoGraph S).connectedComponentMk (incl u₀)
  have hsubC : componentCells (S \ R) D ⊆ componentCells S C \ R := by
    intro z hz
    obtain ⟨hzSR, hzD⟩ := mem_componentCells.mp hz
    have hreach : (polyominoGraph (S \ R)).Reachable u₀ ⟨z, hzSR⟩ :=
      SimpleGraph.ConnectedComponent.exact (hu₀.trans hzD.symm)
    have hreachS : (polyominoGraph S).Reachable (incl u₀) (incl ⟨z, hzSR⟩) := hreach.map incl
    exact Finset.mem_sdiff.mpr ⟨mem_componentCells.mpr ⟨(Finset.mem_sdiff.mp hzSR).1,
      SimpleGraph.ConnectedComponent.sound hreachS.symm⟩, (Finset.mem_sdiff.mp hzSR).2⟩
  by_cases hCC₀ : C = C₀
  · subst hCC₀
    left
    rcases hrem with heq | hpoly
    · exfalso
      have hmem := hsubC (mem_componentCells.mpr ⟨u₀.2, hu₀⟩)
      rw [heq, Finset.sdiff_self] at hmem
      exact Finset.notMem_empty _ hmem
    · refine Finset.Subset.antisymm hsubC fun z hz ↦ ?_
      obtain ⟨hzC, hzR⟩ := Finset.mem_sdiff.mp hz
      have hzSR : z ∈ S \ R := Finset.mem_sdiff.mpr ⟨componentCells_subset _ _ hzC, hzR⟩
      have hu₀PR : u₀.1 ∈ componentCells S C \ R := hsubC (mem_componentCells.mpr ⟨u₀.2, hu₀⟩)
      have hreachPR : (polyominoGraph (componentCells S C \ R)).Reachable
          ⟨u₀.1, hu₀PR⟩ ⟨z, hz⟩ := hpoly.connected _ _
      let incl' : polyominoGraph (componentCells S C \ R) →g polyominoGraph (S \ R) :=
        { toFun := fun v ↦
            ⟨v.1, Finset.mem_sdiff.mpr ⟨componentCells_subset _ _ (Finset.mem_sdiff.mp v.2).1,
              (Finset.mem_sdiff.mp v.2).2⟩⟩
          map_rel' := fun h ↦ polyominoGraph_adj.mpr (polyominoGraph_adj.mp h) }
      have hreachSR : (polyominoGraph (S \ R)).Reachable u₀ ⟨z, hzSR⟩ := by
        simpa [incl'] using hreachPR.map incl'
      exact mem_componentCells.mpr ⟨hzSR,
        (SimpleGraph.ConnectedComponent.sound hreachSR.symm).trans hu₀⟩
  · right
    refine ⟨C, Finset.Subset.antisymm (hsubC.trans Finset.sdiff_subset) fun z hz ↦ ?_⟩
    have hdisj : ∀ w ∈ componentCells S C, w ∉ R := fun w hw hwR ↦ by
      have hwC := (mem_componentCells.mp hw).2
      have hwC₀ := (mem_componentCells.mp (hsub hwR)).2
      exact hCC₀ (hwC.symm.trans hwC₀)
    have hpolyC := isPolyomino_componentCells S C
    have hu₀C : u₀.1 ∈ componentCells S C := (Finset.mem_sdiff.mp
      (hsubC (mem_componentCells.mpr ⟨u₀.2, hu₀⟩))).1
    have hreachC : (polyominoGraph (componentCells S C)).Reachable ⟨u₀.1, hu₀C⟩ ⟨z, hz⟩ :=
      hpolyC.connected _ _
    let incl' : polyominoGraph (componentCells S C) →g polyominoGraph (S \ R) :=
      { toFun := fun v ↦
          ⟨v.1, Finset.mem_sdiff.mpr ⟨componentCells_subset _ _ v.2, hdisj v.1 v.2⟩⟩
        map_rel' := fun h ↦ polyominoGraph_adj.mpr (polyominoGraph_adj.mp h) }
    have hzSR : z ∈ S \ R := Finset.mem_sdiff.mpr ⟨componentCells_subset _ _ hz, hdisj z hz⟩
    have hreachSR : (polyominoGraph (S \ R)).Reachable u₀ ⟨z, hzSR⟩ := by
      simpa [incl'] using hreachC.map incl'
    exact mem_componentCells.mpr ⟨hzSR,
      (SimpleGraph.ConnectedComponent.sound hreachSR.symm).trans hu₀⟩

/-- Decrementing `T` by `1` on a leaf-cropped rectangle `R = rectFinset x₁ x₂ y₁ y₂` of a single
connected component `P = componentCells (levelCells T m) C₀` of the maximum level set `m` preserves
`IsLevelSimplyConnected`. -/
private lemma isLevelSimplyConnected_crop_rect {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hSC : IsLevelSimplyConnected T) {m : ℕ} (hm : 1 ≤ m) (hmax : ∀ a b, T a b ≤ m)
    {C₀ : (polyominoGraph (levelCells T m)).ConnectedComponent}
    {i j : Fin p} {k l : Fin q}
    (hsub : rectFinset (i.1 : ℤ) (j.1 : ℤ) (k.1 : ℤ) (l.1 : ℤ) ⊆
      componentCells (levelCells T m) C₀)
    (hrem : componentCells (levelCells T m) C₀ =
        rectFinset (i.1 : ℤ) (j.1 : ℤ) (k.1 : ℤ) (l.1 : ℤ) ∨
      IsSimplyConnectedPolyomino
        (componentCells (levelCells T m) C₀ \
          rectFinset (i.1 : ℤ) (j.1 : ℤ) (k.1 : ℤ) (l.1 : ℤ))) :
    IsLevelSimplyConnected
      (fun a b ↦
        if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b) := by
  set T' : Fin (p - 1) → Fin (q - 1) → ℕ :=
    fun a b ↦ if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b
  set R := rectFinset (i.1 : ℤ) (j.1 : ℤ) (k.1 : ℤ) (l.1 : ℤ)
  have hrect_val : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
      i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → T a b = m := by
    intro a b ha1 ha2 hb1 hb2
    have hmem : ((a.1 : ℤ), (b.1 : ℤ)) ∈ levelCells T m :=
      componentCells_subset _ _ (hsub (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩))
    have hge := (mem_levelCells_of_fin T m a b).mp hmem
    have hle := hmax a b
    omega
  intro ℓ hℓ D
  by_cases hlt : ℓ < m
  · have hEq : levelCells T' ℓ = levelCells T ℓ := by
      ext ⟨x, y⟩
      by_cases hin : (0 ≤ x ∧ x + 1 < p) ∧ (0 ≤ y ∧ y + 1 < q)
      · let a : Fin (p - 1) := ⟨x.toNat, by omega⟩
        let b : Fin (q - 1) := ⟨y.toNat, by omega⟩
        have hx : (a.1 : ℤ) = x := by dsimp [a]; omega
        have hy : (b.1 : ℤ) = y := by dsimp [b]; omega
        rw [← hx, ← hy, mem_levelCells_of_fin, mem_levelCells_of_fin]
        dsimp only [T']
        split_ifs with hr
        · have htm := hrect_val a b hr.1.1 hr.1.2 hr.2.1 hr.2.2; omega
        · rfl
      · constructor <;> intro h <;> exact (hin (bounds_of_mem_levelCells h)).elim
    revert D; rw [hEq]; exact hSC ℓ hℓ
  · by_cases heq : ℓ = m
    · subst heq
      have hEq : levelCells T' ℓ = levelCells T ℓ \ R := by
        ext ⟨x, y⟩
        rw [Finset.mem_sdiff]
        by_cases hin : (0 ≤ x ∧ x + 1 < p) ∧ (0 ≤ y ∧ y + 1 < q)
        · let a : Fin (p - 1) := ⟨x.toNat, by omega⟩
          let b : Fin (q - 1) := ⟨y.toNat, by omega⟩
          have hx : (a.1 : ℤ) = x := by dsimp [a]; omega
          have hy : (b.1 : ℤ) = y := by dsimp [b]; omega
          rw [← hx, ← hy, mem_levelCells_of_fin, mem_levelCells_of_fin, mem_rectFinset]
          dsimp only [T', R]
          by_cases hr : (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1)
          · have htm := hrect_val a b hr.1.1 hr.1.2 hr.2.1 hr.2.2
            simp only [hr, and_self, ite_true]
            constructor <;> intro h <;> omega
          · simp only [hr, ite_false]
            exact ⟨fun h ↦ ⟨h, fun h' ↦ hr ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, (·.1)⟩
        · constructor
          · intro h; exact (hin (bounds_of_mem_levelCells h)).elim
          · rintro ⟨h, _⟩; exact (hin (bounds_of_mem_levelCells h)).elim
      revert D; rw [hEq]; intro D
      rcases componentCells_sdiff_eq hsub (hrem.imp id IsSimplyConnectedPolyomino.isPolyomino) D
        with hD | ⟨C, hD⟩
      · rw [hD]
        rcases hrem with heqR | hSCrem
        · exfalso
          obtain ⟨u₀, hu₀⟩ := D.nonempty_supp
          have hmem : u₀.1 ∈ componentCells (levelCells T ℓ \ R) D :=
            mem_componentCells.mpr ⟨u₀.2, hu₀⟩
          rw [hD, heqR, Finset.sdiff_self] at hmem
          exact Finset.notMem_empty _ hmem
        · exact hSCrem
      · rw [hD]; exact hSC ℓ hℓ C
    · exfalso
      obtain ⟨⟨⟨x, y⟩, hxy⟩, _⟩ := D.nonempty_supp
      obtain ⟨⟨hx0, hxp⟩, ⟨hy0, hyq⟩⟩ := bounds_of_mem_levelCells hxy
      let a : Fin (p - 1) := ⟨x.toNat, by omega⟩
      let b : Fin (q - 1) := ⟨y.toNat, by omega⟩
      have hx : (a.1 : ℤ) = x := by dsimp [a]; omega
      have hy : (b.1 : ℤ) = y := by dsimp [b]; omega
      rw [← hx, ← hy, mem_levelCells_of_fin] at hxy
      have hle : T' a b ≤ m := by
        dsimp only [T']; split_ifs <;> have := hmax a b <;> omega
      omega

/-- **Sufficient Condition for Oriented Reachability (matrix form)**: if `A` and `A'` are binary
matrices whose integer difference `M = A' - A` admits a nonnegative unitary switching decomposition
`T` such that every connected component of every level set `levelCells T ℓ` (`ℓ ≥ 1`) is a simply
connected polyomino and adjacent cells of `T` differ by at most `1`, then `A` reaches `A'` via a
directed sequence of positive checkerboard switches. -/
theorem reflTransGen_posSwitchStep_of_simplyConnected_lipschitz
    {A A' : Matrix (Fin p) (Fin q) ℕ} (hA : A.IsZeroOneValued) (hA' : A'.IsZeroOneValued)
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T)
    (hSC : IsLevelSimplyConnected T) (hLip : IsChebyshevLipschitz T) :
    ReflTransGen PosSwitchStep A A' := by
  classical
  suffices hmain : ∀ N : ℕ, ∀ (A A' : Matrix (Fin p) (Fin q) ℕ)
      (T : Fin (p - 1) → Fin (q - 1) → ℕ),
      (∑ a : Fin (p - 1), ∑ b : Fin (q - 1), T a b) = N →
      A.IsZeroOneValued → A'.IsZeroOneValued →
      HasNonnegUnitaryDecomp (A'.map Int.ofNat - A.map Int.ofNat) T →
      IsLevelSimplyConnected T → IsChebyshevLipschitz T →
      ReflTransGen PosSwitchStep A A' from
    hmain _ A A' T rfl hA hA' hT hSC hLip
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro A A' T hsum hA hA' hT hSC hLip
    by_cases hN : N = 0
    · subst hN
      have hT0 : ∀ a b, T a b = 0 := fun a b ↦ by
        have h1 := Finset.sum_eq_zero_iff.mp hsum a (Finset.mem_univ a)
        exact Finset.sum_eq_zero_iff.mp h1 b (Finset.mem_univ b)
      have hEq : A' = A := by
        ext r c
        have hM0 : A'.map Int.ofNat - A.map Int.ofNat = 0 := by
          rw [hasNonnegUnitaryDecomp_iff.mp hT]
          simp [hT0]
        have hrc := congrFun (congrFun hM0 r) c
        simp only [Matrix.sub_apply, Matrix.map_apply, Int.ofNat_eq_natCast,
          Matrix.zero_apply] at hrc
        omega
      rw [hEq]
    · have hex_pos : ∃ a b, 0 < T a b := by
        by_contra hall
        push Not at hall
        have hzero : (∑ a : Fin (p - 1), ∑ b : Fin (q - 1), T a b) = 0 :=
          Finset.sum_eq_zero fun a _ ↦
            Finset.sum_eq_zero fun b _ ↦ Nat.eq_zero_of_le_zero (hall a b)
        omega
      obtain ⟨a₀, b₀, hpos₀⟩ := hex_pos
      have hne_idx : (Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).Nonempty :=
        ⟨(a₀, b₀), Finset.mem_univ _⟩
      let vals : Finset ℕ := (Finset.univ : Finset (Fin (p - 1) × Fin (q - 1))).image
        fun ab ↦ T ab.1 ab.2
      let m : ℕ := vals.max' (hne_idx.image _)
      have hmax : ∀ a b, T a b ≤ m := fun a b ↦
        Finset.le_max' vals (T a b) (Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩)
      have hm_pos : 1 ≤ m := Nat.succ_le_of_lt (lt_of_lt_of_le hpos₀ (hmax a₀ b₀))
      obtain ⟨⟨am, bm⟩, _, ham⟩ := Finset.mem_image.mp (Finset.max'_mem vals (hne_idx.image _))
      have hTam : T am bm = m := ham
      have hm_mem : ((am.1 : ℤ), (bm.1 : ℤ)) ∈ levelCells T m :=
        (mem_levelCells_of_fin T m am bm).mpr (le_of_eq hTam.symm)
      let C₀ : (polyominoGraph (levelCells T m)).ConnectedComponent :=
        (polyominoGraph (levelCells T m)).connectedComponentMk ⟨((am.1 : ℤ), (bm.1 : ℤ)), hm_mem⟩
      have hSC₀ : IsSimplyConnectedPolyomino (componentCells (levelCells T m) C₀) := hSC m hm_pos C₀
      obtain ⟨x₁, x₂, y₁, y₂, hx, hy, hsub, _, hleaf, hrem⟩ := hSC₀.exists_leaf_rect_crop
      have hM : IsContourMotif (componentCells (levelCells T m) C₀) x₁ x₂ y₁ y₂ := by
        rcases hleaf with heq | hexp
        · exact Or.inl ⟨hx, hy, heq⟩
        · exact Or.inr hexp
      obtain ⟨i, j, k, l, hi, hj, hk, hl, hchb⟩ :=
        checkerboard_of_contourMotif hA hA' hT hLip hm_pos hmax hSC₀ hx hy hsub hM
      have hrect_val : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
          i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → T a b = m := by
        intro a b ha1 ha2 hb1 hb2
        have hmem : ((a.1 : ℤ), (b.1 : ℤ)) ∈ levelCells T m :=
          componentCells_subset _ _
            (hsub (mem_rectFinset.mpr ⟨by omega, by omega, by omega, by omega⟩))
        have hge := (mem_levelCells_of_fin T m a b).mp hmem
        have hle := hmax a b
        omega
      have hge1 : ∀ (a : Fin (p - 1)) (b : Fin (q - 1)),
          i.1 ≤ a.1 → a.1 < j.1 → k.1 ≤ b.1 → b.1 < l.1 → 1 ≤ T a b :=
        fun a b ha1 ha2 hb1 hb2 ↦ by rw [hrect_val a b ha1 ha2 hb1 hb2]; exact hm_pos
      let T' : Fin (p - 1) → Fin (q - 1) → ℕ :=
        fun a b ↦ if (i.1 ≤ a.1 ∧ a.1 < j.1) ∧ (k.1 ≤ b.1 ∧ b.1 < l.1) then T a b - 1 else T a b
      have hsum_lt : (∑ a : Fin (p - 1), ∑ b : Fin (q - 1), T' a b) < N := by
        rw [← hsum]
        have h00_mem : (x₁, y₁) ∈ componentCells (levelCells T m) C₀ :=
          hsub (mem_rectFinset.mpr ⟨le_rfl, hx, le_rfl, hy⟩)
        obtain ⟨⟨_, hxp1⟩, ⟨_, hyq1⟩⟩ :=
          bounds_of_mem_levelCells (componentCells_subset _ _ h00_mem)
        let a₁ : Fin (p - 1) := ⟨i.1, by omega⟩
        let b₁ : Fin (q - 1) := ⟨k.1, by omega⟩
        refine Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_) ⟨a₁, Finset.mem_univ _,
          Finset.sum_lt_sum (fun b _ ↦ ?_) ⟨b₁, Finset.mem_univ _, ?_⟩⟩
        · dsimp only [T']; split_ifs <;> omega
        · dsimp only [T']; split_ifs <;> omega
        · have hcond : (i.1 ≤ a₁.1 ∧ a₁.1 < j.1) ∧ (k.1 ≤ b₁.1 ∧ b₁.1 < l.1) := by
            dsimp [a₁, b₁]; omega
          have h1 := hge1 a₁ b₁ hcond.1.1 hcond.1.2 hcond.2.1 hcond.2.2
          have hval : T' a₁ b₁ = T a₁ b₁ - 1 := by simp [T', hcond]
          omega
      have hLip' : IsChebyshevLipschitz T' :=
        isChebyshevLipschitz_crop_rect hLip hmax hrect_val
      have hSC' : IsLevelSimplyConnected T' := by
        rw [← hi, ← hj, ← hk, ← hl] at hsub hrem
        exact isLevelSimplyConnected_crop_rect hSC hm_pos hmax hsub hrem
      rcases hchb with hneg | hpos
      · have hT' := hasNonnegUnitaryDecomp_posSwitch_sub hT hneg hge1
        have hrest := ih _ hsum_lt (posSwitch A i j k l) A' T' rfl (hA.posSwitch i j k l) hA'
          hT' hSC' hLip'
        exact ReflTransGen.head ⟨i, j, k, l, hneg, rfl⟩ hrest
      · have hT' := hasNonnegUnitaryDecomp_negSwitch_sub hT hpos hge1
        have hrest := ih _ hsum_lt A (negSwitch A' i j k l) T' rfl hA (hA'.negSwitch i j k l)
          hT' hSC' hLip'
        have hlast : PosSwitchStep (negSwitch A' i j k l) A' :=
          ⟨i, j, k, l, isNegCheckerboardAt_negSwitch hpos.1 hpos.2.1,
            (posSwitch_negSwitch (ne_of_lt hpos.1) (ne_of_lt hpos.2.1)
              hpos.2.2.1 hpos.2.2.2.1 hpos.2.2.2.2.1 hpos.2.2.2.2.2).symm⟩
        exact hrest.tail hlast

/-- **Sufficient Condition for Oriented Reachability (digraph form)**: if `A, A' ∈
binaryMatrixSet R C` and `A'.1 - A.1` admits a nonnegative unitary switching decomposition `T`
satisfying `IsLevelSimplyConnected T` and `IsChebyshevLipschitz T`, then there is a directed path
from `A` to `A'` in `orientedMatrixDigraph R C`. -/
theorem reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz
    {R : Fin p → ℕ} {C : Fin q → ℕ} {A A' : binaryMatrixSet R C}
    {T : Fin (p - 1) → Fin (q - 1) → ℕ}
    (hT : HasNonnegUnitaryDecomp (A'.1.map Int.ofNat - A.1.map Int.ofNat) T)
    (hSC : IsLevelSimplyConnected T) (hLip : IsChebyshevLipschitz T) :
    ReflTransGen (orientedMatrixDigraph R C).Adj A A' :=
  reflTransGen_orientedMatrixDigraph_adj_iff.mpr
    (reflTransGen_posSwitchStep_of_simplyConnected_lipschitz A.2.1 A'.2.1 hT hSC hLip)

/-- Joint intended-domain non-vacuity witness for
`reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz`: on `ex1MatrixA` and
`ex1MatrixA'` (`Fin 3 × Fin 3`), the unitary decomposition `T₁ = ![![1, 1], ![0, 1]]` has a single
nonempty level set `levelCells T₁ 1` forming an L-tromino (a simply connected polyomino), satisfies
`IsChebyshevLipschitz T₁` (`T₁ a b ∈ {0, 1}`), and yields reachability directly from Theorem 3. -/
theorem ex1_simplyConnected_lipschitz_witness :
    let T₁ : Fin (3 - 1) → Fin (3 - 1) → ℕ := fun a b ↦ ![![1, 1], ![0, 1]] a b
    ∃ (hA : ex1MatrixA ∈ binaryMatrixSet ![1, 1, 2] ![2, 1, 1])
      (hA' : ex1MatrixA' ∈ binaryMatrixSet ![1, 1, 2] ![2, 1, 1]),
      HasNonnegUnitaryDecomp (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat) T₁ ∧
      IsLevelSimplyConnected T₁ ∧ IsChebyshevLipschitz T₁ ∧
      ReflTransGen (orientedMatrixDigraph ![1, 1, 2] ![2, 1, 1]).Adj ⟨ex1MatrixA, hA⟩
        ⟨ex1MatrixA', hA'⟩ := by
  let T₁ : Fin (3 - 1) → Fin (3 - 1) → ℕ := fun a b ↦ ![![1, 1], ![0, 1]] a b
  have hex := ex1_two_paths_and_unique_decomp
  have hA : ex1MatrixA ∈ binaryMatrixSet ![1, 1, 2] ![2, 1, 1] := hex.1
  have hA' : ex1MatrixA' ∈ binaryMatrixSet ![1, 1, 2] ![2, 1, 1] := hex.2.1
  have hT₁ : HasNonnegUnitaryDecomp (ex1MatrixA'.map Int.ofNat - ex1MatrixA.map Int.ofNat) T₁ :=
    hex.2.2.2.2.2.2.2.2.2.2.2.1
  have hLip : IsChebyshevLipschitz T₁ := fun a a' b b' _ _ ↦ by
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;> decide
  have hL1 : levelCells (p := 3) (q := 3) T₁ 1 = {(0, 0), (0, 1), (1, 1)} := by
    rw [levelCells_def]; decide
  have hSC_L1 : IsSimplyConnectedPolyomino ({(0, 0), (0, 1), (1, 1)} : Finset (ℤ × ℤ)) := by
    let L : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 1)}
    refine ⟨⟨⟨(0, 1), by simp⟩, ?_⟩, ?_⟩
    · rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨⟨(0, 1), by simp⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have hu' : u = (0, 0) ∨ u = (0, 1) ∨ u = (1, 1) := by simpa [L] using hu
      rcases hu' with rfl | rfl | rfl
      · exact (polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp)).reachable
      · exact SimpleGraph.Reachable.rfl
      · exact (polyominoGraph_adj.mpr (by rw [gridGraphZ2_adj]; dsimp)).reachable
    · let C : Set (ℤ × ℤ) := (Lᶜ : Set (ℤ × ℤ))
      let incl : gridGraphZ2.induce ((rectFinset 0 2 0 2 : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)) →g
          gridGraphZ2.induce C :=
        { toFun := fun v ↦ ⟨v.1, fun hm ↦ by
            have hv := v.2
            simp only [Set.mem_compl_iff, Finset.mem_coe, mem_rectFinset] at hv
            have hm' : v.1 = (0, 0) ∨ v.1 = (0, 1) ∨ v.1 = (1, 1) := by simpa [L] using hm
            rcases hm' with h | h | h <;> rw [h] at hv <;> omega⟩
          map_rel' := fun h ↦ h }
      have hbase : ∀ v : C, (gridGraphZ2.induce C).Reachable
          ⟨(-1, -1), by simp [C, L]⟩ v := by
        rintro ⟨⟨x, y⟩, hxy⟩
        by_cases hR : (x, y) ∈ rectFinset 0 2 0 2
        · have hxy' := hxy
          simp only [C, Set.mem_compl_iff, Finset.mem_coe, L, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hxy'
          obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_rectFinset.mp hR
          have h10 : x = 1 ∧ y = 0 := by
            rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;>
              rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl
            · exact (hxy'.1 rfl).elim
            · exact (hxy'.2.1 rfl).elim
            · exact ⟨rfl, rfl⟩
            · exact (hxy'.2.2 rfl).elim
          obtain ⟨rfl, rfl⟩ := h10
          have hstep : (gridGraphZ2.induce C).Adj ⟨(1, -1), by simp [C, L]⟩
              ⟨(1, 0), hxy⟩ := by
            rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj]; dsimp
          exact ((reachable_compl_rectFinset 0 2 0 2 (p := (1, -1)) (by simp)).map incl).trans
            hstep.reachable
        · exact (reachable_compl_rectFinset 0 2 0 2 (p := (x, y)) hR).map incl
      exact fun u v ↦ (hbase u).symm.trans (hbase v)
  have hle1_all : ∀ a b : Fin (3 - 1), T₁ a b ≤ 1 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide
  have hSC : IsLevelSimplyConnected T₁ := by
    intro ℓ hℓ C
    by_cases h1 : ℓ = 1
    · subst h1
      have hcomp_eq : componentCells (levelCells (p := 3) (q := 3) T₁ 1) C =
          levelCells (p := 3) (q := 3) T₁ 1 := by
        refine Finset.Subset.antisymm (componentCells_subset _ _) fun z hz ↦ ?_
        obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
        have hconn : (polyominoGraph (levelCells (p := 3) (q := 3) T₁ 1)).Connected := by
          rw [hL1]; exact hSC_L1.isPolyomino.connected
        have hreach := hconn u₀ ⟨z, hz⟩
        exact mem_componentCells.mpr
          ⟨hz, (SimpleGraph.ConnectedComponent.sound hreach.symm).trans hu₀⟩
      rw [hcomp_eq, hL1]
      exact hSC_L1
    · exfalso
      obtain ⟨⟨⟨x, y⟩, hxy⟩, _⟩ := C.nonempty_supp
      obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := bounds_of_mem_levelCells hxy
      let a : Fin (3 - 1) := ⟨x.toNat, by omega⟩
      let b : Fin (3 - 1) := ⟨y.toNat, by omega⟩
      have hx : (a.1 : ℤ) = x := by dsimp [a]; omega
      have hy : (b.1 : ℤ) = y := by dsimp [b]; omega
      rw [← hx, ← hy, mem_levelCells_of_fin] at hxy
      have hle1 := hle1_all a b
      omega
  exact ⟨hA, hA', hT₁, hSC, hLip,
    reflTransGen_orientedMatrixDigraph_of_simplyConnected_lipschitz (A := ⟨ex1MatrixA, hA⟩)
      (A' := ⟨ex1MatrixA', hA'⟩) hT₁ hSC hLip⟩

end SufficientReachabilityProof

/-! ### 3. Open Conjecture of Section 2.2 and fixed-marginal counterexample -/

section OrientedReachabilityConjecture

/-- **Conjecture 1 of Ellison–Jouve–Stone (`arXiv:2212.07706`, Section 2.2)**:
For every `p, q : ℕ` and `{-1, 0, 1}`-valued matrix `M : Matrix (Fin p) (Fin q) ℤ` with zero row
and column sums (`M ∈ Matrix.zeroRowColSumSubmodule p q ℤ`), every marginal pair `R : Fin p → ℕ`,
`C : Fin q → ℕ` and every `A, A' ∈ binaryMatrixSet R C` with `A' - A = M` satisfies `A →* A'` in
`orientedMatrixDigraph R C` if and only if `M` admits a nonnegative unitary switching decomposition
`T` whose nonempty level sets `levelCells T ℓ` (`ℓ ≥ 1`) have simply connected connected components.
-/
def OrientedReachabilityConjecture : Prop :=
  ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
    (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) →
    M ∈ Matrix.zeroRowColSumSubmodule p q ℤ →
    ((∀ (R : Fin p → ℕ) (C : Fin q → ℕ) (A A' : binaryMatrixSet R C),
        A'.1.map Int.ofNat - A.1.map Int.ofNat = M →
        ReflTransGen (orientedMatrixDigraph R C).Adj A A') ↔
      ∃ T : Fin (p - 1) → Fin (q - 1) → ℕ,
        HasNonnegUnitaryDecomp M T ∧ IsLevelSimplyConnected T)

/-- Definitional unfolding of `OrientedReachabilityConjecture`. -/
lemma orientedReachabilityConjecture_def :
    OrientedReachabilityConjecture =
      ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
        (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) →
        M ∈ Matrix.zeroRowColSumSubmodule p q ℤ →
        ((∀ (R : Fin p → ℕ) (C : Fin q → ℕ) (A A' : binaryMatrixSet R C),
            A'.1.map Int.ofNat - A.1.map Int.ofNat = M →
            ReflTransGen (orientedMatrixDigraph R C).Adj A A') ↔
          ∃ T : Fin (p - 1) → Fin (q - 1) → ℕ,
            HasNonnegUnitaryDecomp M T ∧ IsLevelSimplyConnected T) := rfl

/-- Logical characterization of `OrientedReachabilityConjecture`. -/
@[simp, grind =] lemma orientedReachabilityConjecture_iff :
    OrientedReachabilityConjecture ↔
      ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
        (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) →
        M ∈ Matrix.zeroRowColSumSubmodule p q ℤ →
        ((∀ (R : Fin p → ℕ) (C : Fin q → ℕ) (A A' : binaryMatrixSet R C),
            A'.1.map Int.ofNat - A.1.map Int.ofNat = M →
            ReflTransGen (orientedMatrixDigraph R C).Adj A A') ↔
          ∃ T : Fin (p - 1) → Fin (q - 1) → ℕ,
            HasNonnegUnitaryDecomp M T ∧ IsLevelSimplyConnected T) := Iff.rfl

/-- **Refutation of the literal fixed-`(R, C)` reading of Conjecture 1**:
on `p = q = 4`, `R = C = ![1, 1, 1, 1]`, and `M = ex2MatrixA'.map Int.ofNat - ex2MatrixA.map
Int.ofNat`, the permutation matrices `B = !![0, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0]` and
`B' = !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]` are the unique pair in
`binaryMatrixSet R C` satisfying `A' - A = M`, and `B` reaches `B'` via 4 positive switches in
`orientedMatrixDigraph R C`. Yet `M`'s unique unitary decomposition `T₀ = !![1, 1, 1; 1, 0, 1;
1, 1, 1]` has level-1 polyomino equal to a translate of `hollowRing3x3`, which is not simply
connected. Hence `(R, C)` must range over all marginal classes realizing `M`. -/
theorem not_orientedReachabilityConjecture_fixed_marginals :
    ¬ (∀ (p q : ℕ) (R : Fin p → ℕ) (C : Fin q → ℕ) (M : Matrix (Fin p) (Fin q) ℤ),
        (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) →
        (∃ A A' : binaryMatrixSet R C, A'.1.map Int.ofNat - A.1.map Int.ofNat = M) →
        ((∀ A A' : binaryMatrixSet R C,
            A'.1.map Int.ofNat - A.1.map Int.ofNat = M →
            ReflTransGen (orientedMatrixDigraph R C).Adj A A') ↔
          ∃ T : Fin (p - 1) → Fin (q - 1) → ℕ,
            HasNonnegUnitaryDecomp M T ∧ IsLevelSimplyConnected T)) := by
  intro hconj
  let R : Fin 4 → ℕ := ![1, 1, 1, 1]
  let C : Fin 4 → ℕ := ![1, 1, 1, 1]
  let M : Matrix (Fin 4) (Fin 4) ℤ := ex2MatrixA'.map Int.ofNat - ex2MatrixA.map Int.ofNat
  let B : Matrix (Fin 4) (Fin 4) ℕ :=
    Matrix.of ![![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![1, 0, 0, 0]]
  let B' : Matrix (Fin 4) (Fin 4) ℕ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  have hM_entries : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      (simp only [M, ex2MatrixA'_def, ex2MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
        Int.ofNat_eq_natCast, Matrix.of_apply]; decide)
  have hB_mem : B ∈ binaryMatrixSet R C := by
    rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  have hB'_mem : B' ∈ binaryMatrixSet R C := by
    rw [mem_binaryMatrixSet_iff]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      by ext i; fin_cases i <;> decide, by ext j; fin_cases j <;> decide⟩
  have hB_diff : B'.map Int.ofNat - B.map Int.ofNat = M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [M, B, B', ex2MatrixA'_def, ex2MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
        Int.ofNat_eq_natCast, Matrix.of_apply]; decide)
  have hiff := hconj 4 4 R C M hM_entries ⟨⟨B, hB_mem⟩, ⟨B', hB'_mem⟩, hB_diff⟩
  have hLHS : ∀ A A' : binaryMatrixSet R C,
      A'.1.map Int.ofNat - A.1.map Int.ofNat = M →
      ReflTransGen (orientedMatrixDigraph R C).Adj A A' := by
    intro A A' hdiff
    have hentry : ∀ i j : Fin 4,
        ((A'.1 i j : ℤ) - (A.1 i j : ℤ) = M i j) ∧
          (A.1 i j = 0 ∨ A.1 i j = 1) ∧ (A'.1 i j = 0 ∨ A'.1 i j = 1) := fun i j ↦
      ⟨congrFun (congrFun hdiff i) j, A.2.1 i j, A'.2.1 i j⟩
    have hA_eq : A.1 = B := by
      have h03 : A.1 0 3 = 1 := by
        have h := (hentry 0 3).1
        have h1 := (hentry 0 3).2.1; have h2 := (hentry 0 3).2.2
        have hm : M 0 3 = -1 := by
          simp only [M, ex2MatrixA'_def, ex2MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
            Int.ofNat_eq_natCast, Matrix.of_apply]; decide
        omega
      have h30 : A.1 3 0 = 1 := by
        have h := (hentry 3 0).1
        have h1 := (hentry 3 0).2.1; have h2 := (hentry 3 0).2.2
        have hm : M 3 0 = -1 := by
          simp only [M, ex2MatrixA'_def, ex2MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
            Int.ofNat_eq_natCast, Matrix.of_apply]; decide
        omega
      have h11 : A.1 1 1 = 1 := by
        have h := (hentry 1 1).1
        have h1 := (hentry 1 1).2.1; have h2 := (hentry 1 1).2.2
        have hm : M 1 1 = -1 := by
          simp only [M, ex2MatrixA'_def, ex2MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
            Int.ofNat_eq_natCast, Matrix.of_apply]; decide
        omega
      have h22 : A.1 2 2 = 1 := by
        have h := (hentry 2 2).1
        have h1 := (hentry 2 2).2.1; have h2 := (hentry 2 2).2.2
        have hm : M 2 2 = -1 := by
          simp only [M, ex2MatrixA'_def, ex2MatrixA_def, Matrix.sub_apply, Matrix.map_apply,
            Int.ofNat_eq_natCast, Matrix.of_apply]; decide
        omega
      have hrow0 : A.1 0 0 + A.1 0 1 + A.1 0 2 + A.1 0 3 = 1 := by
        have hr := congrFun A.2.2.1 0
        rw [Matrix.rowSum_apply, Fin.sum_univ_four] at hr
        exact hr.trans (by decide)
      have hrow1 : A.1 1 0 + A.1 1 1 + A.1 1 2 + A.1 1 3 = 1 := by
        have hr := congrFun A.2.2.1 1
        rw [Matrix.rowSum_apply, Fin.sum_univ_four] at hr
        exact hr.trans (by decide)
      have hrow2 : A.1 2 0 + A.1 2 1 + A.1 2 2 + A.1 2 3 = 1 := by
        have hr := congrFun A.2.2.1 2
        rw [Matrix.rowSum_apply, Fin.sum_univ_four] at hr
        exact hr.trans (by decide)
      have hrow3 : A.1 3 0 + A.1 3 1 + A.1 3 2 + A.1 3 3 = 1 := by
        have hr := congrFun A.2.2.1 3
        rw [Matrix.rowSum_apply, Fin.sum_univ_four] at hr
        exact hr.trans (by decide)
      have hfin : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := fun k ↦ by
        fin_cases k <;> decide
      ext i j
      rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl <;>
        (first | exact Eq.trans (by omega : _ = 0) (by decide) |
                 exact Eq.trans (by omega : _ = 1) (by decide))
    have hA'_eq : A'.1 = B' := by
      ext i j
      have hsub := (hentry i j).1
      have hA_val := congrFun (congrFun hA_eq i) j
      have hMval : M i j = (B' i j : ℤ) - (B i j : ℤ) :=
        (congrFun (congrFun hB_diff i) j).symm
      rw [hMval, hA_val] at hsub
      omega
    have hA_sub : A = ⟨B, hB_mem⟩ := Subtype.ext hA_eq
    have hA'_sub : A' = ⟨B', hB'_mem⟩ := Subtype.ext hA'_eq
    rw [hA_sub, hA'_sub, reflTransGen_orientedMatrixDigraph_adj_iff]
    let C₁ := posSwitch B 0 2 2 3
    let C₂ := posSwitch C₁ 0 1 1 2
    let C₃ := posSwitch C₂ 0 3 0 1
    have hs1 : IsNegCheckerboardAt B 0 2 2 3 := by
      rw [isNegCheckerboardAt_iff]; dsimp [B]; decide
    have hs2 : IsNegCheckerboardAt C₁ 0 1 1 2 := by
      rw [isNegCheckerboardAt_iff]; dsimp [C₁, B]; decide
    have hs3 : IsNegCheckerboardAt C₂ 0 3 0 1 := by
      rw [isNegCheckerboardAt_iff]; dsimp [C₂, C₁, B]; decide
    have hs4 : IsNegCheckerboardAt C₃ 2 3 1 3 := by
      rw [isNegCheckerboardAt_iff]; dsimp [C₃, C₂, C₁, B]; decide
    have hC4 : posSwitch C₃ 2 3 1 3 = B' := by
      ext i j; dsimp [C₃, C₂, C₁, B, B']; fin_cases i <;> fin_cases j <;> decide
    have hstep1 : PosSwitchStep B C₁ := ⟨0, 2, 2, 3, hs1, rfl⟩
    have hstep2 : PosSwitchStep C₁ C₂ := ⟨0, 1, 1, 2, hs2, rfl⟩
    have hstep3 : PosSwitchStep C₂ C₃ := ⟨0, 3, 0, 1, hs3, rfl⟩
    have hstep4 : PosSwitchStep C₃ B' := ⟨2, 3, 1, 3, hs4, hC4.symm⟩
    exact ReflTransGen.head hstep1
      (ReflTransGen.head hstep2 (ReflTransGen.head hstep3 (ReflTransGen.single hstep4)))
  obtain ⟨T, hMT, hSC⟩ := hiff.mp hLHS
  let T₀ : Fin 3 → Fin 3 → ℕ := Matrix.of ![![1, 1, 1], ![1, 0, 1], ![1, 1, 1]]
  have hT₀ := ex2_hasNonnegUnitaryDecomp_not_reachable.2.2.1
  have hTeq : T = T₀ := hMT.unique hT₀
  subst hTeq
  have hL1 : levelCells (p := 4) (q := 4) T₀ 1 =
      hollowRing3x3.map (gridTranslateIso (1, 1)).toEquiv.toEmbedding := by
    have hL1_set : levelCells (p := 4) (q := 4) T₀ 1 =
        {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)} := by
      rw [levelCells_def]; decide
    have hHR_set : hollowRing3x3.map (gridTranslateIso (1, 1)).toEquiv.toEmbedding =
        {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)} := by
      rw [hollowRing3x3_def, rectFinset_def]
      decide
    exact hL1_set.trans hHR_set.symm
  have hpoly_trans : IsPolyomino (levelCells (p := 4) (q := 4) T₀ 1) := by
    rw [hL1, isPolyomino_map_iff]
    exact isPolyomino_hollowRing3x3
  have hcomp_eq : ∀ C : (polyominoGraph (levelCells (p := 4) (q := 4) T₀ 1)).ConnectedComponent,
      componentCells (levelCells (p := 4) (q := 4) T₀ 1) C =
        levelCells (p := 4) (q := 4) T₀ 1 := by
    intro C
    refine Finset.Subset.antisymm (componentCells_subset _ _) fun z hz ↦ ?_
    obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
    have hreach := hpoly_trans.connected u₀ ⟨z, hz⟩
    exact mem_componentCells.mpr
      ⟨hz, (SimpleGraph.ConnectedComponent.sound hreach.symm).trans hu₀⟩
  have h01_mem : (0, 1) ∈ levelCells (p := 4) (q := 4) T₀ 1 := by
    rw [levelCells_def]; decide
  let C₀ := (polyominoGraph (levelCells (p := 4) (q := 4) T₀ 1)).connectedComponentMk
    ⟨(0, 1), h01_mem⟩
  have hSC0 := hSC 1 le_rfl C₀
  rw [hcomp_eq C₀, hL1, isSimplyConnectedPolyomino_map_iff] at hSC0
  exact not_isSimplyConnectedPolyomino_hollowRing3x3 hSC0

end OrientedReachabilityConjecture

end Papers.arxiv_2212_07706
