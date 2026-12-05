module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Prajakta Bedekar, Nora
   Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley,
   "Optimal Decision Theory for Diagnostic Testing: Minimizing Indeterminate Classes with
   Applications to Saliva-Based SARS-CoV-2 Antibody Assays", arXiv:2202.00494 (v1),
   https://arxiv.org/abs/2202.00494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00494.Defs
public import Papers.arxiv_2202_00494.BinaryOptimality
public import Papers.arxiv_2202_00494.BathtubOptimality
public import Papers.arxiv_2202_00494.CensoredSalivaModel
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Bathtub Optimality Applied to the Censored Saliva Assay Model

Instantiates Lemma 1 (`lemma1_bathtub_optimal_of_nullSingleton`) for the censored 2D Gaussian-Gamma
salivary SARS-CoV-2 antibody assay model and its truncated renormalization, and constructs an
explicit non-degenerate witness verifying joint satisfiability of all Lemma 1 hypotheses.

## Main declarations

- `lemma1_bathtub_optimal_jointCensored`: Lemma 1 for two `jointCensoredPDF` models on
  `censoredMeasure2D a b`.
- `lemma1_bathtub_optimal_truncated_jointCensored`: Lemma 1 for truncated renormalized
  `jointCensoredPDF` models on `{(x, y) : 0 ≤ y ≤ 1}`.
- `salivaModel_lemma1_nonvacuous`: concrete non-degenerate witness (with non-constant sigmoidal
  shape `k(x) = tanh x + 5` and distinct mean/shape parameters) satisfying all hypotheses of
  `lemma1_bathtub_optimal_jointCensored`.

## Source correspondence

Section 4 (, lines 245–283) and Appendix B (lines 541–556) of
`antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_00494

section ParametricApplication

private lemma nullSingletonClass_posMeasure_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NullSingletonClass μ] (P : Ω → ℝ) : NullSingletonClass (posMeasure μ P) := by
  rw [posMeasure_def]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

private lemma nullSingletonClass_negMeasure_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NullSingletonClass μ] (N : Ω → ℝ) : NullSingletonClass (negMeasure μ N) := by
  rw [negMeasure_def]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- Section 4 & Appendix B: Lemma 1 holds for any pair of 2D censored Gaussian-Gamma models
`jointCensoredPDF` with respect to `censoredMeasure2D a b`. -/
theorem lemma1_bathtub_optimal_jointCensored
    (μP μN : ℝ) {σSqP σSqN : NNReal} (hσP : σSqP ≠ 0) (hσN : σSqN ≠ 0)
    {θP θN : ℝ} (hθP : 0 < θP) (hθN : 0 < θN)
    (α₁P α₂P α₃P : ℝ) {α₄P : ℝ} (hα₄P : α₄P ≠ 0)
    (α₁N α₂N α₃N : ℝ) {α₄N : ℝ} (hα₄N : α₄N ≠ 0)
    {a b : ℝ} (hab : a < b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set (ℝ × ℝ)}
    (hsplit : IsBinaryTieSplit
      (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zp Zn)
    {X : ℝ}
    (hX_lt : avgAccuracy (censoredMeasure2D a b)
      (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p
      (optBinaryPos (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zp)
      (optBinaryNeg (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zn) < X)
    (hX_pos : 0 < mixtureMeasure (censoredMeasure2D a b)
      (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p
      {r | X < optLocalAccuracy
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p r}) :
    ∃ z0 ∈ Ico (1 / 2 : ℝ) X, ∃ C ⊆ thresholdLevelSet
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p z0, MeasurableSet C ∧
      IsClassificationDomains (censoredMeasure2D a b)
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)
        (bathtubPos (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zp z0 C)
        (bathtubNeg (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zn z0 C)
        (bathtubHoldout (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p z0 C) ∧
      MeetsAccuracyTarget (censoredMeasure2D a b)
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p X
        (bathtubPos (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zp z0 C)
        (bathtubNeg (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zn z0 C) ∧
      avgAccuracy (censoredMeasure2D a b)
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p
        (bathtubPos (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zp z0 C)
        (bathtubNeg (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Zn z0 C) = X ∧
      ∀ DP DN Dh, IsClassificationDomains (censoredMeasure2D a b)
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) DP DN Dh →
        MeetsAccuracyTarget (censoredMeasure2D a b)
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p X DP DN →
        holdoutMass (censoredMeasure2D a b)
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p
          (bathtubHoldout (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p z0 C) ≤
          holdoutMass (censoredMeasure2D a b)
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b) p Dh := by
  have hP := isProbDensity_jointCensoredPDF μP hσP hθP α₁P α₂P α₃P hα₄P hab
  have hN := isProbDensity_jointCensoredPDF μN hσN hθN α₁N α₂N α₃N hα₄N hab
  have hPm := measurable_jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b
  have hNm := measurable_jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b
  have := nullSingletonClass_censoredMeasure2D a b
  have := nullSingletonClass_posMeasure_of (μ := censoredMeasure2D a b)
    (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
  have := nullSingletonClass_negMeasure_of (μ := censoredMeasure2D a b)
    (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)
  exact lemma1_bathtub_optimal_of_nullSingleton hP hN hPm hNm hp0 hp1 hsplit hX_lt hX_pos

/-- Section 4 (line 265): Lemma 1 also holds for the truncated and renormalized censored
Gaussian-Gamma assay densities on $\{(x, y) : 0 \le y \le 1\}$. -/
theorem lemma1_bathtub_optimal_truncated_jointCensored
    (μP μN : ℝ) {σSqP σSqN : NNReal} (hσP : σSqP ≠ 0) (hσN : σSqN ≠ 0)
    {θP θN : ℝ} (hθP : 0 < θP) (hθN : 0 < θN)
    (α₁P α₂P α₃P : ℝ) {α₄P : ℝ} (hα₄P : α₄P ≠ 0)
    (α₁N α₂N α₃N : ℝ) {α₄N : ℝ} (hα₄N : α₄N ≠ 0)
    {a b : ℝ} (hab : a < b) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set (ℝ × ℝ)}
    (hsplit : IsBinaryTieSplit
      (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
      (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zp Zn)
    {X : ℝ}
    (hX_lt : avgAccuracy (censoredMeasure2D a b)
      (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
      (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p
      (optBinaryPos
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zp)
      (optBinaryNeg
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zn) < X)
    (hX_pos : 0 < mixtureMeasure (censoredMeasure2D a b)
      (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
      (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
        (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p
      {r | X < optLocalAccuracy
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p r}) :
    ∃ z0 ∈ Ico (1 / 2 : ℝ) X, ∃ C ⊆ thresholdLevelSet
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p z0, MeasurableSet C ∧
      IsClassificationDomains (censoredMeasure2D a b)
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b))
        (bathtubPos
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zp z0 C)
        (bathtubNeg
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zn z0 C)
        (bathtubHoldout
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p z0 C) ∧
      MeetsAccuracyTarget (censoredMeasure2D a b)
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p X
        (bathtubPos
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zp z0 C)
        (bathtubNeg
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zn z0 C) ∧
      avgAccuracy (censoredMeasure2D a b)
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p
        (bathtubPos
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zp z0 C)
        (bathtubNeg
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Zn z0 C) = X ∧
      ∀ DP DN Dh, IsClassificationDomains (censoredMeasure2D a b)
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
        (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
          (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) DP DN Dh →
        MeetsAccuracyTarget (censoredMeasure2D a b)
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p X DP DN →
        holdoutMass (censoredMeasure2D a b)
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
          (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
            (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p
          (bathtubHoldout
            (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
              (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
            (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
              (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p z0 C) ≤
          holdoutMass (censoredMeasure2D a b)
            (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
              (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
            (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
              (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)) p Dh := by
  have hP := isProbDensity_truncated_jointCensoredPDF μP hσP hθP α₁P α₂P α₃P hα₄P hab
  have hN := isProbDensity_truncated_jointCensoredPDF μN hσN hθN α₁N α₂N α₃N hα₄N hab
  have hs : MeasurableSet {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1} :=
    measurableSet_Icc.preimage measurable_snd
  have hPm := measurable_truncatedRenormDensity (censoredMeasure2D a b)
    {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1} hs
    (measurable_jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b)
  have hNm := measurable_truncatedRenormDensity (censoredMeasure2D a b)
    {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1} hs
    (measurable_jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b)
  have := nullSingletonClass_censoredMeasure2D a b
  have := nullSingletonClass_posMeasure_of (μ := censoredMeasure2D a b)
    (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
      (jointCensoredPDF μP σSqP θP α₁P α₂P α₃P α₄P a b))
  have := nullSingletonClass_negMeasure_of (μ := censoredMeasure2D a b)
    (truncatedRenormDensity (censoredMeasure2D a b) {q : ℝ × ℝ | q.2 ∈ Icc (0 : ℝ) 1}
      (jointCensoredPDF μN σSqN θN α₁N α₂N α₃N α₄N a b))
  exact lemma1_bathtub_optimal_of_nullSingleton hP hN hPm hNm hp0 hp1 hsplit hX_lt hX_pos

end ParametricApplication

section NonVacuityWitness

private lemma censoredMeasure2D_restrict_subset {a b c d : ℝ} (hca : a ≤ c) (hdb : d ≤ b)
    {e f : ℝ} (he0 : 0 ≤ e) :
    (censoredMeasure2D a b).restrict (Ioo c d ×ˢ Ioo e f) =
      volume.restrict (Ioo c d ×ˢ Ioo e f) := by
  let S := Ioo c d ×ˢ Ioo e f
  have hmap (w : ℝ) (hw : w ≤ a ∨ b ≤ w) :
      ((volume.restrict (Ioi (0 : ℝ))).map (fun y ↦ (w, y))) S = 0 := by
    rw [Measure.map_apply (measurable_const.prodMk measurable_id')
      (measurableSet_Ioo.prod measurableSet_Ioo)]
    have h_empty : (fun y ↦ (w, y)) ⁻¹' S = ∅ := by
      ext y; simp only [S, mem_preimage, mem_prod, mem_Ioo, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, _⟩
      rcases hw with ha | hb <;> linarith
    rw [h_empty, measure_empty]
  have hsub : S ⊆ Ioo a b ×ˢ Ioi 0 := fun r ⟨hx, hy⟩ ↦
    ⟨⟨hca.trans_lt hx.1, hx.2.trans_le hdb⟩, he0.trans_lt hy.1⟩
  rw [censoredMeasure2D_def, Measure.restrict_add, Measure.restrict_add,
    Measure.restrict_eq_zero.mpr (hmap a (Or.inl le_rfl)),
    Measure.restrict_eq_zero.mpr (hmap b (Or.inr le_rfl)), add_zero, add_zero,
    Measure.restrict_restrict_of_subset hsub]

private lemma inv_sqrt_two_pi_bounds :
    (1 / 3 : ℝ) < (√(2 * Real.pi))⁻¹ ∧ (√(2 * Real.pi))⁻¹ < 1 := by
  have h3 : √(2 * Real.pi) < 3 := by
    calc √(2 * Real.pi) < √(3 ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_four])
      _ = 3 := Real.sqrt_sq (by norm_num)
  have h1 : 1 < √(2 * Real.pi) := by
    calc (1 : ℝ) = √(1 ^ 2) := (Real.sqrt_sq zero_le_one).symm
      _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_gt_three])
  exact ⟨by rw [one_div]; exact inv_strictAnti₀ (by positivity) h3, inv_lt_one_of_one_lt₀ h1⟩

private lemma exp_neg_one_gt_third : (1 / 3 : ℝ) < Real.exp (-1) := by
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (by positivity) Real.exp_one_lt_three

private lemma exp_neg_two_gt_ninth : (1 / 9 : ℝ) < Real.exp (-2) := by
  rw [show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add]
  nlinarith [exp_neg_one_gt_third]

private lemma gamma_sigmoid_le_120 (x : ℝ) : Real.Gamma (sigmoidShape 1 1 0 2 x) ≤ 120 := by
  have hk2 : sigmoidShape 1 1 0 2 x < 6 := by
    rw [sigmoidShape_apply]; norm_num; linarith [Real.tanh_lt_one x]
  have hk1 : 4 < sigmoidShape 1 1 0 2 x := by
    rw [sigmoidShape_apply]; norm_num; linarith [Real.neg_one_lt_tanh x]
  have hmono : Real.Gamma (sigmoidShape 1 1 0 2 x) ≤ Real.Gamma 6 :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (by linarith : (2 : ℝ) ≤ sigmoidShape 1 1 0 2 x)
      (by norm_num : (2 : ℝ) ≤ 6) hk2.le
  have h6 : Real.Gamma 6 = 120 := by
    rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  exact hmono.trans_eq h6

private lemma jointP_lower_of_mem {r : ℝ × ℝ} (hx : r.1 ∈ Ioo (0 : ℝ) 1) (hy : 1 < r.2) :
    (√(2 * Real.pi))⁻¹ * (1 / 3) * ((1 / 120 : ℝ) * r.2 ^ (3 : ℝ) * Real.exp (-r.2)) ≤
      jointCensoredPDF 1 1 1 1 1 0 2 0 1 r := by
  have hy0 : 0 ≤ r.2 := by linarith
  rw [jointCensoredPDF_interior ⟨hx, mem_Ioi.mpr (by linarith)⟩, jointInteriorPDF_apply]
  have h_gauss : (√(2 * Real.pi))⁻¹ * (1 / 3) ≤ gaussianPDFReal 1 1 r.1 := by
    rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsq : (r.1 - 1) ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    exact exp_neg_one_gt_third.le.trans (Real.exp_le_exp.mpr (by linarith))
  have h_gamma : (1 / 120 : ℝ) * r.2 ^ (3 : ℝ) * Real.exp (-r.2) ≤
      gammaPDFReal (sigmoidShape 1 1 0 2 r.1) (1 / 1) r.2 := by
    rw [gammaPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h hy0).elim), div_self one_ne_zero,
      Real.one_rpow, one_mul, one_div (Real.Gamma _)]
    have hk4 : 4 < sigmoidShape 1 1 0 2 r.1 := by
      rw [sigmoidShape_apply]; norm_num; linarith [Real.neg_one_lt_tanh r.1]
    have hG_pos : 0 < Real.Gamma (sigmoidShape 1 1 0 2 r.1) :=
      Real.Gamma_pos_of_pos (by linarith)
    have hinv : (1 / 120 : ℝ) ≤ (Real.Gamma (sigmoidShape 1 1 0 2 r.1))⁻¹ := by
      rw [one_div]; exact inv_anti₀ hG_pos (gamma_sigmoid_le_120 r.1)
    have hrpow : r.2 ^ (3 : ℝ) ≤ r.2 ^ (sigmoidShape 1 1 0 2 r.1 - 1) :=
      Real.rpow_le_rpow_of_exponent_le hy.le (by linarith)
    gcongr
  exact mul_le_mul h_gauss h_gamma (by positivity)
    ((by positivity : (0 : ℝ) ≤ (√(2 * Real.pi))⁻¹ * (1 / 3)).trans h_gauss)

private lemma jointN_lower_of_mem {r : ℝ × ℝ} (hx : r.1 ∈ Ioo (0 : ℝ) 1)
    (hy : r.2 ∈ Ioo (1 : ℝ) 2) :
    (1 / 81 : ℝ) ≤ jointCensoredPDF 0 1 1 0 0 0 1 0 1 r := by
  have hy0 : 0 ≤ r.2 := by linarith [hy.1]
  rw [jointCensoredPDF_interior ⟨hx, mem_Ioi.mpr (by linarith [hy.1])⟩, jointInteriorPDF_apply]
  have h_gauss : (1 / 9 : ℝ) ≤ gaussianPDFReal 0 1 r.1 := by
    rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]
    have hsq : r.1 ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have h1 : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := inv_sqrt_two_pi_bounds.1.le
    have h2 : (1 / 3 : ℝ) ≤ Real.exp (-r.1 ^ 2 / 2) :=
      exp_neg_one_gt_third.le.trans (Real.exp_le_exp.mpr (by linarith))
    nlinarith
  have h_gamma : (1 / 9 : ℝ) ≤ gammaPDFReal (sigmoidShape 0 0 0 1 r.1) (1 / 1) r.2 := by
    have hk : sigmoidShape 0 0 0 1 r.1 = 1 := by rw [sigmoidShape_apply]; ring
    rw [hk, gammaPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h hy0).elim), div_self one_ne_zero,
      Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul, one_mul]
    exact exp_neg_two_gt_ninth.le.trans (Real.exp_le_exp.mpr (by linarith [hy.2]))
  nlinarith

private lemma jointN_upper_of_mem {r : ℝ × ℝ} (hx : r.1 ∈ Ioo (0 : ℝ) 1) (hy : 0 < r.2) :
    jointCensoredPDF 0 1 1 0 0 0 1 0 1 r ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-r.2) := by
  rw [jointCensoredPDF_interior ⟨hx, mem_Ioi.mpr hy⟩, jointInteriorPDF_apply]
  have h_gauss : gaussianPDFReal 0 1 r.1 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num)))
  have h_gamma : gammaPDFReal (sigmoidShape 0 0 0 1 r.1) (1 / 1) r.2 = Real.exp (-r.2) := by
    have hk : sigmoidShape 0 0 0 1 r.1 = 1 := by rw [sigmoidShape_apply]; ring
    rw [hk, gammaPDFReal, ite_eq_left_iff.mpr (fun h ↦ (h hy.le).elim), div_self one_ne_zero,
      Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul, one_mul]
  rw [h_gamma]
  exact mul_le_mul_of_nonneg_right h_gauss (Real.exp_pos _).le

/-- Section 4 & Appendix A: concrete non-degenerate instantiation of Lemma 1 on the censored 2D
Gaussian-Gamma assay (`P` has non-constant sigmoidal shape `k_P(x) = tanh x + 5` and mean `1`;
`N` has shape `1` and mean `0`; prevalence `p = 1 / 2`; target `X = 49999 / 50000`), verifying
all hypotheses hold jointly without vacuity. -/
theorem salivaModel_lemma1_nonvacuous :
    let P := jointCensoredPDF 1 1 1 1 1 0 2 0 1
    let N := jointCensoredPDF 0 1 1 0 0 0 1 0 1
    let μ := censoredMeasure2D 0 1
    let p : ℝ := 1 / 2
    let X : ℝ := 49999 / 50000
    let Zp := tieLocus P N p
    IsProbDensity μ P ∧ IsProbDensity μ N ∧
    IsBinaryTieSplit P N p Zp ∅ ∧
    avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p ∅) < X ∧
    0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r} ∧
    ∃ z0 ∈ Ico (1 / 2 : ℝ) X, ∃ C ⊆ thresholdLevelSet P N p z0, MeasurableSet C ∧
      IsClassificationDomains μ P N
        (bathtubPos P N p Zp z0 C) (bathtubNeg P N p ∅ z0 C) (bathtubHoldout P N p z0 C) ∧
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p ∅ z0 C) ∧
      avgAccuracy μ P N p (bathtubPos P N p Zp z0 C) (bathtubNeg P N p ∅ z0 C) = X ∧
      ∀ DP DN Dh, IsClassificationDomains μ P N DP DN Dh →
        MeetsAccuracyTarget μ P N p X DP DN →
        holdoutMass μ P N p (bathtubHoldout P N p z0 C) ≤ holdoutMass μ P N p Dh := by
  intro P N μ p X Zp
  have hp0 : (0 : ℝ) ≤ p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  have hP := isProbDensity_jointCensoredPDF 1 (σSq := 1) one_ne_zero (θ := 1) zero_lt_one
    1 1 0 (α₄ := 2) (by norm_num) (a := 0) (b := 1) zero_lt_one
  have hN := isProbDensity_jointCensoredPDF 0 (σSq := 1) one_ne_zero (θ := 1) zero_lt_one
    0 0 0 (α₄ := 1) one_ne_zero (a := 0) (b := 1) zero_lt_one
  have hPm := measurable_jointCensoredPDF 1 1 1 1 1 0 2 0 1
  have hNm := measurable_jointCensoredPDF 0 1 1 0 0 0 1 0 1
  have hP_nn := jointCensoredPDF_nonneg 1 1 (θ := 1) zero_lt_one
    1 1 0 (α₄ := 2) (by norm_num) 0 1
  have hN_nn := jointCensoredPDF_nonneg 0 1 (θ := 1) zero_lt_one
    0 0 0 (α₄ := 1) one_ne_zero 0 1
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hsplit : IsBinaryTieSplit P N p Zp ∅ :=
    isBinaryTieSplit_tieLocus_empty P N p hPm hNm
  have h_avg_lt : avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p ∅) < X := by
    let g : ℝ × ℝ → ℝ := fun r ↦ mixtureDensity P N p r - optLocalAccuracy P N p r *
      mixtureDensity P N p r
    have hg_eq : ∀ r, g r = min (p * P r) ((1 - p) * N r) := fun r ↦ by
      dsimp only [g]
      rw [optLocalAccuracy_mul_mixtureDensity hP_nn hN_nn hp0 hp1 r, mixtureDensity_apply]
      linarith [min_add_max (p * P r) ((1 - p) * N r)]
    have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ by
      rw [hg_eq]; exact le_min (mul_nonneg hp0 (hP_nn r))
        (mul_nonneg (sub_nonneg.mpr hp1) (hN_nn r))
    have hZ_int : Integrable (fun r ↦ optLocalAccuracy P N p r * mixtureDensity P N p r) μ :=
      integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
        (measurable_optLocalAccuracy hPm hNm p).aemeasurable
        ⟨1, ae_of_all _ fun r ↦ abs_le.mpr
          ⟨by linarith [optLocalAccuracy_nonneg hP_nn hN_nn hp0 hp1 r],
           optLocalAccuracy_le_one hP_nn hN_nn hp0 hp1 r⟩⟩ univ
    have hg_int : Integrable g μ := hQ.integrable.sub hZ_int
    have hg_tot : (∫ r, g r ∂μ) = 1 -
        avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p ∅) := by
      dsimp only [g]
      rw [integral_sub hQ.integrable hZ_int, hQ.integral_eq_one,
        optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit]
    let S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 1 2
    have hS_m : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
    have h_low : ∀ r ∈ S, (1 / 19440 : ℝ) ≤ g r := fun r hr ↦ by
      rw [hg_eq]
      have hP_ge : (1 / 9720 : ℝ) ≤ P r := by
        have h1 := jointP_lower_of_mem hr.1 hr.2.1
        have h2 : (1 / 3 : ℝ) ≤ (√(2 * Real.pi))⁻¹ := inv_sqrt_two_pi_bounds.1.le
        have h3 : (1 : ℝ) ≤ r.2 ^ (3 : ℝ) := Real.one_le_rpow hr.2.1.le (by norm_num)
        have h4 : (1 / 9 : ℝ) ≤ Real.exp (-r.2) :=
          exp_neg_two_gt_ninth.le.trans (Real.exp_le_exp.mpr (by linarith [hr.2.2]))
        calc (1 / 9720 : ℝ) = (1 / 3) * (1 / 3) * (1 / 120 * 1 * (1 / 9)) := by norm_num
          _ ≤ (√(2 * Real.pi))⁻¹ * (1 / 3) * ((1 / 120 : ℝ) * r.2 ^ (3 : ℝ) * Real.exp (-r.2)) :=
              by gcongr
          _ ≤ P r := h1
      have hN_ge : (1 / 9720 : ℝ) ≤ N r :=
        (by norm_num : (1 / 9720 : ℝ) ≤ 1 / 81).trans (jointN_lower_of_mem hr.1 hr.2)
      exact le_min (by dsimp only [p]; linarith) (by dsimp only [p]; linarith)
    have hvol_S : (volume : Measure (ℝ × ℝ)).real S = 1 := by
      rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ioo]
      norm_num
    have hS_int : (1 / 19440 : ℝ) ≤ ∫ r in S, g r ∂μ := by
      have h_eq : (∫ r in S, g r ∂μ) = ∫ r in S, g r ∂volume :=
        congrArg (integral · g) (censoredMeasure2D_restrict_subset le_rfl le_rfl zero_le_one)
      rw [h_eq]
      have hg_vol : IntegrableOn g S volume := by
        rw [IntegrableOn, ← censoredMeasure2D_restrict_subset le_rfl le_rfl zero_le_one]
        exact hg_int.integrableOn
      have hconst : (∫ _ in S, (1 / 19440 : ℝ) ∂volume) = 1 / 19440 := by
        rw [setIntegral_const, hvol_S, smul_eq_mul, one_mul]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
        hg_vol hS_m h_low
    dsimp only [X]
    linarith [setIntegral_le_integral (s := S) hg_int (ae_of_all _ hg_nn)]
  have h_above_pos : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r} := by
    let T : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 1000 1001
    have hT_m : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
    have hT_sub : T ⊆ {r | X < optLocalAccuracy P N p r} := fun r hr ↦ by
      have hr2_pos : 0 < r.2 := by linarith [hr.2.1]
      have h_pow : (10 ^ 9 : ℝ) ≤ r.2 ^ (3 : ℝ) := by
        have h1 : (1000 : ℝ) ^ (3 : ℝ) ≤ r.2 ^ (3 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hr.2.1.le (by norm_num)
        have h2 : (1000 : ℝ) ^ (3 : ℝ) = 10 ^ 9 := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        linarith
      have hP_ge : (10 ^ 9 / 360 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-r.2)) ≤ P r := by
        have h1 := jointP_lower_of_mem hr.1 (by linarith [hr.2.1])
        have h2 : (10 ^ 9 / 360 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-r.2)) ≤
            (√(2 * Real.pi))⁻¹ * (1 / 3) * ((1 / 120 : ℝ) * r.2 ^ (3 : ℝ) * Real.exp (-r.2)) := by
          calc (10 ^ 9 / 360 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-r.2))
              = (√(2 * Real.pi))⁻¹ * (1 / 3) * ((1 / 120 : ℝ) * 10 ^ 9 * Real.exp (-r.2)) := by
                ring
            _ ≤ (√(2 * Real.pi))⁻¹ * (1 / 3) * ((1 / 120 : ℝ) * r.2 ^ (3 : ℝ) * Real.exp (-r.2)) :=
                by gcongr
        exact h2.trans h1
      have hN_le : N r ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-r.2) :=
        jointN_upper_of_mem hr.1 hr2_pos
      have h_base : 0 < (√(2 * Real.pi))⁻¹ * Real.exp (-r.2) :=
        mul_pos (by linarith [inv_sqrt_two_pi_bounds.1]) (Real.exp_pos _)
      have h_PN : 50000 * N r < P r := by
        calc 50000 * N r ≤ 50000 * ((√(2 * Real.pi))⁻¹ * Real.exp (-r.2)) := by gcongr
          _ < (10 ^ 9 / 360 : ℝ) * ((√(2 * Real.pi))⁻¹ * Real.exp (-r.2)) :=
              mul_lt_mul_of_pos_right (by norm_num) h_base
          _ ≤ P r := hP_ge
      have hP_pos : 0 < P r := lt_of_le_of_lt (mul_nonneg (by norm_num) (hN_nn r)) h_PN
      have hQ_pos : 0 < mixtureDensity P N p r := by
        rw [mixtureDensity_apply]; dsimp only [p]; linarith [hN_nn r]
      have hX_lt_P : X < p * P r / mixtureDensity P N p r := by
        rw [lt_div_iff₀ hQ_pos, mixtureDensity_apply]
        dsimp only [X, p]; linarith
      rw [mem_ofPred_eq, optLocalAccuracy_apply]
      exact hX_lt_P.trans_le (div_le_div_of_nonneg_right (le_max_left _ _) hQ_pos.le)
    have hT_int_pos : 0 < ∫ r in T, mixtureDensity P N p r ∂μ := by
      have h_eq : (∫ r in T, mixtureDensity P N p r ∂μ) =
          ∫ r in T, mixtureDensity P N p r ∂volume :=
        congrArg (integral · (mixtureDensity P N p))
          (censoredMeasure2D_restrict_subset le_rfl le_rfl (by norm_num))
      rw [h_eq]
      have hQ_vol : IntegrableOn (mixtureDensity P N p) T volume := by
        rw [IntegrableOn, ← censoredMeasure2D_restrict_subset le_rfl le_rfl (by norm_num)]
        exact hQ.integrable.integrableOn
      have hQ_nn_ae : ∀ᵐ r ∂volume.restrict T, 0 ≤ mixtureDensity P N p r :=
        ae_of_all _ (mixtureDensity_nonneg hP_nn hN_nn hp0 hp1)
      rw [setIntegral_pos_iff_support_of_nonneg_ae hQ_nn_ae hQ_vol]
      have h_pos_on : ∀ r ∈ T, 0 < mixtureDensity P N p r := fun r hr ↦ by
        rw [mixtureDensity_apply]
        have hP_p := jointCensoredPDF_pos_interior 1 (σSq := 1) one_ne_zero (θ := 1) zero_lt_one
          1 1 0 (α₄ := 2) (by norm_num) 0 1 ⟨hr.1, mem_Ioi.mpr (by linarith [hr.2.1])⟩
        dsimp only [p]; linarith [hN_nn r]
      have h_sub_supp : T ⊆ Function.support (mixtureDensity P N p) ∩ T := fun r hr ↦
        ⟨(h_pos_on r hr).ne', hr⟩
      refine lt_of_lt_of_le ?_ (measure_mono h_sub_supp)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      norm_num
    have hT_real : 0 < (mixtureMeasure μ P N p).real T := by
      rwa [mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hT_m]
    have hT_pos : 0 < mixtureMeasure μ P N p T := by
      rw [pos_iff_ne_zero]; intro h0; rw [measureReal_def, h0, ENNReal.toReal_zero] at hT_real
      exact lt_irrefl 0 hT_real
    exact hT_pos.trans_le (measure_mono hT_sub)
  exact ⟨hP, hN, hsplit, h_avg_lt, h_above_pos,
    lemma1_bathtub_optimal_jointCensored 1 0 (σSqP := 1) (σSqN := 1) one_ne_zero one_ne_zero
      (θP := 1) (θN := 1) zero_lt_one zero_lt_one 1 1 0 (α₄P := 2) (by norm_num)
      0 0 0 (α₄N := 1) one_ne_zero (a := 0) (b := 1) zero_lt_one
      hp0 hp1 hsplit h_avg_lt h_above_pos⟩

end NonVacuityWitness

end Papers.arxiv_2202_00494
