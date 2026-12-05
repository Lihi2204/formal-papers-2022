/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Xu, Shanli Ye, Zhihui Zhou, "A
   Derivative-Hilbert operator Acting on Dirichlet spaces", arXiv:2207.08368,
   https://arxiv.org/abs/2207.08368. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Papers.arxiv_2207_08368.BergmanDefs
public import Papers.arxiv_2207_08368.Defs

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Infinite-Measure Rejection Witnesses for Derivative-Hilbert Operators

This module collects boundary witnesses confirming that the finite-mass guard
`μ (Set.Ico (0 : ℝ) 1) < ⊤` built into the predicates of `Defs.lean` cleanly rejects infinite
positive Borel measures on $[0, 1)$, including both infinite point masses and $\sigma$-finite
infinite atomic measures:
* $\infty \cdot \delta_{1/2}$ (`infiniteDirac_not_valid`);
* the $\sigma$-finite atomic measure $\sum_{k=0}^\infty \delta_{2^{-(k+1)}}$
  (`atomicInfMeasure_not_valid`).

## Main declarations

* `Papers.arxiv_2207_08368.infiniteDirac_not_valid`: rejection witness for the infinite Dirac
  measure $\infty \cdot \delta_{1/2}$.
* `Papers.arxiv_2207_08368.atomicInfMeasure_not_valid`: rejection witness for the
  $\sigma$-finite infinite atomic measure $\sum_{k=0}^\infty \delta_{2^{-(k+1)}}$.

## Source correspondence

In `main.tex` (`arXiv:2207.08368`):
- Theorems 2.1, 2.2, Corollary 2.1, and Theorem 2.3 (`main.tex:107-326`): intended-domain finite
  positive Borel measures on $[0, 1)$ and finite-mass necessity excluding infinite measures on
  $[0, 1)$ (`infiniteDirac_not_valid`, `atomicInfMeasure_not_valid`).

## References

* Y. Xu, S. Ye, and Z. Zhou, *A Derivative-Hilbert operator Acting on Dirichlet spaces*,
  arXiv:2207.08368.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08368

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-- **Infinite-measure rejection witness (infinite point mass)**: the measure
$\infty \cdot \delta_{1/2}$ assigns infinite mass to $[0, 1)$ and fails every Carleson,
moment-decay, well-definedness, boundedness, and compactness predicate in `Defs.lean`. -/
theorem infiniteDirac_not_valid (α β s : ℝ) :
    let μ : Measure ℝ := (⊤ : ℝ≥0∞) • Measure.dirac (1 / 2 : ℝ)
    μ (Set.Ico (0 : ℝ) 1) = ⊤ ∧
      ¬ IsCarlesonMeasure μ s ∧
      ¬ IsVanishingCarlesonMeasure μ s ∧
      ¬ SatisfiesMomentDecay μ α ∧
      ¬ IsWellDefinedDerivHilbert μ α ∧
      ¬ IsBoundedDerivHilbert μ α β ∧
      ¬ IsCompactDerivHilbert μ α β ∧
      ¬ IsBoundedDerivHilbertOnBergman μ := by
  intro μ
  have hmem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
  have htop : μ (Set.Ico (0 : ℝ) 1) = ⊤ := by
    dsimp only [μ]
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ico,
      Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
  have hnot_lt : ¬ μ (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [htop]
    exact lt_irrefl ⊤
  refine ⟨htop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hnot_lt h.measure_lt_top
  · exact fun h ↦ hnot_lt (by rw [isVanishingCarlesonMeasure_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [satisfiesMomentDecay_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isWellDefinedDerivHilbert_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isBoundedDerivHilbert_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isCompactDerivHilbert_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isBoundedDerivHilbertOnBergman_def] at h; exact h.1)

private lemma atomicInf_mem_Ico (k : ℕ) :
    ((1 / 2 : ℝ) ^ (k + 1)) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)⟩

/-- **Infinite-measure rejection witness ($\sigma$-finite atomic measure)**: the $\sigma$-finite
measure $\nu = \sum_{k=0}^\infty \delta_{2^{-(k+1)}}$ supported in $(0, 1)$ satisfies
$\nu([0, 1)) = \infty$ and therefore fails every Carleson, moment-decay, well-definedness,
boundedness, and compactness predicate due to the `ν (Set.Ico (0 : ℝ) 1) < ⊤` guard. -/
theorem atomicInfMeasure_not_valid (α β s : ℝ) :
    let ν : Measure ℝ := Measure.sum (fun k : ℕ ↦ Measure.dirac ((1 / 2 : ℝ) ^ (k + 1)))
    ν (Set.Ico (0 : ℝ) 1) = ⊤ ∧
      SFinite ν ∧
      ¬ IsCarlesonMeasure ν s ∧
      ¬ IsVanishingCarlesonMeasure ν s ∧
      ¬ SatisfiesMomentDecay ν α ∧
      ¬ IsWellDefinedDerivHilbert ν α ∧
      ¬ IsBoundedDerivHilbert ν α β ∧
      ¬ IsCompactDerivHilbert ν α β ∧
      ¬ IsBoundedDerivHilbertOnBergman ν := by
  intro ν
  have htop : ν (Set.Ico (0 : ℝ) 1) = ⊤ := by
    dsimp only [ν]
    rw [Measure.sum_apply _ measurableSet_Ico]
    have hterm : (fun k : ℕ ↦ Measure.dirac ((1 / 2 : ℝ) ^ (k + 1)) (Set.Ico (0 : ℝ) 1)) =
        fun _ : ℕ ↦ (1 : ℝ≥0∞) := by
      ext k
      rw [Measure.dirac_apply' _ measurableSet_Ico,
        Set.indicator_of_mem (atomicInf_mem_Ico k), Pi.one_apply]
    rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hsfin : SFinite ν := by
    dsimp only [ν]
    infer_instance
  have hnot_lt : ¬ ν (Set.Ico (0 : ℝ) 1) < ⊤ := by
    rw [htop]
    exact lt_irrefl ⊤
  refine ⟨htop, hsfin, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hnot_lt h.measure_lt_top
  · exact fun h ↦ hnot_lt (by rw [isVanishingCarlesonMeasure_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [satisfiesMomentDecay_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isWellDefinedDerivHilbert_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isBoundedDerivHilbert_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isCompactDerivHilbert_def] at h; exact h.1)
  · exact fun h ↦ hnot_lt (by rw [isBoundedDerivHilbertOnBergman_def] at h; exact h.1)

end Papers.arxiv_2207_08368
