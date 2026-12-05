module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Tsan-Cheng Yu,
   "Limit theorems for patterns in ranked tree‐child networks", arXiv:2204.07676 (v1),
   https://arxiv.org/abs/2204.07676, DOI: https://doi.org/10.1002/rsa.21177. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_07676.Asymptotics
public import Papers.arxiv_2204_07676.Defs
public import Papers.arxiv_2204_07676.FrequentPartition
public import Papers.arxiv_2204_07676.FrequentTransitions
public import Papers.arxiv_2204_07676.TridentCherry

import Mathlib.Data.Fintype.Prod

/-!
# Frequent Patterns `(c-i)` and `(c-ii)`: Exact Means and Complete Expansions

Formalizes exact means, first-order recurrences, closed-form rational formulas, and complete
inverse-power asymptotic expansions (`Lemma 8`) for the two frequent height-`2` fringe patterns
`(c-i)` and `(c-ii)` and their overlapping subpatterns under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07676.meanC1`, `Papers.arxiv_2204_07676.meanOverlapC1`,
  `Papers.arxiv_2204_07676.meanC2`, `Papers.arxiv_2204_07676.meanOverlapC2`.
* `Papers.arxiv_2204_07676.meanC1_succ`, `Papers.arxiv_2204_07676.meanOverlapC1_succ`,
  `Papers.arxiv_2204_07676.meanC2_succ`, `Papers.arxiv_2204_07676.meanOverlapC2_succ`.
* `Papers.arxiv_2204_07676.meanC1_eq_closedForm`,
  `Papers.arxiv_2204_07676.meanOverlapC1_eq_closedForm`,
  `Papers.arxiv_2204_07676.meanC2_eq_closedForm`,
  `Papers.arxiv_2204_07676.meanOverlapC2_eq_closedForm`.
* `Papers.arxiv_2204_07676.asymptoticSim_meanC1`,
  `Papers.arxiv_2204_07676.asymptoticSim_meanOverlapC1`,
  `Papers.arxiv_2204_07676.asymptoticSim_meanC2`,
  `Papers.arxiv_2204_07676.asymptoticSim_meanOverlapC2`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_meanC1_div`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_meanC2_div`,
  `Papers.arxiv_2204_07676.exists_hasCompleteAsymptoticExpansion_meanOverlapC2_div`.

## Source correspondence

From `pattern-RTCN-sub.tex` (`arXiv:2204.07676v1`): Section 3
(`Lemma 8`, , , ).

## Formalization Notes

Formalization note on Section 3 (, line 605 of `pattern-RTCN-sub.tex`): the
printed numerator of `\tau_n` omits the quadratic term `-66905671 n^2` and prints `-66128140 n`
in place of `+66128140 n`, and the denominator `(n - 7)` vanishes at `n = 7` where
`meanOverlapC1 7 = 19 / 1350`; `meanOverlapC1_eq_closedForm` states and proves the exact formula
for all `n ≥ 8`.
-/

public section

namespace Papers.arxiv_2204_07676

open Asymptotics Filter Finset MeasureTheory PhylogeneticTree ProbabilityTheory
open scoped BigOperators

/-- Expected number of `(c-i)` occurrences `ρ_n = E[X_n]` under `forwardMeasure` (`0` for
`n < 2`). -/
noncomputable def meanC1 (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (countC1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0

theorem meanC1_def (n : ℕ) : meanC1 n =
    if hn : 2 ≤ n then ∫ h, (countC1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl

@[simp] theorem meanC1_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    meanC1 n = ∫ h, (countC1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by simp [meanC1_def, hn]

/-- Expected number of overlapping `(c-i)` occurrences `τ_n = E[Y_n]` under `forwardMeasure`
(`0` for `n < 2`). -/
noncomputable def meanOverlapC1 (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (countOverlapC1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0

theorem meanOverlapC1_def (n : ℕ) : meanOverlapC1 n =
    if hn : 2 ≤ n then ∫ h, (countOverlapC1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl

@[simp] theorem meanOverlapC1_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    meanOverlapC1 n = ∫ h, (countOverlapC1 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [meanOverlapC1_def, hn]

/-- Expected number of `(c-ii)` occurrences under `forwardMeasure` (`0` for `n < 2`). -/
noncomputable def meanC2 (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (countC2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0

theorem meanC2_def (n : ℕ) : meanC2 n =
    if hn : 2 ≤ n then ∫ h, (countC2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl

@[simp] theorem meanC2_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    meanC2 n = ∫ h, (countC2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by simp [meanC2_def, hn]

/-- Expected number of overlapping `(c-ii)` occurrences under `forwardMeasure` (`0` for
`n < 2`). -/
noncomputable def meanOverlapC2 (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then ∫ h, (countOverlapC2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0

theorem meanOverlapC2_def (n : ℕ) : meanOverlapC2 n =
    if hn : 2 ≤ n then ∫ h, (countOverlapC2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) else 0 := by rfl

@[simp] theorem meanOverlapC2_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    meanOverlapC2 n = ∫ h, (countOverlapC2 h : ℝ) ∂(forwardMeasure ⟨n, hn⟩) := by
  simp [meanOverlapC2_def, hn]

theorem meanC1_two : meanC1 2 = 0 := by
  rw [meanC1_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show countC1 h = 0 by
    have h1 := seven_overlapC1_add_five_nonOverlapC1_le h; have h2 := countC1_eq h; omega]

theorem meanOverlapC1_two : meanOverlapC1 2 = 0 := by
  rw [meanOverlapC1_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show countOverlapC1 h = 0 by
    have h1 := seven_overlapC1_add_five_nonOverlapC1_le h; omega]

theorem meanC2_two : meanC2 2 = 0 := by
  rw [meanC2_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show countC2 h = 0 by
    have h1 := seven_overlapC2_add_five_nonOverlapC2_le h; have h2 := countC2_eq h; omega]

theorem meanOverlapC2_two : meanOverlapC2 2 = 0 := by
  rw [meanOverlapC2_of_two_le le_rfl]
  simp [fun h : ForwardHistory 2 ↦ show countOverlapC2 h = 0 by
    have h1 := seven_overlapC2_add_five_nonOverlapC2_le h; omega]

/-- First-order recurrence for `meanC1` (`Lemma 8`, ). -/
theorem meanC1_succ {n : ℕ} (hn : 2 ≤ n) :
    meanC1 (n + 1) = (1 - 5 / (n : ℝ)) ^ 2 * meanC1 n +
      (4 / (n : ℝ) - 12 / (n : ℝ) ^ 2) * tridentMean n := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanC1_of_two_le (by omega), meanC1_of_two_le hn, tridentMean_of_two_le hn,
    integral_forwardMeasure_step hn (fun h' ↦ (countC1 h' : ℝ))]
  have hstep (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, (countC1 (h.step p) : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 5 / (n : ℝ)) ^ 2 * (countC1 h : ℝ) +
          (4 / (n : ℝ) - 12 / (n : ℝ) ^ 2) * (tridentCount h : ℝ) := by
    rw [sum_step_countC1_eq]; field_simp [hn_ne]
  simp_rw [hstep]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul]

/-- First-order recurrence for `meanOverlapC1` (`Lemma 8`, ). -/
theorem meanOverlapC1_succ {n : ℕ} (hn : 2 ≤ n) :
    meanOverlapC1 (n + 1) = (1 - 7 / (n : ℝ)) ^ 2 * meanOverlapC1 n -
      (4 / (n : ℝ) ^ 2) * tridentMean n + (4 / (n : ℝ) ^ 2) * tridentSecondMoment n := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanOverlapC1_of_two_le (by omega), meanOverlapC1_of_two_le hn, tridentMean_of_two_le hn,
    tridentSecondMoment_of_two_le hn,
    integral_forwardMeasure_step hn (fun h' ↦ (countOverlapC1 h' : ℝ))]
  have hstep (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, (countOverlapC1 (h.step p) : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 7 / (n : ℝ)) ^ 2 * (countOverlapC1 h : ℝ) -
          (4 / (n : ℝ) ^ 2) * (tridentCount h : ℝ) +
          (4 / (n : ℝ) ^ 2) * (tridentCount h : ℝ) ^ 2 := by
    rw [sum_step_countOverlapC1_eq]; field_simp [hn_ne]; ring
  simp_rw [hstep]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- First-order recurrence for `meanC2` (`(c-ii)` analog of `Lemma 8`). -/
theorem meanC2_succ {n : ℕ} (hn : 2 ≤ n) :
    meanC2 (n + 1) = (1 - 5 / (n : ℝ)) ^ 2 * meanC2 n +
      (2 / (n : ℝ) - 6 / (n : ℝ) ^ 2) * tridentMean n := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanC2_of_two_le (by omega), meanC2_of_two_le hn, tridentMean_of_two_le hn,
    integral_forwardMeasure_step hn (fun h' ↦ (countC2 h' : ℝ))]
  have hstep (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, (countC2 (h.step p) : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 5 / (n : ℝ)) ^ 2 * (countC2 h : ℝ) +
          (2 / (n : ℝ) - 6 / (n : ℝ) ^ 2) * (tridentCount h : ℝ) := by
    rw [sum_step_countC2_eq]; field_simp [hn_ne]
  simp_rw [hstep]
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul]

/-- First-order recurrence for `meanOverlapC2` (`(c-ii)` analog of `Lemma 8`). -/
theorem meanOverlapC2_succ {n : ℕ} (hn : 2 ≤ n) :
    meanOverlapC2 (n + 1) = (1 - 7 / (n : ℝ)) ^ 2 * meanOverlapC2 n -
      (1 / (n : ℝ) ^ 2) * tridentMean n + (1 / (n : ℝ) ^ 2) * tridentSecondMoment n := by
  let _ := instIsProbabilityMeasureForwardMeasure ⟨n, hn⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanOverlapC2_of_two_le (by omega), meanOverlapC2_of_two_le hn, tridentMean_of_two_le hn,
    tridentSecondMoment_of_two_le hn,
    integral_forwardMeasure_step hn (fun h' ↦ (countOverlapC2 h' : ℝ))]
  have hstep (h : ForwardHistory n) :
      (∑ p : Fin n × Fin n, (countOverlapC2 (h.step p) : ℝ)) / (n : ℝ) ^ 2 =
        (1 - 7 / (n : ℝ)) ^ 2 * (countOverlapC2 h : ℝ) -
          (1 / (n : ℝ) ^ 2) * (tridentCount h : ℝ) +
          (1 / (n : ℝ) ^ 2) * (tridentCount h : ℝ) ^ 2 := by
    rw [sum_step_countOverlapC2_eq]; field_simp [hn_ne]; ring
  simp_rw [hstep]
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, integral_const_mul]

theorem meanC2_eq_half_meanC1 (n : ℕ) : meanC2 n = meanC1 n / 2 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => rw [Nat.zero_add, meanC2_two, meanC1_two]; ring
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, meanC2_succ (by omega), meanC1_succ (by omega),
        ih (by omega)]
      ring
  · simp [meanC2_def, meanC1_def, hn]

theorem meanOverlapC2_eq_quarter_meanOverlapC1 (n : ℕ) :
    meanOverlapC2 n = meanOverlapC1 n / 4 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => rw [Nat.zero_add, meanOverlapC2_two, meanOverlapC1_two]; ring
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, meanOverlapC2_succ (by omega),
        meanOverlapC1_succ (by omega), ih (by omega)]
      ring
  · simp [meanOverlapC2_def, meanOverlapC1_def, hn]

private lemma meanC1_three : meanC1 3 = 0 := by
  rw [meanC1_succ le_rfl, meanC1_two, tridentMean_two]; norm_num

private lemma meanC1_four : meanC1 4 = 0 := by
  rw [meanC1_succ (by omega), meanC1_three, tridentMean_three]; norm_num

private lemma meanC1_five : meanC1 5 = 1 / 6 := by
  rw [meanC1_succ (by omega), meanC1_four, tridentMean_four]; norm_num

private lemma meanC1_six : meanC1 6 = 19 / 75 := by
  rw [meanC1_succ (by omega), meanC1_five, tridentMean_eq_closedForm (by omega)]; norm_num

/-- Closed-form rational formula for `meanC1 n` for all `n ≥ 6`
(`Lemma 8`, ). -/
theorem meanC1_eq_closedForm {n : ℕ} (hn : 6 ≤ n) :
    meanC1 n = ((1080 * (n : ℝ) ^ 5 - 16668 * (n : ℝ) ^ 4 + 96992 * (n : ℝ) ^ 3 -
        261735 * (n : ℝ) ^ 2 + 319471 * (n : ℝ) - 135654) * (n : ℝ)) /
      (20790 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) - 4) * ((n : ℝ) - 5)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => rw [Nat.zero_add, meanC1_six]; norm_num
  | succ k ih =>
    rw [show k + 1 + 6 = (k + 6) + 1 by omega, meanC1_succ (by omega), ih (by omega),
      tridentMean_eq_closedForm (by omega : 4 ≤ k + 6)]
    push_cast; have hx : (0 : ℝ) ≤ k := Nat.cast_nonneg k; generalize (k : ℝ) = x at hx ⊢
    rw [show x + 6 - 1 = x + 5 by ring, show x + 6 - 2 = x + 4 by ring,
      show x + 6 - 3 = x + 3 by ring, show x + 6 - 4 = x + 2 by ring,
      show x + 6 - 5 = x + 1 by ring, show x + 6 + 1 - 1 = x + 6 by ring,
      show x + 6 + 1 - 2 = x + 5 by ring, show x + 6 + 1 - 3 = x + 4 by ring,
      show x + 6 + 1 - 4 = x + 3 by ring, show x + 6 + 1 - 5 = x + 2 by ring]
    field_simp; ring

private lemma meanOverlapC1_three : meanOverlapC1 3 = 0 := by
  rw [meanOverlapC1_succ le_rfl, meanOverlapC1_two, tridentMean_two, tridentSecondMoment_two]
  norm_num

private lemma meanOverlapC1_four : meanOverlapC1 4 = 0 := by
  rw [meanOverlapC1_succ (by omega), meanOverlapC1_three, tridentMean_three,
    tridentSecondMoment_three]; norm_num

private lemma meanOverlapC1_five : meanOverlapC1 5 = 0 := by
  rw [meanOverlapC1_succ (by omega), meanOverlapC1_four, tridentMean_four,
    tridentSecondMoment_four]; norm_num

private lemma meanOverlapC1_six : meanOverlapC1 6 = 0 := by
  rw [meanOverlapC1_succ (by omega), meanOverlapC1_five,
    tridentMean_eq_closedForm (by omega : 4 ≤ 5), tridentSecondMoment_five]; norm_num

theorem meanOverlapC1_seven : meanOverlapC1 7 = 19 / 1350 := by
  rw [meanOverlapC1_succ (by omega), meanOverlapC1_six,
    tridentMean_eq_closedForm (by omega : 4 ≤ 6), tridentSecondMoment_six]; norm_num

private lemma meanOverlapC1_eight : meanOverlapC1 8 = 278 / 11025 := by
  rw [meanOverlapC1_succ (by omega), meanOverlapC1_seven,
    tridentMean_eq_closedForm (by omega : 4 ≤ 7), tridentSecondMoment_seven]; norm_num

/-- Closed-form rational formula for `meanOverlapC1 n` for all `n ≥ 8`
(corrected `Lemma 8`, ). -/
theorem meanOverlapC1_eq_closedForm {n : ℕ} (hn : 8 ≤ n) :
    meanOverlapC1 n = (2 * (4290 * (n : ℝ) ^ 7 - 125730 * (n : ℝ) ^ 6 + 1509970 * (n : ℝ) ^ 5 -
        9550275 * (n : ℝ) ^ 4 + 33968326 * (n : ℝ) ^ 3 - 66905671 * (n : ℝ) ^ 2 +
        66128140 * (n : ℝ) - 24510098) * (n : ℝ)) /
      (1576575 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
        ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => rw [Nat.zero_add, meanOverlapC1_eight]; norm_num
  | succ k ih =>
    rw [show k + 1 + 8 = (k + 8) + 1 by omega, meanOverlapC1_succ (by omega), ih (by omega),
      tridentMean_eq_closedForm (by omega : 4 ≤ k + 8),
      tridentSecondMoment_eq_closedForm (by omega : 7 ≤ k + 8)]
    push_cast; have hx : (0 : ℝ) ≤ k := Nat.cast_nonneg k; generalize (k : ℝ) = x at hx ⊢
    rw [show x + 8 - 1 = x + 7 by ring, show x + 8 - 2 = x + 6 by ring,
      show x + 8 - 3 = x + 5 by ring, show x + 8 - 4 = x + 4 by ring,
      show x + 8 - 5 = x + 3 by ring, show x + 8 - 6 = x + 2 by ring,
      show x + 8 - 7 = x + 1 by ring, show x + 8 + 1 - 1 = x + 8 by ring,
      show x + 8 + 1 - 2 = x + 7 by ring, show x + 8 + 1 - 3 = x + 6 by ring,
      show x + 8 + 1 - 4 = x + 5 by ring, show x + 8 + 1 - 5 = x + 4 by ring,
      show x + 8 + 1 - 6 = x + 3 by ring, show x + 8 + 1 - 7 = x + 2 by ring]
    field_simp; ring

/-- Closed-form rational formula for `meanC2 n` for all `n ≥ 6`. -/
theorem meanC2_eq_closedForm {n : ℕ} (hn : 6 ≤ n) :
    meanC2 n = ((1080 * (n : ℝ) ^ 5 - 16668 * (n : ℝ) ^ 4 + 96992 * (n : ℝ) ^ 3 -
        261735 * (n : ℝ) ^ 2 + 319471 * (n : ℝ) - 135654) * (n : ℝ)) /
      (41580 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) *
        ((n : ℝ) - 4) * ((n : ℝ) - 5)) := by
  rw [meanC2_eq_half_meanC1, meanC1_eq_closedForm hn]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast
  rw [show (k : ℝ) + 6 - 1 = (k : ℝ) + 5 by ring, show (k : ℝ) + 6 - 2 = (k : ℝ) + 4 by ring,
    show (k : ℝ) + 6 - 3 = (k : ℝ) + 3 by ring, show (k : ℝ) + 6 - 4 = (k : ℝ) + 2 by ring,
    show (k : ℝ) + 6 - 5 = (k : ℝ) + 1 by ring]
  field_simp; ring

/-- Closed-form rational formula for `meanOverlapC2 n` for all `n ≥ 8`. -/
theorem meanOverlapC2_eq_closedForm {n : ℕ} (hn : 8 ≤ n) :
    meanOverlapC2 n = ((4290 * (n : ℝ) ^ 7 - 125730 * (n : ℝ) ^ 6 + 1509970 * (n : ℝ) ^ 5 -
        9550275 * (n : ℝ) ^ 4 + 33968326 * (n : ℝ) ^ 3 - 66905671 * (n : ℝ) ^ 2 +
        66128140 * (n : ℝ) - 24510098) * (n : ℝ)) /
      (3153150 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) *
        ((n : ℝ) - 5) * ((n : ℝ) - 6) * ((n : ℝ) - 7)) := by
  rw [meanOverlapC2_eq_quarter_meanOverlapC1, meanOverlapC1_eq_closedForm hn]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast
  rw [show (k : ℝ) + 8 - 1 = (k : ℝ) + 7 by ring, show (k : ℝ) + 8 - 2 = (k : ℝ) + 6 by ring,
    show (k : ℝ) + 8 - 3 = (k : ℝ) + 5 by ring, show (k : ℝ) + 8 - 4 = (k : ℝ) + 4 by ring,
    show (k : ℝ) + 8 - 5 = (k : ℝ) + 3 by ring, show (k : ℝ) + 8 - 6 = (k : ℝ) + 2 by ring,
    show (k : ℝ) + 8 - 7 = (k : ℝ) + 1 by ring]
  field_simp; ring

private lemma exists_hasCompleteAsymptoticExpansion_invProd (k : ℕ) :
    ∃ l, HasCompleteAsymptoticExpansion
        (fun n ↦ ∏ j ∈ Finset.Icc 1 k, ((n : ℝ) / ((n : ℝ) - (j : ℝ)))) l ∧
      l 0 = 1 := by
  induction k with
  | zero => exact ⟨_, hasCompleteAsymptoticExpansion_const 1, rfl⟩
  | succ k ih =>
    obtain ⟨lk, hlk, hlk0⟩ := ih
    obtain ⟨ls, hls, hls0⟩ := exists_hasCompleteAsymptoticExpansion_div_sub 0 (k + 1 : ℕ)
    refine ⟨_, (hlk.mul hls).congr_eventually (Eventually.of_forall fun n ↦ ?_), by
      simp [hlk0, hls0]⟩
    dsimp only; rw [Finset.prod_Icc_succ_top (by omega)]; push_cast; simp

/-- `meanC1 n / n` admits a complete inverse-power expansion with leading term `4 / 77`. -/
theorem exists_hasCompleteAsymptoticExpansion_meanC1_div :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanC1 n / (n : ℝ)) lam ∧ lam 0 = 4 / 77 := by
  have hp := (((((hasCompleteAsymptoticExpansion_const 1080).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 1).const_mul 16668)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul 96992)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 3).const_mul 261735)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 4).const_mul 319471)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 5).const_mul 135654)
  obtain ⟨lp, hlp, hlp0⟩ := exists_hasCompleteAsymptoticExpansion_invProd 5
  refine ⟨_, ((hp.mul hlp).const_mul (1 / 20790)).congr_eventually ?_, by
    simp [hlp0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 6] with n hn
  rw [meanC1_eq_closedForm hn]
  simp only [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide, Finset.prod_insert,
    Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_singleton]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast
  rw [show (k : ℝ) + 6 - 1 = (k : ℝ) + 5 by ring, show (k : ℝ) + 6 - 2 = (k : ℝ) + 4 by ring,
    show (k : ℝ) + 6 - 3 = (k : ℝ) + 3 by ring, show (k : ℝ) + 6 - 4 = (k : ℝ) + 2 by ring,
    show (k : ℝ) + 6 - 5 = (k : ℝ) + 1 by ring]
  field_simp

/-- `meanOverlapC1 n / n` admits a complete inverse-power expansion with leading term
`4 / 735`. -/
theorem exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanOverlapC1 n / (n : ℝ)) lam ∧
      lam 0 = 4 / 735 := by
  have hp := (((((((hasCompleteAsymptoticExpansion_const 4290).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 1).const_mul 125730)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul 1509970)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 3).const_mul 9550275)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 4).const_mul 33968326)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 5).const_mul 66905671)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 6).const_mul 66128140)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 7).const_mul 24510098)
  obtain ⟨lp, hlp, hlp0⟩ := exists_hasCompleteAsymptoticExpansion_invProd 7
  refine ⟨_, ((hp.mul hlp).const_mul (2 / 1576575)).congr_eventually ?_, by
    simp [hlp0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 8] with n hn
  rw [meanOverlapC1_eq_closedForm hn]
  simp only [show Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} by decide, Finset.prod_insert,
    Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_singleton]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast
  rw [show (k : ℝ) + 8 - 1 = (k : ℝ) + 7 by ring, show (k : ℝ) + 8 - 2 = (k : ℝ) + 6 by ring,
    show (k : ℝ) + 8 - 3 = (k : ℝ) + 5 by ring, show (k : ℝ) + 8 - 4 = (k : ℝ) + 4 by ring,
    show (k : ℝ) + 8 - 5 = (k : ℝ) + 3 by ring, show (k : ℝ) + 8 - 6 = (k : ℝ) + 2 by ring,
    show (k : ℝ) + 8 - 7 = (k : ℝ) + 1 by ring]
  field_simp

theorem exists_hasCompleteAsymptoticExpansion_meanC2_div :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanC2 n / (n : ℝ)) lam ∧ lam 0 = 2 / 77 := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanC1_div
  refine ⟨_, (hlam.const_mul (1 / 2)).congr_eventually
    (Eventually.of_forall fun n ↦ by dsimp only; rw [meanC2_eq_half_meanC1]; ring),
    by simp [h0]; norm_num⟩

theorem exists_hasCompleteAsymptoticExpansion_meanOverlapC2_div :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanOverlapC2 n / (n : ℝ)) lam ∧
      lam 0 = 1 / 735 := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div
  refine ⟨_, (hlam.const_mul (1 / 4)).congr_eventually
    (Eventually.of_forall fun n ↦ by dsimp only; rw [meanOverlapC2_eq_quarter_meanOverlapC1]; ring),
    by simp [h0]; norm_num⟩

theorem asymptoticSim_meanC1 : AsymptoticSim meanC1 (4 / 77) (fun n ↦ (n : ℝ)) := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanC1_div
  rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun _ hn ↦
    Nat.cast_ne_zero.mpr (by omega))]
  exact h0 ▸ hlam.tendsto_atTop

theorem asymptoticSim_meanOverlapC1 :
    AsymptoticSim meanOverlapC1 (4 / 735) (fun n ↦ (n : ℝ)) := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div
  rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun _ hn ↦
    Nat.cast_ne_zero.mpr (by omega))]
  exact h0 ▸ hlam.tendsto_atTop

theorem asymptoticSim_meanC2 : AsymptoticSim meanC2 (2 / 77) (fun n ↦ (n : ℝ)) := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanC2_div
  rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun _ hn ↦
    Nat.cast_ne_zero.mpr (by omega))]
  exact h0 ▸ hlam.tendsto_atTop

theorem asymptoticSim_meanOverlapC2 :
    AsymptoticSim meanOverlapC2 (1 / 735) (fun n ↦ (n : ℝ)) := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanOverlapC2_div
  rw [asymptoticSim_iff_tendsto_div ((eventually_ge_atTop 1).mono fun _ hn ↦
    Nat.cast_ne_zero.mpr (by omega))]
  exact h0 ▸ hlam.tendsto_atTop

theorem exists_hasCompleteAsymptoticExpansion_tridentSecondMoment_div_sq :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ tridentSecondMoment n / (n : ℝ) ^ 2) lam ∧
      lam 0 = 1 / 49 := by
  have hp := (((((((hasCompleteAsymptoticExpansion_const 32175).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 1).const_mul 594825)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 2).const_mul 3960110)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 3).const_mul 10054065)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 4).const_mul 2875852)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 5).const_mul 58833733)).sub
    ((hasCompleteAsymptoticExpansion_inv_pow 6).const_mul 92961907)).add
    ((hasCompleteAsymptoticExpansion_inv_pow 7).const_mul 42401933)
  obtain ⟨lp, hlp, hlp0⟩ := exists_hasCompleteAsymptoticExpansion_invProd 6
  refine ⟨_, ((hp.mul hlp).const_mul (1 / 1576575)).congr_eventually ?_, by
    simp [hlp0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 7] with n hn
  rw [tridentSecondMoment_eq_closedForm hn]
  simp only [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide, Finset.prod_insert,
    Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.prod_singleton]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; push_cast
  rw [show (k : ℝ) + 7 - 1 = (k : ℝ) + 6 by ring, show (k : ℝ) + 7 - 2 = (k : ℝ) + 5 by ring,
    show (k : ℝ) + 7 - 3 = (k : ℝ) + 4 by ring, show (k : ℝ) + 7 - 4 = (k : ℝ) + 3 by ring,
    show (k : ℝ) + 7 - 5 = (k : ℝ) + 2 by ring, show (k : ℝ) + 7 - 6 = (k : ℝ) + 1 by ring]
  field_simp

theorem exists_hasCompleteAsymptoticExpansion_meanC1_diff :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanC1 n - meanC1 (n + 1)) lam ∧
      lam 0 = -4 / 77 := by
  obtain ⟨lr, hlr, hlr0⟩ := exists_hasCompleteAsymptoticExpansion_meanC1_div
  obtain ⟨lt, hlt, hlt0⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  have h1 := hasCompleteAsymptoticExpansion_inv_pow 1
  have c1 := (hasCompleteAsymptoticExpansion_const 10).sub (h1.const_mul 25)
  have c2 := (hasCompleteAsymptoticExpansion_const 4).sub (h1.const_mul 12)
  refine ⟨_, ((c1.mul hlr).sub (c2.mul hlt)).congr_eventually ?_,
    by simp [hlr0, hlt0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanC1_succ hn, pow_one]; field_simp [hn0]; ring

theorem exists_hasCompleteAsymptoticExpansion_meanOverlapC1_diff :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanOverlapC1 n - meanOverlapC1 (n + 1)) lam ∧
      lam 0 = -4 / 735 := by
  obtain ⟨lo, hlo, hlo0⟩ := exists_hasCompleteAsymptoticExpansion_meanOverlapC1_div
  obtain ⟨lt, hlt, _⟩ := exists_hasCompleteAsymptoticExpansion_tridentMean_div
  obtain ⟨ls, hls, hls0⟩ := exists_hasCompleteAsymptoticExpansion_tridentSecondMoment_div_sq
  have h1 := hasCompleteAsymptoticExpansion_inv_pow 1
  have c1 := (hasCompleteAsymptoticExpansion_const 14).sub (h1.const_mul 49)
  refine ⟨_, (((c1.mul hlo).add ((hlt.mul h1).const_mul 4)).sub
      (hls.const_mul 4)).congr_eventually ?_, by simp [hlo0, hls0]; norm_num⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [meanOverlapC1_succ hn, pow_one]; field_simp [hn0]; ring

theorem exists_hasCompleteAsymptoticExpansion_meanC2_diff :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanC2 n - meanC2 (n + 1)) lam ∧
      lam 0 = -2 / 77 := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanC1_diff
  refine ⟨_, (hlam.const_mul (1 / 2)).congr_eventually
    (Eventually.of_forall fun n ↦ by
      dsimp only; rw [meanC2_eq_half_meanC1, meanC2_eq_half_meanC1]; ring),
    by simp [h0]; norm_num⟩

theorem exists_hasCompleteAsymptoticExpansion_meanOverlapC2_diff :
    ∃ lam, HasCompleteAsymptoticExpansion (fun n ↦ meanOverlapC2 n - meanOverlapC2 (n + 1)) lam ∧
      lam 0 = -1 / 735 := by
  obtain ⟨lam, hlam, h0⟩ := exists_hasCompleteAsymptoticExpansion_meanOverlapC1_diff
  refine ⟨_, (hlam.const_mul (1 / 4)).congr_eventually (Eventually.of_forall fun n ↦ by
    dsimp only; rw [meanOverlapC2_eq_quarter_meanOverlapC1, meanOverlapC2_eq_quarter_meanOverlapC1]
    ring), by simp [h0]; norm_num⟩

end Papers.arxiv_2204_07676
