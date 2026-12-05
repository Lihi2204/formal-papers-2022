module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Salar Hosseini, Paeiz Azmi, Nader
   Mokari, "Average Age of Information Minimization in Reliable Covert Communication on
   Time-Varying Channels", arXiv:2205.01533 (v1), https://arxiv.org/abs/2205.01533. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2205_01533.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Compiled Statement Discrepancies in `arXiv:2205.01533v1`

This module formalizes machine-checked counterexamples on genuine carriers for the three
compiled mathematical discrepancies identified in `2022-05-03.tex`
(`arXiv:2205.01533v1`):

1. `erratum_theorem_one_highPower_counterexample`: In Theorem 1 and Appendix A
   (`2022-05-03.tex:190-191, 350-359`), the authors state unconditionally (without the
   moderate-power regime bound `p_a h_{aw} ≤ σ̌² (μ - μ⁻¹)`) that Willie's minimum total
   detection error rate equals `minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw`, and eq. (20)
   omits the intermediate interval `(σ̌² μ, p_a h_{aw} + σ̌² / μ)`. For standing parameters
   `σSq₀ = 1`, `μ = 2`, `pₐ = 2`, `hₐw = 1`, the paper's formula is strictly negative, whereas
   the true piecewise total error rate `willieTotalErrorClosedForm` is nonnegative everywhere and
   equals `0` at `ϑ* = p_a h_{aw} + σ̌² / μ`.
2. `erratum_sic_rate_sorting_counterexample`: In Section II.E (`2022-05-03.tex:224`), the text
   claims unconditionally that `h_{ai} < h_{aj}` implies `R_i < R_j` (and hence `d_j < d_i`). For
   `K = 2`, `h = ![1, 2]`, `p = ![10, 1]`, and `σSq = 1`, user `1` has a strictly lower PD-NOMA
   achievable rate than user `0` despite `h 0 < h 1`.
3. `erratum_willie_distance_monotonicity_counterexample`: In Section IV
   (`2022-05-03.tex:312-313`), the text states that Willie's minimum total detection error rate
   `ξ*` decreases as Willie moves away from the central region to the edge region. Under the
   path-loss model `h_{aw} = χ d_{aw}^{-α}` with `χ = 1`, `α = 2`, `σSq₀ = 1`, `μ = 2`,
   `pₐ = 1`, `d₁ = 1`, and `d₂ = 2`, `ξ*` strictly increases with distance.

## Source correspondence

Corresponds to `2022-05-03.tex` (`arXiv:2205.01533v1`):
- Theorem 1 (`2022-05-03.tex:190-191`) and Appendix A (`2022-05-03.tex:350-359`).
- Section II.E (`2022-05-03.tex:224`).
- Section IV (`2022-05-03.tex:312-313`).
-/

public section

namespace Papers.arxiv_2205_01533

/-! ### Private Auxiliary Lemmas -/

private theorem log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private theorem inv_two_log_two_pos : 0 < 1 / (2 * Real.log 2) :=
  div_pos zero_lt_one (mul_pos (by norm_num) log_two_pos)

private theorem willieFalseAlarmClosedForm_example_nonneg (ϑ : ℝ) :
    0 ≤ willieFalseAlarmClosedForm 1 2 ϑ := by
  rw [willieFalseAlarmClosedForm_def]
  split_ifs with h1 h2
  · norm_num
  · have hϑ_pos : 0 < ϑ := by linarith
    have h_ge_one : 1 ≤ 1 * 2 / ϑ := (one_le_div hϑ_pos).mpr h2
    exact mul_nonneg inv_two_log_two_pos.le (Real.log_nonneg h_ge_one)
  · exact le_rfl

private theorem willieMissDetectionClosedForm_example_nonneg (ϑ : ℝ) :
    0 ≤ willieMissDetectionClosedForm 1 2 2 1 ϑ := by
  rw [willieMissDetectionClosedForm_def]
  split_ifs with h1 h2
  · exact le_rfl
  · have h_ge_one : 1 ≤ 2 * (ϑ - 2 * 1) / 1 := by linarith
    exact mul_nonneg inv_two_log_two_pos.le (Real.log_nonneg h_ge_one)
  · norm_num

private theorem nomaInterferencePower_example_zero :
    nomaInterferencePower (![10, 1] : Fin 2 → ℝ) 0 = 1 := by
  rw [nomaInterferencePower_def, Finset.sum_filter, Fin.sum_univ_two]
  simp

private theorem nomaInterferencePower_example_one :
    nomaInterferencePower (![10, 1] : Fin 2 → ℝ) 1 = 0 := by
  rw [nomaInterferencePower_def, Finset.sum_filter, Fin.sum_univ_two]
  simp

private theorem pathLossChannelGain_one_two :
    pathLossChannelGain 1 1 2 = 1 := by
  rw [pathLossChannelGain_def, Real.one_rpow]
  norm_num

private theorem pathLossChannelGain_two_two :
    pathLossChannelGain 1 2 2 = 1 / 4 := by
  rw [pathLossChannelGain_def, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  norm_num

/-! ### 1. Discrepancy in Theorem 1 and Appendix A (High-Power Regime) -/

/-- **Discrepancy 1 (Theorem 1 & Appendix A high-power regime)**: In `arXiv:2205.01533v1`
(`2022-05-03.tex:190-191, 350-359`), Theorem 1 states unconditionally (without bounding
`p_a * h_{aw} ≤ σ̌² * (μ - μ⁻¹)`) that Willie's minimum total detection error rate is given by
`minTotalErrorRatePaperFormula σSq₀ μ pₐ hₐw = (1 / (2 ln μ)) ln(μ σ̌² / (p_a h_{aw} + σ̌² / μ))`,
and eq. (20) omits the intermediate interval `(σ̌² μ, p_a h_{aw} + σ̌² / μ)`. For standing
parameters `σSq₀ = 1`, `μ = 2`, `pₐ = 2`, `hₐw = 1`, the paper's formula yields a strictly
negative value, whereas the true piecewise total error rate `willieTotalErrorClosedForm` is
nonnegative for every threshold `ϑ` and equals `0` at `ϑ* = p_a h_{aw} + σ̌² / μ`. -/
theorem erratum_theorem_one_highPower_counterexample :
    minTotalErrorRatePaperFormula 1 2 2 1 < 0 ∧
    (∀ ϑ : ℝ, 0 ≤ willieTotalErrorClosedForm 1 2 2 1 ϑ) ∧
    willieTotalErrorClosedForm 1 2 2 1 (optimalDetectionThreshold 1 2 2 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [minTotalErrorRatePaperFormula_def]
    have h_ratio : (2 * 1 : ℝ) / (2 * 1 + 1 / 2) = 4 / 5 := by norm_num
    rw [h_ratio]
    exact mul_neg_of_pos_of_neg inv_two_log_two_pos (Real.log_neg (by norm_num) (by norm_num))
  · intro ϑ
    rw [willieTotalErrorClosedForm_def]
    exact add_nonneg
      (willieFalseAlarmClosedForm_example_nonneg ϑ)
      (willieMissDetectionClosedForm_example_nonneg ϑ)
  · rw [optimalDetectionThreshold_def, willieTotalErrorClosedForm_def,
      willieFalseAlarmClosedForm_def, willieMissDetectionClosedForm_def]
    split_ifs with h1 h2 h3 h4
    all_goals try linarith
    have h_arg : (2 : ℝ) * (2 * 1 + 1 / 2 - 2 * 1) / 1 = 1 := by norm_num
    rw [h_arg, Real.log_one]
    ring

/-! ### 2. Discrepancy in Unqualified SIC Rate Ordering Claim -/

/-- **Discrepancy 2 (Unqualified SIC rate ordering claim)**: In `arXiv:2205.01533v1`
(`2022-05-03.tex:224`), Section II.E states unconditionally that if `h_{ai} < h_{aj}` for
`{i, j} ⊂ K`, then `R_i < R_j` and consequently `d_j < d_i`. For `K = 2`, channel gains
`h = ![1, 2]`, power allocation `p = ![10, 1]`, and noise variance `σSq = 1` (all strictly
positive with `h 0 < h 1`), user `1` achieves a strictly lower PD-NOMA rate than user `0`
(`R_2 < R_1` in 1-based indexing) because user `0`'s higher transmit power outweighs the
channel-gain ordering. -/
theorem erratum_sic_rate_sorting_counterexample :
    (∀ k : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) k) ∧
    (∀ k : Fin 2, 0 < (![10, 1] : Fin 2 → ℝ) k) ∧
    (![1, 2] : Fin 2 → ℝ) 0 < (![1, 2] : Fin 2 → ℝ) 1 ∧
    nomaAchievableRateBits (![1, 2] : Fin 2 → ℝ) (![10, 1] : Fin 2 → ℝ) 1 1 <
      nomaAchievableRateBits (![1, 2] : Fin 2 → ℝ) (![10, 1] : Fin 2 → ℝ) 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num
  · intro k
    fin_cases k <;> norm_num
  · norm_num
  · rw [nomaAchievableRateBits_def, nomaAchievableRateBits_def,
      nomaInterferencePower_example_one, nomaInterferencePower_example_zero]
    have h_rate1 :
        (1 : ℝ) + (![1, 2] : Fin 2 → ℝ) 1 * (![10, 1] : Fin 2 → ℝ) 1 /
          ((![1, 2] : Fin 2 → ℝ) 1 * 0 + 1) = 3 := by
      norm_num
    have h_rate0 :
        (1 : ℝ) + (![1, 2] : Fin 2 → ℝ) 0 * (![10, 1] : Fin 2 → ℝ) 0 /
          ((![1, 2] : Fin 2 → ℝ) 0 * 1 + 1) = 6 := by
      norm_num
    rw [h_rate1, h_rate0]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Discrepancy in Distance Monotonicity Direction -/

/-- **Discrepancy 3 (Distance monotonicity direction slip)**: In `arXiv:2205.01533v1`
(`2022-05-03.tex:312-313`), Section IV states that Willie's probability of detection error
`ξ*` decreases as Willie moves away from the central region to the edge region. Under the
path-loss model `h_{aw} = χ d_{aw}^{-α}` with `χ = 1`, `α = 2`, `σSq₀ = 1`, `μ = 2`,
`pₐ = 1`, and distances `0 < d₁ = 1 < d₂ = 2` (within the moderate-power regime where
Theorem 1's formula is valid and positive), `minTotalErrorRatePaperFormula` strictly
increases from `d₁ = 1` to `d₂ = 2`. -/
theorem erratum_willie_distance_monotonicity_counterexample :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    0 < minTotalErrorRatePaperFormula 1 2 1 (pathLossChannelGain 1 1 2) ∧
    minTotalErrorRatePaperFormula 1 2 1 (pathLossChannelGain 1 1 2) <
      minTotalErrorRatePaperFormula 1 2 1 (pathLossChannelGain 1 2 2) := by
  rw [pathLossChannelGain_one_two, pathLossChannelGain_two_two,
    minTotalErrorRatePaperFormula_def, minTotalErrorRatePaperFormula_def]
  have h_arg1 : (2 * 1 : ℝ) / (1 * 1 + 1 / 2) = 4 / 3 := by norm_num
  have h_arg2 : (2 * 1 : ℝ) / (1 * (1 / 4) + 1 / 2) = 8 / 3 := by norm_num
  rw [h_arg1, h_arg2]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · exact mul_pos inv_two_log_two_pos (Real.log_pos (by norm_num))
  · exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (by norm_num) (by norm_num))
      inv_two_log_two_pos

end Papers.arxiv_2205_01533
