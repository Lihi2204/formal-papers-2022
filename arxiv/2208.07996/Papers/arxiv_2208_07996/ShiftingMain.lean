module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ShiftingCrossBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shifting Debiasing Mean Squared Error Theorem

This module combines the expected-shift second moment, bootstrap fluctuation variance, and
cross-term asymptotic bounds into the mean squared error difference bound for the shifting debiasing
estimator and proves the main shifting debiasing MSE reduction theorem (Theorem 2) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.shifting_mse_diff_bound`:
  combined $O(n^{-2}) + O(n^{-5/2})$ MSE difference upper bound for shifting debiasing.
- `Papers.arxiv_2208_07996.main_shifting_theorem`:
  Theorem 2 establishing strict MSE reduction under the variance condition
  $\frac{\sigma_2^2}{4} + \sigma_3 + \sigma_4 - \frac{\sigma_1}{C_K} > 0$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:together}` (§6.2.4): `shifting_mse_diff_bound`.
- `\label{thm:main_shifting}` (§3, Theorem 2): `main_shifting_theorem`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Shifting MSE Difference Bound and Main Theorem -/

/-- Combined $O(n^{-2}) + O(n^{-5/2})$ upper bound on the mean squared error difference between
the shifting debiased estimator and the plug-in estimator for $n \ge 1$ and $K \ge C_K n$
($C_K > 0$):
$\mathbb{E}[(F(\bar{\mathbf{x}}) + \hat{c} - F(\mathbf{x}^*))^2] -
\mathbb{E}[(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2] \le
\frac{-\sigma_2^2 / 4 + \sigma_1 / C_K - \sigma_3 - \sigma_4}{n^2} + C n^{-5/2}$. -/
theorem shifting_mse_diff_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) {C_K : ℝ} (hCK : 0 < C_K) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) -
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n ≤
        (-(sigma2 F μ) ^ 2 / 4 + sigma1 F μ / C_K - sigma3 F μ - sigma4 F μ) / (n : ℝ) ^ 2 +
          C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C1, hC1_0, h1⟩ := est_expectedShiftC_sq μ hμ hF
  obtain ⟨C2, hC2_0, h2⟩ := est_shiftDelta_sq μ hμ hF hCK
  obtain ⟨C3, hC3_0, h3⟩ := est_expectedShiftC_Fdiff μ hμ hF
  refine ⟨C1 + C2 + 2 * C3, by positivity, fun n K hn hCK_le ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 1 ≤ K :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hCK hn_pos) hCK_le))
  rw [jointExpect_shiftDebiasedEstimate_sub_sq hn hK μ hμ hF]
  have hb1 := h1 n hn; have hb2 := h2 n K hn hCK_le; have hb3 := h3 n hn
  have halg1 : (sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) + sigma1 F μ / (C_K * (n : ℝ) ^ 2) +
      2 * (-(sigma2 F μ) ^ 2 / (4 * (n : ℝ) ^ 2) -
        (sigma3 F μ + sigma4 F μ) / (2 * (n : ℝ) ^ 2)) =
      (-(sigma2 F μ) ^ 2 / 4 + sigma1 F μ / C_K - sigma3 F μ - sigma4 F μ) / (n : ℝ) ^ 2 := by
    ring
  have halg2 : C1 / (n : ℝ) ^ ((5 : ℝ) / 2) + C2 / (n : ℝ) ^ ((5 : ℝ) / 2) +
      2 * (C3 / (n : ℝ) ^ ((5 : ℝ) / 2)) = (C1 + C2 + 2 * C3) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    ring
  linarith

/-- Main shifting debiasing MSE reduction theorem: assuming $F$ satisfies
`HasBoundedFourthDeriv`, $\mu$ satisfies `HasFiniteMomentsUpTo8`, $C_K > 0$, and the asymptotic
variance condition
$\frac{\sigma_2^2}{4} + \sigma_3 + \sigma_4 - \frac{\sigma_1}{C_K} > 0$,
there exists $N \ge 1$ such that for all $n \ge N$ and $K \ge C_K n$, the shifting-debiased
estimator has strictly smaller mean squared error than the plug-in estimator. -/
theorem main_shifting_theorem {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hμ : HasFiniteMomentsUpTo8 μ) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : HasBoundedFourthDeriv F) {C_K : ℝ} (hCK : 0 < C_K)
    (hcond : 0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ - sigma1 F μ / C_K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  let α : ℝ := (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ - sigma1 F μ / C_K
  have hα : 0 < α := hcond
  obtain ⟨C, _, hC⟩ := shifting_mse_diff_bound μ hμ hF hCK
  obtain ⟨M, hM⟩ := exists_nat_gt ((C / α) ^ 2)
  refine ⟨max M 1, le_max_right M 1, fun n K hn hCK_le ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right M 1) hn
  have hMn : (C / α) ^ 2 < (n : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_left M 1) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow12_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hCa_lt : C / α < (n : ℝ) ^ ((1 : ℝ) / 2) := by
    by_contra hnot; push Not at hnot
    have hsq := pow_le_pow_left₀ hrpow12_pos.le hnot 2
    rw [rpow_one_half_sq hn_pos.le] at hsq; linarith
  have hC_lt : C < α * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    ((div_lt_iff₀ hα).mp hCa_lt).trans_eq (mul_comm _ _)
  have hrpow52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; norm_num
  have hC_div_lt : C / (n : ℝ) ^ ((5 : ℝ) / 2) < α / (n : ℝ) ^ 2 := by
    rw [hrpow52,
      div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hrpow12_pos) (sq_pos_of_pos hn_pos)]
    have hmul := mul_lt_mul_of_pos_right hC_lt (sq_pos_of_pos hn_pos)
    linarith
  have hdiff := hC n K hn1 hCK_le
  have hneg_α :
      -(sigma2 F μ) ^ 2 / 4 + sigma1 F μ / C_K - sigma3 F μ - sigma4 F μ = -α := by
    dsimp [α]; ring
  rw [hneg_α, neg_div] at hdiff
  linarith

end Papers.arxiv_2208_07996
