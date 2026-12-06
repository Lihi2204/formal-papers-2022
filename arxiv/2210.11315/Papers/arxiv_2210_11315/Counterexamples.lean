module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.DiscreteThreshold
public import Papers.arxiv_2210_11315.SingleSwitch
public import Papers.arxiv_2210_11315.SparingImpossibility

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Quantitative Discrepancy Counterexamples and Non-Vacuity Witnesses

This module proves explicit, compiling counterexamples on the paper's canonical model carriers for
the statement discrepancies identified across `arXiv:2210.11315v2`, together with intended-domain
non-vacuity witnesses for the repaired theorems (`propositionA_repaired`) and parameter checks for
Example 3 (`lines 1006–1009`).

## Main declarations

- `Papers.arxiv_2210_11315.printed_condPi_eq_counterexample`: missing arrival-probability factor
  $q$ in printed `(cond-π)` (`lines 651–652, 681–682`) for $0 < \pi < 1$.
- `Papers.arxiv_2210_11315.proposition1_sufficiency_counterexample`: non-optimal candid-first
  switching policy obeying Proposition 1's pointwise Hamiltonian rule everywhere on $[0, 1]$ while
  being strictly outperformed by a sparing-first policy (`lines 869–885`).
- `Papers.arxiv_2210_11315.theorem2a_printed_condition_counterexample`: parameter regime meeting
  the printed Theorem 2a existence condition $\gamma_0^* > 1$ while violating global domination
  $\gamma_t^* > 1$ on $[0, \theta)$ and optimality (`lines 369–373, 1278–1299`).
- `Papers.arxiv_2210_11315.theorem3_candidFirst_two_switch_counterexample`: explicit interior
  2-switch candid-first policy maximizing `(obj-2)` over all 2-switch candid-first alternating
  policies whose switches are stationary yet violate the unadjusted Theorem 3a/3b equation at
  $\theta_1$ and fail Corollary 5 collapse (`lines 484–550, 2175–2355`).
- `Papers.arxiv_2210_11315.lemma3_proof_step_counterexample`: 2-switch sparing-first policy
  obeying $\gamma_t^* < \gamma_t$ on $[0, \theta_1)$ and $\gamma_{\theta_1} = \gamma_{\theta_1}^*$
  while $\eta(0) < \lambda$ (`lines 1480–1488, 2571–2624`).
- `Papers.arxiv_2210_11315.propositionA_printed_hypothesis_unsatisfiable`,
  `Papers.arxiv_2210_11315.propositionA_repaired_inhabited`: proof that the printed Proposition A
  hypothesis at $\bar\theta = T_{\kappa, \lambda}^{-1}(1)$ is unsatisfiable (`lines 1565–1576,
  2626–2674`) together with a concrete witness for `propositionA_repaired`.
- `Papers.arxiv_2210_11315.example3_sigma2_mismatch`: mismatch between the printed $\sigma = 2$
  (`line 1009`) and the Example 3 switching parameters `0.175`, `0.594`, `λ = 3.2`.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 3.1 (`lines 651–652, 681–682`): `printed_condPi_eq_counterexample`.
- Section 3.4 Proposition 1 (`lines 869–885`): `proposition1_sufficiency_counterexample`.
- Section 2 & Section 5 Theorem 2a (`lines 369–373, 1278–1299`):
  `theorem2a_printed_condition_counterexample`.
- Section 2 & Appendix B Theorem 3a/3b & Corollary 5 (`lines 484–550, 2175–2355`):
  `theorem3_candidFirst_two_switch_counterexample`.
- Section 4.3 Example 3 (`lines 1006–1009`): `example3_sigma2_mismatch`.
- Section 6 & Appendix B Lemma 3 (`lines 1480–1488, 2571–2624`): `lemma3_proof_step_counterexample`.
- Section 6 & Appendix B Proposition A (`lines 1565–1576, 2626–2674`):
  `propositionA_printed_hypothesis_unsatisfiable`, `propositionA_repaired_inhabited`.

## Formalization Notes

Each theorem in this module exhibits and proves an explicit discrepancy in `arXiv:2210.11315v2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Private analytic and numerical bounds -/

private lemma sqrt_two_pi_gt : (5 : ℝ) / 2 < √(2 * π) :=
  (Real.lt_sqrt (by positivity)).2 (by linarith [Real.pi_gt_d4])

private lemma sqrt_two_pi_lt : √(2 * π) < (251 : ℝ) / 100 := by
  have hpi : 2 * π < (251 / 100 : ℝ) ^ 2 := by linarith [Real.pi_lt_d4]
  exact (Real.sqrt_lt' (by norm_num)).2 hpi

private lemma exp_one_lt_272 : Real.exp 1 < (272 : ℝ) / 100 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_one_gt_2718 : (2718 : ℝ) / 1000 < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_two_gt_729 : (729 : ℝ) / 100 < Real.exp 2 := by
  have h1 := exp_one_gt_2718
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private lemma exp_neg_two_lt_one_seventh : Real.exp (-2) < 1 / 7 := by
  rw [Real.exp_neg]
  exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)).2 (by linarith [exp_two_gt_729])

private lemma exp_neg_two_gt_10_div_74 : (10 : ℝ) / 74 < Real.exp (-2) := by
  have h2 : Real.exp 2 < (74 : ℝ) / 10 := by
    have h1 := exp_one_lt_272
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos 2)]
  nlinarith

private lemma exp_half_lt_33_div_20 : Real.exp (1 / 2) < (33 : ℝ) / 20 := by
  have hsq : Real.exp (1 / 2) ^ 2 < ((33 : ℝ) / 20) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2)]

private lemma exp_quarter_lt_129_div_100 : Real.exp (1 / 4) < (129 : ℝ) / 100 := by
  have h4 : Real.exp (1 / 4) ^ 4 < ((129 : ℝ) / 100) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
  by_contra h
  push Not at h
  have hle := pow_le_pow_left₀ (by norm_num) h 4
  linarith

private lemma quadratic_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let k : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
  have hk_mono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [k]; fun_prop)
      (fun u _ ↦ by dsimp [k]; fun_prop) fun u _ ↦ by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u :=
          (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv (by ring)
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + u) u :=
          (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add hp).congr_deriv
            (by ring)
        rw [((Real.hasDerivAt_exp u).fun_sub h1).deriv]; linarith [Real.add_one_le_exp u]
  have hk0 : 0 ≤ k x := by simpa [k] using hk_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [k] at hk0; linarith

private lemma exp_25_div_18_gt_39_div_10 : (39 : ℝ) / 10 < Real.exp (25 / 18) := by
  have h1 := exp_one_gt_2718
  have h7 : (1 + (7 / 18 : ℝ) + (7 / 18 : ℝ) ^ 2 / 2) ≤ Real.exp (7 / 18) :=
    quadratic_le_exp_of_nonneg (by norm_num)
  rw [show (25 / 18 : ℝ) = 1 + 7 / 18 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (7 / 18)]

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

private lemma discountH_4_0_gt : (94 : ℝ) / 100 < discountH 4 0 := by
  rw [discountH_eq_one_sub_two_gaussianQ, show (4 : ℝ) * (1 - 0) / 2 = 2 by norm_num]
  have hq := gaussianQ_lt_mitrinovic (x := 2) zero_lt_two
  rw [gaussianPDFReal_zero_one_eq] at hq
  have hden : (4 : ℝ) < 2 + √(2 ^ 2 + 8 / π) := by
    have hs : (2 : ℝ) < √(2 ^ 2 + 8 / π) :=
      (Real.lt_sqrt (by positivity)).2
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos])
    linarith
  have hnum : 2 * ((√(2 * π))⁻¹ * Real.exp (-(2 : ℝ) ^ 2 / 2)) < 2 * ((2 / 5) * (1 / 7)) := by
    have hinv : (√(2 * π))⁻¹ < 2 / 5 := by
      rw [inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
      linarith [sqrt_two_pi_gt]
    have he : Real.exp (-(2 : ℝ) ^ 2 / 2) < 1 / 7 := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num]
      exact exp_neg_two_lt_one_seventh
    exact mul_lt_mul_of_pos_left (mul_lt_mul'' hinv he (by positivity) (by positivity)) zero_lt_two
  have hq_lt : gaussianQ 2 < 2 * ((2 / 5 : ℝ) * (1 / 7)) / 4 := by
    have h1 := hq.trans (div_lt_div_of_pos_right hnum (by positivity))
    exact h1.trans (div_lt_div_of_pos_left (by norm_num) (by norm_num) hden)
  linarith

private lemma discountH_4_sixth_gt : (85 : ℝ) / 100 < discountH 4 (1 / 6) := by
  rw [discountH_eq_one_sub_two_gaussianQ, show (4 : ℝ) * (1 - 1 / 6) / 2 = 5 / 3 by norm_num]
  have hq := gaussianQ_lt_mitrinovic (x := 5 / 3) (by norm_num)
  rw [gaussianPDFReal_zero_one_eq] at hq
  have hden : (10 : ℝ) / 3 < 5 / 3 + √((5 / 3) ^ 2 + 8 / π) := by
    have hs : (5 : ℝ) / 3 < √((5 / 3) ^ 2 + 8 / π) :=
      (Real.lt_sqrt (by positivity)).2
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) Real.pi_pos])
    linarith
  have hnum : 2 * ((√(2 * π))⁻¹ * Real.exp (-(5 / 3 : ℝ) ^ 2 / 2)) <
      2 * ((2 / 5) * (10 / 39)) := by
    have hinv : (√(2 * π))⁻¹ < 2 / 5 := by
      rw [inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))]
      linarith [sqrt_two_pi_gt]
    have he : Real.exp (-(5 / 3 : ℝ) ^ 2 / 2) < 10 / 39 := by
      rw [show -(5 / 3 : ℝ) ^ 2 / 2 = -(25 / 18) by norm_num, Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).2 (by linarith [exp_25_div_18_gt_39_div_10])
    exact mul_lt_mul_of_pos_left (mul_lt_mul'' hinv he (by positivity) (by positivity)) zero_lt_two
  have hq_lt : gaussianQ (5 / 3) < 2 * ((2 / 5 : ℝ) * (10 / 39)) / (10 / 3) := by
    have h1 := hq.trans (div_lt_div_of_pos_right hnum (by positivity))
    exact h1.trans (div_lt_div_of_pos_left (by norm_num) (by positivity) hden)
  linarith

private lemma discountH_4_half_lt : discountH 4 (1 / 2) < 71 / 100 := by
  rw [discountH_eq_one_sub_two_gaussianQ, show (4 : ℝ) * (1 - 1 / 2) / 2 = 1 by norm_num]
  have hq := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 1
  rw [gaussianPDFReal_zero_one_eq] at hq
  have hden : √((1 : ℝ) ^ 2 + 4) + 1 < 13 / 4 := by
    have hs : √((1 : ℝ) ^ 2 + 4) < 9 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hnum : 2 * ((100 / 251 : ℝ) * (20 / 33)) <
      2 * ((√(2 * π))⁻¹ * Real.exp (-(1 : ℝ) ^ 2 / 2)) := by
    have hinv : (100 / 251 : ℝ) < (√(2 * π))⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      linarith [sqrt_two_pi_lt]
    have he : (20 / 33 : ℝ) < Real.exp (-(1 : ℝ) ^ 2 / 2) := by
      rw [show -(1 : ℝ) ^ 2 / 2 = -(1 / 2) by norm_num, Real.exp_neg, inv_eq_one_div,
        lt_div_iff₀ (Real.exp_pos _)]
      linarith [exp_half_lt_33_div_20]
    exact mul_lt_mul_of_pos_left (mul_lt_mul'' hinv he (by positivity) (by positivity)) zero_lt_two
  have hq_gt : 2 * ((100 / 251 : ℝ) * (20 / 33)) / (13 / 4) < gaussianQ 1 := by
    have h1 := (div_lt_div_of_pos_right hnum (by positivity)).trans hq
    exact (div_lt_div_of_pos_left (by norm_num) (by positivity) hden).trans h1
  linarith

private lemma discountH_2_half_gt : (34 : ℝ) / 100 < discountH 2 (1 / 2) := by
  rw [discountH_def, show (2 : ℝ) * (1 - 1 / 2) / 2 = 1 / 2 by norm_num]
  have h := mul_gaussianPDFReal_le_stdNormCDF_sub (a := 0) (b := 1 / 2) le_rfl (by norm_num)
  rw [stdNormCDF_zero, gaussianPDFReal_zero_one_eq] at h
  have hinv : (100 : ℝ) / 251 < (√(2 * π))⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
    linarith [sqrt_two_pi_lt]
  have he : (7 : ℝ) / 8 ≤ Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) := by
    have h1 := Real.add_one_le_exp (-(1 / 8 : ℝ))
    rw [show -(1 / 2 : ℝ) ^ 2 / 2 = -(1 / 8) by norm_num]
    linarith
  have hprod : (100 / 251 : ℝ) * (7 / 8) < (√(2 * π))⁻¹ * Real.exp (-(1 / 2 : ℝ) ^ 2 / 2) := by
    nlinarith
  linarith

private lemma etaRatio_4_0_lt_half : etaRatio 4 0 < 1 / 2 := by
  rw [etaRatio_def, discountHDeriv_def]
  have hpi := sqrt_two_pi_gt
  have hex : Real.exp (-((4 : ℝ) ^ 2 * (1 - 0) ^ 2 / 8)) < 1 / 7 := by
    rw [show -((4 : ℝ) ^ 2 * (1 - 0) ^ 2 / 8) = -2 by norm_num]
    exact exp_neg_two_lt_one_seventh
  have hnum : (4 : ℝ) / √(2 * π) * Real.exp (-((4 : ℝ) ^ 2 * (1 - 0) ^ 2 / 8)) <
      (8 / 5) * (1 / 7) := by
    have h4 : (4 : ℝ) / √(2 * π) < 8 / 5 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    exact mul_lt_mul'' h4 hex (by positivity) (by positivity)
  have hden : ((94 : ℝ) / 100) ^ 2 < (discountH 4 0) ^ 2 := by
    nlinarith [discountH_4_0_gt]
  rw [neg_mul, neg_neg]
  have h1 : (4 : ℝ) / √(2 * π) * Real.exp (-((4 : ℝ) ^ 2 * (1 - 0) ^ 2 / 8)) / (discountH 4 0) ^ 2 <
      ((8 / 5) * (1 / 7)) / ((94 / 100) ^ 2) :=
    (div_lt_div_of_pos_right hnum (by positivity)).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity) hden)
  linarith

private lemma etaRatio_4_sixth_lt : etaRatio 4 (1 / 6) < 4 / 5 := by
  rw [etaRatio_def, discountHDeriv_def]
  have hpi := sqrt_two_pi_gt
  have hex : Real.exp (-((4 : ℝ) ^ 2 * (1 - 1 / 6) ^ 2 / 8)) < 10 / 39 := by
    rw [show -((4 : ℝ) ^ 2 * (1 - 1 / 6) ^ 2 / 8) = -(25 / 18) by norm_num, Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).2 (by linarith [exp_25_div_18_gt_39_div_10])
  have hnum : (4 : ℝ) / √(2 * π) * Real.exp (-((4 : ℝ) ^ 2 * (1 - 1 / 6) ^ 2 / 8)) <
      (8 / 5) * (10 / 39) := by
    have h4 : (4 : ℝ) / √(2 * π) < 8 / 5 := (div_lt_iff₀ (by linarith)).2 (by linarith)
    exact mul_lt_mul'' h4 hex (by positivity) (by positivity)
  have hden : ((85 : ℝ) / 100) ^ 2 < (discountH 4 (1 / 6)) ^ 2 := by
    nlinarith [discountH_4_sixth_gt]
  rw [neg_mul, neg_neg]
  have h1 : (4 : ℝ) / √(2 * π) * Real.exp (-((4 : ℝ) ^ 2 * (1 - 1 / 6) ^ 2 / 8)) /
      (discountH 4 (1 / 6)) ^ 2 < ((8 / 5) * (10 / 39)) / ((85 / 100) ^ 2) :=
    (div_lt_div_of_pos_right hnum (by positivity)).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity) hden)
  linarith

private lemma discountG_4_one_lt : discountG 4 1 < 5 / 8 := by
  rw [discountG_one_eq_closedForm (by norm_num)]
  have hcdf : stdNormCDF (4 / 2) = 1 - gaussianQ 2 := by
    rw [stdNormCDF_def, gaussianQ_eq_one_sub_cdf, show (4 : ℝ) / 2 = 2 by norm_num]; ring
  have hq : (4 : ℝ) * (100 / 251) * (10 / 74) / 5 < 2 * gaussianQ 2 := by
    have h2 := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 2
    rw [gaussianPDFReal_zero_one_eq] at h2
    have hden : √((2 : ℝ) ^ 2 + 4) + 2 < 5 := by
      have hs : √((2 : ℝ) ^ 2 + 4) < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
      linarith
    have hinv : (100 : ℝ) / 251 < (√(2 * π))⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
      linarith [sqrt_two_pi_lt]
    have he : (10 : ℝ) / 74 < Real.exp (-(2 : ℝ) ^ 2 / 2) := by
      rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num]
      exact exp_neg_two_gt_10_div_74
    have hnum : 2 * ((100 / 251 : ℝ) * (10 / 74)) <
        2 * ((√(2 * π))⁻¹ * Real.exp (-(2 : ℝ) ^ 2 / 2)) := by
      nlinarith
    have h1 := (div_lt_div_of_pos_left (by positivity) (by positivity) hden).trans
      ((div_lt_div_of_pos_right hnum (by positivity)).trans h2)
    linarith
  have hterm : (Real.exp (-(4 / 2 : ℝ) ^ 2 / 2) - 1) / (4 / 2 * √(2 * π)) <
      -(6 / 7) / (2 * (251 / 100)) := by
    rw [show -(4 / 2 : ℝ) ^ 2 / 2 = -2 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num]
    have hnum : Real.exp (-2) - 1 < -(6 / 7 : ℝ) := by linarith [exp_neg_two_lt_one_seventh]
    have h1 : (Real.exp (-2) - 1) / (2 * √(2 * π)) < -((6 / 7) / (2 * √(2 * π))) := by
      rw [← neg_div]; exact div_lt_div_of_pos_right hnum (by positivity)
    have h2 : (6 : ℝ) / 7 / (2 * (251 / 100)) < (6 / 7) / (2 * √(2 * π)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith [sqrt_two_pi_lt])
    have h3 : -(6 / 7 : ℝ) / (2 * (251 / 100)) = -((6 / 7) / (2 * (251 / 100))) := neg_div _ _
    linarith
  rw [hcdf]; linarith

/-! ### 1. Printed `(cond-π)` denominator missing arrival probability $q$ (`lines 651–682`) -/

/-- Counterexample for $0 < \pi < 1$ (`\pi = 1/2`) showing that printed `(cond-π)`
(`lines 651–652, 681–682`) with denominator `p + \pi Q_t(\gamma_s)` (omitting `q`) disagrees
with `(indif)` and `(put)` when $q = 1/2, \pi = 1/2, \gamma_t = 2$, and
$\mu = \frac{1}{2}(\delta_1 + \delta_3)$: $\mu$ is a probability measure, the true threshold solving
`nonDisclosureVal μ (1/2) (1/2) 2 γs = γs` is $\gamma_s = 9/5$, whereas the printed `(cond-π)`
RHS evaluates to $3/2 \ne 9/5$. -/
theorem printed_condPi_eq_counterexample :
    ∀ μ : Measure ℝ, μ = (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac 3 →
      IsProbabilityMeasure μ ∧
        nonDisclosureVal μ (1 / 2) (1 / 2) 2 (9 / 5) = 9 / 5 ∧
        ((1 - (1 / 2 : ℝ)) * 2 + (1 / 2) * (1 / 2) * ∫ x in Icc (0 : ℝ) (9 / 5), x ∂μ) /
          ((1 - (1 / 2 : ℝ)) + (1 / 2) * μ.real (Icc (0 : ℝ) (9 / 5))) ≠ 9 / 5 := by
  rintro μ rfl
  have hprob : IsProbabilityMeasure
      ((2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) + (2⁻¹ : ENNReal) • Measure.dirac 3) := by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) (9 / 5) := by norm_num
  have h3not : (3 : ℝ) ∉ Icc (0 : ℝ) (9 / 5) := by norm_num
  have hint : ∫ x in Icc (0 : ℝ) (9 / 5), x
      ∂((2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac 3) = 1 / 2 := by
    have hi1 : IntegrableOn (fun x : ℝ ↦ x) (Icc (0 : ℝ) (9 / 5))
        ((2⁻¹ : ENNReal) • Measure.dirac 1) :=
      ((integrable_dirac (a := (1 : ℝ)) (f := fun x : ℝ ↦ x)
        (by norm_num)).smul_measure (by simp)).restrict
    have hi2 : IntegrableOn (fun x : ℝ ↦ x) (Icc (0 : ℝ) (9 / 5))
        ((2⁻¹ : ENNReal) • Measure.dirac 3) :=
      ((integrable_dirac (a := (3 : ℝ)) (f := fun x : ℝ ↦ x)
        (by norm_num)).smul_measure (by simp)).restrict
    rw [Measure.restrict_add, integral_add_measure hi1 hi2, Measure.restrict_smul,
      integral_smul_measure, setIntegral_dirac (fun x : ℝ ↦ x) 1 (Icc (0 : ℝ) (9 / 5)),
      Measure.restrict_smul, integral_smul_measure,
      setIntegral_dirac (fun x : ℝ ↦ x) 3 (Icc (0 : ℝ) (9 / 5))]
    simp only [smul_eq_mul, h1mem, ↓reduceIte, h3not]
    norm_num
  have hm : ((2⁻¹ : ENNReal) • Measure.dirac (1 : ℝ) +
      (2⁻¹ : ENNReal) • Measure.dirac 3).real (Icc (0 : ℝ) (9 / 5)) = 1 / 2 := by
    rw [measureReal_def, FunLike.coe_add, Pi.add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc,
      Measure.dirac_apply' _ measurableSet_Icc, indicator_of_mem h1mem, indicator_of_notMem h3not]
    norm_num
  rw [nonDisclosureVal_def, hm, hint]
  exact ⟨hprob, by norm_num, by norm_num⟩

/-! ### 2. Non-sufficiency of Proposition 1 (`lines 869–885`) -/

private lemma strictConvexOn_exp_neg_mul_discountG {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) :
    StrictConvexOn ℝ (Icc 0 1) (fun t ↦ Real.exp (-lam * discountG σ t)) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-lam * discountG σ t)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))
  have hf_deriv : ∀ t, HasDerivAt f (-lam * discountH σ t * Real.exp (-lam * discountG σ t)) t :=
    fun t ↦ (((hasDerivAt_discountG σ t).const_mul (-lam)).exp).congr_deriv (by ring)
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hf_cont.continuousOn ?_
  rw [interior_Icc]
  intro a ha b hb hab
  rw [(hf_deriv a).deriv, (hf_deriv b).deriv]
  have hHa : 0 < discountH σ a := discountH_pos hσ ha.2
  have hHb : 0 < discountH σ b := discountH_pos hσ hb.2
  have hH_lt : discountH σ b < discountH σ a := strictAnti_discountH hσ hab
  have hE_lt : Real.exp (-lam * discountG σ b) < Real.exp (-lam * discountG σ a) :=
    Real.exp_lt_exp.2 (by
      nlinarith [strictMonoOn_discountG_Iic hσ ha.2.le hb.2.le hab])
  have hprod : discountH σ b * Real.exp (-lam * discountG σ b) <
      discountH σ a * Real.exp (-lam * discountG σ a) :=
    mul_lt_mul'' hH_lt hE_lt hHb.le (Real.exp_pos _).le
  nlinarith

/-- **Counterexample to global sufficiency of Proposition 1** (`lines 869–885`):
for $\sigma = 4, \lambda = 4/5, \alpha = 1, \beta = 10$ ($\kappa = 9/10$), there exists
$\theta_{\mathrm{cf}} \in (0, 1/6)$ such that `candidFirstPolicy θ_cf` satisfies Proposition 1's
pointwise switching rule at **every** $t \in [0, 1]$ (with $\gamma_t < \gamma_t^*$ on
$[0, \theta_{\mathrm{cf}})$ and $\gamma_t = \gamma_t^*$ on $[\theta_{\mathrm{cf}}, 1]$), yet
`sparingFirstPolicy (7 / 10)` strictly outperforms `candidFirstPolicy θ_cf` under both `(obj-2)`
and `(obj-1)`. -/
theorem proposition1_sufficiency_counterexample :
    let σ : ℝ := 4; let lam : ℝ := 4 / 5; let α : ℝ := 1; let β : ℝ := 10; let κ : ℝ := 9 / 10
    ∃ θ_cf ∈ Ioo (0 : ℝ) (1 / 6),
      let pi := candidFirstPolicy θ_cf
      IsAdmissibleControl pi ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (pi t = 1 → switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤
          controlState σ lam pi t) ∧
        (pi t = 0 → controlState σ lam pi t <
          switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t)) ∧
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi <
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy (7 / 10)) ∧
      objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam pi <
        objective1 (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy (7 / 10)) := by
  intro σ lam α β κ
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hα : (0 : ℝ) < α := by norm_num [α]
  have hαβ : α < β := by norm_num [α, β]
  have hκ : κ = 1 - α / β := by norm_num [κ, α, β]
  have hlog : Real.log ((10 : ℝ) / 9) < 11 / 100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [quadratic_le_exp_of_nonneg (x := (11 : ℝ) / 100) (by norm_num)]
  have hg_trap : (1 / 6 - 0) / 2 * (discountH 4 0 + discountH 4 (1 / 6)) < discountG 4 (1 / 6) := by
    simpa [discountG_zero] using trapezoid_lt_discountG_sub (σ := 4) hσ
      (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1)
  have hg_16_gt : (5 / 4 : ℝ) * Real.log (10 / 9) < discountG 4 (1 / 6) := by
    linarith [discountH_4_0_gt, discountH_4_sixth_gt]
  have hexp_16_lt : Real.exp (-lam * discountG σ (1 / 6)) < κ := by
    rw [show κ = Real.exp (Real.log (9 / 10 : ℝ)) by rw [Real.exp_log (by norm_num)],
      Real.exp_lt_exp]
    have hlog9 : Real.log ((9 : ℝ) / 10) = -Real.log (10 / 9) := by
      rw [← Real.log_inv]; norm_num
    dsimp [σ, lam, κ] at *; rw [hlog9]; linarith
  have hexp_cont : Continuous (fun t ↦ Real.exp (-lam * discountG σ t)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))
  obtain ⟨θ_cf, hθ_cf_Icc, hθ_cf_eq⟩ := intermediate_value_Icc' (a := 0) (b := 1 / 6)
    (by norm_num) hexp_cont.continuousOn
    ⟨hexp_16_lt.le, by norm_num [discountG_zero, κ]⟩
  have hθ_pos : 0 < θ_cf := lt_of_le_of_ne hθ_cf_Icc.1 fun h0 ↦ by
    rw [← h0] at hθ_cf_eq
    dsimp [κ] at hθ_cf_eq
    rw [discountG_zero, mul_zero, Real.exp_zero] at hθ_cf_eq
    norm_num at hθ_cf_eq
  have hθ_lt : θ_cf < 1 / 6 := lt_of_le_of_ne hθ_cf_Icc.2 fun h16 ↦ by
    rw [h16] at hθ_cf_eq; linarith
  have hθ_01 : θ_cf ∈ Ioo (0 : ℝ) 1 := ⟨hθ_pos, by linarith⟩
  have heta : etaRatio σ θ_cf ≤ lam :=
    ((strictMonoOn_etaRatio_Iio hσ hθ_01.2 (by norm_num : (1 / 6 : ℝ) < 1) hθ_lt).trans
      etaRatio_4_sixth_lt).le
  have hsw_lt := ((theorem2a_switchingCurve_iff hσ hlam hα hαβ hκ hθ_01 hθ_cf_eq).1).2 heta
  have hcoal := lemma2a_coalescence (Ioo_subset_Icc_self hθ_01) (by norm_num [β]) hκ hθ_cf_eq
  refine ⟨θ_cf, ⟨hθ_pos, hθ_lt⟩, isAdmissibleControl_candidFirstPolicy θ_cf, ?_, ?_⟩
  · intro t ht
    constructor
    · intro hpi1
      have hge : θ_cf ≤ t := by
        by_contra hlt; push Not at hlt
        rw [candidFirstPolicy_of_lt hlt] at hpi1; norm_num at hpi1
      rw [hcoal t ⟨hge, ht.2⟩]
    · intro hpi0
      have hlt : t < θ_cf := by
        by_contra hge; push Not at hge
        rw [candidFirstPolicy_of_le hge] at hpi0; norm_num at hpi0
      rw [(candidFirstPolicy_controlState (Ioo_subset_Icc_self hθ_01)).1 t ⟨ht.1, hlt.le⟩]
      exact hsw_lt t ⟨ht.1, hlt⟩
  · have hcf_ub : objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ_cf) < 1 / 12 := by
      rw [candidFirst_objective2_eq β κ σ lam (Ioo_subset_Icc_self hθ_01)]
      have hconv := (strictConvexOn_exp_neg_mul_discountG hσ hlam).convexOn
      have hint_le : ∫ t in (0 : ℝ)..θ_cf, Real.exp (-lam * discountG σ t) ≤
          ∫ t in (0 : ℝ)..θ_cf, (1 - t / θ_cf) + (t / θ_cf) * κ := by
        refine intervalIntegral.integral_mono_on hθ_pos.le
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_discountG σ))).intervalIntegrable 0 θ_cf)
          ((by fun_prop : Continuous fun t ↦ (1 - t / θ_cf) + (t / θ_cf) * κ).intervalIntegrable
            0 θ_cf)
          fun t ht ↦ ?_
        have hcomb := hconv.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
          (Ioo_subset_Icc_self hθ_01)
          (sub_nonneg.2 ((div_le_one hθ_pos).2 ht.2)) (div_nonneg ht.1 hθ_pos.le) (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, discountG_zero, Real.exp_zero, mul_one,
          hθ_cf_eq] at hcomb
        rwa [div_mul_cancel₀ _ hθ_pos.ne'] at hcomb
      have hint_lin : ∫ t in (0 : ℝ)..θ_cf, (1 - t / θ_cf) + (t / θ_cf) * κ =
          (1 + κ) / 2 * θ_cf := by
        have hprim : ∀ u ∈ uIcc 0 θ_cf,
            HasDerivAt (fun x ↦ x + (κ - 1) / θ_cf * x ^ 2 / 2)
              ((1 - u / θ_cf) + (u / θ_cf) * κ) u := fun u _ ↦ by
          have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by
            simpa using (hasDerivAt_id' u).fun_pow 2
          exact ((hasDerivAt_id' u).fun_add
            ((hp.const_mul ((κ - 1) / θ_cf)).div_const 2)).congr_deriv
            (by field_simp [hθ_pos.ne']; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((by fun_prop : Continuous fun t ↦ (1 - t / θ_cf) + (t / θ_cf) * κ).intervalIntegrable
            0 θ_cf)]
        field_simp [hθ_pos.ne']; ring
      have h1 : objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ_cf) ≤
          β * ((1 - κ) / 2 * θ_cf) := by
        rw [candidFirst_objective2_eq β κ σ lam (Ioo_subset_Icc_self hθ_01)]
        linarith
      dsimp [β, κ] at h1 ⊢; linarith
    have hsf_lb : (1 : ℝ) / 10 <
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy (7 / 10)) := by
      rw [sparingFirst_objective2_eq β κ σ lam (by norm_num)]
      have hfac : (∫ t in (7 / 10 : ℝ)..1, Real.exp (-lam * discountG σ t)) -
            κ * Real.exp (-lam * discountG σ (7 / 10)) * (1 - 7 / 10) =
          Real.exp (-lam * discountG σ (7 / 10)) *
            ∫ t in (7 / 10 : ℝ)..1,
              (Real.exp (-lam * (discountG σ t - discountG σ (7 / 10))) - κ) := by
        have hcont_sub :
            Continuous fun t ↦ Real.exp (-lam * (discountG σ t - discountG σ (7 / 10))) :=
          Real.continuous_exp.comp
            (continuous_const.mul ((continuous_discountG σ).sub continuous_const))
        have heq : (∫ t in (7 / 10 : ℝ)..1, Real.exp (-lam * discountG σ t)) =
            Real.exp (-lam * discountG σ (7 / 10)) *
              ∫ t in (7 / 10 : ℝ)..1, Real.exp (-lam * (discountG σ t - discountG σ (7 / 10))) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [← Real.exp_add]; congr 1; ring
        rw [heq, intervalIntegral.integral_sub (hcont_sub.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hint_lb : (∫ t in (7 / 10 : ℝ)..1,
            ((1 - κ) - lam * (σ / (2 * √(2 * π)) * ((1 - 7 / 10) ^ 2 - (1 - t) ^ 2)))) ≤
          ∫ t in (7 / 10 : ℝ)..1,
            (Real.exp (-lam * (discountG σ t - discountG σ (7 / 10))) - κ) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous fun t : ℝ ↦
              (1 - κ) - lam * (σ / (2 * √(2 * π)) *
                ((1 - 7 / 10) ^ 2 - (1 - t) ^ 2))).intervalIntegrable
            (7 / 10) 1)
          (((Real.continuous_exp.comp (continuous_const.mul
            ((continuous_discountG σ).sub continuous_const))).sub
            continuous_const).intervalIntegrable (7 / 10) 1)
          fun t ht ↦ ?_
        have hg_ub : discountG σ t - discountG σ (7 / 10) ≤
            σ / (2 * √(2 * π)) * ((1 - 7 / 10) ^ 2 - (1 - t) ^ 2) := by
          rw [discountG_def, discountG_def, intervalIntegral.integral_interval_sub_left
            ((continuous_discountH σ).intervalIntegrable 0 t)
            ((continuous_discountH σ).intervalIntegrable 0 (7 / 10))]
          have hm : (∫ u in (7 / 10 : ℝ)..t, discountH σ u) ≤
              ∫ u in (7 / 10 : ℝ)..t, σ / √(2 * π) * (1 - u) :=
            intervalIntegral.integral_mono_on ht.1
              ((continuous_discountH σ).intervalIntegrable (7 / 10) t)
              ((by fun_prop : Continuous fun u ↦ σ / √(2 * π) * (1 - u)).intervalIntegrable
                (7 / 10) t)
              fun u hu ↦ discountH_le_linear hσ.le (hu.2.trans ht.2)
          have hprim : ∀ u ∈ uIcc (7 / 10) t,
              HasDerivAt (fun x ↦ -(σ / (2 * √(2 * π)) * (1 - x) ^ 2))
                (σ / √(2 * π) * (1 - u)) u := fun u _ ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
              simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
            exact ((h1.fun_pow 2).const_mul (σ / (2 * √(2 * π)))).neg.congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
            ((by fun_prop : Continuous fun u ↦ σ / √(2 * π) * (1 - u)).intervalIntegrable
              (7 / 10) t)] at hm
          linarith
        have hex := Real.add_one_le_exp (-lam * (discountG σ t - discountG σ (7 / 10)))
        nlinarith
      have hquad : ∫ t in (7 / 10 : ℝ)..1,
            ((1 - κ) - lam * (σ / (2 * √(2 * π)) * ((1 - 7 / 10) ^ 2 - (1 - t) ^ 2))) =
          (1 - κ) * (3 / 10) - lam * (σ / (3 * √(2 * π))) * (3 / 10) ^ 3 := by
        have hprim : ∀ u ∈ uIcc (7 / 10) 1,
            HasDerivAt (fun x ↦ (1 - κ) * x -
                lam * (σ / (2 * √(2 * π)) * ((1 - 7 / 10) ^ 2 * x + (1 - x) ^ 3 / 3)))
              ((1 - κ) - lam * (σ / (2 * √(2 * π)) * ((1 - 7 / 10) ^ 2 - (1 - u) ^ 2))) u :=
          fun u _ ↦ by
            have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) u := by
              simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
            have hp3 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 3) (3 * (1 - u) ^ 2 * (-1)) u := by
              simpa [Nat.cast_ofNat] using h1.fun_pow 3
            exact (((hasDerivAt_id' u).const_mul (1 - κ)).fun_sub
              ((((((hasDerivAt_id' u).const_mul ((1 - 7 / 10 : ℝ) ^ 2)).fun_add
                (hp3.div_const 3)).const_mul (σ / (2 * √(2 * π)))).const_mul lam))).congr_deriv
              (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((by fun_prop : Continuous fun t : ℝ ↦
              (1 - κ) - lam * (σ / (2 * √(2 * π)) *
                ((1 - 7 / 10) ^ 2 - (1 - t) ^ 2))).intervalIntegrable
            (7 / 10) 1)]
        ring
      have hinner : (1848 : ℝ) / 100000 <
          (1 - κ) * (3 / 10) - lam * (σ / (3 * √(2 * π))) * (3 / 10) ^ 3 := by
        have hpi : (4 : ℝ) / (3 * √(2 * π)) < 8 / 15 := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith [sqrt_two_pi_gt]
        dsimp [κ, lam, σ]
        nlinarith
      have hexp_56 : (94 : ℝ) / 165 < Real.exp (-lam * discountG σ (7 / 10)) := by
        have hg_lt : lam * discountG σ (7 / 10) < 56 / 100 := by
          have := discountG_lt_self σ (t := 7 / 10) (by norm_num)
          dsimp [lam]; linarith
        have hexp_12 : (20 : ℝ) / 33 < Real.exp (-(1 / 2)) := by
          rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
          linarith [exp_half_lt_33_div_20]
        have hexp_06 : (47 : ℝ) / 50 ≤ Real.exp (-(6 / 100)) := by
          have h1 := Real.add_one_le_exp (-(6 / 100 : ℝ))
          linarith
        have he56 : Real.exp (-(56 / 100)) < Real.exp (-lam * discountG σ (7 / 10)) :=
          Real.exp_lt_exp.2 (by linarith)
        rw [show -(56 / 100 : ℝ) = -(1 / 2) + -(6 / 100) by norm_num, Real.exp_add] at he56
        nlinarith
      rw [hfac]
      have hmul : (94 / 165 : ℝ) * (1848 / 100000) <
          Real.exp (-lam * discountG σ (7 / 10)) *
            ∫ t in (7 / 10 : ℝ)..1,
              (Real.exp (-lam * (discountG σ t - discountG σ (7 / 10))) - κ) :=
        mul_lt_mul'' hexp_56 (hinner.trans_le (hquad ▸ hint_lb)) (by positivity) (by positivity)
      dsimp [β]
      linarith
    have hlt2 : objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ_cf) <
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy (7 / 10)) :=
      (hcf_ub.trans (by norm_num)).trans hsf_lb
    refine ⟨hlt2, ?_⟩
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ β) t ≠ 0 := fun _ _ ↦ by norm_num [β]
    have hk : ∀ t ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ κ) t = 1 - (fun _ : ℝ ↦ α) t / β :=
      fun _ _ ↦ hκ
    rwa [objective1_eq_objective2 σ lam (candidFirstPolicy θ_cf) hb hk,
      objective1_eq_objective2 σ lam (sparingFirstPolicy (7 / 10)) hb hk]

/-! ### 3. Non-sufficiency of Theorem 2a's printed condition (`lines 369–373, 1278–1299`) -/

/-- **Counterexample to Theorem 2a's printed existence condition** (`lines 369–373, 1278–1299`):
for $\sigma = 2, \theta = 19/20, \lambda = 120, \beta = 1$, and $\kappa = e^{-120 g(19/20)}$,
the printed inequality $g(\theta)/(\theta h(0)) > \log(\kappa^{-1})/(\kappa^{-1} - 1)$
(equivalently $\gamma_0^* > 1$) holds, yet $\lambda < \eta(\theta)$ (so $\eta(\theta) \le \lambda$
and $\gamma_t^* > 1$ on $[0, \theta)$ fail) and `candidFirstPolicy θ` is not optimal for
`objective2`. -/
theorem theorem2a_printed_condition_counterexample :
    let σ : ℝ := 2; let θ : ℝ := 19 / 20; let lam : ℝ := 120; let β : ℝ := 1
    let κ : ℝ := Real.exp (-lam * discountG σ θ); let α : ℝ := 1 - κ
    0 < α ∧ α < β ∧ κ ∈ Ioo (0 : ℝ) 1 ∧ κ = 1 - α / β ∧
      Real.exp (-lam * discountG σ θ) = κ ∧
      -Real.log κ / (κ⁻¹ - 1) < discountG σ θ / (θ * discountH σ 0) ∧
      1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) 0 ∧
      lam < etaRatio σ θ ∧
      ¬ (∀ t ∈ Ico (0 : ℝ) θ,
          1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t) ∧
      ¬ (∀ w, IsAdmissibleControl w →
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam w ≤
            objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ)) := by
  intro σ θ lam β κ α
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hgθ : 0 < discountG σ θ := discountG_pos hσ (by norm_num [θ]) (by norm_num [θ])
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hα : 0 < α := sub_pos.2 hκ1
  have hαβ : α < β := by dsimp [α, β]; linarith
  have hκ_eq : κ = 1 - α / β := by dsimp [α, β]; ring
  have hg_12 : (17 : ℝ) / 100 < discountG 2 (1 / 2) := by
    have h1 := mul_discountH_le_discountG_sub (σ := 2) hσ (a := 0) (b := 1 / 2) (by norm_num)
    rw [discountG_zero, sub_zero, sub_zero] at h1
    linarith [discountH_2_half_gt]
  have hg_gt : (17 : ℝ) / 100 < discountG σ θ :=
    hg_12.trans (strictMonoOn_discountG_Iic hσ (by norm_num) (by norm_num [θ]) (by norm_num [θ]))
  have hexp_big : (143 : ℝ) < κ⁻¹ := by
    have h5 : (5 : ℝ) < lam * discountG σ θ := by dsimp [lam]; linarith
    have he1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [exp_one_gt_2718]
    have he5 : ((27 : ℝ) / 10) ^ 5 < Real.exp 5 := by
      rw [show (5 : ℝ) = ↑(5 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ he1 (by positivity) (show 5 ≠ 0 by norm_num)
    have hinv : κ⁻¹ = Real.exp (lam * discountG σ θ) := by
      dsimp [κ]; rw [← Real.exp_neg]; ring_nf
    rw [hinv]
    exact lt_trans (by norm_num : (143 : ℝ) < (27 / 10) ^ 5) (he5.trans (Real.exp_lt_exp.2 h5))
  have hlam_lt_0 : lam < (κ⁻¹ - 1) / (θ * discountH σ 0) := by
    rw [lt_div_iff₀ (mul_pos (by norm_num [θ]) (discountH_pos hσ zero_lt_one))]
    have hh0 := discountH_lt_one σ 0
    dsimp [lam, θ] at *; nlinarith
  have hsw_iff := theorem2a_switchingCurve_iff hσ hlam hα hαβ hκ_eq
    (by norm_num [θ] : θ ∈ Ioo 0 1) rfl
  have hlam_lt_η : lam < etaRatio σ θ := by
    rw [etaRatio_def, discountHDeriv_def]
    have hh_ub : discountH 2 (19 / 20) ≤ 2 / √(2 * π) * (1 / 20) := by
      simpa [show (1 : ℝ) - 19 / 20 = 1 / 20 by norm_num] using
        discountH_le_linear (σ := 2) (t := 19 / 20) hσ.le (by norm_num)
    have hh_pos := discountH_pos hσ (t := 19 / 20) (by norm_num)
    have hsq_ub : (discountH 2 (19 / 20)) ^ 2 ≤ (1 / (10 * √(2 * π))) ^ 2 := by
      have h1 : discountH 2 (19 / 20) ≤ 1 / (10 * √(2 * π)) := by
        convert hh_ub using 1; ring
      nlinarith
    have hex_lb : (199 : ℝ) / 200 ≤ Real.exp (-((2 : ℝ) ^ 2 * (1 - 19 / 20) ^ 2 / 8)) := by
      have h1 := Real.add_one_le_exp (-(1 / 800 : ℝ))
      rw [show -((2 : ℝ) ^ 2 * (1 - 19 / 20) ^ 2 / 8) = -(1 / 800) by norm_num]
      linarith
    have h1 : (2 : ℝ) / √(2 * π) * (199 / 200) ≤
        -((-(2 / √(2 * π))) * Real.exp (-((2 : ℝ) ^ 2 * (1 - 19 / 20) ^ 2 / 8))) := by
      have h2 := mul_le_mul_of_nonneg_left hex_lb (show 0 ≤ (2 : ℝ) / √(2 * π) by positivity)
      linarith
    have h2a : (2 : ℝ) / √(2 * π) * (199 / 200) / (1 / (10 * √(2 * π))) ^ 2 ≤
        (2 : ℝ) / √(2 * π) * (199 / 200) / (discountH 2 (19 / 20)) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hh_pos 2) hsq_ub
    have h2b := div_le_div_of_nonneg_right h1 (pow_pos hh_pos 2).le
    have h2 := h2a.trans h2b
    have hsimp : (2 : ℝ) / √(2 * π) * (199 / 200) / (1 / (10 * √(2 * π))) ^ 2 =
        199 * √(2 * π) := by
      have hpi_pos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
      field_simp [hpi_pos.ne']
      norm_num
    rw [hsimp] at h2
    have hpi := sqrt_two_pi_gt
    dsimp [σ, θ, lam] at *; linarith
  have hnot_dom : ¬ (∀ t ∈ Ico (0 : ℝ) θ,
      1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t) := fun h ↦
    not_lt_of_ge (hsw_iff.1.1 h) hlam_lt_η
  have hnot_opt : ¬ (∀ w, IsAdmissibleControl w →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam w ≤
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ)) := fun h ↦
    not_lt_of_ge (theorem2a_equilibrium_necessary hσ hlam hα hαβ hκ_eq
      (by norm_num [θ] : θ ∈ Ioo 0 1) h).2.1 hlam_lt_η
  exact ⟨hα, hαβ, ⟨hκ0, hκ1⟩, hκ_eq, rfl, hsw_iff.2.2.1 (hsw_iff.2.1.2 hlam_lt_0),
    hsw_iff.2.1.2 hlam_lt_0, hlam_lt_η, hnot_dom, hnot_opt⟩

/-! ### 4. Theorem 3a/3b and Corollary 5 counterexample (`lines 484–550, 2175–2355`) -/

/-- **Counterexample to unadjusted Theorem 3a/3b and Corollary 5** (`lines 484–550, 2175–2355`):
for $\sigma = 4, \lambda = 4/5, \alpha = 2, \beta = 5$ ($\kappa = 3/5$), we have
$(1 + \lambda h(0))^{-1} < \kappa < e^{-\lambda g(1)}$, and there exists an interior 2-switch
candid-first policy $0 < \theta_1 < \theta_2 < 1$ (`initVal = 0`) maximizing `objective2` over all
2-switch candid-first alternating policies whose switches satisfy first-order stationarity of
`objective2`, yet $e^{-\lambda g(\theta_1)} \ne \kappa$ (in fact
$\kappa < e^{-\lambda g(\theta_1)}$) and $\theta_2$ does not collapse to $\theta_1$. -/
theorem theorem3_candidFirst_two_switch_counterexample :
    let σ : ℝ := 4; let lam : ℝ := 4 / 5; let α : ℝ := 2; let β : ℝ := 5; let κ : ℝ := 3 / 5
    0 < α ∧ α < β ∧ κ = 1 - α / β ∧
    (1 + lam * discountH σ 0)⁻¹ < κ ∧ κ < Real.exp (-lam * discountG σ 1) ∧
    ∃ θ₁ θ₂ : ℝ, 0 < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < 1 ∧
      let θ : Fin 4 → ℝ := ![0, θ₁, θ₂, 1]
      StrictMono θ ∧
      (∀ θ' : Fin 4 → ℝ, StrictMono θ' → θ' 0 = 0 → θ' 3 = 1 →
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 θ' 0) ≤
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 θ 0)) ∧
      deriv (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
        (alternatingPolicy 2 (Function.update θ 1 s) 0)) θ₁ = 0 ∧
      deriv (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
        (alternatingPolicy 2 (Function.update θ 2 s) 0)) θ₂ = 0 ∧
      κ < Real.exp (-lam * discountG σ θ₁) ∧ θ₂ ≠ θ₁ := by
  intro σ lam α β κ
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hα : (0 : ℝ) < α := by norm_num [α]
  have hαβ : α < β := by norm_num [α, β]
  have hκ : κ = 1 - α / β := by norm_num [κ, α, β]
  have hlo : (1 + lam * discountH σ 0)⁻¹ < κ := by
    have hh0 : (5 : ℝ) / 6 < discountH 4 0 := by linarith [discountH_4_0_gt]
    have hden : (5 : ℝ) / 3 < 1 + lam * discountH σ 0 := by dsimp [lam, σ]; linarith
    have hden_pos : 0 < 1 + lam * discountH σ 0 := lt_trans (by norm_num) hden
    rw [inv_lt_iff_one_lt_mul₀ hden_pos]
    dsimp [κ] at *; linarith
  have hhi : κ < Real.exp (-lam * discountG σ 1) := by
    have hlg : lam * discountG σ 1 < 1 / 2 := by dsimp [lam, σ]; linarith [discountG_4_one_lt]
    have hexp : Real.exp (lam * discountG σ 1) < 5 / 3 :=
      (Real.exp_lt_exp.2 hlg).trans (by linarith [exp_half_lt_33_div_20])
    rw [show -lam * discountG σ 1 = -(lam * discountG σ 1) by ring, Real.exp_neg,
      inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
    dsimp [κ]; nlinarith
  refine ⟨hα, hαβ, hκ, hlo, hhi, ?_⟩
  let J : ℝ × ℝ → ℝ := fun p ↦
    β * ((∫ u in (0 : ℝ)..p.1, sparingState σ lam u) - κ * p.1 +
      ((∫ u in p.2..1, sparingState σ lam u) -
        κ * Real.exp (lam * (discountG σ p.1 - discountG σ p.2)) * (1 - p.2)))
  let Δ : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | p.1 ≤ p.2}
  have hΔ_comp : IsCompact Δ :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hΔ_ne : Δ.Nonempty :=
    ⟨((0 : ℝ), (0 : ℝ)), ⟨⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
      show ((0 : ℝ), (0 : ℝ)).1 ≤ ((0 : ℝ), (0 : ℝ)).2 from le_rfl⟩⟩
  have hsp_cont : Continuous (sparingState σ lam) := by
    rw [funext (sparingState_def σ lam)]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))
  have hJ_cont : Continuous J := by
    have hi1 : Continuous fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.1, sparingState σ lam u :=
      (intervalIntegral.continuous_primitive (fun a b ↦ hsp_cont.intervalIntegrable a b) 0).comp
        continuous_fst
    have hi2 : Continuous fun p : ℝ × ℝ ↦ ∫ u in p.2..1, sparingState σ lam u := by
      have h0 : Continuous fun x : ℝ ↦ ∫ u in x..1, sparingState σ lam u := by
        rw [show (fun x : ℝ ↦ ∫ u in x..1, sparingState σ lam u) =
            fun x ↦ -(∫ u in (1 : ℝ)..x, sparingState σ lam u) from
          funext fun x ↦ intervalIntegral.integral_symm 1 x]
        exact (intervalIntegral.continuous_primitive
          (fun a b ↦ hsp_cont.intervalIntegrable a b) 1).neg
      exact h0.comp continuous_snd
    dsimp [J]
    exact continuous_const.mul ((hi1.sub (continuous_const.mul continuous_fst)).add
      (hi2.sub ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_discountG σ).comp continuous_fst).sub
          ((continuous_discountG σ).comp continuous_snd))))).mul
        (continuous_const.sub continuous_snd))))
  obtain ⟨⟨θ₁, θ₂⟩, hmem, hmax⟩ := hΔ_comp.exists_isMaxOn hΔ_ne hJ_cont.continuousOn
  have hθ₁_01 : θ₁ ∈ Icc (0 : ℝ) 1 := hmem.1.1
  have hθ₂_01 : θ₂ ∈ Icc (0 : ℝ) 1 := hmem.1.2
  have hθ₁₂ : θ₁ ≤ θ₂ := hmem.2
  have hJ_diag : ∀ t ∈ Icc (0 : ℝ) 1,
      J (t, t) = objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy 0) :=
    fun t _ ↦ by
      have hadd := (intervalIntegral.integral_add_adjacent_intervals
        (hsp_cont.intervalIntegrable (μ := volume) 0 t)
        (hsp_cont.intervalIntegrable (μ := volume) t 1)).symm
      simp only [sparingState_def] at hadd
      dsimp [J]
      rw [sub_self, mul_zero, Real.exp_zero, mul_one,
        sparingFirst_objective2_eq β κ σ lam (left_mem_Icc.2 zero_le_one),
        discountG_zero, mul_zero, Real.exp_zero, mul_one, sub_zero]
      simp only [sparingState_def]
      rw [hadd]
      ring
  have hJ_zero : ∀ s ∈ Icc (0 : ℝ) 1,
      J (0, s) = objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy s) := fun s hs ↦ by
    dsimp [J]
    rw [intervalIntegral.integral_same, mul_zero, sub_zero, zero_add, discountG_zero, zero_sub,
      mul_neg, sparingFirst_objective2_eq β κ σ lam hs]
    simp only [sparingState_def, neg_mul]
  have hJ_one : ∀ s ∈ Icc (0 : ℝ) 1,
      J (s, 1) = objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy s) := fun s hs ↦ by
    dsimp [J]
    rw [intervalIntegral.integral_same, sub_self, mul_zero, sub_self, add_zero,
      candidFirst_objective2_eq β κ σ lam hs]
    simp only [sparingState_def]
  obtain ⟨θ_sf, hθ_sf_mem, hθ_sf_eq⟩ :=
    ((theorem2b_unique_location hσ hlam hα hαβ hκ).2.1 hlo).exists
  have hθ_sf_best : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ θ_sf →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy s) <
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy θ_sf) :=
    (((theorem2b_unique_location hσ hlam hα hαβ hκ).2.2 θ_sf
      (Ioo_subset_Icc_self hθ_sf_mem)).2 hθ_sf_eq).2.2
  have hJ_sf_gt_diag :
      J (0, θ_sf) > objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy 0) := by
    rw [hJ_zero θ_sf (Ioo_subset_Icc_self hθ_sf_mem)]
    exact hθ_sf_best 0 (left_mem_Icc.2 zero_le_one) hθ_sf_mem.1.ne
  have hsf_mem_Δ : (0, θ_sf) ∈ Δ :=
    ⟨⟨left_mem_Icc.2 zero_le_one, Ioo_subset_Icc_self hθ_sf_mem⟩, hθ_sf_mem.1.le⟩
  have hlt12 : θ₁ < θ₂ := lt_of_le_of_ne hθ₁₂ fun heq ↦ by
    have h1 : J (0, θ_sf) ≤ J (θ₁, θ₂) := hmax hsf_mem_Δ
    rw [← heq, hJ_diag θ₁ hθ₁_01] at h1
    linarith
  have hlt21 : θ₂ < 1 := lt_of_le_of_ne hθ₂_01.2 fun heq2 ↦ by
    have h1 : J (θ₁, 1) ≤ J (1, 1) := by
      rw [hJ_one θ₁ hθ₁_01, hJ_one 1 (right_mem_Icc.2 zero_le_one),
        candidFirst_objective2_eq β κ σ lam hθ₁_01,
        candidFirst_objective2_eq β κ σ lam (right_mem_Icc.2 zero_le_one)]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hsp_cont.intervalIntegrable (μ := volume) 0 θ₁)
        (hsp_cont.intervalIntegrable (μ := volume) θ₁ 1)).symm
      simp only [sparingState_def] at hsplit
      have hge_κ : κ * (1 - θ₁) ≤ ∫ u in θ₁..1, Real.exp (-lam * discountG σ u) := by
        rw [show κ * (1 - θ₁) = ∫ _ in θ₁..1, κ by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
        refine intervalIntegral.integral_mono_on hθ₁_01.2 intervalIntegrable_const
          ((Real.continuous_exp.comp
            (continuous_const.mul (continuous_discountG σ))).intervalIntegrable θ₁ 1)
          fun u hu ↦ ?_
        exact hhi.le.trans (Real.exp_le_exp.2 (by
          have hg := (strictMonoOn_discountG_Iic hσ).monotoneOn
            (hu.2 : u ∈ Iic 1) (le_rfl : (1 : ℝ) ∈ Iic 1) hu.2
          nlinarith))
      have hβ_pos : (0 : ℝ) < β := by norm_num [β]
      nlinarith
    have h2 : J (1, 1) < J (0, θ_sf) := by
      rw [hJ_diag 1 (right_mem_Icc.2 zero_le_one)]; exact hJ_sf_gt_diag
    have h3 : J (0, θ_sf) ≤ J (θ₁, θ₂) := hmax hsf_mem_Δ
    rw [heq2] at h3; linarith
  have hlt01 : 0 < θ₁ := lt_of_le_of_ne hθ₁_01.1 fun heq0 ↦ by
    have hθ₂_Ioo : θ₂ ∈ Ioo (0 : ℝ) 1 := ⟨heq0 ▸ hlt12, hlt21⟩
    have hθ₂_max : ∀ s ∈ Icc (0 : ℝ) 1,
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy s) ≤
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy θ₂) := fun s hs ↦ by
      rw [← hJ_zero s hs, ← hJ_zero θ₂ (Ioo_subset_Icc_self hθ₂_Ioo)]
      exact hmax ⟨⟨left_mem_Icc.2 zero_le_one, hs⟩, hs.1⟩ |>.trans_eq (by rw [heq0])
    have hθ₂_eq_sf : θ₂ = θ_sf := by
      by_contra hne
      exact not_lt_of_ge (hθ₂_max θ_sf (Ioo_subset_Icc_self hθ_sf_mem))
        (hθ_sf_best θ₂ (Ioo_subset_Icc_self hθ₂_Ioo) hne)
    have hθ_sf_lt16 : θ_sf < 1 / 6 := by
      have hlt : lam * (1 - 1 / 6) * discountH σ (1 / 6) < κ⁻¹ - 1 := by
        have hh16 : discountH σ (1 / 6) < 1 := discountH_lt_one σ (1 / 6)
        dsimp [lam, κ]; linarith
      by_contra hge; push Not at hge
      have hanti := (strictAntiOn_one_sub_mul_discountH hσ).antitoneOn
        (by norm_num : (1 / 6 : ℝ) ≤ 1) hθ_sf_mem.2.le hge
      have h1 : lam * (1 - θ_sf) * discountH σ θ_sf ≤ lam * (1 - 1 / 6) * discountH σ (1 / 6) := by
        nlinarith
      linarith [hθ_sf_eq]
    have heta_sf : etaRatio σ θ_sf ≤ lam :=
      ((strictMonoOn_etaRatio_Iio hσ hθ_sf_mem.2 (by norm_num : (1 / 6 : ℝ) < 1)
        hθ_sf_lt16).trans etaRatio_4_sixth_lt).le
    have hmono := strictMonoOn_discountH_mul_exp_of_etaRatio_le (a := 0) hσ hθ_sf_mem.2 heta_sf
    have hh_lt : discountH σ 0 < discountH σ θ_sf * Real.exp (lam * discountG σ θ_sf) := by
      simpa [discountG_zero] using
        hmono ⟨le_rfl, hθ_sf_mem.1.le⟩ ⟨hθ_sf_mem.1.le, le_rfl⟩ hθ_sf_mem.1
    let φ : ℝ → ℝ := fun s ↦ J (s, θ_sf)
    have hφ_deriv : HasDerivAt φ
        (β * (1 - κ - κ * lam * discountH σ 0 *
          Real.exp (-lam * discountG σ θ_sf) * (1 - θ_sf))) 0 := by
      have h1 : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, sparingState σ lam u) 1 0 := by
        simpa [sparingState_zero] using intervalIntegral.integral_hasDerivAt_right
          (hsp_cont.intervalIntegrable 0 0)
          (hsp_cont.stronglyMeasurableAtFilter _ _) hsp_cont.continuousAt
      have h2 := (hasDerivAt_id' (0 : ℝ)).const_mul κ
      have h3 : HasDerivAt
          (fun s ↦ κ * Real.exp (lam * (discountG σ s - discountG σ θ_sf)) * (1 - θ_sf))
          (κ * lam * discountH σ 0 * Real.exp (-lam * discountG σ θ_sf) * (1 - θ_sf)) 0 :=
        ((((((hasDerivAt_discountG σ 0).sub_const (discountG σ θ_sf)).const_mul lam).exp.const_mul
          κ).mul_const (1 - θ_sf))).congr_deriv
          (by simp only [discountG_zero, zero_sub, mul_neg, neg_mul]; ring)
      exact (((h1.fun_sub h2).fun_add
        ((hasDerivAt_const (0 : ℝ) (∫ u in θ_sf..1, sparingState σ lam u)).fun_sub h3)).const_mul
        β).congr_deriv (by ring)
    have hderiv_pos : 0 < β * (1 - κ - κ * lam * discountH σ 0 *
        Real.exp (-lam * discountG σ θ_sf) * (1 - θ_sf)) := by
      have h1κ : 1 - κ = κ * (κ⁻¹ - 1) := by dsimp [κ]; norm_num
      have hκ_pos : (0 : ℝ) < κ := by norm_num [κ]
      have h_eq :
          1 - κ - κ * lam * discountH σ 0 * Real.exp (-lam * discountG σ θ_sf) * (1 - θ_sf) =
          κ * lam * (1 - θ_sf) * Real.exp (-lam * discountG σ θ_sf) *
            (discountH σ θ_sf * Real.exp (lam * discountG σ θ_sf) - discountH σ 0) := by
        have hfoc : κ⁻¹ - 1 = lam * (1 - θ_sf) * discountH σ θ_sf := hθ_sf_eq.symm
        have hex : Real.exp (lam * discountG σ θ_sf) * Real.exp (-lam * discountG σ θ_sf) = 1 := by
          rw [← Real.exp_add]; simp
        calc 1 - κ - κ * lam * discountH σ 0 * Real.exp (-lam * discountG σ θ_sf) * (1 - θ_sf)
            = κ * (lam * (1 - θ_sf) * discountH σ θ_sf) *
                (Real.exp (lam * discountG σ θ_sf) * Real.exp (-lam * discountG σ θ_sf)) -
                κ * lam * discountH σ 0 * Real.exp (-lam * discountG σ θ_sf) * (1 - θ_sf) := by
              rw [h1κ, hfoc, hex, mul_one]
          _ = _ := by ring
      rw [h_eq]
      exact mul_pos (by norm_num [β]) (mul_pos (mul_pos (mul_pos (mul_pos hκ_pos hlam)
        (sub_pos.2 hθ_sf_mem.2)) (Real.exp_pos _)) (sub_pos.2 hh_lt))
    have hloc_gt := (hasDerivAt_iff_tendsto_slope.1 hφ_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)
    have hnb : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    obtain ⟨s, hs_sl, hs_mem⟩ := ((hloc_gt.eventually (Ioi_mem_nhds hderiv_pos)).and
      (Ioo_mem_nhdsGT hθ_sf_mem.1)).exists
    rw [slope_def_field, sub_zero, div_pos_iff_of_pos_right hs_mem.1] at hs_sl
    have hs_Δ : (s, θ_sf) ∈ Δ :=
      ⟨⟨⟨hs_mem.1.le, (hs_mem.2.trans hθ_sf_mem.2).le⟩, Ioo_subset_Icc_self hθ_sf_mem⟩, hs_mem.2.le⟩
    have hmax_s : J (s, θ_sf) ≤ J (θ₁, θ₂) := hmax hs_Δ
    dsimp [φ] at hs_sl; rw [← heq0, hθ₂_eq_sf] at hmax_s; linarith
  have hθ_eq : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ < s₂ → s₂ < 1 →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 ![0, s₁, s₂, 1] 0) =
        J (s₁, s₂) := by
    intro s₁ s₂ hs0 hs12 hs21
    let θs : Fin 4 → ℝ := ![0, s₁, s₂, 1]
    have hθs_mono : StrictMono θs := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [θs] <;> linarith
    have hsum := objective2_alternatingPolicy_eq_sum (β := β) (κ := κ) (σ := σ) (lam := lam)
      hθs_mono (by simp [θs]) (by simp [θs]) (Or.inl rfl)
    have hγ2 : controlState σ lam (alternatingPolicy 2 ![0, s₁, s₂, 1] 0) s₂ =
        Real.exp (lam * (discountG σ s₁ - discountG σ s₂)) := by
      have h4 := (lemma4_candidFirst (σ := σ) (lam := lam) hθs_mono
        (by simp [θs]) (by simp [θs]) 1 (by decide)).2.1
      rw [Fin.sum_univ_three] at h4
      change controlState σ lam (alternatingPolicy 2 ![0, s₁, s₂, 1] 0) s₂ = _ at h4
      have h0' : θs ⟨↑(0 : Fin 3), by omega⟩ = 0 := rfl
      have h1' : θs ⟨↑(1 : Fin 3), by omega⟩ = s₁ := rfl
      have h2' : θs ⟨↑(2 : Fin 3), by omega⟩ = s₂ := rfl
      rw [h4, h0', h1', h2', discountG_zero]
      congr 1
      norm_num
      ring
    rw [hsum, Fin.sum_univ_three]
    dsimp [J]
    rw [show θs 0 = 0 from rfl, show θs 1 = s₁ from rfl, show θs 2 = s₂ from rfl,
      show θs 3 = 1 from rfl, controlState_zero, hγ2]
    simp only [sparingState_def]; ring
  let θ : Fin 4 → ℝ := ![0, θ₁, θ₂, 1]
  have hθ_mono : StrictMono θ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [θ] <;> linarith
  have hglobal : ∀ θ' : Fin 4 → ℝ, StrictMono θ' → θ' 0 = 0 → θ' 3 = 1 →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 θ' 0) ≤
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 θ 0) := by
    intro θ' hθ' h0' h1'
    have hvec : θ' = ![0, θ' 1, θ' 2, 1] := by
      ext k; fin_cases k <;> simp [h0', h1']
    rw [hvec, hθ_eq (θ' 1) (θ' 2) (h0' ▸ hθ' (by decide : (0 : Fin 4) < 1))
        (hθ' (by decide : (1 : Fin 4) < 2)) (h1' ▸ hθ' (by decide : (2 : Fin 4) < 3)),
      hθ_eq θ₁ θ₂ hlt01 hlt12 hlt21]
    exact hmax ⟨⟨⟨(h0' ▸ hθ' (by decide : (0 : Fin 4) < 1)).le,
      (h1' ▸ hθ' (by decide : (1 : Fin 4) < 3)).le⟩,
      ⟨(h0' ▸ hθ' (by decide : (0 : Fin 4) < 2)).le,
      (h1' ▸ hθ' (by decide : (2 : Fin 4) < 3)).le⟩⟩,
      (hθ' (by decide : (1 : Fin 4) < 2)).le⟩
  have hupd1 : ∀ s ∈ Ioo 0 θ₂,
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 (Function.update θ 1 s) 0) =
        J (s, θ₂) := fun s hs ↦ by
    rw [show Function.update θ 1 s = ![0, s, θ₂, 1] by
      ext k; fin_cases k <;> simp [θ]]
    exact hθ_eq s θ₂ hs.1 hs.2 hlt21
  have hupd2 : ∀ s ∈ Ioo θ₁ 1,
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy 2 (Function.update θ 2 s) 0) =
        J (θ₁, s) := fun s hs ↦ by
    rw [show Function.update θ 2 s = ![0, θ₁, s, 1] by
      ext k; fin_cases k <;> simp [θ]]
    exact hθ_eq θ₁ s hlt01 hs.1 hs.2
  have hlmax1 : IsLocalMax (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
      (alternatingPolicy 2 (Function.update θ 1 s) 0)) θ₁ := by
    filter_upwards [Ioo_mem_nhds hlt01 hlt12] with s hs
    rw [hupd1 s hs, hupd1 θ₁ ⟨hlt01, hlt12⟩]
    exact hmax ⟨⟨⟨hs.1.le, (hs.2.trans hlt21).le⟩, hθ₂_01⟩, hs.2.le⟩
  have hlmax2 : IsLocalMax (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
      (alternatingPolicy 2 (Function.update θ 2 s) 0)) θ₂ := by
    filter_upwards [Ioo_mem_nhds hlt12 hlt21] with s hs
    rw [hupd2 s hs, hupd2 θ₂ ⟨hlt12, hlt21⟩]
    exact hmax ⟨⟨hθ₁_01, ⟨(hlt01.trans hs.1).le, hs.2.le⟩⟩, hs.1.le⟩
  have hda1 := hasDerivAt_objective2_alternatingPolicy_update (β := β) (κ := κ) (σ := σ)
    (lam := lam) hθ_mono (by simp [θ]) (by simp [θ]) (Or.inl rfl) (i := 1)
    (by decide) (by decide)
  have hda2 := hasDerivAt_objective2_alternatingPolicy_update (β := β) (κ := κ) (σ := σ)
    (lam := lam) hθ_mono (by simp [θ]) (by simp [θ]) (Or.inl rfl) (i := 2)
    (by decide) (by decide)
  have hd1 : deriv (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
      (alternatingPolicy 2 (Function.update θ 1 s) 0)) θ₁ = 0 :=
    hda1.deriv.trans (hlmax1.hasDerivAt_eq_zero hda1)
  have hd2 : deriv (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam
      (alternatingPolicy 2 (Function.update θ 2 s) 0)) θ₂ = 0 :=
    hda2.deriv.trans (hlmax2.hasDerivAt_eq_zero hda2)
  have hkap_lt : κ < Real.exp (-lam * discountG σ θ₁) :=
    hhi.trans (Real.exp_lt_exp.2 (by
      nlinarith [strictMonoOn_discountG_Iic hσ (hlt12.trans hlt21).le le_rfl
        (hlt12.trans hlt21)]))
  exact ⟨θ₁, θ₂, hlt01, hlt12, hlt21, hθ_mono, hglobal, hd1, hd2, hkap_lt, hlt12.ne'⟩

/-! ### 5. Lemma 3 (`lines 1480–2624`), Proposition A (`1565–2674`), and Example 3 (`line 1009`) -/

/-- **Counterexample to the Appendix B proof step of Lemma 3** (`lines 1480–1488, 2571–2624`):
for $\sigma = 4, \lambda = 1/2, \theta_1 = 1/2, \theta_2 = 3/4, \beta = 1$, and
$\kappa = (1 + \frac{1}{8} h(1/2))^{-1}$, the 2-switch sparing-first policy
$\pi = 1 \to 0 \to 1$ satisfies $\gamma_t^* < \gamma_t$ strictly on $[0, \theta_1)$ and
$\gamma_{\theta_1} = \gamma_{\theta_1}^*$, yet $\eta(0) < \lambda$ (while the sharp repaired
bound $\lambda < \eta(\theta_1)$ of `lemma3_repaired` holds). -/
theorem lemma3_proof_step_counterexample :
    let σ : ℝ := 4; let lam : ℝ := 1 / 2; let θ₁ : ℝ := 1 / 2; let θ₂ : ℝ := 3 / 4
    let β : ℝ := 1; let κ : ℝ := (1 + (1 / 8) * discountH σ θ₁)⁻¹; let α : ℝ := 1 - κ
    let θ : Fin 4 → ℝ := ![0, θ₁, θ₂, 1]
    let pi := alternatingPolicy 2 θ 1
    0 < α ∧ α < β ∧ κ ∈ Ioo (0 : ℝ) 1 ∧ κ = 1 - α / β ∧ StrictMono θ ∧ IsAdmissibleControl pi ∧
      (∀ t ∈ Ioo (0 : ℝ) θ₁, pi t = 1) ∧
      (∀ t ∈ Ioo θ₁ θ₂, pi t = 0) ∧
      (∀ t ∈ Ioo θ₂ 1, pi t = 1) ∧
      (∀ t ∈ Ico (0 : ℝ) θ₁,
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t < controlState σ lam pi t) ∧
      controlState σ lam pi θ₁ = switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ ∧
      etaRatio σ 0 < lam ∧ lam < etaRatio σ θ₁ := by
  intro σ lam θ₁ θ₂ β κ α θ pi
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hh12 : 0 < discountH σ θ₁ := discountH_pos hσ (by norm_num [θ₁])
  have hden_gt : 1 < 1 + (1 / 8 : ℝ) * discountH σ θ₁ := by linarith
  have hκ0 : 0 < κ := inv_pos.2 (zero_lt_one.trans hden_gt)
  have hκ1 : κ < 1 := inv_lt_one_of_one_lt₀ hden_gt
  have hα : 0 < α := sub_pos.2 hκ1
  have hαβ : α < β := by dsimp [α, β]; linarith
  have hκ_eq : κ = 1 - α / β := by dsimp [α, β]; ring
  have hθ_mono : StrictMono θ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [θ, θ₁, θ₂] <;> norm_num
  have hadm := isAdmissibleControl_alternatingPolicy hθ_mono (by simp [θ]) (by simp [θ])
    ⟨zero_le_one, le_rfl⟩
  obtain ⟨_, hpi_int, _⟩ := (isAdmissibleControl_iff).1 hadm
  have hpi_01 : ∀ t ∈ Ioo (0 : ℝ) θ₁, pi t = 1 := fun t ht ↦ by
    simpa [pi, θ] using alternatingPolicy_apply_of_mem_Ioo hθ_mono 1 (i := (0 : Fin 3))
      (by simpa [θ] using ht)
  have hpi_12 : ∀ t ∈ Ioo θ₁ θ₂, pi t = 0 := fun t ht ↦ by
    simpa [pi, θ] using alternatingPolicy_apply_of_mem_Ioo hθ_mono 1 (i := (1 : Fin 3))
      (by simpa [θ] using ht)
  have hpi_23 : ∀ t ∈ Ioo θ₂ 1, pi t = 1 := fun t ht ↦ by
    simpa [pi, θ] using alternatingPolicy_apply_of_mem_Ioo hθ_mono 1 (i := (2 : Fin 3))
      (by simpa [θ] using ht)
  have hγ_01 : ∀ t ∈ Icc (0 : ℝ) θ₁, controlState σ lam pi t = sparingState σ lam t := fun t ht ↦ by
    have h4 := controlState_alternatingPolicy_mem_Icc (σ := σ) (lam := lam) hθ_mono
      (by simp [θ]) (by simp [θ]) ⟨zero_le_one, le_rfl⟩ (0 : Fin 3)
      (by simpa [θ] using ht)
    rw [show θ (0 : Fin 3).castSucc = 0 from rfl, controlState_zero, one_mul, discountG_zero,
      sub_zero] at h4
    simpa [pi, sparingState_def] using h4
  have hμ_12 : costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ = (β - α) * (θ₁ - θ₂) := by
    have h1 := proposition2_candid_const_eq (α := α) (β := β) (σ := σ) (lam := lam)
      hpi_int (by norm_num [θ₁]) (by norm_num [θ₂]) hpi_12 (left_mem_Icc.2 (by norm_num [θ₁, θ₂]))
    have h2 : costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₂ = 0 := by
      rw [costate_def, show ∫ s in θ₂..1, controlState σ lam pi s * (β - α) * (1 - pi s) = 0 from by
        rw [intervalIntegral.integral_of_le (by norm_num [θ₂]),
          ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [hpi_23 t ht]; ring]
      ring
    rw [h2, zero_sub] at h1
    change costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ = -((β - α) * (θ₂ - θ₁)) at h1
    linarith
  have hμ_01 : ∀ t ∈ Icc (0 : ℝ) θ₁,
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t =
        (β - α) * (θ₁ - θ₂) * Real.exp (-lam * (discountG σ θ₁ - discountG σ t)) := fun t ht ↦ by
    have h1 := proposition2_sparing_eq (α := fun _ ↦ α) (β := fun _ ↦ β) (σ := σ) (lam := lam)
      continuousOn_const continuousOn_const hpi_int le_rfl (by norm_num [θ₁]) hpi_01 ht
    rw [h1, hμ_12]
  have hcross : controlState σ lam pi θ₁ =
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi θ₁ := by
    rw [hγ_01 θ₁ (right_mem_Icc.2 (by norm_num [θ₁])), switchingCurve_def,
      hμ_01 θ₁ (right_mem_Icc.2 (by norm_num [θ₁])), sub_self, mul_zero, Real.exp_zero, mul_one]
    have hden_eq : (1 - α / β) - lam * discountH σ θ₁ * ((β - α) * (θ₁ - θ₂)) / β = 1 := by
      rw [← hκ_eq]
      have hβα : β - α = κ := by dsimp [α, β]; ring
      rw [hβα]
      dsimp [β, lam, θ₁, θ₂]
      calc κ - 1 / 2 * discountH σ (1 / 2) * (κ * (1 / 2 - 3 / 4)) / 1
          = κ * (1 + 1 / 8 * discountH σ (1 / 2)) := by ring
        _ = 1 := by
            dsimp [κ, θ₁]
            dsimp [θ₁] at hden_gt
            exact inv_mul_cancel₀ (zero_lt_one.trans hden_gt).ne'
    rw [hden_eq, div_one]
  have hhe_lt : discountH σ θ₁ * Real.exp (lam * discountG σ θ₁) <
      discountH σ 0 * Real.exp (lam * discountG σ 0) := by
    rw [discountG_zero, mul_zero, Real.exp_zero, mul_one]
    have hg_ub : discountG σ θ₁ < θ₁ := discountG_lt_self σ (by norm_num [θ₁])
    have hl_lt : lam * discountG σ θ₁ < 1 / 4 := by dsimp [lam, θ₁] at *; linarith
    have hexp_ub : Real.exp (lam * discountG σ θ₁) < 129 / 100 :=
      (Real.exp_lt_exp.2 hl_lt).trans exp_quarter_lt_129_div_100
    have hh_ub : discountH σ θ₁ < 71 / 100 := by dsimp [σ, θ₁]; exact discountH_4_half_lt
    have hh0_lb : (94 : ℝ) / 100 < discountH σ 0 := by dsimp [σ]; exact discountH_4_0_gt
    nlinarith [discountH_pos hσ (by norm_num [θ₁] : θ₁ < 1), Real.exp_pos (lam * discountG σ θ₁)]
  have hall_he :=
    (forall_discountH_mul_exp_gt_iff hσ (by norm_num [θ₁]) (by norm_num [θ₁])).2 hhe_lt
  have hlt_01 : ∀ t ∈ Ico (0 : ℝ) θ₁,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t < controlState σ lam pi t := fun t ht ↦ by
    have hden_eq : (1 - α / β) - lam * discountH σ t *
        costate (fun _ ↦ α) (fun _ ↦ β) σ lam pi t / β =
        κ * (1 + lam * (θ₂ - θ₁) * discountH σ t *
          Real.exp (-lam * (discountG σ θ₁ - discountG σ t))) := by
      rw [hμ_01 t (Ico_subset_Icc_self ht), ← hκ_eq]
      dsimp [β]; ring
    have hden_pos : 0 < κ * (1 + lam * (θ₂ - θ₁) * discountH σ t *
        Real.exp (-lam * (discountG σ θ₁ - discountG σ t))) := by
      have hterm_pos : 0 < lam * (θ₂ - θ₁) * discountH σ t *
          Real.exp (-lam * (discountG σ θ₁ - discountG σ t)) :=
        mul_pos (mul_pos (mul_pos hlam (by dsimp [θ₁, θ₂]; norm_num))
          (discountH_pos hσ (ht.2.trans (by norm_num [θ₁])))) (Real.exp_pos _)
      exact mul_pos hκ0 (by linarith)
    rw [hγ_01 t (Ico_subset_Icc_self ht), switchingCurve_def, hden_eq,
      div_lt_iff₀ hden_pos, sparingState_def]
    have hexp_gt : discountH σ θ₁ <
        discountH σ t * Real.exp (-lam * (discountG σ θ₁ - discountG σ t)) := by
      have h1 := hall_he t ht
      have h2 := mul_lt_mul_of_pos_left (a := Real.exp (-lam * discountG σ θ₁)) h1 (Real.exp_pos _)
      calc discountH σ θ₁
          = Real.exp (-lam * discountG σ θ₁) *
              (discountH σ θ₁ * Real.exp (lam * discountG σ θ₁)) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp
        _ < Real.exp (-lam * discountG σ θ₁) *
              (discountH σ t * Real.exp (lam * discountG σ t)) := h2
        _ = discountH σ t *
              (Real.exp (-lam * discountG σ θ₁) * Real.exp (lam * discountG σ t)) := by
            ring
        _ = discountH σ t * Real.exp (-lam * (discountG σ θ₁ - discountG σ t)) := by
            rw [← Real.exp_add]; congr 2; ring
    have hκ_gt : 1 < κ * (1 + lam * (θ₂ - θ₁) * discountH σ t *
        Real.exp (-lam * (discountG σ θ₁ - discountG σ t))) := by
      have hκ_inv : κ⁻¹ = 1 + lam * (θ₂ - θ₁) * discountH σ θ₁ := by
        dsimp [κ, lam, θ₁, θ₂]
        rw [inv_inv]
        ring
      have h1 : κ⁻¹ < 1 + lam * (θ₂ - θ₁) * discountH σ t *
          Real.exp (-lam * (discountG σ θ₁ - discountG σ t)) := by
        rw [hκ_inv]; dsimp [lam, θ₁, θ₂] at *; linarith
      calc (1 : ℝ) = κ * κ⁻¹ := (mul_inv_cancel₀ hκ0.ne').symm
        _ < _ := mul_lt_mul_of_pos_left h1 hκ0
    exact lt_mul_of_one_lt_right (Real.exp_pos _) hκ_gt
  have hge01 : ∀ t ∈ Ico (0 : ℝ) θ₁,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam pi t ≤ controlState σ lam pi t :=
    fun t ht ↦ (hlt_01 t ht).le
  have hrep := lemma3_repaired hσ hlam hαβ (by norm_num [β]) (by norm_num [θ₁])
    (by norm_num [θ₁, θ₂]) (by norm_num [θ₂]) hadm hpi_01 hpi_12 hge01 hcross
  exact ⟨hα, hαβ, ⟨hκ0, hκ1⟩, hκ_eq, hθ_mono, hadm, hpi_01, hpi_12, hpi_23,
    hlt_01, hcross, etaRatio_4_0_lt_half, hrep⟩

/-- **Unsatisfiability of Proposition A's printed hypothesis at $\bar\theta$**
(`lines 1565–1576, 2626–2674`): for every $\sigma > 0$, $\kappa \in (0, 1)$, $\lambda > 0$, and
$\bar\theta \in (0, 1)$ solving $\bar\theta + (\kappa^{-1} - 1) / (\lambda h(\bar\theta)) = 1$,
strict concavity of $h$ forces $\lambda < (\kappa^{-1} - 1)|h'(1)| / h(\bar\theta)^2$, so the
printed hypothesis $(\kappa^{-1} - 1)|h'(1)| / h(\bar\theta)^2 < \lambda$ cannot hold. -/
theorem propositionA_printed_hypothesis_unsatisfiable {σ κ lam θbar : ℝ}
    (hσ : 0 < σ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hlam : 0 < lam)
    (hθbar : θbar ∈ Ioo (0 : ℝ) 1)
    (hT : θbar + (κ⁻¹ - 1) / (lam * discountH σ θbar) = 1) :
    lam < (κ⁻¹ - 1) * |discountHDeriv σ 1| / (discountH σ θbar) ^ 2 ∧
      ¬ ((κ⁻¹ - 1) * |discountHDeriv σ 1| / (discountH σ θbar) ^ 2 < lam) := by
  have hkpos : 0 < κ⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hκ0).2 hκ1)
  have hh_pos : 0 < discountH σ θbar := discountH_pos hσ hθbar.2
  have hlam_eq : lam * (1 - θbar) * discountH σ θbar = κ⁻¹ - 1 := by
    have hm : κ⁻¹ - 1 = (1 - θbar) * (lam * discountH σ θbar) :=
      (div_eq_iff (mul_pos hlam hh_pos).ne').1 (eq_sub_of_add_eq' hT)
    linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (discountH σ) (discountHDeriv σ)
    hθbar.2 (continuous_discountH σ).continuousOn fun x _ ↦ hasDerivAt_discountH σ x
  have hhd_lt : discountHDeriv σ 1 < discountHDeriv σ c := by
    have ha : StrictAntiOn (discountHDeriv σ) (Iic 1) :=
      strictAntiOn_of_deriv_neg (convex_Iic 1) (continuous_discountHDeriv σ).continuousOn
        fun t ht ↦ by
          rw [interior_Iic] at ht; rw [(hasDerivAt_discountHDeriv σ t).deriv]
          exact discountHSecondDeriv_neg hσ ht
    exact ha hc.2.le le_rfl hc.2
  have hch_lt : discountH σ θbar < (1 - θbar) * (-discountHDeriv σ 1) := by
    have hs : -discountH σ θbar = discountHDeriv σ c * (1 - θbar) := by
      rw [hslope, discountH_one, zero_sub, div_mul_cancel₀ _ (sub_pos.2 hθbar.2).ne']
    nlinarith [sub_pos.2 hθbar.2]
  have habs : |discountHDeriv σ 1| = -discountHDeriv σ 1 := abs_of_neg (discountHDeriv_neg hσ 1)
  have hlt : lam < (κ⁻¹ - 1) * |discountHDeriv σ 1| / (discountH σ θbar) ^ 2 := by
    rw [lt_div_iff₀ (pow_pos hh_pos 2), ← hlam_eq, habs]
    have hmul : lam * (1 - θbar) * discountH σ θbar * (-discountHDeriv σ 1) =
        lam * discountH σ θbar * ((1 - θbar) * (-discountHDeriv σ 1)) := by ring
    nlinarith [mul_pos hlam hh_pos, hkpos]
  exact ⟨hlt, not_lt_of_gt hlt⟩

/-- **Non-vacuity witness for `propositionA_repaired`**: $(\sigma, \kappa, \lambda, \theta_0) =
(2, 1/10, 200, 1/10)$ jointly inhabits every hypothesis of `propositionA_repaired`. -/
theorem propositionA_repaired_inhabited :
    let σ : ℝ := 2; let κ : ℝ := 1 / 10; let lam : ℝ := 200; let θ₀ : ℝ := 1 / 10
    0 < σ ∧ 0 < κ ∧ κ < 1 ∧ 0 < lam ∧ θ₀ ∈ Ioo (0 : ℝ) 1 ∧
      Real.log κ⁻¹ / (κ⁻¹ - 1) ≤ 1 / 2 ∧
      (κ⁻¹ - 1) / ((1 - θ₀) * discountH σ θ₀) ≤ lam ∧
      (κ⁻¹ - 1) * |discountHDeriv σ 1| / (discountH σ θ₀) ^ 2 < lam ∧
      ∀ θ ∈ Icc (0 : ℝ) θ₀,
        θ + (κ⁻¹ - 1) / (lam * discountH σ θ) ≤ 1 ∧
          discountG σ θ + Real.log κ⁻¹ / lam <
            discountG σ (θ + (κ⁻¹ - 1) / (lam * discountH σ θ)) := by
  intro σ κ lam θ₀
  have hσ : (0 : ℝ) < σ := by norm_num [σ]
  have hh0_gt : (34 : ℝ) / 100 < discountH σ θ₀ := by
    have hlt := strictAnti_discountH hσ (by norm_num [θ₀] : θ₀ < 1 / 2)
    dsimp [σ] at hlt ⊢; exact discountH_2_half_gt.trans hlt
  have hlog : Real.log κ⁻¹ / (κ⁻¹ - 1) ≤ 1 / 2 := by
    have hκinv : κ⁻¹ = 10 := by dsimp [κ]; norm_num
    rw [hκinv, div_le_iff₀ (by norm_num), Real.log_le_iff_le_exp (by norm_num)]
    have he45 : (10 : ℝ) ≤ Real.exp (9 / 2) := by
      have he4 : (2 : ℝ) ^ 4 < Real.exp 4 := by
        rw [show (4 : ℝ) = ↑(4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [exp_one_gt_2718]
        exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      have he12 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.2 (by norm_num)
      rw [show (9 / 2 : ℝ) = 4 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith
    linarith
  have hdom : (κ⁻¹ - 1) / ((1 - θ₀) * discountH σ θ₀) ≤ lam := by
    rw [div_le_iff₀ (mul_pos (by norm_num [θ₀]) (by linarith))]
    dsimp [κ, θ₀, lam]; linarith
  have hcurv : (κ⁻¹ - 1) * |discountHDeriv σ 1| / (discountH σ θ₀) ^ 2 < lam := by
    have habs : |discountHDeriv σ 1| = σ / √(2 * π) := by
      rw [discountHDeriv_def]
      simpa using abs_of_pos (div_pos hσ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * π)))
    have hub : |discountHDeriv σ 1| < 1 := by
      rw [habs, div_lt_one (Real.sqrt_pos.2 (by positivity))]
      dsimp [σ]; linarith [sqrt_two_pi_gt]
    rw [div_lt_iff₀ (pow_pos (by linarith) 2)]
    dsimp [κ, lam]; nlinarith
  exact ⟨hσ, by norm_num [κ], by norm_num [κ], by norm_num [lam], by norm_num [θ₀],
    hlog, hdom, hcurv,
    propositionA_repaired hσ (by norm_num [κ]) (by norm_num [κ]) (by norm_num [lam])
      (by norm_num [θ₀]) hlog hdom hcurv⟩

/-- **Example 3 $\sigma = 2$ parameter mismatch check** (`lines 1006–1009`):
at $\sigma = 2, \lambda = 3.2, \theta_1 = 0.175 = 7/40$, $e^{-\lambda g(\theta_1)} > 2/3 > 0.594$,
so the printed $\kappa = 0.594$ on $[0, \theta_1)$ does not match $\sigma = 2$ (it matches
$\sigma = 4$, where $e^{-3.2 g(4, 0.175)} \approx 0.59385$). -/
theorem example3_sigma2_mismatch :
    let lam : ℝ := 16 / 5; let θ₁ : ℝ := 7 / 40; let κ₀ : ℝ := 594 / 1000
    (2 : ℝ) / 3 < Real.exp (-lam * discountG 2 θ₁) ∧ κ₀ < Real.exp (-lam * discountG 2 θ₁) := by
  intro lam θ₁ κ₀
  have hσ2 : (0 : ℝ) < 2 := by norm_num
  have hh0 : discountH 2 0 < 71 / 100 := by
    have heq : discountH 2 0 = discountH 4 (1 / 2) := by rw [discountH_def, discountH_def]; norm_num
    rw [heq]
    exact discountH_4_half_lt
  have hg_lt : discountG 2 θ₁ < θ₁ * (71 / 100) := by
    rw [discountG_def]
    have hmono := intervalIntegral.integral_mono_on (by norm_num [θ₁] : (0 : ℝ) ≤ θ₁)
      ((continuous_discountH 2).intervalIntegrable 0 θ₁) (intervalIntegrable_const (μ := volume))
      fun u hu ↦ (strictAnti_discountH hσ2).antitone hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans_lt (mul_lt_mul_of_pos_left hh0 (by norm_num [θ₁]))
  have hexp_lt : Real.exp (lam * discountG 2 θ₁) < 3 / 2 := by
    have hl : lam * discountG 2 θ₁ < 2 / 5 := by dsimp [lam, θ₁] at *; linarith
    have he25 : Real.exp (2 / 5) < 3 / 2 := by
      have h5 : Real.exp (2 / 5) ^ 5 < ((3 : ℝ) / 2) ^ 5 := by
        rw [← Real.exp_nat_mul]; norm_num
        have he1 := exp_one_lt_272
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      by_contra h
      push Not at h
      have hle := pow_le_pow_left₀ (by norm_num) h 5
      linarith
    exact (Real.exp_lt_exp.2 hl).trans he25
  have hgt : (2 : ℝ) / 3 < Real.exp (-lam * discountG 2 θ₁) := by
    rw [show -lam * discountG 2 θ₁ = -(lam * discountG 2 θ₁) by ring, Real.exp_neg,
      inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)]
    linarith
  exact ⟨hgt, by dsimp [κ₀]; linarith⟩

end Papers.arxiv_2210_11315
