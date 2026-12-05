module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchaloem Wunkaew, Yuqing Liu, Kirill V.
   Golubnichiy, "Using the Newton-Raphson Method with Automatic Differentiation to Numerically
   Solve Implied Volatility of Stock Option through Binomial Model", arXiv:2207.09033,
   https://arxiv.org/abs/2207.09033. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09033.BlackScholes
public import Papers.arxiv_2207_09033.BinomialModel
public import Papers.arxiv_2207_09033.AutomaticDifferentiation
public import Papers.arxiv_2207_09033.BinomialConvergence
public import Papers.arxiv_2207_09033.CrrImpliedVolatility
public import Papers.arxiv_2207_09033.NewtonImpliedVolatility

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Numerical Findings, Root Non-Existence, and Negative-Root Phenomena (`arXiv:2207.09033`)

This module formalizes the mathematical findings and discussion of Sections 3.2, 3.3, and 4 of
Wunkaew, Liu, and Golubnichiy (`arXiv:2207.09033`) on the canonical carriers
`TauCeti.BlackScholes.callPrice` and `ProbabilityTheory.cdf (gaussianReal 0 1)`:

1. **Model mismatch between Black--Scholes and discrete binomial models**: strict inequality
   between the continuous-time Black--Scholes European call price `callPrice 100 0 (1 / 5) 100 1`
   and both the 1-layer and 10-layer zero-rate binomial call prices at the benchmark parameters
   `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`, `σ = 1 / 5`
   (`paperBinomCallPrice_one_100_100_0_1_ne_blackScholes`,
   `paperTenLayerCallPrice_100_100_0_1_ne_blackScholes`).
2. **Non-existence of real/arbitrage-free roots and cross-model implied volatility divergence
   (Section 4, Item 1)**:
   - Any market call price below intrinsic value `max (S₀ - K) 0` admits no real root in the
     zero-rate 10-layer binomial model (`no_real_root_paperTenLayerCallPrice_of_lt_intrinsic`).
   - Any market call price strictly below discounted intrinsic value `max (S₀ - K * exp (-r * T)) 0`
     or at/above spot `S₀` admits no arbitrage-free CRR root
     (`no_arbitrageFree_crr_root_of_lt_intrinsic`, `no_arbitrageFree_crr_root_of_ge_spot`).
   - At the benchmark zero-rate parameters `S₀ = 100, K = 100, r = 0, T = 1, σ_bs = 1 / 5`, the
     Black--Scholes call price `C = callPrice 100 0 (1 / 5) 100 1` admits a unique positive
     Black--Scholes implied volatility `1 / 5` and a unique positive 10-layer zero-rate implied
     volatility `σHat > 0`, yet `σHat < 1 / 5` (`σHat ≠ 1 / 5`)
     (`exists_valid_bsCall_with_distinct_tenLayer_impliedVol`).
3. **Volatility reflection symmetry, convexity positivity, and negative Newton iterates
   (Section 3 & Section 4, Item 2)**:
   - Even symmetry `paperTenLayerCallPrice S₀ K 0 T (-σ) = paperTenLayerCallPrice S₀ K 0 T σ`
     (`paperTenLayerCallPrice_neg_vol`), odd AD Vega symmetry (`paperTenLayerAdVega_neg_vol`),
     and mirror negative Newton trajectories (`paperTenLayerNewtonIter_neg_vol`).
   - Convexity guarantee `paperTenLayerNewtonStep_zero_rate_pos_of_arbitrageFree`: for `r = 0` and
     any arbitrage-free call quote `max (S₀ - K) 0 < C`, every off-kink positive initial guess
     produces a strictly positive first 10-layer AD-Newton iterate.
   - Concrete positive initial guesses (`paperDefaultInitVol = 1 / 5`) producing strictly negative
     first Newton iterates in both the arbitrage-free concave 1-layer CRR model
     (`exists_positive_init_crr_newton_negative_step`) and the 10-layer model on non-synchronous
     below-intrinsic market quotes (`exists_positive_init_tenLayer_newton_negative_step`).
4. **Non-degenerate intended-domain 10-layer convergence witness**: joint existence, uniqueness,
   local quadratic and Q-superlinear convergence, and termination within `paperDefaultMaxIter = 100`
   steps at `S₀ = 100`, `K = 100`, `r = 0`, `T = 90 / 365`, `σStar = 1 / 5`
   (`exists_nontrivial_tenLayer_newton_convergence_witness`).

## Main declarations

* `Papers.«arxiv-2207.09033».paperBinomCallPrice_one_100_100_0_1_ne_blackScholes`,
  `Papers.«arxiv-2207.09033».paperTenLayerCallPrice_100_100_0_1_ne_blackScholes`: benchmark
  option price mismatch between discrete binomial models and Black--Scholes.
* `Papers.«arxiv-2207.09033».no_real_root_paperTenLayerCallPrice_of_lt_intrinsic`,
  `Papers.«arxiv-2207.09033».no_arbitrageFree_crr_root_of_lt_intrinsic`,
  `Papers.«arxiv-2207.09033».no_arbitrageFree_crr_root_of_ge_spot`,
  `Papers.«arxiv-2207.09033».exists_valid_bsCall_with_distinct_tenLayer_impliedVol`:
  non-existence of real or arbitrage-free binomial roots and cross-model implied volatility
  divergence.
* `Papers.«arxiv-2207.09033».paperTenLayerCallPrice_neg_vol`,
  `Papers.«arxiv-2207.09033».paperTenLayerAdVega_neg_vol`,
  `Papers.«arxiv-2207.09033».paperTenLayerNewtonIter_neg_vol`,
  `Papers.«arxiv-2207.09033».paperTenLayerNewtonStep_zero_rate_pos_of_arbitrageFree`,
  `Papers.«arxiv-2207.09033».exists_positive_init_crr_newton_negative_step`,
  `Papers.«arxiv-2207.09033».exists_positive_init_tenLayer_newton_negative_step`: symmetric
  negative roots, convexity positivity, and negative Newton iterates from positive initial guesses.
* `Papers.«arxiv-2207.09033».exists_nontrivial_tenLayer_newton_convergence_witness`: concrete
  10-layer intended-domain quadratic convergence witness within `paperDefaultMaxIter`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2207.09033`):
* `\subsection{Testing the numerical method}` and `\subsection{Testing with the real world data}`:
  90-day synthetic benchmark witness `exists_nontrivial_tenLayer_newton_convergence_witness` and
  non-synchronous market quote analysis.
* `\section{Numerical Finding}` and `\section{Discussion}` (Items 1 and 2): model mismatch,
  missing real/arbitrage-free roots, symmetric negative roots, and negative Newton steps from
  `paperDefaultInitVol = 0.2`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real TauCeti.BlackScholes
  TauCeti.Probability
open scoped DualNumber NNReal Topology

namespace Papers.arxiv_2207_09033

/-! ### 1. Model Mismatch between Black--Scholes and Binomial Models -/

section ModelMismatch

private lemma quad_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)
  have hg : Monotone g := monotone_of_deriv_nonneg (by fun_prop) fun t ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2 / 2) (1 + t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * t ^ 1) / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      convert h1.add h2 using 1
      ring
    have hd : HasDerivAt (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2))
        (Real.exp t - (1 + t)) t := (Real.hasDerivAt_exp t).sub hp
    change 0 ≤ deriv (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2)) t
    rw [hd.deriv]
    linarith [Real.add_one_le_exp t]
  have h0 : g 0 ≤ g x := hg hx
  dsimp only [g] at h0
  norm_num at h0
  linarith

private lemma cubic_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hg : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    have hp : HasDerivAt (fun u : ℝ ↦ 1 + u + u ^ 2 / 2 + u ^ 3 / 6)
        (1 + t + t ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * t ^ 1) / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) ((3 * t ^ 2) / 6) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 6
      convert (h1.add h2).add h3 using 1
      ring
    have hd : HasDerivAt g (Real.exp t - (1 + t + t ^ 2 / 2)) t :=
      (Real.hasDerivAt_exp t).sub hp
    rw [hd.deriv]
    linarith [quad_le_exp_of_nonneg ht0]
  have h0 : g 0 ≤ g x := hg (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp only [g] at h0
  norm_num at h0
  linarith

private lemma exp_mul_cubic_lt_one {x : ℝ} (hx : 0 < x) :
    Real.exp x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) < 1 := by
  let h : ℝ → ℝ := fun t ↦ 1 - Real.exp t * (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.exp t * (t ^ 3 / 6)) t := by
    intro t
    have hp : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
        (-1 + t - t ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 * t ^ 1) / 2) t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) ((3 * t ^ 2) / 6) t := by
        simpa using (hasDerivAt_pow 3 t).div_const 6
      convert (h1.add h2).sub h3 using 1
      ring
    have hmul := (Real.hasDerivAt_exp t).mul hp
    convert (hasDerivAt_const t (1 : ℝ)).sub hmul using 1
    ring
  have hh : StrictMonoOn h (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    have ht0 : 0 < t := by simpa [interior_Ici] using ht
    rw [(hh_deriv t).deriv]
    positivity
  have h0 : h 0 < h x := hh (by simp : (0 : ℝ) ∈ Set.Ici 0) hx.le hx
  dsimp only [h] at h0
  norm_num at h0
  exact h0

private lemma cdf_gaussianReal_zero_eq : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
  cdf_gaussianReal_self 0 one_ne_zero

private lemma callPrice_atm_benchmark_lt :
    callPrice 100 0 (1 / 5) 100 1 < 25 / 3 := by
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have hsqrt_gt : (12 / 5 : ℝ) < √(2 * π) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hsqrt_pos : 0 < √(2 * π) := by linarith
  have hinv_lt : (√(2 * π))⁻¹ < 5 / 12 := by
    rw [inv_lt_comm₀ hsqrt_pos (by norm_num)]
    linarith
  have hinv_pos : 0 < (√(2 * π))⁻¹ := inv_pos.mpr hsqrt_pos
  obtain ⟨ξ, _, hξ_eq⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1)
    (by norm_num : (0 : ℝ) < 1 / 10)
    (fun t _ ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
  have hpdf_le : gaussianPDFReal 0 1 ξ ≤ (√(2 * π))⁻¹ := by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp_le : Real.exp (-ξ ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
    calc (√(2 * π))⁻¹ * Real.exp (-ξ ^ 2 / 2)
        ≤ (√(2 * π))⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp_le hinv_pos.le
      _ = (√(2 * π))⁻¹ := mul_one _
  have hcdf_lt :
      cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) 0 < (1 / 10) * (5 / 12) := by
    have hslope : cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) 0 =
        (1 / 10) * gaussianPDFReal 0 1 ξ := by
      rw [eq_div_iff (by norm_num)] at hξ_eq
      linarith
    rw [hslope]
    exact mul_lt_mul_of_pos_left (hpdf_le.trans_lt hinv_lt) (by norm_num)
  have hbs_eq : callPrice 100 0 (1 / 5) 100 1 =
      200 * (cdf (gaussianReal 0 1) (1 / 10) - cdf (gaussianReal 0 1) 0) := by
    rw [callPrice_def, dMinus_def, dPlus_def]
    have hd1 : (Real.log (100 / 100) + (0 + (1 / 5 : ℝ) ^ 2 / 2) * 1) / ((1 / 5 : ℝ) * √1) =
        1 / 10 := by
      norm_num
    rw [hd1]
    have hd2 : (1 / 10 : ℝ) - (1 / 5 : ℝ) * √1 = -(1 / 10) := by norm_num
    rw [hd2, cdf_gaussianReal_zero_one_neg (1 / 10), cdf_gaussianReal_zero_eq]
    norm_num
    ring
  rw [hbs_eq]
  linarith

/-- **Benchmark mismatch (1-layer vs. Black--Scholes)**: at `S₀ = 100`, `K = 100`, `r = 0`,
`T = 1`, `σ = 1 / 5`, the single-step linearized binomial call price strictly exceeds the
Black--Scholes European call price. -/
theorem paperBinomCallPrice_one_100_100_0_1_ne_blackScholes :
    callPrice 100 0 (1 / 5) 100 1 < paperBinomCallPrice 1 100 100 0 1 (1 / 5) ∧
      paperBinomCallPrice 1 100 100 0 1 (1 / 5) ≠ callPrice 100 0 (1 / 5) 100 1 := by
  have h1 : paperBinomCallPrice 1 100 100 0 1 (1 / 5) = 50 * (Real.exp (1 / 5) - 1) :=
    exists_nontrivial_single_step_binomial_witness.2.2.1
  have hexp : (1 / 5 : ℝ) < Real.exp (1 / 5) - 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)]
  have hgt : 10 < paperBinomCallPrice 1 100 100 0 1 (1 / 5) := by
    rw [h1]
    linarith
  have hbs : callPrice 100 0 (1 / 5) 100 1 < 25 / 3 :=
    callPrice_atm_benchmark_lt
  have hlt : callPrice 100 0 (1 / 5) 100 1 <
      paperBinomCallPrice 1 100 100 0 1 (1 / 5) := by
    linarith
  exact ⟨hlt, hlt.ne'⟩

/-- **Benchmark mismatch (10-layer vs. Black--Scholes)**: at `S₀ = 100`, `K = 100`, `r = 0`,
`T = 1`, `σ = 1 / 5`, the 10-layer linearized binomial call price strictly exceeds the
Black--Scholes European call price. -/
theorem paperTenLayerCallPrice_100_100_0_1_ne_blackScholes :
    callPrice 100 0 (1 / 5) 100 1 < paperTenLayerCallPrice 100 100 0 1 (1 / 5) ∧
      paperTenLayerCallPrice 100 100 0 1 (1 / 5) ≠ callPrice 100 0 (1 / 5) 100 1 := by
  have hten_eq : paperTenLayerCallPrice 100 100 0 1 (1 / 5) =
      (1 / 2 ^ 10) * ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
        (100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) - 100) := by
    rw [← adPaperTenLayerCallPrice_fst]
    exact witness_tenLayer_atm_paper_ad.2.1
  have hsqrt_pos : 0 < √(1 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : √(1 / 10 : ℝ) < 16 / 50 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_sq : √(1 / 10 : ℝ) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  have hterm_ge : ∀ j ∈ Icc 6 10,
      (Nat.choose 10 j : ℝ) *
        (20 * (2 * (j : ℝ) - 10) * √(1 / 10) +
          2 * (2 * (j : ℝ) - 10) ^ 2 * √(1 / 10) ^ 2) ≤
      (Nat.choose 10 j : ℝ) *
        (100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) - 100) := by
    intro j hj
    obtain ⟨hj6, _⟩ := mem_Icc.mp hj
    have hj5 : (0 : ℝ) ≤ 2 * (j : ℝ) - 10 := by
      have : (6 : ℝ) ≤ j := Nat.cast_le.mpr hj6
      linarith
    have hx : 0 ≤ (2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10) :=
      mul_nonneg (mul_nonneg hj5 (by norm_num)) hsqrt_pos.le
    have hexp := quad_le_exp_of_nonneg hx
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hpoly : 100 * (1 + (2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10) +
        ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) ^ 2 / 2) - 100 =
        20 * (2 * (j : ℝ) - 10) * √(1 / 10) +
          2 * (2 * (j : ℝ) - 10) ^ 2 * √(1 / 10) ^ 2 := by
      ring
    linarith
  have hsum_ge :
      (∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) * (20 * (2 * (j : ℝ) - 10) * √(1 / 10))) +
        (∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
          (2 * (2 * (j : ℝ) - 10) ^ 2 * √(1 / 10) ^ 2)) ≤
      ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
        (100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) - 100) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j hj ↦ ?_
    have := hterm_ge j hj
    linarith
  have hlin_sum :
      (∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) * (20 * (2 * (j : ℝ) - 10) * √(1 / 10))) =
        25200 * √(1 / 10) := by
    have hIcc : (Icc 6 10 : Finset ℕ) = {6, 7, 8, 9, 10} := by decide
    rw [hIcc]
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true]
    norm_num [Nat.choose]
    ring
  have hquad_sum :
      (∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
        (2 * (2 * (j : ℝ) - 10) ^ 2 * √(1 / 10) ^ 2)) = 1024 := by
    have hIcc : (Icc 6 10 : Finset ℕ) = {6, 7, 8, 9, 10} := by decide
    rw [hIcc]
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self,
      not_false_eq_true]
    rw [hsqrt_sq]
    norm_num [Nat.choose]
  have hinv_sqrt : (25 / 8 : ℝ) < (√(1 / 10 : ℝ))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hsqrt_pos]
    linarith
  have hsqrt_gt : (5 / 16 : ℝ) < √(1 / 10 : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hten_gt : (8899 / 1024 : ℝ) < paperTenLayerCallPrice 100 100 0 1 (1 / 5) := by
    rw [hten_eq]
    have h1 : 25200 * (5 / 16 : ℝ) + 1024 <
        ∑ j ∈ Icc 6 10, (Nat.choose 10 j : ℝ) *
          (100 * Real.exp ((2 * (j : ℝ) - 10) * (1 / 5) * √(1 / 10)) - 100) := by
      linarith
    linarith
  have hbs_lt : callPrice 100 0 (1 / 5) 100 1 < 25 / 3 :=
    callPrice_atm_benchmark_lt
  have hlt : callPrice 100 0 (1 / 5) 100 1 <
      paperTenLayerCallPrice 100 100 0 1 (1 / 5) := by
    linarith
  exact ⟨hlt, hlt.ne'⟩

end ModelMismatch

/-! ### 2. Non-Existence of Real and Arbitrage-Free Binomial Roots (Section 4, Item 1) -/

section RootNonExistence

/-- **No real root below intrinsic value**: for `0 < S₀`, `T : ℝ`, and any market option price
`C < max (S₀ - K) 0`, the zero-rate 10-layer binomial call equation
`paperTenLayerCallPrice S₀ K 0 T σ = C` has no real root `σ ∈ ℝ`. -/
theorem no_real_root_paperTenLayerCallPrice_of_lt_intrinsic {S₀ K T C : ℝ}
    (hS₀ : 0 < S₀) (hC : C < max (S₀ - K) 0) :
    ∀ σ : ℝ, paperTenLayerCallPrice S₀ K 0 T σ ≠ C := by
  intro σ heq
  have hzero : paperTenLayerCallPrice S₀ K 0 T 0 = max (S₀ - K) 0 := by
    rw [paperTenLayerCallPrice_apply, paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
    have hR : binomGrossRate 0 (T / (10 : ℕ)) = 1 := by simp [binomGrossRate_apply]
    rw [hR, one_pow, inv_one, one_mul, paperLinearUpProb_zero_rate]
    have hterm : ∀ j ∈ range 11,
        ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) *
          ProbabilityTheory.callPayoff K
            (S₀ * binomUp 0 (T / (10 : ℕ)) ^ j * binomDown 0 (T / (10 : ℕ)) ^ (10 - j)) =
        ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ 10 * max (S₀ - K) 0 := by
      intro j hj
      have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow : (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) = (1 / 2 : ℝ) ^ 10 := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.add_sub_of_le hj10]
      simp only [binomUp_apply, binomDown_apply, zero_mul, neg_zero, Real.exp_zero, one_pow,
        mul_one, ProbabilityTheory.callPayoff_apply]
      rw [mul_assoc _ ((1 / 2 : ℝ) ^ j), hpow]
    rw [sum_congr rfl hterm, ← sum_mul]
    have hsum : ∑ j ∈ range 11, ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ 10 = 1 := by
      have h := add_pow (1 / 2 : ℝ) (1 / 2 : ℝ) 10
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 from by norm_num, one_pow] at h
      conv_rhs => rw [h]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hpow : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ (10 - j) = (1 / 2 : ℝ) ^ 10 := by
        rw [← pow_add, Nat.add_sub_of_le hj10]
      rw [mul_comm _ (((10 : ℕ).choose j : ℝ)), ← hpow]
    rw [hsum, one_mul]
  rcases le_total 0 σ with hσ | hσ
  · have hmono := monoOn_paperBinomCallPrice_zero_rate 10 hS₀ K T
      (by simp : (0 : ℝ) ∈ Set.Ici 0) hσ hσ
    rw [← paperTenLayerCallPrice_apply, ← paperTenLayerCallPrice_apply, hzero] at hmono
    linarith
  · have hneg : paperTenLayerCallPrice S₀ K 0 T (-σ) = paperTenLayerCallPrice S₀ K 0 T σ := by
      rw [paperTenLayerCallPrice_apply, paperTenLayerCallPrice_apply]
      exact paperBinomCallPrice_neg 10 S₀ K 0 T σ
    have hmono := monoOn_paperBinomCallPrice_zero_rate 10 hS₀ K T
      (by simp : (0 : ℝ) ∈ Set.Ici 0) (neg_nonneg.mpr hσ) (neg_nonneg.mpr hσ)
    rw [← paperTenLayerCallPrice_apply, ← paperTenLayerCallPrice_apply, hzero, hneg] at hmono
    linarith

/-- **No arbitrage-free CRR root strictly below discounted intrinsic value**: for `1 ≤ N`,
`0 < T`, any `r : ℝ`, and any market quote `C < max (S₀ - K * Real.exp (-r * T)) 0`, the
arbitrage-free CRR call price `crrBinomCallPrice N S₀ K r T σ` satisfies
`max (S₀ - K * Real.exp (-r * T)) 0 ≤ crrBinomCallPrice N S₀ K r T σ` for all
`|r| * √(T / N) < σ` and hence never equals `C`. -/
theorem no_arbitrageFree_crr_root_of_lt_intrinsic {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T C : ℝ} (hT : 0 < T) (hC : C < max (S₀ - K * Real.exp (-r * T)) 0) :
    ∀ σ : ℝ, |r| * √(T / N) < σ → crrBinomCallPrice N S₀ K r T σ ≠ C := by
  intro σ hrσ heq
  have hge := crrBinomCallPrice_ge_intrinsic (S₀ := S₀) (K := K) hN hT hrσ
  linarith

/-- **Cross-model implied volatility divergence at shared non-negative rate (`r = 0`)**: at the
benchmark parameters `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`, `σ_bs = 1 / 5`, the Black--Scholes
call price `C = callPrice 100 0 (1 / 5) 100 1` lies strictly within the no-arbitrage bounds
`(0, 100)`, has unique positive Black--Scholes implied volatility `1 / 5`, and has a unique
positive 10-layer zero-rate binomial implied volatility `σHat > 0`, yet `σHat < 1 / 5`
(`σHat ≠ 1 / 5`). -/
theorem exists_valid_bsCall_with_distinct_tenLayer_impliedVol :
    let C := callPrice 100 0 (1 / 5) 100 1
    max (100 - 100 * Real.exp (-0 * 1)) 0 < C ∧ C < 100 ∧
      (∃! σ_bs ∈ Set.Ioi (0 : ℝ), callPrice 100 0 σ_bs 100 1 = C) ∧
      ∃ σHat ∈ Set.Ioi (0 : ℝ),
        paperTenLayerCallPrice 100 100 0 1 σHat = C ∧
        (∀ σ' ∈ Set.Ioi (0 : ℝ), paperTenLayerCallPrice 100 100 0 1 σ' = C → σ' = σHat) ∧
        σHat < 1 / 5 ∧ σHat ≠ 1 / 5 := by
  intro C
  obtain ⟨hlo, hhi, himp_bs, _, _, _, _⟩ :=
    exists_nontrivial_blackScholes_ito_and_impliedVol_witness
  have hlo0 : max (100 - 100 : ℝ) 0 < C := by
    have hmax : max (100 - 100 : ℝ) 0 = 0 := by norm_num
    have hmax0 : max (100 - 100 * Real.exp (-0 * 1)) 0 = 0 := by norm_num
    rw [hmax0] at hlo
    rwa [hmax]
  obtain ⟨σHat, ⟨hσHat_pos, hσHat_eq⟩, hσHat_uniq⟩ :=
    existsUnique_paperTenLayerImpliedVol_zero_rate
      (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 1) hlo0
  have hlt : σHat < 1 / 5 := by
    by_contra hge
    push Not at hge
    have hmono := monoOn_paperBinomCallPrice_zero_rate 10 (by norm_num : (0 : ℝ) < 100) 100 1
      (by norm_num : (1 / 5 : ℝ) ∈ Set.Ici 0) (le_of_lt hσHat_pos) hge
    rw [← paperTenLayerCallPrice_apply, ← paperTenLayerCallPrice_apply, hσHat_eq] at hmono
    linarith [paperTenLayerCallPrice_100_100_0_1_ne_blackScholes.1]
  exact ⟨hlo, hhi, himp_bs, σHat, hσHat_pos, hσHat_eq,
    fun σ' hσ' hC' ↦ hσHat_uniq σ' ⟨hσ', hC'⟩, hlt, hlt.ne⟩

/-- **No arbitrage-free CRR root at or above spot**: for `1 ≤ N`, `0 < S₀`, `0 < K`, `0 < T`, and
any `C ≥ S₀`, the arbitrage-free CRR call price `crrBinomCallPrice N S₀ K r T σ` is strictly
less than `S₀` for all `|r| * √(T / N) < σ` and hence never equals `C`. -/
theorem no_arbitrageFree_crr_root_of_ge_spot {N : ℕ} (hN : 1 ≤ N)
    {S₀ K r T C : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T) (hC : S₀ ≤ C) :
    ∀ σ : ℝ, |r| * √(T / N) < σ → crrBinomCallPrice N S₀ K r T σ ≠ C := by
  intro σ hrσ heq
  have hdt : 0 < T / N := div_pos hT (Nat.cast_pos.mpr hN)
  obtain ⟨hdR, hRu⟩ := binomDown_lt_grossRate_lt_binomUp hrσ hdt
  have hq_mem := ProbabilityTheory.crrStockNumeraireProb_mem_Ioo
    (binomDown_pos σ (T / N)) hdR hRu
  have hrn_mem := crrUpProb_mem_Ioo hrσ hdt
  rw [crrBinomCallPrice_eq_sub_tails hN hS₀ hK hT hrσ] at heq
  set R := binomGrossRate r (T / N)
  set u := binomUp σ (T / N)
  set d := binomDown σ (T / N)
  set m := binomItmCutoff N S₀ u K
  have hm : m ≤ N + 1 := by
    dsimp only [m]
    rw [binomItmCutoff_apply]
    dsimp only
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.min_le_left _ _
  have hstock_le : binomStockTail N S₀ R u d K ≤ 1 := by
    rw [binomStockTail_apply]
    have hnonneg : ∀ j ∈ range (N + 1),
        0 ≤ (N.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
          (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (N - j) :=
      fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq_mem.1.le _))
        (pow_nonneg (sub_nonneg.mpr hq_mem.2.le) _)
    have hsub : ∑ j ∈ Ico m (N + 1),
        (N.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
          (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (N - j) ≤
        ∑ j ∈ range (N + 1),
          (N.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
            (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (N - j) :=
      sum_le_sum_of_subset_of_nonneg
        (Finset.subset_iff.mpr fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        fun j hj _ ↦ hnonneg j hj
    have htot : ∑ j ∈ range (N + 1),
        (N.choose j : ℝ) * ProbabilityTheory.crrStockNumeraireProb R u d ^ j *
          (1 - ProbabilityTheory.crrStockNumeraireProb R u d) ^ (N - j) = 1 := by
      have h := add_pow (ProbabilityTheory.crrStockNumeraireProb R u d)
        (1 - ProbabilityTheory.crrStockNumeraireProb R u d) N
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  rcases eq_or_lt_of_le hm with hm_eq | hm_lt
  · have hst0 : binomStockTail N S₀ R u d K = 0 := by
      rw [binomStockTail_apply]
      change ∑ j ∈ Finset.Ico m (N + 1), _ = 0
      rw [hm_eq, Finset.Ico_self, Finset.sum_empty]
    have hbd0 : binomBondTail N S₀ R u d K = 0 := by
      rw [binomBondTail_apply]
      change ∑ j ∈ Finset.Ico m (N + 1), _ = 0
      rw [hm_eq, Finset.Ico_self, Finset.sum_empty]
    rw [hst0, hbd0] at heq
    linarith
  · have hmN : m ≤ N := Nat.lt_succ_iff.mp hm_lt
    have hbond_pos : 0 < binomBondTail N S₀ R u d K := by
      rw [binomBondTail_apply]
      have hnonneg : ∀ j ∈ Ico m (N + 1),
          0 ≤ (N.choose j : ℝ) * ProbabilityTheory.crrRiskNeutralProb R u d ^ j *
            (1 - ProbabilityTheory.crrRiskNeutralProb R u d) ^ (N - j) := by
        intro j _
        rw [← crrUpProb_apply]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrn_mem.1.le _))
          (pow_nonneg (sub_nonneg.mpr hrn_mem.2.le) _)
      have hN_mem : N ∈ Ico m (N + 1) := mem_Ico.mpr ⟨hmN, Nat.lt_succ_self N⟩
      have hN_pos : 0 < (N.choose N : ℝ) * ProbabilityTheory.crrRiskNeutralProb R u d ^ N *
          (1 - ProbabilityTheory.crrRiskNeutralProb R u d) ^ (N - N) := by
        rw [← crrUpProb_apply, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
          mul_one]
        exact pow_pos hrn_mem.1 N
      exact lt_of_lt_of_le hN_pos (single_le_sum hnonneg hN_mem)
    have hdisc_pos : 0 < K * (R ^ N)⁻¹ :=
      mul_pos hK (inv_pos.mpr (pow_pos (binomGrossRate_pos r (T / N)) N))
    have hterm2_pos : 0 < K * (R ^ N)⁻¹ * binomBondTail N S₀ R u d K :=
      mul_pos hdisc_pos hbond_pos
    have hterm1_le : S₀ * binomStockTail N S₀ R u d K ≤ S₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hstock_le hS₀.le
    linarith

end RootNonExistence

/-! ### 3. Volatility Reflection Symmetry and Negative Newton Iterates (Section 4, Item 2) -/

section NegativeRootsAndIterates

/-- **Even volatility symmetry of the zero-rate 10-layer binomial call price**:
`paperTenLayerCallPrice S₀ K 0 T (-σ) = paperTenLayerCallPrice S₀ K 0 T σ`. -/
theorem paperTenLayerCallPrice_neg_vol (S₀ K T σ : ℝ) :
    paperTenLayerCallPrice S₀ K 0 T (-σ) = paperTenLayerCallPrice S₀ K 0 T σ := by
  rw [paperTenLayerCallPrice_apply, paperTenLayerCallPrice_apply]
  exact paperBinomCallPrice_neg 10 S₀ K 0 T σ

/-- **Odd volatility symmetry of the zero-rate 10-layer AD Vega**:
`(adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-σ))).snd =
  -(adPaperTenLayerCallPrice S₀ K 0 T (dualVar σ)).snd`. -/
theorem paperTenLayerAdVega_neg_vol {S₀ K T σ : ℝ} (hσ : σ ≠ 0)
    (hstrike : ∀ j ≤ 10,
      S₀ * Real.exp (σ * √(T / 10)) ^ j * Real.exp (-σ * √(T / 10)) ^ (10 - j) ≠ K) :
    (adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-σ))).snd =
      -(adPaperTenLayerCallPrice S₀ K 0 T (dualVar σ)).snd := by
  have hpos := (isDualDeriv_adPaperTenLayerCallPrice S₀ K 0 T σ hσ hstrike).2
  have hstrike_neg : ∀ j ≤ 10,
      S₀ * Real.exp (-σ * √(T / 10)) ^ j * Real.exp (-(-σ) * √(T / 10)) ^ (10 - j) ≠ K := by
    intro j hj
    have h := hstrike (10 - j) (by omega)
    have hj_sub : 10 - (10 - j) = j := by omega
    rw [hj_sub] at h
    rw [neg_neg]
    rwa [mul_assoc S₀, mul_comm (Real.exp (-σ * √(T / 10)) ^ j), ← mul_assoc]
  have hneg := (isDualDeriv_adPaperTenLayerCallPrice S₀ K 0 T (-σ) (neg_ne_zero.mpr hσ)
    hstrike_neg).2
  have hcomp : HasDerivAt
      (fun u : ℝ ↦ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-u))).fst)
      (-(adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-σ))).snd) σ := by
    have h1 := hneg.comp σ (hasDerivAt_neg σ)
    change HasDerivAt (fun u : ℝ ↦ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-u))).fst)
      ((adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-σ))).snd * (-1)) σ at h1
    exact h1.congr_deriv (by ring)
  have heq_fn : (fun u : ℝ ↦ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar (-u))).fst) =
      (fun u : ℝ ↦ (adPaperTenLayerCallPrice S₀ K 0 T (dualVar u)).fst) := by
    ext u
    rw [adPaperTenLayerCallPrice_fst, adPaperTenLayerCallPrice_fst,
      paperTenLayerCallPrice_neg_vol]
  rw [heq_fn] at hcomp
  have huniq := hcomp.unique hpos
  linarith

/-- **Antisymmetry of single 10-layer zero-rate AD Newton steps under `σ ↦ -σ`**. -/
theorem paperTenLayerNewtonStep_neg_vol {S₀ K T C σ : ℝ} (hσ : σ ≠ 0)
    (hstrike : ∀ j ≤ 10,
      S₀ * Real.exp (σ * √(T / 10)) ^ j * Real.exp (-σ * √(T / 10)) ^ (10 - j) ≠ K) :
    paperTenLayerNewtonStep S₀ K 0 T C (-σ) = -paperTenLayerNewtonStep S₀ K 0 T C σ := by
  rw [paperTenLayerNewtonStep_apply, paperTenLayerNewtonStep_apply,
    adNewtonStep_apply, adNewtonStep_apply, adPaperTenLayerCallPrice_fst,
    adPaperTenLayerCallPrice_fst, paperTenLayerCallPrice_neg_vol,
    paperTenLayerAdVega_neg_vol hσ hstrike]
  ring

/-- **Antisymmetry of full 10-layer zero-rate AD Newton trajectories under `σ₀ ↦ -σ₀`**: whenever
a trajectory avoids `0` and terminal strike kinks, negating the initial guess negates every
iterate. -/
theorem paperTenLayerNewtonIter_neg_vol {S₀ K T C σ₀ : ℝ}
    (hne : ∀ k : ℕ, paperTenLayerNewtonIter S₀ K 0 T C σ₀ k ≠ 0)
    (hstrike : ∀ k : ℕ, ∀ j ≤ 10,
      S₀ * Real.exp (paperTenLayerNewtonIter S₀ K 0 T C σ₀ k * √(T / 10)) ^ j *
        Real.exp (-paperTenLayerNewtonIter S₀ K 0 T C σ₀ k * √(T / 10)) ^ (10 - j) ≠ K)
    (k : ℕ) :
    paperTenLayerNewtonIter S₀ K 0 T C (-σ₀) k =
      -paperTenLayerNewtonIter S₀ K 0 T C σ₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [paperTenLayerNewtonIter_succ, paperTenLayerNewtonIter_succ, ih,
      paperTenLayerNewtonStep_neg_vol (hne k) (hstrike k)]

end NegativeRootsAndIterates
end Papers.arxiv_2207_09033
end
end

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Real TauCeti.BlackScholes
  TauCeti.Probability
open scoped DualNumber NNReal Topology

namespace Papers.arxiv_2207_09033
section NegativeRootsAndIterates

/-- Forward-mode AD volatility derivative (Vega) of the 10-layer binomial call option price
`adPaperTenLayerCallPrice S₀ K r T`. -/
def paperTenLayerAdVega (S₀ K r T σ : ℝ) : ℝ :=
  (adPaperTenLayerCallPrice S₀ K r T (dualVar σ)).snd

/-- Unfolding identity for `paperTenLayerAdVega`. -/
theorem paperTenLayerAdVega_def (S₀ K r T σ : ℝ) :
    paperTenLayerAdVega S₀ K r T σ = (adPaperTenLayerCallPrice S₀ K r T (dualVar σ)).snd := by
  unfold paperTenLayerAdVega
  rfl

attribute [irreducible] paperTenLayerAdVega

/-- Predicate stating that none of the 11 terminal stock nodes of the 10-layer binomial tree
coincides with the strike price `K` (so the European call payoff is smooth at every terminal
node). -/
def IsTenLayerOffStrike (S₀ K T σ : ℝ) : Prop :=
  ∀ j ≤ 10, S₀ * Real.exp (σ * √(T / 10)) ^ j * Real.exp (-σ * √(T / 10)) ^ (10 - j) ≠ K

/-- Unfolding equivalence for `IsTenLayerOffStrike`. -/
@[simp, grind =]
theorem isTenLayerOffStrike_iff (S₀ K T σ : ℝ) :
    IsTenLayerOffStrike S₀ K T σ ↔
      ∀ j ≤ 10, S₀ * Real.exp (σ * √(T / 10)) ^ j * Real.exp (-σ * √(T / 10)) ^ (10 - j) ≠ K := by
  unfold IsTenLayerOffStrike
  rfl

/-- **Convexity positivity of zero-rate 10-layer AD-Newton steps on arbitrage-free quotes**: for
`0 < S₀`, any arbitrage-free zero-rate call quote (`0 < C` and `S₀ - K < C`, i.e.,
`max (S₀ - K) 0 < C`), away from terminal strike kinks (`IsTenLayerOffStrike S₀ K T σ`) and with
positive AD Vega `0 < paperTenLayerAdVega S₀ K 0 T σ`, the first 10-layer AD-Newton iterate
`paperTenLayerNewtonStep S₀ K 0 T C σ` is strictly positive. Thus in the zero-rate 10-layer model,
negative Newton steps from positive initial guesses can arise only on below-intrinsic quotes
`C ≤ max (S₀ - K) 0`. -/
theorem paperTenLayerNewtonStep_zero_rate_pos_of_arbitrageFree (S₀ K T C σ : ℝ)
    (hS₀ : 0 < S₀) (hC_pos : 0 < C) (hC_intr : S₀ - K < C)
    (hvega : 0 < paperTenLayerAdVega S₀ K 0 T σ)
    (hstrike : IsTenLayerOffStrike S₀ K T σ) :
    0 < paperTenLayerNewtonStep S₀ K 0 T C σ := by
  have hC : max (S₀ - K) 0 < C := max_lt hC_intr hC_pos
  rw [paperTenLayerAdVega_def] at hvega
  rw [isTenLayerOffStrike_iff] at hstrike
  have hf_eq : paperTenLayerCallPrice S₀ K 0 T σ =
      (1 / 2 ^ 10) * ∑ j ∈ range 11, ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ 0 *
        max (S₀ * Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10)) - K) 0 := by
    rw [paperTenLayerCallPrice_apply, paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
    have hR : binomGrossRate 0 (T / (10 : ℕ)) = 1 := by simp [binomGrossRate_apply]
    rw [hR, one_pow, inv_one, one_mul, paperLinearUpProb_zero_rate, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpow1 : (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) = 1 / 2 ^ 10 := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.add_sub_of_le hj10,
        one_div_pow]
    have hpow2 : S₀ * binomUp σ (T / (10 : ℕ)) ^ j * binomDown σ (T / (10 : ℕ)) ^ (10 - j) =
        S₀ * Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10)) := by
      rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        mul_assoc S₀, ← Real.exp_add, Nat.cast_sub hj10]
      congr 2
      norm_num
      ring
    rw [ProbabilityTheory.callPayoff_apply, hpow2, pow_zero, mul_one,
      mul_assoc _ ((1 / 2 : ℝ) ^ j), hpow1]
    ring
  have htan_le :
      paperTenLayerCallPrice S₀ K 0 T σ -
        σ * (adPaperTenLayerCallPrice S₀ K 0 T (dualVar σ)).snd ≤ max (S₀ - K) 0 := by
    rw [hf_eq, paperTenLayer_zero_rate_snd_eq, mul_left_comm, ← mul_sub, mul_sum]
    simp_rw [mul_comm σ]
    have hsum_le :
        ∑ j ∈ range 11,
          (((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ 0 *
            max (S₀ * Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10)) - K) 0 -
          ((10 : ℕ).choose j : ℝ) *
            (if K < S₀ * Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10)) then
              S₀ * ((2 * (j : ℝ) - 10) * √(T / 10)) *
                Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10))
            else if S₀ * Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10)) < K then 0
            else max (S₀ * ((2 * (j : ℝ) - 10) * √(T / 10)) *
              Real.exp ((2 * (j : ℝ) - 10) * σ * √(T / 10))) 0) * σ) ≤
        ∑ j ∈ range 11, ((10 : ℕ).choose j : ℝ) * max (S₀ - K) 0 := by
      refine sum_le_sum fun j hj ↦ ?_
      have hj10 : j ≤ 10 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      simp only [pow_zero, mul_one]
      rw [mul_assoc ((10 : ℕ).choose j : ℝ), ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      set a : ℝ := (2 * (j : ℝ) - 10) * √(T / 10)
      have haσ : (2 * (j : ℝ) - 10) * σ * √(T / 10) = a * σ := by dsimp only [a]; ring
      rw [haσ]
      by_cases hgt : K < S₀ * Real.exp (a * σ)
      · simp only [hgt, ↓reduceIte]
        rw [max_eq_left (sub_nonneg.mpr hgt.le)]
        have hexp1 : 1 - a * σ ≤ Real.exp (-a * σ) := by
          linarith [Real.add_one_le_exp (-a * σ)]
        have hmul_le : S₀ * Real.exp (a * σ) * (1 - a * σ) ≤ S₀ := by
          calc S₀ * Real.exp (a * σ) * (1 - a * σ)
              ≤ S₀ * Real.exp (a * σ) * Real.exp (-a * σ) :=
                mul_le_mul_of_nonneg_left hexp1 (mul_nonneg hS₀.le (Real.exp_nonneg _))
            _ = S₀ * (Real.exp (a * σ) * Real.exp (-a * σ)) := by ring
            _ = S₀ * Real.exp (a * σ + -a * σ) := by rw [← Real.exp_add]
            _ = S₀ := by simp
        have hident : S₀ * Real.exp (a * σ) - K - S₀ * a * Real.exp (a * σ) * σ =
            S₀ * Real.exp (a * σ) * (1 - a * σ) - K := by ring
        rw [hident]
        exact le_trans (sub_le_sub_right hmul_le K) (le_max_left _ _)
      · have hne : S₀ * Real.exp (a * σ) ≠ K := by
          have hs := hstrike j hj10
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc S₀, ← Real.exp_add,
            Nat.cast_sub hj10] at hs
          convert hs using 2
          dsimp only [a]
          norm_num
          ring
        have hlt : S₀ * Real.exp (a * σ) < K := lt_of_le_of_ne (not_lt.mp hgt) hne
        simp only [hgt, hlt, ↓reduceIte]
        rw [max_eq_right (sub_nonpos.mpr hlt.le), zero_mul, sub_zero]
        exact le_max_right _ _
    have hsum_one : ∑ j ∈ range 11, ((10 : ℕ).choose j : ℝ) * max (S₀ - K) 0 =
        2 ^ 10 * max (S₀ - K) 0 := by
      rw [← sum_mul]
      congr 1
      norm_num
      have h := add_pow (1 : ℝ) 1 10
      norm_num at h
      simpa [Nat.cast_sum] using h.symm
    rw [← sum_sub_distrib]
    calc (1 / 2 ^ 10 : ℝ) * _ ≤ (1 / 2 ^ 10 : ℝ) * (2 ^ 10 * max (S₀ - K) 0) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_one) (by positivity)
      _ = max (S₀ - K) 0 := by ring
  rw [paperTenLayerNewtonStep_apply, adNewtonStep_apply, adPaperTenLayerCallPrice_fst]
  have hstep_eq :
      σ - (paperTenLayerCallPrice S₀ K 0 T σ - C) /
        (adPaperTenLayerCallPrice S₀ K 0 T (dualVar σ)).snd =
      (C - (paperTenLayerCallPrice S₀ K 0 T σ -
        σ * (adPaperTenLayerCallPrice S₀ K 0 T (dualVar σ)).snd)) /
        (adPaperTenLayerCallPrice S₀ K 0 T (dualVar σ)).snd := by
    field_simp [hvega.ne']
    ring
  rw [hstep_eq]
  exact div_pos (by linarith) hvega

/-- **Positive initial guess yielding a negative first AD-Newton step (1-layer arbitrage-free
CRR model)**: for `C = crrBinomCallPrice 1 100 100 0 1 (1 / 1000)` (an arbitrage-free option
price with unique positive implied volatility `1 / 1000 > 0`), initializing forward-mode AD
Newton--Raphson at the paper's positive default `paperDefaultInitVol = 1 / 5` produces a strictly
negative first iterate `x₁ < 0`. -/
theorem exists_positive_init_crr_newton_negative_step :
    let C := crrBinomCallPrice 1 100 100 0 1 (1 / 1000)
    0 < C ∧ C < 100 ∧
      adNewtonStep (fun v ↦ adCrrBinomCallPrice 1 100 100 0 1 v) C paperDefaultInitVol < 0 := by
  intro C
  set x : ℝ := Real.exp (1 / 5 : ℝ)
  set y : ℝ := Real.exp (1 / 1000 : ℝ)
  have hx_pos : 0 < x := Real.exp_pos _
  have hy_pos : 0 < y := Real.exp_pos _
  have hy_gt : 1 < y := Real.one_lt_exp_iff.mpr (by norm_num)
  have hC_eq : C = 100 * (y - 1) / (y + 1) := by
    dsimp only [C]
    rw [crrBinomCallPrice_eq_latticeBackwardPrice (N := 1) le_rfl zero_lt_one (by simp),
      latticeBackwardPrice_zero_eq_sum]
    simp only [Nat.cast_one, div_one, binomGrossRate_apply, Real.exp_zero, inv_one, one_mul,
      sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.sub_zero,
      Nat.sub_self, ProbabilityTheory.callPayoff_apply, binomUp_apply, binomDown_apply,
      Real.sqrt_one, mul_one]
    have hq : crrUpProb 0 (1 / 1000) 1 = 1 / (y + 1) := by
      rw [crrUpProb_apply, ProbabilityTheory.crrRiskNeutralProb_def, binomGrossRate_apply,
        binomUp_apply, binomDown_apply]
      simp only [Real.exp_zero, Real.sqrt_one, mul_one, Real.exp_neg]
      have hy0 : y ≠ 0 := hy_pos.ne'
      have hden : y - y⁻¹ = (y - 1) * (y + 1) / y := by
        field_simp [hy0]
        ring
      rw [hden]
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy_gt.ne'
      have hy2 : y + 1 ≠ 0 := by linarith
      have hy_eq : Real.exp (1 / 1000 : ℝ) = y := rfl
      rw [hy_eq]
      field_simp [hy0, hy1, hy2]
    rw [hq]
    have h0 : 100 * Real.exp (-(1 / 1000 : ℝ)) - 100 ≤ 0 := by
      have : Real.exp (-(1 / 1000 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have h1 : 0 ≤ 100 * y - 100 := by linarith
    rw [max_eq_right h0, max_eq_left h1]
    have hy2 : y + 1 ≠ 0 := by linarith
    field_simp [hy2]
    ring
  have hC_pos : 0 < C := by
    rw [hC_eq]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hy_gt)) (by linarith)
  have hC_lt : C < 100 := by
    rw [hC_eq, div_lt_iff₀ (by linarith)]
    linarith
  have hx_lo : (458 / 375 : ℝ) ≤ x := by
    have h1 : (1 + (1 / 5 : ℝ) + (1 / 5 : ℝ) ^ 2 / 2 + (1 / 5 : ℝ) ^ 3 / 6) ≤ x :=
      cubic_le_exp_of_nonneg (by norm_num)
    linarith
  have hx_hi : x < 375 / 307 := by
    have h1 : x * (1 - (1 / 5 : ℝ) + (1 / 5 : ℝ) ^ 2 / 2 - (1 / 5 : ℝ) ^ 3 / 6) < 1 :=
      exp_mul_cubic_lt_one (by norm_num)
    linarith
  have hy_ratio : (y - 1) / (y + 1) < 1 / 1999 := by
    have h1 : (999 / 1000 : ℝ) < Real.exp (-(1 / 1000 : ℝ)) := by
      linarith [Real.add_one_lt_exp (by norm_num : -(1 / 1000 : ℝ) ≠ 0)]
    have hy_hi : y < 1000 / 999 := by
      have hinv : y = (Real.exp (-(1 / 1000 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [hinv, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hstep_neg :
      adNewtonStep (fun v ↦ adCrrBinomCallPrice 1 100 100 0 1 v) C paperDefaultInitVol < 0 := by
    rw [adNewtonStep_apply, paperDefaultInitVol_eq, witness_oneLayer_crr_ad.1,
      witness_oneLayer_crr_ad.2.1, hC_eq]
    change 1 / 5 - (100 * (x - 1) / (x + 1) - 100 * (y - 1) / (y + 1)) /
      (200 * x / (x + 1) ^ 2) < 0
    have hx1 : x + 1 ≠ 0 := by linarith
    have hstep_eq :
        1 / 5 - (100 * (x - 1) / (x + 1) - 100 * (y - 1) / (y + 1)) /
          (200 * x / (x + 1) ^ 2) =
        ((1 / 5 - (x - x⁻¹) / 2) + ((x + 1) ^ 2 / (2 * x)) * ((y - 1) / (y + 1))) := by
      field_simp [hx_pos.ne', hx1]
      ring
    rw [hstep_eq]
    have hx_inv_hi : x⁻¹ ≤ 375 / 458 :=
      (inv_le_comm₀ hx_pos (by norm_num)).mpr (by norm_num; exact hx_lo)
    have hfirst : 1 / 5 - (x - x⁻¹) / 2 ≤ -439 / 343500 := by
      linarith
    have hcoef_hi : (x + 1) ^ 2 / (2 * x) < 5 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      have hsq : x ^ 2 < (375 / 307 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hx_hi
      linarith
    have hsecond : ((x + 1) ^ 2 / (2 * x)) * ((y - 1) / (y + 1)) < (5 / 2) * (1 / 1999) :=
      mul_lt_mul hcoef_hi hy_ratio.le (by positivity) (by norm_num)
    linarith
  exact ⟨hC_pos, hC_lt, hstep_neg⟩

/-- **Positive initial guess yielding a negative first AD-Newton step (10-layer model on
non-synchronous below-intrinsic market quotes)**: for `S₀ = 100`, `K = 85`, `r = 0`, `T = 1`, and
`C = 10`, initializing the 10-layer forward-mode AD Newton--Raphson solver at the paper's positive
default `paperDefaultInitVol = 1 / 5` produces a strictly negative first iterate
`paperTenLayerNewtonStep 100 85 0 1 10 paperDefaultInitVol < 0`. -/
theorem exists_positive_init_tenLayer_newton_negative_step :
    paperTenLayerNewtonStep 100 85 0 1 10 paperDefaultInitVol < 0 := by
  rw [paperTenLayerNewtonStep_apply, adNewtonStep_apply, paperDefaultInitVol_eq,
    adPaperTenLayerCallPrice_fst]
  set a : ℝ := (1 / 5 : ℝ) * √(1 / (10 : ℕ))
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have ha_lo : (1 / 16 : ℝ) < a := by
    dsimp only [a]
    have hsq : (5 / 16 : ℝ) < √(1 / (10 : ℕ)) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have ha_hi : a < 1 / 15 := by
    dsimp only [a]
    have hsq : √(1 / (10 : ℕ)) < 1 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have ha_sq : a ^ 2 = 1 / 250 := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnode_lt : ∀ j : ℕ, j ≤ 3 → (100 : ℝ) * Real.exp ((2 * (j : ℝ) - 10) * a) < 85 := by
    intro j hj
    have hj3 : (2 * (j : ℝ) - 10) ≤ -4 := by
      have : (j : ℝ) ≤ 3 := Nat.cast_le.mpr hj
      linarith
    have harg : (2 * (j : ℝ) - 10) * a ≤ -4 * (1 / 16) := by nlinarith
    have hexp_le : Real.exp ((2 * (j : ℝ) - 10) * a) ≤ Real.exp (-1 / 4) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_inv : Real.exp (-1 / 4 : ℝ) < 4 / 5 := by
      have h1 : (5 / 4 : ℝ) < Real.exp (1 / 4) := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)]
      rw [show (-1 / 4 : ℝ) = -(1 / 4) from by ring, Real.exp_neg,
        inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have hnode_gt : ∀ j : ℕ, 4 ≤ j → 85 < (100 : ℝ) * Real.exp ((2 * (j : ℝ) - 10) * a) := by
    intro j hj
    have hj4 : (-2 : ℝ) ≤ 2 * (j : ℝ) - 10 := by
      have : (4 : ℝ) ≤ j := Nat.cast_le.mpr hj
      linarith
    have harg : -2 * (1 / 15 : ℝ) ≤ (2 * (j : ℝ) - 10) * a := by nlinarith
    have hexp_ge : Real.exp (-2 / 15) ≤ Real.exp ((2 * (j : ℝ) - 10) * a) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_lin : (13 / 15 : ℝ) ≤ Real.exp (-2 / 15) := by
      linarith [Real.add_one_le_exp (-2 / 15 : ℝ)]
    linarith
  have hstrike : ∀ j ≤ 10,
      (100 : ℝ) * Real.exp ((1 / 5 : ℝ) * √(1 / 10)) ^ j *
        Real.exp (-(1 / 5 : ℝ) * √(1 / 10)) ^ (10 - j) ≠ 85 := by
    intro j hj
    have hpow : (100 : ℝ) * Real.exp ((1 / 5 : ℝ) * √(1 / 10)) ^ j *
        Real.exp (-(1 / 5 : ℝ) * √(1 / 10)) ^ (10 - j) =
        100 * Real.exp ((2 * (j : ℝ) - 10) * a) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, Nat.cast_sub hj]
      congr 2
      dsimp only [a]
      norm_num
      ring
    rw [hpow]
    rcases le_or_gt j 3 with hj3 | hj4
    · exact (hnode_lt j hj3).ne
    · exact (hnode_gt j hj4).ne'
  have hderiv := (isDualDeriv_adPaperTenLayerCallPrice 100 85 0 1 (1 / 5)
    (by norm_num) hstrike).2
  have hfn_eq :
      (fun v : ℝ ↦ (adPaperTenLayerCallPrice 100 85 0 1 (dualVar v)).fst) =
      paperTenLayerCallPrice 100 85 0 1 :=
    funext (adPaperTenLayerCallPrice_fst 100 85 0 1)
  rw [hfn_eq] at hderiv
  dsimp only at hderiv
  have hf_eq : paperTenLayerCallPrice 100 85 0 1 (1 / 5) =
      (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
        (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85) := by
    rw [paperTenLayerCallPrice_apply, paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
    have hR : binomGrossRate 0 (1 / (10 : ℕ)) = 1 := by simp [binomGrossRate_apply]
    rw [hR, one_pow, inv_one, one_mul, paperLinearUpProb_zero_rate]
    have hrange : range 11 = range 4 ∪ Icc 4 10 := by decide
    rw [hrange, sum_union (by decide)]
    have hlow : ∑ j ∈ range 4,
        ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) *
          ProbabilityTheory.callPayoff 85
            (100 * binomUp (1 / 5) (1 / (10 : ℕ)) ^ j *
              binomDown (1 / 5) (1 / (10 : ℕ)) ^ (10 - j)) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      have hj3 : j ≤ 3 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hj10 : j ≤ 10 := by omega
      have hpow : (100 : ℝ) * binomUp (1 / 5) (1 / (10 : ℕ)) ^ j *
          binomDown (1 / 5) (1 / (10 : ℕ)) ^ (10 - j) =
          100 * Real.exp ((2 * (j : ℝ) - 10) * a) := by
        rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          mul_assoc 100, ← Real.exp_add, Nat.cast_sub hj10]
        congr 2
        dsimp only [a]
        ring
      rw [ProbabilityTheory.callPayoff_apply, hpow,
        max_eq_right (sub_nonpos.mpr (hnode_lt j hj3).le), mul_zero]
    rw [hlow, zero_add, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj4, hj10⟩ := mem_Icc.mp hj
    have hpow1 : (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) = (1 / 2 : ℝ) ^ 10 := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.add_sub_of_le hj10]
    have hpow2 : (100 : ℝ) * binomUp (1 / 5) (1 / (10 : ℕ)) ^ j *
        binomDown (1 / 5) (1 / (10 : ℕ)) ^ (10 - j) =
        100 * Real.exp ((2 * (j : ℝ) - 10) * a) := by
      rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        mul_assoc 100, ← Real.exp_add, Nat.cast_sub hj10]
      congr 2
      dsimp only [a]
      ring
    rw [ProbabilityTheory.callPayoff_apply, hpow2,
      max_eq_left (sub_nonneg.mpr (hnode_gt j hj4).le), mul_assoc _ ((1 / 2 : ℝ) ^ j), hpow1]
    ring
  have hsnd_eq : (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd =
      (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
        (100 * ((2 * (j : ℝ) - 10) * √(1 / (10 : ℕ))) *
          Real.exp ((2 * (j : ℝ) - 10) * a)) := by
    have hderiv_sum : HasDerivAt
        (fun v : ℝ ↦ (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
          (100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) - 85))
        ((1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
          (100 * ((2 * (j : ℝ) - 10) * √(1 / (10 : ℕ))) *
            Real.exp ((2 * (j : ℝ) - 10) * a))) (1 / 5) := by
      have hsum_pi : HasDerivAt
          (∑ j ∈ Icc 4 10, fun v : ℝ ↦ (Nat.choose 10 j : ℝ) *
            (100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) - 85))
          (∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * ((2 * (j : ℝ) - 10) * √(1 / (10 : ℕ))) *
              Real.exp ((2 * (j : ℝ) - 10) * a))) (1 / 5) := by
        refine HasDerivAt.sum fun j _ ↦ ?_
        have hlin : HasDerivAt
            (fun v : ℝ ↦ (2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ)))
            ((2 * (j : ℝ) - 10) * √(1 / (10 : ℕ))) (1 / 5) := by
          simpa using ((hasDerivAt_id (1 / 5 : ℝ)).const_mul (2 * (j : ℝ) - 10)).mul_const
            √(1 / (10 : ℕ))
        have hexp_arg : (2 * (j : ℝ) - 10) * (1 / 5 : ℝ) * √(1 / (10 : ℕ)) =
            (2 * (j : ℝ) - 10) * a := by
          dsimp only [a]
          ring
        convert ((hlin.exp.const_mul 100).sub_const 85).const_mul (Nat.choose 10 j : ℝ) using 1
        rw [hexp_arg]
        ring
      have hfn_sum :
          (∑ j ∈ Icc 4 10, fun v : ℝ ↦ (Nat.choose 10 j : ℝ) *
            (100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) - 85)) =
          (fun v : ℝ ↦ ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) - 85)) := by
        ext v
        simp only [Finset.sum_apply]
      have hsum : HasDerivAt
          (fun v : ℝ ↦ ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) - 85))
          (∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * ((2 * (j : ℝ) - 10) * √(1 / (10 : ℕ))) *
              Real.exp ((2 * (j : ℝ) - 10) * a))) (1 / 5) :=
        hfn_sum ▸ hsum_pi
      exact hsum.const_mul (1 / 2 ^ 10)
    let U : Set ℝ :=
      (⋂ j ∈ range 4, {v : ℝ |
        (100 : ℝ) * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) < 85}) ∩
      (⋂ (j : ℕ) (_ : j ∈ Icc 4 10), {v : ℝ |
        85 < (100 : ℝ) * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ)))})
    have hopen : IsOpen U := by
      have h1 : IsOpen (⋂ j ∈ range 4, {v : ℝ |
          (100 : ℝ) * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) < 85}) :=
        isOpen_biInter_finset (s := range 4) fun j _ ↦ isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen (⋂ (j : ℕ) (_ : j ∈ Icc 4 10), {v : ℝ |
          85 < (100 : ℝ) * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ)))}) :=
        isOpen_biInter_finset (s := Icc 4 10) fun j _ ↦ isOpen_lt continuous_const (by fun_prop)
      exact h1.inter h2
    have hmem : (1 / 5 : ℝ) ∈ U := by
      simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_range,
        Nat.lt_succ_iff]
      exact ⟨fun j hj ↦ by simpa only [mul_assoc, a] using hnode_lt j hj,
        fun j hj ↦ by simpa only [mul_assoc, a] using hnode_gt j (mem_Icc.mp hj).1⟩
    have hev : (fun v : ℝ ↦ (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
          (100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) - 85)) =ᶠ[𝓝 (1 / 5)]
        paperTenLayerCallPrice 100 85 0 1 := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, mem_range,
        Nat.lt_succ_iff] at hv
      obtain ⟨hv1, hv2⟩ := hv
      rw [paperTenLayerCallPrice_apply, paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
      have hR : binomGrossRate 0 (1 / (10 : ℕ)) = 1 := by simp [binomGrossRate_apply]
      rw [hR, one_pow, inv_one, one_mul, paperLinearUpProb_zero_rate]
      have hrange : range 11 = range 4 ∪ Icc 4 10 := by decide
      rw [hrange, sum_union (by decide)]
      have hlow : ∑ j ∈ range 4,
          ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) *
            ProbabilityTheory.callPayoff 85
              (100 * binomUp v (1 / (10 : ℕ)) ^ j *
                binomDown v (1 / (10 : ℕ)) ^ (10 - j)) = 0 := by
        refine sum_eq_zero fun j hj ↦ ?_
        have hj3 : j ≤ 3 := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hj10 : j ≤ 10 := by omega
        have hpow : (100 : ℝ) * binomUp v (1 / (10 : ℕ)) ^ j *
            binomDown v (1 / (10 : ℕ)) ^ (10 - j) =
            100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) := by
          rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
            mul_assoc 100, ← Real.exp_add, Nat.cast_sub hj10]
          congr 2
          ring
        rw [ProbabilityTheory.callPayoff_apply, hpow,
          max_eq_right (sub_nonpos.mpr (hv1 j hj3).le), mul_zero]
      rw [hlow, zero_add, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      obtain ⟨hj4, hj10⟩ := mem_Icc.mp hj
      have hpow1 : (1 / 2 : ℝ) ^ j * (1 - (1 / 2 : ℝ)) ^ (10 - j) = (1 / 2 : ℝ) ^ 10 := by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 from by norm_num, ← pow_add, Nat.add_sub_of_le hj10]
      have hpow2 : (100 : ℝ) * binomUp v (1 / (10 : ℕ)) ^ j *
          binomDown v (1 / (10 : ℕ)) ^ (10 - j) =
          100 * Real.exp ((2 * (j : ℝ) - 10) * v * √(1 / (10 : ℕ))) := by
        rw [binomUp_apply, binomDown_apply, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          mul_assoc 100, ← Real.exp_add, Nat.cast_sub hj10]
        congr 2
        ring
      rw [ProbabilityTheory.callPayoff_apply, hpow2, max_eq_left (sub_nonneg.mpr (hv2 j hj).le),
        mul_assoc _ ((1 / 2 : ℝ) ^ j), hpow1]
      ring
    exact hderiv.unique (hderiv_sum.congr_of_eventuallyEq hev.symm)
  have hvega_pos : 0 < (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd := by
    rw [hsnd_eq]
    have hsqrt_pos : 0 < √(1 / (10 : ℕ)) := Real.sqrt_pos.mpr (by norm_num)
    let t : ℕ → ℝ := fun j ↦ (Nat.choose 10 j : ℝ) *
      (100 * ((2 * (j : ℝ) - 10) * √(1 / (10 : ℕ))) * Real.exp ((2 * (j : ℝ) - 10) * a))
    have hsum_eq : ∑ j ∈ Icc 4 10, t j =
        (t 4 + t 6) + t 5 + t 7 + t 8 + t 9 + t 10 := by
      have hIcc : (Icc 4 10 : Finset ℕ) = {4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hIcc]
      simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self,
        not_false_eq_true]
      ring
    have ht46 : 0 < t 4 + t 6 := by
      have hid : t 4 + t 6 =
          200 * (Nat.choose 10 4 : ℝ) * √(1 / (10 : ℕ)) *
            (Real.exp (2 * a) - Real.exp (-2 * a)) := by
        dsimp only [t]
        norm_num [Nat.choose]
        ring
      rw [hid]
      have hexp : Real.exp (-2 * a) < Real.exp (2 * a) := Real.exp_lt_exp.mpr (by linarith)
      have hch4 : (0 : ℝ) < Nat.choose 10 4 := by norm_num [Nat.choose]
      positivity
    have ht5 : t 5 = 0 := by
      dsimp only [t]
      norm_num
    have ht7 : 0 < t 7 := by dsimp only [t]; norm_num [Nat.choose]; positivity
    have ht8 : 0 < t 8 := by dsimp only [t]; norm_num [Nat.choose]; positivity
    have ht9 : 0 < t 9 := by dsimp only [t]; norm_num [Nat.choose]; positivity
    have ht10 : 0 < t 10 := by dsimp only [t]; norm_num [Nat.choose]; positivity
    change 0 < (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, t j
    rw [hsum_eq]
    linarith
  have hdiff_pos : 0 < paperTenLayerCallPrice 100 85 0 1 (1 / 5) - 10 -
      (1 / 5) * (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd := by
    have hmul_snd :
        (1 / 5 : ℝ) * (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd =
        (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
          (100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a)) := by
      rw [hsnd_eq, mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]
      ring
    rw [hf_eq, hmul_snd]
    have hterm_ge : ∀ j ∈ Icc 4 10,
        (Nat.choose 10 j : ℝ) * (100 * (1 - (2 * (j : ℝ) - 10) ^ 2 * a ^ 2) - 85) ≤
        (Nat.choose 10 j : ℝ) *
          (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85 -
            100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a)) := by
      intro j hj
      obtain ⟨_, hj10⟩ := mem_Icc.mp hj
      have ht_le : (2 * (j : ℝ) - 10) * a ≤ 1 := by
        have hj_le : (2 * (j : ℝ) - 10) ≤ 10 := by
          have : (j : ℝ) ≤ 10 := Nat.cast_le.mpr hj10
          linarith
        nlinarith
      have hexp := mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp ((2 * (j : ℝ) - 10) * a)) (sub_nonneg.mpr ht_le)
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hid1 : (1 - (2 * (j : ℝ) - 10) * a) * (1 + (2 * (j : ℝ) - 10) * a) =
          1 - (2 * (j : ℝ) - 10) ^ 2 * a ^ 2 := by ring
      have hid2 : (1 - (2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a) =
          Real.exp ((2 * (j : ℝ) - 10) * a) -
            (2 * (j : ℝ) - 10) * a * Real.exp ((2 * (j : ℝ) - 10) * a) := by ring
      linarith
    have hsum_ge :
        ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) * (100 * (1 - (2 * (j : ℝ) - 10) ^ 2 * a ^ 2) - 85) ≤
        ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
          (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85 -
            100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a)) :=
      sum_le_sum hterm_ge
    have hlow_eval :
        ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) * (100 * (1 - (2 * (j : ℝ) - 10) ^ 2 * a ^ 2) - 85) =
          10336 := by
      have hIcc : (Icc 4 10 : Finset ℕ) = {4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hIcc]
      simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self,
        not_false_eq_true]
      rw [ha_sq]
      norm_num [Nat.choose]
    have h5_pos :
        (1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85) - 10 -
          ((1 / 2 ^ 10) * ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a))) > 0 := by
      have hsum_pos : 10240 <
          ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
            (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85 -
              100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a)) := by
        linarith
      have hsum_split :
          ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
              (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85 -
                100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a)) =
          (∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
              (100 * Real.exp ((2 * (j : ℝ) - 10) * a) - 85)) -
            ∑ j ∈ Icc 4 10, (Nat.choose 10 j : ℝ) *
              (100 * ((2 * (j : ℝ) - 10) * a) * Real.exp ((2 * (j : ℝ) - 10) * a)) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ by ring
      rw [hsum_split] at hsum_pos
      linarith
    linarith
  have hstep_eq :
      1 / 5 - (paperTenLayerCallPrice 100 85 0 1 (1 / 5) - 10) /
        (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd =
      -((paperTenLayerCallPrice 100 85 0 1 (1 / 5) - 10 -
          (1 / 5) * (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd) /
        (adPaperTenLayerCallPrice 100 85 0 1 (dualVar (1 / 5))).snd) := by
    field_simp [hvega_pos.ne']
    ring
  rw [hstep_eq]
  exact neg_neg_of_pos (div_pos hdiff_pos hvega_pos)

end NegativeRootsAndIterates

/-! ### 4. Concrete Intended-Domain 10-Layer Convergence Witness -/

section Witnesses

/-- **Concrete intended-domain 10-layer convergence witness**: for the 90-day benchmark
(`S₀ = 100`, `K = 100`, `r = 0`, `T = 90 / 365`, `σStar = 1 / 5`), the 10-layer call price `C`
is strictly positive, `σStar = 1 / 5` is the unique positive 10-layer implied volatility solving
`paperTenLayerCallPrice 100 100 0 (90 / 365) σ = C`, and there exist `δ > 0` and `M ≥ 0` such
that for every initial guess `σ₀ ∈ Metric.closedBall (1 / 5) δ`, `paperTenLayerNewtonIter`
converges quadratically and Q-superlinearly to `1 / 5`, satisfies `paperStoppingCriterion`
within `paperDefaultMaxIter = 100` steps, and eventually satisfies `paperStoppingCriterion`
for all sufficiently large `n`. -/
theorem exists_nontrivial_tenLayer_newton_convergence_witness :
    let C := paperTenLayerCallPrice 100 100 0 (90 / 365) (1 / 5)
    0 < C ∧
      (∃! σHat ∈ Set.Ioi (0 : ℝ), paperTenLayerCallPrice 100 100 0 (90 / 365) σHat = C) ∧
      (∃ δ > 0, ∃ M ≥ 0, ∀ σ₀ ∈ Metric.closedBall (1 / 5) δ,
        Tendsto (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀) atTop (𝓝 (1 / 5)) ∧
        Optimization.ConvergesQSuperlinearlyTo
          (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀) (1 / 5) ∧
        (∀ k : ℕ, ‖paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ (k + 1) - 1 / 5‖ ≤
          M * ‖paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ k - 1 / 5‖ ^ 2) ∧
        (∃ k ≤ paperDefaultMaxIter, paperStoppingCriterion
          (paperTenLayerCallPrice 100 100 0 (90 / 365))
          (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀) paperDefaultTolerance k) ∧
        (∀ᶠ n in atTop, paperStoppingCriterion (paperTenLayerCallPrice 100 100 0 (90 / 365))
          (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀) paperDefaultTolerance n)) := by
  intro C
  have hC_lt : crrBinomCallPrice 10 100 100 0 (90 / 365) (1 / 5) < C := by
    have hdt : (0 : ℝ) < (90 / 365) / (10 : ℕ) := by norm_num
    have hlow : (100 : ℝ) * binomDown (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 < 100 := by
      have hd1 : binomDown (1 / 5) ((90 / 365) / (10 : ℕ)) < 1 := by
        rw [binomDown_apply, Real.exp_lt_one_iff]
        exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hdt)
      have hpow : binomDown (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 < 1 :=
        pow_lt_one₀ (binomDown_pos _ _).le hd1 (by omega)
      linarith
    have hhigh : (100 : ℝ) < 100 * binomUp (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 := by
      have hu1 : 1 < binomUp (1 / 5) ((90 / 365) / (10 : ℕ)) := by
        rw [binomUp_apply, Real.one_lt_exp_iff]
        exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hdt)
      have hpow : 1 < binomUp (1 / 5) ((90 / 365) / (10 : ℕ)) ^ 10 :=
        one_lt_pow₀ hu1 (by omega)
      linarith
    dsimp only [C]
    rw [paperTenLayerCallPrice_apply]
    exact crrBinomCallPrice_lt_paperBinomCallPrice_zero_rate (N := 10) (by omega)
      (by norm_num) (by norm_num) (by norm_num) hlow hhigh
  have hcrr_nonneg : 0 ≤ crrBinomCallPrice 10 100 100 0 (90 / 365) (1 / 5) := by
    rw [crrBinomCallPrice_def, ProbabilityTheory.crrCallPrice_def]
    refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (binomGrossRate_pos _ _).le _)) ?_
    exact MeasureTheory.integral_nonneg fun ω ↦ ProbabilityTheory.callPayoff_nonneg _ _
  have hC_pos : 0 < C := lt_of_le_of_lt hcrr_nonneg hC_lt
  have hlo : max (100 - 100 : ℝ) 0 < C := by
    simpa only [sub_self, max_self] using hC_pos
  have himp : ∃! σHat ∈ Set.Ioi (0 : ℝ),
      paperTenLayerCallPrice 100 100 0 (90 / 365) σHat = C :=
    existsUnique_paperTenLayerImpliedVol_zero_rate (by norm_num) (by norm_num) hlo
  obtain ⟨δ₀, hδ₀, M, hM, hconv⟩ := tendsto_paperTenLayerNewtonIter_atm
    (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 90 / 365)
    (by norm_num : (0 : ℝ) < 1 / 5) rfl
  have hcont : ContinuousAt (paperTenLayerCallPrice 100 100 0 (90 / 365)) (1 / 5) := by
    have hfn : paperTenLayerCallPrice 100 100 0 (90 / 365) = fun v : ℝ ↦
        1⁻¹ * ∑ j ∈ range 11, ((10 : ℕ).choose j : ℝ) * (1 / 2 : ℝ) ^ j *
          (1 - (1 / 2 : ℝ)) ^ (10 - j) *
          max (100 * Real.exp (v * √((90 / 365 : ℝ) / (10 : ℕ))) ^ j *
            Real.exp (-v * √((90 / 365 : ℝ) / (10 : ℕ))) ^ (10 - j) - 100) 0 := by
      ext v
      rw [paperTenLayerCallPrice_apply, paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
      have hR : binomGrossRate 0 ((90 / 365 : ℝ) / (10 : ℕ)) = 1 := by
        simp [binomGrossRate_apply]
      rw [hR, one_pow, paperLinearUpProb_zero_rate]
      simp only [binomUp_apply, binomDown_apply, ProbabilityTheory.callPayoff_apply]
    have hcontinuous : Continuous (paperTenLayerCallPrice 100 100 0 (90 / 365)) := by
      rw [hfn]
      refine continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
      have hmain : Continuous fun v : ℝ ↦
          100 * Real.exp (v * √((90 / 365 : ℝ) / (10 : ℕ))) ^ j *
            Real.exp (-v * √((90 / 365 : ℝ) / (10 : ℕ))) ^ (10 - j) - 100 := by
        fun_prop
      exact continuous_const.mul (hmain.max continuous_const)
    exact hcontinuous.continuousAt
  have hev_tol : ∀ᶠ x in 𝓝 (1 / 5 : ℝ),
      |paperTenLayerCallPrice 100 100 0 (90 / 365) x - C| < paperDefaultTolerance / 2 := by
    have htol_half : 0 < paperDefaultTolerance / 2 := by
      rw [paperDefaultTolerance_eq]; norm_num
    have hlim : Tendsto (fun x ↦ |paperTenLayerCallPrice 100 100 0 (90 / 365) x - C|)
        (𝓝 (1 / 5)) (𝓝 0) := by
      have hsub := hcont.tendsto.sub (tendsto_const_nhds (x := C))
      dsimp only [C] at hsub ⊢
      rw [sub_self] at hsub
      simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp hsub
    exact hlim (gt_mem_nhds htol_half)
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_tol
  let δ : ℝ := min δ₀ (min (δ₁ / 2) (1 / (M + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min (half_pos hδ₁) (by positivity))
  refine ⟨hC_pos, himp, δ, hδ, M, hM, fun σ₀ hσ₀ ↦ ?_⟩
  have hσ₀_δ₀ : σ₀ ∈ Metric.closedBall (1 / 5) δ₀ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hσ₀
  have hdist0 : |σ₀ - 1 / 5| ≤ δ := by
    simpa only [Real.dist_eq] using Metric.mem_closedBall.mp hσ₀
  have hMδ : M * |σ₀ - 1 / 5| ≤ 1 := by
    have hle : |σ₀ - 1 / 5| ≤ 1 / (M + 1) :=
      hdist0.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc M * |σ₀ - 1 / 5| ≤ M * (1 / (M + 1)) := mul_le_mul_of_nonneg_left hle hM
      _ = M / (M + 1) := by ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hdist1 : |paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ 1 - 1 / 5| ≤
      |σ₀ - 1 / 5| := by
    have hquad := (hconv σ₀ hσ₀_δ₀).2.2 0
    simp only [paperTenLayerNewtonIter_zero, Real.norm_eq_abs, sq] at hquad
    dsimp only [C] at hquad ⊢
    calc |paperTenLayerNewtonIter 100 100 0 (90 / 365)
            (paperTenLayerCallPrice 100 100 0 (90 / 365) (1 / 5)) σ₀ 1 - 1 / 5|
        ≤ (M * |σ₀ - 1 / 5|) * |σ₀ - 1 / 5| := by linarith
      _ ≤ 1 * |σ₀ - 1 / 5| := mul_le_mul_of_nonneg_right hMδ (abs_nonneg _)
      _ = |σ₀ - 1 / 5| := one_mul _
  have hδ_lt_δ₁ : δ < δ₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁)
  have h0_ball : dist σ₀ (1 / 5) < δ₁ := by
    rw [Real.dist_eq]; exact lt_of_le_of_lt hdist0 hδ_lt_δ₁
  have h1_ball : dist (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ 1) (1 / 5) < δ₁ := by
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hdist1.trans hdist0) hδ_lt_δ₁
  have hstop1 : paperStoppingCriterion (paperTenLayerCallPrice 100 100 0 (90 / 365))
      (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀) paperDefaultTolerance 1 := by
    refine ⟨le_rfl, ?_⟩
    simp only [Nat.sub_self, paperTenLayerNewtonIter_zero]
    have h1 := hδ₁_sub _ h1_ball
    have h0 := hδ₁_sub _ h0_ball
    have htri : |paperTenLayerCallPrice 100 100 0 (90 / 365)
          (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ 1) -
        paperTenLayerCallPrice 100 100 0 (90 / 365) σ₀| ≤
        |paperTenLayerCallPrice 100 100 0 (90 / 365)
          (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ 1) - C| +
        |paperTenLayerCallPrice 100 100 0 (90 / 365) σ₀ - C| := by
      rw [abs_sub_comm (paperTenLayerCallPrice 100 100 0 (90 / 365) σ₀) C]
      exact abs_sub_le
        (paperTenLayerCallPrice 100 100 0 (90 / 365)
          (paperTenLayerNewtonIter 100 100 0 (90 / 365) C σ₀ 1)) C
        (paperTenLayerCallPrice 100 100 0 (90 / 365) σ₀)
    linarith
  exact ⟨(hconv σ₀ hσ₀_δ₀).1, (hconv σ₀ hσ₀_δ₀).2.1, (hconv σ₀ hσ₀_δ₀).2.2,
    ⟨1, by rw [paperDefaultMaxIter_eq]; decide, hstop1⟩,
    eventually_paperStoppingCriterion (by rw [paperDefaultTolerance_eq]; norm_num)
      hcont (hconv σ₀ hσ₀_δ₀).1⟩

end Witnesses

end Papers.arxiv_2207_09033
