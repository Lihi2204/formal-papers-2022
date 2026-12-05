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

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Statement Discrepancies and Repaired Formulas for `arXiv:2207.09033v3`

This module formalizes compiling counterexamples on genuine positive market parameters and sharp
repaired theorems for the linearized risk-neutral probability in Section 2.1 (*Binomial Model*)
of Wunkaew, Liu, and Golubnichiy (`arXiv:2207.09033v3`), together with additional retained
counterexamples and repaired identities for `d_1`, `d_2`, `A_1`, and `A_2` (from an earlier
preprint version, not present in `arXiv:2207.09033v3` `main.tex`):

1. **Linearized risk-neutral up-probability (`paperLinearUpProb`)**:
   - `erratum_paperLinearUpProb_gt_one`: for `r = 1 / 2`, `σ = 1 / 5`, `T = 1`, `n = 1`
     (`dt = 1`), `paperLinearUpProb (1 / 2) (1 / 5) 1 = 7 / 4 ∉ Set.Icc 0 1`.
   - `erratum_paperLinearUpProb_not_martingale`: even at `r = 0` where
     `paperLinearUpProb 0 (1 / 5) 1 = 1 / 2 ∈ Set.Ioo 0 1`, the single-step discounted expected
     stock price equals `50 * (exp (1 / 5) + exp (-1 / 5)) ≠ 100`, violating the risk-neutral
     martingale identity, and `paperBinomCallPrice 1 100 100 0 1 (1 / 5)` disagrees with
     `crrBinomCallPrice 1 100 100 0 1 (1 / 5)`.
   - `erratum_paperLinearTail_limit_ne_cdf_dMinus`: at `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`,
     `σ = 1 / 5`, for every odd step count `n = 2 * k + 1`, the linearized upper-tail sum equals
     `1 / 2` identically by binomial symmetry, so its limit as `k → ∞` is `1 / 2`, strictly
     exceeding `cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) =
     cdf (gaussianReal 0 1) (-1 / 10) < 1 / 2`.
   - `repaired_crrUpProb_martingale_and_prob`: under `1 ≤ n`, `0 < S₀`, `0 < T`, `0 < σ`, and
     `|r| * √(T / n) < σ`, `crrUpProb r σ (T / n) ∈ Set.Ioo 0 1` and the single-step discounted
     stock expectation equals `S₀`.

2. **Sign, parenthesization, and time-horizon discrepancies in `d_1` and `d_2`
   (`misprintedPaperD1`, `misprintedPaperD2`)**:
   - `misprintedPaperD1`, `misprintedPaperD2`: literal formalizations of the paper's `d_1` and `d_2`
     formulas `(log (S₀ / K) ± (r + σ ^ 2 / 2 * dt)) / (σ * √dt)` using single-step `dt = T / n`
     in place of `T` and placing the closing parenthesis after `dt` so `r` is unscaled by `T`.
   - `erratum_misprintedPaperD2_ne_dMinus`: at `S₀ = 100`, `K = 100`, `r = 1 / 10`, `T = 1`,
     `σ = 1 / 5`, `misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5) = -3 / 5 ≠ 2 / 5 =
     dPlus 100 (1 / 10) (1 / 5) 100 1 - (1 / 5) * √1`, and substituting it into the Black--Scholes
     call formula violates put--call parity.
   - `erratum_misprintedPaperD1_ne_dPlus`: for `n = 10`, `S₀ = 100`, `K = 100`, `r = 1 / 10`,
     `T = 1`, `σ = 1 / 5` (`dt = 1 / 10`), `misprintedPaperD1 100 100 (1 / 10) (1 / 10) (1 / 5) =
     51 / (100 * √(1 / 10)) ≠ 3 / 5 = dPlus 100 (1 / 10) (1 / 5) 100 1`.
   - `repaired_dMinus_eq_dPlus_sub`: for all `S₀, K, r, T, σ : ℝ`,
     `dMinus S₀ r σ K T = (log (S₀ / K) + (r - σ ^ 2 / 2) * T) / (σ * √T) =
     dPlus S₀ r σ K T - σ * √T`.

3. **Binomial weight, exponent, and cutoff discrepancies in `A_1` and `A_2`**:
   - `misprintedPaperA1`, `misprintedPaperA2`: literal formalizations of the paper's `A_1` and `A_2`
     sums with `(n - 1)! * i!` denominators, `(1 - p) ^ (n - 1)` and `d ^ (n - 1)` exponents, and
     cutoff `i > n / 2 - log (S₀ / K) * (2 * σ * √dt)`.
   - `erratum_misprintedBinomialWeights_not_prob`: at `n = 2`, `p = 1 / 2`, the misprinted weights
     sum to `13 / 8 ≠ 1`.
   - `erratum_misprintedA1A2_ne_callPrice`: at `n = 3`, `S₀ = 100`, `K = 100`, `r = 0`, `T = 3`,
     `σ = 1 / 5`, the misprinted `A_1, A_2` formula evaluates to `25 / 16 * (exp (1 / 5) - 1)`,
     strictly less than `paperBinomCallPrice 3 100 100 0 3 (1 / 5) =
     25 / 2 * (3 * exp (1 / 5) + exp (3 / 5) - 4)`.
   - `erratum_misprintedCutoff_misses_itm`: for `n = 2`, `S₀ = 100 * exp 1`, `K = 100`, `T = 2`,
     `σ = 1 / 4` (`dt = 1`), node `i = 0` has terminal stock `100 * exp (1 / 2) > 100 = K` yet
     fails `0 > 2 / 2 - log (S₀ / K) * (2 * (1 / 4) * √1) = 1 / 2`.
   - `repaired_crrBinomCallPrice_two_tail_formula`: exact two-tail CRR call pricing formula
     `crrBinomCallPrice_eq_sub_tails`.

## Main declarations

* `Papers.«arxiv-2207.09033».erratum_paperLinearUpProb_gt_one`,
  `Papers.«arxiv-2207.09033».erratum_paperLinearUpProb_not_martingale`,
  `Papers.«arxiv-2207.09033».erratum_paperLinearTail_limit_ne_cdf_dMinus`,
  `Papers.«arxiv-2207.09033».repaired_crrUpProb_martingale_and_prob`.
* `Papers.«arxiv-2207.09033».misprintedPaperD1`,
  `Papers.«arxiv-2207.09033».misprintedPaperD2`,
  `Papers.«arxiv-2207.09033».erratum_misprintedPaperD2_ne_dMinus`,
  `Papers.«arxiv-2207.09033».erratum_misprintedPaperD1_ne_dPlus`,
  `Papers.«arxiv-2207.09033».repaired_dMinus_eq_dPlus_sub`.
* `Papers.«arxiv-2207.09033».misprintedPaperA1`,
  `Papers.«arxiv-2207.09033».misprintedPaperA2`,
  `Papers.«arxiv-2207.09033».erratum_misprintedBinomialWeights_not_prob`,
  `Papers.«arxiv-2207.09033».erratum_misprintedA1A2_ne_callPrice`,
  `Papers.«arxiv-2207.09033».erratum_misprintedCutoff_misses_itm`,
  `Papers.«arxiv-2207.09033».repaired_crrBinomCallPrice_two_tail_formula`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.09033v3`):
* Section 2.1 (*Binomial Model*): linearized risk-neutral probability `paperLinearUpProb` and
  single-step call option valuation.
* Additional retained formula-discrepancy checks (`misprintedPaperD1`, `misprintedPaperD2`,
  `misprintedPaperA1`, `misprintedPaperA2`) correspond to an earlier preprint version and do not
  appear in `arXiv:2207.09033v3` `main.tex`.
-/

@[expose] public section

noncomputable section

open Filter Finset ProbabilityTheory TauCeti.BlackScholes TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2207_09033

/-! ### 1. Linearized risk-neutral up-probability discrepancies and repair -/

section LinearizedProbabilityDiscrepancy

/-- Counterexample showing that for positive market parameters `r = 1 / 2`, `σ = 1 / 5`, `T = 1`,
and `n = 1` (`dt = 1`), the linearized risk-neutral up-weight `paperLinearUpProb (1 / 2) (1 / 5) 1`
equals `7 / 4` and lies outside the probability interval `Set.Icc 0 1`. -/
theorem erratum_paperLinearUpProb_gt_one :
    paperLinearUpProb (1 / 2) (1 / 5) 1 = 7 / 4 ∧
      paperLinearUpProb (1 / 2) (1 / 5) 1 ∉ Set.Icc (0 : ℝ) 1 := by
  have hval : paperLinearUpProb (1 / 2) (1 / 5) 1 = 7 / 4 := by
    rw [paperLinearUpProb_apply, Real.sqrt_one]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Set.mem_Icc]
  norm_num

/-- Counterexample showing that even when `paperLinearUpProb r σ dt ∈ Set.Ioo 0 1` (at `S₀ = 100`,
`r = 0`, `T = 1`, `σ = 1 / 5`, `n = 1`), the single-step discounted expected stock price equals
`50 * (Real.exp (1 / 5) + Real.exp (-(1 / 5))) ≠ 100`, violating the risk-neutral martingale
condition, and `paperBinomCallPrice 1 100 100 0 1 (1 / 5)` disagrees with
`crrBinomCallPrice 1 100 100 0 1 (1 / 5)`. -/
theorem erratum_paperLinearUpProb_not_martingale :
    paperLinearUpProb 0 (1 / 5) 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      (binomGrossRate 0 1)⁻¹ *
          (paperLinearUpProb 0 (1 / 5) 1 * (100 * binomUp (1 / 5) 1) +
            (1 - paperLinearUpProb 0 (1 / 5) 1) * (100 * binomDown (1 / 5) 1)) =
        50 * (Real.exp (1 / 5) + Real.exp (-(1 / 5))) ∧
      (binomGrossRate 0 1)⁻¹ *
          (paperLinearUpProb 0 (1 / 5) 1 * (100 * binomUp (1 / 5) 1) +
            (1 - paperLinearUpProb 0 (1 / 5) 1) * (100 * binomDown (1 / 5) 1)) ≠
        100 ∧
      paperBinomCallPrice 1 100 100 0 1 (1 / 5) ≠
        crrBinomCallPrice 1 100 100 0 1 (1 / 5) := by
  have hp : paperLinearUpProb 0 (1 / 5) 1 = 1 / 2 :=
    paperLinearUpProb_zero_rate (1 / 5) 1
  have hmem : paperLinearUpProb 0 (1 / 5) 1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hp, Set.mem_Ioo]
    norm_num
  have hexp :
      (binomGrossRate 0 1)⁻¹ *
          (paperLinearUpProb 0 (1 / 5) 1 * (100 * binomUp (1 / 5) 1) +
            (1 - paperLinearUpProb 0 (1 / 5) 1) * (100 * binomDown (1 / 5) 1)) =
        50 * (Real.exp (1 / 5) + Real.exp (-(1 / 5))) := by
    rw [hp, binomGrossRate_apply, binomUp_apply, binomDown_apply]
    simp only [Real.exp_zero, inv_one, one_mul, Real.sqrt_one, mul_one]
    ring
  have hne :
      (binomGrossRate 0 1)⁻¹ *
          (paperLinearUpProb 0 (1 / 5) 1 * (100 * binomUp (1 / 5) 1) +
            (1 - paperLinearUpProb 0 (1 / 5) 1) * (100 * binomDown (1 / 5) 1)) ≠
        100 := by
    rw [hexp]
    set u : ℝ := Real.exp (1 / 5)
    have hu_pos : 0 < u := Real.exp_pos _
    have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (by norm_num)
    rw [Real.exp_neg (1 / 5)]
    have hsq : 0 < (u - 1) ^ 2 / u := div_pos (sq_pos_of_pos (sub_pos.mpr hu_gt)) hu_pos
    have hdiff : 50 * (u + u⁻¹) - 100 = 50 * ((u - 1) ^ 2 / u) := by
      field_simp [hu_pos.ne']
      ring
    linarith
  have hcall :
      paperBinomCallPrice 1 100 100 0 1 (1 / 5) ≠
        crrBinomCallPrice 1 100 100 0 1 (1 / 5) :=
    exists_nontrivial_single_step_binomial_witness.2.2.2.2.ne'
  exact ⟨hmem, hexp, hne, hcall⟩

private lemma odd_half_binomial_upper_tail (k : ℕ) :
    ∑ j ∈ Finset.Ico (k + 1) (2 * k + 2),
        ((2 * k + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ j *
          (1 - (1 / 2 : ℝ)) ^ (2 * k + 1 - j) = 1 / 2 := by
  have hnat_symm :
      ∑ j ∈ Finset.range (k + 1), (2 * k + 1).choose j =
        ∑ j ∈ Finset.Ico (k + 1) (2 * k + 2), (2 * k + 1).choose j := by
    refine Finset.sum_bij' (fun j _ ↦ 2 * k + 1 - j) (fun j _ ↦ 2 * k + 1 - j)
      (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_Ico]
      omega
    · rw [Finset.mem_Ico] at hj
      rw [Finset.mem_range]
      omega
    · rw [Finset.mem_range] at hj
      omega
    · rw [Finset.mem_Ico] at hj
      omega
    · rw [Finset.mem_range] at hj
      exact (Nat.choose_symm (by omega)).symm
  have hnat_tot :
      (∑ j ∈ Finset.range (k + 1), (2 * k + 1).choose j) +
        (∑ j ∈ Finset.Ico (k + 1) (2 * k + 2), (2 * k + 1).choose j) =
        2 ^ (2 * k + 1) := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ 2 * k + 2),
      Nat.sum_range_choose (2 * k + 1)]
  have hnat_tail :
      ∑ j ∈ Finset.Ico (k + 1) (2 * k + 2), (2 * k + 1).choose j = 2 ^ (2 * k) := by
    have hpow : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by ring
    omega
  have hterm : ∀ j ∈ Finset.Ico (k + 1) (2 * k + 2),
      ((2 * k + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ j *
        (1 - (1 / 2 : ℝ)) ^ (2 * k + 1 - j) =
      ((2 * k + 1).choose j : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h12 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rw [h12, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ 2 * k + 1)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, hnat_tail]
  push_cast
  have hpow2 : (2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * k + 1) =
      ((2 : ℝ) * (1 / 2 : ℝ)) ^ (2 * k) * (1 / 2 : ℝ) := by
    rw [pow_succ, mul_pow]
    ring
  rw [hpow2]
  norm_num

private lemma binomItmCutoff_atm_odd (k : ℕ) (u : ℝ) :
    binomItmCutoff (2 * k + 1) 100 u 100 = k + 1 := by
  rw [binomItmCutoff_apply]
  dsimp only
  have hlog : Real.log ((100 : ℝ) / 100) / (2 * Real.log u) = 0 := by
    simp
  rw [hlog, sub_zero]
  have hx_eq : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [hx_eq]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnot : ¬ ((k : ℝ) + 1 / 2 < 0) := by linarith
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hfloor : Nat.floor ((k : ℝ) + 1 / 2) = k := by
    rw [Nat.floor_eq_iff (by linarith)]
    constructor <;> linarith
  rw [hfloor]
  exact Nat.min_eq_right (by omega)

/-- Counterexample showing that at `S₀ = 100`, `K = 100`, `r = 0`, `T = 1`, `σ = 1 / 5`, for
every odd step count `n = 2 * k + 1`, the linearized binomial upper-tail sum equals `1 / 2`
identically by binomial symmetry, so its limit as `k → ∞` is `1 / 2`, which strictly exceeds
`cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) = cdf (gaussianReal 0 1) (-1 / 10) < 1 / 2`. -/
theorem erratum_paperLinearTail_limit_ne_cdf_dMinus :
    let tail : ℕ → ℝ := fun k ↦
      ∑ j ∈ Finset.Ico
          (binomItmCutoff (2 * k + 1) 100
            (binomUp (1 / 5) (1 / ((2 * k + 1 : ℕ) : ℝ))) 100)
          (2 * k + 2),
        ((2 * k + 1).choose j : ℝ) *
          paperLinearUpProb 0 (1 / 5) (1 / ((2 * k + 1 : ℕ) : ℝ)) ^ j *
          (1 - paperLinearUpProb 0 (1 / 5) (1 / ((2 * k + 1 : ℕ) : ℝ))) ^
            (2 * k + 1 - j)
    (∀ k : ℕ, tail k = 1 / 2) ∧
      Filter.Tendsto tail Filter.atTop (nhds (1 / 2)) ∧
      cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) =
        cdf (gaussianReal 0 1) (-1 / 10) ∧
      cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) < 1 / 2 ∧
      ¬ Filter.Tendsto tail Filter.atTop
        (nhds (cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1))) := by
  intro tail
  have htail : ∀ k : ℕ, tail k = 1 / 2 := by
    intro k
    dsimp only [tail]
    rw [binomItmCutoff_atm_odd, paperLinearUpProb_zero_rate]
    exact odd_half_binomial_upper_tail k
  have hlim : Filter.Tendsto tail Filter.atTop (nhds (1 / 2)) :=
    tendsto_const_nhds.congr fun k ↦ (htail k).symm
  have hd2_arg : dMinus 100 0 (1 / 5) 100 1 = -1 / 10 := by
    rw [dMinus_def, dPlus_def]
    norm_num
  have hd2_cdf :
      cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) =
        cdf (gaussianReal 0 1) (-1 / 10) := by
    rw [hd2_arg]
  have hcdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have hneg := cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at hneg
    linarith
  have hlt : cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) < 1 / 2 := by
    rw [hd2_cdf, ← hcdf_zero]
    exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
  have hne_lim :
      ¬ Filter.Tendsto tail Filter.atTop
        (nhds (cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1))) := by
    intro h
    have heq : (1 / 2 : ℝ) = cdf (gaussianReal 0 1) (dMinus 100 0 (1 / 5) 100 1) :=
      tendsto_nhds_unique hlim h
    linarith
  exact ⟨htail, hlim, hd2_cdf, hlt, hne_lim⟩

/-- Repaired risk-neutral probability and single-step martingale theorem: under `1 ≤ n`,
`0 < S₀`, `0 < T`, `0 < σ`, and the no-arbitrage condition `|r| * √(T / n) < σ`, the exact
Cox--Ross--Rubinstein up-probability `crrUpProb r σ (T / n)` lies strictly in `(0, 1)` and
satisfies the discounted single-step stock martingale identity. -/
theorem repaired_crrUpProb_martingale_and_prob {n : ℕ} (hn : 1 ≤ n)
    {S₀ r T σ : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (hσ : 0 < σ)
    (hrσ : |r| * √(T / n) < σ) :
    crrUpProb r σ (T / n) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (binomGrossRate r (T / n))⁻¹ *
        (crrUpProb r σ (T / n) * (S₀ * binomUp σ (T / n)) +
          (1 - crrUpProb r σ (T / n)) * (S₀ * binomDown σ (T / n))) = S₀ := by
  have hdt : 0 < T / n := div_pos hT (Nat.cast_pos.mpr hn)
  refine ⟨crrUpProb_mem_Ioo hrσ hdt, ?_⟩
  rw [← mul_left_inj' (inv_ne_zero hS₀.ne')]
  calc ((binomGrossRate r (T / n))⁻¹ *
          (crrUpProb r σ (T / n) * (S₀ * binomUp σ (T / n)) +
            (1 - crrUpProb r σ (T / n)) * (S₀ * binomDown σ (T / n)))) * S₀⁻¹
      = (S₀ * S₀⁻¹) * ((binomGrossRate r (T / n))⁻¹ *
          (crrUpProb r σ (T / n) * binomUp σ (T / n) +
            (1 - crrUpProb r σ (T / n)) * binomDown σ (T / n))) := by ring
    _ = 1 * 1 := by rw [mul_inv_cancel₀ hS₀.ne', crrUpProb_martingale hσ hdt]
    _ = S₀ * S₀⁻¹ := by rw [mul_inv_cancel₀ hS₀.ne', mul_one]

end LinearizedProbabilityDiscrepancy

/-! ### 2. Sign, parenthesization, and horizon discrepancies in `d_1` and `d_2` and repair -/

section StandardizedArgumentDiscrepancy

/-- Misprinted first standardized Black--Scholes argument (from an earlier preprint version;
not in `arXiv:2207.09033v3` `main.tex`)
`(\ln(S₀ / K) + (r + (\sigma^2 / 2) \delta t)) / (\sigma \sqrt{\delta t})`. -/
def misprintedPaperD1 (S₀ K r dt σ : ℝ) : ℝ :=
  (Real.log (S₀ / K) + (r + σ ^ 2 / 2 * dt)) / (σ * √dt)

/-- Definitional formula for `misprintedPaperD1`. -/
theorem misprintedPaperD1_def (S₀ K r dt σ : ℝ) :
    misprintedPaperD1 S₀ K r dt σ =
      (Real.log (S₀ / K) + (r + σ ^ 2 / 2 * dt)) / (σ * √dt) :=
  rfl

/-- Evaluation formula for `misprintedPaperD1`. -/
@[simp, grind =]
theorem misprintedPaperD1_apply (S₀ K r dt σ : ℝ) :
    misprintedPaperD1 S₀ K r dt σ =
      (Real.log (S₀ / K) + (r + σ ^ 2 / 2 * dt)) / (σ * √dt) :=
  rfl

/-- Misprinted second standardized Black--Scholes argument (from an earlier preprint version;
not in `arXiv:2207.09033v3` `main.tex`)
`(\ln(S₀ / K) - (r + (\sigma^2 / 2) \delta t)) / (\sigma \sqrt{\delta t})`. -/
def misprintedPaperD2 (S₀ K r dt σ : ℝ) : ℝ :=
  (Real.log (S₀ / K) - (r + σ ^ 2 / 2 * dt)) / (σ * √dt)

/-- Definitional formula for `misprintedPaperD2`. -/
theorem misprintedPaperD2_def (S₀ K r dt σ : ℝ) :
    misprintedPaperD2 S₀ K r dt σ =
      (Real.log (S₀ / K) - (r + σ ^ 2 / 2 * dt)) / (σ * √dt) :=
  rfl

/-- Evaluation formula for `misprintedPaperD2`. -/
@[simp, grind =]
theorem misprintedPaperD2_apply (S₀ K r dt σ : ℝ) :
    misprintedPaperD2 S₀ K r dt σ =
      (Real.log (S₀ / K) - (r + σ ^ 2 / 2 * dt)) / (σ * √dt) :=
  rfl

/-- Counterexample showing that even when `dt = T` (`n = 1`), at `S₀ = 100`, `K = 100`,
`r = 1 / 10`, `T = 1`, `σ = 1 / 5`, `misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5) = -3 / 5`,
whereas `dPlus 100 (1 / 10) (1 / 5) 100 1 - (1 / 5) * √1 = 2 / 5 =
dMinus 100 (1 / 10) (1 / 5) 100 1`, and substituting `misprintedPaperD2` into the Black--Scholes
call formula violates put--call parity. -/
theorem erratum_misprintedPaperD2_ne_dMinus :
    misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5) = -3 / 5 ∧
      dPlus 100 (1 / 10) (1 / 5) 100 1 - (1 / 5) * √1 = 2 / 5 ∧
      dMinus 100 (1 / 10) (1 / 5) 100 1 = 2 / 5 ∧
      misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5) ≠
        dPlus 100 (1 / 10) (1 / 5) 100 1 - (1 / 5) * √1 ∧
      (100 * cdf (gaussianReal 0 1) (dPlus 100 (1 / 10) (1 / 5) 100 1) -
          100 * Real.exp (-(1 / 10) * 1) *
            cdf (gaussianReal 0 1) (misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5))) -
        putPrice 100 (1 / 10) (1 / 5) 100 1 ≠
        100 - 100 * Real.exp (-(1 / 10) * 1) := by
  have hmisp : misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5) = -3 / 5 := by
    rw [misprintedPaperD2_apply]
    norm_num
  have hd1_sub : dPlus 100 (1 / 10) (1 / 5) 100 1 - (1 / 5) * √1 = 2 / 5 := by
    rw [dPlus_def]
    norm_num
  have hd2 : dMinus 100 (1 / 10) (1 / 5) 100 1 = 2 / 5 := by
    rw [dMinus_def, dPlus_def]
    norm_num
  have hne :
      misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5) ≠
        dPlus 100 (1 / 10) (1 / 5) 100 1 - (1 / 5) * √1 := by
    rw [hmisp, hd1_sub]
    norm_num
  have hpcp :
      (100 * cdf (gaussianReal 0 1) (dPlus 100 (1 / 10) (1 / 5) 100 1) -
          100 * Real.exp (-(1 / 10) * 1) *
            cdf (gaussianReal 0 1) (misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5))) -
        putPrice 100 (1 / 10) (1 / 5) 100 1 ≠
        100 - 100 * Real.exp (-(1 / 10) * 1) := by
    have htrue := callPrice_sub_putPrice 100 (1 / 10) (1 / 5) 100 1
    rw [callPrice_def] at htrue
    have hcdf_lt :
        cdf (gaussianReal 0 1) (misprintedPaperD2 100 100 (1 / 10) 1 (1 / 5)) <
          cdf (gaussianReal 0 1) (dMinus 100 (1 / 10) (1 / 5) 100 1) := by
      rw [hmisp, hd2]
      exact strictMono_cdf_gaussianReal 0 one_ne_zero (by norm_num)
    have hcoeff_pos : 0 < 100 * Real.exp (-(1 / 10 : ℝ) * 1) := by positivity
    nlinarith
  exact ⟨hmisp, hd1_sub, hd2, hne, hpcp⟩

/-- Counterexample showing that for `n = 10`, `S₀ = 100`, `K = 100`, `r = 1 / 10`, `T = 1`,
`σ = 1 / 5` (`dt = T / 10 = 1 / 10`), evaluating the literal formula `misprintedPaperD1` at
`dt = 1 / 10` yields `51 / (100 * √(1 / 10))`, which disagrees with the maturity-`T` argument
`dPlus 100 (1 / 10) (1 / 5) 100 1 = 3 / 5`. -/
theorem erratum_misprintedPaperD1_ne_dPlus :
    misprintedPaperD1 100 100 (1 / 10) (1 / 10) (1 / 5) =
      51 / (100 * √(1 / 10)) ∧
      dPlus 100 (1 / 10) (1 / 5) 100 1 = 3 / 5 ∧
      misprintedPaperD1 100 100 (1 / 10) (1 / 10) (1 / 5) ≠
        dPlus 100 (1 / 10) (1 / 5) 100 1 := by
  have hmisp_val :
      misprintedPaperD1 100 100 (1 / 10) (1 / 10) (1 / 5) = 51 / (100 * √(1 / 10)) := by
    rw [misprintedPaperD1_apply]
    simp only [div_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, Real.log_one, zero_add]
    ring
  have hd1_val : dPlus 100 (1 / 10) (1 / 5) 100 1 = 3 / 5 := by
    rw [dPlus_def]
    norm_num
  have hne :
      misprintedPaperD1 100 100 (1 / 10) (1 / 10) (1 / 5) ≠
        dPlus 100 (1 / 10) (1 / 5) 100 1 := by
    rw [hmisp_val, hd1_val]
    intro heq
    have hsqrt_pos : 0 < √(1 / 10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_eq : 300 * √(1 / 10 : ℝ) = 255 := by
      field_simp [hsqrt_pos.ne'] at heq
      linarith
    have hsq : (300 * √(1 / 10 : ℝ)) ^ 2 = (255 : ℝ) ^ 2 := by rw [hsqrt_eq]
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨hmisp_val, hd1_val, hne⟩

/-- Repaired identity connecting `dMinus` and `dPlus`: for all `S₀, K, r, T, σ : ℝ`,
`dMinus S₀ r σ K T = (Real.log (S₀ / K) + (r - σ ^ 2 / 2) * T) / (σ * √T)` and
`dMinus S₀ r σ K T = dPlus S₀ r σ K T - σ * √T`. -/
theorem repaired_dMinus_eq_dPlus_sub (S₀ K r T σ : ℝ) :
    dMinus S₀ r σ K T = (Real.log (S₀ / K) + (r - σ ^ 2 / 2) * T) / (σ * √T) ∧
      dMinus S₀ r σ K T = dPlus S₀ r σ K T - σ * √T :=
  ⟨dMinus_eq S₀ r σ K T, dMinus_def S₀ r σ K T⟩

end StandardizedArgumentDiscrepancy

/-! ### 3. Binomial tail weight, exponent, and cutoff discrepancies and repair -/

section BinomialTailDiscrepancy

/-- Misprinted stock-numéraire tail sum `A_1` using `(n - 1)! * i!` in the denominator,
fixed exponents `(1 - p) ^ (n - 1)` and `d ^ (n - 1)`, and the inverted cutoff
`(i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)`. -/
def misprintedPaperA1 (n : ℕ) (S₀ K p u d σ dt : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range (n + 1)).filter
      (fun i : ℕ ↦ (i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)),
    ((n.factorial : ℝ) / (((n - 1).factorial * i.factorial : ℕ) : ℝ)) *
      p ^ i * (1 - p) ^ (n - 1) * u ^ i * d ^ (n - 1)

/-- Definitional formula for `misprintedPaperA1`. -/
theorem misprintedPaperA1_def (n : ℕ) (S₀ K p u d σ dt : ℝ) :
    misprintedPaperA1 n S₀ K p u d σ dt =
      ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)),
        ((n.factorial : ℝ) / (((n - 1).factorial * i.factorial : ℕ) : ℝ)) *
          p ^ i * (1 - p) ^ (n - 1) * u ^ i * d ^ (n - 1) :=
  rfl

/-- Evaluation formula for `misprintedPaperA1`. -/
@[simp, grind =]
theorem misprintedPaperA1_apply (n : ℕ) (S₀ K p u d σ dt : ℝ) :
    misprintedPaperA1 n S₀ K p u d σ dt =
      ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)),
        ((n.factorial : ℝ) / (((n - 1).factorial * i.factorial : ℕ) : ℝ)) *
          p ^ i * (1 - p) ^ (n - 1) * u ^ i * d ^ (n - 1) :=
  rfl

/-- Misprinted bond-numéraire tail sum `A_2` using `(n - 1)! * i!` in the denominator,
fixed exponent `(1 - p) ^ (n - 1)`, and the inverted cutoff
`(i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)`. -/
def misprintedPaperA2 (n : ℕ) (S₀ K p σ dt : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range (n + 1)).filter
      (fun i : ℕ ↦ (i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)),
    ((n.factorial : ℝ) / (((n - 1).factorial * i.factorial : ℕ) : ℝ)) *
      p ^ i * (1 - p) ^ (n - 1)

/-- Definitional formula for `misprintedPaperA2`. -/
theorem misprintedPaperA2_def (n : ℕ) (S₀ K p σ dt : ℝ) :
    misprintedPaperA2 n S₀ K p σ dt =
      ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)),
        ((n.factorial : ℝ) / (((n - 1).factorial * i.factorial : ℕ) : ℝ)) *
          p ^ i * (1 - p) ^ (n - 1) :=
  rfl

/-- Evaluation formula for `misprintedPaperA2`. -/
@[simp, grind =]
theorem misprintedPaperA2_apply (n : ℕ) (S₀ K p σ dt : ℝ) :
    misprintedPaperA2 n S₀ K p σ dt =
      ∑ i ∈ (Finset.range (n + 1)).filter
          (fun i : ℕ ↦ (i : ℝ) > (n : ℝ) / 2 - Real.log (S₀ / K) * (2 * σ * √dt)),
        ((n.factorial : ℝ) / (((n - 1).factorial * i.factorial : ℕ) : ℝ)) *
          p ^ i * (1 - p) ^ (n - 1) :=
  rfl

/-- Counterexample showing that at `n = 2`, `p = 1 / 2`, the misprinted binomial weights sum to
`13 / 8 ≠ 1` and therefore do not form a probability distribution. -/
theorem erratum_misprintedBinomialWeights_not_prob :
    ∑ i ∈ Finset.range 3,
        ((2 : ℕ).factorial / ((2 - 1).factorial * i.factorial) : ℝ) *
          (1 / 2) ^ i * (1 - 1 / 2) ^ (2 - 1) = 13 / 8 ∧
      ∑ i ∈ Finset.range 3,
        ((2 : ℕ).factorial / ((2 - 1).factorial * i.factorial) : ℝ) *
          (1 / 2) ^ i * (1 - 1 / 2) ^ (2 - 1) ≠ 1 := by
  have hsum :
      ∑ i ∈ Finset.range 3,
          ((2 : ℕ).factorial / ((2 - 1).factorial * i.factorial) : ℝ) *
            (1 / 2) ^ i * (1 - 1 / 2) ^ (2 - 1) = 13 / 8 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  norm_num

private lemma filter_range_four_gt_three_halves :
    (Finset.range (3 + 1)).filter
        (fun i : ℕ ↦
          (i : ℝ) > ((3 : ℕ) : ℝ) / 2 - Real.log ((100 : ℝ) / 100) * (2 * (1 / 5) * √1)) =
      {2, 3} := by
  have hcongr :
      (Finset.range (3 + 1)).filter
          (fun i : ℕ ↦
            (i : ℝ) > ((3 : ℕ) : ℝ) / 2 - Real.log ((100 : ℝ) / 100) * (2 * (1 / 5) * √1)) =
        (Finset.range 4).filter (fun i : ℕ ↦ 2 ≤ i) := by
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    interval_cases i <;> simp <;> norm_num
  rw [hcongr]
  decide

/-- Counterexample showing that at `n = 3`, `S₀ = 100`, `K = 100`, `r = 0`, `T = 3`, `σ = 1 / 5`
(`dt = 1`, `p = 1 / 2`), the misprinted call formula using `misprintedPaperA1` and
`misprintedPaperA2` evaluates to `25 / 16 * (Real.exp (1 / 5) - 1)`, whereas
`paperBinomCallPrice 3 100 100 0 3 (1 / 5) =
25 / 2 * (3 * Real.exp (1 / 5) + Real.exp (3 / 5) - 4)`, and the two are strictly unequal. -/
theorem erratum_misprintedA1A2_ne_callPrice :
    let misprintedCall : ℝ :=
      Real.exp (-0 * 3) *
        (100 * misprintedPaperA1 3 100 100 (1 / 2)
            (binomUp (1 / 5) 1) (binomDown (1 / 5) 1) (1 / 5) 1 -
          100 * misprintedPaperA2 3 100 100 (1 / 2) (1 / 5) 1)
    misprintedCall = 25 / 16 * (Real.exp (1 / 5) - 1) ∧
      paperBinomCallPrice 3 100 100 0 3 (1 / 5) =
        25 / 2 * (3 * Real.exp (1 / 5) + Real.exp (3 / 5) - 4) ∧
      misprintedCall < paperBinomCallPrice 3 100 100 0 3 (1 / 5) ∧
      misprintedCall ≠ paperBinomCallPrice 3 100 100 0 3 (1 / 5) := by
  intro misprintedCall
  have hmisp_eq : misprintedCall = 25 / 16 * (Real.exp (1 / 5) - 1) := by
    dsimp only [misprintedCall]
    rw [misprintedPaperA1_apply, misprintedPaperA2_apply, filter_range_four_gt_three_halves]
    have hsum1 :
        ∑ i ∈ ({2, 3} : Finset ℕ),
            (((3 : ℕ).factorial : ℝ) / (((3 - 1).factorial * i.factorial : ℕ) : ℝ)) *
              (1 / 2 : ℝ) ^ i * (1 - (1 / 2 : ℝ)) ^ (3 - 1) *
              binomUp (1 / 5) 1 ^ i * binomDown (1 / 5) 1 ^ (3 - 1) =
          3 / 32 + 1 / 64 * Real.exp (1 / 5) := by
      rw [Finset.sum_pair (by decide)]
      rw [binomUp_apply, binomDown_apply]
      simp only [Real.sqrt_one, mul_one]
      have hu2d2 : Real.exp (1 / 5 : ℝ) ^ 2 * Real.exp (-(1 / 5 : ℝ)) ^ (3 - 1) = 1 := by
        rw [show 3 - 1 = 2 from rfl, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      have hu3d2 :
          Real.exp (1 / 5 : ℝ) ^ 3 * Real.exp (-(1 / 5 : ℝ)) ^ (3 - 1) = Real.exp (1 / 5) := by
        rw [show 3 - 1 = 2 from rfl, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        norm_num
      have hfac2 :
          (((3 : ℕ).factorial : ℝ) / (((3 - 1).factorial * (2 : ℕ).factorial : ℕ) : ℝ)) =
            3 / 2 := by
        norm_num [Nat.factorial]
      have hfac3 :
          (((3 : ℕ).factorial : ℝ) / (((3 - 1).factorial * (3 : ℕ).factorial : ℕ) : ℝ)) =
            1 / 2 := by
        norm_num [Nat.factorial]
      rw [mul_assoc _ (Real.exp (1 / 5 : ℝ) ^ 2), hu2d2, mul_assoc _ (Real.exp (1 / 5 : ℝ) ^ 3),
        hu3d2, hfac2, hfac3]
      norm_num
    have hsum2 :
        ∑ i ∈ ({2, 3} : Finset ℕ),
            (((3 : ℕ).factorial : ℝ) / (((3 - 1).factorial * i.factorial : ℕ) : ℝ)) *
              (1 / 2 : ℝ) ^ i * (1 - (1 / 2 : ℝ)) ^ (3 - 1) =
          7 / 64 := by
      rw [Finset.sum_pair (by decide)]
      norm_num [Nat.factorial]
    rw [hsum1, hsum2]
    norm_num
    ring
  have hpaper_eq :
      paperBinomCallPrice 3 100 100 0 3 (1 / 5) =
        25 / 2 * (3 * Real.exp (1 / 5) + Real.exp (3 / 5) - 4) := by
    rw [paperBinomCallPrice_def, latticeBackwardPrice_zero_eq_sum]
    have hdt : (3 : ℝ) / ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [hdt, paperLinearUpProb_zero_rate]
    have hR : binomGrossRate 0 1 = 1 := by simp [binomGrossRate_apply]
    rw [hR, one_pow, inv_one, one_mul, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      pow_zero, pow_one, mul_one, one_mul, Nat.sub_zero, Nat.sub_self,
      ProbabilityTheory.callPayoff_apply, binomUp_apply, binomDown_apply, Real.sqrt_one]
    have hch32 : Nat.choose 3 2 = 3 := by decide
    rw [hch32]
    norm_num
    have h0 : (100 : ℝ) * Real.exp (-(1 / 5 : ℝ)) ^ 3 ≤ 100 := by
      have hexp : Real.exp (-(1 / 5 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hpow : Real.exp (-(1 / 5 : ℝ)) ^ 3 ≤ 1 ^ 3 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp 3
      linarith
    have h1 : (100 : ℝ) * Real.exp (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) ^ 2 ≤ 100 := by
      have heq : (100 : ℝ) * Real.exp (1 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) ^ 2 =
          100 * Real.exp (-(1 / 5 : ℝ)) := by
        rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        norm_num
      have hexp : Real.exp (-(1 / 5 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have h2 : (100 : ℝ) * Real.exp (1 / 5 : ℝ) ^ 2 * Real.exp (-(1 / 5 : ℝ)) =
        100 * Real.exp (1 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      norm_num
    have h3 : (100 : ℝ) * Real.exp (1 / 5 : ℝ) ^ 3 = 100 * Real.exp (3 / 5 : ℝ) := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h2_nonneg : 0 ≤ (100 : ℝ) * Real.exp (1 / 5 : ℝ) - 100 := by
      have : 1 ≤ Real.exp (1 / 5 : ℝ) := Real.one_le_exp (by norm_num)
      linarith
    have h3_nonneg : 0 ≤ (100 : ℝ) * Real.exp (3 / 5 : ℝ) - 100 := by
      have : 1 ≤ Real.exp (3 / 5 : ℝ) := Real.one_le_exp (by norm_num)
      linarith
    rw [h2, h3, max_eq_right (sub_nonpos.mpr h0), max_eq_right (sub_nonpos.mpr h1),
      max_eq_left h2_nonneg, max_eq_left h3_nonneg]
    ring
  have hlt : misprintedCall < paperBinomCallPrice 3 100 100 0 3 (1 / 5) := by
    rw [hmisp_eq, hpaper_eq]
    have h1 : (1 : ℝ) < Real.exp (1 / 5 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    have h3 : (1 : ℝ) < Real.exp (3 / 5 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  exact ⟨hmisp_eq, hpaper_eq, hlt, hlt.ne⟩

/-- Counterexample showing that for `n = 2`, `S₀ = 100 * Real.exp 1`, `K = 100`, `T = 2`,
`σ = 1 / 4` (`dt = 1`), node `i = 0` has terminal stock
`S₀ * binomUp (1 / 4) 1 ^ 0 * binomDown (1 / 4) 1 ^ 2 = 100 * Real.exp (1 / 2) > 100 = K`
(strictly in the money), yet fails the misprinted cutoff inequality
`(0 : ℝ) > (2 : ℝ) / 2 - Real.log (S₀ / K) * (2 * (1 / 4) * √1) = 1 / 2`. -/
theorem erratum_misprintedCutoff_misses_itm :
    let S₀ : ℝ := 100 * Real.exp 1
    let K : ℝ := 100
    S₀ * binomUp (1 / 4) 1 ^ 0 * binomDown (1 / 4) 1 ^ 2 = 100 * Real.exp (1 / 2) ∧
      K < S₀ * binomUp (1 / 4) 1 ^ 0 * binomDown (1 / 4) 1 ^ 2 ∧
      (2 : ℝ) / 2 - Real.log (S₀ / K) * (2 * (1 / 4) * √1) = 1 / 2 ∧
      ¬ ((0 : ℝ) > (2 : ℝ) / 2 - Real.log (S₀ / K) * (2 * (1 / 4) * √1)) := by
  intro S₀ K
  have hstk :
      S₀ * binomUp (1 / 4) 1 ^ 0 * binomDown (1 / 4) 1 ^ 2 = 100 * Real.exp (1 / 2) := by
    dsimp only [S₀]
    rw [binomUp_apply, binomDown_apply]
    simp only [pow_zero, mul_one, Real.sqrt_one]
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    norm_num
  have hitm : K < S₀ * binomUp (1 / 4) 1 ^ 0 * binomDown (1 / 4) 1 ^ 2 := by
    rw [hstk]
    dsimp only [K]
    have hexp : (1 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hcut : (2 : ℝ) / 2 - Real.log (S₀ / K) * (2 * (1 / 4) * √1) = 1 / 2 := by
    dsimp only [S₀, K]
    have hdiv : 100 * Real.exp 1 / 100 = Real.exp 1 := by ring
    rw [hdiv, Real.log_exp]
    norm_num
  have hfail : ¬ ((0 : ℝ) > (2 : ℝ) / 2 - Real.log (S₀ / K) * (2 * (1 / 4) * √1)) := by
    rw [hcut]
    norm_num
  exact ⟨hstk, hitm, hcut, hfail⟩

/-- Repaired two-tail Cox--Ross--Rubinstein call option pricing formula: for `1 ≤ n`, `0 < S₀`,
`0 < K`, `0 < T`, and `|r| * √(T / n) < σ`, `crrBinomCallPrice n S₀ K r T σ` decomposes into
`S₀ * binomStockTail - K * (binomGrossRate r (T / n) ^ n)⁻¹ * binomBondTail`, equivalently
`S₀ * binomStockTail - Real.exp (-r * T) * K * binomBondTail`. -/
theorem repaired_crrBinomCallPrice_two_tail_formula {n : ℕ} (hn : 1 ≤ n)
    {S₀ K r T σ : ℝ} (hS₀ : 0 < S₀) (hK : 0 < K) (hT : 0 < T)
    (hrσ : |r| * √(T / n) < σ) :
    crrBinomCallPrice n S₀ K r T σ =
      S₀ * binomStockTail n S₀ (binomGrossRate r (T / n))
          (binomUp σ (T / n)) (binomDown σ (T / n)) K -
        K * (binomGrossRate r (T / n) ^ n)⁻¹ *
          binomBondTail n S₀ (binomGrossRate r (T / n))
            (binomUp σ (T / n)) (binomDown σ (T / n)) K ∧
      crrBinomCallPrice n S₀ K r T σ =
        S₀ * binomStockTail n S₀ (binomGrossRate r (T / n))
            (binomUp σ (T / n)) (binomDown σ (T / n)) K -
          Real.exp (-r * T) * K *
            binomBondTail n S₀ (binomGrossRate r (T / n))
              (binomUp σ (T / n)) (binomDown σ (T / n)) K := by
  have hmain := crrBinomCallPrice_eq_sub_tails hn hS₀ hK hT hrσ
  refine ⟨hmain, ?_⟩
  have hdisc : (binomGrossRate r (T / n) ^ n)⁻¹ = Real.exp (-r * T) := by
    rw [binomGrossRate_apply, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  rw [hmain, hdisc]
  ring

end BinomialTailDiscrepancy

end Papers.arxiv_2207_09033
