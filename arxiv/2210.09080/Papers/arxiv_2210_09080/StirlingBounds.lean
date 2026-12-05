module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import PaperLib.Analysis.SpecialFunctions.StirlingGamma
public import Papers.arxiv_2210_09080.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stirling, Robbins, and Gordon Bounds for Approximate Likelihood Ratios

This module formalizes the Stirling-type factorial and Gamma-ratio inequalities, asymptotic power
and exponential-ratio limits, the logarithmic fudge function, and the vector Robbins sandwich
bounds developed in `arXiv:2210.09080v1` (`initial_droplet/bounds.tex` and
`initial_droplet/{without_repl,comp_het,dens_het}.tex`).

Starting from Binet's first integral representation (`Real.log_Gamma_eq_binetMu`) and unit-step
functional equation (`Real.binetMu_sub_add_one`), we extend the Robbins–Gordon lower bound
`1 / (12 * t + 1) < Real.binetMu t` and its multiplicative `Real.Gamma` counterpart from `[1, ∞)`
to all `0 < t` (Gordon 1994), derive exact remainder identities and strict two-sided bounds for
factorial and Gamma ratios, prove the rational-power and exponential-ratio limits (with a sharp
counterexample at `α = 0`), establish the limit of the fudge function and Robbins–Gordon asymptotic
consistency, and develop the vector Robbins functions `lowerRobbins` and `upperRobbins`.

## Main declarations

* `Papers.«arxiv-2210.09080».one_div_twelve_mul_add_one_lt_binetMu_of_pos`,
  `Papers.«arxiv-2210.09080».sqrt_two_pi_mul_rpow_exp_lt_Gamma_of_pos`,
  `Papers.«arxiv-2210.09080».gordon_gamma_double_bound`: continuous Robbins–Gordon bounds (`0 < t`).
* `Papers.«arxiv-2210.09080».log_factorial_ratio_eq_robbinsRem_sub`,
  `Papers.«arxiv-2210.09080».factorial_ratio_stirling_lower`,
  `Papers.«arxiv-2210.09080».factorial_ratio_stirling_upper`,
  `Papers.«arxiv-2210.09080».factorial_ratio_stirling_bounds`,
  `Papers.«arxiv-2210.09080».factorial_stirling_lower`,
  `Papers.«arxiv-2210.09080».factorial_stirling_upper`,
  `Papers.«arxiv-2210.09080».factorial_stirling_bounds`: Robbins bounds for factorial ratios.
* `Papers.«arxiv-2210.09080».simple_lhospital_tendsto`,
  `Papers.«arxiv-2210.09080».simple_lhospital_counterexample_alpha_zero`,
  `Papers.«arxiv-2210.09080».exponential_ratios_tendsto`,
  `Papers.«arxiv-2210.09080».exponential_ratios_tendsto_exp_sub`: power and exponential-ratio
  limits as `x → ∞`, plus the `α = 0` counterexample.
* `Papers.«arxiv-2210.09080».log_gamma_ratio_eq_binetMu_sub`,
  `Papers.«arxiv-2210.09080».gamma_stirling_lower`,
  `Papers.«arxiv-2210.09080».gamma_stirling_upper`,
  `Papers.«arxiv-2210.09080».gamma_stirling_bounds`,
  `Papers.«arxiv-2210.09080».tendsto_gamma_ratio_div_rpow`,
  `Papers.«arxiv-2210.09080».tendsto_factorial_ratio_div_pow`: Gordon bounds and asymptotic power
  equivalences for Gamma and factorial ratios.
* `Papers.«arxiv-2210.09080».fudgeFunction`, `Papers.«arxiv-2210.09080».fudgeFunction_def`,
  `Papers.«arxiv-2210.09080».fudgeFunction_zero_middle`,
  `Papers.«arxiv-2210.09080».exp_fudgeFunction`, `Papers.«arxiv-2210.09080».tendsto_fudgeFunction`,
  `Papers.«arxiv-2210.09080».factorial_eq_mul_gamma_and_pred`,
  `Papers.«arxiv-2210.09080».tendsto_gordon_robbins_stirling_ratio`: the fudge function `Φ(x, y, z)`
  and asymptotic consistency of Gordon and Robbins bounds.
* `Papers.«arxiv-2210.09080».lowerRobbins`, `Papers.«arxiv-2210.09080».lowerRobbins_def`,
  `Papers.«arxiv-2210.09080».upperRobbins`, `Papers.«arxiv-2210.09080».upperRobbins_def`,
  `Papers.«arxiv-2210.09080».upperRobbins_eq_neg_lowerRobbins`,
  `Papers.«arxiv-2210.09080».lowerRobbins_eq_neg_upperRobbins`,
  `Papers.«arxiv-2210.09080».lowerRobbins_eq_total_add_sum`,
  `Papers.«arxiv-2210.09080».upperRobbins_eq_total_add_sum`,
  `Papers.«arxiv-2210.09080».lowerRobbins_add_total_eq`,
  `Papers.«arxiv-2210.09080».upperRobbins_add_total_eq`,
  `Papers.«arxiv-2210.09080».lowerRobbins_lt_binetMu_sum`,
  `Papers.«arxiv-2210.09080».binetMu_sum_lt_upperRobbins`,
  `Papers.«arxiv-2210.09080».lowerRobbins_lt_robbinsRem_sum`,
  `Papers.«arxiv-2210.09080».robbinsRem_sum_lt_upperRobbins`,
  `Papers.«arxiv-2210.09080».lowerRobbins_lt_upperRobbins`,
  `Papers.«arxiv-2210.09080».tendsto_lowerRobbins_zero`,
  `Papers.«arxiv-2210.09080».tendsto_upperRobbins_zero`: vector Robbins functions and bounds.

## Source correspondence

* `initial_droplet/bounds.tex:4–20` (`\label{lem:factorial_stirling}`,
  `\label{eq:factorial_stirling}`): `log_factorial_ratio_eq_robbinsRem_sub`,
  `factorial_ratio_stirling_lower`, `factorial_ratio_stirling_upper`,
  `factorial_ratio_stirling_bounds`, `factorial_stirling_lower`, `factorial_stirling_upper`,
  `factorial_stirling_bounds`, `tendsto_factorial_ratio_div_pow`
* `initial_droplet/bounds.tex:22–29` (`\label{lem:simple_lhospital}`): `simple_lhospital_tendsto`,
  `simple_lhospital_counterexample_alpha_zero`
* `initial_droplet/bounds.tex:31–41` (`\label{lem:exponential_ratios}`):
  `exponential_ratios_tendsto`, `exponential_ratios_tendsto_exp_sub`
* `initial_droplet/bounds.tex:43–62` (`\label{lem:gamma_stirling}`, `\label{eq:gamma_stirling}`):
  `one_div_twelve_mul_add_one_lt_binetMu_of_pos`, `sqrt_two_pi_mul_rpow_exp_lt_Gamma_of_pos`,
  `gordon_gamma_double_bound`, `log_gamma_ratio_eq_binetMu_sub`, `gamma_stirling_lower`,
  `gamma_stirling_upper`, `gamma_stirling_bounds`, `tendsto_gamma_ratio_div_rpow`
* `initial_droplet/bounds.tex:64–88` (`\label{eq:fudge_function}`, `\label{lem:fudge_function}`,
  `\label{sec:comm-about-robb}`): `fudgeFunction`, `fudgeFunction_def`,
  `fudgeFunction_zero_middle`, `exp_fudgeFunction`, `tendsto_fudgeFunction`,
  `factorial_eq_mul_gamma_and_pred`, `tendsto_gordon_robbins_stirling_ratio`
* `initial_droplet/without_repl.tex:147–159` (`\label{eq:lRobbins}`, `\label{eq:uRobbins}`),
  `initial_droplet/comp_het.tex:133–137` (`\label{eq:DM_Robbins}`), &
  `initial_droplet/dens_het.tex:235–279` (`\label{eq:hNBDM_Robbins_hierarchical}`):
  `lowerRobbins`, `lowerRobbins_def`, `upperRobbins`, `upperRobbins_def`,
  `upperRobbins_eq_neg_lowerRobbins`, `lowerRobbins_eq_neg_upperRobbins`,
  `lowerRobbins_eq_total_add_sum`, `upperRobbins_eq_total_add_sum`, `lowerRobbins_add_total_eq`,
  `upperRobbins_add_total_eq`, `lowerRobbins_lt_binetMu_sum`, `binetMu_sum_lt_upperRobbins`,
  `lowerRobbins_lt_robbinsRem_sum`, `robbinsRem_sum_lt_upperRobbins`,
  `lowerRobbins_lt_upperRobbins`, `tendsto_lowerRobbins_zero`, `tendsto_upperRobbins_zero`

## Formalization notes

* `initial_droplet/bounds.tex:22–26` (`\label{lem:simple_lhospital}`, `arXiv:2210.09080v1`): the
  compiled statement quantifies over arbitrary `α, c, y₁, y₂ ∈ ℝ` without excluding `α = 0`. When
  `α = 0`, `(α * x + y₁) / (α * x + y₂)` reduces to `y₁ / y₂` independently of `x`, so for
  `y₁ = 2`, `y₂ = 1`, `c = 1` the expression equals `2` for all `x` and does not converge to `1`
  (`simple_lhospital_counterexample_alpha_zero`). Requiring `α ≠ 0` gives the sharp statement
  (`simple_lhospital_tendsto`), and every downstream use in `arXiv:2210.09080v1` satisfies `0 < α`.
-/

public section

namespace Papers.arxiv_2210_09080

open Filter Topology

noncomputable section

/-! ### Gordon's Continuous Stirling–Robbins Lower Bound on `(0, ∞)` -/

section GordonGammaBounds

private def gordonStepGap (u : ℝ) : ℝ :=
  Real.log (1 + u) - Real.log (1 - u) -
    (72 * u + 24 * u ^ 2 - 46 * u ^ 3) / (36 + 12 * u - 35 * u ^ 2)

private def gordonStepGapDeriv (u : ℝ) : ℝ :=
  2 * u ^ 3 * (576 - 660 * u - 552 * u ^ 2 + 805 * u ^ 3) /
    ((1 - u ^ 2) * (36 + 12 * u - 35 * u ^ 2) ^ 2)

private theorem hasDerivAt_gordonStepGap {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt gordonStepGap (gordonStepGapDeriv x) x := by
  have h1p : 0 < 1 + x := by linarith
  have h1m : 0 < 1 - x := by linarith
  have hden_pos : 0 < 36 + 12 * x - 35 * x ^ 2 := by nlinarith
  have hlog1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id' x)).log h1p.ne'
  have hlog2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - x)) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).log h1m.ne').congr_deriv (by dsimp; ring)
  have hnum : HasDerivAt (fun y : ℝ ↦ 72 * y + 24 * y ^ 2 - 46 * y ^ 3)
      (72 + 48 * x - 138 * x ^ 2) x :=
    ((((hasDerivAt_id' x).const_mul (72 : ℝ)).add
      (((hasDerivAt_id' x).pow 2).const_mul (24 : ℝ))).sub
      (((hasDerivAt_id' x).pow 3).const_mul (46 : ℝ))).congr_deriv (by ring)
  have hden : HasDerivAt (fun y : ℝ ↦ 36 + 12 * y - 35 * y ^ 2) (12 - 70 * x) x :=
    (((hasDerivAt_const x (36 : ℝ)).add ((hasDerivAt_id' x).const_mul (12 : ℝ))).sub
      (((hasDerivAt_id' x).pow 2).const_mul (35 : ℝ))).congr_deriv (by ring)
  refine ((hlog1.sub hlog2).sub (hnum.div hden hden_pos.ne')).congr_deriv ?_
  dsimp only [gordonStepGapDeriv]
  have hx12 : 0 < 1 - x ^ 2 := by nlinarith
  have hlog_sum : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
    rw [div_sub_div _ _ h1p.ne' h1m.ne', div_eq_div_iff (mul_ne_zero h1p.ne' h1m.ne') hx12.ne']
    ring
  rw [hlog_sum, div_sub_div _ _ hx12.ne' (pow_ne_zero 2 hden_pos.ne')]
  congr 1; ring

private theorem gordonStepGap_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < gordonStepGap u := by
  have hcont : ContinuousOn gordonStepGap (Set.Icc 0 u) := fun x hx ↦
    (hasDerivAt_gordonStepGap hx.1 (lt_of_le_of_lt hx.2 hu1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope gordonStepGap gordonStepGapDeriv hu0 hcont
    fun x hx ↦ hasDerivAt_gordonStepGap hx.1.le (lt_trans hx.2 hu1)
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := lt_trans hc.2 hu1
  have hpoly : 0 < 576 - 660 * c - 552 * c ^ 2 + 805 * c ^ 3 := by
    nlinarith [mul_nonneg hc0.le (sq_nonneg (c - 1)), sq_nonneg (2116 * c - 1465)]
  have h1c2 : 0 < 1 - c ^ 2 := by nlinarith
  have hden : 0 < 36 + 12 * c - 35 * c ^ 2 := by nlinarith
  have hderiv_pos : 0 < gordonStepGapDeriv c := by dsimp only [gordonStepGapDeriv]; positivity
  have hg0 : gordonStepGap 0 = 0 := by simp [gordonStepGap]
  rw [hg0, sub_zero, sub_zero] at hslope
  exact (div_pos_iff_of_pos_right hu0).mp (hslope ▸ hderiv_pos)

/-- Continuous Robbins–Gordon logarithmic lower bound `1 / (12 * t + 1) < Real.binetMu t` across
the entire positive half-line `0 < t` (`initial_droplet/bounds.tex:45`, Gordon 1994). -/
theorem one_div_twelve_mul_add_one_lt_binetMu_of_pos {t : ℝ} (ht : 0 < t) :
    1 / (12 * t + 1) < Real.binetMu t := by
  let u : ℝ := 1 / (2 * t + 1)
  have hgap := gordonStepGap_pos (by positivity : 0 < u)
    ((div_lt_one (by positivity)).mpr (by linarith))
  have hlog_eq : Real.log (1 + u) - Real.log (1 - u) = Real.log ((t + 1) / t) := by
    have hdiv_u : (1 + u) / (1 - u) = (t + 1) / t := by
      dsimp only [u]; field_simp [ht.ne', (by positivity : (2 * t + 1) ≠ 0)]; ring
    rw [← Real.log_div (by dsimp only [u]; positivity)
      (by have : u < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith), hdiv_u]
  have hrat_eq : (72 * u + 24 * u ^ 2 - 46 * u ^ 3) / (36 + 12 * u - 35 * u ^ 2) =
      (1 + (1 / (12 * t + 1) - 1 / (12 * t + 13))) / (t + 1 / 2) := by
    have hu0 : 0 < u := by positivity
    have hu1 : u < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [div_eq_div_iff (by nlinarith) (by positivity)]
    dsimp only [u]
    field_simp [(by positivity : (2 * t + 1) ≠ 0), (by positivity : (12 * t + 1) ≠ 0),
      (by positivity : (12 * t + 13) ≠ 0)]
    ring
  dsimp only [gordonStepGap] at hgap
  rw [hlog_eq, hrat_eq, sub_pos, div_lt_iff₀ (by positivity)] at hgap
  have hshift : 1 / (12 * t + 13) < Real.binetMu (t + 1) := by
    have h := Real.one_div_twelve_mul_add_one_lt_binetMu (t := t + 1) (by linarith)
    rwa [show 12 * (t + 1) + 1 = 12 * t + 13 by ring] at h
  linarith [Real.binetMu_sub_add_one ht]

/-- Continuous Gordon multiplicative lower bound
`√(2 * π) * t ^ (t - 1 / 2) * exp (-t) * exp (1 / (12 * t + 1)) < Real.Gamma t` for all `0 < t`
(`initial_droplet/bounds.tex:45`, Gordon 1994). -/
theorem sqrt_two_pi_mul_rpow_exp_lt_Gamma_of_pos {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) *
      Real.exp (1 / (12 * t + 1)) < Real.Gamma t := by
  have hlog : (t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2 + 1 / (12 * t + 1) <
      Real.log (Real.Gamma t) := by
    rw [Real.log_Gamma_eq_binetMu ht]
    linarith [one_div_twelve_mul_add_one_lt_binetMu_of_pos ht]
  have hexp := Real.exp_lt_exp.mpr hlog
  have hsqrt : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
  have hrpow : Real.exp ((t - 1 / 2) * Real.log t) = t ^ (t - 1 / 2) := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  rwa [show (t - 1 / 2) * Real.log t - t + Real.log (2 * Real.pi) / 2 + 1 / (12 * t + 1) =
      Real.log (2 * Real.pi) / 2 + (t - 1 / 2) * Real.log t + -t + 1 / (12 * t + 1) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add, hsqrt, hrpow,
    Real.exp_log (Real.Gamma_pos_of_pos ht)] at hexp

/-- Two-sided continuous Gordon–Stirling bounds for `Real.Gamma t` across all `0 < t`
(`initial_droplet/bounds.tex:45`). -/
theorem gordon_gamma_double_bound {t : ℝ} (ht : 0 < t) :
    Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) *
        Real.exp (1 / (12 * t + 1)) < Real.Gamma t ∧
      Real.Gamma t <
        Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t) * Real.exp (1 / (12 * t)) :=
  ⟨sqrt_two_pi_mul_rpow_exp_lt_Gamma_of_pos ht, Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp ht⟩

end GordonGammaBounds

/-! ### Factorial-Ratio Stirling Bounds (`initial_droplet/bounds.tex:4–18`) -/

section FactorialStirling

/-- Exact logarithmic identity expressing the normalized factorial ratio in terms of the Robbins
remainder difference `Real.robbinsRem k - Real.robbinsRem n` for `1 ≤ n` and `1 ≤ k`
(`initial_droplet/bounds.tex:11–13`, `eq:factorial_stirling`). -/
theorem log_factorial_ratio_eq_robbinsRem_sub {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Real.log (((k.factorial : ℝ) / (n.factorial : ℝ)) /
        (Real.exp (-((k : ℝ) - (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) + 1 / 2) *
          (n : ℝ) ^ ((k : ℝ) - (n : ℝ)))) =
      Real.robbinsRem k - Real.robbinsRem n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_fac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hk_fac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hexp_pos : 0 < Real.exp (-((k : ℝ) - (n : ℝ))) := Real.exp_pos _
  have hrpow1_pos : 0 < ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) + 1 / 2) :=
    Real.rpow_pos_of_pos (div_pos hk_pos hn_pos) _
  have hrpow2_pos : 0 < (n : ℝ) ^ ((k : ℝ) - (n : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  rw [Real.log_div (div_pos hk_fac hn_fac).ne'
      (mul_pos (mul_pos hexp_pos hrpow1_pos) hrpow2_pos).ne',
    Real.log_div hk_fac.ne' hn_fac.ne',
    Real.log_mul (mul_pos hexp_pos hrpow1_pos).ne' hrpow2_pos.ne',
    Real.log_mul hexp_pos.ne' hrpow1_pos.ne',
    Real.log_exp, Real.log_rpow (div_pos hk_pos hn_pos), Real.log_div hk_pos.ne' hn_pos.ne',
    Real.log_rpow hn_pos, Real.robbinsRem_def, Real.robbinsRem_def,
    Real.log_mul (by positivity) hk_pos.ne', Real.log_mul (by positivity) hn_pos.ne']
  ring

/-- Strict lower Robbins bound for the normalized factorial ratio `k! / n!` when `1 ≤ n` and
`1 ≤ k`, allowing arbitrary positive or negative integer shifts `m = k - n`
(`initial_droplet/bounds.tex:10–13`, `eq:factorial_stirling`). -/
theorem factorial_ratio_stirling_lower {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 / (12 * (k : ℝ) + 1) - 1 / (12 * (n : ℝ)) <
      Real.log (((k.factorial : ℝ) / (n.factorial : ℝ)) /
        (Real.exp (-((k : ℝ) - (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) + 1 / 2) *
          (n : ℝ) ^ ((k : ℝ) - (n : ℝ)))) := by
  rw [log_factorial_ratio_eq_robbinsRem_sub hn hk]
  linarith [Real.one_div_twelve_mul_add_one_lt_robbinsRem hk,
    Real.robbinsRem_lt_one_div_twelve_mul hn]

/-- Strict upper Robbins bound for the normalized factorial ratio `k! / n!` when `1 ≤ n` and
`1 ≤ k` (`initial_droplet/bounds.tex:11–14`, `eq:factorial_stirling`). -/
theorem factorial_ratio_stirling_upper {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Real.log (((k.factorial : ℝ) / (n.factorial : ℝ)) /
        (Real.exp (-((k : ℝ) - (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) + 1 / 2) *
          (n : ℝ) ^ ((k : ℝ) - (n : ℝ)))) <
      1 / (12 * (k : ℝ)) - 1 / (12 * (n : ℝ) + 1) := by
  rw [log_factorial_ratio_eq_robbinsRem_sub hn hk]
  linarith [Real.robbinsRem_lt_one_div_twelve_mul hk,
    Real.one_div_twelve_mul_add_one_lt_robbinsRem hn]

/-- Two-sided strict Robbins sandwich bounds for the normalized factorial ratio `k! / n!`
(`1 ≤ n`, `1 ≤ k`; `initial_droplet/bounds.tex:8–16`, `eq:factorial_stirling`). -/
theorem factorial_ratio_stirling_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    1 / (12 * (k : ℝ) + 1) - 1 / (12 * (n : ℝ)) <
        Real.log (((k.factorial : ℝ) / (n.factorial : ℝ)) /
          (Real.exp (-((k : ℝ) - (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) + 1 / 2) *
            (n : ℝ) ^ ((k : ℝ) - (n : ℝ)))) ∧
      Real.log (((k.factorial : ℝ) / (n.factorial : ℝ)) /
          (Real.exp (-((k : ℝ) - (n : ℝ))) * ((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) + 1 / 2) *
            (n : ℝ) ^ ((k : ℝ) - (n : ℝ)))) <
        1 / (12 * (k : ℝ)) - 1 / (12 * (n : ℝ) + 1) :=
  ⟨factorial_ratio_stirling_lower hn hk, factorial_ratio_stirling_upper hn hk⟩

/-- Strict lower Robbins bound for `(n + m)! / n!` with `n m : ℕ` and `1 ≤ n`
(`initial_droplet/bounds.tex:10–13`, `eq:factorial_stirling`). -/
theorem factorial_stirling_lower {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    1 / (12 * ((n : ℝ) + (m : ℝ)) + 1) - 1 / (12 * (n : ℝ)) <
      Real.log ((((n + m).factorial : ℝ) / (n.factorial : ℝ)) /
        (Real.exp (-(m : ℝ)) * (((n : ℝ) + (m : ℝ)) / (n : ℝ)) ^ ((n : ℝ) + (m : ℝ) + 1 / 2) *
          (n : ℝ) ^ (m : ℝ))) := by
  simpa [Nat.cast_add, add_sub_cancel_left] using
    factorial_ratio_stirling_lower hn (Nat.le_add_right_of_le hn : 1 ≤ n + m)

/-- Strict upper Robbins bound for `(n + m)! / n!` with `n m : ℕ` and `1 ≤ n`
(`initial_droplet/bounds.tex:11–14`, `eq:factorial_stirling`). -/
theorem factorial_stirling_upper {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Real.log ((((n + m).factorial : ℝ) / (n.factorial : ℝ)) /
        (Real.exp (-(m : ℝ)) * (((n : ℝ) + (m : ℝ)) / (n : ℝ)) ^ ((n : ℝ) + (m : ℝ) + 1 / 2) *
          (n : ℝ) ^ (m : ℝ))) <
      1 / (12 * ((n : ℝ) + (m : ℝ))) - 1 / (12 * (n : ℝ) + 1) := by
  simpa [Nat.cast_add, add_sub_cancel_left] using
    factorial_ratio_stirling_upper hn (Nat.le_add_right_of_le hn : 1 ≤ n + m)

/-- Two-sided strict Robbins bounds for `(n + m)! / n!` with `n m : ℕ` and `1 ≤ n`
(`initial_droplet/bounds.tex:8–16`, `lem:factorial_stirling`). -/
theorem factorial_stirling_bounds {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    1 / (12 * ((n : ℝ) + (m : ℝ)) + 1) - 1 / (12 * (n : ℝ)) <
        Real.log ((((n + m).factorial : ℝ) / (n.factorial : ℝ)) /
          (Real.exp (-(m : ℝ)) * (((n : ℝ) + (m : ℝ)) / (n : ℝ)) ^ ((n : ℝ) + (m : ℝ) + 1 / 2) *
            (n : ℝ) ^ (m : ℝ))) ∧
      Real.log ((((n + m).factorial : ℝ) / (n.factorial : ℝ)) /
          (Real.exp (-(m : ℝ)) * (((n : ℝ) + (m : ℝ)) / (n : ℝ)) ^ ((n : ℝ) + (m : ℝ) + 1 / 2) *
            (n : ℝ) ^ (m : ℝ))) <
        1 / (12 * ((n : ℝ) + (m : ℝ))) - 1 / (12 * (n : ℝ) + 1) :=
  ⟨factorial_stirling_lower hn m, factorial_stirling_upper hn m⟩

end FactorialStirling

/-! ### Rational-Power and Exponential-Ratio Limits (`initial_droplet/bounds.tex:22–41`) -/

section AsymptoticRatioLimits

/-- For any `α, c, y₁, y₂ : ℝ` with `α ≠ 0`, `((α * x + y₁) / (α * x + y₂)) ^ c` tends to `1` as
`x → ∞` (`initial_droplet/bounds.tex:22–29`, `lem:simple_lhospital` with `α ≠ 0`). -/
theorem simple_lhospital_tendsto {α : ℝ} (hα : α ≠ 0) (c y₁ y₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ ((α * x + y₁) / (α * x + y₂)) ^ c) atTop (𝓝 1) := by
  have hnum : Tendsto (fun x : ℝ ↦ α + y₁ / x) atTop (𝓝 (α + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hden : Tendsto (fun x : ℝ ↦ α + y₂ / x) atTop (𝓝 (α + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at hnum hden
  have hdiv := hnum.div hden hα
  rw [div_self hα] at hdiv
  have hrat : Tendsto (fun x : ℝ ↦ (α * x + y₁) / (α * x + y₂)) atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply]; field_simp [hx.ne']
  have hpow : Tendsto (fun u : ℝ ↦ u ^ c) (𝓝 1) (𝓝 1) := by
    simpa [Real.one_rpow] using (Real.continuousAt_rpow_const 1 c (Or.inl one_ne_zero)).tendsto
  exact hpow.comp hrat

/-- Counterexample showing that `α ≠ 0` is essential in `simple_lhospital_tendsto`
(`initial_droplet/bounds.tex:24`, `arXiv:2210.09080v1`): at `α = 0`, `y₁ = 2`, `y₂ = 1`, `c = 1`,
the function is identically `2` and does not converge to `1` as `x → ∞`. -/
theorem simple_lhospital_counterexample_alpha_zero :
    ¬ Tendsto (fun x : ℝ ↦ ((0 * x + 2) / (0 * x + 1)) ^ (1 : ℝ)) atTop (𝓝 1) := by
  intro h
  have hconst : (fun x : ℝ ↦ ((0 * x + 2) / (0 * x + 1)) ^ (1 : ℝ)) = fun _ ↦ (2 : ℝ) := by
    ext x; norm_num
  rw [hconst] at h
  have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at h21

/-- Exponential-ratio limit `lim_{x → ∞} ((α * x + y₁) / (α * x + y₂)) ^ (α * x + c) =
exp y₁ * exp (-y₂)` for `0 < α` (`initial_droplet/bounds.tex:31–41`, `lem:exponential_ratios`). -/
theorem exponential_ratios_tendsto {α : ℝ} (hα : 0 < α) (c y₁ y₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ ((α * x + y₁) / (α * x + y₂)) ^ (α * x + c)) atTop
      (𝓝 (Real.exp y₁ * Real.exp (-y₂))) := by
  have he1 : Tendsto (fun x : ℝ ↦ ((1 + (y₁ / α) / x) ^ x) ^ α) atTop (𝓝 (Real.exp y₁)) := by
    have hpow := (Real.continuousAt_rpow_const (Real.exp (y₁ / α)) α
      (Or.inl (Real.exp_ne_zero _))).tendsto.comp (Real.tendsto_one_add_div_rpow_exp (y₁ / α))
    rwa [← Real.exp_mul, div_mul_cancel₀ _ hα.ne'] at hpow
  have he2 : Tendsto (fun x : ℝ ↦ ((1 + (y₂ / α) / x) ^ x) ^ (-α)) atTop (𝓝 (Real.exp (-y₂))) := by
    have hpow := (Real.continuousAt_rpow_const (Real.exp (y₂ / α)) (-α)
      (Or.inl (Real.exp_ne_zero _))).tendsto.comp (Real.tendsto_one_add_div_rpow_exp (y₂ / α))
    rwa [← Real.exp_mul, mul_neg, div_mul_cancel₀ _ hα.ne'] at hpow
  have hprod : Tendsto
      (fun x : ℝ ↦ (((1 + (y₁ / α) / x) ^ x) ^ α * ((1 + (y₂ / α) / x) ^ x) ^ (-α)) *
        ((α * x + y₁) / (α * x + y₂)) ^ c)
      atTop (𝓝 (Real.exp y₁ * Real.exp (-y₂))) := by
    simpa [mul_one] using (he1.mul he2).mul (simple_lhospital_tendsto hα.ne' c y₁ y₂)
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (max (-y₁ / α + 1) (-y₂ / α + 1)))] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hx)
  have hx_gt1 : -y₁ / α < x := by
    linarith [le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)]
  have hx_gt2 : -y₂ / α < x := by
    linarith [le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hx)]
  have ha1 : 0 < α * x + y₁ := by linarith [(div_lt_iff₀ hα).mp hx_gt1]
  have ha2 : 0 < α * x + y₂ := by linarith [(div_lt_iff₀ hα).mp hx_gt2]
  have hb1 : 1 + (y₁ / α) / x = (α * x + y₁) / (α * x) := by field_simp [hα.ne', hx_pos.ne']
  have hb2 : 1 + (y₂ / α) / x = (α * x + y₂) / (α * x) := by field_simp [hα.ne', hx_pos.ne']
  have hb1_pos : 0 < 1 + (y₁ / α) / x := by rw [hb1]; positivity
  have hb2_pos : 0 < 1 + (y₂ / α) / x := by rw [hb2]; positivity
  have hrat : (α * x + y₁) / (α * x + y₂) = (1 + (y₁ / α) / x) / (1 + (y₂ / α) / x) := by
    rw [hb1, hb2]; field_simp [(mul_pos hα hx_pos).ne']
  rw [Real.rpow_add (div_pos ha1 ha2)]
  congr 1
  rw [← Real.rpow_mul hb1_pos.le, ← Real.rpow_mul hb2_pos.le, mul_comm x α, mul_neg,
    mul_comm x α, Real.rpow_neg hb2_pos.le, ← div_eq_mul_inv,
    ← Real.div_rpow hb1_pos.le hb2_pos.le, ← hrat]

/-- Equivalent single-exponential form `exp (y₁ - y₂)` of `exponential_ratios_tendsto` for `0 < α`
(`initial_droplet/bounds.tex:34`, `lem:exponential_ratios`). -/
theorem exponential_ratios_tendsto_exp_sub {α : ℝ} (hα : 0 < α) (c y₁ y₂ : ℝ) :
    Tendsto (fun x : ℝ ↦ ((α * x + y₁) / (α * x + y₂)) ^ (α * x + c)) atTop
      (𝓝 (Real.exp (y₁ - y₂))) := by
  rw [sub_eq_add_neg, Real.exp_add]; exact exponential_ratios_tendsto hα c y₁ y₂

end AsymptoticRatioLimits

/-! ### Gamma-Ratio Stirling–Gordon Bounds (`initial_droplet/bounds.tex:43–62`) -/

section GammaStirling

/-- Exact logarithmic identity expressing the normalized Gamma ratio `Gamma (x + β) / Gamma x` in
terms of the Binet integral difference `Real.binetMu (x + β) - Real.binetMu x` for `0 < x` and
`0 < x + β` (`initial_droplet/bounds.tex:50–54`, `eq:gamma_stirling`). -/
theorem log_gamma_ratio_eq_binetMu_sub {x β : ℝ} (hx : 0 < x) (hxβ : 0 < x + β) :
    Real.log ((Real.Gamma (x + β) / Real.Gamma x) /
        (Real.exp (-β) * ((x + β) / x) ^ (x + β - 1 / 2) * x ^ β)) =
      Real.binetMu (x + β) - Real.binetMu x := by
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hgxβ : 0 < Real.Gamma (x + β) := Real.Gamma_pos_of_pos hxβ
  have hexp_pos : 0 < Real.exp (-β) := Real.exp_pos _
  have hrpow1_pos : 0 < ((x + β) / x) ^ (x + β - 1 / 2) := Real.rpow_pos_of_pos (div_pos hxβ hx) _
  have hrpow2_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx _
  rw [Real.log_div (div_pos hgxβ hgx).ne'
      (mul_pos (mul_pos hexp_pos hrpow1_pos) hrpow2_pos).ne',
    Real.log_div hgxβ.ne' hgx.ne',
    Real.log_mul (mul_pos hexp_pos hrpow1_pos).ne' hrpow2_pos.ne',
    Real.log_mul hexp_pos.ne' hrpow1_pos.ne',
    Real.log_exp, Real.log_rpow (div_pos hxβ hx), Real.log_div hxβ.ne' hx.ne', Real.log_rpow hx,
    Real.log_Gamma_eq_binetMu hxβ, Real.log_Gamma_eq_binetMu hx]
  ring

/-- Strict lower Gordon bound for the normalized Gamma ratio `Gamma (x + β) / Gamma x` across all
`0 < x` and `0 < x + β` (`initial_droplet/bounds.tex:49–54`, `eq:gamma_stirling`). -/
theorem gamma_stirling_lower {x β : ℝ} (hx : 0 < x) (hxβ : 0 < x + β) :
    1 / (12 * (x + β) + 1) - 1 / (12 * x) <
      Real.log ((Real.Gamma (x + β) / Real.Gamma x) /
        (Real.exp (-β) * ((x + β) / x) ^ (x + β - 1 / 2) * x ^ β)) := by
  rw [log_gamma_ratio_eq_binetMu_sub hx hxβ]
  linarith [one_div_twelve_mul_add_one_lt_binetMu_of_pos hxβ, Real.binetMu_lt_inv_twelve_mul hx]

/-- Strict upper Gordon bound for the normalized Gamma ratio `Gamma (x + β) / Gamma x` across all
`0 < x` and `0 < x + β` (`initial_droplet/bounds.tex:50–56`, `eq:gamma_stirling`). -/
theorem gamma_stirling_upper {x β : ℝ} (hx : 0 < x) (hxβ : 0 < x + β) :
    Real.log ((Real.Gamma (x + β) / Real.Gamma x) /
        (Real.exp (-β) * ((x + β) / x) ^ (x + β - 1 / 2) * x ^ β)) <
      1 / (12 * (x + β)) - 1 / (12 * x + 1) := by
  rw [log_gamma_ratio_eq_binetMu_sub hx hxβ]
  linarith [Real.binetMu_lt_inv_twelve_mul hxβ, one_div_twelve_mul_add_one_lt_binetMu_of_pos hx]

/-- Two-sided strict Gordon bounds for `Gamma (x + β) / Gamma x` (`0 < x`, `0 < x + β`;
`initial_droplet/bounds.tex:46–58`, `lem:gamma_stirling`). -/
theorem gamma_stirling_bounds {x β : ℝ} (hx : 0 < x) (hxβ : 0 < x + β) :
    1 / (12 * (x + β) + 1) - 1 / (12 * x) <
        Real.log ((Real.Gamma (x + β) / Real.Gamma x) /
          (Real.exp (-β) * ((x + β) / x) ^ (x + β - 1 / 2) * x ^ β)) ∧
      Real.log ((Real.Gamma (x + β) / Real.Gamma x) /
          (Real.exp (-β) * ((x + β) / x) ^ (x + β - 1 / 2) * x ^ β)) <
        1 / (12 * (x + β)) - 1 / (12 * x + 1) :=
  ⟨gamma_stirling_lower hx hxβ, gamma_stirling_upper hx hxβ⟩

private theorem tendsto_binetMu_atTop : Tendsto Real.binetMu atTop (𝓝 0) := by
  have hup : Tendsto (fun x : ℝ ↦ (1 : ℝ) / (12 * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using (Real.binetMu_pos hx).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      using (Real.binetMu_lt_inv_twelve_mul hx).le

/-- Asymptotic power equivalence `lim_{x → ∞} Gamma (x + β) / (Gamma x * x ^ β) = 1` for every
`β : ℝ` (`initial_droplet/bounds.tex:62`). -/
theorem tendsto_gamma_ratio_div_rpow (β : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + β) / (Real.Gamma x * x ^ β)) atTop (𝓝 1) := by
  have hmu1 : Tendsto (fun x : ℝ ↦ Real.binetMu (x + β)) atTop (𝓝 0) :=
    tendsto_binetMu_atTop.comp (tendsto_atTop_add_const_right atTop β tendsto_id)
  have hdiff : Tendsto (fun x : ℝ ↦ Real.binetMu (x + β) - Real.binetMu x) atTop (𝓝 0) := by
    simpa using hmu1.sub tendsto_binetMu_atTop
  have hexp_mu : Tendsto (fun x : ℝ ↦ Real.exp (Real.binetMu (x + β) - Real.binetMu x)) atTop
      (𝓝 1) := by simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiff
  have hrat : Tendsto (fun x : ℝ ↦ ((x + β) / x) ^ (x + β - 1 / 2)) atTop (𝓝 (Real.exp β)) := by
    simpa [add_sub_assoc] using exponential_ratios_tendsto (α := 1) one_pos (β - 1 / 2) β 0
  have hprod := hexp_mu.mul (hrat.const_mul (Real.exp (-β)))
  have h1 : (1 : ℝ) * (Real.exp (-β) * Real.exp β) = 1 := by
    rw [one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-β))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxβ : 0 < x + β := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
  have hgx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
  have hgxβ : 0 < Real.Gamma (x + β) := Real.Gamma_pos_of_pos hxβ
  have hxpow : 0 < x ^ β := Real.rpow_pos_of_pos hx0 _
  have hden_pos : 0 < Real.exp (-β) * ((x + β) / x) ^ (x + β - 1 / 2) * x ^ β :=
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (div_pos hxβ hx0) _)) hxpow
  have hid := congrArg Real.exp (log_gamma_ratio_eq_binetMu_sub hx0 hxβ).symm
  rw [Real.exp_log (div_pos (div_pos hgxβ hgx) hden_pos)] at hid
  rw [hid]
  field_simp [hgx.ne', hxpow.ne', (Real.exp_pos (-β)).ne',
    (Real.rpow_pos_of_pos (div_pos hxβ hx0) (x + β - 1 / 2)).ne']

/-- Asymptotic factorial-ratio equivalence `lim_{n → ∞} (n + m)! / (n! * n ^ m) = 1` for every
`m : ℕ` (`initial_droplet/bounds.tex:20`). -/
theorem tendsto_factorial_ratio_div_pow (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + m).factorial : ℝ) / ((n.factorial : ℝ) * (n : ℝ) ^ m))
      atTop (𝓝 1) := by
  have hgam := (tendsto_gamma_ratio_div_rpow (m : ℝ)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlhosp := (simple_lhospital_tendsto (α := 1) one_ne_zero (m : ℝ) 1 0).comp
    tendsto_natCast_atTop_atTop
  have hmul := hgam.mul hlhosp
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp_apply, one_mul, add_zero]
  have harg : (n : ℝ) + 1 + (m : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.div_rpow hn1_pos.le hn_pos.le, Real.rpow_natCast, Real.rpow_natCast]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), pow_ne_zero m hn1_pos.ne',
    pow_ne_zero m hn_pos.ne']

end GammaStirling

/-! ### Logarithmic Fudge Function and Robbins–Gordon Consistency (`bounds.tex:64–88`) -/

section FudgeFunction

/-- Logarithmic fudge function `Φ(x, y, z) = (x + z) * (log (x + y) - log x)`
(`initial_droplet/bounds.tex:67`, `eq:fudge_function`). -/
def fudgeFunction (x y z : ℝ) : ℝ :=
  (x + z) * (Real.log (x + y) - Real.log x)

theorem fudgeFunction_def (x y z : ℝ) :
    fudgeFunction x y z = (x + z) * (Real.log (x + y) - Real.log x) :=
  (rfl)

@[simp, grind =]
theorem fudgeFunction_zero_middle (x z : ℝ) : fudgeFunction x 0 z = 0 := by
  simp [fudgeFunction]

/-- Exponential identity `exp (fudgeFunction x y z) = ((x + y) / x) ^ (x + z)` for `0 < x` and
`0 < x + y` (`initial_droplet/bounds.tex:78`). -/
theorem exp_fudgeFunction {x y : ℝ} (hx : 0 < x) (hxy : 0 < x + y) (z : ℝ) :
    Real.exp (fudgeFunction x y z) = ((x + y) / x) ^ (x + z) := by
  rw [fudgeFunction_def, ← Real.log_div hxy.ne' hx.ne', Real.rpow_def_of_pos (div_pos hxy hx),
    mul_comm]

/-- For fixed `y, z : ℝ`, `lim_{x → ∞} fudgeFunction x y z = y`
(`initial_droplet/bounds.tex:70–82`, `lem:fudge_function`). -/
theorem tendsto_fudgeFunction (y z : ℝ) :
    Tendsto (fun x : ℝ ↦ fudgeFunction x y z) atTop (𝓝 y) := by
  have hexp_lim : Tendsto (fun x : ℝ ↦ ((x + y) / x) ^ (x + z)) atTop (𝓝 (Real.exp y)) := by
    simpa using exponential_ratios_tendsto (α := 1) one_pos z y 0
  have hlog_lim := (Real.continuousAt_log (Real.exp_ne_zero y)).tendsto.comp hexp_lim
  rw [Real.log_exp] at hlog_lim
  refine hlog_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-y))] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxy : 0 < x + y := by linarith [lt_of_le_of_lt (le_max_right _ _) hx]
  dsimp only [Function.comp_apply]
  rw [← exp_fudgeFunction hx0 hxy z, Real.log_exp]

/-- Functional relation `n! = n * Gamma n = n * (n - 1)!` for `1 ≤ n` linking Robbins's bounds on
`n!` with Gordon's bounds on `Gamma n` (`initial_droplet/bounds.tex:87`). -/
theorem factorial_eq_mul_gamma_and_pred {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * Real.Gamma n ∧
      (n : ℝ) * Real.Gamma n = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn_pos.ne'], ?_⟩
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simpa using Real.Gamma_nat_eq_factorial k

/-- Asymptotic consistency between the Gordon approximation `√(2 * π) * n ^ (n - 1 / 2) * exp (-n)`
for `Gamma n = (n - 1)!` and the direct Robbins approximation
`√(2 * π) * (n - 1) ^ (n - 1 / 2) * exp (-(n - 1))` as `n → ∞`
(`initial_droplet/bounds.tex:84–88`, `sec:comm-about-robb`). -/
theorem tendsto_gordon_robbins_stirling_ratio :
    Tendsto
      (fun n : ℕ ↦
        (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) * Real.exp (-(n : ℝ))) /
          (Real.sqrt (2 * Real.pi) * ((n : ℝ) - 1) ^ ((n : ℝ) - 1 / 2) *
            Real.exp (-((n : ℝ) - 1))))
      atTop (𝓝 1) := by
  have hrat := exponential_ratios_tendsto (α := 1) one_pos (-(1 / 2)) 0 (-1)
  have hmul := (hrat.const_mul (Real.exp (-1))).comp tendsto_natCast_atTop_atTop
  have h1 : Real.exp (-1) * (Real.exp 0 * Real.exp (- -1)) = 1 := by
    rw [Real.exp_zero, one_mul, neg_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h1] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hexp_eq : Real.exp (-(n : ℝ)) = Real.exp (-1) * Real.exp (-((n : ℝ) - 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Function.comp_apply, one_mul, add_zero, ← sub_eq_add_neg]
  rw [Real.div_rpow hn_pos.le hn1_pos.le, hexp_eq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
    (Real.rpow_pos_of_pos hn1_pos ((n : ℝ) - 1 / 2)).ne', Real.exp_ne_zero (-((n : ℝ) - 1))]

end FudgeFunction

/-! ### Vector Lower and Upper Robbins Bound Functions (`without_repl.tex:147–159`) -/

section VectorRobbins

variable {ι : Type*} [Fintype ι]

/-- Lower Robbins bound function `lRobbins(v, w)` (`initial_droplet/without_repl.tex:150`,
`eq:lRobbins`), combining total-sum and coordinate-sum Robbins lower gaps. -/
def lowerRobbins (v w : ι → ℝ) : ℝ :=
  1 / (12 * totalAbundance v + 1) - (∑ s, 1 / (12 * v s)) -
    1 / (12 * totalAbundance w) + ∑ s, 1 / (12 * w s + 1)

theorem lowerRobbins_def (v w : ι → ℝ) :
    lowerRobbins v w =
      1 / (12 * totalAbundance v + 1) - (∑ s, 1 / (12 * v s)) -
        1 / (12 * totalAbundance w) + ∑ s, 1 / (12 * w s + 1) :=
  (rfl)

/-- Upper Robbins bound function `uRobbins(v, w)` (`initial_droplet/without_repl.tex:157`,
`eq:uRobbins`), combining total-sum and coordinate-sum Robbins upper gaps. -/
def upperRobbins (v w : ι → ℝ) : ℝ :=
  1 / (12 * totalAbundance v) - (∑ s, 1 / (12 * v s + 1)) -
    1 / (12 * totalAbundance w + 1) + ∑ s, 1 / (12 * w s)

theorem upperRobbins_def (v w : ι → ℝ) :
    upperRobbins v w =
      1 / (12 * totalAbundance v) - (∑ s, 1 / (12 * v s + 1)) -
        1 / (12 * totalAbundance w + 1) + ∑ s, 1 / (12 * w s) :=
  (rfl)

/-- Swap antisymmetry `upperRobbins v w = -lowerRobbins w v`
(`initial_droplet/without_repl.tex:158`, `eq:uRobbins`). -/
theorem upperRobbins_eq_neg_lowerRobbins (v w : ι → ℝ) :
    upperRobbins v w = -lowerRobbins w v := by
  rw [upperRobbins_def, lowerRobbins_def]; ring

/-- Swap antisymmetry `lowerRobbins v w = -upperRobbins w v`
(`initial_droplet/without_repl.tex:152`, `eq:lRobbins`). -/
theorem lowerRobbins_eq_neg_upperRobbins (v w : ι → ℝ) :
    lowerRobbins v w = -upperRobbins w v := by
  rw [lowerRobbins_def, upperRobbins_def]; ring

/-- Grouped decomposition of `lowerRobbins v w` into total-sum and coordinate-sum Robbins terms. -/
theorem lowerRobbins_eq_total_add_sum (v w : ι → ℝ) :
    lowerRobbins v w =
      (1 / (12 * totalAbundance v + 1) - 1 / (12 * totalAbundance w)) +
        ∑ s, (1 / (12 * w s + 1) - 1 / (12 * v s)) := by
  rw [lowerRobbins_def, Finset.sum_sub_distrib]; ring

/-- Grouped decomposition of `upperRobbins v w` into total-sum and coordinate-sum Robbins terms. -/
theorem upperRobbins_eq_total_add_sum (v w : ι → ℝ) :
    upperRobbins v w =
      (1 / (12 * totalAbundance v) - 1 / (12 * totalAbundance w + 1)) +
        ∑ s, (1 / (12 * w s) - 1 / (12 * v s + 1)) := by
  rw [upperRobbins_def, Finset.sum_sub_distrib]; ring

/-- Hierarchical decomposition identity for `lowerRobbins` adding the negative-binomial total-count
lower bound (`initial_droplet/dens_het.tex:236–255`, `eq:hNBDM_Robbins_hierarchical`). -/
theorem lowerRobbins_add_total_eq (v w : ι → ℝ) :
    lowerRobbins v w + (1 / (12 * totalAbundance w + 1) - 1 / (12 * totalAbundance v)) =
      (∑ s, (1 / (12 * w s + 1) - 1 / (12 * v s))) +
        (1 / (12 * totalAbundance v + 1) - 1 / (12 * totalAbundance v)) +
        (1 / (12 * totalAbundance w + 1) - 1 / (12 * totalAbundance w)) := by
  rw [lowerRobbins_eq_total_add_sum]; ring

/-- Hierarchical decomposition identity for `upperRobbins` adding the negative-binomial total-count
upper bound (`initial_droplet/dens_het.tex:257–277`, `eq:hNBDM_Robbins_hierarchical`). -/
theorem upperRobbins_add_total_eq (v w : ι → ℝ) :
    upperRobbins v w + (1 / (12 * totalAbundance w) - 1 / (12 * totalAbundance v + 1)) =
      (∑ s, (1 / (12 * w s) - 1 / (12 * v s + 1))) +
        (1 / (12 * totalAbundance v) - 1 / (12 * totalAbundance v + 1)) +
        (1 / (12 * totalAbundance w) - 1 / (12 * totalAbundance w + 1)) := by
  rw [upperRobbins_eq_total_add_sum]; ring

/-- Strict lower vector Robbins–Gordon bound for the combined Binet remainder on positive
abundance vectors (`initial_droplet/comp_het.tex:133–137`, `eq:DM_Robbins`). -/
theorem lowerRobbins_lt_binetMu_sum [Nonempty ι] {v w : ι → ℝ}
    (hv : ∀ s, 0 < v s) (hw : ∀ s, 0 < w s) :
    lowerRobbins v w <
      (Real.binetMu (totalAbundance v) - Real.binetMu (totalAbundance w)) +
        ∑ s, (Real.binetMu (w s) - Real.binetMu (v s)) := by
  have htv : 0 < totalAbundance v := by
    rw [totalAbundance_def]; exact Finset.sum_pos (fun s _ ↦ hv s) Finset.univ_nonempty
  have htw : 0 < totalAbundance w := by
    rw [totalAbundance_def]; exact Finset.sum_pos (fun s _ ↦ hw s) Finset.univ_nonempty
  rw [lowerRobbins_eq_total_add_sum]
  refine add_lt_add (by linarith [one_div_twelve_mul_add_one_lt_binetMu_of_pos htv,
      Real.binetMu_lt_inv_twelve_mul htw]) ?_
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ by
    linarith [one_div_twelve_mul_add_one_lt_binetMu_of_pos (hw s),
      Real.binetMu_lt_inv_twelve_mul (hv s)]

/-- Strict upper vector Robbins–Gordon bound for the combined Binet remainder on positive
abundance vectors (`initial_droplet/comp_het.tex:133–137`, `eq:DM_Robbins`). -/
theorem binetMu_sum_lt_upperRobbins [Nonempty ι] {v w : ι → ℝ}
    (hv : ∀ s, 0 < v s) (hw : ∀ s, 0 < w s) :
    (Real.binetMu (totalAbundance v) - Real.binetMu (totalAbundance w)) +
        ∑ s, (Real.binetMu (w s) - Real.binetMu (v s)) <
      upperRobbins v w := by
  have h := lowerRobbins_lt_binetMu_sum hw hv
  rw [upperRobbins_eq_neg_lowerRobbins]
  have hneg : -((Real.binetMu (totalAbundance w) - Real.binetMu (totalAbundance v)) +
        ∑ s, (Real.binetMu (v s) - Real.binetMu (w s))) =
      (Real.binetMu (totalAbundance v) - Real.binetMu (totalAbundance w)) +
        ∑ s, (Real.binetMu (w s) - Real.binetMu (v s)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  linarith

/-- Strict lower vector Robbins bound for the combined factorial Robbins remainder on positive
count vectors (`initial_droplet/without_repl.tex:142–146`, `eq:MHg_Robbins`). -/
theorem lowerRobbins_lt_robbinsRem_sum [Nonempty ι] {v w : ι → ℕ}
    (hv : ∀ s, 1 ≤ v s) (hw : ∀ s, 1 ≤ w s) :
    lowerRobbins (fun s ↦ (v s : ℝ)) (fun s ↦ (w s : ℝ)) <
      (Real.robbinsRem (totalCount v) - Real.robbinsRem (totalCount w)) +
        ∑ s, (Real.robbinsRem (w s) - Real.robbinsRem (v s)) := by
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  have htv : 1 ≤ totalCount v := by
    rw [totalCount_def]
    exact le_trans (hv s₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀))
  have htw : 1 ≤ totalCount w := by
    rw [totalCount_def]
    exact le_trans (hw s₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s₀))
  have h := lowerRobbins_lt_binetMu_sum (fun s ↦ (by exact_mod_cast hv s : 0 < (v s : ℝ)))
    (fun s ↦ (by exact_mod_cast hw s : 0 < (w s : ℝ)))
  rw [totalAbundance_natCast, totalAbundance_natCast, ← Real.robbinsRem_eq_binetMu htv,
    ← Real.robbinsRem_eq_binetMu htw] at h
  refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun s _ ↦ ?_))
  rw [Real.robbinsRem_eq_binetMu (hw s), Real.robbinsRem_eq_binetMu (hv s)]

/-- Strict upper vector Robbins bound for the combined factorial Robbins remainder on positive
count vectors (`initial_droplet/without_repl.tex:142–146`, `eq:MHg_Robbins`). -/
theorem robbinsRem_sum_lt_upperRobbins [Nonempty ι] {v w : ι → ℕ}
    (hv : ∀ s, 1 ≤ v s) (hw : ∀ s, 1 ≤ w s) :
    (Real.robbinsRem (totalCount v) - Real.robbinsRem (totalCount w)) +
        ∑ s, (Real.robbinsRem (w s) - Real.robbinsRem (v s)) <
      upperRobbins (fun s ↦ (v s : ℝ)) (fun s ↦ (w s : ℝ)) := by
  have h := lowerRobbins_lt_robbinsRem_sum hw hv
  rw [upperRobbins_eq_neg_lowerRobbins]
  have hneg : -((Real.robbinsRem (totalCount w) - Real.robbinsRem (totalCount v)) +
        ∑ s, (Real.robbinsRem (v s) - Real.robbinsRem (w s))) =
      (Real.robbinsRem (totalCount v) - Real.robbinsRem (totalCount w)) +
        ∑ s, (Real.robbinsRem (w s) - Real.robbinsRem (v s)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  linarith

/-- Strict ordering `lowerRobbins v w < upperRobbins v w` on positive abundance vectors. -/
theorem lowerRobbins_lt_upperRobbins [Nonempty ι] {v w : ι → ℝ}
    (hv : ∀ s, 0 < v s) (hw : ∀ s, 0 < w s) :
    lowerRobbins v w < upperRobbins v w :=
  (lowerRobbins_lt_binetMu_sum hv hw).trans (binetMu_sum_lt_upperRobbins hv hw)

private theorem tendsto_totalAbundance_atTop [Nonempty ι] {α : Type*} {l : Filter α}
    {v : α → ι → ℝ} (hv : ∀ s, Tendsto (fun a ↦ v a s) l atTop) :
    Tendsto (fun a ↦ totalAbundance (v a)) l atTop := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty ι›
  rw [tendsto_atTop]
  intro B
  filter_upwards [tendsto_atTop.mp (hv s₀) B,
    eventually_all.mpr fun s : ι ↦ tendsto_atTop.mp (hv s) 0] with a ha₀ hrest
  rw [totalAbundance_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
  linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.univ.erase s₀) ↦ hrest s]

/-- Vanishing limit `lim lowerRobbins (v a) (w a) = 0` whenever every coordinate of `v` and `w`
diverges to `+∞` (`initial_droplet/without_repl.tex:245`, `comp_het.tex:169`). -/
theorem tendsto_lowerRobbins_zero [Nonempty ι] {α : Type*} {l : Filter α} {v w : α → ι → ℝ}
    (hv : ∀ s, Tendsto (fun a ↦ v a s) l atTop) (hw : ∀ s, Tendsto (fun a ↦ w a s) l atTop) :
    Tendsto (fun a ↦ lowerRobbins (v a) (w a)) l (𝓝 0) := by
  have htv := tendsto_totalAbundance_atTop hv
  have htw := tendsto_totalAbundance_atTop hw
  have ht1 : Tendsto (fun a ↦ 1 / (12 * totalAbundance (v a) + 1)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right l 1 (htv.const_mul_atTop (by norm_num)))
  have ht2 : Tendsto (fun a ↦ ∑ s, 1 / (12 * v a s)) l (𝓝 0) := by
    have hsum : Tendsto (fun a ↦ ∑ s, (1 : ℝ) / (12 * v a s)) l (𝓝 (∑ _ : ι, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun s _ ↦
        tendsto_const_nhds.div_atTop ((hv s).const_mul_atTop (by norm_num))
    simpa using hsum
  have ht3 : Tendsto (fun a ↦ 1 / (12 * totalAbundance (w a))) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (htw.const_mul_atTop (by norm_num))
  have ht4 : Tendsto (fun a ↦ ∑ s, 1 / (12 * w a s + 1)) l (𝓝 0) := by
    have hsum : Tendsto (fun a ↦ ∑ s, (1 : ℝ) / (12 * w a s + 1)) l (𝓝 (∑ _ : ι, (0 : ℝ))) :=
      tendsto_finsetSum Finset.univ fun s _ ↦
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right l 1 ((hw s).const_mul_atTop (by norm_num)))
    simpa using hsum
  simpa [lowerRobbins_def] using ((ht1.sub ht2).sub ht3).add ht4

/-- Vanishing limit `lim upperRobbins (v a) (w a) = 0` whenever every coordinate of `v` and `w`
diverges to `+∞` (`initial_droplet/without_repl.tex:245`, `comp_het.tex:169`). -/
theorem tendsto_upperRobbins_zero [Nonempty ι] {α : Type*} {l : Filter α} {v w : α → ι → ℝ}
    (hv : ∀ s, Tendsto (fun a ↦ v a s) l atTop) (hw : ∀ s, Tendsto (fun a ↦ w a s) l atTop) :
    Tendsto (fun a ↦ upperRobbins (v a) (w a)) l (𝓝 0) := by
  simpa [neg_zero, ← upperRobbins_eq_neg_lowerRobbins] using (tendsto_lowerRobbins_zero hw hv).neg

end VectorRobbins

end

end Papers.arxiv_2210_09080
