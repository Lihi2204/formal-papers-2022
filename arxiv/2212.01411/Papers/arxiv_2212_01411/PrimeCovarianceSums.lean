module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2212_01411.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation

/-!
# Prime-Sum Asymptotics and Abscissa Comparison (Lemma 6)

This module proves the prime-sum estimates underlying Lemma 6 of Asher
Roberts (`arXiv:2212.01411`), including the repaired asymptotic and explicit counterexample to the
literal first sum, the literal asymptotic for the cosine-weighted prime sum via the classical Prime
Number Theorem with sub-exponential error and Abel summation, and the comparison between `p^{-2σ₀}`
and `p^{-1}`.

## Main declarations

- `SelbergCLT.sum_primes_inv_paramY_asymptotic`: repaired first part of Lemma 6, showing
  `∑_{p ≤ Y} 1 / p - (log log T - log log log T) = O(1)` for all `K' > 0`.
- `SelbergCLT.not_sum_primes_inv_paramY_sub_log_log_isBigO`: refutation of the literal first display
  of Lemma 6 (`∑_{p ≤ Y} 1 / p - log log T = O(1)` fails for every `K' > 0`).
- `SelbergCLT.sum_primes_cos_div_paramY_asymptotic`: literal second part of Lemma 6, showing
  `∑_{p ≤ Y} cos(|h T - h' T| log p) / p - α log log T = O(1)` when `|h T - h' T| ~ (log T)^{-α}`
  with `0 < α < 1`.
- `SelbergCLT.sum_primes_inv_sub_rpow_two_sigmaZero_isBigO`: comparison
  `∑_{p ≤ Y} (1 / p - p^{-2σ₀}) = O((log log log T)² / log log T)`.

## Source correspondence

- Lemma , Part 1 (repaired and counterexample):
  `SelbergCLT.sum_primes_inv_paramY_asymptotic`,
  `SelbergCLT.not_sum_primes_inv_paramY_sub_log_log_isBigO`.
- Lemma , Part 2 (literal):
  `SelbergCLT.sum_primes_cos_div_paramY_asymptotic`.

## Formalization Notes

In `arXiv:2212.01411` Lemma 6, the first display asserts
`∑_{p ≤ Y} 1 / p = log log T + O(1)`, omitting the `-log log log T` term coming from
`log log Y = log log T - log log log T - log K'`. This is refuted by
`SelbergCLT.not_sum_primes_inv_paramY_sub_log_log_isBigO` and repaired by
`SelbergCLT.sum_primes_inv_paramY_asymptotic`.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Part 1: Prime-Set Helpers and Lemma 6, Part 1 (Repaired + Counterexample) -/

/-- Filtering `Finset.Iic n` by `Nat.Prime` coincides with `Nat.primesLE n`. -/
theorem filter_Iic_prime_eq_primesLE (n : ℕ) :
    (Finset.Iic n).filter Nat.Prime = Nat.primesLE n := by
  ext p
  simp [Nat.mem_primesLE]

/-- Filtering primes `p ≤ n` by `0 < (p : ℝ)` is a no-op since every prime is positive. -/
theorem filter_Iic_prime_pos_eq (n : ℕ) :
    ((Finset.Iic n).filter Nat.Prime).filter (fun p : ℕ ↦ (0 : ℝ) < (p : ℝ)) =
      (Finset.Iic n).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Iic, and_iff_left_iff_imp]
  intro h
  exact Nat.cast_pos.mpr h.2.pos

private lemma sum_primes_inv_eq_mertensSecondSum (x : ℝ) :
    (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) =
      EulerProduct.mertensSecondSum x := by
  rw [EulerProduct.mertensSecondSum_eq, filter_Iic_prime_eq_primesLE]

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma log_log_paramY {K' T : ℝ} (hK' : 0 < K') (hT1 : 1 < T)
    (hll : 0 < Real.log (Real.log T)) :
    Real.log (Real.log (paramY K' T)) =
      Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - Real.log K' := by
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  rw [log_paramY hTpos, Real.log_div hlogT.ne' (mul_pos hK' hll).ne',
    Real.log_mul hK'.ne' hll.ne']
  ring

/-- **Lemma 6, Part 1 (repaired)**: for every `K' > 0`,
`∑_{p ≤ Y} 1 / p = log log T - log log log T + O(1)` as `T → ∞`. -/
theorem sum_primes_inv_paramY_asymptotic {K' : ℝ} (hK' : 0 < K') :
    (fun T ↦ (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
      (Real.log (Real.log T) - Real.log (Real.log (Real.log T))))
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound
    (15 / Real.log 2 + |EulerProduct.meisselMertensConstant - Real.log K'|) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0,
    eventually_two_le_paramY_le_paramX hK'] with T hT1 hll ⟨h2Y, _⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one,
    sum_primes_inv_eq_mertensSecondSum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogY : Real.log 2 ≤ Real.log (paramY K' T) := Real.log_le_log two_pos h2Y
  have hmert :=
    EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2Y
  have hllY := log_log_paramY hK' hT1 hll
  have hsplit : EulerProduct.mertensSecondSum (paramY K' T) -
      (Real.log (Real.log T) - Real.log (Real.log (Real.log T))) =
      (EulerProduct.mertensSecondSum (paramY K' T) - Real.log (Real.log (paramY K' T)) -
        EulerProduct.meisselMertensConstant) +
        (EulerProduct.meisselMertensConstant - Real.log K') := by
    rw [hllY]; ring
  rw [hsplit]
  calc |(EulerProduct.mertensSecondSum (paramY K' T) - Real.log (Real.log (paramY K' T)) -
          EulerProduct.meisselMertensConstant) +
          (EulerProduct.meisselMertensConstant - Real.log K')|
      ≤ |EulerProduct.mertensSecondSum (paramY K' T) - Real.log (Real.log (paramY K' T)) -
          EulerProduct.meisselMertensConstant| +
          |EulerProduct.meisselMertensConstant - Real.log K'| := abs_add_le _ _
    _ ≤ 15 / Real.log (paramY K' T) + |EulerProduct.meisselMertensConstant - Real.log K'| := by
        linarith
    _ ≤ 15 / Real.log 2 + |EulerProduct.meisselMertensConstant - Real.log K'| := by
        gcongr

/-- **Counterexample to the literal first display of Lemma 6**: for
every `K' > 0`, `∑_{p ≤ Y} 1 / p - log log T` is NOT `O(1)` as `T → ∞`, because it diverges to
`-∞` like `-log log log T`. -/
theorem not_sum_primes_inv_paramY_sub_log_log_isBigO {K' : ℝ} (hK' : 0 < K') :
    ¬ ((fun T ↦ (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
      Real.log (Real.log T)) =O[atTop] (fun _ ↦ (1 : ℝ))) := by
  intro hlit
  have hrep := sum_primes_inv_paramY_asymptotic hK'
  have hdiff : (fun T ↦ Real.log (Real.log (Real.log T))) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine (hrep.sub hlit).congr_left fun T ↦ ?_
    ring
  rw [Asymptotics.isBigO_iff] at hdiff
  obtain ⟨C, hC⟩ := hdiff
  have hev := (hC.and (tendsto_log_log_log_atTop.eventually_gt_atTop (max C 0 + 1))).exists
  obtain ⟨T, hT1, hT2⟩ := hev
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hT1
  have hpos : 0 < Real.log (Real.log (Real.log T)) := by linarith [le_max_right C 0]
  rw [abs_of_pos hpos] at hT1
  linarith [le_max_left C 0]

/-! ### Part 2: Lemma 6, Part 2 (Cosine-Weighted Prime Sum via Classical PNT) -/

/-- Lower bound `1 / 2 < log 2`. -/
theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp := Real.exp_one_lt_d9
  have hsq : Real.exp 1 < 4 := by linarith
  have hlog : Real.log (Real.exp 1) < Real.log 4 :=
    Real.log_lt_log (Real.exp_pos 1) hsq
  rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma abs_cos_sub_one_le_half_sq (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  have h1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have h2 : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_cos_log_div_mul_log {δ t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (δ * Real.log u) / (u * Real.log u))
      ((-δ * Real.sin (δ * Real.log t) * Real.log t -
        Real.cos (δ * Real.log t) * (Real.log t + 1)) / (t ^ 2 * Real.log t ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hnum : HasDerivAt (fun u : ℝ ↦ Real.cos (δ * Real.log u))
      (-Real.sin (δ * Real.log t) * (δ * t⁻¹)) t := by
    have harg : HasDerivAt (fun u : ℝ ↦ δ * Real.log u) (δ * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul δ
    exact harg.cos
  have hden : HasDerivAt (fun u : ℝ ↦ u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  refine (hnum.div hden (mul_pos ht0 hlog).ne').congr_deriv ?_
  have htne : t ≠ 0 := ht0.ne'
  have hlne : Real.log t ≠ 0 := hlog.ne'
  field_simp

private lemma abs_deriv_cos_log_div_mul_log_le {δ t : ℝ} (hδ : 0 ≤ δ) (ht2 : 2 ≤ t) :
    |(-δ * Real.sin (δ * Real.log t) * Real.log t -
        Real.cos (δ * Real.log t) * (Real.log t + 1)) / (t ^ 2 * Real.log t ^ 2)| ≤
      (δ + 3) / (t ^ 2 * Real.log t) := by
  have ht0 : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2
  have hlog_pos : 0 < Real.log t := by linarith
  have hden_pos : 0 < t ^ 2 * Real.log t ^ 2 := by positivity
  rw [abs_div, abs_of_pos hden_pos]
  have hnum_le : |-δ * Real.sin (δ * Real.log t) * Real.log t -
      Real.cos (δ * Real.log t) * (Real.log t + 1)| ≤ (δ + 3) * Real.log t := by
    have h1 : |-δ * Real.sin (δ * Real.log t) * Real.log t| ≤ δ * Real.log t := by
      rw [show -δ * Real.sin (δ * Real.log t) * Real.log t =
          -(δ * Real.log t) * Real.sin (δ * Real.log t) by ring,
        abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hδ hlog_pos.le)]
      exact mul_le_of_le_one_right (mul_nonneg hδ hlog_pos.le) (Real.abs_sin_le_one _)
    have h2 : |Real.cos (δ * Real.log t) * (Real.log t + 1)| ≤ Real.log t + 1 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 1)]
      exact mul_le_of_le_one_left (by linarith) (Real.abs_cos_le_one _)
    have htri := abs_sub (-δ * Real.sin (δ * Real.log t) * Real.log t)
      (Real.cos (δ * Real.log t) * (Real.log t + 1))
    linarith
  calc |-δ * Real.sin (δ * Real.log t) * Real.log t -
          Real.cos (δ * Real.log t) * (Real.log t + 1)| / (t ^ 2 * Real.log t ^ 2)
      ≤ ((δ + 3) * Real.log t) / (t ^ 2 * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ = (δ + 3) / (t ^ 2 * Real.log t) := by
        have : Real.log t ≠ 0 := hlog_pos.ne'
        field_simp

private lemma integral_exp_neg_sqrt_log_div_le {c Y : ℝ} (hc : 0 < c) (hY : 2 ≤ Y) :
    ∫ t in (2 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t) ≤
      2 / (c * Real.sqrt (Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq2 : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2
  have hlog_c : ContinuousOn Real.log (Set.Icc 2 Y) :=
    Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have hexp_c : ContinuousOn (fun t : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log t))) (Set.Icc 2 Y) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog_c.sqrt)
  have hcont_l : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t)) (Set.Icc 2 Y) :=
    hexp_c.div (continuousOn_id.mul hlog_c) fun t ht ↦
      (mul_pos (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1]))).ne'
  have hcont_i : ContinuousOn
      (fun t : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.sqrt (Real.log t)))
      (Set.Icc 2 Y) :=
    hexp_c.div (continuousOn_id.mul hlog_c.sqrt) fun t ht ↦
      (mul_pos (by linarith [ht.1]) (Real.sqrt_pos.mpr (Real.log_pos (by linarith [ht.1])))).ne'
  have hderiv : ∀ t ∈ Set.uIcc 2 Y,
      HasDerivAt (fun u : ℝ ↦ -(2 / c) * Real.exp (-c * Real.sqrt (Real.log u)))
        (Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.sqrt (Real.log t))) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hY] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    refine ((((Real.hasDerivAt_log ht0.ne').sqrt hlt.ne').const_mul (-c)).exp.const_mul
      (-(2 / c))).congr_deriv ?_
    have hcne : c ≠ 0 := hc.ne'
    have htne : t ≠ 0 := ht0.ne'
    have hsqne : Real.sqrt (Real.log t) ≠ 0 := (Real.sqrt_pos.mpr hlt).ne'
    field_simp
  have hint_i : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.sqrt (Real.log t)))
      volume 2 Y :=
    hcont_i.intervalIntegrable_of_Icc hY
  have hle : ∫ t in (2 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t) ≤
      (1 / Real.sqrt (Real.log 2)) * ∫ t in (2 : ℝ)..Y,
        Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.sqrt (Real.log t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hY (hcont_l.intervalIntegrable_of_Icc hY)
      (hint_i.const_mul _) fun t ht ↦ ?_
    have ht0 : 0 < t := by linarith [ht.1]
    have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht.1
    have hlt_pos : 0 < Real.log t := hlog2.trans_le hlt
    have hden_le : t * (Real.sqrt (Real.log 2) * Real.sqrt (Real.log t)) ≤ t * Real.log t := by
      have hm := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlt) (Real.sqrt_nonneg (Real.log t))
      rw [Real.mul_self_sqrt hlt_pos.le] at hm
      exact mul_le_mul_of_nonneg_left hm ht0.le
    calc Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t)
        ≤ Real.exp (-c * Real.sqrt (Real.log t)) /
            (t * (Real.sqrt (Real.log 2) * Real.sqrt (Real.log t))) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le
            (mul_pos ht0 (mul_pos hsq2 (Real.sqrt_pos.mpr hlt_pos))) hden_le
      _ = (1 / Real.sqrt (Real.log 2)) *
            (Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.sqrt (Real.log t))) := by ring
  have heval : ∫ t in (2 : ℝ)..Y,
      Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.sqrt (Real.log t)) ≤ 2 / c := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_i]
    have h1 := Real.exp_pos (-c * Real.sqrt (Real.log Y))
    have h2 : Real.exp (-c * Real.sqrt (Real.log 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [div_pos two_pos hc]
  calc ∫ t in (2 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t)
      ≤ (1 / Real.sqrt (Real.log 2)) * (2 / c) :=
        hle.trans (mul_le_mul_of_nonneg_left heval (by positivity))
    _ = 2 / (c * Real.sqrt (Real.log 2)) := by ring

private lemma integral_cos_div_sub_log_inv_le {δ L : ℝ} (hδ : 0 < δ)
    (hlo : Real.log 2 ≤ δ⁻¹) (hhi : δ⁻¹ ≤ L) :
    |(∫ v in Real.log 2..L, Real.cos (δ * v) / v) - Real.log (δ⁻¹)| ≤
      |Real.log (Real.log 2)| + 13 / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδinv : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hcont_cos : ∀ a b : ℝ, 0 < a → a ≤ b →
      ContinuousOn (fun v : ℝ ↦ Real.cos (δ * v) / v) (Set.Icc a b) := fun a b ha _ ↦
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      continuousOn_id fun v hv ↦ (ha.trans_le hv.1).ne'
  have hint1 : IntervalIntegrable (fun v : ℝ ↦ Real.cos (δ * v) / v) volume (Real.log 2) δ⁻¹ :=
    (hcont_cos _ _ hlog2 hlo).intervalIntegrable_of_Icc hlo
  have hint2 : IntervalIntegrable (fun v : ℝ ↦ Real.cos (δ * v) / v) volume δ⁻¹ L :=
    (hcont_cos _ _ hδinv hhi).intervalIntegrable_of_Icc hhi
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpiece1 : |(∫ v in Real.log 2..δ⁻¹, Real.cos (δ * v) / v) -
      (Real.log (δ⁻¹) - Real.log (Real.log 2))| ≤ 1 / 4 := by
    have hinv_int : IntervalIntegrable (fun v : ℝ ↦ v⁻¹) volume (Real.log 2) δ⁻¹ :=
      (continuousOn_id.inv₀ fun v (hv : v ∈ Set.Icc (Real.log 2) δ⁻¹) ↦
        (by dsimp; linarith [hv.1] : (id v : ℝ) ≠ 0)).intervalIntegrable_of_Icc hlo
    have hlog_eq : ∫ v in Real.log 2..δ⁻¹, v⁻¹ = Real.log (δ⁻¹) - Real.log (Real.log 2) := by
      rw [integral_inv_of_pos hlog2 hδinv, Real.log_div hδinv.ne' hlog2.ne']
    rw [← hlog_eq, ← intervalIntegral.integral_sub hint1 hinv_int]
    calc |∫ v in Real.log 2..δ⁻¹, (Real.cos (δ * v) / v - v⁻¹)|
        ≤ ∫ v in Real.log 2..δ⁻¹, ‖Real.cos (δ * v) / v - v⁻¹‖ := by
          rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hlo
      _ ≤ ∫ v in Real.log 2..δ⁻¹, (δ ^ 2 / 2) * v := by
          refine intervalIntegral.integral_mono_on hlo (hint1.sub hinv_int).norm
            ((continuous_const.mul continuous_id).intervalIntegrable _ _) fun v hv ↦ ?_
          have hv0 : 0 < v := hlog2.trans_le hv.1
          rw [Real.norm_eq_abs, ← one_div, ← sub_div, abs_div, abs_of_pos hv0]
          calc |Real.cos (δ * v) - 1| / v ≤ ((δ * v) ^ 2 / 2) / v :=
                div_le_div_of_nonneg_right (abs_cos_sub_one_le_half_sq _) hv0.le
            _ = (δ ^ 2 / 2) * v := by field_simp [hv0.ne']
      _ = (δ ^ 2 / 2) * (((δ⁻¹) ^ 2 - (Real.log 2) ^ 2) / 2) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
      _ ≤ (δ ^ 2 / 2) * ((δ⁻¹) ^ 2 / 2) := by
          nlinarith [sq_nonneg (Real.log 2), show (0 : ℝ) ≤ δ ^ 2 / 2 by positivity]
      _ = 1 / 4 := by field_simp [hδ.ne']; norm_num
  have hpiece2 : |∫ v in δ⁻¹..L, Real.cos (δ * v) / v| ≤ 3 := by
    have hderiv_ibp : ∀ v ∈ Set.uIcc δ⁻¹ L,
        HasDerivAt (fun u : ℝ ↦ Real.sin (δ * u) / (δ * u))
          (Real.cos (δ * v) / v - Real.sin (δ * v) / (δ * v ^ 2)) v := fun v hv ↦ by
      rw [Set.uIcc_of_le hhi] at hv
      have hv0 : 0 < v := hδinv.trans_le hv.1
      have hlin : HasDerivAt (fun u : ℝ ↦ δ * u) δ v := by
        simpa using (hasDerivAt_id' v).const_mul δ
      refine (hlin.sin.fun_div hlin (mul_pos hδ hv0).ne').congr_deriv ?_
      field_simp [hδ.ne', hv0.ne']
    have hrem_int : IntervalIntegrable
        (fun v : ℝ ↦ Real.sin (δ * v) / (δ * v ^ 2)) volume δ⁻¹ L :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        (continuousOn_const.mul (continuousOn_id.pow 2)) fun v (hv : v ∈ Set.Icc δ⁻¹ L) ↦
        (mul_pos hδ (sq_pos_of_pos (hδinv.trans_le hv.1))).ne').intervalIntegrable_of_Icc hhi
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_ibp (hint2.sub hrem_int)
    rw [intervalIntegral.integral_sub hint2 hrem_int] at hftc
    have hcos_eq : ∫ v in δ⁻¹..L, Real.cos (δ * v) / v =
        (Real.sin (δ * L) / (δ * L) - Real.sin (δ * δ⁻¹) / (δ * δ⁻¹)) +
          ∫ v in δ⁻¹..L, Real.sin (δ * v) / (δ * v ^ 2) := by linarith
    have hb1 : |Real.sin (δ * L) / (δ * L)| ≤ 1 := by
      have h1le : 1 ≤ δ * L := by
        simpa [mul_inv_cancel₀ hδ.ne'] using mul_le_mul_of_nonneg_left hhi hδ.le
      rw [abs_div, abs_of_pos (by linarith : 0 < δ * L)]
      exact (div_le_one (by linarith)).mpr ((Real.abs_sin_le_one _).trans h1le)
    have hb2 : |Real.sin (δ * δ⁻¹) / (δ * δ⁻¹)| ≤ 1 := by
      rw [mul_inv_cancel₀ hδ.ne', div_one]; exact Real.abs_sin_le_one 1
    have hb3 : |∫ v in δ⁻¹..L, Real.sin (δ * v) / (δ * v ^ 2)| ≤ 1 := by
      have hinv2_int : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹) volume δ⁻¹ L :=
        ((continuousOn_id.pow 2).inv₀ fun v (hv : v ∈ Set.Icc δ⁻¹ L) ↦
          (sq_pos_of_pos (hδinv.trans_le hv.1)).ne').intervalIntegrable_of_Icc hhi
      have hdom_eval' : ∫ v in δ⁻¹..L, (v ^ 2)⁻¹ = -(L⁻¹) - -(δ⁻¹)⁻¹ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -(u⁻¹))
          (fun v hv ↦ by
            rw [Set.uIcc_of_le hhi] at hv
            simpa using (hasDerivAt_inv (hδinv.trans_le hv.1).ne').const_mul (-1 : ℝ)) hinv2_int
      calc |∫ v in δ⁻¹..L, Real.sin (δ * v) / (δ * v ^ 2)|
          ≤ ∫ v in δ⁻¹..L, ‖Real.sin (δ * v) / (δ * v ^ 2)‖ := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hhi
        _ ≤ ∫ v in δ⁻¹..L, δ⁻¹ * (v ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on hhi hrem_int.norm (hinv2_int.const_mul _)
              fun v hv ↦ by
                have hv0 : 0 < v := hδinv.trans_le hv.1
                rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hδ (sq_pos_of_pos hv0))]
                calc |Real.sin (δ * v)| / (δ * v ^ 2) ≤ 1 / (δ * v ^ 2) :=
                      div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
                  _ = δ⁻¹ * (v ^ 2)⁻¹ := by rw [one_div, mul_inv]
        _ = 1 - (δ * L)⁻¹ := by
            rw [intervalIntegral.integral_const_mul, hdom_eval', inv_inv]
            field_simp [hδ.ne', (hδinv.trans_le hhi).ne']; ring
        _ ≤ 1 := by linarith [inv_nonneg.mpr (mul_nonneg hδ.le (hδinv.le.trans hhi))]
    rw [hcos_eq]
    linarith [abs_add_le (Real.sin (δ * L) / (δ * L) - Real.sin (δ * δ⁻¹) / (δ * δ⁻¹))
        (∫ v in δ⁻¹..L, Real.sin (δ * v) / (δ * v ^ 2)),
      abs_sub (Real.sin (δ * L) / (δ * L)) (Real.sin (δ * δ⁻¹) / (δ * δ⁻¹))]
  rw [show (∫ v in Real.log 2..δ⁻¹, Real.cos (δ * v) / v) +
      (∫ v in δ⁻¹..L, Real.cos (δ * v) / v) - Real.log (δ⁻¹) =
      ((∫ v in Real.log 2..δ⁻¹, Real.cos (δ * v) / v) -
        (Real.log (δ⁻¹) - Real.log (Real.log 2))) +
      (∫ v in δ⁻¹..L, Real.cos (δ * v) / v) - Real.log (Real.log 2) by ring]
  linarith [abs_sub (((∫ v in Real.log 2..δ⁻¹, Real.cos (δ * v) / v) -
      (Real.log (δ⁻¹) - Real.log (Real.log 2))) +
    (∫ v in δ⁻¹..L, Real.cos (δ * v) / v)) (Real.log (Real.log 2)),
    abs_add_le ((∫ v in Real.log 2..δ⁻¹, Real.cos (δ * v) / v) -
      (Real.log (δ⁻¹) - Real.log (Real.log 2))) (∫ v in δ⁻¹..L, Real.cos (δ * v) / v)]

private lemma sum_primes_cos_div_sub_integral_le {c C δ Y : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (htheta : ∀ t : ℝ, 2 ≤ t →
      |Chebyshev.theta t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)))
    (hδ : 0 ≤ δ) (hY : 2 ≤ Y) :
    |(∑ p ∈ (Finset.Iic ⌊Y⌋₊).filter Nat.Prime, Real.cos (δ * Real.log p) / (p : ℝ)) -
      ∫ v in Real.log 2..Real.log Y, Real.cos (δ * v) / v| ≤
      1 / Real.log 2 + C / Real.log 2 + C * (δ + 3) * (2 / (c * Real.sqrt (Real.log 2))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let a : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ Real.cos (δ * Real.log t) / (t * Real.log t)
  let f' : ℝ → ℝ := fun t ↦
    (-δ * Real.sin (δ * Real.log t) * Real.log t -
      Real.cos (δ * Real.log t) * (Real.log t + 1)) / (t ^ 2 * Real.log t ^ 2)
  have ha_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc 2 Y, HasDerivAt f (f' t) t := fun t ht ↦
    hasDerivAt_cos_log_div_mul_log (by linarith [ht.1])
  have hlog_cont : ContinuousOn Real.log (Set.Icc 2 Y) :=
    Real.continuousOn_log.mono fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have hf_cont : ContinuousOn f (Set.Icc 2 Y) :=
    (Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlog_cont)).div
      (continuousOn_id.mul hlog_cont) fun t ht ↦
      (mul_pos (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1]))).ne'
  have hf'_cont : ContinuousOn f' (Set.Icc 2 Y) :=
    (((continuousOn_const.mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hlog_cont))).mul hlog_cont).sub
      ((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul hlog_cont)).mul
        (hlog_cont.add continuousOn_const))).div
      ((continuousOn_id.pow 2).mul (hlog_cont.pow 2)) fun t ht ↦
      (mul_pos (sq_pos_of_pos (by linarith [ht.1]))
        (sq_pos_of_pos (Real.log_pos (by linarith [ht.1])))).ne'
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 Y) :=
    hf'_cont.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ a
    (ite_eq_right_iff.mpr fun h ↦ absurd h Nat.not_prime_zero)
    (ite_eq_right_iff.mpr fun h ↦ absurd h Nat.not_prime_one) Y
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊Y⌋₊, f k * a k =
      ∑ p ∈ (Finset.Iic ⌊Y⌋₊).filter Nat.Prime, Real.cos (δ * Real.log p) / (p : ℝ) := by
    rw [show Finset.Iic ⌊Y⌋₊ = Finset.Icc 0 ⌊Y⌋₊ by ext k; simp, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [a, f]; split_ifs with hk
    · have : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'; field_simp
    · ring
  have hmain_ibp : f Y * Y - ∫ t in (2 : ℝ)..Y, f' t * t = 2 * f 2 + ∫ t in (2 : ℝ)..Y, f t := by
    have hmul_cont : ContinuousOn (fun t : ℝ ↦ t * f' t) (Set.Icc 2 Y) :=
      continuousOn_id.mul hf'_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ u * f u) (f' := fun t : ℝ ↦ f t + t * f' t)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hY] at ht
        simpa [one_mul] using (hasDerivAt_id' t).fun_mul (hf_deriv t ht))
      ((hf_cont.intervalIntegrable_of_Icc hY).add (hmul_cont.intervalIntegrable_of_Icc hY))
    rw [intervalIntegral.integral_add (hf_cont.intervalIntegrable_of_Icc hY)
      (hmul_cont.intervalIntegrable_of_Icc hY)] at hftc
    have hcomm : ∫ t in (2 : ℝ)..Y, f' t * t = ∫ t in (2 : ℝ)..Y, t * f' t :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    linarith
  have hsubst : ∫ t in (2 : ℝ)..Y, f t =
      ∫ v in Real.log 2..Real.log Y, Real.cos (δ * v) / v := by
    have hle_log : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
    have himg : ContinuousOn f (Real.exp '' Set.uIcc (Real.log 2) (Real.log Y)) :=
      hf_cont.mono fun _ ⟨v, hv, hveq⟩ ↦ by
        rw [Set.uIcc_of_le hle_log] at hv; subst hveq
        exact ⟨by simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hv.1,
          by simpa [Real.exp_log (by linarith : (0 : ℝ) < Y)] using Real.exp_le_exp.mpr hv.2⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (a := Real.log 2) (b := Real.log Y) (f := Real.exp) (f' := Real.exp) (g := f)
      (fun v _ ↦ Real.hasDerivAt_exp v) Real.continuous_exp.continuousOn himg
    rw [Real.exp_log two_pos, Real.exp_log (by linarith : (0 : ℝ) < Y)] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    simp only [Function.comp_apply, f, Real.log_exp]; field_simp [(Real.exp_pos v).ne']
  have hint_t : IntegrableOn (fun t ↦ f' t * t) (Set.Ioc 2 Y) :=
    ((hf'_cont.mul continuousOn_id).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hint_err : IntegrableOn (fun t ↦ f' t * (Chebyshev.theta t - t)) (Set.Ioc 2 Y) :=
    (((integrableOn_mul_sum_Icc (m := 0) a zero_le_two hf_int).mono_set
      Set.Ioc_subset_Icc_self).sub hint_t).congr_fun
      (fun t ht ↦ by
        simp only [Pi.sub_apply]
        rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, ha_sum]; ring)
      measurableSet_Ioc
  have hsplit_int : ∫ t in Set.Ioc 2 Y, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k =
      (∫ t in (2 : ℝ)..Y, f' t * t) + ∫ t in (2 : ℝ)..Y, f' t * (Chebyshev.theta t - t) := by
    rw [intervalIntegral.integral_of_le hY, intervalIntegral.integral_of_le hY,
      ← integral_add hint_t hint_err]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [(hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv, ha_sum]; ring
  have hdecomp : (∑ p ∈ (Finset.Iic ⌊Y⌋₊).filter Nat.Prime,
        Real.cos (δ * Real.log p) / (p : ℝ)) -
      ∫ v in Real.log 2..Real.log Y, Real.cos (δ * v) / v =
      2 * f 2 + f Y * (Chebyshev.theta Y - Y) -
        ∫ t in (2 : ℝ)..Y, f' t * (Chebyshev.theta t - t) := by
    rw [← hlhs, habel, ha_sum, hsplit_int, ← hsubst]; linarith [hmain_ibp]
  have hb1 : |2 * f 2| ≤ 1 / Real.log 2 := by
    simp only [f]
    rw [show 2 * (Real.cos (δ * Real.log 2) / (2 * Real.log 2)) =
        Real.cos (δ * Real.log 2) / Real.log 2 by field_simp, abs_div, abs_of_pos hlog2]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hlog2.le
  have hb2 : |f Y * (Chebyshev.theta Y - Y)| ≤ C / Real.log 2 := by
    have hY0 : 0 < Y := by linarith
    have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log two_pos hY
    have hlogY_pos : 0 < Real.log Y := hlog2.trans_le hlogY
    have hfY : |f Y| ≤ 1 / (Y * Real.log Y) := by
      simp only [f]; rw [abs_div, abs_of_pos (mul_pos hY0 hlogY_pos)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (mul_pos hY0 hlogY_pos).le
    have hexp1 : Real.exp (-c * Real.sqrt (Real.log Y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log Y)])
    rw [abs_mul]
    calc |f Y| * |Chebyshev.theta Y - Y|
        ≤ (1 / (Y * Real.log Y)) * (C * Y * Real.exp (-c * Real.sqrt (Real.log Y))) :=
          mul_le_mul hfY (htheta Y hY) (abs_nonneg _) (by positivity)
      _ ≤ (1 / (Y * Real.log Y)) * (C * Y * 1) := by gcongr
      _ = C / Real.log Y := by field_simp [hY0.ne']
      _ ≤ C / Real.log 2 := by gcongr
  have hb3 : |∫ t in (2 : ℝ)..Y, f' t * (Chebyshev.theta t - t)| ≤
      C * (δ + 3) * (2 / (c * Real.sqrt (Real.log 2))) := by
    have hint_err_ivl := (intervalIntegrable_iff_integrableOn_Ioc_of_le hY).mpr hint_err
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ (C * (δ + 3)) *
          (Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t))) volume 2 Y :=
      (continuousOn_const.mul
        ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog_cont.sqrt)).div
          (continuousOn_id.mul hlog_cont) fun t (ht : t ∈ Set.Icc 2 Y) ↦
          (mul_pos (by dsimp; linarith [ht.1])
            (Real.log_pos (by linarith [ht.1]))).ne')).intervalIntegrable_of_Icc hY
    calc |∫ t in (2 : ℝ)..Y, f' t * (Chebyshev.theta t - t)|
        = ‖∫ t in (2 : ℝ)..Y, f' t * (Chebyshev.theta t - t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in (2 : ℝ)..Y, ‖f' t * (Chebyshev.theta t - t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hY
      _ ≤ ∫ t in (2 : ℝ)..Y, (C * (δ + 3)) *
            (Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t)) :=
          intervalIntegral.integral_mono_on hY hint_err_ivl.norm hdom_int fun t ht ↦ by
            have ht0 : 0 < t := by linarith [ht.1]
            have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
            rw [Real.norm_eq_abs, abs_mul]
            calc |f' t| * |Chebyshev.theta t - t|
                ≤ ((δ + 3) / (t ^ 2 * Real.log t)) *
                    (C * t * Real.exp (-c * Real.sqrt (Real.log t))) :=
                  mul_le_mul (abs_deriv_cos_log_div_mul_log_le hδ ht.1) (htheta t ht.1)
                    (abs_nonneg _) (by positivity)
              _ = (C * (δ + 3)) *
                    (Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t)) := by
                  field_simp [ht0.ne', hlogt.ne']
      _ = (C * (δ + 3)) *
            ∫ t in (2 : ℝ)..Y, Real.exp (-c * Real.sqrt (Real.log t)) / (t * Real.log t) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ C * (δ + 3) * (2 / (c * Real.sqrt (Real.log 2))) :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_sqrt_log_div_le hc hY) (by positivity)
  rw [hdecomp]
  have h1 := abs_sub (2 * f 2 + f Y * (Chebyshev.theta Y - Y))
    (∫ t in (2 : ℝ)..Y, f' t * (Chebyshev.theta t - t))
  have h2 := abs_add_le (2 * f 2) (f Y * (Chebyshev.theta Y - Y))
  linarith

/-- **Lemma 6, Part 2**: for `K' > 0`, `0 < α < 1`, and shifts
satisfying `|h T - h' T| ~ (log T)^{-α}`,
`∑_{p ≤ Y} cos(|h T - h' T| log p) / p = α log log T + O(1)` as `T → ∞`. -/
theorem sum_primes_cos_div_paramY_asymptotic {K' α : ℝ} (hK' : 0 < K')
    (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        Real.cos (|h T - h' T| * Real.log p) / (p : ℝ)) - α * Real.log (Real.log T))
      =O[atTop] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨c, C, hc, hC, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  have hpow_neg : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα0).comp Real.tendsto_log_atTop
  have hpow_pos : Tendsto (fun T : ℝ ↦ (Real.log T) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα0).comp Real.tendsto_log_atTop
  have hgap : Tendsto (fun T : ℝ ↦ (Real.log T) ^ (1 - α) / Real.log (Real.log T)) atTop atTop := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 - α)) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (sub_pos.mpr hα1) |>.tendsto_div_nhds_zero
    have hinv : Tendsto (fun u : ℝ ↦ (Real.log u / u ^ (1 - α))⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2
        ⟨h0, (eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
          div_pos (Real.log_pos hu) (Real.rpow_pos_of_pos (zero_lt_one.trans hu) _)⟩
    exact (hinv.comp Real.tendsto_log_atTop).congr fun T ↦ by simp [inv_div]
  have hband : ∀ᶠ T : ℝ in atTop,
      (1 / 2) * (Real.log T) ^ (-α) ≤ |h T - h' T| ∧
        |h T - h' T| ≤ (3 / 2) * (Real.log T) ^ (-α) := by
    filter_upwards [hsep.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_gt_atTop (1 : ℝ)] with T hT hT1
    have hg : 0 < (Real.log T) ^ (-α) := Real.rpow_pos_of_pos (Real.log_pos hT1) _
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hg.le] at hT
    dsimp only [Pi.sub_apply] at hT
    rcases abs_le.1 hT with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  refine IsBigO.of_bound
    (1 / Real.log 2 + C / Real.log 2 + C * 4 * (2 / (c * Real.sqrt (Real.log 2))) +
      |Real.log (Real.log 2)| + 13 / 4 + Real.log 2) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0,
    eventually_two_le_paramY_le_paramX hK', hband,
    hpow_neg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2 / 3)),
    hpow_pos.eventually_gt_atTop (2 * Real.log 2),
    hgap.eventually_gt_atTop (2 * K')] with T hT1 hll ⟨h2Y, _⟩ ⟨hlo_δ, hhi_δ⟩ hsmall hbig1 hbig2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one]
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  set δ : ℝ := |h T - h' T|
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hlo_δ
  have hδ_le1 : δ ≤ 1 := by linarith
  have hδinv_lo : Real.log 2 ≤ δ⁻¹ := by
    have h1 : (2 / 3) * (Real.log T) ^ α ≤ δ⁻¹ := by
      calc (2 / 3) * (Real.log T) ^ α
          = ((3 / 2) * (Real.log T) ^ (-α))⁻¹ := by
            rw [mul_inv, Real.rpow_neg hlogT.le, inv_inv]; ring
        _ ≤ δ⁻¹ := inv_anti₀ hδ_pos hhi_δ
    linarith [Real.log_pos one_lt_two]
  have hδinv_hi : δ⁻¹ ≤ Real.log (paramY K' T) := by
    have h1 : δ⁻¹ ≤ 2 * (Real.log T) ^ α := by
      calc δ⁻¹ ≤ ((1 / 2) * (Real.log T) ^ (-α))⁻¹ := inv_anti₀ (by positivity) hlo_δ
        _ = 2 * (Real.log T) ^ α := by
            rw [mul_inv, Real.rpow_neg hlogT.le, inv_inv]; ring
    have h2 : 2 * (Real.log T) ^ α ≤ Real.log T / (K' * Real.log (Real.log T)) := by
      rw [le_div_iff₀ (mul_pos hK' hll)]
      have hmul := (lt_div_iff₀ hll).1 hbig2
      have hpa : 0 < (Real.log T) ^ α := Real.rpow_pos_of_pos hlogT α
      calc 2 * (Real.log T) ^ α * (K' * Real.log (Real.log T))
          = (Real.log T) ^ α * (2 * K' * Real.log (Real.log T)) := by ring
        _ ≤ (Real.log T) ^ α * (Real.log T) ^ (1 - α) := by gcongr
        _ = Real.log T := by rw [← Real.rpow_add hlogT]; ring_nf; exact Real.rpow_one _
    rw [log_paramY hTpos]
    exact h1.trans h2
  have hstep1 := sum_primes_cos_div_sub_integral_le hc hC htheta hδ_pos.le h2Y
  have hstep2 := integral_cos_div_sub_log_inv_le hδ_pos hδinv_lo hδinv_hi
  have hstep3 : |Real.log (δ⁻¹) - α * Real.log (Real.log T)| ≤ Real.log 2 := by
    have hratio_lo : (1 / 2 : ℝ) ≤ δ / (Real.log T) ^ (-α) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hlogT _)).mpr hlo_δ
    have hratio_hi : δ / (Real.log T) ^ (-α) ≤ 2 :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hlogT _)).mpr
        (by linarith [Real.rpow_pos_of_pos hlogT (-α)])
    have hlog_eq : Real.log (δ⁻¹) - α * Real.log (Real.log T) =
        -Real.log (δ / (Real.log T) ^ (-α)) := by
      rw [Real.log_inv, Real.log_div hδ_pos.ne' (Real.rpow_pos_of_pos hlogT _).ne',
        Real.log_rpow hlogT]; ring
    rw [hlog_eq, abs_neg, abs_le]
    refine ⟨?_, Real.log_le_log (by positivity) hratio_hi⟩
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hratio_lo
    rwa [one_div, Real.log_inv] at this
  have hstep1' : |(∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        Real.cos (δ * Real.log p) / (p : ℝ)) -
      ∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v| ≤
      1 / Real.log 2 + C / Real.log 2 + C * 4 * (2 / (c * Real.sqrt (Real.log 2))) := by
    have h4 : C * (δ + 3) * (2 / (c * Real.sqrt (Real.log 2))) ≤
        C * 4 * (2 / (c * Real.sqrt (Real.log 2))) := by gcongr; linarith
    linarith
  have hdecomp : (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        Real.cos (δ * Real.log p) / (p : ℝ)) - α * Real.log (Real.log T) =
      ((∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        Real.cos (δ * Real.log p) / (p : ℝ)) -
        ∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v) +
      ((∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v) - Real.log (δ⁻¹)) +
      (Real.log (δ⁻¹) - α * Real.log (Real.log T)) := by ring
  rw [hdecomp]
  have ht1 := abs_add_le
    (((∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        Real.cos (δ * Real.log p) / (p : ℝ)) -
      ∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v) +
    ((∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v) - Real.log (δ⁻¹)))
    (Real.log (δ⁻¹) - α * Real.log (Real.log T))
  have ht2 := abs_add_le
    ((∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        Real.cos (δ * Real.log p) / (p : ℝ)) -
      ∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v)
    ((∫ v in Real.log 2..Real.log (paramY K' T), Real.cos (δ * v) / v) - Real.log (δ⁻¹))
  linarith

/-! ### Part 3: Abscissa Comparison `p^{-2σ₀}` vs `p^{-1}` -/

/-- Pointwise comparison between `1 / p` and `p ^ (-(2 * σ))` for primes `p` and `1 / 2 ≤ σ`. -/
theorem inv_sub_rpow_neg_two_sigma_bounds {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    0 ≤ (1 : ℝ) / p - (p : ℝ) ^ (-(2 * σ)) ∧
      (1 : ℝ) / p - (p : ℝ) ^ (-(2 * σ)) ≤ (2 * σ - 1) * (Real.log p / p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hrw : (p : ℝ) ^ (-(2 * σ)) =
      ((1 : ℝ) / p) * Real.exp (-((2 * σ - 1) * Real.log p)) := by
    calc (p : ℝ) ^ (-(2 * σ))
        = Real.exp (Real.log (p : ℝ) * -(2 * σ)) := Real.rpow_def_of_pos hp_pos _
      _ = Real.exp (-Real.log (p : ℝ) + -((2 * σ - 1) * Real.log (p : ℝ))) := by
          congr 1; ring
      _ = ((1 : ℝ) / p) * Real.exp (-((2 * σ - 1) * Real.log p)) := by
          rw [Real.exp_add, Real.exp_neg, Real.exp_log hp_pos, one_div]
  have hu : 0 ≤ (2 * σ - 1) * Real.log p := mul_nonneg (by linarith) hlogp
  have hexp_le1 : Real.exp (-((2 * σ - 1) * Real.log p)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hexp_ge : 1 - (2 * σ - 1) * Real.log p ≤ Real.exp (-((2 * σ - 1) * Real.log p)) := by
    linarith [Real.add_one_le_exp (-((2 * σ - 1) * Real.log p))]
  rw [hrw]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hexp_le1 (by positivity : (0 : ℝ) ≤ 1 / p)
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ 1 / p)
    have hEq : (1 : ℝ) / p * (1 - (2 * σ - 1) * Real.log p) =
        (1 : ℝ) / p - (2 * σ - 1) * (Real.log p / p) := by ring
    linarith

/-- Comparison of prime weights at `2σ₀` versus `1`: for `K > 0` and `K' > 0`,
`∑_{p ≤ Y} (1 / p - p^{-2σ₀}) = O((log log log T)² / log log T)`. -/
theorem sum_primes_inv_sub_rpow_two_sigmaZero_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K') :
    (fun T ↦ ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))))
      =O[atTop] (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T)) := by
  refine IsBigO.of_bound (4 * K / K') ?_
  have hlogY_big : Tendsto (fun T : ℝ ↦ Real.log (paramY K' T)) atTop atTop := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hinv : Tendsto (fun u : ℝ ↦ (Real.log u / u)⁻¹) atTop atTop :=
      Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2
        ⟨h0, (eventually_gt_atTop (1 : ℝ)).mono fun u hu ↦
          div_pos (Real.log_pos hu) (zero_lt_one.trans hu)⟩
    have hdiv : Tendsto (fun T : ℝ ↦ Real.log T / Real.log (Real.log T)) atTop atTop :=
      (hinv.comp Real.tendsto_log_atTop).congr fun T ↦ by simp [inv_div]
    refine (hdiv.atTop_mul_const (inv_pos.mpr hK')).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [log_paramY hT]; field_simp
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0,
    eventually_log_log_log_pos, eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK', hlogY_big.eventually_ge_atTop 7] with
    T hT1 hll hlll ⟨hσ_lo, _⟩ ⟨h2Y, _⟩ hlogY7
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hnn : 0 ≤ ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
      ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))) :=
    Finset.sum_nonneg fun p hp ↦
      (inv_sub_rpow_neg_two_sigma_bounds (Finset.mem_filter.mp hp).2 hσ_lo.le).1
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  have hsum_le : (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
      ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T)))) ≤
      (2 * sigmaZero K T - 1) *
        ∑ p ∈ Nat.primesLE ⌊paramY K' T⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum, ← filter_Iic_prime_eq_primesLE]
    exact Finset.sum_le_sum fun p hp ↦
      (inv_sub_rpow_neg_two_sigma_bounds (Finset.mem_filter.mp hp).2 hσ_lo.le).2
  have hmert1 := EulerProduct.abs_sum_primesLE_log_div_sub_log_le h2Y
  have hsum_log : ∑ p ∈ Nat.primesLE ⌊paramY K' T⌋₊, Real.log (p : ℝ) / (p : ℝ) ≤
      2 * Real.log (paramY K' T) := by linarith [(abs_le.1 hmert1).2]
  have h2σ : 2 * sigmaZero K T - 1 = 2 * paramW K T / Real.log T := by
    rw [sigmaZero_def]; ring
  calc ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T)))
      ≤ (2 * sigmaZero K T - 1) * (2 * Real.log (paramY K' T)) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hsum_log (by linarith))
    _ = 4 * K / K' * ((Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T)) := by
        rw [h2σ, paramW_def, log_paramY hTpos]
        field_simp [hlogT.ne', hK'.ne', hll.ne']; norm_num

end

end SelbergCLT

end Papers.arxiv_2212_01411
