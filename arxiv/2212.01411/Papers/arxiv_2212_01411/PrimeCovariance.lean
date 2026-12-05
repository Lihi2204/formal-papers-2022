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
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2212_01411.Defs
public import Papers.arxiv_2212_01411.PrimeCovarianceSums

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Empirical Covariance Matrix Asymptotics and Positive Definiteness (Lemma 6)

This module completes the covariance-matrix analysis building on Lemma 6
of Asher Roberts (`arXiv:2212.01411`), proving elementary `k = 1, 2` integral orthogonality for
`SelbergCLT.primeSum1`, sharp entrywise asymptotics for `SelbergCLT.tildeCovMatrix` (including the
sharp `(log log log T) / (log log T)` off-diagonal shift), and eventual uniform positive
definiteness of `SelbergCLT.tildeCovMatrix`.

## Main declarations

- `SelbergCLT.tildeCovMatrix_zero_zero_sub_one_isBigO`,
  `SelbergCLT.tildeCovMatrix_one_one_sub_one_isBigO`,
  `SelbergCLT.tildeCovMatrix_zero_one_sub_alpha_sub_ratio_isBigO`,
  `SelbergCLT.tildeCovMatrix_zero_one_sub_alpha_isBigO`,
  `SelbergCLT.eventually_le_tildeCovMatrix_zero_one_sub_alpha`,
  `SelbergCLT.eventually_tildeCovMatrix_quadForm_ge`,
  `SelbergCLT.eventually_tildeCovMatrix_quadForm_norm_ge`, and
  `SelbergCLT.eventually_tildeCovMatrix_posDef`: entrywise asymptotics, off-diagonal lower bound,
  and uniform positive definiteness of `tildeCovMatrix`.

## Source correspondence

- Lemma  (in `PrimeCovarianceSums.lean`, re-exported via `public import`)
  applied to `SelbergCLT.tildeCovMatrix`.

## Formalization Notes

See `Papers/arxiv_2212_01411/PrimeCovarianceSums.lean` for the `-log log log T` erratum in the first
display of Lemma 6, which propagates into the sharp off-diagonal shift
proved in `SelbergCLT.tildeCovMatrix_zero_one_sub_alpha_sub_ratio_isBigO` and
`SelbergCLT.eventually_le_tildeCovMatrix_zero_one_sub_alpha`.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory

noncomputable section

/-! ### Elementary `k = 1, 2` Integral Orthogonality for `primeSum1` -/

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma nat_cpow_neg_line_re {p : ℕ} (hp : p.Prime) (σ t a : ℝ) :
    ((p : ℂ) ^ (-((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))))).re =
      (p : ℝ) ^ (-σ) * Real.cos ((t + a) * Real.log p) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hp_pos.le]
  have hexp_arg : (Real.log (p : ℝ) : ℂ) * (-((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ)))) =
      (((-σ) * Real.log (p : ℝ) : ℝ) : ℂ) +
        (((-(t + a) * Real.log (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp,
    mul_comm (-σ) (Real.log (p : ℝ)), ← Real.rpow_def_of_pos hp_pos]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, neg_mul, Real.cos_neg]

private lemma primeSum1_eq_sum_cos (K' T σ h t : ℝ) :
    primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) =
      ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        (p : ℝ) ^ (-σ) * Real.cos ((t + h) * Real.log p) := by
  rw [primeSum1_def, complexPrimeSum_def, filter_Iic_prime_pos_eq, Complex.re_sum]
  exact Finset.sum_congr rfl fun p hp ↦ nat_cpow_neg_line_re (Finset.mem_filter.mp hp).2 σ t h

private lemma abs_integral_cos_affine_le {ω φ T : ℝ} (hω : ω ≠ 0) :
    |∫ t in T..(2 * T), Real.cos (ω * t + φ)| ≤ 2 / |ω| := by
  have hderiv : ∀ t ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun u : ℝ ↦ Real.sin (ω * u + φ) / ω) (Real.cos (ω * t + φ)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ ω * u + φ) ω t := by
      simpa using ((hasDerivAt_id t).const_mul ω).add_const φ
    refine (h1.sin.div_const ω).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hω
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (ω * t + φ)) volume T (2 * T) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, ← sub_div, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  linarith [abs_sub (Real.sin (ω * (2 * T) + φ)) (Real.sin (ω * T + φ)),
    Real.abs_sin_le_one (ω * (2 * T) + φ), Real.abs_sin_le_one (ω * T + φ)]

private lemma abs_mean_primeSum1_le {K' T σ h : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ)
    (hY : 0 ≤ paramY K' T) :
    |(1 / T) * ∫ t in T..(2 * T),
        primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ)))| ≤
      4 * paramY K' T / T := by
  set S := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  have hsum_eq : ∫ t in T..(2 * T), primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (h : ℂ))) =
      ∑ p ∈ S, (p : ℝ) ^ (-σ) * ∫ t in T..(2 * T), Real.cos ((t + h) * Real.log p) := by
    simp_rw [primeSum1_eq_sum_cos]
    rw [intervalIntegral.integral_finsetSum
      (f := fun (p : ℕ) (t : ℝ) ↦ (p : ℝ) ^ (-σ) * Real.cos ((t + h) * Real.log p))
      fun p _ ↦ (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_id.add continuous_const).mul continuous_const))).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _
  have hcard : (S.card : ℝ) ≤ paramY K' T := by
    have hsub : S ⊆ Finset.Icc 1 ⌊paramY K' T⌋₊ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hle, hpr⟩
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, Finset.mem_Iic.mp hle⟩
    exact (Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)).trans (Nat.floor_le hY)
  rw [hsum_eq, abs_mul, abs_of_pos (div_pos one_pos hT)]
  have hbound : |∑ p ∈ S, (p : ℝ) ^ (-σ) * ∫ t in T..(2 * T), Real.cos ((t + h) * Real.log p)| ≤
      4 * paramY K' T := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ S, |(p : ℝ) ^ (-σ) * ∫ t in T..(2 * T), Real.cos ((t + h) * Real.log p)|
        ≤ ∑ _p ∈ S, (4 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
          have hlogp : (1 / 2 : ℝ) < Real.log p :=
            log_two_gt_half.trans_le (Real.log_le_log two_pos hp2)
          have hrpow : (p : ℝ) ^ (-σ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have hcos_eq : ∫ t in T..(2 * T), Real.cos ((t + h) * Real.log p) =
              ∫ t in T..(2 * T), Real.cos (Real.log p * t + h * Real.log p) :=
            intervalIntegral.integral_congr fun t _ ↦ by ring_nf
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _), hcos_eq]
          have hint := abs_integral_cos_affine_le (T := T) (φ := h * Real.log p)
            (by linarith : Real.log (p : ℝ) ≠ 0)
          rw [abs_of_pos (by linarith : 0 < Real.log (p : ℝ))] at hint
          have h4 : 2 / Real.log (p : ℝ) ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
          nlinarith [abs_nonneg (∫ t in T..(2 * T), Real.cos (Real.log p * t + h * Real.log p))]
      _ = 4 * (S.card : ℝ) := by simp [mul_comm]
      _ ≤ 4 * paramY K' T := by linarith
  calc 1 / T * |∑ p ∈ S, (p : ℝ) ^ (-σ) * ∫ t in T..(2 * T), Real.cos ((t + h) * Real.log p)|
      ≤ 1 / T * (4 * paramY K' T) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 * paramY K' T / T := by ring

private lemma abs_log_sub_ge_inv_max {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {Y : ℝ} (hpY : (p : ℝ) ≤ Y) (hqY : (q : ℝ) ≤ Y) :
    1 / Y ≤ |Real.log (p : ℝ) - Real.log (q : ℝ)| := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hY0 : 0 < Y := hp0.trans_le hpY
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
      have : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
      linarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.log_lt_log hp0 (by exact_mod_cast hlt))),
      ← Real.log_div hq0.ne' hp0.ne']
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hq0 hp0)
    have hEq : 1 - ((q : ℝ) / (p : ℝ))⁻¹ = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
      field_simp [hq0.ne', hp0.ne']
    calc 1 / Y ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq0 hqY
      _ ≤ ((q : ℝ) - (p : ℝ)) / (q : ℝ) := div_le_div_of_nonneg_right hdiff hq0.le
      _ ≤ Real.log ((q : ℝ) / (p : ℝ)) := by linarith
  · have hdiff : (1 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
      have : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
      linarith
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hq0 (by exact_mod_cast hgt))),
      ← Real.log_div hp0.ne' hq0.ne']
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hp0 hq0)
    have hEq : 1 - ((p : ℝ) / (q : ℝ))⁻¹ = ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by
      field_simp [hp0.ne', hq0.ne']
    calc 1 / Y ≤ 1 / (p : ℝ) := one_div_le_one_div_of_le hp0 hpY
      _ ≤ ((p : ℝ) - (q : ℝ)) / (p : ℝ) := div_le_div_of_nonneg_right hdiff hp0.le
      _ ≤ Real.log ((p : ℝ) / (q : ℝ)) := by linarith

private lemma abs_second_cross_primeSum1_sub_le {K' T σ a b : ℝ} (hT : 0 < T) (hσ : 0 ≤ σ)
    (h2Y : 2 ≤ paramY K' T) :
    |(1 / T) * (∫ t in T..(2 * T),
        primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))) *
          primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (b : ℂ)))) -
      (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        (p : ℝ) ^ (-(2 * σ)) * Real.cos (|a - b| * Real.log p)| ≤
      3 * (paramY K' T) ^ 3 / T := by
  set Y := paramY K' T
  set S := (Finset.Iic ⌊Y⌋₊).filter Nat.Prime
  have hY0 : 0 < Y := by linarith
  have hcard : (S.card : ℝ) ≤ Y := by
    have hsub : S ⊆ Finset.Icc 1 ⌊Y⌋₊ := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hle, hpr⟩
      exact Finset.mem_Icc.mpr ⟨hpr.one_le, Finset.mem_Iic.mp hle⟩
    exact (Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)).trans (Nat.floor_le hY0.le)
  have hprod_cos : ∀ x y : ℝ, Real.cos x * Real.cos y =
      (1 / 2) * Real.cos (x - y) + (1 / 2) * Real.cos (x + y) := fun x y ↦ by
    linarith [Real.cos_sub x y, Real.cos_add x y]
  have hcos_abs (p : ℕ) : Real.cos ((a - b) * Real.log p) = Real.cos (|a - b| * Real.log p) := by
    rcases le_or_gt 0 (a - b) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, neg_mul, Real.cos_neg]
  have hpair_int (p q : ℕ) :
      IntervalIntegrable (fun t : ℝ ↦
        (p : ℝ) ^ (-σ) * Real.cos ((t + a) * Real.log p) *
          ((q : ℝ) ^ (-σ) * Real.cos ((t + b) * Real.log q))) volume T (2 * T) :=
    ((continuous_const.mul (Real.continuous_cos.comp
        ((continuous_id.add continuous_const).mul continuous_const))).mul
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_id.add continuous_const).mul continuous_const)))).intervalIntegrable _ _
  have hexpand : (1 / T) * (∫ t in T..(2 * T),
      primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (a : ℂ))) *
        primeSum1 K' T ((σ : ℂ) + Complex.I * ((t : ℂ) + (b : ℂ)))) =
      ∑ p ∈ S, ∑ q ∈ S, (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) *
        ((1 / T) * ∫ t in T..(2 * T),
          Real.cos ((t + a) * Real.log p) * Real.cos ((t + b) * Real.log q)) := by
    simp_rw [primeSum1_eq_sum_cos, Finset.sum_mul_sum]
    rw [intervalIntegral.integral_finsetSum
      (f := fun (p : ℕ) (t : ℝ) ↦ ∑ q ∈ S, (p : ℝ) ^ (-σ) * Real.cos ((t + a) * Real.log p) *
        ((q : ℝ) ^ (-σ) * Real.cos ((t + b) * Real.log q)))
      (fun p _ ↦ (continuous_finsetSum S fun q _ ↦
        (continuous_const.mul (Real.continuous_cos.comp
          ((continuous_id.add continuous_const).mul continuous_const))).mul
        (continuous_const.mul (Real.continuous_cos.comp
          ((continuous_id.add continuous_const).mul continuous_const)))).intervalIntegrable _ _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum
      (f := fun (q : ℕ) (t : ℝ) ↦ (p : ℝ) ^ (-σ) * Real.cos ((t + a) * Real.log p) *
        ((q : ℝ) ^ (-σ) * Real.cos ((t + b) * Real.log q)))
      (fun q _ ↦ hpair_int p q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hrw : (fun t : ℝ ↦ (p : ℝ) ^ (-σ) * Real.cos ((t + a) * Real.log p) *
        ((q : ℝ) ^ (-σ) * Real.cos ((t + b) * Real.log q))) =
        fun t : ℝ ↦ ((p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ)) *
          (Real.cos ((t + a) * Real.log p) * Real.cos ((t + b) * Real.log q)) := by
      funext t; ring
    rw [hrw, intervalIntegral.integral_const_mul]; ring
  have hdiag_rew : (1 / 2) * ∑ p ∈ S, (p : ℝ) ^ (-(2 * σ)) * Real.cos (|a - b| * Real.log p) =
      ∑ p ∈ S, ∑ q ∈ S, if p = q then
        (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) * ((1 / 2) * Real.cos (|a - b| * Real.log p)) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_ite_eq S p, ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
    rw [← Real.rpow_add hp0, show -σ + -σ = -(2 * σ) by ring]; ring
  rw [hexpand, hdiag_rew, ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ p ∈ S, ∀ q ∈ S,
      |(p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) *
          ((1 / T) * ∫ t in T..(2 * T),
            Real.cos ((t + a) * Real.log p) * Real.cos ((t + b) * Real.log q)) -
        (if p = q then (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) *
          ((1 / 2) * Real.cos (|a - b| * Real.log p)) else 0)| ≤ 3 * Y / T := by
    intro p hp q hq
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2
    have hpY : (p : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hp).1)).trans (Nat.floor_le hY0.le)
    have hqY : (q : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hq).1)).trans (Nat.floor_le hY0.le)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_le
    have hwt_nn : 0 ≤ (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) :=
      mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    have hwt_le1 : (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) ≤ 1 := by
      have h1 : (p : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
      have h2 : (q : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
      nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ p) (-σ)]
    have hlogp : (1 / 2 : ℝ) < Real.log p :=
      log_two_gt_half.trans_le (Real.log_le_log two_pos (by exact_mod_cast hpp.two_le))
    have hlogq : (1 / 2 : ℝ) < Real.log q :=
      log_two_gt_half.trans_le (Real.log_le_log two_pos (by exact_mod_cast hqp.two_le))
    have hsum_cos_int : IntervalIntegrable
        (fun t : ℝ ↦ Real.cos ((Real.log p + Real.log q) * t +
          (a * Real.log p + b * Real.log q))) volume T (2 * T) :=
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
    have hdiff_cos_int : IntervalIntegrable
        (fun t : ℝ ↦ Real.cos ((Real.log p - Real.log q) * t +
          (a * Real.log p - b * Real.log q))) volume T (2 * T) :=
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
    have hint_split : ∫ t in T..(2 * T),
        Real.cos ((t + a) * Real.log p) * Real.cos ((t + b) * Real.log q) =
        (1 / 2) * (∫ t in T..(2 * T), Real.cos ((Real.log p - Real.log q) * t +
          (a * Real.log p - b * Real.log q))) +
        (1 / 2) * (∫ t in T..(2 * T), Real.cos ((Real.log p + Real.log q) * t +
          (a * Real.log p + b * Real.log q))) := by
      have hcongr : (fun t : ℝ ↦ Real.cos ((t + a) * Real.log p) *
            Real.cos ((t + b) * Real.log q)) =
          fun t : ℝ ↦ (1 / 2) * Real.cos ((Real.log p - Real.log q) * t +
            (a * Real.log p - b * Real.log q)) +
            (1 / 2) * Real.cos ((Real.log p + Real.log q) * t +
              (a * Real.log p + b * Real.log q)) := by
        funext t
        rw [hprod_cos]; congr 2 <;> ring
      rw [hcongr, intervalIntegral.integral_add (hdiff_cos_int.const_mul _)
        (hsum_cos_int.const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hbound_sum : |∫ t in T..(2 * T), Real.cos ((Real.log p + Real.log q) * t +
        (a * Real.log p + b * Real.log q))| ≤ 2 := by
      have hb := abs_integral_cos_affine_le (T := T) (ω := Real.log p + Real.log q)
        (φ := a * Real.log p + b * Real.log q) (by linarith)
      rw [abs_of_pos (by linarith : 0 < Real.log (p : ℝ) + Real.log (q : ℝ))] at hb
      exact hb.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hint_split, sub_self]
      simp_rw [zero_mul, zero_add]
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show a * Real.log p - b * Real.log p = (a - b) * Real.log p by ring, hcos_abs]
      have hsimp : (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) *
          (1 / T * (1 / 2 * ((2 * T - T) * Real.cos (|a - b| * Real.log p)) +
            1 / 2 * ∫ t in T..(2 * T), Real.cos ((Real.log p + Real.log p) * t +
              (a * Real.log p + b * Real.log p)))) -
          (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) * (1 / 2 * Real.cos (|a - b| * Real.log p)) =
          ((p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ)) * ((1 / (2 * T)) *
            ∫ t in T..(2 * T), Real.cos ((Real.log p + Real.log p) * t +
              (a * Real.log p + b * Real.log p))) := by field_simp [hT.ne']; ring
      rw [hsimp, abs_mul, abs_of_nonneg hwt_nn, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / (2 * T))]
      calc (p : ℝ) ^ (-σ) * (p : ℝ) ^ (-σ) * (1 / (2 * T) * |∫ t in T..(2 * T),
            Real.cos ((Real.log p + Real.log p) * t + (a * Real.log p + b * Real.log p))|)
          ≤ 1 * (1 / (2 * T) * 2) :=
            mul_le_mul hwt_le1 (mul_le_mul_of_nonneg_left hbound_sum (by positivity))
              (by positivity) zero_le_one
        _ = 1 / T := by field_simp [hT.ne']
        _ ≤ 3 * Y / T := div_le_div_of_nonneg_right (by linarith) hT.le
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq), sub_zero, hint_split, abs_mul,
        abs_of_nonneg hwt_nn, abs_mul, abs_of_pos (div_pos one_pos hT)]
      have hsep_pq := abs_log_sub_ge_inv_max hpp hqp hpq hpY hqY
      have hne_ω : Real.log (p : ℝ) - Real.log (q : ℝ) ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hsep_pq; linarith [div_pos one_pos hY0]
      have hbound_diff : |∫ t in T..(2 * T), Real.cos ((Real.log p - Real.log q) * t +
          (a * Real.log p - b * Real.log q))| ≤ 2 * Y := by
        refine (abs_integral_cos_affine_le (T := T) (ω := Real.log p - Real.log q)
          (φ := a * Real.log p - b * Real.log q) hne_ω).trans ?_
        rw [div_le_iff₀ (abs_pos.mpr hne_ω)]
        have hmul := mul_le_mul_of_nonneg_left hsep_pq (by positivity : (0 : ℝ) ≤ 2 * Y)
        have hcan : 2 * Y * (1 / Y) = 2 := by field_simp [hY0.ne']
        linarith
      have htri := abs_add_le
        ((1 / 2) * ∫ t in T..(2 * T), Real.cos ((Real.log p - Real.log q) * t +
          (a * Real.log p - b * Real.log q)))
        ((1 / 2) * ∫ t in T..(2 * T), Real.cos ((Real.log p + Real.log q) * t +
          (a * Real.log p + b * Real.log q)))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      calc (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) * (1 / T * _)
          ≤ 1 * (1 / T * (3 * Y)) :=
            mul_le_mul hwt_le1 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
              (by positivity) zero_le_one
        _ = 3 * Y / T := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ S, |(∑ q ∈ S, (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) *
          ((1 / T) * ∫ t in T..(2 * T),
            Real.cos ((t + a) * Real.log p) * Real.cos ((t + b) * Real.log q))) -
          ∑ q ∈ S, if p = q then (p : ℝ) ^ (-σ) * (q : ℝ) ^ (-σ) *
            ((1 / 2) * Real.cos (|a - b| * Real.log p)) else 0|
      ≤ ∑ _p ∈ S, ∑ _q ∈ S, (3 * Y / T) := Finset.sum_le_sum fun p hp ↦ by
          rw [← Finset.sum_sub_distrib]
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun q hq ↦ hterm_bound p hp q hq)
    _ = (S.card : ℝ) ^ 2 * (3 * Y / T) := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ Y ^ 2 * (3 * Y / T) :=
        mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) S.card]) (by positivity)
    _ = 3 * Y ^ 3 / T := by ring

/-! ### Empirical Covariance Matrix Asymptotics and Positive Definiteness -/

private lemma tildeCovMatrix_apply_eq_cov_primeSum1 {K K' T h h' : ℝ} (hT : 0 < T) (i j : Fin 2) :
    tildeCovMatrix K K' T h h' i j =
      ((1 / T) * (∫ t in T..(2 * T),
          primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if i = 0 then h else h')) *
            primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if j = 0 then h else h'))) -
        ((1 / T) * ∫ t in T..(2 * T),
          primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if i = 0 then h else h'))) *
        ((1 / T) * ∫ t in T..(2 * T),
          primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if j = 0 then h else h')))) /
      (tildeStdDev K' T) ^ 2 := by
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  have hcont := continuous_vecP1 K K' T h h'
  have hmeas : AEMeasurable (vecP1 K K' T h h') μ := hcont.measurable.aemeasurable
  have hcoord_cont : ∀ k : Fin 2, Continuous (fun t : ℝ ↦ vecP1 K K' T h h' t k) := fun k ↦
    (EuclideanSpace.proj k).continuous.comp hcont
  have hcoord_memLp : ∀ k : Fin 2, MemLp (fun t : ℝ ↦ vecP1 K K' T h h' t k) 2 μ := fun k ↦ by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image (hcoord_cont k).norm).bddAbove
    exact MemLp.of_bound (hcoord_cont k).aestronglyMeasurable C
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun t ht ↦
        hC ⟨t, Set.Ioc_subset_Icc_self ht, rfl⟩)
  have hmap_cov : tildeCovMatrix K K' T h h' i j =
      cov[fun t ↦ vecP1 K K' T h h' t i, fun t ↦ vecP1 K K' T h h' t j; μ] := by
    rw [tildeCovMatrix_def, TauCeti.covMatrix_apply, covariance, covariance]
    have hi_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
      (EuclideanSpace.proj i).continuous
    have hj_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) :=
      (EuclideanSpace.proj j).continuous
    rw [integral_map hmeas hi_cont.aestronglyMeasurable,
      integral_map hmeas hj_cont.aestronglyMeasurable]
    have hprod_meas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          (z i - ∫ ω, vecP1 K K' T h h' ω i ∂μ) *
            (z j - ∫ ω, vecP1 K K' T h h' ω j ∂μ))
        (μ.map (vecP1 K K' T h h')) :=
      ((hi_cont.sub continuous_const).fun_mul (hj_cont.sub continuous_const)).aestronglyMeasurable
    rw [integral_map hmeas hprod_meas]
  rw [hmap_cov, covariance_eq_sub (hcoord_memLp i) (hcoord_memLp j)]
  have hvec_eval (k : Fin 2) (t : ℝ) : vecP1 K K' T h h' t k =
      primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if k = 0 then h else h')) /
        tildeStdDev K' T := by
    fin_cases k <;> simp [vecP1_def]
  simp only [Pi.mul_apply, hvec_eval]
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T),
    TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T),
    TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T)]
  simp only [smul_eq_mul, show (2 * T - T)⁻¹ = 1 / T by rw [one_div]; congr 1; ring]
  have hmul_div : (fun t : ℝ ↦
      (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if i = 0 then h else h')) /
        tildeStdDev K' T) *
      (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if j = 0 then h else h')) /
        tildeStdDev K' T)) =
      fun t : ℝ ↦
        (primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if i = 0 then h else h')) *
          primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + if j = 0 then h else h'))) /
        (tildeStdDev K' T) ^ 2 := by
    funext t; ring
  rw [hmul_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
    intervalIntegral.integral_div]
  ring

private lemma paramY_pow_three_div_isBigO {K' : ℝ} (hK' : 0 < K') :
    (fun T ↦ (paramY K' T) ^ 3 / T) =O[atTop]
      (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T)) := by
  have hpow : Tendsto (fun T : ℝ ↦ T ^ (-(1 / 2 : ℝ)) * Real.log (Real.log T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ Real.log T / T ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.tendsto_div_nhds_zero
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        tendsto_log_log_atTop.eventually_gt_atTop 0] with T hT1 hll
      positivity
    · filter_upwards [eventually_gt_atTop (1 : ℝ),
        tendsto_log_log_atTop.eventually_gt_atTop 0] with T hT1 hll
      have hTpos : 0 < T := zero_lt_one.trans hT1
      have hle : Real.log (Real.log T) ≤ Real.log T :=
        (Real.log_le_sub_one_of_pos (Real.log_pos hT1)).trans (by linarith)
      rw [Real.rpow_neg hTpos.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hle (Real.rpow_nonneg hTpos.le _)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop (6 / K'),
    tendsto_log_log_log_atTop.eventually_ge_atTop 1,
    hpow.eventually (gt_mem_nhds zero_lt_one)] with T hT1 hll hlll hsmall
  have hTpos : 0 < T := zero_lt_one.trans hT1
  have hll_pos : 0 < Real.log (Real.log T) := (div_pos (by norm_num) hK').trans hll
  have hY3 : (paramY K' T) ^ 3 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [paramY_def, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hTpos.le,
      ← Real.rpow_sub_one hTpos.ne']
    refine Real.rpow_le_rpow_of_exponent_le hT1.le ?_
    have hmul : 6 < K' * Real.log (Real.log T) := (div_lt_iff₀' hK').mp hll
    have hle : 3 / (K' * Real.log (Real.log T)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hK' hll_pos) two_pos]; linarith
    have : 1 / (K' * Real.log (Real.log T)) * (3 : ℕ) = 3 / (K' * Real.log (Real.log T)) := by
      push_cast; ring
    linarith
  rw [Real.norm_of_nonneg (by rw [paramY_def]; positivity),
    Real.norm_of_nonneg (by positivity), one_mul]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.log (Real.log T) :=
    (le_div_iff₀ hll_pos).mpr hsmall.le
  have h2 : 1 / Real.log (Real.log T) ≤
      (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T) :=
    div_le_div_of_nonneg_right (by nlinarith) hll_pos.le
  exact hY3.trans (h1.trans h2)

private lemma tildeCovMatrix_entry_diff_le {K K' T h h' : ℝ} (hT : 1 < T)
    (hσ : 0 ≤ sigmaZero K T) (h2Y : 2 ≤ paramY K' T) (i j : Fin 2) :
    |tildeCovMatrix K K' T h h' i j -
      (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        (p : ℝ) ^ (-(2 * sigmaZero K T)) *
          Real.cos (|(if i = 0 then h else h') - (if j = 0 then h else h')| * Real.log p)) /
      (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p)| ≤
      (38 * (paramY K' T) ^ 3 / T) /
        (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p) := by
  have hTpos : 0 < T := zero_lt_one.trans hT
  have hY0 : 0 < paramY K' T := by linarith
  set D : ℝ := ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p
  have hD_pos : 0 < D := by
    have hmem : 2 ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.le_floor h2Y), Nat.prime_two⟩
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / (2 : ℕ))
      (Finset.single_le_sum (f := fun p : ℕ ↦ (1 : ℝ) / p) (fun _ _ ↦ by positivity) hmem)
  have hsq : (tildeStdDev K' T) ^ 2 = (1 / 2) * D := by
    rw [tildeStdDev_def, Real.sq_sqrt (by positivity)]
  rw [tildeCovMatrix_apply_eq_cov_primeSum1 hTpos, hsq]
  set a := if i = 0 then h else h'
  set b := if j = 0 then h else h'
  set M := (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
    (p : ℝ) ^ (-(2 * sigmaZero K T)) * Real.cos (|a - b| * Real.log p)
  set E₂ := (1 / T) * ∫ t in T..(2 * T),
    primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a)) *
      primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + b))
  set E₁a := (1 / T) * ∫ t in T..(2 * T),
    primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))
  set E₁b := (1 / T) * ∫ t in T..(2 * T),
    primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + b))
  have hMdiv : (∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
      (p : ℝ) ^ (-(2 * sigmaZero K T)) * Real.cos (|a - b| * Real.log p)) / D =
      M / ((1 / 2) * D) := by
    dsimp only [M]; field_simp [hD_pos.ne']
  rw [hMdiv, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (1 / 2) * D)]
  have h2 : |E₂ - M| ≤ 3 * (paramY K' T) ^ 3 / T := by
    dsimp only [E₂, M]
    exact abs_second_cross_primeSum1_sub_le (K' := K') (T := T) (σ := sigmaZero K T)
      (a := a) (b := b) hTpos hσ h2Y
  have h1a : |E₁a| ≤ 4 * paramY K' T / T := by
    dsimp only [E₁a]
    exact abs_mean_primeSum1_le (K' := K') (T := T) (σ := sigmaZero K T) (h := a) hTpos hσ hY0.le
  have h1b : |E₁b| ≤ 4 * paramY K' T / T := by
    dsimp only [E₁b]
    exact abs_mean_primeSum1_le (K' := K') (T := T) (σ := sigmaZero K T) (h := b) hTpos hσ hY0.le
  have h1ab : |E₁a * E₁b| ≤ 16 * (paramY K' T) ^ 3 / T := by
    rw [abs_mul]
    calc |E₁a| * |E₁b| ≤ (4 * paramY K' T / T) * (4 * paramY K' T / T) :=
          mul_le_mul h1a h1b (abs_nonneg _) (by positivity)
      _ = 16 * (paramY K' T) ^ 2 / T ^ 2 := by ring
      _ ≤ 16 * (paramY K' T) ^ 3 / T := by
          have hY2 : (paramY K' T) ^ 2 ≤ (paramY K' T) ^ 3 := by nlinarith
          have hT2 : T ≤ T ^ 2 := by nlinarith
          calc 16 * (paramY K' T) ^ 2 / T ^ 2 ≤ 16 * (paramY K' T) ^ 3 / T ^ 2 := by gcongr
            _ ≤ 16 * (paramY K' T) ^ 3 / T :=
                div_le_div_of_nonneg_left (by positivity) hTpos hT2
  have hnum : |E₂ - E₁a * E₁b - M| ≤ 19 * (paramY K' T) ^ 3 / T := by
    rw [show E₂ - E₁a * E₁b - M = (E₂ - M) + -(E₁a * E₁b) by ring]
    calc |(E₂ - M) + -(E₁a * E₁b)| ≤ |E₂ - M| + |-(E₁a * E₁b)| := abs_add_le _ _
      _ = |E₂ - M| + |E₁a * E₁b| := by rw [abs_neg]
      _ ≤ 3 * (paramY K' T) ^ 3 / T + 16 * (paramY K' T) ^ 3 / T := add_le_add h2 h1ab
      _ = 19 * (paramY K' T) ^ 3 / T := by ring
  dsimp only [E₂, E₁a, E₁b, M] at hnum
  calc |(1 / T * (∫ t in T..(2 * T),
          primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a)) *
            primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + b))) -
          (1 / T * ∫ t in T..(2 * T),
            primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + a))) *
          (1 / T * ∫ t in T..(2 * T),
            primeSum1 K' T ((sigmaZero K T : ℂ) + Complex.I * (t + b)))) -
          (1 / 2) * ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
            (p : ℝ) ^ (-(2 * sigmaZero K T)) * Real.cos (|a - b| * Real.log p)| / ((1 / 2) * D)
      ≤ (19 * (paramY K' T) ^ 3 / T) / ((1 / 2) * D) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (38 * (paramY K' T) ^ 3 / T) / D := by field_simp [hD_pos.ne']; ring

private lemma eventually_sum_primes_inv_paramY_ge_half {K' : ℝ} (hK' : 0 < K') :
    ∀ᶠ T : ℝ in atTop,
      (1 / 2) * Real.log (Real.log T) ≤
        ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun u ↦ by
      rw [Real.rpow_one]
  have hrat : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T))
      atTop (𝓝 0) :=
    h0.comp tendsto_log_log_atTop
  obtain ⟨C, hC⟩ := (sum_primes_inv_paramY_asymptotic hK').bound
  filter_upwards [hC, tendsto_log_log_atTop.eventually_gt_atTop (4 * max C 0 + 1),
    hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with T hT hll hsmall
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hT
  have hll_pos : 0 < Real.log (Real.log T) := by linarith [le_max_right C 0]
  have hlll_le : Real.log (Real.log (Real.log T)) ≤ (1 / 4) * Real.log (Real.log T) :=
    (div_lt_iff₀ hll_pos).mp hsmall |>.le
  have hC_le : C ≤ (1 / 4) * Real.log (Real.log T) := by linarith [le_max_left C 0]
  linarith [(abs_le.1 hT).1]

private lemma tildeCovMatrix_diag_sub_one_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h h' : ℝ → ℝ) (i : Fin 2) :
    (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) i i - 1) =O[atTop]
      (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2) := by
  obtain ⟨C₁, hC₁⟩ := (sum_primes_inv_sub_rpow_two_sigmaZero_isBigO hK hK').bound
  obtain ⟨C₂, hC₂⟩ := (paramY_pow_three_div_isBigO hK').bound
  refine IsBigO.of_bound (2 * (max C₁ 0 + 38 * max C₂ 0)) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 0,
    eventually_sigmaZero_mem hK, eventually_two_le_paramY_le_paramX hK',
    eventually_sum_primes_inv_paramY_ge_half hK', hC₁, hC₂] with
    T hT1 hll ⟨hσ_lo, _⟩ ⟨h2Y, _⟩ hD_lo h1 h2
  set S := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set D := ∑ p ∈ S, (1 : ℝ) / p
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hdiff : |tildeCovMatrix K K' T (h T) (h' T) i i -
      (∑ p ∈ S, (p : ℝ) ^ (-(2 * sigmaZero K T))) / D| ≤ (38 * (paramY K' T) ^ 3 / T) / D := by
    have h := tildeCovMatrix_entry_diff_le (K := K) (K' := K') (h := h T) (h' := h' T)
      hT1 (by linarith) h2Y i i
    simpa only [sub_self, abs_zero, zero_mul, Real.cos_zero, mul_one] using h
  have hsub1 : (∑ p ∈ S, (p : ℝ) ^ (-(2 * sigmaZero K T))) / D - 1 =
      -(∑ p ∈ S, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T)))) / D := by
    rw [Finset.sum_sub_distrib, neg_sub, sub_div, div_self hD_pos.ne']
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1 h2
  have htri : |tildeCovMatrix K K' T (h T) (h' T) i i - 1| ≤
      (38 * (paramY K' T) ^ 3 / T +
        |∑ p ∈ S, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T)))|) / D := by
    rw [show tildeCovMatrix K K' T (h T) (h' T) i i - 1 =
        (tildeCovMatrix K K' T (h T) (h' T) i i -
          (∑ p ∈ S, (p : ℝ) ^ (-(2 * sigmaZero K T))) / D) +
        ((∑ p ∈ S, (p : ℝ) ^ (-(2 * sigmaZero K T))) / D - 1) by ring]
    rw [hsub1]
    have hab := abs_add_le
      (tildeCovMatrix K K' T (h T) (h' T) i i -
        (∑ p ∈ S, (p : ℝ) ^ (-(2 * sigmaZero K T))) / D)
      (-(∑ p ∈ S, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T)))) / D)
    rw [abs_div, abs_neg, abs_of_pos hD_pos] at hab
    rw [add_div]; linarith
  have hnum_le : 38 * (paramY K' T) ^ 3 / T +
      |∑ p ∈ S, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T)))| ≤
      (max C₁ 0 + 38 * max C₂ 0) *
        ((Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T)) := by
    rw [abs_of_nonneg (by rw [paramY_def]; positivity)] at h2
    have h2' := h2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (by positivity))
    have h1' := h1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (by positivity))
    have h38 : 38 * (paramY K' T) ^ 3 / T = 38 * ((paramY K' T) ^ 3 / T) := by ring
    linarith
  calc |tildeCovMatrix K K' T (h T) (h' T) i i - 1|
      ≤ ((max C₁ 0 + 38 * max C₂ 0) *
          ((Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T))) / D :=
        htri.trans (div_le_div_of_nonneg_right hnum_le hD_pos.le)
    _ ≤ ((max C₁ 0 + 38 * max C₂ 0) *
          ((Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T))) /
        ((1 / 2) * Real.log (Real.log T)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lo
    _ = 2 * (max C₁ 0 + 38 * max C₂ 0) *
          ((Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2) := by
        field_simp [hll.ne']

/-- Asymptotic for the `(0, 0)` diagonal entry of `tildeCovMatrix`:
`tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1 = O((log log log T)² / (log log T)²)`. -/
theorem tildeCovMatrix_zero_zero_sub_one_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h h' : ℝ → ℝ) :
    (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1) =O[atTop]
      (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2) :=
  tildeCovMatrix_diag_sub_one_isBigO hK hK' h h' 0

/-- Asymptotic for the `(1, 1)` diagonal entry of `tildeCovMatrix`:
`tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1 = O((log log log T)² / (log log T)²)`. -/
theorem tildeCovMatrix_one_one_sub_one_isBigO {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h h' : ℝ → ℝ) :
    (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1) =O[atTop]
      (fun T ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2) :=
  tildeCovMatrix_diag_sub_one_isBigO hK hK' h h' 1

/-- Sharp asymptotic for the off-diagonal entry `(0, 1)` of `tildeCovMatrix`:
`tildeCovMatrix 0 1 - α - α * (log log log T / log log T) = O(1 / log log T)`. -/
theorem tildeCovMatrix_zero_one_sub_alpha_sub_ratio_isBigO {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 1 - α -
      α * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T))) =O[atTop]
      (fun T ↦ 1 / Real.log (Real.log T)) := by
  have hsq_div : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T))
      atTop (𝓝 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero :
      Tendsto (fun u : ℝ ↦ Real.log u ^ 2 / u) atTop (𝓝 0)).comp tendsto_log_log_atTop
  obtain ⟨C_D, hC_D⟩ := (sum_primes_inv_paramY_asymptotic hK').bound
  obtain ⟨C_N, hC_N⟩ := (sum_primes_cos_div_paramY_asymptotic hK' hα0 hα1 hsep).bound
  obtain ⟨C_σ, hC_σ⟩ := (sum_primes_inv_sub_rpow_two_sigmaZero_isBigO hK hK').bound
  obtain ⟨C_Y, hC_Y⟩ := (paramY_pow_three_div_isBigO hK').bound
  set M_D := max C_D 0; set M_N := max C_N 0; set M_σ := max C_σ 0; set M_Y := max C_Y 0
  refine IsBigO.of_bound (2 * (38 * M_Y + M_σ + M_N + α * M_D + α * (1 + M_D))) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_gt_atTop 1,
    eventually_log_log_log_pos, eventually_sigmaZero_mem hK,
    eventually_two_le_paramY_le_paramX hK', eventually_sum_primes_inv_paramY_ge_half hK',
    hsq_div.eventually (gt_mem_nhds zero_lt_one), hC_D, hC_N, hC_σ, hC_Y] with
    T hT1 hll1 hlll ⟨hσ_lo, _⟩ ⟨h2Y, _⟩ hD_lo hsq1 hD_bd hN_bd hσ_bd hY_bd
  have hll : 0 < Real.log (Real.log T) := zero_lt_one.trans hll1
  set S := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set D := ∑ p ∈ S, (1 : ℝ) / p
  set L := Real.log (Real.log T); set L₃ := Real.log (Real.log (Real.log T))
  set N := ∑ p ∈ S, Real.cos (|h T - h' T| * Real.log p) / (p : ℝ)
  set N' := ∑ p ∈ S, (p : ℝ) ^ (-(2 * sigmaZero K T)) * Real.cos (|h T - h' T| * Real.log p)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo
  have hdiff : |tildeCovMatrix K K' T (h T) (h' T) 0 1 - N' / D| ≤
      (38 * (paramY K' T) ^ 3 / T) / D := by
    have h01 := tildeCovMatrix_entry_diff_le (K := K) (K' := K') (h := h T) (h' := h' T)
      hT1 (by linarith) h2Y 0 1
    simpa only [ite_true, Fin.reduceEq, ite_false] using h01
  rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hD_bd hN_bd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hσ_bd hY_bd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  have hY3_le : (paramY K' T) ^ 3 / T ≤ M_Y := by
    rw [abs_of_nonneg (by rw [paramY_def]; positivity)] at hY_bd
    exact (hY_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C_Y 0) (by positivity))).trans
      (mul_le_of_le_one_right (le_max_right C_Y 0) hsq1.le)
  have hcos_wt : |N' - N| ≤ M_σ := by
    have hnn_sum : 0 ≤ ∑ p ∈ S, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))) :=
      Finset.sum_nonneg fun p hp ↦
        (inv_sub_rpow_neg_two_sigma_bounds (Finset.mem_filter.mp hp).2 hσ_lo.le).1
    have hsum_abs : |N' - N| ≤ ∑ p ∈ S, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))) := by
      dsimp only [N', N]; rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
      have hnn := (inv_sub_rpow_neg_two_sigma_bounds (Finset.mem_filter.mp hp).2 hσ_lo.le).1
      rw [show (p : ℝ) ^ (-(2 * sigmaZero K T)) * Real.cos (|h T - h' T| * Real.log p) -
            Real.cos (|h T - h' T| * Real.log p) / (p : ℝ) =
          -(((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))) *
            Real.cos (|h T - h' T| * Real.log p)) by ring,
        abs_neg, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
    rw [abs_of_nonneg hnn_sum] at hσ_bd
    exact hsum_abs.trans <|
      (hσ_bd.trans (mul_le_mul_of_nonneg_right (le_max_left C_σ 0) (by positivity))).trans
        (mul_le_of_le_one_right (le_max_right C_σ 0) hsq1.le)
  set E_N := N - α * L; set E_D := D - (L - L₃)
  have hEN : |E_N| ≤ M_N := hN_bd.trans (le_max_left C_N 0)
  have hED : |E_D| ≤ M_D := hD_bd.trans (le_max_left C_D 0)
  have hmain_bd : |N / D - α - α * (L₃ / L)| ≤ (M_N + α * M_D + α * (1 + M_D)) / D := by
    have halg : N / D - α - α * (L₃ / L) =
        ((E_N - α * E_D) + α * ((L₃ ^ 2 / L) - E_D * (L₃ / L))) / D := by
      have hN_eq : N = α * L + E_N := by dsimp only [E_N]; ring
      have hD_eq : D = L - L₃ + E_D := by dsimp only [E_D]; ring
      field_simp [hD_pos.ne', hll.ne']; rw [hN_eq, hD_eq]; ring
    have hL3_div_L : L₃ / L ≤ 1 :=
      (div_le_one hll).mpr ((Real.log_le_sub_one_of_pos hll).trans (by linarith))
    rw [halg, abs_div, abs_of_pos hD_pos]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    have h1 : |E_N - α * E_D| ≤ M_N + α * M_D := by
      have := abs_sub E_N (α * E_D); rw [abs_mul, abs_of_pos hα0] at this; nlinarith
    have h2 : |L₃ ^ 2 / L - E_D * (L₃ / L)| ≤ 1 + M_D := by
      have htri := abs_sub (L₃ ^ 2 / L) (E_D * (L₃ / L))
      rw [abs_of_nonneg (by positivity : 0 ≤ L₃ ^ 2 / L), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ L₃ / L)] at htri
      have hprod : |E_D| * (L₃ / L) ≤ M_D :=
        (mul_le_mul_of_nonneg_right hED (by positivity)).trans
          (mul_le_of_le_one_right (le_max_right C_D 0) hL3_div_L)
      linarith
    have htri := abs_add_le (E_N - α * E_D) (α * (L₃ ^ 2 / L - E_D * (L₃ / L)))
    rw [abs_mul, abs_of_pos hα0] at htri; nlinarith
  have htot : |tildeCovMatrix K K' T (h T) (h' T) 0 1 - α - α * (L₃ / L)| ≤
      (38 * M_Y + M_σ + M_N + α * M_D + α * (1 + M_D)) / D := by
    rw [show tildeCovMatrix K K' T (h T) (h' T) 0 1 - α - α * (L₃ / L) =
        (tildeCovMatrix K K' T (h T) (h' T) 0 1 - N' / D) + (N' - N) / D +
          (N / D - α - α * (L₃ / L)) by field_simp [hD_pos.ne']; ring]
    have ht1 := abs_add_le ((tildeCovMatrix K K' T (h T) (h' T) 0 1 - N' / D) + (N' - N) / D)
      (N / D - α - α * (L₃ / L))
    have ht2 := abs_add_le (tildeCovMatrix K K' T (h T) (h' T) 0 1 - N' / D) ((N' - N) / D)
    rw [abs_div, abs_of_pos hD_pos] at ht2
    have hstep1 : |tildeCovMatrix K K' T (h T) (h' T) 0 1 - N' / D| ≤ (38 * M_Y) / D :=
      hdiff.trans (div_le_div_of_nonneg_right (by rw [mul_div_assoc]; linarith) hD_pos.le)
    have hstep2 : |N' - N| / D ≤ M_σ / D := div_le_div_of_nonneg_right hcos_wt hD_pos.le
    rw [add_div, add_div, add_div, add_div]
    have hmain' : |N / D - α - α * (L₃ / L)| ≤ M_N / D + (α * M_D) / D + (α * (1 + M_D)) / D := by
      simpa only [add_div] using hmain_bd
    linarith
  calc |tildeCovMatrix K K' T (h T) (h' T) 0 1 - α - α * (L₃ / L)|
      ≤ (38 * M_Y + M_σ + M_N + α * M_D + α * (1 + M_D)) / D := htot
    _ ≤ (38 * M_Y + M_σ + M_N + α * M_D + α * (1 + M_D)) / ((1 / 2) * L) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lo
    _ = 2 * (38 * M_Y + M_σ + M_N + α * M_D + α * (1 + M_D)) * (1 / L) := by
        field_simp [hll.ne']

/-- Off-diagonal entry discrepancy `tildeCovMatrix 0 1 - α = O(log log log T / log log T)`. -/
theorem tildeCovMatrix_zero_one_sub_alpha_isBigO {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 1 - α) =O[atTop]
      (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
  have h1 := tildeCovMatrix_zero_one_sub_alpha_sub_ratio_isBigO hK hK' hα0 hα1 hsep
  have h2 : (fun T ↦ 1 / Real.log (Real.log T)) =O[atTop]
      (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0,
      tendsto_log_log_log_atTop.eventually_ge_atTop 1] with T hll hlll
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    exact div_le_div_of_nonneg_right hlll hll.le
  have h3 : (fun T ↦ α * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T))) =O[atTop]
      (fun T ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) :=
    (isBigO_refl _ _).const_mul_left α
  refine ((h1.trans h2).add h3).congr_left fun T ↦ by ring

/-- Eventually, `(α / 2) * (log log log T / log log T) ≤ tildeCovMatrix 0 1 - α`, showing the
exact lower order of the covariance discrepancy responsible for refuting the `O(1 / log log T)`
claim in Proposition 7. -/
theorem eventually_le_tildeCovMatrix_zero_one_sub_alpha {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ∀ᶠ T : ℝ in atTop,
      (α / 2) * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) ≤
        tildeCovMatrix K K' T (h T) (h' T) 0 1 - α := by
  obtain ⟨C, hC⟩ := (tildeCovMatrix_zero_one_sub_alpha_sub_ratio_isBigO hK hK' hα0 hα1 hsep).bound
  filter_upwards [hC, tendsto_log_log_atTop.eventually_gt_atTop 0,
    tendsto_log_log_log_atTop.eventually_ge_atTop (2 * max C 0 / α)] with T hT hll hlll
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hT
  have h1 := (abs_le.1 hT).1
  have hC_le : C ≤ (α / 2) * Real.log (Real.log (Real.log T)) := by
    have hmul := (div_le_iff₀ hα0).mp hlll
    linarith [le_max_left C 0]
  have hdiv : C * (1 / Real.log (Real.log T)) ≤
      (α / 2) * (Real.log (Real.log (Real.log T)) / Real.log (Real.log T)) := by
    rw [mul_one_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hC_le hll.le
  linarith

/-- Eventually, `tildeCovMatrix K K' T (h T) (h' T)` satisfies the uniform quadratic-form lower
bound `((1 - α) / 2) * ((ξ 0)² + (ξ 1)²) ≤ ξ ⬝ᵥ tildeCovMatrix *ᵥ ξ` for all `ξ : Fin 2 → ℝ`. -/
theorem eventually_tildeCovMatrix_quadForm_ge {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ∀ᶠ T : ℝ in atTop, ∀ ξ : Fin 2 → ℝ,
      ((1 - α) / 2) * ((ξ 0) ^ 2 + (ξ 1) ^ 2) ≤
        ξ ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)).mulVec ξ := by
  have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun u ↦ by
      rw [Real.rpow_one]
  have hrat : Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T)) / Real.log (Real.log T))
      atTop (𝓝 0) :=
    h0.comp tendsto_log_log_atTop
  have hsq : Tendsto
      (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / (Real.log (Real.log T)) ^ 2)
      atTop (𝓝 0) := by
    simpa [div_pow] using hrat.pow 2
  have h00 : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 0 - 1) atTop (𝓝 0) :=
    (tildeCovMatrix_zero_zero_sub_one_isBigO hK hK' h h').trans_tendsto hsq
  have h11 : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 1 1 - 1) atTop (𝓝 0) :=
    (tildeCovMatrix_one_one_sub_one_isBigO hK hK' h h').trans_tendsto hsq
  have h01 : Tendsto (fun T ↦ tildeCovMatrix K K' T (h T) (h' T) 0 1 - α) atTop (𝓝 0) :=
    (tildeCovMatrix_zero_one_sub_alpha_isBigO hK hK' hα0 hα1 hsep).trans_tendsto hrat
  have hε : (0 : ℝ) < (1 - α) / 6 := by linarith
  filter_upwards [h00.eventually (Metric.ball_mem_nhds 0 hε),
    h11.eventually (Metric.ball_mem_nhds 0 hε),
    h01.eventually (Metric.ball_mem_nhds 0 hε)] with T hT00 hT11 hT01 ξ
  rw [Real.dist_eq, sub_zero] at hT00 hT11 hT01
  set M := tildeCovMatrix K K' T (h T) (h' T)
  have hsymm : M 1 0 = M 0 1 := TauCeti.covMatrix_apply_comm _ 1 0
  have hquad : ξ ⬝ᵥ M.mulVec ξ =
      M 0 0 * (ξ 0) ^ 2 + M 1 1 * (ξ 1) ^ 2 + 2 * M 0 1 * ξ 0 * ξ 1 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsymm]; ring
  rw [hquad]
  have hM00 : 1 - (1 - α) / 6 ≤ M 0 0 := by linarith [(abs_le.1 hT00.le).1]
  have hM11 : 1 - (1 - α) / 6 ≤ M 1 1 := by linarith [(abs_le.1 hT11.le).1]
  have hM01_abs : |M 0 1| ≤ α + (1 - α) / 6 := by
    have htri := abs_sub_abs_le_abs_sub (M 0 1) α
    rw [abs_of_pos hα0] at htri; linarith
  have hcross : -|M 0 1| * ((ξ 0) ^ 2 + (ξ 1) ^ 2) ≤ 2 * M 0 1 * ξ 0 * ξ 1 := by
    have hab : |2 * M 0 1 * ξ 0 * ξ 1| ≤ |M 0 1| * ((ξ 0) ^ 2 + (ξ 1) ^ 2) := by
      rw [show 2 * M 0 1 * ξ 0 * ξ 1 = M 0 1 * (2 * (ξ 0 * ξ 1)) by ring, abs_mul, abs_mul,
        show |(2 : ℝ)| = 2 from abs_of_pos two_pos, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (|ξ 0| - |ξ 1|), sq_abs (ξ 0), sq_abs (ξ 1)]) (abs_nonneg _)
    linarith [neg_abs_le (2 * M 0 1 * ξ 0 * ξ 1)]
  nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

/-- Norm form of `eventually_tildeCovMatrix_quadForm_ge`: eventually for all `ξ : Fin 2 → ℝ`,
`((1 - α) / 2) * ‖ξ‖² ≤ ξ ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)) *ᵥ ξ`. -/
theorem eventually_tildeCovMatrix_quadForm_norm_ge {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ∀ᶠ T : ℝ in atTop, ∀ ξ : Fin 2 → ℝ,
      ((1 - α) / 2) * ‖ξ‖ ^ 2 ≤
        ξ ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)).mulVec ξ := by
  filter_upwards [eventually_tildeCovMatrix_quadForm_ge hK hK' hα0 hα1 hsep] with T hT ξ
  have hnorm_le : ‖ξ‖ ^ 2 ≤ (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    have hle : ‖ξ‖ ≤ Real.sqrt ((ξ 0) ^ 2 + (ξ 1) ^ 2) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i; fin_cases i <;> dsimp
      · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (ξ 1)])
      · exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (ξ 0)])
    have hsq := pow_le_pow_left₀ (norm_nonneg ξ) hle 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  calc ((1 - α) / 2) * ‖ξ‖ ^ 2
      ≤ ((1 - α) / 2) * ((ξ 0) ^ 2 + (ξ 1) ^ 2) := by gcongr
    _ ≤ ξ ⬝ᵥ (tildeCovMatrix K K' T (h T) (h' T)).mulVec ξ := hT ξ

/-- Eventually, `tildeCovMatrix K K' T (h T) (h' T)` is strictly positive definite. -/
theorem eventually_tildeCovMatrix_posDef {K K' α : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (hα0 : 0 < α) (hα1 : α < 1) {h h' : ℝ → ℝ}
    (hsep : (fun T ↦ |h T - h' T|) ~[atTop] (fun T ↦ (Real.log T) ^ (-α))) :
    ∀ᶠ T : ℝ in atTop, (tildeCovMatrix K K' T (h T) (h' T)).PosDef := by
  filter_upwards [eventually_tildeCovMatrix_quadForm_ge hK hK' hα0 hα1 hsep] with T hT
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨TauCeti.isHermitian_covMatrix _, fun ξ hξ ↦ ?_⟩
  have hsq : 0 < (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    have h1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
    exact hξ (by ext i; fin_cases i <;> assumption)
  have hpos : 0 < ((1 - α) / 2) * ((ξ 0) ^ 2 + (ξ 1) ^ 2) := mul_pos (by linarith) hsq
  simpa using hpos.trans_le (hT ξ)

end

end SelbergCLT

end Papers.arxiv_2212_01411
