module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate hyperharmonic numbers", arXiv:2205.10010, https://arxiv.org/abs/2205.10010.
   Original paper copyright (c) 2022 Taekyun Kim, Dae San Kim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10010.Hyperharmonic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classical Limits and Convergent Analytic Generating Series (Section 1)

Classical limits $\lambda \to 0$ for $e_\lambda(t)$, $\log_\lambda(1 + t)$, and $H_{n,\lambda}$,
and convergent real analytic power-series expansions on $(-1, 1)$ for $e_\lambda^x(t)$,
$\log_\lambda(1 + t)$ (via canonical `PowerSeries.compDegLog`), and the generating functions of
$H_n$, $H_{n,\lambda}$, $H_n^{(r)}$ (via canonical `Harmonic.hyperharmonic`), and
$H_{n,\lambda}^{(r)}$ from Section 1 of Taekyun Kim and Dae San Kim, *Some identities on degenerate
hyperharmonic numbers* (`arXiv:2205.10010`).

## Main declarations

- `Papers.arxiv_2205_10010.hasSum_degenerateExp_eq1`,
  `Papers.arxiv_2205_10010.tendsto_degenerateExp_zero`: convergent Taylor series `(1)` and
  classical limit $\lim_{\lambda \to 0} e_\lambda(t) = e^t$ (line 90 of `main.tex`).
- `Papers.arxiv_2205_10010.tendsto_degenerateLogOneAdd_zero`,
  `Papers.arxiv_2205_10010.tendsto_degHarmonic_zero`: classical limits
  $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$ (for $1 + t > 0$) and
  $\lim_{\lambda \to 0} H_{n,\lambda} = H_n$.
- `Papers.arxiv_2205_10010.hasSum_degenerateLogOneAdd`,
  `Papers.arxiv_2205_10010.hasSum_degenerateLogOneAdd_choose`,
  `Papers.arxiv_2205_10010.hasSum_degenerateLogOneAdd_degenerateDescFactorial`: convergent Taylor
  series of $\log_\lambda(1 + t)$ on $(-1, 1)$ (Equation `(3)`).
- `Papers.arxiv_2205_10010.hasSum_degHyperHarmonic_mul_pow`,
  `Papers.arxiv_2205_10010.hasSum_degHyperHarmonic_succ_mul_pow`,
  `Papers.arxiv_2205_10010.hasSum_degHarmonic_succ_mul_pow`,
  `Papers.arxiv_2205_10010.hasSum_hyperHarmonic_succ_mul_pow`,
  `Papers.arxiv_2205_10010.hasSum_harmonic_succ_mul_pow`: absolute summability and convergent
  real generating series on $(-1, 1)$ for Equations `(5)`, `(7)`, `(10)`, and `(12)`.

## Source correspondence

- `main.tex`, Section 1 (Equations `(1)`, `(3)`, `(5)`, `(6)`,
  `(7)`, `(10)`, `(12)`, and the $\lambda \to 0$ limits).
-/

@[expose] public section

namespace Papers.arxiv_2205_10010

open Finset PowerSeries
open scoped Topology
open PaperLib

section RealLimitsAndSeries

/-- Convergent power-series expansion of the degenerate exponential function (Equation `(1)` of
`arXiv:2205.10010`): for $|\lambda t| < 1$,
$\sum_{k=0}^{\infty} (x)_{k,\lambda} \frac{t^k}{k!} = e_\lambda^x(t)$. -/
theorem hasSum_degenerateExp_eq1 {lam x t : ℝ} (h : |lam * t| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * (t ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam x t) :=
  Real.hasSum_degenerateExp h

/-- Classical limit $\lim_{\lambda \to 0} e_\lambda(t) = e^t$ (line 90 of `main.tex`). -/
theorem tendsto_degenerateExp_zero (t : ℝ) :
    Filter.Tendsto (fun lam ↦ Real.degenerateExp lam 1 t) (𝓝 0) (𝓝 (Real.exp t)) := by
  simpa only [one_mul] using Real.tendsto_degenerateExp_zero 1 t

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$ whenever
$1 + t > 0$. -/
theorem tendsto_degenerateLogOneAdd_zero {t : ℝ} (ht : 0 < 1 + t) :
    Filter.Tendsto (fun lam ↦ degenerateLogOneAdd lam t) (𝓝 0) (𝓝 (Real.log (1 + t))) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ (1 + t) ^ lam) (Real.log (1 + t)) 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).const_rpow ht
    simpa [Real.rpow_zero] using h
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ ((1 + t) ^ lam - 1) / lam) (𝓝[≠] 0)
      (𝓝 (Real.log (1 + t))) := by
    simpa [div_eq_inv_mul, Real.rpow_zero] using hderiv.tendsto_slope_zero
  have hwithin : Filter.Tendsto (fun lam ↦ degenerateLogOneAdd lam t) (𝓝[≠] 0)
      (𝓝 (Real.log (1 + t))) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    rw [degenerateLogOneAdd_def, degenerateLog_of_ne_zero hne]
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  refine hwithin.sup ?_
  simpa [degenerateLogOneAdd_zero_left] using
    tendsto_pure_nhds (fun lam : ℝ ↦ degenerateLogOneAdd lam t) 0

/-- Convergent Taylor series
$\sum_{k=0}^{\infty} \left([X^{k+1}]\log_\lambda(1 + X)\right) t^{k + 1} = \log_\lambda(1 + t)$
on $(-1, 1)$. -/
theorem hasSum_degenerateLogOneAdd (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ coeff (k + 1) (PowerSeries.compDegLog lam) * t ^ (k + 1))
      (degenerateLogOneAdd lam t) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [degenerateLogOneAdd_zero_left]
    have hshift := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_signedStirlingFirst_div_factorial 1 ht)
    simp only [Finset.sum_range_one, Nat.signedStirlingFirst_eq_zero_of_lt zero_lt_one,
      Int.cast_zero, zero_mul, zero_div, sub_zero, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one] at hshift
    refine hshift.congr_fun fun k ↦ ?_
    rw [PowerSeries.compDegLog_zero, coeff_log]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eq_ratCast]
    rw [Nat.signedStirlingFirst_one_right, Nat.factorial_succ]
    have hpow : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by rw [add_assoc, pow_add]; norm_num
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; rw [hpow]; field_simp
  · rw [degenerateLogOneAdd_def, degenerateLog_of_ne_zero hlam]
    have hbin := ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_choose_mul_pow lam ht)).div_const lam
    simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one] at hbin
    refine hbin.congr_fun fun k ↦ ?_
    have hcoeff : lam⁻¹ * Ring.choose lam (k + 1) = coeff (k + 1) (PowerSeries.compDegLog lam) := by
      have h := congrArg (coeff (k + 1)) (C_mul_compDegLog_eq_oneAddPow_sub_one lam)
      rw [coeff_C_mul, map_sub, oneAddPow_X_eq_binomialSeries, binomialSeries_coeff,
        smul_eq_mul, mul_one, coeff_one,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero k), sub_zero] at h
      exact ((eq_inv_mul_iff_mul_eq₀ hlam).mpr h).symm
    rw [div_eq_inv_mul, ← hcoeff]; ring

/-- Convergent Taylor series of $\log_\lambda(1 + t)$ written with `Ring.choose` (Equation `(3)`
of `arXiv:2205.10010`). -/
theorem hasSum_degenerateLogOneAdd_choose (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) * Ring.choose (lam - 1) k * t ^ (k + 1))
      (degenerateLogOneAdd lam t) := by
  refine (hasSum_degenerateLogOneAdd lam ht).congr_fun fun k ↦ ?_
  rw [coeff_compDegLog_succ_eq_choose, eq_ratCast]
  push_cast; rfl

/-- Convergent Taylor series of $\log_\lambda(1 + t)$ in terms of degenerate falling factorials
(Equation `(3)` of `arXiv:2205.10010`): for nonzero $\lambda \in \mathbb{R}$ and $|t| < 1$,
$\sum_{k=0}^\infty \frac{\lambda^k (1)_{k+1, 1/\lambda}}{(k + 1)!} t^{k+1} =
\log_\lambda(1 + t)$. -/
theorem hasSum_degenerateLogOneAdd_degenerateDescFactorial {lam : ℝ} (hlam : lam ≠ 0)
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦
        lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
          ((k + 1).factorial : ℝ) * t ^ (k + 1))
      (degenerateLogOneAdd lam t) := by
  refine (hasSum_degenerateLogOneAdd lam ht).congr_fun fun k ↦ ?_
  rw [coeff_compDegLog_eq_degenerateDescFactorial hlam k]

private lemma continuous_degHarmonic (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degHarmonic lam n) := by
  induction n with
  | zero =>
    simp only [degHarmonic_zero_right]
    exact continuous_const
  | succ m ih =>
    simp_rw [degHarmonic_succ, coeff_compDegLog_succ_eq_descPochhammer]
    refine ih.add (continuous_const.mul (continuous_const.mul ?_))
    clear ih
    induction m with
    | zero =>
      simp only [descPochhammer_zero, Polynomial.eval_one]
      exact continuous_const
    | succ k ihk =>
      simp only [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast]
      exact ihk.mul ((continuous_id.sub continuous_const).sub continuous_const)

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda} = H_n$ in $\mathbb{R}$. -/
theorem tendsto_degHarmonic_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degHarmonic lam n) (𝓝 0) (𝓝 (harmonic n : ℝ)) := by
  have ht := (continuous_degHarmonic n).tendsto 0
  rwa [degHarmonic_zero_left, eq_ratCast] at ht

private lemma norm_degHyperHarmonic_zero_le (lam : ℝ) {N : ℕ} (hN : |lam| + 1 < (N : ℝ))
    (k : ℕ) :
    ‖degHyperHarmonic lam (k + (N + 1)) 0‖ ≤
      ‖degHyperHarmonic lam (N + 1) 0‖ * ((k + N + 1 : ℕ) : ℝ) ^ N := by
  induction k with
  | zero =>
    simp only [zero_add]
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ N := one_le_pow₀ (by
      exact_mod_cast Nat.succ_pos N)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  | succ k ih =>
    rw [show k + 1 + (N + 1) = (k + N + 1) + 1 by omega,
      show k + 1 + N + 1 = (k + N + 1) + 1 by omega]
    have ih' : ‖degHyperHarmonic lam (k + N + 1) 0‖ ≤
        ‖degHyperHarmonic lam (N + 1) 0‖ * ((k + N + 1 : ℕ) : ℝ) ^ N := by
      simpa only [show k + (N + 1) = k + N + 1 by omega] using ih
    have hstep : degHyperHarmonic lam ((k + N + 1) + 1) 0 =
        degHyperHarmonic lam (k + N + 1) 0 *
          (((((k + N : ℕ) : ℝ) + 1) - lam) / (((k + N + 1 : ℕ) : ℝ) + 1)) := by
      rw [degHyperHarmonic_succ_zero, degHyperHarmonic_succ_zero,
        coeff_compDegLog_succ_eq_descPochhammer, coeff_compDegLog_succ_eq_descPochhammer,
        eq_ratCast, eq_ratCast,
        descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, pow_succ,
        Nat.factorial_succ (k + N + 1)]
      have h1 : (((k + N + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hf1 : ((k + N + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [h1, hf1]
      ring
    rw [hstep, norm_mul]
    have hrat_le :
        ‖((((k + N : ℕ) : ℝ) + 1) - lam) / (((k + N + 1 : ℕ) : ℝ) + 1)‖ ≤
          (((k + N + 1 + 1 : ℕ) : ℝ) / ((k + N + 1 : ℕ) : ℝ)) ^ N := by
      rcases Nat.eq_zero_or_pos N with rfl | _
      · simp only [Nat.cast_zero] at hN; linarith [abs_nonneg lam]
      · rw [Real.norm_eq_abs, abs_div]
        have hden_pos : (0 : ℝ) < (((k + N + 1 : ℕ) : ℝ) + 1) := by positivity
        have hkN_pos : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
        rw [abs_of_pos hden_pos]
        have hlam_abs : -((N : ℝ) - 1) ≤ lam ∧ lam ≤ (N : ℝ) - 1 :=
          abs_le.mp (by linarith)
        have hnum_nonneg : 0 ≤ (((k + N : ℕ) : ℝ) + 1) - lam := by
          push_cast; linarith
        rw [abs_of_nonneg hnum_nonneg]
        have hlin : ((((k + N : ℕ) : ℝ) + 1) - lam) / (((k + N + 1 : ℕ) : ℝ) + 1) ≤
            1 + (N : ℝ) / ((k + N + 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hden_pos]
          have hmul : (1 + (N : ℝ) / ((k + N + 1 : ℕ) : ℝ)) * (((k + N + 1 : ℕ) : ℝ) + 1) =
              ((k + N + 1 : ℕ) : ℝ) + 1 + (N : ℝ) +
                (N : ℝ) / ((k + N + 1 : ℕ) : ℝ) := by
            field_simp [hkN_pos.ne']; ring
          rw [hmul]
          have hdiv_nn : 0 ≤ (N : ℝ) / ((k + N + 1 : ℕ) : ℝ) := by positivity
          push_cast at *
          linarith
        have hbern : 1 + (N : ℝ) * (((k + N + 1 : ℕ) : ℝ))⁻¹ ≤
            (1 + (((k + N + 1 : ℕ) : ℝ))⁻¹) ^ N := by
          simpa only [nsmul_eq_mul] using
            one_add_mul_le_pow (a := (((k + N + 1 : ℕ) : ℝ))⁻¹)
              (by linarith [inv_nonneg.mpr hkN_pos.le]) N
        have hbase_eq : 1 + (((k + N + 1 : ℕ) : ℝ))⁻¹ =
            ((k + N + 1 + 1 : ℕ) : ℝ) / ((k + N + 1 : ℕ) : ℝ) := by
          field_simp [hkN_pos.ne']; push_cast; ring
        rw [div_eq_mul_inv] at hlin
        exact hlin.trans (hbase_eq ▸ hbern)
    calc
      ‖degHyperHarmonic lam (k + N + 1) 0‖ *
          ‖((((k + N : ℕ) : ℝ) + 1) - lam) / (((k + N + 1 : ℕ) : ℝ) + 1)‖
          ≤ (‖degHyperHarmonic lam (N + 1) 0‖ * ((k + N + 1 : ℕ) : ℝ) ^ N) *
              (((k + N + 1 + 1 : ℕ) : ℝ) / ((k + N + 1 : ℕ) : ℝ)) ^ N :=
        mul_le_mul ih' hrat_le (norm_nonneg _) (by positivity)
      _ = ‖degHyperHarmonic lam (N + 1) 0‖ * (((k + N + 1 + 1 : ℕ) : ℝ) ^ N) := by
        rw [div_pow, mul_assoc]
        congr 1
        have hkN_ne : (((k + N + 1 : ℕ) : ℝ) ^ N) ≠ 0 := pow_ne_zero _ (by positivity)
        exact mul_div_cancel₀ _ hkN_ne

/-- Absolute summability and convergent real generating series for degenerate hyperharmonic numbers
(Equation `(12)` of `arXiv:2205.10010`): for all $\lambda \in \mathbb{R}$, $r \in \mathbb{N}$, and
$|t| < 1$,
$\sum_{n=0}^{\infty} H_{n,\lambda}^{(r)} t^n = -\frac{\log_\lambda(1 - t)}{(1 - t)^r}$. -/
theorem hasSum_degHyperHarmonic_mul_pow (lam : ℝ) (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    Summable (fun n : ℕ ↦ ‖degHyperHarmonic lam n r * t ^ n‖) ∧
      HasSum (fun n : ℕ ↦ degHyperHarmonic lam n r * t ^ n)
        (-degenerateLog lam (1 - t) / (1 - t) ^ r) := by
  induction r with
  | zero =>
    have hneg : |-t| < 1 := by simpa only [abs_neg] using ht
    have hbase := (hasSum_degenerateLogOneAdd lam hneg).neg
    rw [degenerateLogOneAdd_def, show 1 + -t = 1 - t by ring] at hbase
    have hhas : HasSum (fun n : ℕ ↦ degHyperHarmonic lam n 0 * t ^ n)
        (-degenerateLog lam (1 - t)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, degHyperHarmonic_zero_left, zero_mul, sub_zero]
      refine hbase.congr_fun fun k ↦ ?_
      rw [degHyperHarmonic_succ_zero, neg_pow, pow_succ]
      ring
    have hnorm : Summable (fun n : ℕ ↦ ‖degHyperHarmonic lam n 0 * t ^ n‖) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (|lam| + 1)
      rw [← summable_nat_add_iff (N + 1)]
      have ht_norm : ‖t‖ < 1 := by simpa only [Real.norm_eq_abs] using ht
      have hgeom : Summable (fun k : ℕ ↦
          ‖degHyperHarmonic lam (N + 1) 0‖ * ((k + N + 1 : ℕ) ^ N * |t| ^ (k + N + 1))) := by
        have hp := (summable_nat_add_iff (N + 1)).mpr
          (summable_norm_pow_mul_geometric_of_norm_lt_one N ht_norm)
        refine (hp.mul_left ‖degHyperHarmonic lam (N + 1) 0‖).congr fun k ↦ ?_
        simp only [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
        push_cast; ring
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hgeom
      rw [norm_mul, norm_pow, Real.norm_eq_abs t, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (norm_degHyperHarmonic_zero_le lam hN k)
        (pow_nonneg (abs_nonneg t) _)
    simpa only [pow_zero, div_one] using And.intro hnorm hhas
  | succ r ih =>
    rcases ih with ⟨hnorm_r, hhas_r⟩
    have ht_norm : ‖t‖ < 1 := by simpa only [Real.norm_eq_abs] using ht
    have hgeom_norm : Summable (fun n : ℕ ↦ ‖t ^ n‖) :=
      summable_norm_geometric_of_norm_lt_one ht_norm
    have hgeom_has : HasSum (fun n : ℕ ↦ t ^ n) (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
    have hcauchy_norm := summable_norm_sum_mul_range_of_summable_norm hnorm_r hgeom_norm
    have hcauchy_has := hasSum_sum_range_mul_of_summable_norm hnorm_r hgeom_norm
    rw [hhas_r.tsum_eq, hgeom_has.tsum_eq] at hcauchy_has
    have hterm : ∀ n : ℕ,
        (∑ k ∈ Finset.range (n + 1), degHyperHarmonic lam k r * t ^ k * t ^ (n - k)) =
          degHyperHarmonic lam n (r + 1) * t ^ n := fun n ↦ by
      have h1 : (∑ k ∈ Finset.range (n + 1), degHyperHarmonic lam k r * t ^ k * t ^ (n - k)) =
          (∑ k ∈ Finset.range (n + 1), degHyperHarmonic lam k r) * t ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [mul_assoc, ← pow_add, show k + (n - k) = n by omega]
      rw [h1]
      congr 1
      clear h1
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, degHyperHarmonic_succ_succ]
    refine ⟨hcauchy_norm.congr fun n ↦ by rw [hterm n], ?_⟩
    have hval : (-degenerateLog lam (1 - t) / (1 - t) ^ r) * (1 - t)⁻¹ =
        -degenerateLog lam (1 - t) / (1 - t) ^ (r + 1) := by
      rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [hval] at hcauchy_has
    exact hcauchy_has.congr_fun fun n ↦ (hterm n).symm

/-- Shifted convergent generating series for degenerate hyperharmonic numbers (Equation `(12)` of
`arXiv:2205.10010`): $\sum_{n=0}^{\infty} H_{n+1,\lambda}^{(r)} t^{n+1} =
-\frac{\log_\lambda(1 - t)}{(1 - t)^r}$ for $|t| < 1$. -/
theorem hasSum_degHyperHarmonic_succ_mul_pow (lam : ℝ) (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degHyperHarmonic lam (n + 1) r * t ^ (n + 1))
      (-degenerateLog lam (1 - t) / (1 - t) ^ r) := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_degHyperHarmonic_mul_pow lam r ht).2
  simpa only [Finset.sum_range_one, degHyperHarmonic_zero_left, zero_mul, sub_zero] using h

/-- Convergent generating series for degenerate harmonic numbers (Equation `(7)` of
`arXiv:2205.10010`): $\sum_{n=0}^{\infty} H_{n+1,\lambda} t^{n+1} =
-\frac{\log_\lambda(1 - t)}{1 - t}$ for $|t| < 1$. -/
theorem hasSum_degHarmonic_succ_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degHarmonic lam (n + 1) * t ^ (n + 1))
      (-degenerateLog lam (1 - t) / (1 - t)) := by
  simpa only [degHyperHarmonic_one_right, pow_one] using
    hasSum_degHyperHarmonic_succ_mul_pow lam 1 ht

/-- Convergent generating series for Conway--Guy hyperharmonic numbers (Equation `(10)` of
`arXiv:2205.10010`): $\sum_{n=0}^{\infty} H_{n+1}^{(r)} t^{n+1} = -\frac{\log(1 - t)}{(1 - t)^r}$
for $|t| < 1$. -/
theorem hasSum_hyperHarmonic_succ_mul_pow (r : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (Harmonic.hyperharmonic r (n + 1) : ℝ) * t ^ (n + 1))
      (-Real.log (1 - t) / (1 - t) ^ r) := by
  have h := hasSum_degHyperHarmonic_succ_mul_pow (0 : ℝ) r ht
  rw [degenerateLog_zero_left] at h
  refine h.congr_fun fun n ↦ ?_
  rw [degHyperHarmonic_zero_left_eq_hyperHarmonic, eq_ratCast]

/-- Convergent generating series for classical harmonic numbers (Equation `(5)` of
`arXiv:2205.10010`): $\sum_{n=0}^{\infty} H_{n+1} t^{n+1} = -\frac{\log(1 - t)}{1 - t}$ for
$|t| < 1$. -/
theorem hasSum_harmonic_succ_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * t ^ (n + 1))
      (-Real.log (1 - t) / (1 - t)) := by
  simpa only [Harmonic.hyperharmonic_one_left, pow_one] using
    hasSum_hyperHarmonic_succ_mul_pow 1 ht

end RealLimitsAndSeries

end Papers.arxiv_2205_10010
