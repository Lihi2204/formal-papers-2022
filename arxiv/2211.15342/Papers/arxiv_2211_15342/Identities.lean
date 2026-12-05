module

/- Source paper attribution (adapted work):
Title: Normal-sized hypercuboids in a given hypercube
Authors: Takashi Hirotsu
Source: arXiv:2211.15342 (v1), https://arxiv.org/abs/2211.15342
Copyright: Copyright (c) 2022 Takashi Hirotsu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Algebraic, Integral, and Binomial Asymptotic Identities for Normal-Sized Hypercuboids

This module formalizes the finite power-sum identities, power-sum leading-term limits, Euler Beta
integral evaluations, alternating harmonic-binomial sum identity, and central binomial $n$-th root
asymptotics from Takashi Hirotsu, *Normal-sized hypercuboids in a given hypercube*
(`arXiv:2211.15342v1`).

## Main declarations

* Finite grid-counting sums on `Finset.Icc 1 m`:
  `Papers.arxiv_2211_15342.sum_Icc_one_nat_eq`,
  `Papers.arxiv_2211_15342.sum_Icc_sub_one_nat_eq`,
  `Papers.arxiv_2211_15342.sum_Icc_sub_mul_nat_eq`,
  `Papers.arxiv_2211_15342.sum_Icc_sub_pow_eq_sum_Icc_pow`, and
  `Papers.arxiv_2211_15342.sum_Icc_sub_pow_mul_pow_eq`.
* Power-sum asymptotic limits:
  `Papers.arxiv_2211_15342.tendsto_sum_Icc_pow_div_pow_succ`,
  `Papers.arxiv_2211_15342.tendsto_add_one_pow_mul_sum_Icc_pow_div`, and
  `Papers.arxiv_2211_15342.tendsto_pow_mul_sum_Icc_pow_div`.
* Alternating binomial sum and Euler Beta integral evaluations:
  `Papers.arxiv_2211_15342.integral_neg_one_to_zero_pow_mul_one_add_pow`,
  `Papers.arxiv_2211_15342.integral_zero_to_one_pow_mul_one_sub_pow`,
  `Papers.arxiv_2211_15342.integral_zero_to_one_pow_mul_one_sub_pow_eq_choose`, and
  `Papers.arxiv_2211_15342.sum_alt_div_add_mul_choose`.
* Central binomial bounds and $n$-th root limits:
  `Papers.arxiv_2211_15342.four_pow_div_two_mul_add_one_le_centralBinom`,
  `Papers.arxiv_2211_15342.centralBinom_le_four_pow`,
  `Papers.arxiv_2211_15342.choose_two_mul_add_one_eq`,
  `Papers.arxiv_2211_15342.tendsto_linear_rpow_inv_atTop`,
  `Papers.arxiv_2211_15342.tendsto_choose_two_mul_self_rpow_inv`,
  `Papers.arxiv_2211_15342.tendsto_oddCentralBinom_rpow_inv`, and
  `Papers.arxiv_2211_15342.tendsto_centralBinom_and_oddCentralBinom_rpow_inv`.

## Source correspondence

* `main.tex`:
  - Proof of  (lines 58–61):
    `Papers.arxiv_2211_15342.sum_Icc_one_nat_eq`,
    `Papers.arxiv_2211_15342.sum_Icc_sub_one_nat_eq`,
    `Papers.arxiv_2211_15342.sum_Icc_sub_mul_nat_eq`.
  - Proof of  (lines 71–76):
    `Papers.arxiv_2211_15342.sum_Icc_sub_pow_eq_sum_Icc_pow`,
    `Papers.arxiv_2211_15342.sum_Icc_sub_pow_mul_pow_eq`,
    `Papers.arxiv_2211_15342.tendsto_sum_Icc_pow_div_pow_succ`,
    `Papers.arxiv_2211_15342.tendsto_add_one_pow_mul_sum_Icc_pow_div`,
    `Papers.arxiv_2211_15342.tendsto_pow_mul_sum_Icc_pow_div`.
  -  and its proof (lines 78–96):
    `Papers.arxiv_2211_15342.integral_neg_one_to_zero_pow_mul_one_add_pow`,
    `Papers.arxiv_2211_15342.integral_zero_to_one_pow_mul_one_sub_pow`,
    `Papers.arxiv_2211_15342.integral_zero_to_one_pow_mul_one_sub_pow_eq_choose`,
    `Papers.arxiv_2211_15342.sum_alt_div_add_mul_choose`.
  -  and its proof (lines 105–119):
    `Papers.arxiv_2211_15342.four_pow_div_two_mul_add_one_le_centralBinom`,
    `Papers.arxiv_2211_15342.centralBinom_le_four_pow`,
    `Papers.arxiv_2211_15342.choose_two_mul_add_one_eq`,
    `Papers.arxiv_2211_15342.tendsto_linear_rpow_inv_atTop`,
    `Papers.arxiv_2211_15342.tendsto_choose_two_mul_self_rpow_inv`,
    `Papers.arxiv_2211_15342.tendsto_oddCentralBinom_rpow_inv`,
    `Papers.arxiv_2211_15342.tendsto_centralBinom_and_oddCentralBinom_rpow_inv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_15342

open Filter
open scoped Nat Topology

/-! ### Finite power and convolution sums on `{1, ..., m}` -/

private lemma sum_Icc_reflect_nat (m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 m, f (m + 1 - j)) = ∑ i ∈ Finset.Icc 1 m, f i := by
  refine Finset.sum_nbij' (fun j ↦ m + 1 - j) (fun i ↦ m + 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi ⊢
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    omega
  · intro _ _
    rfl

private lemma sum_Icc_sq_nat_eq (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ 2) =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

/-- The sum of the first `m` positive integers in `ℝ` equals `m * (m + 1) / 2`. -/
theorem sum_Icc_one_nat_eq (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, (i : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    push_cast
    ring

/-- Reversing the index `j ↦ m + 1 - j` on `{1, ..., m}` gives
`∑_{j=1}^m (m + 1 - j) = m * (m + 1) / 2`. -/
theorem sum_Icc_sub_one_nat_eq (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  rw [sum_Icc_reflect_nat m (fun i ↦ (i : ℝ)), sum_Icc_one_nat_eq]

/-- Discrete convolution identity `∑_{i=1}^m (m + 1 - i) * i = m * (m + 1) * (m + 2) / 6` for
all `m : ℕ`. -/
theorem sum_Icc_sub_mul_nat_eq (m : ℕ) :
    (∑ i ∈ Finset.Icc 1 m, ((m + 1 - i : ℕ) : ℝ) * (i : ℝ)) =
      (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6 := by
  have hcongr :
      (∑ i ∈ Finset.Icc 1 m, ((m + 1 - i : ℕ) : ℝ) * (i : ℝ)) =
        ∑ i ∈ Finset.Icc 1 m, (((m : ℝ) + 1) * (i : ℝ) - (i : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ m + 1 := (Finset.mem_Icc.mp hi).2.trans (Nat.le_succ m)
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_one_nat_eq, sum_Icc_sq_nat_eq]
  ring

/-- Index reflection identity `∑_{j=1}^m (m + 1 - j)^n = ∑_{i=1}^m i^n` for all `m, n : ℕ`. -/
theorem sum_Icc_sub_pow_eq_sum_Icc_pow (m n : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n) = ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ n :=
  sum_Icc_reflect_nat m (fun i ↦ (i : ℝ) ^ n)

/-- Binomial expansion of the weighted hypercube-volume numerator sum:
`∑_{j=1}^m (m + 1 - j)^n * j^n` equals
`∑_{i=0}^n (-1)^i * n.choose i * (m + 1)^(n - i) * ∑_{j=1}^m j^(n + i)`. -/
theorem sum_Icc_sub_pow_mul_pow_eq (m n : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, ((m + 1 - j : ℕ) : ℝ) ^ n * (j : ℝ) ^ n) =
      ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((m : ℝ) + 1) ^ (n - i) *
          ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (n + i) := by
  have hterm :
      ∀ j ∈ Finset.Icc 1 m,
        ((m + 1 - j : ℕ) : ℝ) ^ n * (j : ℝ) ^ n =
          ∑ i ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((m : ℝ) + 1) ^ (n - i) * (j : ℝ) ^ (n + i) := by
    intro j hj
    have hle : j ≤ m + 1 := (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ m)
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one,
      show (m : ℝ) + 1 - (j : ℝ) = -(j : ℝ) + ((m : ℝ) + 1) by ring,
      add_pow (-(j : ℝ)) ((m : ℝ) + 1) n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_eq_neg_one_mul (j : ℝ), mul_pow,
      show (-1 : ℝ) ^ i * (j : ℝ) ^ i * ((m : ℝ) + 1) ^ (n - i) * (n.choose i : ℝ) * (j : ℝ) ^ n =
        (-1 : ℝ) ^ i * (n.choose i : ℝ) * ((m : ℝ) + 1) ^ (n - i) * ((j : ℝ) ^ n * (j : ℝ) ^ i)
        by ring,
      ← pow_add]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm

/-! ### Power-sum asymptotic limits -/

private lemma tendsto_add_one_div_self_pow (d : ℕ) :
    Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / (m : ℝ)) ^ d) atTop (𝓝 1) := by
  have hbase : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [add_zero] at hbase
  have hpow : Tendsto (fun m : ℕ ↦ ((1 : ℝ) + (m : ℝ)⁻¹) ^ d) atTop (𝓝 1) := by
    simpa only [one_pow] using hbase.pow d
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  field_simp [hm_ne]

/-- For every `k : ℕ`, `(∑_{j=1}^m j^k) / m^(k + 1)` converges to `1 / (k + 1)` as `m → ∞`. -/
theorem tendsto_sum_Icc_pow_div_pow_succ (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ k) / (m : ℝ) ^ (k + 1))
      atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
  let a : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ k
  let b : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (k + 1)
  have hb_mono : StrictMono b :=
    strictMono_nat_of_lt_succ fun m ↦ by
      dsimp only [b]
      exact pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self m) (Nat.cast_nonneg m)
        (Nat.succ_ne_zero k)
  have hb_top : Tendsto b atTop atTop :=
    (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) / (m : ℝ)) ^ k) atTop (𝓝 1) :=
    tendsto_add_one_div_self_pow k
  have hlow :
      Tendsto
        (fun m : ℕ ↦ ∑ i ∈ Finset.range k, ((k + 1).choose i : ℝ) * ((m : ℝ) ^ (k - i))⁻¹)
        atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.range k) fun i hi ↦
      ((tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))).comp
          tendsto_natCast_atTop_atTop)).const_mul (((k + 1).choose i : ℝ)))
    simpa only [Function.comp_def, mul_zero, Finset.sum_const_zero] using hs
  have hden :
      Tendsto (fun m : ℕ ↦ (b (m + 1) - b m) / (m : ℝ) ^ k) atTop (𝓝 ((k : ℝ) + 1)) := by
    have hsum :
        Tendsto
          (fun m : ℕ ↦
            ((k : ℝ) + 1) + ∑ i ∈ Finset.range k, ((k + 1).choose i : ℝ) * ((m : ℝ) ^ (k - i))⁻¹)
          atTop (𝓝 (((k : ℝ) + 1) + 0)) :=
      tendsto_const_nhds.add hlow
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiff :
        b (m + 1) - b m =
          ((k : ℝ) + 1) * (m : ℝ) ^ k +
            ∑ i ∈ Finset.range k, ((k + 1).choose i : ℝ) * (m : ℝ) ^ i := by
      dsimp only [b]
      rw [Nat.cast_add, Nat.cast_one, add_pow (m : ℝ) 1 (k + 1), Finset.sum_range_succ,
        Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        show k + 1 - k = 1 by omega, pow_one, Nat.choose_succ_self_right, Nat.cast_add]
      have hcongr :
          ∑ x ∈ Finset.range k, (m : ℝ) ^ x * (1 : ℝ) ^ (k + 1 - x) * ((k + 1).choose x : ℝ) =
            ∑ i ∈ Finset.range k, ((k + 1).choose i : ℝ) * (m : ℝ) ^ i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [one_pow]; ring
      rw [hcongr]
      ring
    rw [hdiff, add_div, mul_div_cancel_right₀ _ (pow_ne_zero k hm_ne), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := (Finset.mem_range.mp hi).le
    have hpow : (m : ℝ) ^ k = (m : ℝ) ^ i * (m : ℝ) ^ (k - i) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    rw [hpow, mul_div_assoc]
    congr 1
    rw [div_mul_eq_div_div, div_self (pow_ne_zero i hm_ne), one_div]
  have hquot :
      Tendsto (fun m : ℕ ↦ (b (m + 1) - b m)⁻¹ • (a (m + 1) - a m))
        atTop (𝓝 (1 / ((k : ℝ) + 1))) := by
    have hdiv := hnum.div hden (by positivity : ((k : ℝ) + 1) ≠ 0)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha_step : a (m + 1) - a m = ((m : ℝ) + 1) ^ k := by
      dsimp only [a]
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left]
    dsimp only [Pi.div_apply]
    rw [smul_eq_mul, ha_step, div_pow, div_div_div_cancel_right₀ (pow_ne_zero k hm_ne),
      inv_mul_eq_div]
  exact (Filter.tendsto_stolz_cesaro_atTop hb_mono hb_top hquot).congr fun m ↦ by
    dsimp only [a, b]
    rw [smul_eq_mul, inv_mul_eq_div]

/-- For `i ≤ n`, `((m + 1)^(n - i) * ∑_{j=1}^m j^(n + i)) / m^(2 * n + 1)` converges to
`1 / (n + 1 + i)` as `m → ∞`. -/
theorem tendsto_add_one_pow_mul_sum_Icc_pow_div (n i : ℕ) (hi : i ≤ n) :
    Tendsto
      (fun m : ℕ ↦
        (((m : ℝ) + 1) ^ (n - i) * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (n + i)) /
          (m : ℝ) ^ (2 * n + 1))
      atTop (𝓝 (1 / ((n : ℝ) + 1 + (i : ℝ)))) := by
  have hprod := (tendsto_add_one_div_self_pow (n - i)).mul
    (tendsto_sum_Icc_pow_div_pow_succ (n + i))
  have hlim : (1 : ℝ) * (1 / (((n + i : ℕ) : ℝ) + 1)) = 1 / ((n : ℝ) + 1 + (i : ℝ)) := by
    push_cast
    ring
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m _
  have hexp : 2 * n + 1 = (n - i) + (n + i + 1) := by
    calc 2 * n + 1
        = (n - i + i) + n + 1 := by rw [Nat.sub_add_cancel hi]; ring
      _ = (n - i) + (n + i + 1) := by ring
  symm
  rw [hexp, pow_add, div_pow, div_mul_div_comm]

/-- For every `n : ℕ`, `(m^n * ∑_{i=1}^m i^n) / m^(2 * n + 1)` converges to `1 / (n + 1)` as
`m → ∞`. -/
theorem tendsto_pow_mul_sum_Icc_pow_div (n : ℕ) :
    Tendsto
      (fun m : ℕ ↦ ((m : ℝ) ^ n * ∑ i ∈ Finset.Icc 1 m, (i : ℝ) ^ n) / (m : ℝ) ^ (2 * n + 1))
      atTop (𝓝 (1 / ((n : ℝ) + 1))) := by
  refine (tendsto_sum_Icc_pow_div_pow_succ n).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  symm
  rw [show 2 * n + 1 = n + (n + 1) by ring, pow_add, mul_div_mul_left _ _ hm_ne]

/-! ### Euler Beta integrals and the alternating harmonic-binomial identity -/

/-- Termwise binomial integration on `[-1, 0]`:
`∫_{-1}^0 x^n * (1 + x)^n dx = (-1)^n * ∑_{i=0}^n (-1)^i / (n + 1 + i) * n.choose i`. -/
theorem integral_neg_one_to_zero_pow_mul_one_add_pow (n : ℕ) :
    ∫ x in (-1 : ℝ)..0, x ^ n * (1 + x) ^ n =
      (-1 : ℝ) ^ n * ∑ i ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ i / ((n : ℝ) + 1 + (i : ℝ)) * (n.choose i : ℝ) := by
  have hexpand :
      (fun x : ℝ ↦ x ^ n * (1 + x) ^ n) =
        fun x : ℝ ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * x ^ (n + i) := by
    ext x
    rw [add_comm (1 : ℝ) x, add_pow x 1 n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one,
      show x ^ n * (x ^ i * (n.choose i : ℝ)) = (n.choose i : ℝ) * (x ^ n * x ^ i) by ring,
      ← pow_add]
  rw [hexpand, intervalIntegral.integral_finsetSum fun i _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have hzero : (0 : ℝ) ^ (n + i + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
  have hpow : -(-1 : ℝ) ^ (n + i + 1) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ i := by
    rw [pow_add (-1 : ℝ) (n + i) 1, pow_add (-1 : ℝ) n i, pow_one]
    ring
  rw [hzero, zero_sub, hpow]
  push_cast
  ring

/-- Euler Beta integral evaluation on `[0, 1]`:
`∫_0^1 t^n * (1 - t)^n dt = n! * n! / (2 * n + 1)!` for every `n : ℕ`. -/
theorem integral_zero_to_one_pow_mul_one_sub_pow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n =
      (n ! : ℝ) * (n ! : ℝ) / ((2 * n + 1)! : ℝ) := by
  have hre : 0 < ((n : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hbg := Complex.Gamma_mul_Gamma_eq_betaIntegral hre hre
  have hsum : (n : ℂ) + 1 + ((n : ℂ) + 1) = ((2 * n + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [hsum, Complex.Gamma_nat_eq_factorial n, Complex.Gamma_nat_eq_factorial (2 * n + 1)] at hbg
  have hbeta :
      Complex.betaIntegral ((n : ℂ) + 1) ((n : ℂ) + 1) =
        Complex.ofReal (∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n) := by
    rw [Complex.betaIntegral, add_sub_cancel_right]
    have hcongr :
        (∫ t : ℝ in (0 : ℝ)..1, (t : ℂ) ^ (n : ℂ) * (1 - (t : ℂ)) ^ (n : ℂ)) =
          ∫ t : ℝ in (0 : ℝ)..1, Complex.ofReal (t ^ n * (1 - t) ^ n) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Complex.cpow_natCast, Complex.cpow_natCast]
      norm_cast
    rw [hcongr, intervalIntegral.integral_ofReal]
  rw [hbeta] at hbg
  have hreal :
      (n ! : ℝ) * (n ! : ℝ) = ((2 * n + 1)! : ℝ) * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n := by
    simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero] using congr_arg Complex.re hbg
  have hfac_ne : ((2 * n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hfac_ne, mul_comm]
  exact hreal.symm

/-- Binomial form of the symmetric Euler Beta integral on `[0, 1]`:
`∫_0^1 t^n * (1 - t)^n dt = 1 / ((n + 1) * (2 * n + 1).choose n)`. -/
theorem integral_zero_to_one_pow_mul_one_sub_pow_eq_choose (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n =
      1 / (((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ)) := by
  rw [integral_zero_to_one_pow_mul_one_sub_pow]
  have hchoose_nat : (2 * n + 1).choose n * n ! * (n + 1)! = (2 * n + 1)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n + 1)
    rwa [show 2 * n + 1 - n = n + 1 by omega] at h
  have hchoose :
      ((2 * n + 1)! : ℝ) =
        ((2 * n + 1).choose n : ℝ) * (n ! : ℝ) * (((n : ℝ) + 1) * (n ! : ℝ)) := by
    rw [← hchoose_nat, Nat.factorial_succ]
    push_cast
    ring
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hcb_ne : ((2 * n + 1).choose n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hchoose]
  field_simp [hfac_ne, hcb_ne, hn1_ne]

/-- Alternating harmonic-binomial sum identity: for every `n : ℕ`,
`∑_{i=0}^n (-1)^i / (n + 1 + i) * n.choose i = 1 / ((n + 1) * (2 * n + 1).choose n)`. -/
theorem sum_alt_div_add_mul_choose (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i / ((n : ℝ) + 1 + (i : ℝ)) * (n.choose i : ℝ) =
      1 / (((n : ℝ) + 1) * ((2 * n + 1).choose n : ℝ)) := by
  have hchg :
      ∫ x in (-1 : ℝ)..0, x ^ n * (1 + x) ^ n =
        (-1 : ℝ) ^ n * ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ u ^ n * (1 + u) ^ n)
    simp only [neg_zero] at hneg
    rw [← hneg, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [neg_eq_neg_one_mul t, mul_pow]
    ring
  rw [integral_neg_one_to_zero_pow_mul_one_add_pow,
    integral_zero_to_one_pow_mul_one_sub_pow_eq_choose] at hchg
  exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) hchg

/-! ### Central binomial bounds and $n$-th root asymptotics -/

/-- Lower bound `4^n / (2 * n + 1) ≤ (2 * n).choose n` in `ℝ` for every `n : ℕ`. -/
theorem four_pow_div_two_mul_add_one_le_centralBinom (n : ℕ) :
    (4 : ℝ) ^ n / (2 * (n : ℝ) + 1) ≤ ((2 * n).choose n : ℝ) := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) + 1), mul_comm]
  exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

/-- Upper bound `(2 * n).choose n ≤ 4^n` in `ℝ` for every `n : ℕ`. -/
theorem centralBinom_le_four_pow (n : ℕ) : ((2 * n).choose n : ℝ) ≤ (4 : ℝ) ^ n := by
  exact_mod_cast Nat.centralBinom_le_four_pow n

/-- Recurrence relating odd-central and central binomial coefficients:
`(2 * n + 1).choose n = (2 * n + 1) / (n + 1) * (2 * n).choose n`. -/
theorem choose_two_mul_add_one_eq (n : ℕ) :
    ((2 * n + 1).choose n : ℝ) = (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) * ((2 * n).choose n : ℝ) := by
  have hnat := Nat.choose_mul_succ_eq (2 * n) n
  rw [show 2 * n + 1 - n = n + 1 by omega] at hnat
  have hreal :
      ((2 * n + 1).choose n : ℝ) * ((n : ℝ) + 1) =
        ((2 * n).choose n : ℝ) * (2 * (n : ℝ) + 1) := by
    exact_mod_cast hnat.symm
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hn1]
  linarith

/-- For `a > 0` and `b > 0`, `(a * x + b)^(1 / x)` converges to `1` as `x → +∞`. -/
theorem tendsto_linear_rpow_inv_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ (a * x + b) ^ (1 / x)) atTop (𝓝 1) := by
  have haff : Tendsto (fun x : ℝ ↦ a * x + b) atTop atTop :=
    (tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (a * x + b) / x) atTop (𝓝 0) := by
    have hbase :=
      (Real.tendsto_pow_log_div_mul_add_atTop (1 / a) (-b / a) 1
        (one_div_ne_zero ha.ne')).comp haff
    refine hbase.congr fun x ↦ ?_
    simp only [Function.comp_apply, pow_one]
    congr 1
    field_simp [ha.ne']
    ring
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log (a * x + b) / x)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_def_of_pos (add_pos (mul_pos ha hx) hb), mul_one_div]

/-- The `n`-th root of the central binomial coefficient `(2 * n).choose n` converges to `4` as
`n → ∞`. -/
theorem tendsto_choose_two_mul_self_rpow_inv :
    Tendsto (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
  have hlin : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
    (tendsto_linear_rpow_inv_atTop zero_lt_two zero_lt_one).comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ (4 : ℝ) / (2 * (n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
    simpa only [Pi.div_def, div_one] using tendsto_const_nhds.div hlin one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have h4 : ((4 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4),
        mul_one_div_cancel hn_ne, Real.rpow_one]
    have hle := Real.rpow_le_rpow (by positivity)
      (four_pow_div_two_mul_add_one_le_centralBinom n) hinv_nn
    rwa [Real.div_rpow (by positivity) (by positivity), h4] at hle
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv_nn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) (centralBinom_le_four_pow n) hinv_nn
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4),
      mul_one_div_cancel hn_ne, Real.rpow_one] at hle

/-- The `n`-th root of the odd-central binomial coefficient `(2 * n + 1).choose n` converges to `4`
as `n → ∞`. -/
theorem tendsto_oddCentralBinom_rpow_inv :
    Tendsto (fun n : ℕ ↦ ((2 * n + 1).choose n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) := by
  have hnum : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
    (tendsto_linear_rpow_inv_atTop zero_lt_two zero_lt_one).comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_mul] using
      (tendsto_linear_rpow_inv_atTop zero_lt_one zero_lt_one).comp tendsto_natCast_atTop_atTop
  have hprod := (hnum.div hden one_ne_zero).mul tendsto_choose_two_mul_self_rpow_inv
  rw [div_one, one_mul] at hprod
  refine hprod.congr fun n ↦ ?_
  dsimp only [Pi.div_apply]
  rw [choose_two_mul_add_one_eq, Real.mul_rpow (by positivity) (Nat.cast_nonneg _),
    Real.div_rpow (by positivity) (by positivity)]

/-- Both central binomial `n`-th roots `((2 * n).choose n)^(1 / n)` and
`((2 * n + 1).choose n)^(1 / n)` converge to `4` as `n → ∞`. -/
theorem tendsto_centralBinom_and_oddCentralBinom_rpow_inv :
    Tendsto (fun n : ℕ ↦ ((2 * n).choose n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) ∧
      Tendsto (fun n : ℕ ↦ ((2 * n + 1).choose n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 4) :=
  ⟨tendsto_choose_two_mul_self_rpow_inv, tendsto_oddCentralBinom_rpow_inv⟩

end Papers.arxiv_2211_15342
