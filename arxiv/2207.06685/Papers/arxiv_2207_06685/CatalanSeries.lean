module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2207_06685.BiasedWalk

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Stirling Central-Binomial Asymptotics and the Catalan Generating Function

Stirling asymptotics and closed-form generating functions for central binomial coefficients and
Catalan numbers used in Section 2 of Song He, *Spectral Radius of Biased Random Walks on Regular
Trees* (`arXiv:2207.06685v1`, `Spectral.tex`):

- **Stirling asymptotics**: `√(π * n) * (centralBinom n / 4 ^ n) → 1`,
  `centralBinom n / 4 ^ n ~ 1 / √(π * n)`, `catalan n / 4 ^ n ~ (√π)⁻¹ * n ^ (-3 / 2)`, and the
  shifted version for `catalan (n - 1) / 4 ^ (n - 1)`.
- **Catalan generating function (`\eqref{Catalan_generating_fct}`)**: exact boundary sum
  `∑' k, catalan k / 4 ^ k = 2`, absolute summability and norm bound on `‖q‖ ≤ 1 / 4`, complex
  closed form `2 * z * ∑' k, catalan k * z ^ k = 1 - Complex.sqrt (1 - 4 * z)` on `‖z‖ ≤ 1 / 4`,
  and real specializations on `[-1 / 4, 1 / 4]`.
- **Central binomial generating function**: `∑' n, centralBinom n * x ^ n = (√(1 - 4 * x))⁻¹` for
  `|x| < 1 / 4`, obtained via termwise differentiation of `x * C(x)` and used in the critical case
  `\lambda = d - 1` of `\eqref{p_regular_tree}`.

## Main declarations

- `Papers.arxiv_2207_06685.tendsto_sqrt_pi_mul_centralBinom_div_four_pow`,
  `Papers.arxiv_2207_06685.isEquivalent_centralBinom_div_four_pow`,
  `Papers.arxiv_2207_06685.tendsto_centralBinom_div_four_pow`,
  `Papers.arxiv_2207_06685.isEquivalent_catalan_div_four_pow`,
  `Papers.arxiv_2207_06685.isEquivalent_catalan_pred_div_four_pow`
- `Papers.arxiv_2207_06685.hasSum_catalan_div_four_pow`,
  `Papers.arxiv_2207_06685.summable_norm_catalan_mul_pow_le`,
  `Papers.arxiv_2207_06685.tsum_norm_catalan_mul_pow_le`,
  `Papers.arxiv_2207_06685.two_mul_mul_tsum_catalan_eq_complex`,
  `Papers.arxiv_2207_06685.two_mul_mul_tsum_catalan_eq_real`,
  `Papers.arxiv_2207_06685.tsum_catalan_mul_pow_eq_real`,
  `Papers.arxiv_2207_06685.tsum_centralBinom_mul_pow_eq_real`

## Source correspondence

Corresponds to Section 2 (`\eqref{Catalan_generating_fct}` at lines 269–279, Stirling's formula at
line 295, and the critical generating-series expansion at lines 424–433) of
`Spectral.tex` (`arXiv:2207.06685v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Asymptotics

/-! ### 1. Stirling Asymptotics for Central Binomial and Catalan Numbers -/

section StirlingAsymptotics

private lemma centralBinom_div_four_pow_eq_stirling {n : ℕ} (hn : n ≠ 0) :
    √(Real.pi * (n : ℝ)) * ((Nat.centralBinom n : ℝ) / 4 ^ n) =
      √Real.pi * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcb : (Nat.centralBinom n : ℝ) = ((2 * n).factorial : ℝ) / ((n.factorial : ℝ) ^ 2) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hnat
    have hreal : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) * (n.factorial : ℝ) =
        ((2 * n).factorial : ℝ) := by
      simpa only [Nat.centralBinom, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac_ne]; linarith
  dsimp only [Stirling.stirlingSeq]
  rw [hcb, Nat.cast_mul, Nat.cast_ofNat]
  have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
  have h2n_pow : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
    rw [mul_div_assoc, mul_pow, ← h4n]
  have hn_pow2 : ((n : ℝ) / Real.exp 1) ^ (2 * n) = (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm]
  have hsqrt4 : √(2 * (2 * (n : ℝ))) = 2 * √(n : ℝ) := by
    rw [show 2 * (2 * (n : ℝ)) = 4 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  have hsqrt2_sq : (√(2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hden_sq : ((n.factorial : ℝ) / (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n)) ^ 2 =
      (n.factorial : ℝ) ^ 2 / (2 * (n : ℝ) * (((n : ℝ) / Real.exp 1) ^ n) ^ 2) := by
    rw [div_pow, mul_pow, hsqrt2_sq]
  rw [h2n_pow, hn_pow2, hsqrt4, Real.sqrt_mul Real.pi_pos.le, hden_sq]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hsqn_sq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hfac_ne, hpow_ne, h4_ne, hsqn_ne, hn_pos.ne']
  rw [hsqn_sq]

/-- Stirling asymptotic normalization: $\sqrt{\pi n} \binom{2n}{n} 4^{-n} \to 1$. -/
theorem tendsto_sqrt_pi_mul_centralBinom_div_four_pow :
    Tendsto (fun n : ℕ ↦ √(Real.pi * (n : ℝ)) * ((Nat.centralBinom n : ℝ) / 4 ^ n))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ ↦
      √Real.pi * Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2) atTop (𝓝 1) := by
    have h2n : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) atTop (𝓝 (√Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_id.const_mul_atTop' two_pos)
    have hnum : Tendsto (fun n : ℕ ↦ √Real.pi * Stirling.stirlingSeq (2 * n)) atTop
        (𝓝 (√Real.pi * √Real.pi)) := tendsto_const_nhds.mul h2n
    have hden := Stirling.tendsto_stirlingSeq_sqrt_pi.pow 2
    have hne : (√Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hdiv := hnum.div hden hne
    rwa [show √Real.pi * √Real.pi / (√Real.pi) ^ 2 = 1 by rw [← sq, div_self hne]] at hdiv
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact (centralBinom_div_four_pow_eq_stirling (by omega)).symm

/-- Asymptotic equivalence $\binom{2n}{n} 4^{-n} \sim (\pi n)^{-1/2}$ as $n \to \infty$. -/
theorem isEquivalent_centralBinom_div_four_pow :
    (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) / 4 ^ n) ~[atTop]
      fun n : ℕ ↦ 1 / √(Real.pi * (n : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine tendsto_sqrt_pi_mul_centralBinom_div_four_pow.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  dsimp only [Pi.div_apply]
  rw [one_div, div_inv_eq_mul, mul_comm]

/-- Convergence $\binom{2n}{n} 4^{-n} \to 0$ as $n \to \infty$. -/
theorem tendsto_centralBinom_div_four_pow :
    Tendsto (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) / 4 ^ n) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ ↦ √(Real.pi * (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos)
  have hzero := tendsto_const_nhds (x := (1 : ℝ)).div_atTop hden
  exact isEquivalent_centralBinom_div_four_pow.symm.tendsto_nhds hzero

/-- Asymptotic equivalence for normalized Catalan numbers:
$C_n 4^{-n} \sim \frac{1}{\sqrt{\pi}} n^{-3/2}$ as $n \to \infty$. -/
theorem isEquivalent_catalan_div_four_pow :
    (fun n : ℕ ↦ (catalan n : ℝ) / 4 ^ n) ~[atTop]
      fun n : ℕ ↦ (√Real.pi)⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hcongr : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹ := by
      ext n
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hcongr]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hprod := hratio.mul tendsto_sqrt_pi_mul_centralBinom_div_four_pow
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcat : (catalan n : ℝ) = (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (succ_mul_catalan_eq_centralBinom n)
    push_cast at h
    exact eq_div_of_mul_eq (by positivity) (by linarith)
  have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = ((n : ℝ) * √(n : ℝ))⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hn_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hcat, Real.sqrt_mul Real.pi_pos.le, hrpow]
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne, hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']

/-- Shifted Catalan asymptotic equivalence:
$C_{n-1} 4^{-(n-1)} \sim \frac{1}{\sqrt{\pi}} n^{-3/2}$ as $n \to \infty$. -/
theorem isEquivalent_catalan_pred_div_four_pow :
    (fun n : ℕ ↦ (catalan (n - 1) : ℝ) / 4 ^ (n - 1)) ~[atTop]
      fun n : ℕ ↦ (√Real.pi)⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hshift := isEquivalent_catalan_div_four_pow.comp_tendsto (tendsto_sub_atTop_nat 1)
  have hpow : (fun n : ℕ ↦ (√Real.pi)⁻¹ * ((n - 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ~[atTop]
      fun n : ℕ ↦ (√Real.pi)⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hbase : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hcongr : (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
          fun n : ℕ ↦ 1 - (n : ℝ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn_pos.ne', one_div]
      refine Tendsto.congr' hcongr.symm ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hrpow : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (-(3 / 2 : ℝ)))
        atTop (𝓝 1) := by
      have h := (Real.continuousAt_rpow_const 1 (-(3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp
        hbase
      simpa only [Function.comp_def, Real.one_rpow] using h
    refine hrpow.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [Pi.div_apply]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi_ne : (√Real.pi)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [Real.div_rpow hn1_pos.le hn_pos.le]
    field_simp [hpi_ne, (Real.rpow_pos_of_pos hn_pos _).ne']
  exact hshift.trans hpow

end StirlingAsymptotics

/-! ### 2. Catalan and Central-Binomial Generating Functions (`\eqref{Catalan_generating_fct}`) -/

section CatalanGeneratingFunction

private lemma catalan_div_four_pow_eq_diff (k : ℕ) :
    (catalan k : ℝ) / 4 ^ k =
      2 * ((Nat.centralBinom k : ℝ) / 4 ^ k - (Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1)) := by
  have hcb : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      (4 * (k : ℝ) + 2) * (Nat.centralBinom k : ℝ) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hnat
    linarith
  have hcat : ((k : ℝ) + 1) * (catalan k : ℝ) = (Nat.centralBinom k : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [pow_succ']
  field_simp [hk1, h4k]
  nlinarith

/-- Exact boundary series sum of the Catalan generating function:
$\sum_{k=0}^\infty C_k 4^{-k} = 2$. -/
theorem hasSum_catalan_div_four_pow : HasSum (fun k : ℕ ↦ (catalan k : ℝ) / 4 ^ k) 2 := by
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (catalan k : ℝ) / 4 ^ k =
      2 * (1 - (Nat.centralBinom N : ℝ) / 4 ^ N) := fun N ↦ by
    have hcongr : ∑ k ∈ Finset.range N, (catalan k : ℝ) / 4 ^ k =
        ∑ k ∈ Finset.range N, (2 * ((Nat.centralBinom k : ℝ) / 4 ^ k) -
          2 * ((Nat.centralBinom (k + 1) : ℝ) / 4 ^ (k + 1))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [catalan_div_four_pow_eq_diff, mul_sub]
    rw [hcongr, Finset.sum_range_sub' (fun k ↦ 2 * ((Nat.centralBinom k : ℝ) / 4 ^ k)) N]
    simp only [Nat.centralBinom_zero, Nat.cast_one, pow_zero, div_one]
    ring
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (catalan k : ℝ) / 4 ^ k)
      atTop (𝓝 2) := by
    simp_rw [hsum]
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_centralBinom_div_four_pow).const_mul 2
    simpa only [sub_zero, mul_one] using h1
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) 2).mpr hlim

/-- Absolute convergence of $\sum_{k=0}^\infty C_k q^k$ on the closed disk `‖q‖ ≤ 1 / 4` in any
normed ring `R`. -/
theorem summable_norm_catalan_mul_pow_le {R : Type*} [NormedRing R] {q : R} (hq : ‖q‖ ≤ 4⁻¹) :
    Summable (fun k : ℕ ↦ ‖(catalan k : R) * q ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hasSum_catalan_div_four_pow.summable.mul_left ‖(1 : R)‖)
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · calc ‖(catalan k : R) * q ^ k‖
        ≤ ‖(catalan k : R)‖ * ‖q ^ k‖ := norm_mul_le _ _
      _ ≤ (catalan k : ℝ) * ‖(1 : R)‖ * ‖q‖ ^ k := by
          gcongr
          · exact Nat.norm_cast_le _
          · exact norm_pow_le' _ hk
      _ ≤ (catalan k : ℝ) * ‖(1 : R)‖ * (4⁻¹ : ℝ) ^ k := by
          gcongr
      _ = ‖(1 : R)‖ * ((catalan k : ℝ) / 4 ^ k) := by
          rw [inv_pow, div_eq_mul_inv]; ring

/-- Norm bound `∑' k, ‖(catalan k : R) * q ^ k‖ ≤ 2 * ‖(1 : R)‖` on `‖q‖ ≤ 1 / 4`. -/
theorem tsum_norm_catalan_mul_pow_le {R : Type*} [NormedRing R] {q : R} (hq : ‖q‖ ≤ 4⁻¹) :
    ∑' k : ℕ, ‖(catalan k : R) * q ^ k‖ ≤ 2 * ‖(1 : R)‖ := by
  have hle : ∀ k : ℕ, ‖(catalan k : R) * q ^ k‖ ≤ ‖(1 : R)‖ * ((catalan k : ℝ) / 4 ^ k) := by
    intro k
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · calc ‖(catalan k : R) * q ^ k‖
          ≤ ‖(catalan k : R)‖ * ‖q ^ k‖ := norm_mul_le _ _
        _ ≤ (catalan k : ℝ) * ‖(1 : R)‖ * ‖q‖ ^ k := by
            gcongr
            · exact Nat.norm_cast_le _
            · exact norm_pow_le' _ hk
        _ ≤ (catalan k : ℝ) * ‖(1 : R)‖ * (4⁻¹ : ℝ) ^ k := by gcongr
        _ = ‖(1 : R)‖ * ((catalan k : ℝ) / 4 ^ k) := by rw [inv_pow, div_eq_mul_inv]; ring
  calc ∑' k : ℕ, ‖(catalan k : R) * q ^ k‖
      ≤ ∑' k : ℕ, ‖(1 : R)‖ * ((catalan k : ℝ) / 4 ^ k) :=
        (summable_norm_catalan_mul_pow_le hq).tsum_le_tsum hle
          (hasSum_catalan_div_four_pow.summable.mul_left ‖(1 : R)‖)
    _ = 2 * ‖(1 : R)‖ := by
        rw [tsum_mul_left, hasSum_catalan_div_four_pow.tsum_eq, mul_comm]

private lemma tsum_catalan_mul_pow_sq_mul_add_one_le {R : Type*} [NormedRing R] [CompleteSpace R]
    {q : R} (hq : ‖q‖ ≤ 4⁻¹) :
    (∑' n, (catalan n : R) * q ^ n) ^ 2 * q + 1 = ∑' n, (catalan n : R) * q ^ n := by
  have hs := summable_norm_catalan_mul_pow_le hq
  have hconv (n : ℕ) : ∑ kl ∈ Finset.antidiagonal n, (catalan kl.1 : R) * q ^ kl.1 *
      ((catalan kl.2 : R) * q ^ kl.2) = (catalan (n + 1) : R) * q ^ n := by
    rw [catalan_succ', Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.1 hkl]
    push_cast
    rw [pow_add, (Nat.cast_commute (catalan kl.2) (q ^ kl.1)).symm.mul_mul_mul_comm]
  have hs' : Summable fun n ↦ (catalan (n + 1) : R) * q ^ n := by
    simpa only [hconv] using
      Summable.of_norm (summable_norm_sum_mul_antidiagonal_of_summable_norm hs hs)
  rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs]
  simp only [hconv]
  rw [(Summable.of_norm hs).tsum_eq_zero_add, ← hs'.tsum_mul_right]
  simp [pow_succ, mul_assoc, add_comm]

/-- **Complex Catalan generating function identity (`\eqref{Catalan_generating_fct}`)**:
for every `z : ℂ` with `‖z‖ ≤ 1 / 4`,
$$2 z \sum_{k=0}^\infty C_k z^k = 1 - \sqrt{1 - 4 z}.$$ -/
theorem two_mul_mul_tsum_catalan_eq_complex {z : ℂ} (hz : ‖z‖ ≤ 4⁻¹) :
    2 * z * (∑' k : ℕ, (catalan k : ℂ) * z ^ k) = 1 - Complex.sqrt (1 - 4 * z) := by
  set C : ℂ := ∑' k : ℕ, (catalan k : ℂ) * z ^ k
  set w : ℂ := Complex.sqrt (1 - 4 * z)
  have hquad : C ^ 2 * z + 1 = C := tsum_catalan_mul_pow_sq_mul_add_one_le hz
  have hw_sq : w ^ 2 = 1 - 4 * z := by
    dsimp only [w, Complex.sqrt]
    exact Complex.cpow_nat_inv_pow (1 - 4 * z) (by norm_num)
  have hdiff_sq : (1 - 2 * z * C) ^ 2 = w ^ 2 := by
    rw [hw_sq]
    linear_combination 4 * z * hquad
  have hprod0 : (1 - 2 * z * C - w) * (1 - 2 * z * C + w) = 0 := by
    linear_combination hdiff_sq
  rcases mul_eq_zero.mp hprod0 with hminus | hplus
  · linear_combination -hminus
  · by_cases hz4 : z = (4⁻¹ : ℂ)
    · have hw0 : w = 0 := by
        dsimp only [w]
        rw [hz4, show (1 : ℂ) - 4 * 4⁻¹ = 0 by norm_num, Complex.sqrt_zero]
      rw [hw0, add_zero] at hplus
      rw [hw0, sub_zero]
      linear_combination -hplus
    · exfalso
      have hre_le : z.re ≤ 4⁻¹ := (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z)).trans hz
      have hre_lt : z.re < 4⁻¹ := by
        refine lt_of_le_of_ne hre_le fun heq ↦ hz4 ?_
        have hsq : z.re ^ 2 + z.im ^ 2 ≤ (4⁻¹ : ℝ) ^ 2 := by
          have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
          rw [← hnorm_sq]
          exact pow_le_pow_left₀ (norm_nonneg z) hz 2
        rw [heq] at hsq
        have him0 : z.im = 0 := by nlinarith [sq_nonneg z.im]
        exact Complex.ext (by simpa using heq) (by simpa using him0)
      have h14re : 0 < (1 - 4 * z).re := by
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, sub_zero]
        linarith
      have hw_re_pos : 0 < w.re := by
        dsimp only [w, Complex.sqrt]
        rw [Complex.cpow_inv_two_re]
        exact Real.sqrt_pos.mpr (by linarith [norm_nonneg (1 - 4 * z)])
      have hnorm_gt : 1 < ‖1 + w‖ := by
        have hre1w : 1 < (1 + w).re := by
          simp only [Complex.add_re, Complex.one_re]
          linarith
        exact hre1w.trans_le (Complex.re_le_norm (1 + w))
      have hnorm_C : ‖C‖ ≤ 2 := by
        have hs := summable_norm_catalan_mul_pow_le hz
        have hle : ‖C‖ ≤ ∑' k : ℕ, ‖(catalan k : ℂ) * z ^ k‖ := norm_tsum_le_tsum_norm hs
        have hbd := tsum_norm_catalan_mul_pow_le hz
        rw [norm_one, mul_one] at hbd
        exact hle.trans hbd
      have hnorm_lhs : ‖2 * z * C‖ ≤ 1 := by
        calc ‖2 * z * C‖ = 2 * ‖z‖ * ‖C‖ := by rw [norm_mul, norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * (4⁻¹ : ℝ) * 2 := by gcongr
          _ = 1 := by norm_num
      have heq_plus : 2 * z * C = 1 + w := by linear_combination -hplus
      rw [heq_plus] at hnorm_lhs
      linarith

/-- Real-variable Catalan generating function identity (`\eqref{Catalan_generating_fct}`):
for every `x : ℝ` with `|x| ≤ 1 / 4`,
$$2 x \sum_{k=0}^\infty C_k x^k = 1 - \sqrt{1 - 4 x}.$$ -/
theorem two_mul_mul_tsum_catalan_eq_real {x : ℝ} (hx : |x| ≤ 4⁻¹) :
    2 * x * (∑' k : ℕ, (catalan k : ℝ) * x ^ k) = 1 - √(1 - 4 * x) := by
  have hzc : ‖(x : ℂ)‖ ≤ 4⁻¹ := by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx
  have hC := two_mul_mul_tsum_catalan_eq_complex hzc
  have hnonneg : 0 ≤ (1 - 4 * x : ℝ) := by
    have := (abs_le.mp hx).2
    linarith
  have hsqrt : Complex.sqrt ((1 - 4 * x : ℝ) : ℂ) = (√(1 - 4 * x) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.re_sqrt_ofReal, Complex.ofReal_re]
    · rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      simp
  have htsum : ∑' k : ℕ, (catalan k : ℂ) * (x : ℂ) ^ k =
      ((∑' k : ℕ, (catalan k : ℝ) * x ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    push_cast; rfl
  rw [htsum, show (1 : ℂ) - 4 * (x : ℂ) = ((1 - 4 * x : ℝ) : ℂ) by push_cast; ring, hsqrt] at hC
  exact_mod_cast hC

/-- Division form of the real Catalan generating function `\eqref{Catalan_generating_fct}` on
`[-1 / 4, 1 / 4] \ {0}`. -/
theorem tsum_catalan_mul_pow_eq_real {x : ℝ} (hx : |x| ≤ 4⁻¹) (hx0 : x ≠ 0) :
    ∑' k : ℕ, (catalan k : ℝ) * x ^ k = (1 - √(1 - 4 * x)) / (2 * x) := by
  have h := two_mul_mul_tsum_catalan_eq_real hx
  rw [eq_div_iff (mul_ne_zero two_ne_zero hx0), mul_comm]
  exact h

/-- Central binomial generating function on `(-1 / 4, 1 / 4)`:
$$\sum_{n=0}^\infty \binom{2n}{n} x^n = (1 - 4 x)^{-1/2}.$$ -/
theorem tsum_centralBinom_mul_pow_eq_real {x : ℝ} (hx : |x| < 4⁻¹) :
    ∑' n : ℕ, (Nat.centralBinom n : ℝ) * x ^ n = (√(1 - 4 * x))⁻¹ := by
  let r : ℝ := (|x| + 4⁻¹) / 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 4⁻¹ := by dsimp [r]; linarith
  have hx_mem : x ∈ Set.Ioo (-r) r := by
    rw [Set.mem_Ioo, ← abs_lt]
    dsimp [r]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr_pos, hr_pos⟩
  have hu : Summable (fun n : ℕ ↦ (4 * r) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hg_deriv : ∀ n : ℕ, ∀ y : ℝ, y ∈ Set.Ioo (-r) r →
      HasDerivAt (fun z : ℝ ↦ (catalan n : ℝ) * z ^ (n + 1))
        ((Nat.centralBinom n : ℝ) * y ^ n) y := fun n y _ ↦ by
    have h1 := (hasDerivAt_pow (n + 1) y).const_mul (catalan n : ℝ)
    convert h1 using 1
    have hcat := congrArg (Nat.cast (R := ℝ)) (succ_mul_catalan_eq_centralBinom n)
    push_cast at hcat ⊢
    rw [← hcat]
    ring
  have hg_bd : ∀ n : ℕ, ∀ y : ℝ, y ∈ Set.Ioo (-r) r →
      ‖(Nat.centralBinom n : ℝ) * y ^ n‖ ≤ (4 * r) ^ n := fun n y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
      exact_mod_cast Nat.centralBinom_le_four_pow n
    calc (Nat.centralBinom n : ℝ) * |y| ^ n
        ≤ 4 ^ n * r ^ n := by gcongr
      _ = (4 * r) ^ n := (mul_pow 4 r n).symm
  have hsum0 : Summable (fun n : ℕ ↦ (catalan n : ℝ) * (0 : ℝ) ^ (n + 1)) := by
    simp [summable_zero]
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo (-r) r).isPreconnected hg_deriv hg_bd h0_mem hsum0 hx_mem
  have hev_eq : (fun y : ℝ ↦ ∑' n : ℕ, (catalan n : ℝ) * y ^ (n + 1)) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (1 - √(1 - 4 * y)) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx_mem] with y hy
    have hy_abs : |y| ≤ 4⁻¹ := (abs_lt.mpr hy).le.trans hr_lt.le
    have hsum_y : ∑' n : ℕ, (catalan n : ℝ) * y ^ (n + 1) =
        y * ∑' n : ℕ, (catalan n : ℝ) * y ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by rw [pow_succ]; ring
    rw [hsum_y]
    have hcat := two_mul_mul_tsum_catalan_eq_real hy_abs
    linarith
  have h14x_pos : 0 < 1 - 4 * x := by
    have := (abs_lt.mp hx).2
    linarith
  have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ √(1 - 4 * y)) (-2 / √(1 - 4 * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - 4 * y) (-4) x := by
      convert ((hasDerivAt_id' x).const_mul (4 : ℝ)).const_sub (1 : ℝ) using 1
      norm_num
    convert hlin.sqrt h14x_pos.ne' using 1
    ring
  have hclosed_deriv : HasDerivAt (fun y : ℝ ↦ (1 - √(1 - 4 * y)) / 2) ((√(1 - 4 * x))⁻¹) x := by
    convert ((hsqrt_deriv.const_sub (1 : ℝ)).div_const (2 : ℝ)) using 1
    ring
  exact (htsum_deriv.congr_of_eventuallyEq hev_eq.symm).unique hclosed_deriv

end CatalanGeneratingFunction

end Papers.arxiv_2207_06685

end
