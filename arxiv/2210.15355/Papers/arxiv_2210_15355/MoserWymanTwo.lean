module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2210_15355.Asymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line-94 Moser--Wyman Discrepancy at $p = 2$

This module proves that the Moser--Wyman expression stated in Section 1.1
(`main.tex`, line 94) differs from the true asymptotic for
$\rho_2(n)$ by a constant factor (missing $e^{-1/4} \approx 0.7788$), exporting the pointwise bound
$\rho_2(n) / \mathrm{moserWymanRHS}(2, n) < 9 / 10$ for all $n \ge 25$
(`primeOrderProp_two_div_moserWymanRHS_lt`) and refuting both convergence to $1$ and asymptotic
equivalence.

## Main declarations

- `Papers.arxiv_2210_15355.primeOrderProp_two_div_moserWymanRHS_lt`:
  pointwise bound $\rho_2(n) / \mathrm{moserWymanRHS}(2, n) < 9 / 10$ for all $n \ge 25$.
- `Papers.arxiv_2210_15355.not_tendsto_primeOrderProp_two_div_moserWymanRHS`:
  refutation of $\rho_2(n) / \mathrm{moserWymanRHS}(2, n) \to 1$.
- `Papers.arxiv_2210_15355.not_isEquivalent_primeOrderProp_two_moserWymanRHS`:
  disproof of $\rho_2(n) \sim \frac{1}{\sqrt{2}\, n!} (n/e)^{n/2} e^{\sqrt{n}}$.

## Source correspondence

References `main.tex` (`arXiv:2210.15355v1`), Section 1.1
(`\label{sec:review}`, line 94).

## Formalization notes

Documents the missing $e^{-1/4}$ factor at $p = 2$ in line 94; see
`Papers/arxiv_2210_15355/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2210_15355

open Filter Topology
open scoped Asymptotics

section Line94MoserWymanTwoErratum

private def invPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => let p := invPair n; (p.2, p.2 + (n + 1) * p.1)

private def invCount (n : ℕ) : ℕ := (invPair n).1

private lemma invCount_add_two (n : ℕ) :
    invCount (n + 2) = invCount (n + 1) + (n + 1) * invCount n := by
  simp [invCount, invPair]

private lemma divPrimeOrderProp_two_mul_factorial (n : ℕ) :
    (divPrimeOrderProp 2 n : ℝ) * (n.factorial : ℝ) = (invCount n : ℝ) := by
  suffices h : divPrimeOrderProp 2 n * (n.factorial : ℚ) = (invCount n : ℚ) from by
    exact_mod_cast h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · rw [divPrimeOrderProp_eq_sum_jacobsthal Nat.prime_two 0]; simp [invCount, invPair]
    · rw [divPrimeOrderProp_eq_sum_jacobsthal Nat.prime_two 1]; simp [invCount, invPair]
    · rw [divPrimeOrderProp_two_two]; norm_num [Nat.factorial, invCount, invPair]
    · have hrec := primeOrderProp_recurrence Nat.prime_two (by omega : 2 + 1 ≤ m + 3)
      have hdiv3 := divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp Nat.prime_two (m + 3)
      have hdiv2 := divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp Nat.prime_two (m + 2)
      have hdiv1 := divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp Nat.prime_two (m + 1)
      have hfac (k : ℕ) : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfs (k : ℕ) : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ k
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega] at hrec
      rw [hdiv3, invCount_add_two (m + 1)]
      calc (((m + 3).factorial : ℚ)⁻¹ + primeOrderProp 2 (m + 3)) * ((m + 3).factorial : ℚ)
        _ = 1 + ((m + 2).factorial : ℚ) * (((m + 3 : ℕ) : ℚ) * primeOrderProp 2 (m + 3)) := by
          rw [add_mul, inv_mul_cancel₀ (hfac (m + 3)), hfs (m + 2)]; ring
        _ = 1 + ((m + 2).factorial : ℚ) * (primeOrderProp 2 (m + 2) + primeOrderProp 2 (m + 1) +
            ((m + 1).factorial : ℚ)⁻¹) := by rw [hrec]
        _ = divPrimeOrderProp 2 (m + 2) * ((m + 2).factorial : ℚ) + ((m + 2 : ℕ) : ℚ) *
            (divPrimeOrderProp 2 (m + 1) * ((m + 1).factorial : ℚ)) := by
          rw [hdiv2, hdiv1, hfs (m + 1)]; field_simp [hfac (m + 1), hfac (m + 2)]; ring
        _ = ((invCount (m + 2) + (m + 2) * invCount (m + 1) : ℕ) : ℚ) := by
          rw [ih (m + 2) (by omega), ih (m + 1) (by omega)]; push_cast; ring

private noncomputable def mwTwoScaled (n : ℕ) : ℝ :=
  (Real.sqrt 2)⁻¹ * ((n : ℝ) / Real.exp 1) ^ ((n : ℝ) / 2) * Real.exp (Real.sqrt n)

private lemma mwTwoScaled_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mwTwoScaled n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [mwTwoScaled]; positivity

private lemma factorial_mul_moserWymanRHS_two (n : ℕ) :
    (n.factorial : ℝ) * moserWymanRHS 2 n = mwTwoScaled n := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (n : ℝ) * (1 - ((2 : ℕ) : ℝ)⁻¹) = (n : ℝ) / 2 := by norm_num; ring
  have hsqrt : (n : ℝ) ^ ((2 : ℕ) : ℝ)⁻¹ = Real.sqrt n := by
    simpa using (Real.sqrt_eq_rpow (n : ℝ)).symm
  rw [moserWymanRHS_def, hpow, hsqrt, mul_inv, mwTwoScaled]
  norm_num; field_simp [hfac_ne]

private lemma log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) ≤ -t - t ^ 2 / 2 - t ^ 3 / 3 := by
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg ht0])
  have hnn : 0 ≤ -Real.log (1 - t) -
      ∑ i ∈ Finset.range 3, t ^ (i + 1) / ((i : ℝ) + 1) :=
    ((hasSum_nat_add_iff' 3).mpr hsum).nonneg fun k ↦ by positivity
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hnn
  norm_num at hnn; linarith

private lemma sqrt_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) - 1) - Real.sqrt n ≤ -(2 * Real.sqrt n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hnn : 0 ≤ Real.sqrt n - (2 * Real.sqrt n)⁻¹ := by
    rw [sub_nonneg, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [Real.mul_self_sqrt hn_pos.le, show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hsq : (n : ℝ) - 1 ≤ (Real.sqrt n - (2 * Real.sqrt n)⁻¹) ^ 2 := by
    have h1 : (Real.sqrt n - (2 * Real.sqrt n)⁻¹) ^ 2 = (n : ℝ) - 1 + (4 * (n : ℝ))⁻¹ := by
      field_simp [hsn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    linarith [show (0 : ℝ) < (4 * (n : ℝ))⁻¹ by positivity]
  linarith [Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩]

private lemma sqrt_sub_two_le {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt ((n : ℝ) - 2) - Real.sqrt n ≤
      -(Real.sqrt n)⁻¹ - (2 * (n : ℝ) * Real.sqrt n)⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : 0 ≤ Real.sqrt n - (Real.sqrt n)⁻¹ - (2 * (n : ℝ) * Real.sqrt n)⁻¹ := by
    rw [sub_sub, sub_nonneg, ← mul_le_mul_iff_left₀ hsn_pos]
    calc ((Real.sqrt n)⁻¹ + (2 * (n : ℝ) * Real.sqrt n)⁻¹) * Real.sqrt n
      _ = 1 + (2 * (n : ℝ))⁻¹ := by field_simp [hsn_pos.ne', hn_pos.ne']
      _ ≤ Real.sqrt n * Real.sqrt n := by
        rw [Real.mul_self_sqrt hn_pos.le]
        have : (2 * (n : ℝ))⁻¹ ≤ 1 / 4 := by
          rw [← one_div, div_le_iff₀ (by positivity)]; linarith
        linarith
  have hsq : (n : ℝ) - 2 ≤
      (Real.sqrt n - (Real.sqrt n)⁻¹ - (2 * (n : ℝ) * Real.sqrt n)⁻¹) ^ 2 := by
    have h1 : (Real.sqrt n - (Real.sqrt n)⁻¹ - (2 * (n : ℝ) * Real.sqrt n)⁻¹) ^ 2 =
        (n : ℝ) - 2 + (n : ℝ)⁻¹ ^ 2 + (4 * (n : ℝ) ^ 3)⁻¹ := by
      field_simp [hsn_pos.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    linarith [show 0 ≤ (n : ℝ)⁻¹ ^ 2 + (4 * (n : ℝ) ^ 3)⁻¹ by positivity]
  linarith [Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩]

private lemma mwTwoScaled_sub_div {n k : ℕ} (hk : k < n) :
    mwTwoScaled (n - k) / mwTwoScaled n =
      (n : ℝ) ^ (-(k : ℝ) / 2) * Real.exp (((n : ℝ) - k) / 2 * Real.log (1 - (k : ℝ) / n) +
        (k : ℝ) / 2 + (Real.sqrt ((n : ℝ) - k) - Real.sqrt n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnk_cast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hk.le
  have hnk_pos : (0 : ℝ) < (n : ℝ) - k := by rw [← hnk_cast]; exact Nat.cast_pos.mpr (by omega)
  have hsub : 1 - (k : ℝ) / n = ((n : ℝ) - k) / n := by field_simp [hn_pos.ne']
  have hlog_n : Real.log ((n : ℝ) / Real.exp 1) = Real.log n - 1 := by
    rw [Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  have hlog_sub : Real.log (((n : ℝ) - k) / Real.exp 1) =
      Real.log (1 - (k : ℝ) / n) + Real.log ((n : ℝ) / Real.exp 1) := by
    rw [← Real.log_mul (by rw [hsub]; positivity) (div_pos hn_pos (Real.exp_pos 1)).ne', hsub]
    congr 1; field_simp [hn_pos.ne', (Real.exp_pos 1).ne']
  have hs2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [mwTwoScaled, mwTwoScaled, hnk_cast,
    Real.rpow_def_of_pos (div_pos hnk_pos (Real.exp_pos 1)),
    Real.rpow_def_of_pos (div_pos hn_pos (Real.exp_pos 1))]
  calc _ = Real.exp (Real.log (((n : ℝ) - k) / Real.exp 1) * (((n : ℝ) - k) / 2) -
          Real.log ((n : ℝ) / Real.exp 1) * ((n : ℝ) / 2) +
          (Real.sqrt ((n : ℝ) - k) - Real.sqrt n)) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_sub]
        field_simp [hs2, (Real.exp_pos _).ne']
    _ = Real.exp (Real.log n * (-(k : ℝ) / 2) + (((n : ℝ) - k) / 2 * Real.log (1 - (k : ℝ) / n) +
          (k : ℝ) / 2 + (Real.sqrt ((n : ℝ) - k) - Real.sqrt n))) := by
        congr 1; rw [hlog_sub, hlog_n]; ring
    _ = _ := by rw [Real.exp_add, ← Real.rpow_def_of_pos hn_pos]

private lemma exp_le_poly3 {y u : ℝ} (hy : |y| ≤ u / 2) (hu : u ≤ 2) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + u ^ 3 / 36 := by
  have hb := Real.exp_bound (hy.trans (by linarith)) (n := 3) (by decide)
  rw [show ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hb
  have hcube : |y| ^ 3 ≤ (u / 2) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hy 3
  rw [show (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) = 2 / 9 by
    norm_num [Nat.factorial]] at hb
  linarith [(abs_sub_le_iff.mp hb).1]

private lemma exp_le_poly4 {y u : ℝ} (hy : |y| ≤ u) (hu : u ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + 5 * u ^ 4 / 96 := by
  have hb := Real.exp_bound (hy.trans hu) (n := 4) (by decide)
  rw [show ∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 + y ^ 3 / 6 by
    simp [Finset.sum_range_succ, Nat.factorial]] at hb
  have hpow4 : |y| ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hy 4
  rw [show (((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * (4 : ℕ))) = 5 / 96 by
    norm_num [Nat.factorial]] at hb
  linarith [(abs_sub_le_iff.mp hb).1]

private lemma mwTwoScaled_poly_step {u : ℝ} (hu0 : 0 ≤ u) (hu5 : u ≤ 1 / 5) :
    u * (1 + (-u / 2 + u ^ 2 / 4 + u ^ 4 / 8) +
        (-u / 2 + u ^ 2 / 4 + u ^ 4 / 8) ^ 2 / 2 + u ^ 3 / 36) +
      (1 - u ^ 2) * (1 + (-u + u ^ 2 - u ^ 3 / 2 + u ^ 4) +
        (-u + u ^ 2 - u ^ 3 / 2 + u ^ 4) ^ 2 / 2 +
        (-u + u ^ 2 - u ^ 3 / 2 + u ^ 4) ^ 3 / 6 + 5 * u ^ 4 / 96) ≤ 1 := by
  have h1 : 0 ≤ 84 - 275 * u := by linarith only [hu5]
  have h2 : 0 ≤ 41 + 31 * u - 39 * u ^ 2 := by nlinarith only [hu0, hu5]
  have h3 : 0 ≤ 256 - 331 * u := by linarith only [hu5]
  have h4 : 0 ≤ 48 - 37 * u := by linarith only [hu5]
  have h5 : 0 ≤ 11 - 6 * u + 4 * u ^ 2 := by nlinarith only [hu0, hu5]
  have hnn : 0 ≤ u ^ 3 * (84 - 275 * u) / 288 + u ^ 5 * (41 + 31 * u - 39 * u ^ 2) / 96 +
      u ^ 8 * (256 - 331 * u) / 384 + u ^ 10 * (48 - 37 * u) / 48 +
      u ^ 12 * (11 - 6 * u + 4 * u ^ 2) / 24 := by positivity
  rw [← sub_nonneg]; convert hnn using 1; ring

private lemma mwTwoScaled_step_le {n : ℕ} (hn : 25 ≤ n) :
    mwTwoScaled (n - 1) + ((n - 1 : ℕ) : ℝ) * mwTwoScaled (n - 2) ≤ mwTwoScaled n := by
  rw [← div_le_one (mwTwoScaled_pos (by omega)), add_div]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let u : ℝ := (Real.sqrt n)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hsn_pos
  have hu2 : u ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn_pos.le]
  have hu_le : u ≤ 1 / 5 := by
    rw [inv_le_iff_one_le_mul₀ hsn_pos]
    linarith only [(Real.le_sqrt (by norm_num) hn_pos.le).mpr
      (by exact_mod_cast (by omega : 25 ≤ n) : (5 : ℝ) ^ 2 ≤ n)]
  have hn_eq : (n : ℝ) = (u ^ 2)⁻¹ := by rw [hu2, inv_inv]
  have hsn_eq : Real.sqrt n = u⁻¹ := (inv_inv (Real.sqrt n)).symm
  have ht1_eq := mwTwoScaled_sub_div (n := n) (k := 1) (by omega)
  have ht2_eq := mwTwoScaled_sub_div (n := n) (k := 2) (by omega)
  simp only [Nat.cast_one] at ht1_eq; simp only [Nat.cast_ofNat] at ht2_eq
  have hpow1 : (n : ℝ) ^ (-(1 : ℝ) / 2) = u := by
    rw [neg_div, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
  have hpow2 : (n : ℝ) ^ (-(2 : ℝ) / 2) = u ^ 2 := by
    rw [show -(2 : ℝ) / 2 = (-1 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg_one, hu2]
  have hfac1 : ((n - 1 : ℕ) : ℝ) * u ^ 2 = 1 - u ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, hu2]; field_simp [hn_pos.ne']
  have hx1_le : ((n : ℝ) - 1) / 2 * Real.log (1 - 1 / n) + 1 / 2 +
      (Real.sqrt ((n : ℝ) - 1) - Real.sqrt n) ≤ -u / 2 + u ^ 2 / 4 + u ^ 4 / 8 := by
    have hlog := log_one_sub_le (by positivity : (0 : ℝ) ≤ 1 / n)
      (by rw [one_div, inv_lt_one₀ hn_pos]; exact_mod_cast (by omega : 1 < n))
    have hmul := mul_le_mul_of_nonneg_left hlog
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n))
        (by norm_num : (0 : ℝ) ≤ 2))
    have hsqrt := sqrt_sub_one_le (by omega : 1 ≤ n)
    have halg : ((n : ℝ) - 1) / 2 * (-(1 / (n : ℝ)) - (1 / (n : ℝ)) ^ 2 / 2 -
        (1 / (n : ℝ)) ^ 3 / 3) + 1 / 2 - (2 * Real.sqrt n)⁻¹ =
        -u / 2 + u ^ 2 / 4 + u ^ 4 * (1 / 12 + u ^ 2 / 6) := by
      rw [hsn_eq, hn_eq]; field_simp [hu_pos.ne']; ring
    have hquad : u ^ 4 * (1 / 12 + u ^ 2 / 6) ≤ u ^ 4 * (1 / 8) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hu_pos, hu_le]) (by positivity)
    linarith only [hmul, hsqrt, halg, hquad]
  have hx2_le : ((n : ℝ) - 2) / 2 * Real.log (1 - 2 / n) + 2 / 2 +
      (Real.sqrt ((n : ℝ) - 2) - Real.sqrt n) ≤ -u + u ^ 2 - u ^ 3 / 2 + u ^ 4 := by
    have hlog := log_one_sub_le (by positivity : (0 : ℝ) ≤ 2 / n)
      (by rw [div_lt_one hn_pos]; exact_mod_cast (by omega : 2 < n))
    have hmul := mul_le_mul_of_nonneg_left hlog
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 2 ≤ n) : (2 : ℝ) ≤ n))
        (by norm_num : (0 : ℝ) ≤ 2))
    have hsqrt := sqrt_sub_two_le (by omega : 2 ≤ n)
    have halg : ((n : ℝ) - 2) / 2 * (-(2 / (n : ℝ)) - (2 / (n : ℝ)) ^ 2 / 2 -
        (2 / (n : ℝ)) ^ 3 / 3) + 2 / 2 + (-(Real.sqrt n)⁻¹ - (2 * (n : ℝ) * Real.sqrt n)⁻¹) =
        -u + u ^ 2 - u ^ 3 / 2 + u ^ 4 * (2 / 3 + 8 * u ^ 2 / 3) := by
      rw [hsn_eq, hn_eq]; field_simp [hu_pos.ne']; ring
    have hquad : u ^ 4 * (2 / 3 + 8 * u ^ 2 / 3) ≤ u ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hu_pos, hu_le]) (by positivity)
    linarith only [hmul, hsqrt, halg, hquad]
  have hu2_le : u ^ 2 ≤ u / 5 := by nlinarith only [hu_pos, hu_le]
  have hu3_le : u ^ 3 ≤ u ^ 2 / 5 := by nlinarith only [hu_pos, hu_le]
  have hu4_le : u ^ 4 ≤ u ^ 2 / 25 := by nlinarith only [hu_pos, hu_le, pow_nonneg hu_pos.le 3]
  have hy1_abs : |-u / 2 + u ^ 2 / 4 + u ^ 4 / 8| ≤ u / 2 := abs_le.mpr
    ⟨by linarith only [sq_nonneg u, pow_nonneg hu_pos.le 4, hu_pos],
     by linarith only [hu2_le, hu4_le, hu_pos]⟩
  have hy2_abs : |-u + u ^ 2 - u ^ 3 / 2 + u ^ 4| ≤ u := abs_le.mpr
    ⟨by linarith only [sq_nonneg u, hu3_le, pow_nonneg hu_pos.le 4],
     by linarith only [hu2_le, pow_nonneg hu_pos.le 3, hu4_le, hu_pos]⟩
  have h1 : mwTwoScaled (n - 1) / mwTwoScaled n ≤ u * (1 + (-u / 2 + u ^ 2 / 4 + u ^ 4 / 8) +
      (-u / 2 + u ^ 2 / 4 + u ^ 4 / 8) ^ 2 / 2 + u ^ 3 / 36) := by
    rw [ht1_eq, hpow1]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hx1_le).trans
      (exp_le_poly3 hy1_abs (by linarith only [hu_le]))) hu_pos.le
  have h2 : ((n - 1 : ℕ) : ℝ) * mwTwoScaled (n - 2) / mwTwoScaled n ≤
      (1 - u ^ 2) * (1 + (-u + u ^ 2 - u ^ 3 / 2 + u ^ 4) +
        (-u + u ^ 2 - u ^ 3 / 2 + u ^ 4) ^ 2 / 2 +
        (-u + u ^ 2 - u ^ 3 / 2 + u ^ 4) ^ 3 / 6 + 5 * u ^ 4 / 96) := by
    rw [mul_div_assoc, ht2_eq, hpow2, ← mul_assoc, hfac1]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hx2_le).trans
      (exp_le_poly4 hy2_abs (by linarith only [hu_le]))) (by nlinarith only [hu_pos, hu_le])
  exact (add_le_add h1 h2).trans (mwTwoScaled_poly_step hu_pos.le hu_le)

private lemma invCount_25_le : (invCount 25 : ℝ) ≤ (9 / 10 : ℝ) * mwTwoScaled 25 := by
  have hinv : invCount 25 = 95680443760576 := by decide
  rw [hinv, mwTwoScaled]; norm_num
  have h25 : (25 : ℝ) ^ ((25 : ℝ) / 2) = (5 : ℝ) ^ 25 := by
    rw [show (25 : ℝ) ^ ((25 : ℝ) / 2) = ((5 : ℝ) ^ (2 : ℝ)) ^ ((25 : ℝ) / 2) by norm_num,
      ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((25 : ℝ) / 2) = (25 : ℕ) by norm_num, Real.rpow_natCast]
  have hs25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpow25 : ((25 : ℝ) / Real.exp 1) ^ ((25 : ℝ) / 2) * Real.exp (Real.sqrt 25) =
      (5 : ℝ) ^ 25 / (Real.exp 1 ^ 7 * Real.exp (1 / 2)) := by
    rw [Real.div_rpow (by norm_num) (Real.exp_pos 1).le, h25, hs25,
      ← Real.exp_mul 1 ((25 : ℝ) / 2), one_mul,
      show (5 : ℝ) = (25 : ℝ) / 2 - (7 + 1 / 2) by norm_num, Real.exp_sub, Real.exp_add,
      show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    field_simp [(Real.exp_pos _).ne']
  have hs2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have heh : Real.exp (1 / 2) < 165 / 100 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9]
  have hden_pos : 0 < Real.sqrt 2 * (Real.exp 1 ^ 7 * Real.exp (1 / 2)) := by positivity
  have h7 : Real.exp 1 ^ 7 < (272 / 100 : ℝ) ^ 7 := pow_lt_pow_left₀
    (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
  have hden_ub : Real.sqrt 2 * (Real.exp 1 ^ 7 * Real.exp (1 / 2)) <
      (142 / 100 : ℝ) * ((272 / 100 : ℝ) ^ 7 * (165 / 100 : ℝ)) := by gcongr
  have hnum : (95680443760576 : ℝ) *
      ((142 / 100 : ℝ) * ((272 / 100 : ℝ) ^ 7 * (165 / 100 : ℝ))) ≤
      (9 / 10 : ℝ) * (5 : ℝ) ^ 25 := by norm_num
  rw [mul_assoc, hpow25, show (Real.sqrt 2)⁻¹ * ((5 : ℝ) ^ 25 /
      (Real.exp 1 ^ 7 * Real.exp (1 / 2))) =
    (5 : ℝ) ^ 25 / (Real.sqrt 2 * (Real.exp 1 ^ 7 * Real.exp (1 / 2))) by ring,
    ← mul_div_assoc, le_div_iff₀ hden_pos]
  nlinarith

private lemma invCount_26_le : (invCount 26 : ℝ) ≤ (9 / 10 : ℝ) * mwTwoScaled 26 := by
  have hinv : invCount 26 = 532985208200576 := by decide
  rw [hinv, mwTwoScaled]; norm_num
  have hexp26 : (271 / 100 : ℝ) ^ 5 * (109 / 100 : ℝ) ≤ Real.exp (Real.sqrt 26) := by
    have h2 : Real.exp (509 / 100 : ℝ) = Real.exp 1 ^ 5 * Real.exp (9 / 100) := by
      rw [show (509 / 100 : ℝ) = (5 : ℕ) * 1 + (9 / 100 : ℝ) by norm_num,
        Real.exp_add, Real.exp_nat_mul]
    have h3 : (271 / 100 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
    exact (mul_le_mul h3 (by linarith [Real.add_one_le_exp (9 / 100 : ℝ)]) (by norm_num)
      (by positivity)).trans (h2 ▸ Real.exp_le_exp.mpr
        ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)))
  have hs2 : Real.sqrt 2 < 142 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden_pos : 0 < Real.sqrt 2 * Real.exp 1 ^ 13 := by positivity
  have h13 : Real.exp 1 ^ 13 < (272 / 100 : ℝ) ^ 13 := pow_lt_pow_left₀
    (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by decide)
  have hden_ub : Real.sqrt 2 * Real.exp 1 ^ 13 < (142 / 100 : ℝ) * (272 / 100 : ℝ) ^ 13 := by gcongr
  have hnum : (532985208200576 : ℝ) * ((142 / 100 : ℝ) * (272 / 100 : ℝ) ^ 13) ≤
      (9 / 10 : ℝ) * ((26 : ℝ) ^ 13 * ((271 / 100 : ℝ) ^ 5 * (109 / 100 : ℝ))) := by norm_num
  rw [div_pow, show (Real.sqrt 2)⁻¹ * ((26 : ℝ) ^ 13 / Real.exp 1 ^ 13) * Real.exp (Real.sqrt 26) =
    (26 : ℝ) ^ 13 * Real.exp (Real.sqrt 26) / (Real.sqrt 2 * Real.exp 1 ^ 13) by ring,
    ← mul_div_assoc, le_div_iff₀ hden_pos]
  calc (532985208200576 : ℝ) * (Real.sqrt 2 * Real.exp 1 ^ 13)
    _ ≤ (532985208200576 : ℝ) * ((142 / 100 : ℝ) * (272 / 100 : ℝ) ^ 13) := by gcongr
    _ ≤ (9 / 10 : ℝ) * ((26 : ℝ) ^ 13 * ((271 / 100 : ℝ) ^ 5 * (109 / 100 : ℝ))) := hnum
    _ ≤ (9 / 10 : ℝ) * ((26 : ℝ) ^ 13 * Real.exp (Real.sqrt 26)) := by gcongr

private lemma invCount_le_mwTwoScaled {n : ℕ} (hn : 25 ≤ n) :
    (invCount n : ℝ) ≤ (9 / 10 : ℝ) * mwTwoScaled n := by
  have hpair : ∀ k : ℕ, (invCount (25 + k) : ℝ) ≤ (9 / 10 : ℝ) * mwTwoScaled (25 + k) ∧
      (invCount (25 + k + 1) : ℝ) ≤ (9 / 10 : ℝ) * mwTwoScaled (25 + k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨invCount_25_le, invCount_26_le⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : invCount (25 + (k + 1) + 1) =
          invCount (25 + k + 1) + (25 + k + 1) * invCount (25 + k) := by
        simpa [Nat.add_assoc] using invCount_add_two (25 + k)
      have hstep := mwTwoScaled_step_le (n := 25 + (k + 1) + 1) (by omega)
      simp only [show 25 + (k + 1) + 1 - 1 = 25 + k + 1 by omega,
        show 25 + (k + 1) + 1 - 2 = 25 + k by omega] at hstep
      have hcast : ((25 + k + 1 : ℕ) : ℝ) = (25 : ℝ) + k + 1 := by push_cast; ring
      rw [hrec]; push_cast; nlinarith [ih.1, ih.2, hstep, hcast]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (hpair k).1

/-- Pointwise upper bound on the ratio $\rho_2(n) / \mathrm{moserWymanRHS}(2, n)$: for all
$n \ge 25$, $\rho_2(n) / \mathrm{moserWymanRHS}(2, n) < 9 / 10$. -/
theorem primeOrderProp_two_div_moserWymanRHS_lt {n : ℕ} (hn : 25 ≤ n) :
    (primeOrderProp 2 n : ℝ) / moserWymanRHS 2 n < 9 / 10 := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hmw_pos : 0 < moserWymanRHS 2 n := by
    have := mwTwoScaled_pos (n := n) (by omega)
    rw [← factorial_mul_moserWymanRHS_two] at this
    exact pos_of_mul_pos_right this hfac_pos.le
  have hlt_div : (primeOrderProp 2 n : ℝ) < (divPrimeOrderProp 2 n : ℝ) := by
    rw [divPrimeOrderProp_eq_inv_factorial_add_primeOrderProp Nat.prime_two n]
    push_cast; linarith [inv_pos.mpr hfac_pos]
  have hle_b : (primeOrderProp 2 n : ℝ) * (n.factorial : ℝ) <
      (9 / 10 : ℝ) * ((n.factorial : ℝ) * moserWymanRHS 2 n) :=
    calc (primeOrderProp 2 n : ℝ) * (n.factorial : ℝ)
      _ < (divPrimeOrderProp 2 n : ℝ) * (n.factorial : ℝ) :=
        mul_lt_mul_of_pos_right hlt_div hfac_pos
      _ = (invCount n : ℝ) := divPrimeOrderProp_two_mul_factorial n
      _ ≤ (9 / 10 : ℝ) * mwTwoScaled n := invCount_le_mwTwoScaled hn
      _ = (9 / 10 : ℝ) * ((n.factorial : ℝ) * moserWymanRHS 2 n) := by
        rw [factorial_mul_moserWymanRHS_two]
  rw [div_lt_iff₀ hmw_pos]; nlinarith

/-- Refutation of the Section 1.1 (`main.tex`, line 94) Moser–Wyman constant factor at $p = 2$:
$\rho_2(n) / \mathrm{moserWymanRHS}(2, n)$ does not converge to $1$ as $n \to \infty$ (it stays
strictly below $9 / 10$ for all $n \ge 25$ by `primeOrderProp_two_div_moserWymanRHS_lt`). -/
theorem not_tendsto_primeOrderProp_two_div_moserWymanRHS :
    ¬ Tendsto (fun n : ℕ ↦ (primeOrderProp 2 n : ℝ) / moserWymanRHS 2 n) atTop (𝓝 1) := by
  intro h
  obtain ⟨n, hn25, hratio⟩ := ((eventually_ge_atTop 25).and
    (h.eventually (Ioi_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1)))).exists
  linarith [primeOrderProp_two_div_moserWymanRHS_lt hn25]

/-- Disproof of the Section 1.1 (`main.tex`, line 94) Moser–Wyman asymptotic equivalence at
$p = 2$: $\rho_2(n) \not\sim \frac{1}{\sqrt{2}\, n!} (n/e)^{n/2} e^{\sqrt{n}}$. -/
theorem not_isEquivalent_primeOrderProp_two_moserWymanRHS :
    ¬ ((fun n : ℕ ↦ (primeOrderProp 2 n : ℝ)) ~[atTop] moserWymanRHS 2) := by
  intro heq
  have hz : ∀ᶠ n : ℕ in atTop, moserWymanRHS 2 n ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmw : 0 < (n.factorial : ℝ) * moserWymanRHS 2 n := by
      rw [factorial_mul_moserWymanRHS_two]; exact mwTwoScaled_pos hn
    exact (pos_of_mul_pos_right hmw hfac_pos.le).ne'
  exact not_tendsto_primeOrderProp_two_div_moserWymanRHS
    ((Asymptotics.isEquivalent_iff_tendsto_one hz).mp heq)

end Line94MoserWymanTwoErratum

end Papers.arxiv_2210_15355
