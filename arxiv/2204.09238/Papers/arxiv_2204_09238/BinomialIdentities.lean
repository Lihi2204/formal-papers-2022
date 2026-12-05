module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masaaki Suzuki, Anh T. Tran, "Genera and
   crossing numbers of $2$-bridge knots", arXiv:2204.09238 (v1),
   https://arxiv.org/abs/2204.09238. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial Identities for Genera of 2-Bridge Knots

This module formalizes the preliminary binomial identities and Lemmas 2.2 and 2.3 from Section 2
of Masaaki Suzuki and Anh T. Tran, *Genera and crossing numbers of $2$-bridge knots*
(`arXiv:2204.09238v1`), using only standard Lean axioms.

## Main results

* `choose_mul_choose_eq`, `sum_choose_eq_two_pow`, `sum_choose_even`, `sum_choose_odd`,
  `sum_mul_choose`, `sum_odd_mul_choose`, `sum_even_mul_choose`, `sum_half_even_mul_choose`:
  preliminary and parity-split binomial sum identities.
* `alphaSeq`, `betaSeq`: the binomial power sums $\alpha_n(x)$ and $\beta_n(x)$ and their coupled
  recurrence relations.
* `lemma_2_2_alpha`, `lemma_2_2_beta`, `lemma_2_2_alpha_two`, `lemma_2_2_beta_two`: closed forms
  for $\alpha_n(x)$, $\beta_n(x)$, and their evaluations at $x = 2$ (Lemma 2.2), together with
  integer-valued corollaries `three_mul_sum_alpha_two` and `three_mul_sum_beta_two`.
* `lemma_2_3_alpha`, `lemma_2_3_beta`: weighted binomial sums obtained by differentiating
  $\alpha_n(x)$ and $\beta_n(x)$ at $x = 2$ (Lemma 2.3).
-/

namespace Papers.arxiv_2204_09238

public section

/-! ### Preliminary and parity-split binomial identities -/

/-- Splitting a finite sum over `Finset.range (n + 1)` into even and odd indices. -/
private theorem sum_range_even_add_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f k =
      ∑ q ∈ Finset.range (n / 2 + 1), f (2 * q) +
        ∑ q ∈ Finset.range ((n + 1) / 2), f (2 * q + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : (2 * k) / 2 = k := by omega
      have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h3, Finset.sum_range_succ (fun q => f (2 * q + 1)) k, add_assoc]
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      have h3 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, h3]
      conv_rhs => rw [Finset.sum_range_succ]
      have h4 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [h4]
      abel

/-- Splitting an alternating integer sum over `Finset.range (n + 1)` into even minus odd parts. -/
private theorem alternating_sum_range_eq_even_sub_odd (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * f k =
      ∑ q ∈ Finset.range (n / 2 + 1), f (2 * q) -
        ∑ q ∈ Finset.range ((n + 1) / 2), f (2 * q + 1) := by
  rw [sum_range_even_add_odd (fun k => (-1 : ℤ) ^ k * f k) n]
  have he : ∀ q, (-1 : ℤ) ^ (2 * q) * f (2 * q) = f (2 * q) := by
    intro q
    rw [pow_mul]
    norm_num
  have ho : ∀ q, (-1 : ℤ) ^ (2 * q + 1) * f (2 * q + 1) = -f (2 * q + 1) := by
    intro q
    rw [pow_succ, pow_mul]
    norm_num
  simp_rw [he, ho, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- Product-of-binomials identity $\binom{a}{b}\binom{b}{c} = \binom{a}{c}\binom{a-c}{b-c}$. -/
theorem choose_mul_choose_eq (a b c : ℕ) (hcb : c ≤ b) :
    a.choose b * b.choose c = a.choose c * (a - c).choose (b - c) :=
  Nat.choose_mul hcb

/-- Sum of binomial coefficients $\sum_{q=0}^n \binom{n}{q} = 2^n$. -/
theorem sum_choose_eq_two_pow (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), n.choose q = 2 ^ n :=
  Nat.sum_range_choose n

/-- Sum of even-indexed binomial coefficients for $n \ge 1$. -/
theorem sum_choose_even (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.range (n / 2 + 1), n.choose (2 * q) = 2 ^ (n - 1) := by
  have hsum :
      (∑ q ∈ Finset.range (n / 2 + 1), (n.choose (2 * q) : ℤ)) +
        ∑ q ∈ Finset.range ((n + 1) / 2), (n.choose (2 * q + 1) : ℤ) = (2 : ℤ) ^ n := by
    rw [← sum_range_even_add_odd (fun k => (n.choose k : ℤ)) n]
    exact_mod_cast Nat.sum_range_choose n
  have halt :
      (∑ q ∈ Finset.range (n / 2 + 1), (n.choose (2 * q) : ℤ)) -
        ∑ q ∈ Finset.range ((n + 1) / 2), (n.choose (2 * q + 1) : ℤ) = 0 := by
    rw [← alternating_sum_range_eq_even_sub_odd (fun k => (n.choose k : ℤ)) n]
    exact Int.alternating_sum_range_choose_of_ne (by omega)
  have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ']
  have hev : (∑ q ∈ Finset.range (n / 2 + 1), (n.choose (2 * q) : ℤ)) = (2 : ℤ) ^ (n - 1) := by
    linarith
  exact_mod_cast hev

/-- Sum of odd-indexed binomial coefficients for $n \ge 1$. -/
theorem sum_choose_odd (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.range ((n + 1) / 2), n.choose (2 * q + 1) = 2 ^ (n - 1) := by
  have htot := sum_choose_eq_two_pow n
  rw [sum_range_even_add_odd (fun k => n.choose k) n, sum_choose_even n hn] at htot
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ', two_mul]
  omega

/-- Weighted sum of binomial coefficients $\sum_{q=0}^n q \binom{n}{q} = n 2^{n-1}$ for
$n \ge 1$. -/
theorem sum_mul_choose (n : ℕ) (hn : 1 ≤ n) :
    ∑ q ∈ Finset.range (n + 1), q * n.choose q = n * 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ']
  simp only [zero_mul, add_zero, Nat.add_sub_cancel]
  have hterm : ∀ q, (q + 1) * (m + 1).choose (q + 1) = (m + 1) * m.choose q := fun q => by
    rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  simp_rw [hterm, ← Finset.mul_sum, sum_choose_eq_two_pow]

/-- Weighted sum of odd-indexed binomial coefficients for $n \ge 2$. -/
theorem sum_odd_mul_choose (n : ℕ) (hn : 2 ≤ n) :
    ∑ q ∈ Finset.range ((n + 1) / 2), (2 * q + 1) * n.choose (2 * q + 1) = n * 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm : 1 ≤ m := by omega
  have hidx : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [hidx, hsub]
  have hterm : ∀ q, (2 * q + 1) * (m + 1).choose (2 * q + 1) = (m + 1) * m.choose (2 * q) := by
    intro q
    rw [mul_comm, ← Nat.add_one_mul_choose_eq]
  simp_rw [hterm, ← Finset.mul_sum, sum_choose_even m hm]

/-- Weighted sum of even-indexed binomial coefficients for $n \ge 2$. -/
theorem sum_even_mul_choose (n : ℕ) (hn : 2 ≤ n) :
    ∑ q ∈ Finset.range (n / 2 + 1), (2 * q) * n.choose (2 * q) = n * 2 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm : 1 ≤ m := by omega
  have hsub : m + 1 - 2 = m - 1 := by omega
  rw [Finset.sum_range_succ', hsub]
  simp only [mul_zero, zero_mul, add_zero]
  have hterm :
      ∀ q, 2 * (q + 1) * (m + 1).choose (2 * (q + 1)) = (m + 1) * m.choose (2 * q + 1) := by
    intro q
    have h2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
    rw [h2, mul_comm, ← Nat.add_one_mul_choose_eq]
  simp_rw [hterm, ← Finset.mul_sum, sum_choose_odd m hm]

/-- Half-weighted sum of even-indexed binomial coefficients in `ℕ` (multiplied by $2$) for
$n \ge 2$. -/
theorem two_mul_sum_half_even_mul_choose (n : ℕ) (hn : 2 ≤ n) :
    2 * ∑ q ∈ Finset.range (n / 2 + 1), q * n.choose (2 * q) = n * 2 ^ (n - 2) := by
  rw [Finset.mul_sum]
  have hterm : ∀ q, 2 * (q * n.choose (2 * q)) = (2 * q) * n.choose (2 * q) := fun q => by ring
  simp_rw [hterm]
  exact sum_even_mul_choose n hn

/-- Half-weighted sum of even-indexed binomial coefficients in `ℕ` for $n \ge 3$. -/
theorem sum_half_even_mul_choose (n : ℕ) (hn : 3 ≤ n) :
    ∑ q ∈ Finset.range (n / 2 + 1), q * n.choose (2 * q) = n * 2 ^ (n - 3) := by
  have h2 := two_mul_sum_half_even_mul_choose n (by omega)
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    have : n - 2 = (n - 3) + 1 := by omega
    rw [this, pow_succ']
  have hmul : 2 * ∑ q ∈ Finset.range (n / 2 + 1), q * n.choose (2 * q) = 2 * (n * 2 ^ (n - 3)) := by
    rw [h2, hpow]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- Half-weighted sum of even-indexed binomial coefficients in `ℝ` for $n \ge 2$. -/
theorem sum_half_even_mul_choose_real (n : ℕ) (hn : 2 ≤ n) :
    ∑ q ∈ Finset.range (n / 2 + 1), (q : ℝ) * (n.choose (2 * q) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ (n - 2) / 2 := by
  have hnat :
      (2 : ℝ) * ∑ q ∈ Finset.range (n / 2 + 1), (q : ℝ) * (n.choose (2 * q) : ℝ) =
        (n : ℝ) * (2 : ℝ) ^ (n - 2) := by
    exact_mod_cast two_mul_sum_half_even_mul_choose n hn
  linarith

/-! ### Coupled binomial power sums $\alpha_n(x)$ and $\beta_n(x)$ -/

/-- The binomial power sum $\alpha_n(x) = \sum_{q=0}^{n-1} x^q \binom{2n-1-q}{q}$. -/
def alphaSeq (x : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Finset.range n, x ^ q * ((2 * n - 1 - q).choose q : ℝ)

/-- The binomial power sum $\beta_n(x) = \sum_{q=0}^{n} x^q \binom{2n-q}{q}$. -/
def betaSeq (x : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Finset.range (n + 1), x ^ q * ((2 * n - q).choose q : ℝ)

/-- Definitional formula for `alphaSeq`. -/
theorem alphaSeq_def (x : ℝ) (n : ℕ) :
    alphaSeq x n = ∑ q ∈ Finset.range n, x ^ q * ((2 * n - 1 - q).choose q : ℝ) := by
  rfl

/-- Definitional formula for `betaSeq`. -/
theorem betaSeq_def (x : ℝ) (n : ℕ) :
    betaSeq x n = ∑ q ∈ Finset.range (n + 1), x ^ q * ((2 * n - q).choose q : ℝ) := by
  rfl

/-- Base value $\alpha_0(x) = 0$. -/
@[simp]
theorem alphaSeq_zero (x : ℝ) : alphaSeq x 0 = 0 := by
  simp [alphaSeq_def]

/-- Base value $\alpha_1(x) = 1$. -/
@[simp]
theorem alphaSeq_one (x : ℝ) : alphaSeq x 1 = 1 := by
  simp [alphaSeq_def]

/-- Base value $\beta_0(x) = 1$. -/
@[simp]
theorem betaSeq_zero (x : ℝ) : betaSeq x 0 = 1 := by
  simp [betaSeq_def]

/-- First coupled recurrence: $\alpha_{n+1}(x) - \beta_n(x) = x \alpha_n(x)$. -/
theorem alphaSeq_succ_sub_betaSeq (x : ℝ) (n : ℕ) :
    alphaSeq x (n + 1) - betaSeq x n = x * alphaSeq x n := by
  rw [alphaSeq_def, betaSeq_def, alphaSeq_def, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self,
    add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have h1 : 2 * (n + 1) - 1 - (q + 1) = (2 * n - 1 - q) + 1 := by omega
  have h2 : 2 * n - (q + 1) = 2 * n - 1 - q := by omega
  rw [h1, h2, Nat.choose_succ_succ]
  push_cast
  ring

/-- Expression for $\beta_n(x)$ in terms of $\alpha_{n+1}(x)$ and $\alpha_n(x)$. -/
theorem betaSeq_eq_alphaSeq_succ_sub (x : ℝ) (n : ℕ) :
    betaSeq x n = alphaSeq x (n + 1) - x * alphaSeq x n := by
  linarith [alphaSeq_succ_sub_betaSeq x n]

/-- Second coupled recurrence (shifted): $\beta_{n+1}(x) - \alpha_{n+1}(x) = x \beta_n(x)$. -/
theorem betaSeq_succ_sub_alphaSeq_succ (x : ℝ) (n : ℕ) :
    betaSeq x (n + 1) - alphaSeq x (n + 1) = x * betaSeq x n := by
  rw [betaSeq_def, alphaSeq_def, betaSeq_def]
  have hpad :
      ∑ q ∈ Finset.range (n + 1), x ^ q * ((2 * (n + 1) - 1 - q).choose q : ℝ) =
        ∑ q ∈ Finset.range (n + 2), x ^ q * ((2 * (n + 1) - 1 - q).choose q : ℝ) := by
    conv_rhs => rw [Finset.sum_range_succ]
    have hlt : 2 * (n + 1) - 1 - (n + 1) < n + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hpad, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_self,
    add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Finset.mem_range] at hq
  have h1 : 2 * (n + 1) - (q + 1) = (2 * n - q) + 1 := by omega
  have h2 : 2 * (n + 1) - 1 - (q + 1) = 2 * n - q := by omega
  rw [h1, h2, Nat.choose_succ_succ]
  push_cast
  ring

/-- Second coupled recurrence for $n \ge 1$: $\beta_n(x) - \alpha_n(x) = x \beta_{n-1}(x)$. -/
theorem betaSeq_sub_alphaSeq (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    betaSeq x n - alphaSeq x n = x * betaSeq x (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using betaSeq_succ_sub_alphaSeq_succ x m

/-- Second-order linear recurrence satisfied by $\alpha_n(x)$. -/
theorem alphaSeq_recurrence (x : ℝ) (n : ℕ) :
    alphaSeq x (n + 2) - (2 * x + 1) * alphaSeq x (n + 1) + x ^ 2 * alphaSeq x n = 0 := by
  have h1 := betaSeq_eq_alphaSeq_succ_sub x (n + 1)
  have h2 := betaSeq_eq_alphaSeq_succ_sub x n
  have h3 := betaSeq_succ_sub_alphaSeq_succ x n
  calc
    alphaSeq x (n + 2) - (2 * x + 1) * alphaSeq x (n + 1) + x ^ 2 * alphaSeq x n
      = (alphaSeq x (n + 2) - x * alphaSeq x (n + 1)) - alphaSeq x (n + 1) -
          x * (alphaSeq x (n + 1) - x * alphaSeq x n) := by ring
    _ = betaSeq x (n + 1) - alphaSeq x (n + 1) - x * betaSeq x n := by rw [← h1, ← h2]
    _ = 0 := by linarith

/-! ### Closed forms for $\alpha_n(x)$ and $\beta_n(x)$ -/

/-- Closed form for the sequence $\alpha_n(x)$ when $4x + 1 > 0$. -/
private theorem alphaSeq_closed_form (n : ℕ) {x : ℝ} (hx : 0 < 4 * x + 1) :
    alphaSeq x n =
      (((2 * x + 1 + Real.sqrt (4 * x + 1)) / 2) ^ n -
        ((2 * x + 1 - Real.sqrt (4 * x + 1)) / 2) ^ n) / Real.sqrt (4 * x + 1) := by
  set s := Real.sqrt (4 * x + 1)
  set a := (2 * x + 1 + s) / 2
  set b := (2 * x + 1 - s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 4 * x + 1 := Real.sq_sqrt hx.le
  have ha_sq : a ^ 2 = (2 * x + 1) * a - x ^ 2 := by
    have : a ^ 2 - ((2 * x + 1) * a - x ^ 2) = (s ^ 2 - (4 * x + 1)) / 4 := by
      simp only [a]; ring
    linarith
  have hb_sq : b ^ 2 = (2 * x + 1) * b - x ^ 2 := by
    have : b ^ 2 - ((2 * x + 1) * b - x ^ 2) = (s ^ 2 - (4 * x + 1)) / 4 := by
      simp only [b]; ring
    linarith
  induction n using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [alphaSeq_one]
    have hab : a - b = s := by simp only [a, b]; ring
    rw [pow_one, pow_one, hab, div_self hs_ne]
  | more k ih0 ih1 =>
    have hrec := alphaSeq_recurrence x k
    have hstep : alphaSeq x (k + 2) = (2 * x + 1) * alphaSeq x (k + 1) - x ^ 2 * alphaSeq x k := by
      linarith
    rw [hstep, ih1, ih0]
    have ha_pow : a ^ (k + 2) = (2 * x + 1) * a ^ (k + 1) - x ^ 2 * a ^ k := by
      calc
        a ^ (k + 2) = a ^ 2 * a ^ k := by ring
        _ = ((2 * x + 1) * a - x ^ 2) * a ^ k := by rw [ha_sq]
        _ = (2 * x + 1) * a ^ (k + 1) - x ^ 2 * a ^ k := by ring
    have hb_pow : b ^ (k + 2) = (2 * x + 1) * b ^ (k + 1) - x ^ 2 * b ^ k := by
      calc
        b ^ (k + 2) = b ^ 2 * b ^ k := by ring
        _ = ((2 * x + 1) * b - x ^ 2) * b ^ k := by rw [hb_sq]
        _ = (2 * x + 1) * b ^ (k + 1) - x ^ 2 * b ^ k := by ring
    rw [ha_pow, hb_pow]
    ring

/-- Closed form for the binomial sum $\sum_{q=0}^{n-1} x^q \binom{2n-1-q}{q}$ when $4x + 1 > 0$. -/
theorem lemma_2_2_alpha (n : ℕ) {x : ℝ} (hx : 0 < 4 * x + 1) :
    ∑ q ∈ Finset.range n, x ^ q * ((2 * n - 1 - q).choose q : ℝ) =
      (((2 * x + 1 + Real.sqrt (4 * x + 1)) / 2) ^ n -
        ((2 * x + 1 - Real.sqrt (4 * x + 1)) / 2) ^ n) / Real.sqrt (4 * x + 1) := by
  rw [← alphaSeq_def]
  exact alphaSeq_closed_form n hx

/-- Closed form for the binomial sum $\sum_{q=0}^n x^q \binom{2n-q}{q}$ when $4x + 1 > 0$. -/
theorem lemma_2_2_beta (n : ℕ) {x : ℝ} (hx : 0 < 4 * x + 1) :
    ∑ q ∈ Finset.range (n + 1), x ^ q * ((2 * n - q).choose q : ℝ) =
      (((Real.sqrt (4 * x + 1) + 1) / 2) *
          ((2 * x + 1 + Real.sqrt (4 * x + 1)) / 2) ^ n +
        ((Real.sqrt (4 * x + 1) - 1) / 2) *
          ((2 * x + 1 - Real.sqrt (4 * x + 1)) / 2) ^ n) / Real.sqrt (4 * x + 1) := by
  rw [← betaSeq_def, betaSeq_eq_alphaSeq_succ_sub, alphaSeq_closed_form (n + 1) hx,
    alphaSeq_closed_form n hx]
  set s := Real.sqrt (4 * x + 1)
  set a := (2 * x + 1 + s) / 2
  set b := (2 * x + 1 - s) / 2
  have ha : a - x = (s + 1) / 2 := by simp only [a]; ring
  have hb : -(b - x) = (s - 1) / 2 := by simp only [b]; ring
  calc
    (a ^ (n + 1) - b ^ (n + 1)) / s - x * ((a ^ n - b ^ n) / s)
      = ((a - x) * a ^ n + (-(b - x)) * b ^ n) / s := by ring
    _ = ((s + 1) / 2 * a ^ n + (s - 1) / 2 * b ^ n) / s := by rw [ha, hb]

/-- Evaluation of $\sum_{q=0}^{n-1} 2^q \binom{2n-1-q}{q} = (4^n - 1) / 3$. -/
theorem lemma_2_2_alpha_two (n : ℕ) :
    ∑ q ∈ Finset.range n, (2 : ℝ) ^ q * ((2 * n - 1 - q).choose q : ℝ) =
      ((4 : ℝ) ^ n - 1) / 3 := by
  have h := lemma_2_2_alpha n (x := 2) (by norm_num)
  have hsqrt : Real.sqrt (4 * (2 : ℝ) + 1) = 3 := by
    rw [show (4 * (2 : ℝ) + 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  convert h using 1
  norm_num

/-- Evaluation of $\sum_{q=0}^{n} 2^q \binom{2n-q}{q} = (2 \cdot 4^n + 1) / 3$. -/
theorem lemma_2_2_beta_two (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), (2 : ℝ) ^ q * ((2 * n - q).choose q : ℝ) =
      (2 * (4 : ℝ) ^ n + 1) / 3 := by
  have h := lemma_2_2_beta n (x := 2) (by norm_num)
  have hsqrt : Real.sqrt (4 * (2 : ℝ) + 1) = 3 := by
    rw [show (4 * (2 : ℝ) + 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at h
  convert h using 1
  norm_num

/-- Natural-number identity $3 \sum_{q=0}^{n-1} 2^q \binom{2n-1-q}{q} = 4^n - 1$. -/
theorem three_mul_sum_alpha_two (n : ℕ) :
    3 * ∑ q ∈ Finset.range n, 2 ^ q * (2 * n - 1 - q).choose q = 4 ^ n - 1 := by
  have hreal := lemma_2_2_alpha_two n
  have hmul :
      (3 : ℝ) * ∑ q ∈ Finset.range n, (2 : ℝ) ^ q * ((2 * n - 1 - q).choose q : ℝ) + 1 =
        (4 : ℝ) ^ n := by
    linarith
  have hnat : 3 * ∑ q ∈ Finset.range n, 2 ^ q * (2 * n - 1 - q).choose q + 1 = 4 ^ n := by
    exact_mod_cast hmul
  omega

/-- Natural-number identity $3 \sum_{q=0}^{n} 2^q \binom{2n-q}{q} = 2 \cdot 4^n + 1$. -/
theorem three_mul_sum_beta_two (n : ℕ) :
    3 * ∑ q ∈ Finset.range (n + 1), 2 ^ q * (2 * n - q).choose q = 2 * 4 ^ n + 1 := by
  have hreal := lemma_2_2_beta_two n
  have hmul :
      (3 : ℝ) * ∑ q ∈ Finset.range (n + 1), (2 : ℝ) ^ q * ((2 * n - q).choose q : ℝ) =
        2 * (4 : ℝ) ^ n + 1 := by
    linarith
  exact_mod_cast hmul

/-! ### Differentiated binomial sums at $x = 2$ -/

/-- Derivative of the polynomial sum `alphaSeq · n` at `x = 2`. -/
private theorem hasDerivAt_alphaSeq_sum (n : ℕ) :
    HasDerivAt (fun x => alphaSeq x n)
      (∑ q ∈ Finset.range n,
        (q : ℝ) * (2 : ℝ) ^ (q - 1) * ((2 * n - 1 - q).choose q : ℝ)) 2 := by
  have hfun :
      (fun x => alphaSeq x n) =
        fun x => ∑ q ∈ Finset.range n, x ^ q * ((2 * n - 1 - q).choose q : ℝ) := by
    funext x
    exact alphaSeq_def x n
  rw [hfun]
  simpa using
    (HasDerivAt.fun_sum (u := Finset.range n) fun q _ =>
      (hasDerivAt_pow q (2 : ℝ)).mul_const ((2 * n - 1 - q).choose q : ℝ))

/-- Derivative of the polynomial sum `betaSeq · n` at `x = 2`. -/
private theorem hasDerivAt_betaSeq_sum (n : ℕ) :
    HasDerivAt (fun x => betaSeq x n)
      (∑ q ∈ Finset.range (n + 1),
        (q : ℝ) * (2 : ℝ) ^ (q - 1) * ((2 * n - q).choose q : ℝ)) 2 := by
  have hfun :
      (fun x => betaSeq x n) =
        fun x => ∑ q ∈ Finset.range (n + 1), x ^ q * ((2 * n - q).choose q : ℝ) := by
    funext x
    exact betaSeq_def x n
  rw [hfun]
  simpa using
    (HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun q _ =>
      (hasDerivAt_pow q (2 : ℝ)).mul_const ((2 * n - q).choose q : ℝ))

/-- Derivative of `alphaSeq · n` at `x = 2` computed from its closed form. -/
private theorem hasDerivAt_alphaSeq_closed (n : ℕ) :
    HasDerivAt (fun x => alphaSeq x n)
      ((((4 : ℝ) ^ n - 1) * (3 * (n : ℝ) - 2) - 3 * (n : ℝ)) / 27) 2 := by
  let s : ℝ → ℝ := fun x => Real.sqrt (4 * x + 1)
  let a : ℝ → ℝ := fun x => (2 * x + 1 + s x) / 2
  let b : ℝ → ℝ := fun x => (2 * x + 1 - s x) / 2
  have hs2 : s 2 = 3 := by
    simp only [s]
    rw [show (4 * (2 : ℝ) + 1 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha2 : a 2 = 4 := by simp only [a, hs2]; norm_num
  have hb2 : b 2 = 1 := by simp only [b, hs2]; norm_num
  have hlin : HasDerivAt (fun x : ℝ => 4 * x + 1) 4 2 := by
    simpa using ((hasDerivAt_id (2 : ℝ)).const_mul 4).add_const (1 : ℝ)
  have hs_deriv : HasDerivAt s (2 / 3) 2 := by
    have h1 : HasDerivAt s (1 / (2 * Real.sqrt (4 * (2 : ℝ) + 1)) * 4) 2 :=
      (Real.hasDerivAt_sqrt (x := 4 * (2 : ℝ) + 1) (by norm_num)).comp 2 hlin
    convert h1 using 1
    rw [show Real.sqrt (4 * (2 : ℝ) + 1) = 3 from hs2]
    ring
  have h2x1 : HasDerivAt (fun x : ℝ => 2 * x + 1) 2 2 := by
    simpa using ((hasDerivAt_id (2 : ℝ)).const_mul 2).add_const (1 : ℝ)
  have ha_deriv : HasDerivAt a (4 / 3) 2 := by
    have h1 : HasDerivAt a ((2 + 2 / 3) / 2) 2 := (h2x1.fun_add hs_deriv).div_const 2
    convert h1 using 1
    ring
  have hb_deriv : HasDerivAt b (2 / 3) 2 := by
    have h1 : HasDerivAt b ((2 - 2 / 3) / 2) 2 := (h2x1.fun_sub hs_deriv).div_const 2
    convert h1 using 1
    ring
  have han : HasDerivAt (fun x => a x ^ n) ((n : ℝ) * (4 : ℝ) ^ (n - 1) * (4 / 3)) 2 := by
    have h1 := ha_deriv.pow n
    rw [ha2] at h1
    exact h1
  have hbn : HasDerivAt (fun x => b x ^ n) ((n : ℝ) * (1 : ℝ) ^ (n - 1) * (2 / 3)) 2 := by
    have h1 := hb_deriv.pow n
    rw [hb2] at h1
    exact h1
  have hdiv := (han.fun_sub hbn).fun_div hs_deriv (by rw [hs2]; norm_num)
  have heq : (fun x => alphaSeq x n) =ᶠ[nhds (2 : ℝ)] (fun x => (a x ^ n - b x ^ n) / s x) := by
    have hopen : IsOpen {x : ℝ | 0 < 4 * x + 1} :=
      isOpen_lt continuous_const ((continuous_const.mul continuous_id).add continuous_const)
    have hmem : {x : ℝ | 0 < 4 * x + 1} ∈ nhds (2 : ℝ) :=
      hopen.mem_nhds (by norm_num)
    exact Filter.eventually_of_mem hmem fun x hx => alphaSeq_closed_form n hx
  have hfinal := hdiv.congr_of_eventuallyEq heq
  convert hfinal using 1
  rw [ha2, hb2, hs2, one_pow, one_pow]
  cases n with
  | zero =>
    simp
  | succ m =>
    have hpow : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hpow]
    ring

/-- Weighted binomial sum $\sum_{q=0}^{n-1} q 2^q \binom{2n-1-q}{q}$. -/
theorem lemma_2_3_alpha (n : ℕ) :
    ∑ q ∈ Finset.range n, (q : ℝ) * (2 : ℝ) ^ q * ((2 * n - 1 - q).choose q : ℝ) =
      (2 / 27 : ℝ) * (((4 : ℝ) ^ n - 1) * (3 * (n : ℝ) - 2) - 3 * (n : ℝ)) := by
  have heq := (hasDerivAt_alphaSeq_sum n).unique (hasDerivAt_alphaSeq_closed n)
  have hmul :
      ∑ q ∈ Finset.range n, (q : ℝ) * (2 : ℝ) ^ q * ((2 * n - 1 - q).choose q : ℝ) =
        2 * ∑ q ∈ Finset.range n,
          (q : ℝ) * (2 : ℝ) ^ (q - 1) * ((2 * n - 1 - q).choose q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases q with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [hmul, heq]
  ring

/-- Weighted binomial sum $\sum_{q=0}^{n} q 2^q \binom{2n-q}{q}$. -/
theorem lemma_2_3_beta (n : ℕ) :
    ∑ q ∈ Finset.range (n + 1), (q : ℝ) * (2 : ℝ) ^ q * ((2 * n - q).choose q : ℝ) =
      (2 / 27 : ℝ) * (((4 : ℝ) ^ n - 1) * (6 * (n : ℝ) - 1) + 12 * (n : ℝ)) := by
  have hrel : (fun x => betaSeq x n) = fun x => alphaSeq x (n + 1) - x * alphaSeq x n := by
    funext x
    exact betaSeq_eq_alphaSeq_succ_sub x n
  have hmul_deriv := (hasDerivAt_id' (2 : ℝ)).fun_mul (hasDerivAt_alphaSeq_closed n)
  have hbeta_deriv := (hasDerivAt_alphaSeq_closed (n + 1)).fun_sub hmul_deriv
  rw [← hrel] at hbeta_deriv
  have heq := (hasDerivAt_betaSeq_sum n).unique hbeta_deriv
  have hval : alphaSeq 2 n = ((4 : ℝ) ^ n - 1) / 3 := by
    rw [alphaSeq_def]
    exact lemma_2_2_alpha_two n
  rw [hval] at heq
  have hmul :
      ∑ q ∈ Finset.range (n + 1), (q : ℝ) * (2 : ℝ) ^ q * ((2 * n - q).choose q : ℝ) =
        2 * ∑ q ∈ Finset.range (n + 1),
          (q : ℝ) * (2 : ℝ) ^ (q - 1) * ((2 * n - q).choose q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases q with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  rw [hmul, heq]
  push_cast
  have hpow : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
  rw [hpow]
  ring

end

end Papers.arxiv_2204_09238
