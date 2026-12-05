module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Sharp
   Indistinguishability Bounds from Non-Uniform Approximations", lipics-stacs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2022_59.SymmetrizationDuality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Indistinguishability Upper Bounds and Weight-Test Lower Bound

This module formalizes Section 7 and Section 8 (Lemma 17, Theorem 18, Theorem 1, and Theorem 19)
of the paper:
- **Bound function** (`boundFun`, `gameFactor`) and sharp Stirling comparisons
  (`sqrt_factorial_ratio_le_boundFun`, `boundFun_le_sqrt_factorial_ratio`).
- **Lemma 17** (`lemma17_weightTest_upper`): upper bound on the distinguishing advantage of $Q_w$.
- **Theorem 18 / Theorem 1** (`theorem18_upper_bound`, `theorem1_upper_bound`): upper bound on the
  statistical distance between $k$-wise marginals of symmetric $(k - 1)$-wise indistinguishable
  distributions.
- **Theorem 19** (`theorem19_lower_bound_weightTest`): lower bound via the weight test $Q_{k/2}$,
  using LP duality (`claim12_lp_duality`) and discrete monomial approximation hardness
  (`corollary9_monomial_hardness`).

The sharp constant-$1$ lower bound (**Theorem 2**) is formalized in `SharpLowerBound.lean`.
-/

public section

namespace Papers.lipics_stacs_2022_59

open Finset Polynomial
open Cslib Cslib.BitString
open scoped BigOperators Cslib.Probability.PMF Nat NNReal

/-! ### Main bound function $B(n, k)$ and Stirling comparisons -/

/-- The central indistinguishability bound function of Theorems 1 and 2:
$$B(n, k) = \frac{(n - k)^{(n - k)/2} (n + k)^{(n + k)/2}}{2^k n^n}.$$ -/
@[expose] noncomputable def boundFun (n k : ℕ) : ℝ :=
  (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
      ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) /
    ((2 : ℝ) ^ k * (n : ℝ) ^ n)

/-- The asymptotic per-bit factor $g(x) = \frac{(1 - x)^{(1 - x)/2} (1 + x)^{(1 + x)/2}}{2^x}$
for $x \in [0, 1)$, satisfying $B(n, k) = g(k / n)^n$. -/
@[expose] noncomputable def gameFactor (x : ℝ) : ℝ :=
  ((1 - x) ^ ((1 - x) / 2) * (1 + x) ^ ((1 + x) / 2)) / (2 : ℝ) ^ x

lemma boundFun_formula (n k : ℕ) :
    boundFun n k =
      (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
          ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) /
        ((2 : ℝ) ^ k * (n : ℝ) ^ n) := rfl

lemma gameFactor_formula (x : ℝ) :
    gameFactor x = ((1 - x) ^ ((1 - x) / 2) * (1 + x) ^ ((1 + x) / 2)) / (2 : ℝ) ^ x := rfl

theorem boundFun_zero {n : ℕ} (hn : 0 < n) : boundFun n 0 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  simp only [boundFun, Nat.sub_zero, Nat.add_zero, pow_zero, one_mul]
  rw [← Real.rpow_add hn_pos, add_halves, Real.rpow_natCast, div_self (pow_ne_zero n hn_pos.ne')]

theorem boundFun_pos {n k : ℕ} (hkn : k < n) : 0 < boundFun n k := by
  have h1 : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have h2 : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k)
  have h3 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold boundFun
  positivity

theorem gameFactor_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 0 < gameFactor x := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 + x := by linarith
  unfold gameFactor
  positivity

/-- Exact scaling identity $B(n, k) = g(k / n)^n$ for $k < n$. -/
theorem boundFun_eq_gameFactor_pow {n k : ℕ} (hkn : k < n) :
    boundFun n k = (gameFactor ((k : ℝ) / (n : ℝ))) ^ n := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hnpk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + k)
  have h1m : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn.le]; field_simp
  have h1p : 1 + (k : ℝ) / (n : ℝ) = ((n + k : ℕ) : ℝ) / (n : ℝ) := by
    push_cast; field_simp
  have h1m_pos : 0 < 1 - (k : ℝ) / (n : ℝ) := by rw [h1m]; positivity
  have h1p_pos : 0 < 1 + (k : ℝ) / (n : ℝ) := by rw [h1p]; positivity
  simp only [gameFactor, boundFun]
  conv_rhs =>
    rw [div_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul h1m_pos.le, ← Real.rpow_mul h1p_pos.le,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have he1 : (1 - (k : ℝ) / (n : ℝ)) / 2 * (n : ℝ) = ((n - k : ℕ) : ℝ) / 2 := by
    rw [h1m]; field_simp
  have he2 : (1 + (k : ℝ) / (n : ℝ)) / 2 * (n : ℝ) = ((n + k : ℕ) : ℝ) / 2 := by
    rw [h1p]; field_simp
  have he3 : (k : ℝ) / (n : ℝ) * (n : ℝ) = (k : ℝ) := by field_simp
  rw [he1, he2, he3, Real.rpow_natCast, h1m, h1p,
    Real.div_rpow hnk_pos.le hn_pos.le, Real.div_rpow hnpk_pos.le hn_pos.le]
  have hden : (n : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) * (n : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) =
      (n : ℝ) ^ n := by
    rw [← Real.rpow_add hn_pos]
    have hsum : ((n - k : ℕ) : ℝ) / 2 + ((n + k : ℕ) : ℝ) / 2 = (n : ℝ) := by
      rw [Nat.cast_sub hkn.le]; push_cast; ring
    rw [hsum, Real.rpow_natCast]
  rw [div_mul_div_comm, hden, div_div, mul_comm ((n : ℝ) ^ n)]

/-- Explicit Stirling upper bound for the factorial ratio:
$$\frac{\sqrt{(n - k)! (n + k)!}}{2^k n!} \le 2 B(n, k)$$
for all $k < n$. -/
theorem sqrt_factorial_ratio_le_boundFun {n k : ℕ} (hkn : k < n) :
    Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ)) ≤
      2 * boundFun n k := by
  have hn : 0 < n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnpk1 : 1 ≤ n + k := by omega
  have h1 := factorial_le_stirling_explicit hnk1
  have h2 := factorial_le_stirling_explicit hnpk1
  have h3 := Stirling.le_factorial_stirling n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk1
  have hnpk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast hnpk1
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hprod_le :
      ((n - k)! : ℝ) * ((n + k)! : ℝ) ≤
        (Real.exp 1 ^ 2 * Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)) *
          (((n - k : ℕ) : ℝ) ^ (n - k) * ((n + k : ℕ) : ℝ) ^ (n + k))) /
        Real.exp 1 ^ (2 * n) := by
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    refine hmul.trans_eq ?_
    rw [div_pow, div_pow, Real.sqrt_mul hnk_pos.le]
    have hexp_add : Real.exp 1 ^ (n - k) * Real.exp 1 ^ (n + k) = Real.exp 1 ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    have hne : Real.exp 1 ^ (2 * n) ≠ 0 := by positivity
    have hne1 : Real.exp 1 ^ (n - k) ≠ 0 := by positivity
    have hne2 : Real.exp 1 ^ (n + k) ≠ 0 := by positivity
    field_simp
    rw [← hexp_add]
  have hsqrt_le :
      Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) ≤
        Real.exp 1 * Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) *
          (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
            ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) /
        Real.exp 1 ^ n := by
    have hsq := Real.sqrt_le_sqrt hprod_le
    refine hsq.trans_eq ?_
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq he_pos.le,
      Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) ^ (n - k))]
    have hpow_exp : Real.sqrt (Real.exp 1 ^ (2 * n)) = Real.exp 1 ^ n := by
      rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]
    have hpow1 : Real.sqrt (((n - k : ℕ) : ℝ) ^ (n - k)) =
        ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnk_pos.le]
      congr 1; ring
    have hpow2 : Real.sqrt (((n + k : ℕ) : ℝ) ^ (n + k)) =
        ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpk_pos.le]
      congr 1; ring
    rw [hpow_exp, hpow1, hpow2]
  have hsqrt_nk_le : Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) ≤
      Real.sqrt (n : ℝ) := by
    have hle : ((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [Nat.cast_sub hkn.le]; push_cast; nlinarith
    calc
      Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)))
          ≤ Real.sqrt (Real.sqrt ((n : ℝ) ^ 2)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hle)
      _ = Real.sqrt (n : ℝ) := by rw [Real.sqrt_sq hn_pos.le]
  have hconst : Real.exp 1 / Real.sqrt (2 * Real.pi) ≤ 2 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h2pi : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hden_ge : Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) * ((n : ℝ) ^ n / Real.exp 1 ^ n) ≤
      (n ! : ℝ) := by
    refine le_trans ?_ h3
    rw [div_pow, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  calc
    Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ))
      ≤ (Real.exp 1 * Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) *
          (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
            ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) / Real.exp 1 ^ n) /
        ((2 : ℝ) ^ k * (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) *
          ((n : ℝ) ^ n / Real.exp 1 ^ n))) := by
        refine div_le_div₀ (by positivity) hsqrt_le (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    _ ≤ (Real.exp 1 * Real.sqrt (n : ℝ) *
          (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
            ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) / Real.exp 1 ^ n) /
        ((2 : ℝ) ^ k * (Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) *
          ((n : ℝ) ^ n / Real.exp 1 ^ n))) := by
        gcongr
    _ = (Real.exp 1 / Real.sqrt (2 * Real.pi)) * boundFun n k := by
        unfold boundFun
        have hs1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
        have hs2 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        have hs3 : Real.exp 1 ^ n ≠ 0 := by positivity
        have hs4 : (2 : ℝ) ^ k ≠ 0 := by positivity
        have hs5 : (n : ℝ) ^ n ≠ 0 := by positivity
        field_simp
    _ ≤ 2 * boundFun n k :=
        mul_le_mul_of_nonneg_right hconst (boundFun_pos hkn).le

/-- Exact Stirling lower bound for the factorial ratio via log-convexity of `stirlingSeq`:
$$\left(\frac{n^2 - k^2}{n^2}\right)^{1/4} B(n, k) \le
  \frac{\sqrt{(n - k)! (n + k)!}}{2^k n!}$$
for all $1 \le k < n$. -/
theorem boundFun_le_sqrt_factorial_ratio {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ((((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4)) * boundFun n k ≤
      Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ)) := by
  have hn : 0 < n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnpk1 : 1 ≤ n + k := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk1
  have hnpk_pos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast hnpk1
  have hsq := stirlingSeq_sq_le_mul hk1 hkn
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hpos_sn : 0 ≤ Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (Stirling.stirlingSeq'_pos m).le
  rw [Real.sqrt_sq hpos_sn] at hsqrt
  simp only [Stirling.stirlingSeq] at hsqrt
  have hfac_eq :
      Real.sqrt ((((n - k)! : ℝ) /
          (Real.sqrt (2 * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
        (((n + k)! : ℝ) /
          (Real.sqrt (2 * ((n + k : ℕ) : ℝ)) * (((n + k : ℕ) : ℝ) / Real.exp 1) ^ (n + k)))) =
      (Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) * Real.exp 1 ^ n) /
        (Real.sqrt 2 * Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) *
          (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
            ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2))) := by
    have hinner :
        (((n - k)! : ℝ) /
            (Real.sqrt (2 * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
          (((n + k)! : ℝ) /
            (Real.sqrt (2 * ((n + k : ℕ) : ℝ)) * (((n + k : ℕ) : ℝ) / Real.exp 1) ^ (n + k))) =
        (((n - k)! : ℝ) * ((n + k)! : ℝ) * Real.exp 1 ^ (2 * n)) /
          (2 * Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)) *
            (((n - k : ℕ) : ℝ) ^ (n - k) * ((n + k : ℕ) : ℝ) ^ (n + k))) := by
      rw [div_pow, div_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul hnk_pos.le]
      have hexp_add : Real.exp 1 ^ (n - k) * Real.exp 1 ^ (n + k) = Real.exp 1 ^ (2 * n) := by
        rw [← pow_add]; congr 1; omega
      have hne1 : Real.sqrt 2 ≠ 0 := by positivity
      have hne2 : Real.sqrt ((n - k : ℕ) : ℝ) ≠ 0 := by positivity
      have hne3 : Real.sqrt ((n + k : ℕ) : ℝ) ≠ 0 := by positivity
      have hne4 : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := by positivity
      have hne5 : ((n + k : ℕ) : ℝ) ^ (n + k) ≠ 0 := by positivity
      have hne6 : Real.exp 1 ^ (n - k) ≠ 0 := by positivity
      have hne7 : Real.exp 1 ^ (n + k) ≠ 0 := by positivity
      field_simp
      rw [← hexp_add, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hinner, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity)]
    have hpow_exp : Real.sqrt (Real.exp 1 ^ (2 * n)) = Real.exp 1 ^ n := by
      rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]
    have hpow1 : Real.sqrt (((n - k : ℕ) : ℝ) ^ (n - k)) =
        ((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnk_pos.le]
      congr 1; ring
    have hpow2 : Real.sqrt (((n + k : ℕ) : ℝ) ^ (n + k)) =
        ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hnpk_pos.le]
      congr 1; ring
    rw [hpow_exp, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) ^ (n - k)),
      hpow1, hpow2]
  rw [hfac_eq] at hsqrt
  have hlhs_eq :
      (n ! : ℝ) / (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) =
        ((n ! : ℝ) * Real.exp 1 ^ n) / (Real.sqrt 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ n) := by
    rw [div_pow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : Real.sqrt 2 ≠ 0 := by positivity
    have h2 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    have h3 : (n : ℝ) ^ n ≠ 0 := by positivity
    have h4 : Real.exp 1 ^ n ≠ 0 := by positivity
    field_simp
  rw [hlhs_eq] at hsqrt
  have hfourth :
      (((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) =
        Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) / Real.sqrt (n : ℝ) := by
    have hprod_eq : ((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ) = (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
      rw [Nat.cast_sub hkn.le]; push_cast; ring
    have hpos_num : (0 : ℝ) ≤ (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by rw [← hprod_eq]; positivity
    rw [Real.div_rpow hpos_num (sq_nonneg _), ← hprod_eq]
    have hnum : (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) =
        Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    have hden : ((n : ℝ) ^ 2) ^ ((1 : ℝ) / 4) = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [hnum, hden]
  rw [hfourth]
  unfold boundFun
  have hd1 : 0 < Real.sqrt 2 * Real.sqrt (n : ℝ) * (n : ℝ) ^ n := by positivity
  have hd2 : 0 < Real.sqrt 2 * Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) *
      (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
        ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) := by positivity
  rw [div_le_div_iff₀ hd1 hd2] at hsqrt
  have hd_lhs : 0 < Real.sqrt (n : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) ^ n) := by positivity
  have hd_rhs : 0 < (2 : ℝ) ^ k * (n ! : ℝ) := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hd_lhs hd_rhs]
  have hc_pos : 0 < Real.sqrt 2 * Real.exp 1 ^ n := by positivity
  have hmul :
      Real.sqrt (Real.sqrt (((n - k : ℕ) : ℝ) * ((n + k : ℕ) : ℝ))) *
        (((n - k : ℕ) : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) *
          ((n + k : ℕ) : ℝ) ^ (((n + k : ℕ) : ℝ) / 2)) *
        ((2 : ℝ) ^ k * (n ! : ℝ)) * (Real.sqrt 2 * Real.exp 1 ^ n) ≤
      Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) *
        (Real.sqrt (n : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) ^ n)) *
        (Real.sqrt 2 * Real.exp 1 ^ n) := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h := mul_le_mul_of_nonneg_left hsqrt h2k_pos.le
    linarith
  exact le_of_mul_le_mul_right hmul hc_pos

/-! ### Section 7: Upper Bounds — Lemma 17, Theorem 18, Theorem 1 -/

/-- Evaluating a univariate polynomial of degree `≤ d` at `weightToGrid n (weight x)` produces a
Boolean function in `lowDegree ℝ (Fin n) d`. -/
lemma eval_weightToGrid_mem_lowDegree {n d : ℕ} (q : ℝ[X]) (hq : q.natDegree ≤ d) :
    (fun x : BitString n => q.eval (weightToGrid n (weight x))) ∈ lowDegree ℝ (Fin n) d := by
  have hlin : (fun x : BitString n => weightToGrid n (weight x)) ∈ lowDegree ℝ (Fin n) 1 := by
    have hfun : (fun x : BitString n => weightToGrid n (weight x)) =
        (fun _ => (1 : ℝ)) - ((2 / (n : ℝ)) •
          ∑ i : Fin n, (fun x : BitString n => bitVal ℝ (x i))) := by
      funext x
      simp only [weightToGrid_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        weight_eq_sum_toNat, Nat.cast_sum]
      have hsum : ∑ i : Fin n, ((x i).toNat : ℝ) = ∑ i : Fin n, bitVal ℝ (x i) :=
        Finset.sum_congr rfl fun i _ => by cases x i <;> simp [bitVal]
      rw [hsum]
      ring
    rw [hfun]
    refine Submodule.sub_mem _ (one_mem_lowDegree 1) ?_
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.sum_mem _ fun i _ => bitVal_mem_lowDegree i
  have hpow : ∀ m : ℕ,
      (fun x : BitString n => (weightToGrid n (weight x)) ^ m) ∈ lowDegree ℝ (Fin n) m := by
    intro m
    have hprod : (fun x : BitString n => (weightToGrid n (weight x)) ^ m) =
        ∏ _i ∈ Finset.range m, (fun x : BitString n => weightToGrid n (weight x)) := by
      funext x; simp
    have hmem := prod_mem_lowDegree (a := 1) (Finset.range m)
      (f := fun _ x => weightToGrid n (weight x)) (fun _ _ => hlin)
    simpa [hprod] using hmem
  have hexp : (fun x : BitString n => q.eval (weightToGrid n (weight x))) =
      ∑ m ∈ Finset.range (q.natDegree + 1),
        q.coeff m • (fun x : BitString n => (weightToGrid n (weight x)) ^ m) := by
    funext x
    rw [Finset.sum_apply, q.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [smul_eq_mul]
  rw [hexp]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmd : m ≤ d := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hq
  exact Submodule.smul_mem _ _ (lowDegree_mono hmd (hpow m))

/-- **Lemma 17**: For any $1 \le k < n$, $w \le k$, subset $S \subseteq [n]$ of size $k$, and
symmetric $(k - 1)$-wise indistinguishable distributions $\mu, \nu$ over $\{0, 1\}^n$, the weight
test $Q_w(\cdot|_S)$ has distinguishing advantage at most $8 n^2 B(n, k)$. -/
theorem lemma17_weightTest_upper {n k w : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hw : w ≤ k)
    (S : Finset (Fin n)) (hS : S.card = k) {μ ν : PMF (BitString n)}
    (hμ : IsSymmetricPMF μ) (hν : IsSymmetricPMF ν) (hind : IsIndistinguishable (k - 1) μ ν) :
    boolAdvantage μ ν (weightTestOn S w) ≤ 8 * (n : ℝ) ^ 2 * boundFun n k := by
  have hn : 0 < n := by omega
  have hdeg : (symmWeightPoly n k w).natDegree = k := (fact13_symmWeightPoly hn hkn.le hw S hS).1
  obtain ⟨q, hq_deg, hq_err⟩ := corollary8_monomial_approx_sharp hk1 hkn
  let Cw : ℝ := (symmWeightPoly n k w).leadingCoeff
  let r : ℝ[X] := symmWeightPoly n k w - C Cw * X ^ k
  have hr_deg : r.natDegree ≤ k - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    have hmk : k ≤ m := by omega
    rw [coeff_sub, coeff_C_mul, coeff_X_pow]
    rcases eq_or_lt_of_le hmk with rfl | hlt
    · simp only [↓reduceIte, mul_one, Cw, leadingCoeff, hdeg, sub_self]
    · simp only [hlt.ne', ↓reduceIte, mul_zero, sub_zero]
      exact coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hlt)
  let q_tot : ℝ[X] := C Cw * q + r
  have hqtot_deg : q_tot.natDegree ≤ k - 1 := by
    have h1 : (C Cw * q).natDegree ≤ k - 1 := (natDegree_C_mul_le _ _).trans (by omega)
    exact (natDegree_add_le _ _).trans (max_le h1 hr_deg)
  have hqtot_eq :
      pmfExpect μ (fun x => q_tot.eval (weightToGrid n (weight x))) =
        pmfExpect ν (fun x => q_tot.eval (weightToGrid n (weight x))) :=
    (isIndistinguishable_iff_expect_lowDegree μ ν).mp hind _
      (eval_weightToGrid_mem_lowDegree q_tot hqtot_deg)
  have hadv_eq :
      signedAdvantage μ ν (fun x => bitVal ℝ (weightTestOn S w x)) =
        pmfExpect μ (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))) -
        pmfExpect ν (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))) := by
    rw [signedAdvantage_eq_sub, pmfExpect_weightTestOn_eq_symmWeightPoly hn hkn.le hw S hS hμ,
      pmfExpect_weightTestOn_eq_symmWeightPoly hn hkn.le hw S hS hν]
    have hsub : ∀ ρ : PMF (BitString n),
        pmfExpect ρ (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))) =
          pmfExpect ρ (fun x => (symmWeightPoly n k w).eval (weightToGrid n (weight x))) -
          pmfExpect ρ (fun x => q_tot.eval (weightToGrid n (weight x))) := by
      intro ρ
      simp only [eval_sub]
      exact pmfExpect_sub ρ _ _
    rw [hsub μ, hsub ν, hqtot_eq]
    ring
  have hpoly_diff : symmWeightPoly n k w - q_tot = C Cw * (X ^ k - q) := by
    simp only [q_tot, r]; ring
  set E : ℝ :=
    |Cw| * ((1 / (2 * (n : ℝ)) ^ k) *
      Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
      Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)))
  have hpt : ∀ x : BitString n,
      |(symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))| ≤ E := by
    intro x
    rw [hpoly_diff, eval_mul, eval_C, eval_sub, eval_pow, eval_X, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hq_err (weightToGrid n (weight x)) (weightToGrid_mem_gridOut hn (weight_le_length x)))
      (abs_nonneg Cw)
  have hpmf_le : ∀ ρ : PMF (BitString n),
      |pmfExpect ρ (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x)))| ≤
        E := by
    intro ρ
    rw [pmfExpect_eq_sum]
    have hsum1 : ∑ x : BitString n, (ρ x).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← ρ.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun a _ => ρ.apply_ne_top a]
    calc
      |∑ x : BitString n,
          (ρ x).toReal * (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))|
        ≤ ∑ x : BitString n,
            |(ρ x).toReal * (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : BitString n, (ρ x).toReal * E := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
      _ = E := by rw [← Finset.sum_mul, hsum1, one_mul]
  have habs_le_2E : boolAdvantage μ ν (weightTestOn S w) ≤ 2 * E := by
    rw [boolAdvantage_eq_abs_sub, ← signedAdvantage_eq_sub, hadv_eq]
    calc
      |pmfExpect μ (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x))) -
          pmfExpect ν (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x)))|
        ≤ |pmfExpect μ (fun x => (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x)))| +
          |pmfExpect ν (fun x =>
            (symmWeightPoly n k w - q_tot).eval (weightToGrid n (weight x)))| :=
          abs_sub _ _
      _ ≤ E + E := add_le_add (hpmf_le μ) (hpmf_le ν)
      _ = 2 * E := by ring
  refine habs_le_2E.trans ?_
  have hCw_eq : |Cw| = ((n : ℝ) / 2) ^ k * ((k.choose w : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ) :=
    claim15_leadingCoeff_abs hn hkn.le hw
  have hch_le : ((k.choose w : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : k.choose w ≤ ∑ j ∈ Finset.range (k + 1), k.choose j :=
      Finset.single_le_sum (f := fun j => k.choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    rw [Nat.sum_range_choose] at h1
    exact_mod_cast h1
  have hCw_le : |Cw| ≤ (n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ) := by
    rw [hCw_eq, div_pow]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    calc
      (n : ℝ) ^ k / (2 : ℝ) ^ k * ((k.choose w : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ)
        ≤ (n : ℝ) ^ k / (2 : ℝ) ^ k * (2 : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ) := by gcongr
      _ = (n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ) := by field_simp
  have hv_pos : 0 < wallisInvProd k := wallisInvProd_pos k
  have hv_lo : (3 : ℝ) / (4 * (k : ℝ) ^ 2) ≤ wallisInvProd k := claim20_lower hk1
  have hsqrt_v_le : Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) ≤ 2 * (n : ℝ) ^ 2 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hv_pos]
    have hnk1_le : ((n + k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : n + k + 1 ≤ 2 * n)
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn.le
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h4 : (2 * (n : ℝ) ^ 2) ^ 2 * ((3 : ℝ) / (4 * (k : ℝ) ^ 2)) =
        3 * (n : ℝ) ^ 4 / (k : ℝ) ^ 2 := by
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp; ring
    have h3 : 2 * (n : ℝ) ≤ 3 * (n : ℝ) ^ 4 / (k : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hk0]
      have hk2 : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((n : ℝ) - 1)]
    calc
      ((n + k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := hnk1_le
      _ ≤ 3 * (n : ℝ) ^ 4 / (k : ℝ) ^ 2 := h3
      _ = (2 * (n : ℝ) ^ 2) ^ 2 * ((3 : ℝ) / (4 * (k : ℝ) ^ 2)) := h4.symm
      _ ≤ (2 * (n : ℝ) ^ 2) ^ 2 * wallisInvProd k :=
        mul_le_mul_of_nonneg_left hv_lo (by positivity)
  have hfac_simpl :
      ((n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ)) *
        ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) =
      Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ)) := by
    have hnk_pos : (0 : ℝ) < ((n - k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnpk_pos : (0 : ℝ) < ((n + k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnf_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [mul_pow, Real.sqrt_div hnpk_pos.le, Real.sqrt_mul hnk_pos.le]
    have hne1 : Real.sqrt ((n - k)! : ℝ) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hne3 : (n : ℝ) ^ k ≠ 0 := by positivity
    have hne4 : (n ! : ℝ) ≠ 0 := hnf_pos.ne'
    field_simp
    rw [Real.sq_sqrt hnk_pos.le]
  have hstirl := sqrt_factorial_ratio_le_boundFun hkn
  have hE_le : E ≤ 4 * (n : ℝ) ^ 2 * boundFun n k := by
    dsimp only [E]
    calc
      |Cw| * ((1 / (2 * (n : ℝ)) ^ k) *
          Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
          Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)))
        ≤ ((n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ)) *
          ((1 / (2 * (n : ℝ)) ^ k) *
            Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
            Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) :=
          mul_le_mul_of_nonneg_right hCw_le (by positivity)
      _ = Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
          (((n : ℝ) ^ k * ((n - k)! : ℝ) / (n ! : ℝ)) *
            ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ)))) := by ring
      _ = Real.sqrt (((n + k + 1 : ℕ) : ℝ) / wallisInvProd k) *
          (Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ))) := by
          rw [hfac_simpl]
      _ ≤ (2 * (n : ℝ) ^ 2) * (2 * boundFun n k) :=
          mul_le_mul hsqrt_v_le hstirl (by positivity) (by positivity)
      _ = 4 * (n : ℝ) ^ 2 * boundFun n k := by ring
  linarith

/-- **Theorem 18**: For any $k < n$, symmetric $(k - 1)$-wise indistinguishable distributions
$\mu, \nu$ over $\{0, 1\}^n$, and subset $S \subseteq [n]$ of size $k$, the statistical distance
between the $k$-wise marginals $\mu|_S$ and $\nu|_S$ satisfies
$$\mathrm{dist}(\mu|_S, \nu|_S) \le 16 n^3 B(n, k).$$ -/
theorem theorem18_upper_bound {n k : ℕ} (hkn : k < n) {μ ν : PMF (BitString n)}
    (hμ : IsSymmetricPMF μ) (hν : IsSymmetricPMF ν) (hind : IsIndistinguishable (k - 1) μ ν)
    (S : Finset (Fin n)) (hS : S.card = k) :
    dist (marginal μ S) (marginal ν S) ≤ 16 * (n : ℝ) ^ 3 * boundFun n k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hmar : marginal μ S = marginal ν S := isIndistinguishable_zero μ ν S (by omega)
    rw [hmar, dist_self]
    have := boundFun_pos hkn
    positivity
  · have hμS : IsSymmetricPMF (marginal μ S) := fact5_isSymmetricPMF_marginal hμ S
    have hνS : IsSymmetricPMF (marginal ν S) := fact5_isSymmetricPMF_marginal hν S
    obtain ⟨Q, hQsym, hQeq⟩ := fact6_exists_symmetric_optimal_test hμS hνS
    rw [← hQeq]
    have hQdecomp :
        ∀ u : S → Bool,
          bitVal ℝ (Q u) =
            ∑ w ∈ Finset.range (k + 1),
              (if ∃ v : S → Bool, weight v = w ∧ Q v = true then (1 : ℝ) else 0) *
                bitVal ℝ (decide (weight u = w)) := by
      intro u
      have hwu : weight u ∈ Finset.range (k + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff, ← hS]
        have hle := Finset.card_filter_le (Finset.univ : Finset S) (fun i : S => u i = true)
        simpa [weight, Fintype.card_coe] using hle
      rw [Finset.sum_eq_single (weight u)]
      · simp only [decide_true, bitVal]
        by_cases hQu : Q u = true
        · have hex : ∃ v : S → Bool, weight v = weight u ∧ Q v = true := ⟨u, rfl, hQu⟩
          simp [hQu, hex]
        · have hnex : ¬ ∃ v : S → Bool, weight v = weight u ∧ Q v = true := by
            rintro ⟨v, hvw, hQv⟩
            exact hQu ((hQsym u v hvw.symm).trans hQv)
          simp [hQu, hnex]
      · intro w _ hne
        simp [Ne.symm hne, bitVal]
      · intro h; exact (h hwu).elim
    let b : ℕ → ℝ := fun w => if ∃ v : S → Bool, weight v = w ∧ Q v = true then 1 else 0
    have hb01 : ∀ w, 0 ≤ b w ∧ b w ≤ 1 := fun w => by
      dsimp only [b]; split_ifs <;> norm_num
    have hadv_sum :
        signedAdvantage (marginal μ S) (marginal ν S) (fun u => bitVal ℝ (Q u)) =
          ∑ w ∈ Finset.range (k + 1),
            b w * signedAdvantage μ ν (fun x => bitVal ℝ (weightTestOn S w x)) := by
      have h1 : ∀ ρ : PMF (BitString n),
          pmfExpect (marginal ρ S) (fun u => bitVal ℝ (Q u)) =
            ∑ w ∈ Finset.range (k + 1),
              b w * pmfExpect ρ (fun x => bitVal ℝ (weightTestOn S w x)) := by
        intro ρ
        simp only [marginal_eq_map, pmfExpect_map]
        have hfun : (fun x : BitString n => bitVal ℝ (Q (restrictBits S x))) =
            fun x => ∑ w ∈ Finset.range (k + 1),
              b w * bitVal ℝ (weightTestOn S w x) := by
          funext x
          exact hQdecomp (restrictBits S x)
        change pmfExpect ρ (fun x => bitVal ℝ (Q (restrictBits S x))) = _
        rw [hfun]
        simp only [pmfExpect_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [signedAdvantage_eq_sub, h1 μ, h1 ν, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [signedAdvantage_eq_sub]; ring
    rw [hadv_sum]
    calc
      ∑ w ∈ Finset.range (k + 1),
          b w * signedAdvantage μ ν (fun x => bitVal ℝ (weightTestOn S w x))
        ≤ ∑ w ∈ Finset.range (k + 1), (8 * (n : ℝ) ^ 2 * boundFun n k) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hwk : w ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
          have hlem := lemma17_weightTest_upper hk1 hkn hwk S hS hμ hν hind
          have hle_abs : signedAdvantage μ ν (fun x => bitVal ℝ (weightTestOn S w x)) ≤
              8 * (n : ℝ) ^ 2 * boundFun n k := (le_abs_self _).trans hlem
          have hpos : 0 ≤ 8 * (n : ℝ) ^ 2 * boundFun n k := by
            have := boundFun_pos hkn; positivity
          calc
            b w * signedAdvantage μ ν (fun x => bitVal ℝ (weightTestOn S w x))
              ≤ b w * (8 * (n : ℝ) ^ 2 * boundFun n k) :=
                mul_le_mul_of_nonneg_left hle_abs (hb01 w).1
            _ ≤ 1 * (8 * (n : ℝ) ^ 2 * boundFun n k) :=
                mul_le_mul_of_nonneg_right (hb01 w).2 hpos
            _ = 8 * (n : ℝ) ^ 2 * boundFun n k := one_mul _
      _ = ((k + 1 : ℕ) : ℝ) * (8 * (n : ℝ) ^ 2 * boundFun n k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (8 * (n : ℝ) ^ 2 * boundFun n k) := by
          have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
            exact_mod_cast (by omega : k + 1 ≤ 2 * n)
          have hpos : 0 ≤ 8 * (n : ℝ) ^ 2 * boundFun n k := by
            have := boundFun_pos hkn; positivity
          exact mul_le_mul_of_nonneg_right hk1_le hpos
      _ = 16 * (n : ℝ) ^ 3 * boundFun n k := by ring

/-- **Theorem 1**: There exists an absolute constant $c$ (namely $c = 3$, with leading factor $16$)
such that for any $k \in [0, n - 1]$ and any pair of symmetric $(k - 1)$-wise indistinguishable
distributions $\mu, \nu$ over $\{0, 1\}^n$, the statistical distance between all $k$-wise marginals
of $\mu$ and $\nu$ is at most $16 n^3 B(n, k)$. -/
theorem theorem1_upper_bound :
    ∃ (c : ℕ) (C : ℝ), 0 < C ∧
      ∀ {n k : ℕ}, k < n → ∀ {μ ν : PMF (BitString n)},
        IsSymmetricPMF μ → IsSymmetricPMF ν → IsIndistinguishable (k - 1) μ ν →
        ∀ S : Finset (Fin n), S.card = k →
          dist (marginal μ S) (marginal ν S) ≤ C * (n : ℝ) ^ c * boundFun n k :=
  ⟨3, 16, by norm_num,
    fun {_ _} hkn {_ _} hμ hν hind S hS => theorem18_upper_bound hkn hμ hν hind S hS⟩

/-! ### Section 8: Lower Bound via $Q_{k/2}$ — Theorem 19 -/

/-- Univariate hardness of approximating `symmWeightPoly n k w` on $D_n^{\text{out}}$ by degree
$< k$ polynomials, transferred directly from Corollary 9 and Claim 15. -/
private lemma symmWeightPoly_approx_hardness {n k w : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hw : w ≤ k)
    (q : ℝ[X]) (hq : q.natDegree < k) :
    ∃ t ∈ gridOut n,
      |(symmWeightPoly n k w).leadingCoeff| *
        ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) ≤
        |(symmWeightPoly n k w).eval t - q.eval t| := by
  have hn : 0 < n := by omega
  have hdeg : (symmWeightPoly n k w).natDegree = k := by
    have ⟨S, hS⟩ : ∃ S : Finset (Fin n), S.card = k := by
      refine ⟨Finset.univ.filter (fun i : Fin n => i.1 < k), ?_⟩
      have hbij : (Finset.univ.filter (fun i : Fin n => i.1 < k)).card = (Finset.range k).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ hij; exact Fin.ext hij
        · intro m hm
          have hmk : m < k := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact (fact13_symmWeightPoly hn hkn.le hw S hS).1
  set Cw : ℝ := (symmWeightPoly n k w).leadingCoeff
  have hCw_ne : Cw ≠ 0 := by
    rw [← abs_pos, claim15_leadingCoeff_abs hn hkn.le hw]
    have hch : 0 < k.choose w := Nat.choose_pos hw
    positivity
  let r : ℝ[X] := symmWeightPoly n k w - C Cw * X ^ k
  have hr_deg : r.natDegree < k := by
    have hle : r.natDegree ≤ k - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      have hmk : k ≤ m := by omega
      rw [coeff_sub, coeff_C_mul, coeff_X_pow]
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · simp only [↓reduceIte, mul_one, Cw, leadingCoeff, hdeg, sub_self]
      · simp only [hlt.ne', ↓reduceIte, mul_zero, sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hlt)
    omega
  let q' : ℝ[X] := C Cw⁻¹ * (q - r)
  have hq'_deg : q'.natDegree < k := by
    have hsub : (q - r).natDegree < k :=
      lt_of_le_of_lt (natDegree_sub_le q r) (max_lt hq hr_deg)
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hsub
  obtain ⟨t, ht, hterr⟩ := corollary9_monomial_hardness hk1 hkn q' hq'_deg
  refine ⟨t, ht, ?_⟩
  have hid : (symmWeightPoly n k w).eval t - q.eval t = Cw * (t ^ k - q'.eval t) := by
    have hp : symmWeightPoly n k w = C Cw * X ^ k + r := by simp [r]
    rw [hp]
    simp only [q', eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub]
    field_simp [hCw_ne]
    ring
  rw [hid, abs_mul]
  exact mul_le_mul_of_nonneg_left hterr (abs_nonneg Cw)

/-- **Theorem 19**: For any $1 \le k < n$ and any subset $S \subseteq [n]$ of size $k$, there
exists a pair of symmetric $(k - 1)$-wise indistinguishable distributions $\mu, \nu$ over
$\{0, 1\}^n$ such that the middle Hamming-weight test $Q_{\lfloor k/2 \rfloor}(\cdot|_S)$ achieves
reconstruction advantage at least $\frac{2}{n^2} B(n, k)$. -/
theorem theorem19_lower_bound_weightTest {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (S : Finset (Fin n)) (hS : S.card = k) :
    ∃ μ ν : PMF (BitString n),
      IsSymmetricPMF μ ∧ IsSymmetricPMF ν ∧ IsIndistinguishable (k - 1) μ ν ∧
      (2 / (n : ℝ) ^ 2) * boundFun n k ≤
        signedAdvantage μ ν (fun x => bitVal ℝ (weightTestOn S (k / 2) x)) := by
  have hn : 0 < n := by omega
  have hw : k / 2 ≤ k := Nat.div_le_self k 2
  set ε : ℝ := (2 / (n : ℝ) ^ 2) * boundFun n k
  let F : BitString n → ℝ :=
    fun x => (symmWeightPoly n k (k / 2)).eval (weightToGrid n (weight x))
  have hFsym : IsSymmetricFun F := fun x y hxy => by simp [F, hxy]
  have huni_lb :
      ∀ q : ℝ[X], q.natDegree < k →
        ∃ t ∈ gridOut n, ε / 2 ≤ |(symmWeightPoly n k (k / 2)).eval t - q.eval t| := by
    intro q hq
    obtain ⟨t, ht, hterr⟩ := symmWeightPoly_approx_hardness hk1 hkn hw q hq
    refine ⟨t, ht, le_trans ?_ hterr⟩
    rw [claim15_leadingCoeff_abs hn hkn.le hw]
    have hmid_ge : (2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ≤ ((k.choose (k / 2) : ℕ) : ℝ) := by
      have hsum : (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) * ((k.choose (k / 2) : ℕ) : ℝ) := by
        have hnat : 2 ^ k ≤ (k + 1) * k.choose (k / 2) := by
          calc
            2 ^ k = ∑ j ∈ Finset.range (k + 1), k.choose j := (Nat.sum_range_choose k).symm
            _ ≤ ∑ _j ∈ Finset.range (k + 1), k.choose (k / 2) :=
                Finset.sum_le_sum fun j _ => Nat.choose_le_middle j k
            _ = (k + 1) * k.choose (k / 2) := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact_mod_cast hnat
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)), mul_comm]
    have hfac_simpl :
        ((n : ℝ) / 2) ^ k * ((k.choose (k / 2) : ℕ) : ℝ) * ((n - k)! : ℝ) / (n ! : ℝ) *
          ((1 / (2 * (n : ℝ)) ^ k) * Real.sqrt (((n + k)! : ℝ) / ((n - k)! : ℝ))) =
        (((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k) *
          (Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ))) := by
      have hnk_pos : (0 : ℝ) < ((n - k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hnpk_pos : (0 : ℝ) < ((n + k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [div_pow, mul_pow, Real.sqrt_div hnpk_pos.le, Real.sqrt_mul hnk_pos.le]
      have hne1 : Real.sqrt ((n - k)! : ℝ) ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hne3 : (n : ℝ) ^ k ≠ 0 := by positivity
      have hne4 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      rw [Real.sq_sqrt hnk_pos.le]
    rw [hfac_simpl]
    have h1 : (1 / (n : ℝ)) ≤ ((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
      calc
        1 / (n : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hk1_le
        _ = ((2 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k := by
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp
        _ ≤ ((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k := by gcongr
    have h2 : (1 / (n : ℝ)) * boundFun n k ≤
        Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ)) := by
      refine le_trans ?_ (boundFun_le_sqrt_factorial_ratio hk1 hkn)
      refine mul_le_mul_of_nonneg_right ?_ (boundFun_pos hkn).le
      have hge : (1 / (n : ℝ)) ^ (4 : ℕ) ≤ ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
        have h1n : (1 : ℝ) / (n : ℝ) ≤ ((n : ℝ) ^ 2 - (k : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          rw [div_le_div_iff₀ hn_pos (by positivity)]
          have hkn1 : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n)
          have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hdiff : (n : ℝ) ≤ (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hpow_le : (1 / (n : ℝ)) ^ (4 : ℕ) ≤ 1 / (n : ℝ) := by
          have hle1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
          have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          calc
            (1 / (n : ℝ)) ^ (4 : ℕ) = (1 / (n : ℝ)) * (1 / (n : ℝ)) ^ (3 : ℕ) := by ring
            _ ≤ (1 / (n : ℝ)) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hnn hle1) hnn
            _ = 1 / (n : ℝ) := mul_one _
        exact hpow_le.trans h1n
      have hnn1 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      have hr := Real.rpow_le_rpow (pow_nonneg hnn1 4) hge (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      refine le_trans (le_of_eq ?_) hr
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn1]
      norm_num
    calc
      ε / 2 = (1 / (n : ℝ)) * ((1 / (n : ℝ)) * boundFun n k) := by dsimp only [ε]; ring
      _ ≤ (((k.choose (k / 2) : ℕ) : ℝ) / (2 : ℝ) ^ k) *
          (Real.sqrt (((n - k)! : ℝ) * ((n + k)! : ℝ)) / ((2 : ℝ) ^ k * (n ! : ℝ))) :=
        mul_le_mul h1 h2 (mul_nonneg (by positivity) (boundFun_pos hkn).le) (by positivity)
  have hF_hard : ∀ Q ∈ lowDegree ℝ (Fin n) (k - 1), ∃ x : BitString n, ε / 2 ≤ |Q x - F x| := by
    intro Q hQ
    by_contra hcontra
    push Not at hcontra
    obtain ⟨r, hr_deg, hr_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hQ
    let q : ℝ[X] := r.comp (C ((n : ℝ) / 2) * (1 - X))
    have hlin : (C ((n : ℝ) / 2) * (1 - X) : ℝ[X]).natDegree = 1 := by
      have h : C ((n : ℝ) / 2) * (1 - X) = C (-((n : ℝ) / 2)) * X + C ((n : ℝ) / 2) := by
        simp [map_neg]; ring
      rw [h]
      have h1 : (C (-((n : ℝ) / 2)) * X : ℝ[X]).natDegree = 1 :=
        natDegree_C_mul_X _ (neg_ne_zero.mpr (by positivity))
      have hlt : (C ((n : ℝ) / 2) : ℝ[X]).natDegree <
          (C (-((n : ℝ) / 2)) * X : ℝ[X]).natDegree := by
        rw [natDegree_C, h1]; exact zero_lt_one
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, h1]
    have hq_deg : q.natDegree < k := by
      have hle : q.natDegree ≤ k - 1 := by rw [natDegree_comp, hlin, mul_one]; exact hr_deg
      omega
    obtain ⟨t, ht, hterr⟩ := huni_lb q hq_deg
    rw [gridOut_eq_image, Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    let h := n - i
    have hhn : h ≤ n := Nat.sub_le n i
    have ht_eq : gridOutPt n i = weightToGrid n h := by
      rw [weightToGrid_eq_gridOutPt hn hhn, Nat.sub_sub_self hin]
    rw [ht_eq] at hterr
    have hq_eq : q.eval (weightToGrid n h) = layerAverage Q h := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have harg : (n : ℝ) / 2 * (1 - weightToGrid n h) = (h : ℝ) := by
        simp only [weightToGrid_apply]; field_simp; ring
      simp only [q, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X, harg]
      exact hr_avg h (by simpa using hhn)
    have hne : (Finset.univ.filter (fun x : BitString n => weight x = h)).Nonempty := by
      rw [← Finset.card_pos, card_filter_weight_eq, Fintype.card_fin]
      exact Nat.choose_pos hhn
    have hF_avg : (symmWeightPoly n k (k / 2)).eval (weightToGrid n h) = layerAverage F h := by
      rw [layerAverage, Finset.expect_eq_sum_div_card]
      have hsum :
          ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), F x =
          ((Finset.univ.filter (fun x : BitString n => weight x = h)).card : ℝ) *
            (symmWeightPoly n k (k / 2)).eval (weightToGrid n h) := by
        have h1 :
            ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), F x =
            ∑ _x ∈ Finset.univ.filter (fun x : BitString n => weight x = h),
              (symmWeightPoly n k (k / 2)).eval (weightToGrid n h) :=
          Finset.sum_congr rfl fun x hx => by simp [F, (Finset.mem_filter.mp hx).2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
    rw [hF_avg, hq_eq] at hterr
    have hdiff : layerAverage F h - layerAverage Q h =
        Finset.expect (Finset.univ.filter (fun x : BitString n => weight x = h))
          (fun x => F x - Q x) := by
      simp only [layerAverage, Finset.expect_sub_distrib]
    have habs_lt : |layerAverage F h - layerAverage Q h| < ε / 2 := by
      rw [hdiff, Finset.expect_eq_sum_div_card, abs_div, Nat.abs_cast,
        div_lt_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
      calc
        |∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), (F x - Q x)|
          ≤ ∑ x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), |F x - Q x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _x ∈ Finset.univ.filter (fun x : BitString n => weight x = h), (ε / 2) := by
            refine Finset.sum_lt_sum_of_nonempty hne fun x _ => ?_
            rw [abs_sub_comm]; exact hcontra x
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  obtain ⟨μ₀, ν₀, hind₀, hadv₀⟩ := (claim12_lp_duality F ε).mp hF_hard
  refine ⟨symmetrizePMF μ₀, symmetrizePMF ν₀,
    isSymmetricPMF_symmetrizePMF μ₀, isSymmetricPMF_symmetrizePMF ν₀,
    isIndistinguishable_symmetrizePMF hind₀, ?_⟩
  rw [signedAdvantage_eq_sub,
    pmfExpect_weightTestOn_eq_symmWeightPoly hn hkn.le hw S hS (isSymmetricPMF_symmetrizePMF μ₀),
    pmfExpect_weightTestOn_eq_symmWeightPoly hn hkn.le hw S hS (isSymmetricPMF_symmetrizePMF ν₀),
    pmfExpect_symmetrizePMF_of_isSymmetricFun μ₀ hFsym,
    pmfExpect_symmetrizePMF_of_isSymmetricFun ν₀ hFsym]
  exact hadv₀

end Papers.lipics_stacs_2022_59
