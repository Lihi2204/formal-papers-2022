module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Integrality and
   some evaluations of odd multiple harmonic sums", arXiv:2204.01347v1,
   https://arxiv.org/abs/2204.01347v1. Original paper copyright (c) 2022 Zhonghua Li, Zhenlu Wang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01347.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2204_01347.BasicIntegrality
import Papers.arxiv_2204_01347.DusartBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Non-Integrality Theorems for `arXiv:2204.01347v1`

Complete non-integrality proofs for odd multiple harmonic sums from Section 2 of Zhonghua Li and
Zhenlu Wang, *Integrality and some evaluations of odd multiple harmonic sums*
(`arXiv:2204.01347v1`), combining large-depth bounds, Dusart's short-interval prime bound, finite
prime ladders, elementary tail estimates, and single-prime modular elementary symmetric function
checks.

## Main results

- `Papers.arxiv_2204_01347.theorem_integrality`: Theorem 1.2
  ($\overline{H}_n(s_1, \dots, s_r) \notin \mathbb{Z}$ for $1 \le r \le n$ and $n \ge 2$).
- `Papers.arxiv_2204_01347.lemma_p_condition`: Lemma 2.4 (non-integrality under the prime
  interval condition $2n / (r + 1) \le p < 2n / r$ with $p > r + 1$).
- `Papers.arxiv_2204_01347.lemma_n_ge_30000`: Lemma 2.6 (non-integrality for $n \ge 30000$
  and $r < e(\tfrac{1}{2}\log(2n - 1) + 1)$).
- `Papers.arxiv_2204_01347.table_n_r_mem_setB`,
  `Papers.arxiv_2204_01347.table_two_mul_n_r_gt`, and
  `Papers.arxiv_2204_01347.remark_n_r`: Remark 2.7 ($2n \in B_r$, $(r + 1)^2 < 2 n_r$, and
  non-integrality for $2 \le r \le 20$ and $n \ge n_r$).
-/

public section

namespace Papers.arxiv_2204_01347

open Finset BigOperators

/-! ### 1. Verified Small Prime Sieve up to `27888` -/

private def smallDivisors11 : List ℕ := [2, 3, 5, 7, 11]

private def smallPrimes167 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

private def checkSmallPrime167 (m : ℕ) : Bool :=
  if m < 2 || 167 ≤ m then true
  else if smallDivisors11.any (fun d ↦ decide (d < m) && decide (m % d == 0)) then true
  else smallPrimes167.contains m

private lemma smallDivisors11_ge_two : ∀ d ∈ smallDivisors11, 2 ≤ d := by decide

private lemma checkSmallPrime167_range :
    (List.range 167).all checkSmallPrime167 = true := by decide

private lemma smallPrimes167_all_ok :
    smallPrimes167.all (fun p ↦
      decide (2 ≤ p) && decide (p < 167) &&
      smallDivisors11.all (fun d ↦ decide (p ≤ d) || decide (p % d != 0))) = true := by decide

private lemma mem_smallDivisors11_of_prime {q : ℕ} (hq : q.Prime) (hlt : q < 13) :
    q ∈ smallDivisors11 := by
  interval_cases q <;> first | decide | exact absurd hq (by decide)

private lemma prime_of_mem_smallPrimes167 {p : ℕ} (hp : p ∈ smallPrimes167) : p.Prime := by
  have hall := List.all_eq_true.mp smallPrimes167_all_ok p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne] at hall
  obtain ⟨⟨h2, h167⟩, hndiv⟩ := hall
  by_contra hnp
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_sq : q * q ≤ p := by
    have h := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    simpa [sq] using h
  have hq_lt13 : q < 13 := by nlinarith
  have hq_mem : q ∈ smallDivisors11 := mem_smallDivisors11_of_prime hq_prime hq_lt13
  have hmod : p % q = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p)
  rcases hndiv q hq_mem with hle | hne
  · nlinarith [hq_prime.two_le]
  · exact hne hmod

private lemma mem_smallPrimes167_of_prime {m : ℕ} (hm : m.Prime) (hlt : m < 167) :
    m ∈ smallPrimes167 := by
  have hchk : checkSmallPrime167 m = true :=
    List.all_eq_true.mp checkSmallPrime167_range m (List.mem_range.mpr hlt)
  have hge2 : 2 ≤ m := hm.two_le
  have hnot_out : (decide (m < 2) || decide (167 ≤ m)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hnot_div :
      smallDivisors11.any (fun d ↦ decide (d < m) && decide (m % d == 0)) = false := by
    rw [List.any_eq_false]
    intro d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
    intro hdm hmod
    have hd2 : 2 ≤ d := smallDivisors11_ge_two d hd
    rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr hmod) with rfl | rfl <;> omega
  simp only [checkSmallPrime167, hnot_out, hnot_div, Bool.false_eq_true, ↓reduceIte,
    List.contains_eq_mem, decide_eq_true_eq] at hchk
  exact hchk

private def isPrime27k (p : ℕ) : Bool :=
  if p < 167 then smallPrimes167.contains p
  else decide (p < 27889) && smallPrimes167.all (fun q ↦ p % q != 0)

private lemma prime_of_isPrime27k {p : ℕ} (hp : isPrime27k p = true) : p.Prime := by
  unfold isPrime27k at hp
  split_ifs at hp with hlt
  · simp only [List.contains_eq_mem, decide_eq_true_eq] at hp
    exact prime_of_mem_smallPrimes167 hp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hp
    obtain ⟨h27, hall⟩ := hp
    by_contra hnp
    set q := p.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_sq : q * q ≤ p := by
      have h := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
      simpa [sq] using h
    have hq_lt : q < 167 := by nlinarith
    have hmod : p % q = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p)
    exact hall q (mem_smallPrimes167_of_prime hq_prime hq_lt) hmod

/-! ### 2. Finite-Range Odd-Multiple Prime Ladders (`2 ≤ r ≤ 18`, `n < 65000`) -/

private def lastFail (r : ℕ) : ℕ :=
  match r with
  | 2 => 7 | 3 => 27 | 4 => 59 | 5 => 130 | 6 => 203 | 7 => 240 | 8 => 277 | 9 => 1079
  | 10 => 1206 | 11 => 1333 | 12 => 1460 | 13 => 1587 | 14 => 1714 | 15 => 2160
  | 16 => 2309 | 17 => 2458 | 18 => 3692 | _ => 0

private def checkOddLadder (r cur endM : ℕ) : List ℕ → Bool
  | [] => decide (endM ≤ cur)
  | p :: ps =>
      if isPrime27k p && decide (p != 2) && decide (2 * r - 1 < p) &&
          decide ((2 * r - 1) * p ≤ cur) && decide (cur < (2 * r + 1) * p) then
        checkOddLadder r ((2 * r + 1) * p) endM ps
      else false

private lemma exists_odd_prime_of_checkOddLadder {r cur endM : ℕ} {L : List ℕ}
    (hchk : checkOddLadder r cur endM L = true) {m : ℕ} (h1 : cur ≤ m) (h2 : m < endM) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * r - 1 < p ∧ (2 * r - 1) * p ≤ m ∧ m < (2 * r + 1) * p := by
  induction L generalizing cur with
  | nil =>
      simp only [checkOddLadder, decide_eq_true_eq] at hchk
      omega
  | cons p ps ih =>
      simp only [checkOddLadder] at hchk
      split_ifs at hchk with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
      obtain ⟨⟨⟨⟨hp_b, hp2⟩, hpr⟩, hlo⟩, _⟩ := hcond
      by_cases hm : m < (2 * r + 1) * p
      · exact ⟨p, prime_of_isPrime27k hp_b, hp2, hpr, le_trans hlo h1, hm⟩
      · exact ih hchk (by omega)

private def oddLadder : ℕ → List ℕ
  | 2 => [5, 7, 11, 17, 23, 37, 61, 101, 167, 277, 461, 761, 1259, 2089, 3469, 5779, 9631,
      16033, 26717]
  | 3 => [11, 13, 17, 23, 31, 43, 59, 79, 109, 151, 211, 293, 409, 571, 797, 1109, 1549, 2161,
      3023, 4231, 5923, 8291, 11597, 16231, 22721]
  | 4 => [17, 19, 23, 29, 37, 47, 59, 73, 89, 113, 139, 173, 211, 271, 347, 443, 569, 727, 929,
      1193, 1531, 1951, 2503, 3217, 4133, 5309, 6823, 8761, 11261, 14461]
  | 5 => [29, 31, 37, 43, 47, 53, 61, 73, 89, 107, 127, 151, 181, 211, 257, 313, 379, 463, 563,
      683, 829, 1013, 1237, 1511, 1831, 2237, 2731, 3331, 4057, 4957, 6053, 7393, 9029, 11027,
      13477]
  | 6 => [37, 43, 47, 53, 61, 71, 83, 97, 113, 131, 151, 173, 199, 233, 271, 317, 373, 439, 509,
      601, 709, 829, 977, 1153, 1361, 1607, 1889, 2221, 2621, 3089, 3643, 4297, 5077, 5987,
      7069, 8353, 9871, 11657]
  | 7 => [37, 41, 47, 53, 61, 67, 73, 83, 89, 101, 113, 127, 139, 157, 181, 199, 229, 263, 293,
      337, 383, 439, 503, 577, 661, 761, 877, 1009, 1163, 1327, 1531, 1759, 2029, 2341, 2699,
      3109, 3583, 4133, 4759, 5483, 6323, 7283, 8389, 9679]
  | 8 => [37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 89, 97, 109, 113, 127, 139, 157, 173, 193,
      211, 239, 269, 293, 331, 373, 421, 467, 523, 587, 661, 743, 839, 947, 1069, 1201, 1361,
      1531, 1733, 1951, 2207, 2477, 2803, 3169, 3583, 4057, 4597, 5209, 5903, 6689, 7577, 8581]
  | 9 => [127, 139, 151, 167, 181, 199, 211, 233, 257, 283, 313, 349, 389, 433, 479, 523, 577,
      643, 709, 787, 877, 977, 1091, 1217, 1327, 1483, 1657, 1847, 2063, 2297, 2557, 2857, 3191,
      3559, 3967, 4423, 4943, 5521, 6163, 6883]
  | 10 => [127, 139, 151, 163, 179, 197, 211, 233, 257, 283, 311, 337, 367, 401, 443, 487, 523,
      577, 631, 691, 761, 839, 919, 1013, 1117, 1231, 1327, 1459, 1609, 1777, 1951, 2153, 2377,
      2621, 2887, 3187, 3517, 3881, 4289, 4733, 5231, 5779, 6379]
  | 11 => [127, 139, 151, 163, 173, 181, 197, 211, 229, 241, 263, 283, 307, 331, 359, 389, 421,
      461, 503, 547, 599, 653, 709, 773, 839, 911, 997, 1091, 1193, 1303, 1427, 1559, 1699,
      1847, 2017, 2207, 2417, 2647, 2897, 3169, 3469, 3797, 4157, 4549, 4973, 5443, 5953]
  | 12 => [127, 137, 139, 151, 163, 173, 181, 193, 199, 211, 229, 241, 257, 277, 293, 317, 337,
      359, 389, 421, 457, 491, 523, 563, 607, 659, 709, 769, 829, 887, 953, 1033, 1117, 1213,
      1307, 1409, 1531, 1663, 1801, 1951, 2113, 2293, 2477, 2689, 2917, 3169, 3433, 3727, 4051,
      4397, 4759, 5171, 5591]
  | 13 => [127, 137, 139, 149, 157, 167, 179, 193, 199, 211, 227, 241, 257, 277, 293, 313, 337,
      359, 383, 409, 439, 467, 503, 541, 577, 619, 661, 709, 761, 821, 883, 953, 1021, 1097,
      1181, 1259, 1327, 1433, 1543, 1663, 1789, 1931, 2083, 2243, 2417, 2609, 2803, 3023, 3259,
      3517, 3797, 4099, 4423, 4759, 5119]
  | 14 => [127, 131, 139, 149, 157, 167, 179, 191, 199, 211, 223, 239, 251, 269, 283, 293, 313,
      331, 353, 379, 401, 421, 449, 479, 509, 541, 577, 619, 661, 709, 761, 811, 863, 919, 983,
      1051, 1123, 1201, 1289, 1381, 1483, 1583, 1699, 1823, 1951, 2089, 2243, 2399, 2557, 2741,
      2939, 3137, 3361, 3607, 3863, 4139, 4441, 4759]
  | 15 => [149, 157, 167, 173, 181, 193, 199, 211, 223, 233, 241, 257, 271, 283, 293, 313, 331,
      353, 373, 397, 421, 449, 479, 509, 541, 577, 613, 653, 691, 733, 773, 823, 877, 937, 997,
      1063, 1129, 1201, 1283, 1367, 1459, 1559, 1663, 1777, 1889, 2017, 2153, 2297, 2447, 2609,
      2777, 2963, 3167, 3373, 3593, 3833, 4093, 4373]
  | 16 => [149, 157, 167, 173, 181, 191, 199, 211, 223, 233, 241, 251, 263, 277, 293, 311, 331,
      349, 367, 389, 409, 433, 457, 479, 509, 541, 571, 607, 643, 683, 727, 773, 821, 863, 911,
      967, 1021, 1069, 1129, 1201, 1277, 1327, 1409, 1499, 1583, 1669, 1759, 1871, 1987, 2113,
      2243, 2383, 2531, 2693, 2861, 3041, 3229, 3433, 3643, 3877, 4127]
  | 17 => [149, 157, 163, 167, 173, 181, 191, 199, 211, 223, 233, 241, 251, 263, 277, 293, 307,
      317, 331, 349, 367, 389, 409, 433, 457, 479, 503, 523, 547, 577, 607, 643, 677, 709, 751,
      787, 829, 877, 929, 983, 1039, 1097, 1163, 1231, 1303, 1381, 1459, 1543, 1627, 1723, 1823,
      1933, 2039, 2161, 2287, 2423, 2557, 2711, 2861, 3023, 3203, 3391, 3593, 3803]
  | 18 => [211, 223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 349, 367, 383, 401, 421,
      443, 467, 491, 509, 523, 547, 577, 607, 641, 677, 709, 743, 773, 811, 857, 887, 937, 983,
      1039, 1097, 1153, 1217, 1283, 1327, 1399, 1471, 1553, 1637, 1723, 1811, 1913, 2017, 2131,
      2251, 2377, 2503, 2633, 2777, 2927, 3089, 3259, 3433, 3623]
  | _ => []

private lemma checkOddLadder_all :
    ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List ℕ).all
      (fun r ↦ checkOddLadder r (2 * (lastFail r + 1) - 1) (2 * 65000 - 1) (oddLadder r)) = true :=
  by decide

private lemma exists_odd_mult_prime_of_range {r n : ℕ} (hr2 : 2 ≤ r) (hr18 : r ≤ 18)
    (hlo : lastFail r < n) (hhi : n < 65000) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * r - 1 < p ∧
      (2 * r - 1) * p ≤ 2 * n - 1 ∧ 2 * n - 1 < (2 * r + 1) * p := by
  have hmem : r ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List ℕ) := by
    interval_cases r <;> decide
  have hchk := List.all_eq_true.mp checkOddLadder_all r hmem
  exact exists_odd_prime_of_checkOddLadder hchk (by omega) (by omega)

/-! ### 3. Analytic Tail Bounds and Range Reduction -/

private lemma log_le_div_of_pow_le' {x : ℝ} {k q : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hpow : x ^ q ≤ (27182 / 10000 : ℝ) ^ k) :
    Real.log x ≤ (k : ℝ) / (q : ℝ) := by
  have he : (27182 / 10000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hexp : x ^ q ≤ Real.exp (k : ℝ) := by
    calc x ^ q
        ≤ (27182 / 10000 : ℝ) ^ k := hpow
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have hlog := Real.log_le_log (pow_pos hx q) hexp
  rw [Real.log_pow, Real.log_exp] at hlog
  exact (le_div_iff₀ hq_pos).mpr (by linarith)

private lemma r_le_18_of_lt_65000 {r n : ℕ} (hn1 : 1 ≤ n) (hn : n < 65000)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1)) :
    r ≤ 18 := by
  have h1 : (1 : ℝ) ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have h2 : 2 * (n : ℝ) - 1 ≤ 129999 := by
    have : (n : ℝ) ≤ 64999 := by exact_mod_cast (by omega : n ≤ 64999)
    linarith
  have hlog1 : Real.log (2 * (n : ℝ) - 1) ≤ Real.log 129999 :=
    Real.log_le_log (by linarith) h2
  have hlog2 : Real.log (129999 : ℝ) ≤ 59 / 5 := by
    have h := log_le_div_of_pow_le' (x := (129999 : ℝ)) (k := 59) (q := 5)
      (by norm_num) (by omega) (by norm_num)
    norm_num at h
    exact h
  have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hlog_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1 := by
    linarith [Real.log_nonneg h1]
  have hr_r : (r : ℝ) < 19 := by
    calc (r : ℝ)
        < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1) := hr_lt
      _ ≤ (27183 / 10000 : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1) :=
          mul_le_mul_of_nonneg_right he hlog_nn
      _ ≤ (27183 / 10000 : ℝ) * ((1 / 2 : ℝ) * (59 / 5 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      _ < 19 := by norm_num
  have hr_nat : r < 19 := by exact_mod_cast hr_r
  omega

/-- Elementary telescoping bound for the tail sum `∑ k ∈ Ico 1 n, 1 / (2k + 1)` when `4 ≤ n`. -/
private lemma tail_sum_le_log {n : ℕ} (hn : 4 ≤ n) :
    (∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (2 * (k : ℝ) + 1)) ≤
      1 / 3 + 1 / 5 + 1 / 7 + (1 / 2 : ℝ) * Real.log ((2 * (n : ℝ) - 1) / 7) := by
  have hsplit :
      ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (2 * (k : ℝ) + 1) =
        (∑ k ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / (2 * (k : ℝ) + 1)) +
          ∑ k ∈ Finset.Ico 4 n, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
    rw [Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 4) hn]
  have hhead :
      ∑ k ∈ Finset.Ico (1 : ℕ) 4, (1 : ℝ) / (2 * (k : ℝ) + 1) = 1 / 3 + 1 / 5 + 1 / 7 := by
    have hset : Finset.Ico (1 : ℕ) 4 = {1, 2, 3} := by decide
    rw [hset]
    norm_num
  have hstep : ∀ k ∈ Finset.Ico 4 n,
      (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
        (1 / 2 : ℝ) * (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) := by
    intro k hk
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hpos1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
    have hpos2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
    rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hlog
    have halg : (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1) - 1 =
        -2 * ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by
      field_simp; ring
    rw [halg] at hlog
    linarith
  have hsum_le :
      ∑ k ∈ Finset.Ico 4 n, (1 : ℝ) / (2 * (k : ℝ) + 1) ≤
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Ico 4 n,
          (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have htelescope :
      ∑ k ∈ Finset.Ico 4 n, (Real.log (2 * (k : ℝ) + 1) - Real.log (2 * (k : ℝ) - 1)) =
        Real.log ((2 * (n : ℝ) - 1) / 7) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hshift :
        ∑ m ∈ Finset.range (n - 4),
            (Real.log (2 * ((4 + m : ℕ) : ℝ) + 1) - Real.log (2 * ((4 + m : ℕ) : ℝ) - 1)) =
          ∑ m ∈ Finset.range (n - 4),
            (Real.log (2 * ((m + 1 : ℕ) : ℝ) + 7) - Real.log (2 * (m : ℝ) + 7)) :=
      Finset.sum_congr rfl fun m _ ↦ by push_cast; ring_nf
    rw [hshift, Finset.sum_range_sub (fun m : ℕ ↦ Real.log (2 * (m : ℝ) + 7)) (n - 4)]
    have hn4 : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := by
      rw [Nat.cast_sub hn]; norm_num
    rw [hn4]
    have hnum : (2 * ((n : ℝ) - 4) + 7 : ℝ) = 2 * (n : ℝ) - 1 := by ring
    have hden : (2 * ((0 : ℕ) : ℝ) + 7 : ℝ) = 7 := by norm_num
    have hne : (2 * (n : ℝ) - 1 : ℝ) ≠ 0 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hnum, hden, ← Real.log_div hne (by norm_num)]
  linarith

/-- Uniform tail-split bound from a rational upper bound on `S(N)`. -/
private lemma oddMHS_ones_lt_of_tail_bound {r n N k q : ℕ} {B : ℝ} (hr : 1 ≤ r)
    (hN4 : 4 ≤ N) (hnN : n ≤ N) (hq : 0 < q)
    (hpow : (((2 * N - 1 : ℕ) : ℝ) / 7) ^ q ≤ (27182 / 10000 : ℝ) ^ k)
    (hB :
      let U : ℝ := 1 / 3 + 1 / 5 + 1 / 7 + (k : ℝ) / (2 * (q : ℝ))
      U ^ (r - 1) / ((r - 1).factorial : ℝ) + U ^ r / (r.factorial : ℝ) < B) :
    (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < B := by
  dsimp only at hB
  set U : ℝ := 1 / 3 + 1 / 5 + 1 / 7 + (k : ℝ) / (2 * (q : ℝ))
  have hmono : (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) ≤ (oddMHS N (fun _ : Fin r ↦ 1) : ℝ) := by
    exact_mod_cast oddMHS_mono_n hnN (fun _ : Fin r ↦ 1)
  set S : ℝ := ∑ j ∈ Finset.Ico 1 N, (1 : ℝ) / (2 * (j : ℝ) + 1)
  have hsplit :
      (oddMHS N (fun _ : Fin r ↦ 1) : ℝ) ≤
        S ^ (r - 1) / ((r - 1).factorial : ℝ) + S ^ r / (r.factorial : ℝ) := by
    have hq_le := oddMHS_ones_le_tail_split (r := r) (n := N) hr (by omega)
    dsimp only at hq_le
    have hq_r : (oddMHS N (fun _ : Fin r ↦ 1) : ℝ) ≤
        (((∑ k ∈ Finset.Ico 1 N, (1 : ℚ) / (2 * (k : ℚ) + 1)) ^ (r - 1) / ((r - 1).factorial : ℚ) +
          (∑ k ∈ Finset.Ico 1 N, (1 : ℚ) / (2 * (k : ℚ) + 1)) ^ r / (r.factorial : ℚ) : ℚ) : ℝ) :=
      by exact_mod_cast hq_le
    push_cast at hq_r
    exact hq_r
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by positivity
  have hcast_N : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * N)]; push_cast; rfl
  have hlog : Real.log ((2 * (N : ℝ) - 1) / 7) ≤ (k : ℝ) / (q : ℝ) := by
    rw [← hcast_N]
    have hpos : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) / 7 := by
      have : (0 : ℝ) < ((2 * N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N - 1)
      positivity
    exact log_le_div_of_pow_le' hpos hq hpow
  have hS_le : S ≤ U := by
    have h1 : S ≤ 1 / 3 + 1 / 5 + 1 / 7 + (1 / 2 : ℝ) * Real.log ((2 * (N : ℝ) - 1) / 7) :=
      tail_sum_le_log hN4
    have h2 : (1 / 2 : ℝ) * ((k : ℝ) / (q : ℝ)) = (k : ℝ) / (2 * (q : ℝ)) := by ring
    dsimp only [U]
    linarith
  have ht1 : S ^ (r - 1) / ((r - 1).factorial : ℝ) ≤ U ^ (r - 1) / ((r - 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hS_nn hS_le (r - 1)) (by positivity)
  have ht2 : S ^ r / (r.factorial : ℝ) ≤ U ^ r / (r.factorial : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hS_nn hS_le r) (by positivity)
  linarith

private lemma oddMHS_ones_lt_one_of_r_ge_7 {r n : ℕ} (hr7 : 7 ≤ r) (hr18 : r ≤ 18)
    (hn : n ≤ lastFail r) : (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 1 := by
  have h : ∀ (N k q : ℕ), 4 ≤ N → n ≤ N → 0 < q →
      (((2 * N - 1 : ℕ) : ℝ) / 7) ^ q ≤ (27182 / 10000 : ℝ) ^ k →
      (let U : ℝ := 1 / 3 + 1 / 5 + 1 / 7 + (k : ℝ) / (2 * (q : ℝ))
       U ^ (r - 1) / ((r - 1).factorial : ℝ) + U ^ r / (r.factorial : ℝ) < 1) →
      (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 1 :=
    fun N k q h4 hle hq hp hb ↦ oddMHS_ones_lt_of_tail_bound (by omega) h4 hle hq hp hb
  interval_cases r
  · exact h 240 17 4 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 277 5 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 1079 23 4 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 1206 6 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 1333 6 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 1460 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 1587 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 1714 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 2160 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 2309 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 2458 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 3692 7 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])

private lemma oddMHS_ones_lt_three_of_r_le_6 {r n : ℕ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (hn : n ≤ lastFail r) : (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 3 := by
  have h : ∀ (N k q : ℕ), 4 ≤ N → n ≤ N → 0 < q →
      (((2 * N - 1 : ℕ) : ℝ) / 7) ^ q ≤ (27182 / 10000 : ℝ) ^ k →
      (let U : ℝ := 1 / 3 + 1 / 5 + 1 / 7 + (k : ℝ) / (2 * (q : ℝ))
       U ^ (r - 1) / ((r - 1).factorial : ℝ) + U ^ r / (r.factorial : ℝ) < 3) →
      (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 3 :=
    fun N k q h4 hle hq hp hb ↦ oddMHS_ones_lt_of_tail_bound (by omega) h4 hle hq hp hb
  interval_cases r
  · exact h 7 1 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 27 7 3 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 59 3 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 130 11 3 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 203 9 2 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])

private def nSmall : ℕ → ℕ
  | 2 => 4 | 3 => 10 | 4 => 20 | 5 => 50 | 6 => 116 | _ => 0

private lemma oddMHS_ones_lt_one_of_le_nSmall {r n : ℕ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (hn : n ≤ nSmall r) : (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 1 := by
  have h : ∀ (N k q : ℕ), 4 ≤ N → n ≤ N → 0 < q →
      (((2 * N - 1 : ℕ) : ℝ) / 7) ^ q ≤ (27182 / 10000 : ℝ) ^ k →
      (let U : ℝ := 1 / 3 + 1 / 5 + 1 / 7 + (k : ℝ) / (2 * (q : ℝ))
       U ^ (r - 1) / ((r - 1).factorial : ℝ) + U ^ r / (r.factorial : ℝ) < 1) →
      (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 1 :=
    fun N k q h4 hle hq hp hb ↦ oddMHS_ones_lt_of_tail_bound (by omega) h4 hle hq hp hb
  interval_cases r
  · exact h 4 0 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 10 1 1 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 20 7 4 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 50 8 3 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])
  · exact h 116 7 2 (by omega) hn (by omega) (by norm_num) (by norm_num [Nat.factorial])

/-! ### 4. Single-Prime Modular Elementary Symmetric Criterion (`2 ≤ r ≤ 6`) -/

private lemma not_isInt_of_padicValRat_neg' {p : ℕ} {q : ℚ} (hq : padicValRat p q < 0) :
    ¬ ∃ m : ℤ, (m : ℚ) = q := by
  rintro ⟨m, rfl⟩
  rw [padicValRat.of_int] at hq
  exact not_lt_of_ge (Nat.cast_nonneg (padicValInt p m)) hq

private lemma multiplicity_eq_zero_of_not_dvd' {p n : ℕ} [Fact p.Prime] (hn : n ≠ 0)
    (hndvd : ¬ p ∣ n) : multiplicity p n = 0 := by
  by_contra hne
  exact hndvd ((dvd_iff_multiplicity_ne_zero hn).mpr hne)

private lemma padicValRat_prod' {ι : Type*} (s : Finset ι) (p : ℕ)
    [Fact p.Prime] (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValRat.one]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hft : ∀ i ∈ t, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [padicValRat.mul (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.mpr hft),
      ih hft]

private lemma padicValRat_sum_ge_of_pos' {ι : Type*} (S : Finset ι) (p : ℕ)
    [Fact p.Prime] (f : ι → ℚ) (hpos : ∀ i ∈ S, 0 < f i) (c : ℤ)
    (hc : ∀ i ∈ S, c ≤ padicValRat p (f i)) (hS : S.Nonempty) :
    c ≤ padicValRat p (∑ i ∈ S, f i) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hc a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    rw [Finset.sum_cons]
    have hfa := hpos a (Finset.mem_cons_self a t)
    have hft := Finset.sum_pos (fun i hi ↦ hpos i (Finset.mem_cons_of_mem hi)) ht
    exact le_trans
      (le_min (hc a (Finset.mem_cons_self a t))
        (ih (fun i hi ↦ hpos i (Finset.mem_cons_of_mem hi))
          (fun i hi ↦ hc i (Finset.mem_cons_of_mem hi))))
      (padicValRat.min_le_padicValRat_add (ne_of_gt (add_pos hfa hft)))

private def powModFuel (a e p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | fuel + 1 =>
      if e = 0 then 1 % p
      else
        let h := powModFuel a (e / 2) p fuel
        let sq := (h * h) % p
        if e % 2 = 0 then sq else (sq * a) % p

private lemma powModFuel_cast (a e p fuel : ℕ) (he : e < 2 ^ fuel) :
    ((powModFuel a e p fuel : ℕ) : ZMod p) = (a : ZMod p) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    simp only [powModFuel]
    split_ifs with he0 hmod
    · subst he0; simp [ZMod.natCast_mod]
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf, ← pow_add]
      congr 1; omega
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      simp only [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf, ← pow_add, ← pow_succ]
      congr 1; omega

private lemma powModFuel_inv_cast {p a : ℕ} [Fact p.Prime] (hp_lt : p < 256) (hndvd : ¬ p ∣ a) :
    ((powModFuel a (p - 2) p 8 : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have ha0 : (a : ZMod p) ≠ 0 := fun h ↦ hndvd ((ZMod.natCast_eq_zero_iff a p).mp h)
  rw [powModFuel_cast a (p - 2) p 8 (by omega)]
  have hmul : (a : ZMod p) ^ (p - 2) * (a : ZMod p) = 1 := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one ha0
  exact mul_right_cancel₀ ha0 (by rw [hmul, inv_mul_cancel₀ ha0])

private def elemSymQ : List ℕ → ℕ → ℚ
  | _, 0 => 1
  | [], _ + 1 => 0
  | a :: as, d + 1 => elemSymQ as (d + 1) + (1 / (a : ℚ)) * elemSymQ as d

private def elemSymZMod (p : ℕ) : List ℕ → ℕ → ZMod p
  | _, 0 => 1
  | [], _ + 1 => 0
  | a :: as, d + 1 => elemSymZMod p as (d + 1) + (a : ZMod p)⁻¹ * elemSymZMod p as d

private def filteredOdds (n : ℕ) (P : ℕ → Bool) : List ℕ :=
  ((List.range n).filter P).map (fun i ↦ 2 * i + 1)

private def filteredOddsIco (lo len : ℕ) (P : ℕ → Bool) : List ℕ :=
  (((List.range len).map (lo + ·)).filter P).map (fun i ↦ 2 * i + 1)

private lemma filteredOdds_nodup (n : ℕ) (P : ℕ → Bool) : (filteredOdds n P).Nodup :=
  List.Nodup.map (fun _ _ h ↦ by omega) (List.Nodup.filter P List.nodup_range)

private lemma mem_filteredOdds_iff {n : ℕ} {P : ℕ → Bool} {a : ℕ} :
    a ∈ filteredOdds n P ↔ ∃ i < n, P i = true ∧ 2 * i + 1 = a := by
  simp [filteredOdds, and_assoc]

private lemma filteredOddsIco_add (lo a b : ℕ) (P : ℕ → Bool) :
    filteredOddsIco lo (a + b) P = filteredOddsIco lo a P ++ filteredOddsIco (lo + a) b P := by
  unfold filteredOddsIco
  rw [List.range_add, List.map_append, List.filter_append, List.map_append]
  congr 3
  rw [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  dsimp only [Function.comp_def]
  omega

private lemma filteredOddsIco_eq_nil_of_le {lo len n : ℕ} {P : ℕ → Bool} (h : n ≤ lo) :
    filteredOddsIco lo len (fun i ↦ decide (i < n) && P i) = [] := by
  unfold filteredOddsIco
  have hnil : (((List.range len).map (lo + ·)).filter (fun i ↦ decide (i < n) && P i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    omega
  rw [hnil]; rfl

private lemma filteredOddsIco_zero_eq {n m : ℕ} (hnm : n ≤ m) (P : ℕ → Bool) :
    filteredOddsIco 0 m (fun i ↦ decide (i < n) && P i) = filteredOdds n P := by
  have hm : m = n + (m - n) := by omega
  rw [hm, filteredOddsIco_add, zero_add, filteredOddsIco_eq_nil_of_le le_rfl, List.append_nil]
  unfold filteredOddsIco filteredOdds
  have hmap : (List.range n).map (0 + ·) = List.range n := by simp
  rw [hmap]
  congr 1
  refine List.filter_congr fun i hi ↦ ?_
  have hlt : i < n := List.mem_range.mp hi
  simp [hlt]

private lemma elemSymZMod_append (p : ℕ) (L₁ L₂ : List ℕ) (d : ℕ) :
    elemSymZMod p (L₁ ++ L₂) d =
      ∑ j ∈ Finset.range (d + 1), elemSymZMod p L₁ j * elemSymZMod p L₂ (d - j) := by
  induction L₁ generalizing d with
  | nil =>
    rw [List.nil_append, Finset.sum_eq_single 0]
    · simp [elemSymZMod]
    · intro j _ hj0
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      simp [elemSymZMod]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h
  | cons a as ih =>
    cases d with
    | zero => simp [elemSymZMod]
    | succ d' =>
      rw [List.cons_append, elemSymZMod, ih (d' + 1), ih d',
        Finset.sum_range_succ'
          (f := fun j ↦ elemSymZMod p (a :: as) j * elemSymZMod p L₂ (d' + 1 - j)),
        Finset.sum_range_succ'
          (f := fun j ↦ elemSymZMod p as j * elemSymZMod p L₂ (d' + 1 - j))]
      simp only [elemSymZMod, Nat.sub_zero, one_mul, Nat.succ_sub_succ_eq_sub]
      rw [Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

private def dpPow (p n : ℕ) (P : ℕ → Bool) : ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ × ℕ)
  | lo, 0 =>
      if lo < n && P lo then (powModFuel (2 * lo + 1) (p - 2) p 8, 0, 0, 0, 0)
      else (0, 0, 0, 0, 0)
  | lo, k + 1 =>
      if n ≤ lo then (0, 0, 0, 0, 0)
      else
        let (a1, a2, a3, a4, a5) := dpPow p n P lo k
        let (b1, b2, b3, b4, b5) := dpPow p n P (lo + 2 ^ k) k
        ((a1 + b1) % p,
         (a2 + a1 * b1 + b2) % p,
         (a3 + a2 * b1 + a1 * b2 + b3) % p,
         (a4 + a3 * b1 + a2 * b2 + a1 * b3 + b4) % p,
         (a5 + a4 * b1 + a3 * b2 + a2 * b3 + a1 * b4 + b5) % p)

private def elemSymMod (p d n : ℕ) (P : ℕ → Bool) : ℕ :=
  let v := dpPow p n P 0 8
  match d with
  | 1 => v.1 | 2 => v.2.1 | 3 => v.2.2.1 | 4 => v.2.2.2.1 | 5 => v.2.2.2.2 | _ => 0

private lemma dpPow_lt {p n : ℕ} (hp : 0 < p) (P : ℕ → Bool) (lo k : ℕ) :
    let v := dpPow p n P lo (k + 1)
    v.1 < p ∧ v.2.1 < p ∧ v.2.2.1 < p ∧ v.2.2.2.1 < p ∧ v.2.2.2.2 < p := by
  dsimp only [dpPow]
  split_ifs
  · exact ⟨hp, hp, hp, hp, hp⟩
  · exact ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩

private lemma dpPow_cast {p n : ℕ} [Fact p.Prime] (hp_lt : p < 256) (P : ℕ → Bool) (lo k : ℕ)
    (hndvd : ∀ a ∈ filteredOddsIco lo (2 ^ k) (fun i ↦ decide (i < n) && P i), ¬ p ∣ a) :
    let L := filteredOddsIco lo (2 ^ k) (fun i ↦ decide (i < n) && P i)
    let v := dpPow p n P lo k
    (v.1 : ZMod p) = elemSymZMod p L 1 ∧ (v.2.1 : ZMod p) = elemSymZMod p L 2 ∧
    (v.2.2.1 : ZMod p) = elemSymZMod p L 3 ∧ (v.2.2.2.1 : ZMod p) = elemSymZMod p L 4 ∧
    (v.2.2.2.2 : ZMod p) = elemSymZMod p L 5 := by
  induction k generalizing lo with
  | zero =>
    dsimp only [dpPow]
    have hL : filteredOddsIco lo 1 (fun i ↦ decide (i < n) && P i) =
        if lo < n && P lo then [2 * lo + 1] else [] := by
      unfold filteredOddsIco
      simp only [List.range_one, List.map_cons, List.map_nil, add_zero, List.filter_cons,
        List.filter_nil]
      split_ifs <;> rfl
    rw [pow_zero] at hndvd ⊢
    rw [hL]
    split_ifs with hcond
    · have hnd : ¬ p ∣ 2 * lo + 1 :=
        hndvd (2 * lo + 1) (by rw [hL, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]; simp)
      simp [elemSymZMod, powModFuel_inv_cast hp_lt hnd]
    · simp [elemSymZMod]
  | succ k ih =>
    dsimp only [dpPow]
    split_ifs with hle
    · rw [filteredOddsIco_eq_nil_of_le hle]
      simp [elemSymZMod]
    · have hsplit :
          filteredOddsIco lo (2 ^ (k + 1)) (fun i ↦ decide (i < n) && P i) =
            filteredOddsIco lo (2 ^ k) (fun i ↦ decide (i < n) && P i) ++
            filteredOddsIco (lo + 2 ^ k) (2 ^ k) (fun i ↦ decide (i < n) && P i) := by
        rw [pow_succ, mul_two, filteredOddsIco_add]
      have hnd1 : ∀ a ∈ filteredOddsIco lo (2 ^ k) (fun i ↦ decide (i < n) && P i), ¬ p ∣ a :=
        fun a ha ↦ hndvd a (hsplit ▸ List.mem_append_left _ ha)
      have hnd2 :
          ∀ a ∈ filteredOddsIco (lo + 2 ^ k) (2 ^ k) (fun i ↦ decide (i < n) && P i), ¬ p ∣ a :=
        fun a ha ↦ hndvd a (hsplit ▸ List.mem_append_right _ ha)
      obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := ih lo hnd1
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := ih (lo + 2 ^ k) hnd2
      rw [hsplit]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      all_goals
        rw [elemSymZMod_append]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.sub_self, elemSymZMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
          ha1, ha2, ha3, ha4, ha5, hb1, hb2, hb3, hb4, hb5]
        ring

private lemma elemSymQ_rep {p : ℕ} [Fact p.Prime] (vals : List ℕ)
    (hndvd : ∀ a ∈ vals, ¬ p ∣ a) (d : ℕ) :
    ∃ (N : ℤ) (D : ℕ), ¬ p ∣ D ∧
      elemSymQ vals d = (N : ℚ) / (D : ℚ) ∧
      (N : ZMod p) * (D : ZMod p)⁻¹ = elemSymZMod p vals d := by
  have hp : p.Prime := Fact.out
  induction vals generalizing d with
  | nil =>
    cases d with
    | zero => exact ⟨1, 1, hp.not_dvd_one, by simp [elemSymQ], by simp [elemSymZMod]⟩
    | succ _ => exact ⟨0, 1, hp.not_dvd_one, by simp [elemSymQ], by simp [elemSymZMod]⟩
  | cons a as ih =>
    cases d with
    | zero => exact ⟨1, 1, hp.not_dvd_one, by simp [elemSymQ], by simp [elemSymZMod]⟩
    | succ d' =>
      have ha : ¬ p ∣ a := hndvd a List.mem_cons_self
      have ha0 : a ≠ 0 := fun h ↦ ha (by rw [h]; exact dvd_zero p)
      have has : ∀ x ∈ as, ¬ p ∣ x := fun x hx ↦ hndvd x (List.mem_cons_of_mem a hx)
      obtain ⟨N₁, D₁, hD₁, hQ₁, hZ₁⟩ := ih has (d' + 1)
      obtain ⟨N₂, D₂, hD₂, hQ₂, hZ₂⟩ := ih has d'
      have hD₁0 : D₁ ≠ 0 := fun h ↦ hD₁ (by rw [h]; exact dvd_zero p)
      have hD₂0 : D₂ ≠ 0 := fun h ↦ hD₂ (by rw [h]; exact dvd_zero p)
      refine ⟨N₁ * (a * D₂ : ℕ) + N₂ * (D₁ : ℕ), D₁ * a * D₂, ?_, ?_, ?_⟩
      · intro hdvd
        rcases hp.dvd_mul.mp hdvd with h12 | h3
        · rcases hp.dvd_mul.mp h12 with h1 | h2
          · exact hD₁ h1
          · exact ha h2
        · exact hD₂ h3
      · simp only [elemSymQ, hQ₁, hQ₂]
        have : (D₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₁0
        have : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₂0
        have : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
        push_cast; field_simp
      · simp only [elemSymZMod, ← hZ₁, ← hZ₂]
        have : (D₁ : ZMod p) ≠ 0 := fun h ↦ hD₁ ((ZMod.natCast_eq_zero_iff D₁ p).mp h)
        have : (D₂ : ZMod p) ≠ 0 := fun h ↦ hD₂ ((ZMod.natCast_eq_zero_iff D₂ p).mp h)
        have : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.natCast_eq_zero_iff a p).mp h)
        push_cast; field_simp

private lemma padicValRat_elemSymQ_eq_zero {p d n : ℕ} [Fact p.Prime] (hp_lt : p < 256)
    (hn : n ≤ 256) (hd1 : 1 ≤ d) (hd5 : d ≤ 5) {P : ℕ → Bool}
    (hndvd : ∀ a ∈ filteredOdds n P, ¬ p ∣ a) (hmod : elemSymMod p d n P ≠ 0) :
    elemSymQ (filteredOdds n P) d ≠ 0 ∧ padicValRat p (elemSymQ (filteredOdds n P) d) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨N, D, hD, hQ, hZ⟩ := elemSymQ_rep (p := p) (filteredOdds n P) hndvd d
  have hD0 : D ≠ 0 := fun h ↦ hD (by rw [h]; exact dvd_zero p)
  have hL : filteredOddsIco 0 (2 ^ 8) (fun i ↦ decide (i < n) && P i) = filteredOdds n P :=
    filteredOddsIco_zero_eq hn P
  have hndvd' : ∀ a ∈ filteredOddsIco 0 (2 ^ 8) (fun i ↦ decide (i < n) && P i), ¬ p ∣ a := by
    rw [hL]; exact hndvd
  have hcast := dpPow_cast hp_lt P 0 8 hndvd'
  rw [hL] at hcast
  have hlt_all := dpPow_lt (n := n) hp.pos P 0 7
  have hmod_lt : elemSymMod p d n P < p := by
    interval_cases d <;> simp only [elemSymMod] <;> tauto
  have hmod_cast : ((elemSymMod p d n P : ℕ) : ZMod p) = elemSymZMod p (filteredOdds n P) d := by
    interval_cases d <;> simp only [elemSymMod] <;> tauto
  have hz_ne : elemSymZMod p (filteredOdds n P) d ≠ 0 := by
    rw [← hmod_cast]
    intro h0
    exact hmod (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ p).mp h0) hmod_lt)
  have hNz : (N : ZMod p) ≠ 0 := fun h0 ↦ hz_ne (by rw [← hZ, h0, zero_mul])
  have hN_ndvd : ¬ (p : ℤ) ∣ N := fun hd ↦ hNz ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr hd)
  have hN0 : N ≠ 0 := fun h ↦ hN_ndvd (by rw [h]; exact dvd_zero _)
  have hNq : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN0
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
  refine ⟨by rw [hQ]; exact div_ne_zero hNq hDq, ?_⟩
  rw [hQ, padicValRat.div hNq hDq, padicValRat.of_int, padicValRat.of_nat,
    multiplicity_eq_zero_of_not_dvd' hD0 hD]
  have hNv : padicValInt p N = 0 := by
    rw [padicValInt]
    exact multiplicity_eq_zero_of_not_dvd' (Int.natAbs_ne_zero.mpr hN0)
      (fun hd ↦ hN_ndvd (Int.natCast_dvd.mpr hd))
  rw [hNv]; norm_num

private lemma elemSymQ_eq_sum_powersetCard {L : List ℕ} (hnd : L.Nodup) (d : ℕ) :
    elemSymQ L d = ∑ U ∈ L.toFinset.powersetCard d, ∏ a ∈ U, (1 : ℚ) / (a : ℚ) := by
  induction L generalizing d with
  | nil =>
    cases d with
    | zero => simp [elemSymQ]
    | succ d' =>
      have hempty : (∅ : Finset ℕ).powersetCard (d' + 1) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun U hU ↦ by
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hU
          rw [Finset.subset_empty.mp hsub] at hcard
          simp at hcard
      simp [elemSymQ, hempty]
  | cons a as ih =>
    obtain ⟨ha_not, hnd_as⟩ := List.nodup_cons.mp hnd
    have ha_fin : a ∉ as.toFinset := by simpa using ha_not
    cases d with
    | zero => simp [elemSymQ]
    | succ d' =>
      rw [elemSymQ, ih hnd_as (d' + 1), ih hnd_as d', List.toFinset_cons,
        Finset.powersetCard_succ_insert ha_fin, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU ↦ ?_
          rw [Finset.prod_insert (fun h ↦ ha_fin ((Finset.mem_powersetCard.mp hU).1 h))]
        · intro U₁ hU₁ U₂ hU₂ heq
          have ha1 : a ∉ U₁ := fun h ↦ ha_fin ((Finset.mem_powersetCard.mp hU₁).1 h)
          have ha2 : a ∉ U₂ := fun h ↦ ha_fin ((Finset.mem_powersetCard.mp hU₂).1 h)
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
            congr_arg (fun s ↦ s.erase a) heq
      · rw [Finset.disjoint_left]
        intro U hU1 hU2
        obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU2
        exact ha_fin ((Finset.mem_powersetCard.mp hU1).1 (Finset.mem_insert_self a V))

private lemma sum_strictMono_filter_eq_elemSymQ (n d : ℕ) (P : ℕ → Bool) :
    ∑ k ∈ (Finset.univ.filter fun k : {k : Fin d → Fin n // StrictMono k} ↦
        ∀ j : Fin d, P (k.1 j : ℕ) = true),
        ∏ j : Fin d, (1 : ℚ) / (2 * (k.1 j : ℕ) + 1 : ℚ) =
      elemSymQ (filteredOdds n P) d := by
  rw [elemSymQ_eq_sum_powersetCard (filteredOdds_nodup n P) d]
  refine Finset.sum_bij
    (fun k _ ↦ Finset.univ.image (fun j : Fin d ↦ 2 * (k.1 j : ℕ) + 1))
    (fun k hk ↦ ?_) (fun a _ b _ hab ↦ ?_) (fun U hU ↦ ?_) (fun k _ ↦ ?_)
  · have hP : ∀ j : Fin d, P (k.1 j : ℕ) = true := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [List.mem_toFinset, mem_filteredOdds_iff]
      exact ⟨(k.1 j : ℕ), (k.1 j).2, hP j, rfl⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ k.2.injective (Fin.ext (by omega))),
        Finset.card_fin]
  · have hmono_a : StrictMono (fun j : Fin d ↦ 2 * (a.1 j : ℕ) + 1) :=
      fun x y hxy ↦ by have : (a.1 x : ℕ) < (a.1 y : ℕ) := a.2 hxy; dsimp only; omega
    have hmono_b : StrictMono (fun j : Fin d ↦ 2 * (b.1 j : ℕ) + 1) :=
      fun x y hxy ↦ by have : (b.1 x : ℕ) < (b.1 y : ℕ) := b.2 hxy; dsimp only; omega
    have hcard_a : (Finset.univ.image (fun j : Fin d ↦ 2 * (a.1 j : ℕ) + 1)).card = d := by
      rw [Finset.card_image_of_injective _ hmono_a.injective, Finset.card_fin]
    have h1 := Finset.orderEmbOfFin_unique hcard_a
      (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) hmono_a
    have h2 := Finset.orderEmbOfFin_unique hcard_a
      (fun x ↦ by rw [hab]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)) hmono_b
    have heq := h1.trans h2.symm
    apply Subtype.ext; funext j
    have hv := congr_fun heq j
    exact Fin.ext (by omega)
  · obtain ⟨hU_sub, hU_card⟩ := Finset.mem_powersetCard.mp hU
    let e : Fin d ↪o ℕ := U.orderEmbOfFin hU_card
    have he_mem : ∀ j : Fin d, ∃ i < n, P i = true ∧ 2 * i + 1 = e j := fun j ↦
      mem_filteredOdds_iff.mp (List.mem_toFinset.mp (hU_sub (Finset.orderEmbOfFin_mem U hU_card j)))
    let f : Fin d → Fin n := fun j ↦
      ⟨(e j - 1) / 2, by obtain ⟨i, hi, _, h2⟩ := he_mem j; omega⟩
    have hf_val : ∀ j : Fin d, 2 * (f j : ℕ) + 1 = e j := fun j ↦ by
      obtain ⟨i, _, _, h2⟩ := he_mem j
      change 2 * ((e j - 1) / 2) + 1 = e j; omega
    have hf_mono : StrictMono f := fun x y hxy ↦ Fin.lt_def.mpr (by
      have hlt : e x < e y := e.strictMono hxy
      have hx := hf_val x; have hy := hf_val y; omega)
    refine ⟨⟨f, hf_mono⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩, ?_⟩
    · obtain ⟨i, _, hPi, h2⟩ := he_mem j
      have hfi : (f j : ℕ) = i := by have := hf_val j; omega
      rw [hfi]; exact hPi
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, hf_val]
      constructor
      · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem U hU_card j
      · intro hx
        have hrange := Finset.range_orderEmbOfFin U hU_card
        exact (hrange ▸ hx : x ∈ Set.range e)
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ k.2.injective (Fin.ext (by omega)))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast; rfl

private lemma not_dvd_odd_of_lt_three_mul {n p i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hhi : 2 * n - 1 < 3 * p) (hi : i < n) (hne : i ≠ (p - 1) / 2) :
    ¬ p ∣ 2 * i + 1 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hle : 2 * i + 1 ≤ 2 * n - 1 := by omega
  rintro ⟨t, ht⟩
  have ht_odd : t % 2 = 1 := by
    have h1 : (2 * i + 1) % 2 = 1 := by omega
    rw [ht, Nat.mul_mod, hp_odd] at h1; omega
  rcases t with _ | _ | _ | t
  · omega
  · omega
  · omega
  · nlinarith

/-- Single-prime criterion for all-ones tuples: if `p < 256` is an odd prime with `p ≤ 2n - 1 < 3p`
and `elemSymMod p (r - 1) n (· != (p - 1) / 2) ≠ 0`, then `oddMHS n (fun _ ↦ 1)` is not an
integer. -/
private lemma not_isInt_ones_of_single_prime {r n p : ℕ} (hr : 2 ≤ r) (hr6 : r ≤ 6)
    (hrn : r ≤ n) (hn : n ≤ 256)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp_lt : p < 256) (hlo : p ≤ 2 * n - 1) (hhi : 2 * n - 1 < 3 * p)
    (hmod : elemSymMod p (r - 1) n (fun i ↦ i != (p - 1) / 2) ≠ 0) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n (fun _ : Fin r ↦ 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let k₀ : ℕ := (p - 1) / 2
  have hk₀_lt : k₀ < n := by omega
  have hk₀_val : 2 * k₀ + 1 = p := by omega
  let L := filteredOdds n (fun i ↦ i != k₀)
  have hndvd_other : ∀ a ∈ L, ¬ p ∣ a := by
    intro a ha
    obtain ⟨i, hi, hne, rfl⟩ := mem_filteredOdds_iff.mp ha
    exact not_dvd_odd_of_lt_three_mul hp hp2 hhi hi (bne_iff_ne.mp hne)
  have hU_split :
      oddMHS n (fun _ : Fin r ↦ 1) =
        ((1 : ℚ) / (p : ℚ)) * elemSymQ L (r - 1) + elemSymQ L r := by
    rw [oddMHS_def]
    have hall :
        ∑ k : {k : Fin r → Fin n // StrictMono k},
            ∏ j : Fin r, (1 : ℚ) / ((2 * (k.1 j : ℕ) + 1 : ℚ) ^ 1) =
          elemSymQ (filteredOdds n (fun _ ↦ true)) r := by
      have h := sum_strictMono_filter_eq_elemSymQ n r (fun _ ↦ true)
      simpa only [pow_one, implies_true, Finset.filter_true] using h
    have hp_not_mem : p ∉ L := fun hmem ↦ hndvd_other p hmem dvd_rfl
    have hset_eq : (filteredOdds n (fun _ ↦ true)).toFinset = (p :: L).toFinset := by
      ext a
      simp only [L, List.toFinset_cons, List.mem_toFinset, mem_filteredOdds_iff,
        Finset.mem_insert, bne_iff_ne]
      constructor
      · rintro ⟨i, hi, _, rfl⟩
        by_cases hik : i = k₀
        · left; subst hik; exact hk₀_val
        · right; exact ⟨i, hi, hik, rfl⟩
      · rintro (rfl | ⟨i, hi, _, rfl⟩)
        · exact ⟨k₀, hk₀_lt, trivial, hk₀_val⟩
        · exact ⟨i, hi, trivial, rfl⟩
    have hnd_cons : (p :: L).Nodup := List.nodup_cons.mpr ⟨hp_not_mem, filteredOdds_nodup n _⟩
    have hr_succ : r = (r - 1) + 1 := by omega
    rw [hall, elemSymQ_eq_sum_powersetCard (filteredOdds_nodup n _) r, hset_eq,
      ← elemSymQ_eq_sum_powersetCard hnd_cons r]
    conv_lhs => rw [hr_succ]
    rw [elemSymQ, ← hr_succ, add_comm]
  obtain ⟨hE1_ne, hE1_val⟩ :=
    padicValRat_elemSymQ_eq_zero hp_lt hn (by omega) (by omega) hndvd_other hmod
  set A : ℚ := ((1 : ℚ) / (p : ℚ)) * elemSymQ L (r - 1)
  set B : ℚ := elemSymQ L r
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hA_ne : A ≠ 0 := mul_ne_zero (one_div_ne_zero hpq) hE1_ne
  have hA_val : padicValRat p A = -1 := by
    rw [padicValRat.mul (one_div_ne_zero hpq) hE1_ne,
      padicValRat.div one_ne_zero hpq, padicValRat.one, padicValRat.self hp.one_lt, hE1_val]
    norm_num
  have hsum_val : padicValRat p (oddMHS n (fun _ : Fin r ↦ 1)) = -1 := by
    rw [hU_split]
    by_cases hB0 : B = 0
    · rw [hB0, add_zero, hA_val]
    · obtain ⟨N, D, hD, hBQ, _⟩ := elemSymQ_rep (p := p) L hndvd_other r
      have hD0 : D ≠ 0 := fun h ↦ hD (by rw [h]; exact dvd_zero p)
      have hN0 : N ≠ 0 := fun h0 ↦ hB0 (by dsimp [B]; rw [hBQ, h0, Int.cast_zero, zero_div])
      have hB_ge : 0 ≤ padicValRat p B := by
        dsimp only [B]
        rw [hBQ, padicValRat.div (Int.cast_ne_zero.mpr hN0) (Nat.cast_ne_zero.mpr hD0),
          padicValRat.of_int, padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd' hD0 hD]
        simp
      have hAB_ne : A + B ≠ 0 := by rw [← hU_split]; exact ne_of_gt (oddMHS_pos hrn _)
      rw [padicValRat.add_eq_of_lt hAB_ne hA_ne hB0 (by omega), hA_val]
  exact not_isInt_of_padicValRat_neg' (by omega : padicValRat p (oddMHS n (fun _ : Fin r ↦ 1)) < 0)

/-- Single-prime criterion for tuples `(s₁, 1, ..., 1)` with `2 ≤ s₁`: if `p < 256` is an odd
prime with `p ≤ 2 * (n - r) + 1`, `2n - 1 < 3p`, and `elemSymMod p r' n (· > (p-1)/2) ≠ 0`,
then `oddMHS n (Fin.cons s₁ (fun _ ↦ 1))` is not an integer. -/
private lemma not_isInt_cons_ones_of_single_prime {r' n p s₁ : ℕ} (hr' : 1 ≤ r') (hr'5 : r' ≤ 5)
    (hrn : r' + 1 ≤ n) (hn : n ≤ 256) (hs₁ : 2 ≤ s₁)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp_lt : p < 256)
    (hlo : p ≤ 2 * (n - (r' + 1)) + 1) (hhi : 2 * n - 1 < 3 * p)
    (hmod : elemSymMod p r' n (fun i ↦ (p - 1) / 2 < i) ≠ 0) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n (Fin.cons s₁ (fun _ : Fin r' ↦ 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let k₀ : ℕ := (p - 1) / 2
  have hk₀_lt : k₀ < n := by omega
  have hk₀_val : 2 * k₀ + 1 = p := by omega
  have hmult : ∀ i : Fin n, multiplicity p (2 * (i : ℕ) + 1) = if (i : ℕ) = k₀ then 1 else 0 := by
    intro i
    split_ifs with hik
    · rw [hik, hk₀_val, Nat.Prime.multiplicity_self]
    · exact multiplicity_eq_zero_of_not_dvd' (by omega)
        (not_dvd_odd_of_lt_three_mul hp hp2 hhi i.2 hik)
  have hndvd_tail : ∀ a ∈ filteredOdds n (fun i ↦ k₀ < i), ¬ p ∣ a := by
    intro a ha
    obtain ⟨i, hi, hgt, rfl⟩ := mem_filteredOdds_iff.mp ha
    simp only [decide_eq_true_eq] at hgt
    exact not_dvd_odd_of_lt_three_mul hp hp2 hhi hi (by omega)
  let s : Fin (r' + 1) → ℕ := Fin.cons s₁ (fun _ : Fin r' ↦ 1)
  let term : {k : Fin (r' + 1) → Fin n // StrictMono k} → ℚ :=
    fun κ ↦ ∏ j : Fin (r' + 1), (1 : ℚ) / ((2 * (κ.1 j : ℕ) + 1 : ℚ) ^ (s j))
  let A_set := Finset.univ.filter fun κ : {k : Fin (r' + 1) → Fin n // StrictMono k} ↦
    (κ.1 0 : ℕ) = k₀
  let B_set := Finset.univ.filter fun κ : {k : Fin (r' + 1) → Fin n // StrictMono k} ↦
    ¬ (κ.1 0 : ℕ) = k₀
  have hsplit : oddMHS n s = (∑ κ ∈ A_set, term κ) + ∑ κ ∈ B_set, term κ := by
    rw [oddMHS_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun κ : {k : Fin (r' + 1) → Fin n // StrictMono k} ↦ (κ.1 0 : ℕ) = k₀)]
  have hA_eq :
      ∑ κ ∈ A_set, term κ =
        ((1 : ℚ) / ((p : ℚ) ^ s₁)) * elemSymQ (filteredOdds n (fun i ↦ k₀ < i)) r' := by
    rw [← sum_strictMono_filter_eq_elemSymQ n r' (fun i ↦ k₀ < i), Finset.mul_sum]
    refine Finset.sum_bij
      (fun κ _ ↦ ⟨fun j : Fin r' ↦ κ.1 j.succ, fun a b hab ↦ κ.2 (Fin.succ_lt_succ_iff.mpr hab)⟩)
      (fun κ hκ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by
        have h0 : (κ.1 0 : ℕ) = k₀ := (Finset.mem_filter.mp hκ).2
        have hlt : (κ.1 0 : ℕ) < (κ.1 j.succ : ℕ) := κ.2 (Fin.succ_pos j)
        simp only [decide_eq_true_eq]; omega⟩)
      (fun a ha b hb hab ↦ by
        have ha0 : (a.1 0 : ℕ) = k₀ := (Finset.mem_filter.mp ha).2
        have hb0 : (b.1 0 : ℕ) = k₀ := (Finset.mem_filter.mp hb).2
        apply Subtype.ext; funext j
        induction j using Fin.cases with
        | zero => exact Fin.ext (by rw [ha0, hb0])
        | succ i =>
          have h := congr_arg (fun x : {k : Fin r' → Fin n // StrictMono k} ↦ x.1 i) hab
          exact h)
      (fun kt hkt ↦ by
        have hgt : ∀ j : Fin r', k₀ < (kt.1 j : ℕ) := fun j ↦ by
          simpa using (Finset.mem_filter.mp hkt).2 j
        let f : Fin (r' + 1) → Fin n := Fin.cons ⟨k₀, hk₀_lt⟩ kt.1
        have hf : StrictMono f := fun a b hab ↦ by
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ j => simpa [f, Fin.lt_def] using hgt j
          | succ i =>
            induction b using Fin.cases with
            | zero => exact absurd hab (not_lt_of_ge (Fin.zero_le _))
            | succ j => simpa [f] using kt.2 (Fin.succ_lt_succ_iff.mp hab)
        refine ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
        apply Subtype.ext; funext j; simp [f])
      (fun κ hκ ↦ by
        have h0 : (κ.1 0 : ℕ) = k₀ := (Finset.mem_filter.mp hκ).2
        dsimp only [term, s]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, pow_one, h0]
        congr 1
        have hp_cast : (2 * (k₀ : ℚ) + 1 : ℚ) = (p : ℚ) := by exact_mod_cast hk₀_val
        rw [hp_cast])
  obtain ⟨hE_ne, hE_val⟩ := padicValRat_elemSymQ_eq_zero hp_lt hn hr' hr'5 hndvd_tail hmod
  have hpq : (p : ℚ) ^ s₁ ≠ 0 := pow_ne_zero s₁ (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hA_ne : ∑ κ ∈ A_set, term κ ≠ 0 := by
    rw [hA_eq]; exact mul_ne_zero (one_div_ne_zero hpq) hE_ne
  have hA_val : padicValRat p (∑ κ ∈ A_set, term κ) = -(s₁ : ℤ) := by
    rw [hA_eq, padicValRat.mul (one_div_ne_zero hpq) hE_ne,
      padicValRat.div one_ne_zero hpq, padicValRat.one, padicValRat.pow,
      padicValRat.self hp.one_lt, hE_val]
    omega
  have hsum_val : padicValRat p (oddMHS n s) = -(s₁ : ℤ) := by
    rw [hsplit]
    by_cases hBne : B_set.Nonempty
    · have hB_ge : (-1 : ℤ) ≤ padicValRat p (∑ κ ∈ B_set, term κ) := by
        refine padicValRat_sum_ge_of_pos' B_set p term
          (fun κ _ ↦ Finset.prod_pos fun _ _ ↦ by positivity) (-1) (fun κ hκ ↦ ?_) hBne
        have hne0 : (κ.1 0 : ℕ) ≠ k₀ := (Finset.mem_filter.mp hκ).2
        dsimp only [term]
        rw [padicValRat_prod' Finset.univ p _ (fun _ _ ↦ by positivity)]
        have hterm_val : ∀ j : Fin (r' + 1),
            padicValRat p ((1 : ℚ) / ((2 * (κ.1 j : ℕ) + 1 : ℚ) ^ (s j))) =
              if (κ.1 j : ℕ) = k₀ then -1 else 0 := fun j ↦ by
          have hpow_ne : (2 * (κ.1 j : ℕ) + 1 : ℚ) ^ (s j) ≠ 0 := by positivity
          rw [padicValRat.div one_ne_zero hpow_ne, padicValRat.one, zero_sub, padicValRat.pow]
          have hcast : (2 * (κ.1 j : ℕ) + 1 : ℚ) = ((2 * (κ.1 j : ℕ) + 1 : ℕ) : ℚ) := by
            push_cast; rfl
          rw [hcast, padicValRat.of_nat, hmult (κ.1 j)]
          split_ifs with hjk
          · have hj_ne0 : j ≠ 0 := fun h ↦ hne0 (by rwa [← h])
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
            simp [s]
          · simp
        simp_rw [hterm_val]
        by_cases hex : ∃ j₀ : Fin (r' + 1), (κ.1 j₀ : ℕ) = k₀
        · obtain ⟨j₀, hj₀⟩ := hex
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hne
            have hjk : (κ.1 j : ℕ) ≠ k₀ := fun h ↦
              hne (κ.2.injective (Fin.ext (by rw [h, hj₀])))
            simp [hjk]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · push Not at hex
          have hzero : ∑ j : Fin (r' + 1), (if (κ.1 j : ℕ) = k₀ then (-1 : ℤ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
          omega
      have hB_ne : ∑ κ ∈ B_set, term κ ≠ 0 :=
        ne_of_gt (Finset.sum_pos (fun κ _ ↦ Finset.prod_pos fun _ _ ↦ by positivity) hBne)
      have hAB_ne : (∑ κ ∈ A_set, term κ) + ∑ κ ∈ B_set, term κ ≠ 0 := by
        rw [← hsplit]; exact ne_of_gt (oddMHS_pos hrn s)
      rw [padicValRat.add_eq_of_lt hAB_ne hA_ne hB_ne (by omega), hA_val]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBne, Finset.sum_empty, add_zero, hA_val]
  exact not_isInt_of_padicValRat_neg' (by omega : padicValRat p (oddMHS n s) < 0)

/-! ### 5. Small-Case Table Verification (`2 ≤ r ≤ 6`, `nSmall r < n ≤ lastFail r`) -/

private def checkRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, n => P n
  | k + 1, n => checkRange P k n && checkRange P k (n + 2 ^ k)

private lemma checkRange_spec {P : ℕ → Bool} {k n : ℕ} (h : checkRange P k n = true) :
    ∀ m : ℕ, n ≤ m → m < n + 2 ^ k → P m = true := by
  induction k generalizing n with
  | zero =>
    intro m h1 h2
    have hm : m = n := by omega
    subst hm; exact h
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases hlt : m < n + 2 ^ k
    · exact ih h.1 m h1 hlt
    · exact ih h.2 m (by omega) (by rw [pow_succ] at h2; omega)

private def checkOddWitness (r n p : ℕ) : Bool :=
  isPrime27k p && decide (p != 2) && decide (2 * r - 1 < p) &&
    decide ((2 * r - 1) * p ≤ 2 * n - 1) && decide (2 * n - 1 < (2 * r + 1) * p)

private def checkSingleWitness (r n p₁ p₂ : ℕ) : Bool :=
  isPrime27k p₁ && decide (p₁ != 2) && decide (p₁ < 256) && decide (p₁ ≤ 2 * n - 1) &&
    decide (2 * n - 1 < 3 * p₁) &&
    decide (elemSymMod p₁ (r - 1) n (fun i ↦ i != (p₁ - 1) / 2) != 0) &&
  isPrime27k p₂ && decide (p₂ != 2) && decide (p₂ < 256) && decide (p₂ ≤ 2 * (n - r) + 1) &&
    decide (2 * n - 1 < 3 * p₂) &&
    decide (elemSymMod p₂ (r - 1) n (fun i ↦ (p₂ - 1) / 2 < i) != 0)

private def checkSmallCell (r nHi : ℕ) (oddPs : List ℕ) (singles : List (ℕ × ℕ × ℕ))
    (n : ℕ) : Bool :=
  if nHi < n then true
  else oddPs.any (fun p ↦ checkOddWitness r n p) ||
    singles.any (fun entry ↦ decide (entry.1 == n) && checkSingleWitness r n entry.2.1 entry.2.2)

private def smallOddPrimes (r : ℕ) : List ℕ :=
  match r with
  | 3 => [7] | 4 => [11, 13] | 5 => [11, 13, 17, 19, 23] | 6 => [19, 23, 29, 31] | _ => []

private def smallSingles : ℕ → List (ℕ × ℕ × ℕ)
  | 2 => [(5, 7, 5), (6, 5, 5), (7, 5, 7)]
  | 3 => [(11, 17, 11), (12, 13, 11), (13, 11, 11), (14, 11, 11), (15, 11, 11),
      (16, 11, 13), (17, 13, 13), (25, 17, 19), (26, 19, 19), (27, 19, 19)]
  | 4 => [(21, 17, 17), (22, 17, 17), (23, 17, 17), (24, 17, 17), (25, 17, 19),
      (26, 19, 19), (27, 19, 19), (28, 19, 23), (29, 23, 23), (30, 23, 23),
      (31, 23, 29), (32, 23, 23), (33, 23, 23), (34, 23, 29), (35, 31, 29),
      (36, 29, 29), (37, 29, 29), (38, 29, 29), (59, 41, 41)]
  | 5 => [(72, 53, 53), (73, 53, 53), (74, 53, 53), (75, 53, 53), (76, 53, 53),
      (127, 89, 89), (128, 89, 89), (129, 97, 89), (130, 97, 89)]
  | 6 => [(124, 83, 89), (125, 89, 89), (126, 89, 89), (150, 101, 101), (151, 101, 103),
      (152, 103, 103), (153, 103, 103), (154, 103, 107), (155, 107, 107), (156, 107, 107),
      (157, 107, 107), (158, 107, 107), (159, 107, 107), (202, 137, 137), (203, 137, 137)]
  | _ => []

private lemma chk_small2 : checkRange
    (checkSmallCell 2 (lastFail 2) (smallOddPrimes 2) (smallSingles 2)) 2 (nSmall 2 + 1) = true :=
  by decide
private lemma chk_small3 : checkRange
    (checkSmallCell 3 (lastFail 3) (smallOddPrimes 3) (smallSingles 3)) 5 (nSmall 3 + 1) = true :=
  by decide
private lemma chk_small4 : checkRange
    (checkSmallCell 4 (lastFail 4) (smallOddPrimes 4) (smallSingles 4)) 6 (nSmall 4 + 1) = true :=
  by decide
private lemma chk_small5 : checkRange
    (checkSmallCell 5 (lastFail 5) (smallOddPrimes 5) (smallSingles 5)) 7 (nSmall 5 + 1) = true :=
  by decide
private lemma chk_small6 : checkRange
    (checkSmallCell 6 (lastFail 6) (smallOddPrimes 6) (smallSingles 6)) 7 (nSmall 6 + 1) = true :=
  by decide

private lemma not_isInt_of_checkSmallCell {r n nLo nHi k : ℕ} {oddPs : List ℕ}
    {singles : List (ℕ × ℕ × ℕ)} (hr2 : 2 ≤ r) (hr6 : r ≤ 6) (hrn : r ≤ n) (hn256 : n ≤ 256)
    (hlo : nLo ≤ n) (hhi : n ≤ nHi) (hk : nHi < nLo + 2 ^ k)
    (hlt3 : (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) < 3)
    (hchk : checkRange (checkSmallCell r nHi oddPs singles) k nLo = true)
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  have hcell := checkRange_spec hchk n hlo (by omega)
  have hnot_gt : ¬ nHi < n := by omega
  simp only [checkSmallCell, hnot_gt, ↓reduceIte, Bool.or_eq_true] at hcell
  rcases hcell with hodd | hsing
  · obtain ⟨p, _, hp_chk⟩ := List.any_eq_true.mp hodd
    simp only [checkOddWitness, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp_chk
    obtain ⟨⟨⟨⟨hp_b, hp2⟩, hpr⟩, h1⟩, h2⟩ := hp_chk
    exact not_isInt_of_odd_prime (by omega) hrn (prime_of_isPrime27k hp_b) hp2 hpr h1 h2 s hs
  · obtain ⟨⟨n', p₁, p₂⟩, _, hentry⟩ := List.any_eq_true.mp hsing
    simp only [checkSingleWitness, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne] at hentry
    obtain ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp1_b, hp1_2⟩, hp1_lt⟩, hp1_lo⟩, hp1_hi⟩, hp1_m⟩, hp2_b⟩, hp2_2⟩,
      hp2_lt⟩, hp2_lo⟩, hp2_hi⟩, hp2_m⟩⟩ := hentry
    by_cases htail : ∃ j : Fin r, 1 ≤ (j : ℕ) ∧ 2 ≤ s j
    · have hle := oddMHS_le_third_of_tail_ge_two (n := n) hr2 hs htail
      have hlt1 : (oddMHS n s : ℝ) < 1 := by
        have hle_r :
            (oddMHS n s : ℝ) ≤ (((1 / 3 : ℚ) * oddMHS n (fun _ : Fin r ↦ 1) : ℚ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hle_r
        linarith
      exact not_isInt_of_pos_lt_one (oddMHS_pos hrn s) (by exact_mod_cast hlt1)
    · push Not at htail
      have htail1 : ∀ j : Fin r, 1 ≤ (j : ℕ) → s j = 1 := fun j hj ↦ by
        have h1 := hs j; have h2 := htail j hj; omega
      by_cases hs0 : s ⟨0, by omega⟩ = 1
      · have hs_eq : s = fun _ : Fin r ↦ 1 := by
          funext j
          by_cases hj : (j : ℕ) = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj
            rw [this, hs0]
          · exact htail1 j (by omega)
        rw [hs_eq]
        exact not_isInt_ones_of_single_prime hr2 hr6 hrn hn256 (prime_of_isPrime27k hp1_b)
          hp1_2 hp1_lt hp1_lo hp1_hi hp1_m
      · have hs0_ge : 2 ≤ s ⟨0, by omega⟩ := by
          have := hs ⟨0, by omega⟩; omega
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hs_eq : s = Fin.cons (s ⟨0, by omega⟩) (fun _ : Fin r' ↦ 1) := by
          funext j
          induction j using Fin.cases with
          | zero => rfl
          | succ i =>
            simp only [Fin.cons_succ]
            exact htail1 i.succ (by simp)
        rw [hs_eq]
        exact not_isInt_cons_ones_of_single_prime (by omega) (by omega) hrn hn256 hs0_ge
          (prime_of_isPrime27k hp2_b) hp2_2 hp2_lt (by simpa using hp2_lo) hp2_hi
          (by simpa using hp2_m)

private lemma not_isInt_of_r_2_to_6_le_lastFail {r n : ℕ} (hr2 : 2 ≤ r) (hr6 : r ≤ 6)
    (hrn : r ≤ n) (hn : n ≤ lastFail r) (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  by_cases hsm : n ≤ nSmall r
  · have hlt1 : (oddMHS n s : ℝ) < 1 := by
      have hle : (oddMHS n s : ℝ) ≤ (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) := by
        exact_mod_cast oddMHS_le_ones hs
      linarith [oddMHS_ones_lt_one_of_le_nSmall hr2 hr6 hsm]
    exact not_isInt_of_pos_lt_one (oddMHS_pos hrn s) (by exact_mod_cast hlt1)
  · have hlt3 := oddMHS_ones_lt_three_of_r_le_6 hr2 hr6 hn
    have h256 : n ≤ 256 := le_trans hn (by interval_cases r <;> decide)
    have hlo : nSmall r + 1 ≤ n := by omega
    interval_cases r
    · exact not_isInt_of_checkSmallCell (by omega) (by omega) hrn h256 hlo hn
        (by decide) hlt3 chk_small2 s hs
    · exact not_isInt_of_checkSmallCell (by omega) (by omega) hrn h256 hlo hn
        (by decide) hlt3 chk_small3 s hs
    · exact not_isInt_of_checkSmallCell (by omega) (by omega) hrn h256 hlo hn
        (by decide) hlt3 chk_small4 s hs
    · exact not_isInt_of_checkSmallCell (by omega) (by omega) hrn h256 hlo hn
        (by decide) hlt3 chk_small5 s hs
    · exact not_isInt_of_checkSmallCell (by omega) (by omega) hrn h256 hlo hn
        (by decide) hlt3 chk_small6 s hs

/-! ### 6. Prime Ladders for $B_r$ and Remark 2.7 (`1 ≤ r ≤ 20`) -/

private def checkSetBLadder (r cur endM : ℕ) : List ℕ → Bool
  | [] => decide (endM ≤ cur)
  | p :: ps =>
      if isPrime27k p && decide (r * p < cur) && decide (cur ≤ (r + 1) * p) then
        checkSetBLadder r ((r + 1) * p + 1) endM ps
      else false

private lemma mem_setB_of_checkSetBLadder {r cur endM : ℕ} {L : List ℕ}
    (hchk : checkSetBLadder r cur endM L = true) {m : ℕ} (h1 : cur ≤ m) (h2 : m < endM) :
    m ∈ setB r := by
  induction L generalizing cur with
  | nil =>
      simp only [checkSetBLadder, decide_eq_true_eq] at hchk
      omega
  | cons p ps ih =>
      simp only [checkSetBLadder] at hchk
      split_ifs at hchk with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hp_b, hlo⟩, _⟩ := hcond
      by_cases hm : m ≤ (r + 1) * p
      · rw [mem_setB_iff]
        exact ⟨p, prime_of_isPrime27k hp_b, lt_of_lt_of_le hlo h1, hm⟩
      · exact ih hchk (by omega)

private def setBLadder : ℕ → List ℕ
  | 1 => [3, 5, 7, 13, 23, 43, 83, 163, 317, 631, 1259, 2503, 5003]
  | 2 => [11, 13, 19, 23, 31, 43, 61, 89, 131, 193, 283, 421, 631, 941, 1409, 2113, 3169, 4751]
  | 3 => [11, 13, 17, 19, 23, 29, 37, 47, 61, 79, 103, 137, 181, 241, 317, 421, 557, 739, 983,
      1307, 1741, 2311, 3079, 4099]
  | 4 => [29, 31, 37, 43, 53, 61, 73, 89, 109, 131, 163, 199, 241, 293, 359, 443, 547, 683, 853,
      1063, 1327, 1657, 2069, 2579, 3221, 4021]
  | 5 => [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409,
      487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469]
  | 6 => [37, 43, 47, 53, 61, 71, 79, 89, 103, 113, 131, 151, 173, 199, 229, 263, 293, 337, 389,
      449, 523, 607, 701, 811, 941, 1097, 1279, 1489, 1733, 2017, 2351, 2741, 3191, 3719]
  | 7 => [37, 41, 43, 47, 53, 59, 67, 73, 83, 89, 101, 113, 127, 139, 157, 179, 199, 227, 257,
      293, 331, 373, 421, 479, 547, 619, 701, 797, 907, 1033, 1171, 1327, 1511, 1723, 1951,
      2221, 2531, 2887, 3299]
  | 8 => [53, 59, 61, 67, 73, 79, 83, 89, 97, 109, 113, 127, 139, 151, 167, 181, 199, 223, 241,
      271, 293, 317, 353, 397, 443, 491, 547, 613, 683, 761, 853, 953, 1069, 1201, 1327, 1489,
      1669, 1877, 2111, 2371, 2663, 2971, 3331]
  | 9 => [127, 139, 151, 167, 181, 199, 211, 233, 257, 283, 313, 347, 383, 421, 467, 509, 563,
      619, 683, 757, 839, 929, 1031, 1129, 1249, 1381, 1531, 1699, 1879, 2087, 2311, 2557, 2837,
      3137, 3469]
  | 10 => [127, 139, 151, 163, 179, 193, 211, 229, 251, 271, 293, 317, 347, 379, 409, 449, 491,
      523, 571, 619, 677, 743, 811, 887, 971, 1063, 1163, 1279, 1399, 1531, 1669, 1831, 2011,
      2207, 2423, 2663, 2927, 3217, 3533]
  | 11 => [127, 137, 149, 157, 167, 181, 197, 211, 229, 241, 257, 277, 293, 317, 337, 367, 397,
      433, 467, 509, 547, 593, 643, 701, 761, 829, 887, 967, 1051, 1129, 1231, 1327, 1447, 1571,
      1709, 1861, 2029, 2213, 2411, 2621, 2857, 3109, 3391]
  | 12 => [127, 137, 139, 149, 157, 167, 179, 193, 199, 211, 227, 241, 257, 277, 293, 317, 337,
      359, 383, 409, 443, 479, 509, 547, 587, 631, 683, 739, 797, 863, 929, 997, 1069, 1153,
      1249, 1327, 1433, 1549, 1669, 1801, 1951, 2113, 2287, 2477, 2683, 2903, 3137, 3391]
  | 13 => [127, 131, 139, 149, 157, 167, 179, 191, 199, 211, 227, 241, 257, 271, 283, 293, 313,
      337, 359, 383, 409, 439, 467, 499, 523, 563, 601, 647, 691, 743, 797, 857, 919, 983, 1051,
      1129, 1213, 1303, 1399, 1499, 1613, 1733, 1861, 2003, 2153, 2311, 2477, 2663, 2861, 3079,
      3313]
  | 14 => [149, 157, 167, 173, 181, 193, 199, 211, 223, 233, 241, 257, 271, 283, 293, 313, 331,
      353, 373, 397, 421, 449, 479, 509, 541, 577, 617, 661, 701, 751, 797, 853, 911, 971, 1039,
      1109, 1187, 1259, 1327, 1409, 1499, 1601, 1709, 1831, 1951, 2089, 2237, 2393, 2557, 2731,
      2917, 3121, 3343]
  | 15 => [149, 157, 167, 173, 181, 193, 199, 211, 223, 233, 241, 257, 271, 283, 293, 311, 331,
      353, 373, 397, 421, 449, 467, 491, 523, 557, 593, 631, 673, 709, 751, 797, 839, 887, 941,
      997, 1063, 1129, 1201, 1279, 1361, 1451, 1543, 1637, 1741, 1847, 1951, 2081, 2213, 2357,
      2503, 2663, 2837, 3023, 3221, 3433]
  | 16 => [149, 157, 163, 173, 181, 191, 199, 211, 223, 233, 241, 251, 263, 277, 293, 311, 317,
      331, 349, 367, 389, 409, 433, 457, 479, 503, 523, 547, 577, 613, 647, 683, 719, 761, 797,
      839, 887, 941, 997, 1051, 1109, 1171, 1237, 1307, 1381, 1459, 1549, 1637, 1733, 1831,
      1933, 2053, 2179, 2311, 2447, 2593, 2753, 2917, 3089, 3271, 3469]
  | 17 => [211, 223, 233, 241, 251, 263, 277, 293, 307, 317, 331, 349, 367, 383, 401, 421, 443,
      467, 491, 509, 523, 547, 577, 607, 641, 677, 709, 743, 773, 811, 857, 907, 953, 1009,
      1063, 1123, 1187, 1249, 1321, 1381, 1459, 1543, 1627, 1721, 1811, 1913, 2017, 2131, 2251,
      2383, 2521, 2663, 2819, 2971, 3137, 3319]
  | 18 => [223, 233, 241, 251, 263, 277, 283, 293, 307, 317, 331, 349, 367, 383, 401, 421, 443,
      467, 491, 509, 523, 547, 577, 607, 631, 661, 691, 727, 761, 797, 839, 883, 929, 977, 1031,
      1087, 1129, 1187, 1249, 1307, 1373, 1447, 1523, 1607, 1693, 1787, 1879, 1979, 2087, 2179,
      2297, 2423, 2557, 2699, 2843, 2999, 3163, 3331]
  | 19 => [223, 233, 241, 251, 263, 271, 283, 293, 307, 317, 331, 347, 359, 373, 389, 409, 421,
      443, 463, 487, 509, 523, 547, 571, 601, 631, 661, 691, 727, 761, 797, 829, 863, 907, 953,
      997, 1049, 1103, 1153, 1213, 1259, 1321, 1381, 1453, 1523, 1601, 1669, 1753, 1831, 1913,
      2011, 2113, 2221, 2333, 2447, 2557, 2689, 2819, 2963, 3109, 3271, 3433]
  | 20 => [223, 233, 241, 251, 263, 271, 283, 293, 307, 317, 331, 347, 359, 373, 389, 401, 421,
      439, 457, 479, 499, 523, 547, 571, 599, 619, 647, 677, 709, 743, 773, 811, 839, 877, 919,
      953, 997, 1039, 1087, 1129, 1181, 1237, 1297, 1361, 1429, 1499, 1571, 1637, 1709, 1789,
      1877, 1951, 2039, 2137, 2243, 2351, 2467, 2579, 2707, 2837, 2971, 3119, 3271, 3433]
  | _ => []

private lemma checkSetBLadder_all :
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ).all
      (fun r ↦ checkSetBLadder r (2 * nTable r) ((r + 1) * 3275) (setBLadder r)) = true :=
  by decide

/-! ### 7. Public Headline Theorems -/

/-- For $1 \le r \le n$ with $n \ge 2$ and positive integer exponents
$s_1, \dots, s_r$, the odd multiple harmonic sum $\overline{H}_n(s_1, \dots, s_r)$ is never an
integer. -/
theorem theorem_integrality {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hn : 2 ≤ n)
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  by_cases hr1 : r = 1
  · subst hr1
    have hs_eq : s = ![s 0] := by
      funext j; fin_cases j; rfl
    rw [hs_eq, ← oddMsHS_singleton]
    exact theorem_star_integrality le_rfl hrn hn ![s 0] (fun j ↦ by fin_cases j; exact hs 0)
  · have hr2 : 2 ≤ r := by omega
    by_cases hdepth : Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1) ≤ (r : ℝ)
    · exact lemma_large_depth hr hrn hdepth s hs
    · push Not at hdepth
      by_cases hbig : 65000 ≤ n
      · obtain ⟨p, hp, hp2, hpr, hlo, hhi⟩ :=
          exists_odd_mult_prime_of_large_n hr hbig hdepth
        exact not_isInt_of_odd_prime hr hrn hp hp2 hpr hlo hhi s hs
      · push Not at hbig
        have hr18 : r ≤ 18 := r_le_18_of_lt_65000 (by omega) hbig hdepth
        by_cases hgt : lastFail r < n
        · obtain ⟨p, hp, hp2, hpr, hlo, hhi⟩ :=
            exists_odd_mult_prime_of_range hr2 hr18 hgt hbig
          exact not_isInt_of_odd_prime hr hrn hp hp2 hpr hlo hhi s hs
        · push Not at hgt
          by_cases hr7 : 7 ≤ r
          · have hlt1 : (oddMHS n s : ℝ) < 1 := by
              have hle : (oddMHS n s : ℝ) ≤ (oddMHS n (fun _ : Fin r ↦ 1) : ℝ) := by
                exact_mod_cast oddMHS_le_ones hs
              linarith [oddMHS_ones_lt_one_of_r_ge_7 hr7 hr18 hgt]
            exact not_isInt_of_pos_lt_one (oddMHS_pos hrn s) (by exact_mod_cast hlt1)
          · exact not_isInt_of_r_2_to_6_le_lastFail hr2 (by omega) hrn hgt s hs

/-- If $1 \le r \le n$ and there exists a prime $p > r + 1$ with
$2n / (r + 1) \le p < 2n / r$, then $\overline{H}_n(s_1, \dots, s_r)$ is not an integer. -/
theorem lemma_p_condition {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (hex : ∃ p : ℕ, p.Prime ∧ r + 1 < p ∧
      (2 * (n : ℚ)) / (r + 1 : ℚ) ≤ (p : ℚ) ∧ (p : ℚ) < (2 * (n : ℚ)) / (r : ℚ))
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  obtain ⟨p, _, hpr, _, hhi⟩ := hex
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hrp_lt : (r : ℚ) * (p : ℚ) < 2 * (n : ℚ) := by
    have := (lt_div_iff₀ hr_pos).mp hhi
    linarith
  have hrp_nat : r * p < 2 * n := by exact_mod_cast hrp_lt
  have hp3 : 3 ≤ p := by omega
  have hn2 : 2 ≤ n := by nlinarith
  exact theorem_integrality hr hrn hn2 s hs

/-- If $1 \le r$, $n \ge 30000$, and $r < e(\tfrac{1}{2}\log(2n - 1) + 1)$,
then $\overline{H}_n(s_1, \dots, s_r)$ is not an integer. -/
theorem lemma_n_ge_30000 {r n : ℕ} (hr : 1 ≤ r) (hn : 30000 ≤ n)
    (hr_lt : (r : ℝ) < Real.exp 1 * ((1 / 2 : ℝ) * Real.log (2 * (n : ℝ) - 1) + 1))
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  have hsqrt := lemma_2_6_sqrt_gt_r_add_one hn hr_lt
  have hsq : ((r : ℝ) + 1) ^ 2 < 2 * (n : ℝ) := by
    have h1 := pow_lt_pow_left₀ hsqrt (by positivity) (by omega : 2 ≠ 0)
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hsq_nat : (r + 1) ^ 2 < 2 * n := by exact_mod_cast hsq
  have hrn : r ≤ n := by nlinarith
  exact theorem_integrality hr hrn (by omega) s hs

/-- For $1 \le r \le 20$ and $n \ge n_r$, we have $2n \in B_r$. -/
theorem table_n_r_mem_setB {r n : ℕ} (hr1 : 1 ≤ r) (hr20 : r ≤ 20) (hn : nTable r ≤ n) :
    2 * n ∈ setB r := by
  by_cases hbig : (r + 1) * 3275 ≤ 2 * n
  · exact exists_prime_setB_of_ge_dusart hr1 hr20 hbig
  · push Not at hbig
    have hmem :
        r ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] : List ℕ) := by
      interval_cases r <;> decide
    have hchk := List.all_eq_true.mp checkSetBLadder_all r hmem
    exact mem_setB_of_checkSetBLadder hchk (by omega) hbig

/-- For $2 \le r \le 20$, we have $(r + 1)^2 < 2 n_r$. -/
theorem table_two_mul_n_r_gt {r : ℕ} (hr2 : 2 ≤ r) (hr20 : r ≤ 20) :
    (r + 1) ^ 2 < 2 * nTable r := by
  interval_cases r <;> decide

/-- For $2 \le r \le 20$ and $n \ge n_r$, there exists a prime $p > r + 1$ with
$2n / (r + 1) \le p < 2n / r$, and $\overline{H}_n(s_1, \dots, s_r)$ is not an integer. -/
theorem remark_n_r {r n : ℕ} (hr2 : 2 ≤ r) (hr20 : r ≤ 20) (hn : nTable r ≤ n)
    (s : Fin r → ℕ) (hs : ∀ j, 1 ≤ s j) :
    (∃ p : ℕ, p.Prime ∧ r + 1 < p ∧
      (2 * (n : ℚ)) / (r + 1 : ℚ) ≤ (p : ℚ) ∧ (p : ℚ) < (2 * (n : ℚ)) / (r : ℚ)) ∧
    ¬ ∃ m : ℤ, (m : ℚ) = oddMHS n s := by
  have hmem := table_n_r_mem_setB (by omega) hr20 hn
  rw [mem_setB_iff] at hmem
  obtain ⟨p, hp, hlo, hhi⟩ := hmem
  have hgt := table_two_mul_n_r_gt hr2 hr20
  have h2n_gt : (r + 1) ^ 2 < 2 * n := lt_of_lt_of_le hgt (by omega)
  have hpr : r + 1 < p := by nlinarith
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hlo_q : (2 * (n : ℚ)) / (r + 1 : ℚ) ≤ (p : ℚ) := by
    rw [div_le_iff₀ hr1_pos]
    have h : (2 * n : ℚ) ≤ ((r + 1) * p : ℚ) := by exact_mod_cast hhi
    linarith
  have hhi_q : (p : ℚ) < (2 * (n : ℚ)) / (r : ℚ) := by
    rw [lt_div_iff₀ hr_pos]
    have h : (r * p : ℚ) < (2 * n : ℚ) := by exact_mod_cast hlo
    linarith
  have hrn : r ≤ n := by nlinarith
  have hex : ∃ p : ℕ, p.Prime ∧ r + 1 < p ∧
      (2 * (n : ℚ)) / (r + 1 : ℚ) ≤ (p : ℚ) ∧ (p : ℚ) < (2 * (n : ℚ)) / (r : ℚ) :=
    ⟨p, hp, hpr, hlo_q, hhi_q⟩
  exact ⟨hex, lemma_p_condition (by omega) hrn hex s hs⟩

end Papers.arxiv_2204_01347
