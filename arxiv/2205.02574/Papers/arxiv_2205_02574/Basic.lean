module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová, "A Fibonacci
   analogue of the two's complement numeration system", arXiv:2205.02574 (v5),
   https://arxiv.org/abs/2205.02574, DOI: https://doi.org/10.1051/ita/2023007. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shifted Fibonacci Identities and Two's Complement Numeration

This module formalizes the foundational Fibonacci sequences, finite-sum and determinant identities,
and the classical two's complement numeration system on $\mathbb{Z}$ from Labbé and Lepšová's paper
(`arXiv:2205.02574v5`).

Following the numeration-systems convention of the paper, the shifted Fibonacci sequence
$(F_n)_{n \ge 0}$ is indexed with $F_0 = 1$, $F_1 = 2$, and $F_n = F_{n-1} + F_{n-2}$ for
$n \ge 2$ (`fibSeq n = Nat.fib (n + 2)`), together with its two-sided integer extension
$(F_n)_{n \in \mathbb{Z}}$ satisfying $F_{-1} = 1$, $F_{-2} = 0$, $F_{-3} = 1$, $F_{-4} = -1$,
$F_{-5} = 2$, $F_{-6} = -3$, and $F_{-i} = (-1)^{i+1} F_{i-4}$ (`fibInt`).

## Main declarations

* `Papers.arxiv_2205_02574.fibSeq`, `Papers.arxiv_2205_02574.fibInt`: the shifted Fibonacci
  sequence $F_n = \mathrm{fib}(n + 2)$ on $\mathbb{N}$ and its two-sided extension to $\mathbb{Z}$
  satisfying $F_{n+2} = F_{n+1} + F_n$ (`fibInt_add_two`), $F_{-i} = (-1)^{i+1} F_{i-4}$
  (`fibInt_neg`), and monotonicity on $\{n \in \mathbb{Z} \mid -2 \le n\}$ (`fibInt_mono`).
* `Papers.arxiv_2205_02574.lem_Fibo_identities_one`,
  `Papers.arxiv_2205_02574.lem_Fibo_identities_two`,
  `Papers.arxiv_2205_02574.lem_Fibo_identities_three`,
  `Papers.arxiv_2205_02574.lem_Fibo_identities`,
  `Papers.arxiv_2205_02574.fibSeq_mul_shift_sub`: the finite-sum Fibonacci identities (for all
  $k \ge 0$) and the shifted d'Ocagne determinant identity used in the round-off and transducer
  analyses.
* `Papers.arxiv_2205_02574.valTwo`, `Papers.arxiv_2205_02574.valTwoC`: unsigned binary and
  two's complement valuations with explicit MSB-to-LSB index summation formulas
  (`valTwo_eq_sum_fin`, `valTwoC_eq_sum_fin`), simplified evaluation (`valTwoC_cons_simplified`),
  modulo congruence (`valTwoC_modEq_valTwo`), and neutral-prefix invariance
  (`valTwoC_zero_zero_cons`, `valTwoC_one_one_cons`).
* `Papers.arxiv_2205_02574.twosComplLang`, `Papers.arxiv_2205_02574.valTwoC_bijective`,
  `Papers.arxiv_2205_02574.existsUnique_twosComplLang`, `Papers.arxiv_2205_02574.repTwoC`:
  bijectivity of $\mathrm{val}_{2c} : \Sigma^+ \setminus (00\Sigma^* \cup 11\Sigma^*) \to
  \mathbb{Z}$ and the canonical two's complement representation map $\mathrm{rep}_{2c}$.

## Source correspondence

* `main.tex` (`arXiv:2205.02574v5`):
  * Section 1, Equation `\label{eq:twos-complement-value}` & $\mathrm{rep}_{2c}$ — `valTwo`,
    `valTwo_eq_sum_fin`, `valTwoC`, `valTwoC_eq_sum_fin`, `valTwoC_cons_simplified`,
    `valTwoC_modEq_valTwo`, `valTwoC_zero_zero_cons`, `valTwoC_one_one_cons`, `twosComplLang`,
    `valTwoC_bijective`, `existsUnique_twosComplLang`, `repTwoC`, `example_twos_complement_sum`
  * Section 1 & Section 6 (`F_0 = 1`, `F_1 = 2`, negaFibonacci extension) — `fibSeq`, `fibInt`,
    `fibInt_add_two`, `fibInt_neg`, `fibInt_mono`, `one_le_fibInt`
  * Section 6, Lemma 6.1 & identity in proof of
    `\label{lem:append0-change-at-most-1}` — `lem_Fibo_identities_one`,
    `lem_Fibo_identities_two`, `lem_Fibo_identities_three`, `lem_Fibo_identities`
-/

public section

namespace Papers.arxiv_2205_02574

/-! ### 1. Shifted Fibonacci sequence `fibSeq` and two-sided integer extension `fibInt` -/

/-- The shifted Fibonacci sequence $F_n = \mathrm{fib}(n + 2)$ used in the Fibonacci numeration
system $\mathcal{F}$ and the Fibonacci's complement system $\mathcal{F}c$, satisfying $F_0 = 1$,
$F_1 = 2$, and $F_{n+2} = F_{n+1} + F_n$. -/
@[expose] def fibSeq (n : ℕ) : ℕ :=
  Nat.fib (n + 2)

/-- Definitional unfolding of `fibSeq`. -/
theorem fibSeq_def (n : ℕ) : fibSeq n = Nat.fib (n + 2) :=
  rfl

/-- Base value $F_0 = 1$. -/
@[simp, grind =]
theorem fibSeq_zero : fibSeq 0 = 1 :=
  rfl

/-- Base value $F_1 = 2$. -/
@[simp, grind =]
theorem fibSeq_one : fibSeq 1 = 2 :=
  rfl

/-- Value $F_2 = 3$. -/
theorem fibSeq_two : fibSeq 2 = 3 :=
  rfl

/-- Value $F_3 = 5$. -/
theorem fibSeq_three : fibSeq 3 = 5 :=
  rfl

/-- Value $F_4 = 8$. -/
theorem fibSeq_four : fibSeq 4 = 8 :=
  rfl

/-- Value $F_5 = 13$. -/
theorem fibSeq_five : fibSeq 5 = 13 :=
  rfl

/-- Second-order Fibonacci recurrence $F_{n+2} = F_{n+1} + F_n$. -/
@[simp, grind =]
theorem fibSeq_add_two (n : ℕ) : fibSeq (n + 2) = fibSeq (n + 1) + fibSeq n := by
  simp only [fibSeq]
  rw [show n + 2 + 2 = (n + 2) + 2 from rfl, Nat.fib_add_two, Nat.add_comm]

/-- Every shifted Fibonacci number $F_n$ is at least $1$. -/
theorem one_le_fibSeq (n : ℕ) : 1 ≤ fibSeq n :=
  Nat.fib_pos.mpr (by omega)

/-- Every shifted Fibonacci number $F_n$ is strictly positive. -/
theorem fibSeq_pos (n : ℕ) : 0 < fibSeq n :=
  one_le_fibSeq n

/-- For every $n \ge 1$, $F_n \ge 2$. -/
theorem two_le_fibSeq_succ (n : ℕ) : 2 ≤ fibSeq (n + 1) := by
  induction n with
  | zero => decide
  | succ n _ =>
    rw [fibSeq_add_two]
    have h0 := one_le_fibSeq n
    omega

/-- Strict step inequality $F_n < F_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem fibSeq_lt_succ (n : ℕ) : fibSeq n < fibSeq (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [fibSeq_add_two]
    have h := fibSeq_pos n
    omega

/-- The shifted Fibonacci sequence $F_n$ is strictly increasing on $\mathbb{N}$. -/
theorem fibSeq_strictMono : StrictMono fibSeq :=
  strictMono_nat_of_lt_succ fibSeq_lt_succ

/-- The shifted Fibonacci sequence $F_n$ is monotone on $\mathbb{N}$. -/
theorem fibSeq_mono : Monotone fibSeq :=
  fibSeq_strictMono.monotone

/-- The two-sided integer extension $(F_n)_{n \in \mathbb{Z}}$ of the shifted Fibonacci sequence,
satisfying $F_n = \mathrm{fib}(n + 2)$ for $n \ge -2$ and
$F_n = (-1)^{-n + 1} \mathrm{fib}(-n - 2)$ for $n < -2$. -/
@[expose] def fibInt (n : ℤ) : ℤ :=
  if -2 ≤ n then (Nat.fib (n + 2).toNat : ℤ)
  else (-1 : ℤ) ^ (-n + 1).toNat * (Nat.fib (-n - 2).toNat : ℤ)

/-- Definitional unfolding of `fibInt`. -/
theorem fibInt_def (n : ℤ) :
    fibInt n =
      if -2 ≤ n then (Nat.fib (n + 2).toNat : ℤ)
      else (-1 : ℤ) ^ (-n + 1).toNat * (Nat.fib (-n - 2).toNat : ℤ) :=
  rfl

/-- On nonnegative integer indices, `fibInt` agrees with `fibSeq`. -/
@[simp, grind =]
theorem fibInt_natCast (n : ℕ) : fibInt (n : ℤ) = (fibSeq n : ℤ) := by
  have hle : (-2 : ℤ) ≤ (n : ℤ) := by omega
  have hto : ((n : ℤ) + 2).toNat = n + 2 := by omega
  simp [fibInt, hle, hto, fibSeq]

/-- On `OfNat.ofNat n` integer literals, `fibInt` agrees with `fibSeq`. -/
@[simp, grind =]
theorem fibInt_ofNat (n : ℕ) : fibInt (OfNat.ofNat n) = (fibSeq n : ℤ) :=
  fibInt_natCast n

/-- Value $F_0 = 1$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem fibInt_zero : fibInt 0 = 1 := by
  decide

/-- Value $F_1 = 2$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem fibInt_one : fibInt 1 = 2 := by
  decide

/-- Value $F_{-1} = 1$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem fibInt_neg_one : fibInt (-1) = 1 := by
  decide

/-- Value $F_{-2} = 0$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem fibInt_neg_two : fibInt (-2) = 0 := by
  decide

/-- Value $F_{-3} = 1$ in $\mathbb{Z}$. -/
@[simp, grind =]
theorem fibInt_neg_three : fibInt (-3) = 1 := by
  decide

/-- Value $F_{-4} = -1$ in $\mathbb{Z}$. -/
theorem fibInt_neg_four : fibInt (-4) = -1 := by
  decide

/-- Value $F_{-5} = 2$ in $\mathbb{Z}$. -/
theorem fibInt_neg_five : fibInt (-5) = 2 := by
  decide

/-- Value $F_{-6} = -3$ in $\mathbb{Z}$. -/
theorem fibInt_neg_six : fibInt (-6) = -3 := by
  decide

/-- The two-sided integer Fibonacci sequence satisfies $F_{n+2} = F_{n+1} + F_n$ for all
$n \in \mathbb{Z}$. -/
theorem fibInt_add_two (n : ℤ) : fibInt (n + 2) = fibInt (n + 1) + fibInt n := by
  by_cases h0 : -2 ≤ n
  · have h1 : -2 ≤ n + 1 := by omega
    have h2 : -2 ≤ n + 2 := by omega
    have hm1 : (n + 1 + 2).toNat = (n + 2).toNat + 1 := by omega
    have hm2 : (n + 2 + 2).toNat = (n + 2).toNat + 2 := by omega
    simp only [fibInt, h0, h1, h2, ↓reduceIte, hm1, hm2]
    have hfib :
        (Nat.fib ((n + 2).toNat + 2) : ℤ) =
          (Nat.fib (n + 2).toNat : ℤ) + (Nat.fib ((n + 2).toNat + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := (n + 2).toNat)
    omega
  · by_cases h3 : n = -3
    · subst h3; decide
    · by_cases h4 : n = -4
      · subst h4; decide
      · have hn0 : ¬ (-2 ≤ n) := h0
        have hn1 : ¬ (-2 ≤ n + 1) := by omega
        have hn2 : ¬ (-2 ≤ n + 2) := by omega
        set k := (-n - 4).toNat
        have hk_n1 : (-n + 1).toNat = k + 5 := by omega
        have hk_n2 : (-n - 2).toNat = k + 2 := by omega
        have hk_11 : (-(n + 1) + 1).toNat = k + 4 := by omega
        have hk_12 : (-(n + 1) - 2).toNat = k + 1 := by omega
        have hk_21 : (-(n + 2) + 1).toNat = k + 3 := by omega
        have hk_22 : (-(n + 2) - 2).toNat = k := by omega
        simp only [fibInt, hn0, hn1, hn2, ↓reduceIte, hk_n1, hk_n2, hk_11, hk_12, hk_21, hk_22]
        have hfib : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
          exact_mod_cast Nat.fib_add_two (n := k)
        rw [hfib, show k + 5 = (k + 3) + 2 by omega, show k + 4 = (k + 3) + 1 by omega,
          pow_add, pow_add]
        ring

/-- Reflection identity $F_{-i} = (-1)^{i+1} F_{i-4}$ for the two-sided Fibonacci sequence on all
nonnegative indices $i \in \mathbb{N}$. -/
theorem fibInt_neg (i : ℕ) :
    fibInt (-(i : ℤ)) = (-1 : ℤ) ^ (i + 1) * fibInt ((i : ℤ) - 4) := by
  rcases i with _ | _ | _ | i
  · decide
  · decide
  · decide
  · have hneg : ¬ (-2 ≤ -((i + 3 : ℕ) : ℤ)) := by omega
    have hpos : -2 ≤ ((i + 3 : ℕ) : ℤ) - 4 := by omega
    have hto1 : (- -((i + 3 : ℕ) : ℤ) + 1).toNat = i + 3 + 1 := by omega
    have hto2 : (- -((i + 3 : ℕ) : ℤ) - 2).toNat = i + 1 := by omega
    have hto3 : (((i + 3 : ℕ) : ℤ) - 4 + 2).toNat = i + 1 := by omega
    simp only [fibInt, hneg, hpos, ↓reduceIte, hto1, hto2, hto3]

/-- The two-sided Fibonacci sequence `fibInt` is monotone on
$\{n \in \mathbb{Z} \mid -2 \le n\}$. -/
theorem fibInt_mono {a b : ℤ} (ha : -2 ≤ a) (hab : a ≤ b) : fibInt a ≤ fibInt b := by
  have hb : -2 ≤ b := by omega
  simp only [fibInt, ha, hb, ↓reduceIte]
  exact_mod_cast Nat.fib_mono (by omega)

/-- For every integer $n \ge -1$, $F_n \ge 1$. -/
theorem one_le_fibInt {n : ℤ} (hn : -1 ≤ n) : 1 ≤ fibInt n := by
  have h0 : -2 ≤ n := by omega
  simp only [fibInt, h0, ↓reduceIte]
  exact_mod_cast Nat.fib_pos.mpr (by omega)

/-! ### 2. Fibonacci sum and determinant identities -/

/-- Finite sum of shifted Fibonacci numbers: $\sum_{i=0}^{n-1} F_i = F_{n+1} - 2$. -/
theorem sum_range_fibSeq (n : ℕ) :
    ∑ i ∈ Finset.range n, fibSeq i = fibSeq (n + 1) - 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 2 ≤ fibSeq (n + 1) := two_le_fibSeq_succ n
    have hrec : fibSeq (n + 1 + 1) = fibSeq (n + 1) + fibSeq n := fibSeq_add_two n
    omega

/-- Auxiliary pairwise convolution step: for $j + 1 < 2 k$,
$F_{j+1} F_{2k - (j+1)} + F_j F_{2(k-1) - j} = F_{2k+1}$. -/
private theorem fibSeq_conv_step {k j : ℕ} (hj : j < 2 * (k - 1)) :
    (fibSeq (j + 1) : ℤ) * (fibSeq (2 * k - (j + 1)) : ℤ) +
      (fibSeq j : ℤ) * (fibSeq (2 * (k - 1) - j) : ℤ) = (fibSeq (2 * k + 1) : ℤ) := by
  have h1 : 2 * k - (j + 1) + 2 = (2 * k - j) + 1 := by omega
  have h2 : 2 * (k - 1) - j + 2 = 2 * k - j := by omega
  have h3 : (j + 2) + (2 * k - j) + 1 = 2 * k + 3 := by omega
  have hadd := congrArg (Nat.cast (R := ℤ)) (Nat.fib_add (j + 2) (2 * k - j))
  push_cast at hadd
  simp only [fibSeq, show j + 1 + 2 = (j + 2) + 1 by omega, h1, h2]
  rw [h3] at hadd
  linarith

/-- Alternating sum over an even range vanishes: $\sum_{j=0}^{2m-1} (-1)^j = 0$. -/
private theorem sum_range_two_mul_neg_one_pow (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (-1 : ℤ) ^ j = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, pow_add, pow_one]
    ring

/-- Auxiliary positive-index case ($k = m + 1$) of the first Fibonacci summation identity:
$\sum_{i=0}^{2(m+1)-1} (-1)^i F_i F_{2(m+1)-i} = -F_{2(m+1)-2}$. -/
private theorem lem_Fibo_identities_one_succ (m : ℕ) :
    ∑ i ∈ Finset.range (2 * (m + 1)),
        (-1 : ℤ) ^ i * (fibSeq i : ℤ) * (fibSeq (2 * (m + 1) - i) : ℤ) =
      -(fibSeq (2 * (m + 1) - 2) : ℤ) := by
  induction m with
  | zero => decide
  | succ m ih =>
    set N := 2 * (m + 1)
    rw [show 2 * (m + 1 + 1) = (N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ']
    have hmid :
        ∑ j ∈ Finset.range N,
            (-1 : ℤ) ^ (j + 1) * (fibSeq (j + 1) : ℤ) * (fibSeq (N + 2 - (j + 1)) : ℤ) =
          ∑ j ∈ Finset.range N,
            (-1 : ℤ) ^ j * (fibSeq j : ℤ) * (fibSeq (N - j) : ℤ) := by
      have hcongr :
          ∀ j ∈ Finset.range N,
            (-1 : ℤ) ^ (j + 1) * (fibSeq (j + 1) : ℤ) * (fibSeq (N + 2 - (j + 1)) : ℤ) =
              (-1 : ℤ) ^ j * (fibSeq j : ℤ) * (fibSeq (N - j) : ℤ) -
                (-1 : ℤ) ^ j * (fibSeq (N + 3) : ℤ) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hstep := fibSeq_conv_step (k := m + 2) (j := j) (by omega)
        rw [show 2 * (m + 2) + 1 = N + 3 by omega,
          show 2 * (m + 2) = N + 2 by omega,
          show 2 * (m + 2 - 1) = N by omega] at hstep
        have hstep_mul := congrArg (((-1 : ℤ) ^ j) * ·) hstep
        rw [pow_succ]
        linarith
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_range_two_mul_neg_one_pow (m + 1), zero_mul, sub_zero]
    rw [hmid, ih]
    have hrec1 : (fibSeq (N + 2) : ℤ) = (fibSeq (N + 1) : ℤ) + (fibSeq N : ℤ) := by
      exact_mod_cast fibSeq_add_two N
    have hrec2 : (fibSeq (N + 1) : ℤ) = (fibSeq N : ℤ) + (fibSeq (N - 1) : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (fibSeq_add_two (N - 1))
      rwa [show N - 1 + 2 = N + 1 by omega, show N - 1 + 1 = N by omega] at h
    have hrec3 : (fibSeq N : ℤ) = (fibSeq (N - 1) : ℤ) + (fibSeq (N - 2) : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (fibSeq_add_two (N - 2))
      rwa [show N - 2 + 2 = N by omega, show N - 2 + 1 = N - 1 by omega] at h
    have hpow : (-1 : ℤ) ^ (N + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [show N + 2 - (N + 1) = 1 by omega, show N + 2 - 0 = N + 2 by omega,
      show N + 2 - 2 = N by omega, hpow, fibSeq_zero, fibSeq_one]
    push_cast
    linarith

/-- First identity of the Fibonacci summation lemma:
$\sum_{i=0}^{2k-1} (-1)^i F_i F_{2k-i} = -F_{2k-2}$ for all $k \in \mathbb{N}$ ($k \ge 0$). -/
theorem lem_Fibo_identities_one (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (-1 : ℤ) ^ i * (fibSeq i : ℤ) * (fibSeq (2 * k - i) : ℤ) =
      -fibInt (2 * (k : ℤ) - 2) := by
  cases k with
  | zero => decide
  | succ m =>
    rw [lem_Fibo_identities_one_succ m,
      show (2 * ((m + 1 : ℕ) : ℤ) - 2) = ((2 * (m + 1) - 2 : ℕ) : ℤ) by omega,
      fibInt_natCast]

/-- Prefix-sum Fibonacci identity $\sum_{i=0}^{2k-1} F_i = F_{2k+1} - 2$ for all
$k \in \mathbb{N}$. -/
theorem lem_Fibo_identities_two (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (fibSeq i : ℤ) = (fibSeq (2 * k + 1) : ℤ) - 2 := by
  have h := congrArg (Nat.cast (R := ℤ)) (sum_range_fibSeq (2 * k))
  have hge : 2 ≤ fibSeq (2 * k + 1) := two_le_fibSeq_succ (2 * k)
  rw [Nat.cast_sum, Nat.cast_sub hge] at h
  exact h

/-- Auxiliary sum of squares identity:
$1 + \sum_{i=0}^{n-1} F_i^2 = \mathrm{fib}(n + 1) \mathrm{fib}(n + 2)$. -/
private theorem one_add_sum_range_fibSeq_sq (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, (fibSeq i : ℤ) ^ 2 =
      (Nat.fib (n + 1) : ℤ) * (Nat.fib (n + 2) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hfib : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 1)
    simp only [fibSeq]
    rw [show n + 1 + 2 = n + 3 by omega, hfib]
    ring

/-- Second identity of the Fibonacci summation lemma:
$\sum_{i=0}^{2k-1} F_i^2 = F_{2k-2} F_{2k+1}$ for all $k \in \mathbb{N}$ ($k \ge 0$). -/
theorem lem_Fibo_identities_three (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k), (fibSeq i : ℤ) ^ 2 =
      fibInt (2 * (k : ℤ) - 2) * fibInt (2 * (k : ℤ) + 1) := by
  cases k with
  | zero => decide
  | succ m =>
    have h1 : (2 * ((m + 1 : ℕ) : ℤ) - 2) = ((2 * (m + 1) - 2 : ℕ) : ℤ) := by omega
    have h2 : (2 * ((m + 1 : ℕ) : ℤ) + 1) = ((2 * (m + 1) + 1 : ℕ) : ℤ) := by omega
    rw [h1, h2, fibInt_natCast, fibInt_natCast]
    have hsum := one_add_sum_range_fibSeq_sq (2 * (m + 1))
    have hcass := Nat.fib_add_two_mul_fib_sub_sq (2 * (m + 1))
    have hpow : (-1 : ℤ) ^ (2 * (m + 1) + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow] at hcass
    have hfib1 :
        (Nat.fib (2 * (m + 1) + 2) : ℤ) =
          (Nat.fib (2 * (m + 1)) : ℤ) + (Nat.fib (2 * (m + 1) + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * (m + 1))
    have hfib2 :
        (Nat.fib (2 * (m + 1) + 3) : ℤ) =
          (Nat.fib (2 * (m + 1) + 1) : ℤ) + (Nat.fib (2 * (m + 1) + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * (m + 1) + 1)
    rw [fibSeq_def (2 * (m + 1) - 2), fibSeq_def (2 * (m + 1) + 1),
      show 2 * (m + 1) - 2 + 2 = 2 * (m + 1) by omega,
      show 2 * (m + 1) + 1 + 2 = 2 * (m + 1) + 3 by omega]
    nlinarith

/-- Combined statement of the two finite-sum Fibonacci identities for all $k \in \mathbb{N}$
($k \ge 0$):
1. $\sum_{i=0}^{2k-1} (-1)^i F_i F_{2k-i} = -F_{2k-2}$,
2. $\sum_{i=0}^{2k-1} F_i^2 = F_{2k-2} F_{2k+1}$. -/
theorem lem_Fibo_identities (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), (-1 : ℤ) ^ i * (fibSeq i : ℤ) * (fibSeq (2 * k - i) : ℤ) =
        -fibInt (2 * (k : ℤ) - 2)) ∧
      (∑ i ∈ Finset.range (2 * k), (fibSeq i : ℤ) ^ 2 =
        fibInt (2 * (k : ℤ) - 2) * fibInt (2 * (k : ℤ) + 1)) :=
  ⟨lem_Fibo_identities_one k, lem_Fibo_identities_three k⟩

/-- Shifted d'Ocagne determinant identity: for every $0 \le i < 2k$,
$F_{2k+1} F_{i+1} - F_{2k+2} F_i = (-1)^i F_{2k-1-i}$. -/
theorem fibSeq_mul_shift_sub {k i : ℕ} (hi : i < 2 * k) :
    (fibSeq (2 * k + 1) : ℤ) * (fibSeq (i + 1) : ℤ) -
      (fibSeq (2 * k + 2) : ℤ) * (fibSeq i : ℤ) =
        (-1 : ℤ) ^ i * (fibSeq (2 * k - 1 - i) : ℤ) := by
  have hle : i + 2 ≤ 2 * k + 3 := by omega
  have hdoc := Nat.fib_mul_fib_succ_sub hle
  have hpow : (-1 : ℤ) ^ (i + 2) = (-1 : ℤ) ^ i := by
    rw [pow_add]
    ring
  simp only [fibSeq]
  rw [show 2 * k - 1 - i + 2 = (2 * k + 3) - (i + 2) by omega, ← hpow]
  exact hdoc

/-! ### 3. Two's complement valuation (`valTwo`, `valTwoC`, `twosComplLang`, and `repTwoC`) -/

/-- Standard unsigned base-$2$ valuation $\mathrm{val}_2(w) = \sum_{i=0}^{k-1} w_i 2^i$ of a
most-significant-digit-first word $w = w_{k-1} \cdots w_0 \in \{0, \dots, n-1\}^k$. -/
@[expose] def valTwo {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: w => a.val * 2 ^ w.length + valTwo w

/-- Definitional unfolding of `valTwo`. -/
theorem valTwo_def {n : ℕ} (w : List (Fin n)) :
    valTwo w = match w with
      | [] => 0
      | a :: w => a.val * 2 ^ w.length + valTwo w := by
  cases w <;> rfl

/-- Base-$2$ valuation of the empty word. -/
@[simp, grind =]
theorem valTwo_nil {n : ℕ} : valTwo ([] : List (Fin n)) = 0 :=
  rfl

/-- Base-$2$ valuation on `a :: w`. -/
@[simp, grind =]
theorem valTwo_cons {n : ℕ} (a : Fin n) (w : List (Fin n)) :
    valTwo (a :: w) = a.val * 2 ^ w.length + valTwo w :=
  rfl

/-- Explicit index-sum formula $\mathrm{val}_2(w) = \sum_{i=0}^{k-1} w_i 2^i$ where $w_i$ is entry
`w[w.length - 1 - i]` from the right of $w = w_{k-1} \cdots w_0$. -/
theorem valTwo_eq_sum_fin {n : ℕ} (w : List (Fin n)) :
    valTwo w = ∑ i : Fin w.length, (w[w.length - 1 - (i : ℕ)]'(by omega)).val * 2 ^ (i : ℕ) := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [valTwo_cons, ih]
    change a.val * 2 ^ u.length +
        ∑ i : Fin u.length, (u[u.length - 1 - (i : ℕ)]'(by omega)).val * 2 ^ (i : ℕ) =
      ∑ i : Fin (u.length + 1),
        ((a :: u)[(a :: u).length - 1 - (i : ℕ)]'(by
          have := i.isLt; simp only [List.length_cons]; omega)).val * 2 ^ (i : ℕ)
    rw [Fin.sum_univ_castSucc]
    have hlast :
        ((a :: u)[(a :: u).length - 1 - (Fin.last u.length : ℕ)]'(by simp)).val *
            2 ^ (Fin.last u.length : ℕ) =
          a.val * 2 ^ u.length := by
      simp
    have hinit :
        (∑ i : Fin u.length,
            ((a :: u)[(a :: u).length - 1 - (i.castSucc : ℕ)]'(by
              have := i.isLt; simp only [List.length_cons, Fin.val_castSucc]; omega)).val *
              2 ^ (i.castSucc : ℕ)) =
          ∑ i : Fin u.length, (u[u.length - 1 - (i : ℕ)]'(by omega)).val * 2 ^ (i : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (a :: u).length - 1 - (i : ℕ) = (u.length - 1 - (i : ℕ)) + 1 := by
        simp only [List.length_cons]
        omega
      simp only [Fin.val_castSucc, hidx, List.getElem_cons_succ]
    rw [hinit, hlast, Nat.add_comm]

/-- Every binary word $w \in \Sigma^*$ satisfies $\mathrm{val}_2(w) < 2^{|w|}$. -/
theorem valTwo_lt_two_pow (w : List (Fin 2)) : valTwo w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons a u ih =>
    rw [valTwo_cons, List.length_cons, pow_succ]
    have ha : a.val ≤ 1 := by omega
    nlinarith

/-- Equal-length binary words with the same unsigned base-$2$ value are equal. -/
private theorem eq_of_valTwo_eq_of_length_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hval : valTwo u = valTwo v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [valTwo_cons, hlen] at hval
      have hu := valTwo_lt_two_pow u
      have hv := valTwo_lt_two_pow v
      rw [hlen] at hu
      have hab : a.val = b.val := by nlinarith
      have htail : valTwo u = valTwo v := by rw [hab] at hval; omega
      rw [Fin.ext hab, ih hlen htail]

/-- Surjectivity of `valTwo` onto $\{0, \dots, 2^k - 1\}$ on binary words of length $k$. -/
private theorem exists_valTwo_of_lt_two_pow (k : ℕ) {m : ℕ} (hm : m < 2 ^ k) :
    ∃ u : List (Fin 2), u.length = k ∧ valTwo u = m := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simpa using hm
    exact ⟨[], rfl, hm0.symm⟩
  | succ k ih =>
    have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : m / 2 ^ k < 2 := by
      refine Nat.div_lt_of_lt_mul ?_
      simpa [pow_succ, Nat.mul_comm] using hm
    have hmod : m % 2 ^ k < 2 ^ k := Nat.mod_lt m hpow
    rcases ih hmod with ⟨u, hu_len, hu_val⟩
    refine ⟨⟨m / 2 ^ k, hdiv⟩ :: u, by simp [hu_len], ?_⟩
    simp only [valTwo_cons, hu_len, hu_val]
    have hdm := Nat.div_add_mod m (2 ^ k)
    nlinarith

/-- Two's complement valuation
$\mathrm{val}_{2c}(w) = \sum_{i=0}^{k-1} w_i 2^i - w_{k-1} 2^k$ of a word
$w = w_{k-1} \cdots w_0$. -/
@[expose] def valTwoC {n : ℕ} : List (Fin n) → ℤ
  | [] => 0
  | a :: w => (valTwo (a :: w) : ℤ) - (a.val : ℤ) * (2 : ℤ) ^ (w.length + 1)

/-- Definitional unfolding of `valTwoC`. -/
theorem valTwoC_def {n : ℕ} (w : List (Fin n)) :
    valTwoC w = match w with
      | [] => 0
      | a :: w => (valTwo (a :: w) : ℤ) - (a.val : ℤ) * (2 : ℤ) ^ (w.length + 1) := by
  cases w <;> rfl

/-- Two's complement valuation of the empty word. -/
@[simp, grind =]
theorem valTwoC_nil {n : ℕ} : valTwoC ([] : List (Fin n)) = 0 := by
  rfl

/-- Explicit index-sum formula $\mathrm{val}_{2c}(w) = \sum_{i=0}^{k-1} w_i 2^i - w_{k-1} 2^k$
matching the defining display for any nonempty word $w = w_{k-1} \cdots w_0$ of length $k = |w|$. -/
theorem valTwoC_eq_sum_fin {n : ℕ} {w : List (Fin n)} (hw : w ≠ []) :
    valTwoC w =
      (∑ i : Fin w.length,
          ((w[w.length - 1 - (i : ℕ)]'(by omega)).val : ℤ) * (2 : ℤ) ^ (i : ℕ)) -
        ((w[0]'(List.length_pos_iff.mpr hw)).val : ℤ) * (2 : ℤ) ^ w.length := by
  cases w with
  | nil => contradiction
  | cons a u =>
    simp only [valTwoC, valTwo_eq_sum_fin (a :: u), Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, List.length_cons, List.getElem_cons_zero]

/-- Simplified two's complement formula
$\mathrm{val}_{2c}(a w) = \mathrm{val}_2(w) - a \cdot 2^{|w|}$. -/
theorem valTwoC_cons_simplified {n : ℕ} (a : Fin n) (w : List (Fin n)) :
    valTwoC (a :: w) = (valTwo w : ℤ) - (a.val : ℤ) * (2 : ℤ) ^ w.length := by
  simp only [valTwoC, valTwo_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_succ]
  ring

/-- Two's complement congruence modulo $2^{|w|}$: $\mathrm{val}_{2c}(w)$ is congruent modulo
$2^{|w|}$ to the unsigned base-$2$ valuation $\mathrm{val}_2(w)$. -/
theorem valTwoC_modEq_valTwo {n : ℕ} (w : List (Fin n)) :
    valTwoC w ≡ (valTwo w : ℤ) [ZMOD (2 : ℤ) ^ w.length] := by
  cases w with
  | nil => rfl
  | cons a u =>
    rw [Int.modEq_iff_dvd]
    refine ⟨(a.val : ℤ), ?_⟩
    simp only [valTwoC, List.length_cons]
    ring

/-- Neutral-prefix invariance $\mathrm{val}_{2c}(00w) = \mathrm{val}_{2c}(0w)$ in two's complement
representation. -/
@[simp]
theorem valTwoC_zero_zero_cons (w : List (Fin 2)) :
    valTwoC ((0 : Fin 2) :: 0 :: w) = valTwoC (0 :: w) := by
  simp [valTwoC_cons_simplified]

/-- Neutral-prefix invariance $\mathrm{val}_{2c}(11w) = \mathrm{val}_{2c}(1w)$ in two's complement
representation. -/
@[simp]
theorem valTwoC_one_one_cons (w : List (Fin 2)) :
    valTwoC ((1 : Fin 2) :: 1 :: w) = valTwoC (1 :: w) := by
  simp only [valTwoC_cons_simplified, valTwo_cons, Fin.val_one, List.length_cons, one_mul,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  ring

/-- The canonical two's complement language
$\Sigma^+ \setminus (00\Sigma^* \cup 11\Sigma^*)$ of nonempty binary words without redundant
leading neutral prefixes $00$ or $11$. -/
def twosComplLang : Set (List (Fin 2)) :=
  {w | w ≠ [] ∧ ¬ [(0 : Fin 2), 0] <+: w ∧ ¬ [(1 : Fin 2), 1] <+: w}

/-- Membership characterization for `twosComplLang`. -/
@[simp, grind =]
theorem mem_twosComplLang_iff {w : List (Fin 2)} :
    w ∈ twosComplLang ↔ w ≠ [] ∧ ¬ [(0 : Fin 2), 0] <+: w ∧ ¬ [(1 : Fin 2), 1] <+: w := by
  rfl

/-- Decidability of membership in `twosComplLang`. -/
instance instDecidableMemTwosComplLang (w : List (Fin 2)) :
    Decidable (w ∈ twosComplLang) :=
  decidable_of_iff _ mem_twosComplLang_iff.symm

/-- Structural trichotomy for words in `twosComplLang`: `[0]`, `0 :: 1 :: u`, `[1]`, or
`1 :: 0 :: u`. -/
private theorem twosComplLang_cases {w : List (Fin 2)} (hw : w ∈ twosComplLang) :
    w = [0] ∨ (∃ u, w = 0 :: 1 :: u) ∨ w = [1] ∨ (∃ u, w = 1 :: 0 :: u) := by
  rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
  · exact (hw.1 rfl).elim
  · fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  · fin_cases a <;> fin_cases b
    · exact (hw.2.1 ⟨u, rfl⟩).elim
    · exact Or.inr (Or.inl ⟨u, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨u, rfl⟩))
    · exact (hw.2.2 ⟨u, rfl⟩).elim

/-- Value range of `0 :: 1 :: u` under `valTwoC`:
$2^{|u|} \le \mathrm{val}_{2c}(01u) < 2^{|u|+1}$. -/
private theorem valTwoC_zero_one_cons_bounds (u : List (Fin 2)) :
    (2 : ℤ) ^ u.length ≤ valTwoC ((0 : Fin 2) :: 1 :: u) ∧
      valTwoC ((0 : Fin 2) :: 1 :: u) < (2 : ℤ) ^ (u.length + 1) := by
  have hu := valTwo_lt_two_pow u
  simp only [valTwoC_cons_simplified, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero,
    valTwo_cons, Fin.val_one, one_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  constructor
  · linarith [Nat.cast_nonneg (α := ℤ) (valTwo u)]
  · exact_mod_cast (by omega : 2 ^ u.length + valTwo u < 2 ^ u.length * 2)

/-- Value range of `1 :: 0 :: u` under `valTwoC`:
$-2^{|u|+1} \le \mathrm{val}_{2c}(10u) < -2^{|u|}$. -/
private theorem valTwoC_one_zero_cons_bounds (u : List (Fin 2)) :
    -(2 : ℤ) ^ (u.length + 1) ≤ valTwoC ((1 : Fin 2) :: 0 :: u) ∧
      valTwoC ((1 : Fin 2) :: 0 :: u) < -(2 : ℤ) ^ u.length := by
  have hu : (valTwo u : ℤ) < (2 : ℤ) ^ u.length := by exact_mod_cast valTwo_lt_two_pow u
  simp only [valTwoC_cons_simplified, Fin.val_one, Nat.cast_one, one_mul, List.length_cons,
    valTwo_cons, Fin.val_zero, zero_mul, zero_add, pow_succ]
  constructor
  · linarith [Nat.cast_nonneg (α := ℤ) (valTwo u)]
  · linarith

/-- Injectivity of `valTwoC` on the canonical two's complement language `twosComplLang`. -/
theorem valTwoC_injective_on_twosComplLang : Set.InjOn (valTwoC (n := 2)) twosComplLang := by
  intro w₁ hw₁ w₂ hw₂ hval
  have hpow : ∀ {a b : ℕ}, a < b → (2 : ℤ) ^ (a + 1) ≤ (2 : ℤ) ^ b := fun hab ↦ by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  have hp1 : ∀ n : ℕ, (1 : ℤ) ≤ (2 : ℤ) ^ n := fun _ ↦ by exact_mod_cast Nat.one_le_two_pow
  have h0_eq : valTwoC ([0] : List (Fin 2)) = 0 := by decide
  have h1_eq : valTwoC ([1] : List (Fin 2)) = -1 := by decide
  rcases twosComplLang_cases hw₁ with rfl | ⟨u, rfl⟩ | rfl | ⟨u, rfl⟩ <;>
    rcases twosComplLang_cases hw₂ with rfl | ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
  · rfl
  · linarith [(valTwoC_zero_one_cons_bounds v).1, hp1 v.length, h0_eq]
  · linarith [h0_eq, h1_eq]
  · linarith [(valTwoC_one_zero_cons_bounds v).2, hp1 v.length, h0_eq]
  · linarith [(valTwoC_zero_one_cons_bounds u).1, hp1 u.length, h0_eq]
  · have hu := valTwoC_zero_one_cons_bounds u; have hv := valTwoC_zero_one_cons_bounds v
    have hlen : u.length = v.length := by
      rcases lt_trichotomy u.length v.length with h | h | h <;>
        first | exact h | linarith [hpow h]
    simp only [valTwoC_cons_simplified, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero,
      valTwo_cons, Fin.val_one, one_mul, hlen] at hval
    rw [eq_of_valTwo_eq_of_length_eq hlen (by omega)]
  · linarith [(valTwoC_zero_one_cons_bounds u).1, hp1 u.length, h1_eq]
  · linarith [(valTwoC_zero_one_cons_bounds u).1, (valTwoC_one_zero_cons_bounds v).2,
      hp1 u.length, hp1 v.length]
  · linarith [h0_eq, h1_eq]
  · linarith [(valTwoC_zero_one_cons_bounds v).1, hp1 v.length, h1_eq]
  · rfl
  · linarith [(valTwoC_one_zero_cons_bounds v).2, hp1 v.length, h1_eq]
  · linarith [(valTwoC_one_zero_cons_bounds u).2, hp1 u.length, h0_eq]
  · linarith [(valTwoC_one_zero_cons_bounds u).2, (valTwoC_zero_one_cons_bounds v).1,
      hp1 u.length, hp1 v.length]
  · linarith [(valTwoC_one_zero_cons_bounds u).2, hp1 u.length, h1_eq]
  · have hu := valTwoC_one_zero_cons_bounds u; have hv := valTwoC_one_zero_cons_bounds v
    have hlen : u.length = v.length := by
      rcases lt_trichotomy u.length v.length with h | h | h <;>
        first | exact h | linarith [hpow h]
    simp only [valTwoC_cons_simplified, Fin.val_one, Nat.cast_one, one_mul, List.length_cons,
      valTwo_cons, Fin.val_zero, zero_mul, zero_add, hlen] at hval
    rw [eq_of_valTwo_eq_of_length_eq hlen (by omega)]

/-- Every positive natural number $m \ge 1$ lies in $[2^k, 2^{k+1})$ for some $k \in \mathbb{N}$. -/
private theorem exists_two_pow_interval {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, 2 ^ k ≤ m ∧ m < 2 ^ (k + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_zero_or_pos m with rfl | hm'
    · exact ⟨0, by decide, by decide⟩
    · rcases ih hm' with ⟨k, hle, hlt⟩
      by_cases hlt' : m + 1 < 2 ^ (k + 1)
      · exact ⟨k, by omega, hlt'⟩
      · exact ⟨k + 1, by omega, by rw [show m + 1 = 2 ^ (k + 1) by omega, pow_succ]; omega⟩

/-- Surjectivity of `valTwoC` from `twosComplLang` onto $\mathbb{Z}$. -/
theorem valTwoC_surjective_on_twosComplLang (z : ℤ) :
    ∃ w ∈ twosComplLang, valTwoC w = z := by
  by_cases hz0 : z = 0
  · exact hz0 ▸ ⟨[0], by decide, by decide⟩
  · by_cases hpos : 0 < z
    · rcases exists_two_pow_interval (show 1 ≤ z.toNat by omega) with ⟨k, hle, hlt⟩
      rcases exists_valTwo_of_lt_two_pow k (show z.toNat - 2 ^ k < 2 ^ k by
        rw [pow_succ] at hlt; omega) with ⟨u, hu_len, hu_val⟩
      refine ⟨0 :: 1 :: u, ⟨List.cons_ne_nil _ _, ?_, ?_⟩, ?_⟩
      · rintro ⟨_, ht⟩; injection ht with _ ht'; injection ht' with h01; exact Fin.zero_ne_one h01
      · rintro ⟨_, ht⟩; injection ht with h10; exact Fin.zero_ne_one h10.symm
      · simp only [valTwoC_cons_simplified, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero,
          valTwo_cons, Fin.val_one, one_mul, hu_len, hu_val]; omega
    · by_cases hzm1 : z = -1
      · exact hzm1 ▸ ⟨[1], by decide, by decide⟩
      · set m := (-z - 1).toNat
        rcases exists_two_pow_interval (show 1 ≤ m by omega) with ⟨k, hle, hlt⟩
        have hz_bounds : -(2 : ℤ) ^ (k + 1) ≤ z ∧ z < -(2 : ℤ) ^ k := by
          have hle_z : ((2 : ℤ) ^ k) ≤ (m : ℤ) := by exact_mod_cast hle
          have hlt_z : (m : ℤ) < (2 : ℤ) ^ (k + 1) := by exact_mod_cast hlt
          omega
        set r := (z + (2 : ℤ) ^ (k + 1)).toNat
        have hr_lt : r < 2 ^ k := by
          have hr_eq : (r : ℤ) = z + (2 : ℤ) ^ (k + 1) := by omega
          have h2k1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ]; ring
          exact_mod_cast (show (r : ℤ) < (2 : ℤ) ^ k by linarith)
        rcases exists_valTwo_of_lt_two_pow k hr_lt with ⟨u, hu_len, hu_val⟩
        refine ⟨1 :: 0 :: u, ⟨List.cons_ne_nil _ _, ?_, ?_⟩, ?_⟩
        · rintro ⟨_, ht⟩; injection ht with h01; exact Fin.zero_ne_one h01
        · rintro ⟨_, ht⟩; injection ht with _ ht'; injection ht' with h10
          exact Fin.zero_ne_one h10.symm
        · simp only [valTwoC_cons_simplified, Fin.val_one, Nat.cast_one, one_mul, List.length_cons,
            valTwo_cons, Fin.val_zero, zero_mul, zero_add, hu_len, hu_val]; omega

/-- The two's complement valuation $\mathrm{val}_{2c}$ restricts to a bijection from
$\Sigma^+ \setminus (00\Sigma^* \cup 11\Sigma^*)$ onto $\mathbb{Z}$. -/
theorem valTwoC_bijective : Function.Bijective (fun w : twosComplLang ↦ valTwoC w.1) := by
  refine ⟨fun u v h ↦ Subtype.ext (valTwoC_injective_on_twosComplLang u.2 v.2 h), fun z ↦ ?_⟩
  rcases valTwoC_surjective_on_twosComplLang z with ⟨w, hw, rfl⟩
  exact ⟨⟨w, hw⟩, rfl⟩

/-- Equivalence between `twosComplLang` and $\mathbb{Z}$ induced by `valTwoC`. -/
noncomputable def valTwoCEquiv : twosComplLang ≃ ℤ :=
  Equiv.ofBijective (fun w : twosComplLang ↦ valTwoC w.1) valTwoC_bijective

/-- The canonical two's complement representation $\mathrm{rep}_{2c} : \mathbb{Z} \to
\Sigma^+ \setminus (00\Sigma^* \cup 11\Sigma^*)$. -/
noncomputable def repTwoC (n : ℤ) : List (Fin 2) := (valTwoCEquiv.symm n).1

/-- Definitional unfolding of `repTwoC`. -/
theorem repTwoC_def (n : ℤ) : repTwoC n = (valTwoCEquiv.symm n).1 := by rfl

/-- Every two's complement representation $\mathrm{rep}_{2c}(n)$ lies in `twosComplLang`. -/
theorem repTwoC_mem (n : ℤ) : repTwoC n ∈ twosComplLang := (valTwoCEquiv.symm n).2

/-- Left-right inverse identity $\mathrm{val}_{2c}(\mathrm{rep}_{2c}(n)) = n$. -/
@[simp, grind =]
theorem valTwoC_repTwoC (n : ℤ) : valTwoC (repTwoC n) = n := valTwoCEquiv.apply_symm_apply n

/-- Right-left inverse identity $\mathrm{rep}_{2c}(\mathrm{val}_{2c}(w)) = w$ for
$w \in \Sigma^+ \setminus (00\Sigma^* \cup 11\Sigma^*)$. -/
theorem repTwoC_valTwoC {w : List (Fin 2)} (hw : w ∈ twosComplLang) :
    repTwoC (valTwoC w) = w := congrArg Subtype.val (valTwoCEquiv.symm_apply_apply ⟨w, hw⟩)

/-- Every integer $n \in \mathbb{Z}$ admits a unique two's complement representation
$w \in \Sigma^+ \setminus (00\Sigma^* \cup 11\Sigma^*)$ with $\mathrm{val}_{2c}(w) = n$. -/
theorem existsUnique_twosComplLang (n : ℤ) :
    ∃! w : List (Fin 2), w ∈ twosComplLang ∧ valTwoC w = n :=
  ⟨repTwoC n, ⟨repTwoC_mem n, valTwoC_repTwoC n⟩,
    fun _ ⟨hw, hval⟩ ↦ hval ▸ (repTwoC_valTwoC hw).symm⟩

/-- Introductory two's complement addition check ($11 + (-15) = -4$):
$\mathrm{val}_{2c}(01011) = 11$, $\mathrm{val}_{2c}(10001) = -15$,
$\mathrm{val}_{2c}(11100) = -4$, and $\mathrm{rep}_{2c}(-4) = 100$. -/
theorem example_twos_complement_sum :
    valTwo ([0, 1, 0, 1, 1] : List (Fin 2)) = 11 ∧
      valTwo ([1, 0, 0, 0, 1] : List (Fin 2)) = 17 ∧
      valTwo ([1, 1, 1, 0, 0] : List (Fin 2)) = 28 ∧
      valTwoC ([0, 1, 0, 1, 1] : List (Fin 2)) = 11 ∧
      valTwoC ([1, 0, 0, 0, 1] : List (Fin 2)) = -15 ∧
      valTwoC ([1, 1, 1, 0, 0] : List (Fin 2)) = -4 ∧
      repTwoC (-4) = [1, 0, 0] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hmem : ([1, 0, 0] : List (Fin 2)) ∈ twosComplLang := by rw [mem_twosComplLang_iff]; decide
  exact (show valTwoC ([1, 0, 0] : List (Fin 2)) = -4 by decide) ▸ repTwoC_valTwoC hmem

end Papers.arxiv_2205_02574
