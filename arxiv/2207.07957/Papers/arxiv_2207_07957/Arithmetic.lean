module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Bedhouche and Bakir Farhi,
"On some products taken over the prime numbers", arXiv:2207.07957 (v1),
https://arxiv.org/abs/2207.07957v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Chebyshev
public import Papers.arxiv_2207_07957.Defs

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Arithmetic Properties of the Prime-Floor Products $\rho_n$ and $\sigma_n$

This file establishes the prime-factorization identities for $n!$ in terms of prime-power floors
and base-$p$ digit sums, the divisibility chains and parity recurrence satisfied by the special
prime-floor products $\rho_n = \prod_{p \le n} p^{\lfloor n / p \rfloor}$ and
$\sigma_n = \prod_{p \le n + 1} p^{\lfloor n / (p - 1) \rfloor}$, the sharp factorial and
least-common-multiple bounds $(n + 1)! \mid \sigma_n \mid n! \cdot \mathrm{lcm}(1, \dots, n + 1)$,
the leading asymptotic equivalence $\log \sigma_n \sim n \log n$, and the exact characterization of
the $p$-adic valuation of $\sigma_n / n!$ for primes $\sqrt{n + 1} < p \le n + 1$ in terms of
primes of the form $\lfloor n / k + 1 \rfloor$.

## Main declarations

* `Papers.arxiv_2207_07957.factorial_eq_prod_primesLE_pow_sum`,
  `Papers.arxiv_2207_07957.factorial_eq_prod_primesLE_pow_digits`: Legendre's prime-factorization
  formulas $n! = \prod_{p \le n} p^{\sum_{i \ge 1} \lfloor n / p^i \rfloor}$ and
  $n! = \prod_{p \le n} p^{(n - S_p(n)) / (p - 1)}$.
* `Papers.arxiv_2207_07957.rho_dvd_succ`, `Papers.arxiv_2207_07957.sigma_dvd_succ`,
  `Papers.arxiv_2207_07957.rho_dvd_sigma`, `Papers.arxiv_2207_07957.rho_dvd_factorial`,
  `Papers.arxiv_2207_07957.factorial_dvd_sigma`,
  `Papers.arxiv_2207_07957.sigma_dvd_two_mul_factorial`,
  `Papers.arxiv_2207_07957.sigma_two_mul_add_one`:
  divisibility relations among $\rho_n$, $\sigma_n$, $n!$, and $(2n)!$, together with the
  odd-index identity $\sigma_{2n + 1} = 2 \sigma_{2n}$.
* `Papers.arxiv_2207_07957.factorial_succ_dvd_sigma`,
  `Papers.arxiv_2207_07957.sigma_dvd_factorial_mul_lcmUpto_succ`,
  `Papers.arxiv_2207_07957.factorial_succ_dvd_sigma_and_dvd_factorial_mul_lcmUpto`:
  optimal factorial divisor and least-common-multiple multiple bounds for $\sigma_n$.
* `Papers.arxiv_2207_07957.isEquivalent_log_sigma_atTop`: asymptotic equivalence
  $\log \sigma_n \sim n \log n$ as $n \to \infty$.
* `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial`,
  `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial_eq_zero_or_one`,
  `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial_eq_one_iff`,
  `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial_eq_one_iff_mem_primeFloorNearSet`:
  base-$p$ digit-sum formula $\vartheta_p(\sigma_n / n!) = \lfloor S_p(n) / (p - 1) \rfloor$ and
  characterization of primes $\sqrt{n + 1} < p \le n + 1$ dividing $\sigma_n / n!$ via
  $p = \lfloor n / k + 1 \rfloor$ ($p \in \mathscr{A}'_n$).
* `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial_seven_three`,
  `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial_seven_five`:
  concrete benchmark checks on $n = 7$ at $p = 3$ (valuation $1$, witnessed by $k = 3$) and
  $p = 5$ (valuation $0$).

## Source correspondence

* `arXiv:2207.07957v1`, Section 1 (p. 2, `\eqref{eq24}`, `\eqref{eq25}`): Legendre product
  identities for $n!$.
* `arXiv:2207.07957v1`, Section 3 (pp. 7–10, `\eqref{eq9}`): arithmetic divisibility properties
  of $\rho_n$ and $\sigma_n$,
  asymptotic equivalence $\log \sigma_n \sim n \log n$, and $p$-adic valuations of $\sigma_n / n!$.

## Formalization Notes

None.
-/

open scoped Asymptotics

public section

namespace Papers.arxiv_2207_07957

/-! ### Private Multiplicity and Digit Helpers -/

private lemma dvd_of_prime_multiplicity_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → multiplicity p a ≤ multiplicity p b) :
    a ∣ b := by
  rw [← Nat.factorization_prime_le_iff_dvd ha hb]
  intro p hp
  rw [Nat.factorization_def a hp, Nat.factorization_def b hp]
  exact h p hp

private lemma multiplicity_factorial_eq_sum {n p b : ℕ} (hp : p.Prime) (hnb : Nat.log p n < b) :
    multiplicity p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  have hfin : FiniteMultiplicity p n.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos n⟩
  exact Nat.cast_injective (R := ℕ∞)
    (hfin.emultiplicity_eq_multiplicity.symm.trans (hp.emultiplicity_factorial hnb))

private lemma multiplicity_prod_prime_pow {S : Finset ℕ} {e : ℕ → ℕ} {p : ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hp : p.Prime) :
    multiplicity p (∏ q ∈ S, q ^ e q) = if p ∈ S then e p else 0 := by
  rw [← Nat.factorization_def _ hp,
    Nat.factorization_prod_apply fun q hq ↦ pow_ne_zero _ (hS q hq).ne_zero]
  have hterm : ∀ q ∈ S, (q ^ e q).factorization p = if q = p then e q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS q hq).factorization,
      Finsupp.single_apply]
    split_ifs with hqp
    · subst hqp; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma div_pred_eq_multiplicity_factorial_add {n p : ℕ} (hp : p.Prime) :
    n / (p - 1) = multiplicity p n.factorial + (p.digits n).sum / (p - 1) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hsub : (p - 1) * multiplicity p n.factorial = n - (p.digits n).sum :=
    hp.sub_one_mul_multiplicity_factorial
  have hle : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
  have hn_eq : n = (p.digits n).sum + (p - 1) * multiplicity p n.factorial := by omega
  conv_lhs => rw [hn_eq]
  rw [Nat.add_mul_div_left _ _ hp1, add_comm]

private lemma digit_sum_le_mul_pred {p : ℕ} (hp : 2 ≤ p) :
    ∀ {k n : ℕ}, n < p ^ k → (p.digits n).sum ≤ k * (p - 1)
  | 0, n, hn => by
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp
  | k + 1, 0, _ => by simp
  | k + 1, n + 1, hn => by
    rw [Nat.digits_of_two_le_of_pos hp (Nat.succ_pos n), List.sum_cons]
    have hmod : (n + 1) % p ≤ p - 1 := by
      have := Nat.mod_lt (n + 1) (by omega : 0 < p)
      omega
    have hdiv : (n + 1) / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      simpa [pow_succ] using hn
    have hih := digit_sum_le_mul_pred hp hdiv
    calc
      (n + 1) % p + (p.digits ((n + 1) / p)).sum
        ≤ (p - 1) + k * (p - 1) := Nat.add_le_add hmod hih
      _ = (k + 1) * (p - 1) := by ring

private lemma digit_sum_lt_mul_pred {p : ℕ} (hp : 2 ≤ p) :
    ∀ {k n : ℕ}, n + 1 < p ^ k → (p.digits n).sum < k * (p - 1)
  | 0, n, hn => by simp at hn
  | k + 1, 0, _ => by
    simp only [Nat.digits_zero, List.sum_nil]
    exact Nat.mul_pos (Nat.succ_pos k) (by omega)
  | k + 1, n + 1, hn => by
    rw [Nat.digits_of_two_le_of_pos hp (Nat.succ_pos n), List.sum_cons]
    have hmod_lt : (n + 1) % p < p := Nat.mod_lt (n + 1) (by omega)
    have hdiv_lt : (n + 1) / p < p ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
      have h1 : n + 1 < p ^ (k + 1) := by omega
      simpa [pow_succ] using h1
    by_cases hdiv_eq : (n + 1) / p + 1 < p ^ k
    · have hih := digit_sum_lt_mul_pred hp hdiv_eq
      calc
        (n + 1) % p + (p.digits ((n + 1) / p)).sum
          < (p - 1) + k * (p - 1) := by omega
        _ = (k + 1) * (p - 1) := by ring
    · have hdiv_val : (n + 1) / p + 1 = p ^ k := by omega
      have hmod_strict : (n + 1) % p < p - 1 := by
        have hdecomp : p * ((n + 1) / p) + (n + 1) % p = n + 1 := Nat.div_add_mod (n + 1) p
        have hpow : p ^ (k + 1) = p * ((n + 1) / p) + p := by
          calc
            p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
            _ = p * ((n + 1) / p + 1) := by rw [← hdiv_val]
            _ = p * ((n + 1) / p) + p := by ring
        omega
      have hle := digit_sum_le_mul_pred hp hdiv_lt
      calc
        (n + 1) % p + (p.digits ((n + 1) / p)).sum
          < (p - 1) + k * (p - 1) := by omega
        _ = (k + 1) * (p - 1) := by ring

/-! ### Legendre Product Identities for $n!$ -/

/-- Prime-factorization formula $n! = \prod_{p \le n} p^{\sum_{i=1}^{\lfloor \log_p n \rfloor}
\lfloor n / p^i \rfloor}$ expressing the factorial as a finite product over primes at most $n$. -/
theorem factorial_eq_prod_primesLE_pow_sum (n : ℕ) :
    n.factorial =
      ∏ p ∈ Nat.primesLE n, p ^ (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i) := by
  have hrhs_ne :
      (∏ p ∈ Nat.primesLE n, p ^ (∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i)) ≠ 0 :=
    (Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos _).ne'
  rw [Nat.eq_iff_prime_multiplicity_eq _ _ (Nat.factorial_ne_zero n) hrhs_ne]
  intro p hp
  rw [multiplicity_factorial_eq_sum hp (Nat.lt_succ_self _),
    multiplicity_prod_prime_pow (fun _ ↦ Nat.prime_of_mem_primesLE) hp]
  split_ifs with hmem
  · rfl
  · rw [Nat.mem_primesLE] at hmem
    have hlt : n < p := lt_of_not_ge fun hle ↦ hmem ⟨hle, hp⟩
    rw [Nat.log_of_lt hlt]
    simp

/-- Base-$p$ digit-sum form $n! = \prod_{p \le n} p^{(n - S_p(n)) / (p - 1)}$ of the prime
factorization of $n!$. -/
theorem factorial_eq_prod_primesLE_pow_digits (n : ℕ) :
    n.factorial = ∏ p ∈ Nat.primesLE n, p ^ ((n - (p.digits n).sum) / (p - 1)) := by
  rw [factorial_eq_prod_primesLE_pow_sum n]
  refine Finset.prod_congr rfl fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primesLE hp_mem
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  congr 1
  rw [← multiplicity_factorial_eq_sum hp (Nat.lt_succ_self _),
    ← hp.sub_one_mul_multiplicity_factorial, Nat.mul_div_right _ hp1]

/-! ### Divisibility Relations and Parity Recurrence for $\rho_n$ and $\sigma_n$ -/

/-- For every natural number $n$, $\rho_n$ divides $\rho_{n + 1}$. -/
theorem rho_dvd_succ (n : ℕ) : rho n ∣ rho (n + 1) := by
  refine dvd_of_prime_multiplicity_le (rho_ne_zero n) (rho_ne_zero (n + 1)) fun p hp ↦ ?_
  rw [multiplicity_rho hp, multiplicity_rho hp]
  exact Nat.div_le_div_right (Nat.le_succ n)

/-- For every natural number $n$, $\sigma_n$ divides $\sigma_{n + 1}$. -/
theorem sigma_dvd_succ (n : ℕ) : sigma n ∣ sigma (n + 1) := by
  refine dvd_of_prime_multiplicity_le (sigma_ne_zero n) (sigma_ne_zero (n + 1)) fun p hp ↦ ?_
  rw [multiplicity_sigma hp, multiplicity_sigma hp]
  exact Nat.div_le_div_right (Nat.le_succ n)

/-- For every natural number $n$, $\rho_n$ divides $\sigma_n$. -/
theorem rho_dvd_sigma (n : ℕ) : rho n ∣ sigma n := by
  refine dvd_of_prime_multiplicity_le (rho_ne_zero n) (sigma_ne_zero n) fun p hp ↦ ?_
  rw [multiplicity_rho hp, multiplicity_sigma hp]
  exact Nat.div_le_div_left (Nat.pred_le p) (Nat.sub_pos_of_lt hp.one_lt)

/-- For every natural number $n$, $\rho_n$ divides $n!$. -/
theorem rho_dvd_factorial (n : ℕ) : rho n ∣ n.factorial := by
  refine dvd_of_prime_multiplicity_le (rho_ne_zero n) (Nat.factorial_ne_zero n) fun p hp ↦ ?_
  rw [multiplicity_rho hp,
    multiplicity_factorial_eq_sum hp (b := max 2 (Nat.log p n + 1)) (by omega)]
  have hmem : 1 ∈ Finset.Ico 1 (max 2 (Nat.log p n + 1)) := by
    rw [Finset.mem_Ico]
    omega
  simpa using Finset.single_le_sum (fun i _ ↦ Nat.zero_le (n / p ^ i)) hmem

/-- For every natural number $n$, $n!$ divides $\sigma_n$. -/
theorem factorial_dvd_sigma (n : ℕ) : n.factorial ∣ sigma n := by
  refine dvd_of_prime_multiplicity_le (Nat.factorial_ne_zero n) (sigma_ne_zero n) fun p hp ↦ ?_
  rw [multiplicity_sigma hp, div_pred_eq_multiplicity_factorial_add hp]
  exact Nat.le_add_right _ _

/-- For every natural number $n$, $\sigma_n$ divides $(2n)!$. -/
theorem sigma_dvd_two_mul_factorial (n : ℕ) : sigma n ∣ (2 * n).factorial := by
  refine dvd_of_prime_multiplicity_le (sigma_ne_zero n) (Nat.factorial_ne_zero (2 * n))
    fun p hp ↦ ?_
  rw [multiplicity_sigma hp]
  have hle_rho : n / (p - 1) ≤ (2 * n) / p := by
    rw [Nat.le_div_iff_mul_le hp.pos]
    have hmul : (n / (p - 1)) * (p - 1) ≤ n := Nat.div_mul_le_self n (p - 1)
    have hp2 : p ≤ 2 * (p - 1) := by
      have := hp.two_le
      omega
    calc
      (n / (p - 1)) * p ≤ (n / (p - 1)) * (2 * (p - 1)) := Nat.mul_le_mul_left _ hp2
      _ = 2 * ((n / (p - 1)) * (p - 1)) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hmul
  have hrho_le : (2 * n) / p ≤ multiplicity p (2 * n).factorial := by
    rw [← multiplicity_rho (n := 2 * n) hp, ← Nat.factorization_def _ hp,
      ← Nat.factorization_def _ hp]
    exact (Nat.factorization_le_iff_dvd (rho_ne_zero (2 * n))
      (Nat.factorial_ne_zero (2 * n))).mpr (rho_dvd_factorial (2 * n)) p
  exact hle_rho.trans hrho_le

/-- Odd-index recurrence $\sigma_{2n + 1} = 2 \sigma_{2n}$ for every natural number $n$. -/
theorem sigma_two_mul_add_one (n : ℕ) : sigma (2 * n + 1) = 2 * sigma (2 * n) := by
  have hrhs_ne : 2 * sigma (2 * n) ≠ 0 := mul_ne_zero two_ne_zero (sigma_ne_zero (2 * n))
  rw [Nat.eq_iff_prime_multiplicity_eq _ _ (sigma_ne_zero (2 * n + 1)) hrhs_ne]
  intro p hp
  rw [multiplicity_sigma hp, ← Nat.factorization_def (2 * sigma (2 * n)) hp,
    Nat.factorization_mul two_ne_zero (sigma_ne_zero (2 * n)), Finsupp.add_apply,
    Nat.factorization_def (sigma (2 * n)) hp, multiplicity_sigma hp]
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.Prime.factorization_self Nat.prime_two]
    omega
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    rw [Nat.factorization_eq_zero_of_lt (by omega : 2 < p), zero_add]
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hndvd : ¬(p - 1) ∣ 2 * n + 1 := by
      intro hdvd
      have h2dvd : 2 ∣ p - 1 := ⟨k, by omega⟩
      have h2odd : 2 ∣ 2 * n + 1 := dvd_trans h2dvd hdvd
      omega
    exact Nat.succ_div_of_not_dvd hndvd

/-! ### Sharp Factorial and LCM Bounds for $\sigma_n$ -/

/-- For every natural number $n$, $(n + 1)!$ divides $\sigma_n$. -/
theorem factorial_succ_dvd_sigma (n : ℕ) : (n + 1).factorial ∣ sigma n := by
  refine dvd_of_prime_multiplicity_le (Nat.factorial_ne_zero (n + 1)) (sigma_ne_zero n)
    fun p hp ↦ ?_
  rw [multiplicity_sigma hp, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt), mul_comm,
    hp.sub_one_mul_multiplicity_factorial]
  have hnil : p.digits (n + 1) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpos : 0 < (p.digits (n + 1)).sum :=
    List.sum_pos_iff_exists_pos_nat.mpr ⟨_, List.getLast_mem hnil,
      Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p (Nat.succ_ne_zero n))⟩
  omega

/-- For every natural number $n$, $\sigma_n$ divides $n! \cdot \mathrm{lcm}(1, 2, \dots, n + 1)$. -/
theorem sigma_dvd_factorial_mul_lcmUpto_succ (n : ℕ) :
    sigma n ∣ n.factorial * Nat.lcmUpto (n + 1) := by
  have hrhs_ne : n.factorial * Nat.lcmUpto (n + 1) ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero n) (Nat.lcmUpto_ne_zero (n + 1))
  refine dvd_of_prime_multiplicity_le (sigma_ne_zero n) hrhs_ne fun p hp ↦ ?_
  rw [multiplicity_sigma hp, div_pred_eq_multiplicity_factorial_add hp,
    ← Nat.factorization_def (n.factorial * Nat.lcmUpto (n + 1)) hp,
    Nat.factorization_mul (Nat.factorial_ne_zero n) (Nat.lcmUpto_ne_zero (n + 1)),
    Finsupp.add_apply, Nat.factorization_def n.factorial hp, Nat.factorization_lcmUpto (n + 1) hp]
  refine Nat.add_le_add_left ?_ _
  have hpow : n + 1 < p ^ (Nat.log p (n + 1) + 1) :=
    Nat.lt_pow_succ_log_self hp.one_lt (n + 1)
  have hsum_lt : (p.digits n).sum < (Nat.log p (n + 1) + 1) * (p - 1) :=
    digit_sum_lt_mul_pred hp.two_le hpow
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hp.one_lt)).mpr hsum_lt)

/-- Combined divisibility sandwich $(n + 1)! \mid \sigma_n$ and
$\sigma_n \mid n! \cdot \mathrm{lcm}(1, 2, \dots, n + 1)$ for all $n \in \mathbb{N}$. -/
theorem factorial_succ_dvd_sigma_and_dvd_factorial_mul_lcmUpto (n : ℕ) :
    (n + 1).factorial ∣ sigma n ∧ sigma n ∣ n.factorial * Nat.lcmUpto (n + 1) :=
  ⟨factorial_succ_dvd_sigma n, sigma_dvd_factorial_mul_lcmUpto_succ n⟩

/-! ### Leading Asymptotic Equivalence $\log \sigma_n \sim n \log n$ -/

private lemma factorial_le_self_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (n + 1) (ih.trans ?_)
    exact Nat.pow_le_pow_left (Nat.le_succ n) n

/-- Asymptotic equivalence $\log \sigma_n \sim n \log n$ as $n \to \infty$. -/
theorem isEquivalent_log_sigma_atTop :
    (fun n : ℕ ↦ Real.log (sigma n)) ~[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_atTop
  have hlow_lim :
      Filter.Tendsto (fun n : ℕ ↦ 1 - (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hinv_zero
  have hupp_lim :
      Filter.Tendsto (fun n : ℕ ↦ 1 + 2 * (Real.log 4 + 4) * (Real.log (n : ℝ))⁻¹)
        Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (hinv_zero.const_mul (2 * (Real.log 4 + 4)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hprod_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
    have hfac_le : n.factorial ≤ sigma n :=
      (Nat.factorial_le (Nat.le_succ n)).trans
        (Nat.le_of_dvd (sigma_pos n) (factorial_succ_dvd_sigma n))
    have hlog_fac_le : Real.log (n.factorial : ℝ) ≤ Real.log (sigma n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_le.mpr hfac_le)
    have hstirling := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
      refine Real.log_nonneg ?_
      have := Real.two_le_pi
      linarith
    have hlow_raw : (n : ℝ) * Real.log n - n ≤ Real.log (sigma n : ℝ) := by linarith
    have hdiv_eq :
        1 - (Real.log (n : ℝ))⁻¹ = ((n : ℝ) * Real.log n - n) / ((n : ℝ) * Real.log n) := by
      field_simp [hn_pos.ne', hlog_pos.ne']
    rw [Pi.div_apply, hdiv_eq]
    exact div_le_div_of_nonneg_right hlow_raw hprod_pos.le
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hprod_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
    have hsig_le : sigma n ≤ n.factorial * Nat.lcmUpto (n + 1) :=
      Nat.le_of_dvd (mul_pos (Nat.factorial_pos n) (Nat.lcmUpto_pos (n + 1)))
        (sigma_dvd_factorial_mul_lcmUpto_succ n)
    have hlog_sig_le :
        Real.log (sigma n : ℝ) ≤
          Real.log (n.factorial : ℝ) + Real.log (Nat.lcmUpto (n + 1) : ℝ) := by
      rw [← Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
        (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero (n + 1))), ← Nat.cast_mul]
      exact Real.log_le_log (Nat.cast_pos.mpr (sigma_pos n)) (Nat.cast_le.mpr hsig_le)
    have hlog_fac_le : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
      calc
        Real.log (n.factorial : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
            (Nat.cast_le.mpr (factorial_le_self_pow n))
        _ = (n : ℝ) * Real.log n := by rw [Nat.cast_pow, Real.log_pow]
    have hlog_lcm_le : Real.log (Nat.lcmUpto (n + 1) : ℝ) ≤ 2 * (Real.log 4 + 4) * n := by
      rw [← Chebyshev.psi_eq_log_lcmUpto (n + 1)]
      have hpsi := Chebyshev.psi_le_const_mul_self (x := ((n + 1 : ℕ) : ℝ)) (by positivity)
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hc_pos : 0 ≤ Real.log 4 + 4 := by positivity
      push_cast at hpsi ⊢
      nlinarith
    have hupp_raw :
        Real.log (sigma n : ℝ) ≤ (n : ℝ) * Real.log n + 2 * (Real.log 4 + 4) * n := by
      linarith
    have hdiv_eq :
        1 + 2 * (Real.log 4 + 4) * (Real.log (n : ℝ))⁻¹ =
          ((n : ℝ) * Real.log n + 2 * (Real.log 4 + 4) * n) / ((n : ℝ) * Real.log n) := by
      field_simp [hn_pos.ne', hlog_pos.ne']
    rw [Pi.div_apply, hdiv_eq]
    exact div_le_div_of_nonneg_right hupp_raw hprod_pos.le

/-! ### Prime Valuations of $\sigma_n / n!$ Above $\sqrt{n + 1}$ -/

private lemma digits_sum_of_lt_sq {n p : ℕ} (hp : 2 ≤ p) (hn : n < p ^ 2) :
    (p.digits n).sum = n % p + n / p := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [Nat.digits_of_two_le_of_pos hp (Nat.pos_of_ne_zero hn0), List.sum_cons]
    rcases eq_or_ne (n / p) 0 with hdiv0 | hdiv_ne
    · simp [hdiv0]
    · have hdiv_lt : n / p < p := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < p)]
        simpa [sq] using hn
      rw [Nat.digits_of_lt p (n / p) hdiv_ne hdiv_lt, List.sum_singleton]

private lemma nat_succ_lt_sq_of_sqrt_lt {n p : ℕ} (hp : p.Prime)
    (hp_gt : Real.sqrt (n + 1) < p) :
    n + 1 < p ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hsq : (n : ℝ) + 1 < (p : ℝ) ^ 2 := (Real.sqrt_lt' hp_pos).mp hp_gt
  exact_mod_cast hsq

/-- For every natural number $n$ and prime $p$, the $p$-adic valuation of the integer quotient
$\sigma_n / n!$ equals $\lfloor S_p(n) / (p - 1) \rfloor$, where $S_p(n)$ is the sum of the
base-$p$ digits of $n$. -/
theorem multiplicity_sigma_div_factorial {n p : ℕ} (hp : p.Prime) :
    multiplicity p (sigma n / n.factorial) = (p.digits n).sum / (p - 1) := by
  rw [← Nat.factorization_def _ hp, Nat.factorization_div (factorial_dvd_sigma n),
    Finsupp.tsub_apply, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    multiplicity_sigma hp, div_pred_eq_multiplicity_factorial_add hp, Nat.add_sub_cancel_left]

/-- For every positive integer $n$ and prime $p$ satisfying $\sqrt{n + 1} < p \le n + 1$, the
$p$-adic valuation of $\sigma_n / n!$ belongs to $\{0, 1\}$. -/
theorem multiplicity_sigma_div_factorial_eq_zero_or_one {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp_gt : Real.sqrt (n + 1) < p) (hp_le : p ≤ n + 1) :
    multiplicity p (sigma n / n.factorial) = 0 ∨ multiplicity p (sigma n / n.factorial) = 1 := by
  rw [multiplicity_sigma_div_factorial hp]
  rcases Nat.lt_or_eq_of_le hp_le with hlt | heq
  · have hp_le_n : p ≤ n := Nat.le_of_lt_succ hlt
    have hdiv_pos : 0 < n / p := Nat.div_pos hp_le_n hp.pos
    have hn_sq : n + 1 < p ^ 2 := nat_succ_lt_sq_of_sqrt_lt hp hp_gt
    have hdiv_lt : n / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]
      have : n < p ^ 2 := by omega
      simpa [sq] using this
    rw [Nat.digits_of_two_le_of_pos hp.two_le hn, List.sum_cons,
      Nat.digits_of_lt p (n / p) hdiv_pos.ne' hdiv_lt, List.sum_singleton]
    have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
    have hdecomp : p * (n / p) + n % p = n := Nat.div_add_mod n p
    have hsum_lt : n % p + n / p < 2 * (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1] at hn_sq hdecomp ⊢
      nlinarith
    have hval_lt : (n % p + n / p) / (p - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hp.one_lt)).mpr hsum_lt
    generalize (n % p + n / p) / (p - 1) = v at hval_lt ⊢
    omega
  · right
    have hn0 : n ≠ 0 := by omega
    have hnp : n < p := by omega
    rw [Nat.digits_of_lt p n hn0 hnp, List.sum_singleton]
    have hnp1 : n = p - 1 := by omega
    rw [hnp1, Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)]

/-- For every positive integer $n$ and prime $p$ satisfying $\sqrt{n + 1} < p \le n + 1$, the
equality $\vartheta_p(\sigma_n / n!) = 1$ holds if and only if $p = \lfloor n / k + 1 \rfloor$ for
some positive integer $k < \sqrt{n + 1} + 1$. -/
theorem multiplicity_sigma_div_factorial_eq_one_iff {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp_gt : Real.sqrt (n + 1) < p) (hp_le : p ≤ n + 1) :
    multiplicity p (sigma n / n.factorial) = 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) < Real.sqrt (n + 1) + 1 ∧ p = ⌊(n : ℝ) / k + 1⌋₊ := by
  have hn_sq : n + 1 < p ^ 2 := nat_succ_lt_sq_of_sqrt_lt hp hp_gt
  have hn_lt_sq : n < p ^ 2 := by omega
  have hp2 : 2 ≤ p := hp.two_le
  constructor
  · intro hval
    rw [multiplicity_sigma_div_factorial hp, digits_sum_of_lt_sq hp2 hn_lt_sq] at hval
    have hsum_ge : p - 1 ≤ n % p + n / p := by
      have hne : (n % p + n / p) / (p - 1) ≠ 0 := by rw [hval]; decide
      exact le_of_not_gt fun hlt ↦ hne (Nat.div_eq_zero_iff.mpr (Or.inr hlt))
    refine ⟨n / p + 1, Nat.succ_pos _, ?_, ?_⟩
    · have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hs_sq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      have hpa : (p : ℝ) * ((n / p : ℕ) : ℝ) ≤ n := by
        exact_mod_cast Nat.mul_div_le n p
      have ha_lt : ((n / p : ℕ) : ℝ) < Real.sqrt ((n : ℝ) + 1) := by
        rcases eq_or_ne (n / p) 0 with ha0 | ha_ne
        · simpa [ha0] using hs_pos
        · have ha_pos : (0 : ℝ) < (n / p : ℕ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha_ne)
          nlinarith
      push_cast
      linarith
    · rw [natFloor_div_add_one]
      have hmod_lt : n % p < p := Nat.mod_lt n hp.pos
      have hdecomp : p * (n / p) + n % p = n := Nat.div_add_mod n p
      generalize n / p = q, n % p = r at hsum_ge hmod_lt hdecomp ⊢
      have hdiv_ge : p - 1 ≤ n / (q + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.add_one_pos q)]
        have hid : (p - 1) * (q + 1) + q = p * q + (p - 1) := by
          have hp1 : 1 ≤ p := hp.one_le
          zify [hp1]
          ring
        omega
      have hdiv_lt : n / (q + 1) < p := by
        rw [Nat.div_lt_iff_lt_mul (Nat.add_one_pos q)]
        have hid : p * (q + 1) = p * q + p := by ring
        omega
      generalize n / (q + 1) = d at hdiv_ge hdiv_lt ⊢
      omega
  · rintro ⟨k, hk1, hk_lt, hp_eq⟩
    rw [natFloor_div_add_one] at hp_eq
    have hnk : n / k = p - 1 := by omega
    have hk_pos : 0 < k := by omega
    have hlow : (p - 1) * k ≤ n := by
      rw [← hnk, mul_comm]
      exact Nat.mul_div_le n k
    have hupp : n < p * k := by
      have := Nat.lt_mul_div_succ n hk_pos
      have hp1 : n / k + 1 = p := by omega
      rwa [hp1, mul_comm] at this
    have hk_le_p : k ≤ p := by
      have hk_real : (k : ℝ) < (p : ℝ) + 1 := by linarith
      have hk_nat : k < p + 1 := by exact_mod_cast hk_real
      omega
    have hpk1_le : p * (k - 1) ≤ n := by
      have hp1 : 1 ≤ p := hp.one_le
      have hid : p * (k - 1) + (p - k) = (p - 1) * k := by zify [hk1, hk_le_p, hp1]; ring
      omega
    set a₀ : ℕ := n - p * (k - 1)
    have hn_decomp : p * (k - 1) + a₀ = n := Nat.add_sub_of_le hpk1_le
    have ha0_lt : a₀ < p := by
      have : p * k = p * (k - 1) + p := by zify [hk1]; ring
      omega
    have hdiv_p : n / p = k - 1 := by
      rw [← hn_decomp, Nat.mul_add_div hp.pos,
        Nat.div_eq_zero_iff.mpr (Or.inr ha0_lt), add_zero]
    have hmod_p : n % p = a₀ := by
      have := Nat.div_add_mod n p
      rw [hdiv_p] at this
      omega
    have hsum_ge : p - 1 ≤ a₀ + (k - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hid : p * (k - 1) + (p - 1) = (p - 1) * k + (k - 1) := by zify [hk1, hp1]; ring
      omega
    have hval_ge : 1 ≤ multiplicity p (sigma n / n.factorial) := by
      rw [multiplicity_sigma_div_factorial hp, digits_sum_of_lt_sq hp2 hn_lt_sq, hmod_p, hdiv_p]
      exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mpr (by omega)
    rcases multiplicity_sigma_div_factorial_eq_zero_or_one hn hp hp_gt hp_le with h0 | h1
    · omega
    · exact h1

/-- Membership form of the large-prime valuation characterization: for every positive integer $n$
and prime $\sqrt{n + 1} < p \le n + 1$, we have $\vartheta_p(\sigma_n / n!) = 1$ if and only if
$p \in \mathscr{A}'_n$. -/
theorem multiplicity_sigma_div_factorial_eq_one_iff_mem_primeFloorNearSet {n p : ℕ}
    (hn : 1 ≤ n) (hp : p.Prime) (hp_gt : Real.sqrt (n + 1) < p) (hp_le : p ≤ n + 1) :
    multiplicity p (sigma n / n.factorial) = 1 ↔ p ∈ primeFloorNearSet n := by
  rw [multiplicity_sigma_div_factorial_eq_one_iff hn hp hp_gt hp_le, mem_primeFloorNearSet]
  refine ⟨fun ⟨k, hk1, hk_lt, hp_eq⟩ ↦ ⟨⟨k, hk1, hk_lt, hp_eq.symm⟩, hp⟩,
    fun ⟨⟨k, hk1, hk_lt, hp_eq⟩, _⟩ ↦ ⟨k, hk1, hk_lt, hp_eq.symm⟩⟩

/-! ### Concrete Non-Vacuity Benchmarks on $n = 7$ -/

/-- Benchmark at $(n, p) = (7, 3)$: $3$ satisfies $\sqrt{8} < 3 \le 8$, belongs to
$\mathscr{A}'_7$ via $k = 3$ ($3 = \lfloor 7 / 3 + 1 \rfloor$), and has valuation
$\vartheta_3(\sigma_7 / 7!) = 1$. -/
theorem multiplicity_sigma_div_factorial_seven_three :
    multiplicity 3 (sigma 7 / Nat.factorial 7) = 1 ∧ 3 ∈ primeFloorNearSet 7 := by
  have hp_gt : Real.sqrt ((7 : ℕ) + 1) < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hval : multiplicity 3 (sigma 7 / Nat.factorial 7) = 1 := by
    rw [multiplicity_sigma_div_factorial_eq_one_iff (by decide) Nat.prime_three hp_gt (by decide)]
    refine ⟨3, by decide, ?_, ?_⟩
    · have h2 : (2 : ℝ) < Real.sqrt (((7 : ℕ) : ℝ) + 1) :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      push_cast at h2 ⊢
      linarith
    · rw [natFloor_div_add_one]
  refine ⟨hval, ?_⟩
  rwa [← multiplicity_sigma_div_factorial_eq_one_iff_mem_primeFloorNearSet (by decide)
    Nat.prime_three hp_gt (by decide)]

/-- Benchmark at $(n, p) = (7, 5)$: $5$ satisfies $\sqrt{8} < 5 \le 8$, has valuation
$\vartheta_5(\sigma_7 / 7!) = 0$, and therefore does not belong to $\mathscr{A}'_7$. -/
theorem multiplicity_sigma_div_factorial_seven_five :
    multiplicity 5 (sigma 7 / Nat.factorial 7) = 0 ∧ 5 ∉ primeFloorNearSet 7 := by
  have hp_gt : Real.sqrt ((7 : ℕ) + 1) < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp5 : Nat.Prime 5 := by decide
  have hval : multiplicity 5 (sigma 7 / Nat.factorial 7) = 0 := by
    rw [multiplicity_sigma_div_factorial hp5]
    decide
  refine ⟨hval, ?_⟩
  rw [← multiplicity_sigma_div_factorial_eq_one_iff_mem_primeFloorNearSet (by decide)
    hp5 hp_gt (by decide)]
  omega

end Papers.arxiv_2207_07957

end
