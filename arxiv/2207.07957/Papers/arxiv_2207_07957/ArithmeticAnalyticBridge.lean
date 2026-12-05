module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelmalek Bedhouche and Bakir Farhi,
"On some products taken over the prime numbers", arXiv:2207.07957 (v1),
https://arxiv.org/abs/2207.07957v1. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2207_07957.Arithmetic

/-!
# Connection Between the Arithmetic and Analytic Studies of $\sigma_n / n!$

This file formalizes the arithmetic-to-analytic bridge for the integer quotient $\sigma_n / n!$,
splitting its prime factorization at $\sqrt{n + 1}$, bounding the contribution of primes
$p \le \sqrt{n + 1}$ via base-$p$ digit lengths and Chebyshev estimates, characterizing the product
over primes $\sqrt{n + 1} < p \le n + 1$ in terms of the prime-floor set $\mathscr{A}'_n$,
comparing $\mathscr{A}'_n$ with $\mathscr{A}_n$, and deriving both unconditional
$c^{\sqrt{n \log n}}$ upper bounds and conditional $c^{\sqrt{n}}$ two-sided bounds on
$\sigma_n / n!$.

## Main declarations

* `Papers.arxiv_2207_07957.sigma_div_factorial_eq_mul_prod`: factorization of $\sigma_n / n!$ for
  $n \ge 1$ into the product over primes $p \le \sqrt{n + 1}$ and the product over primes
  $\sqrt{n + 1} < p \le n + 1$.
* `Papers.arxiv_2207_07957.multiplicity_sigma_div_factorial_le_log_add_one`,
  `Papers.arxiv_2207_07957.pow_multiplicity_sigma_div_factorial_le`:
  base-$p$ digit-length upper bounds $\vartheta_p(\sigma_n / n!) \le \lfloor \log_p n \rfloor + 1$
  and $p^{\vartheta_p(\sigma_n / n!)} \le p n$ for $n \ge 1$.
* `Papers.arxiv_2207_07957.prod_small_primes_sigma_div_factorial_le`,
  `Papers.arxiv_2207_07957.exists_prod_small_primes_sigma_div_factorial_le_rpow`:
  combinatorial and exponential Chebyshev upper bounds on
  $\prod_{p \le \sqrt{n + 1}} p^{\vartheta_p(\sigma_n / n!)}$.
* `Papers.arxiv_2207_07957.prod_large_primes_sigma_div_factorial_eq`,
  `Papers.arxiv_2207_07957.prod_large_primes_sigma_div_factorial_dvd`,
  `Papers.arxiv_2207_07957.prod_large_primes_ne_prod_primeFloorNearSet_sq_sub_one`,
  `Papers.arxiv_2207_07957.prod_large_primes_sigma_div_factorial_ne_prod_primeFloorNearSet_three`:
  exact evaluation of $\prod_{\sqrt{n + 1} < p \le n + 1} p^{\vartheta_p(\sigma_n / n!)}$ as the
  product over $\{p \in \mathscr{A}'_n : \sqrt{n + 1} < p\}$, divisibility into
  $\prod_{p \in \mathscr{A}'_n} p$, and counterexamples at $n = q^2 - 1$ (in particular $n = 3$) to
  unfiltered equality.
* `Papers.arxiv_2207_07957.primeFloorSet_subset_primeFloorNearSet`,
  `Papers.arxiv_2207_07957.card_primeFloorNearSet_le`:
  inclusion $\mathscr{A}_n \subseteq \mathscr{A}'_n$ and cardinality bound
  $\mathrm{Card}\,\mathscr{A}'_n \le \mathrm{Card}\,\mathscr{A}_n + 1$.
* `Papers.arxiv_2207_07957.exists_prod_large_primes_le_rpow_sqrt_mul_log`,
  `Papers.arxiv_2207_07957.exists_sigma_div_factorial_le_rpow_sqrt_mul_log`:
  unconditional upper bounds of the form $c^{\sqrt{n \log n}}$ for $n \ge 2$ on the large-prime
  product and on $\sigma_n / n!$.
* `Papers.arxiv_2207_07957.exists_prod_large_primes_rpow_bounds_of_conjecture`,
  `Papers.arxiv_2207_07957.exists_sigma_div_factorial_rpow_bounds_of_conjecture`:
  conditional two-sided bounds of the form $c_2^{\sqrt{n}} \le \cdots \le c_4^{\sqrt{n}}$ under
  `Papers.arxiv_2207_07957.PrimeFloorCountConjecture`.

## Source correspondence

* `arXiv:2207.07957v1`, Section 5 (p. 17, `\eqref{eq22}`, `\eqref{eq23}`): prime-factorization split
  of $\sigma_n / n!$ at $\sqrt{n + 1}$, small-prime valuation and Chebyshev bounds, large-prime
  representation via $\mathscr{A}'_n$, and unconditional and conditional exponential bounds on
  $\sigma_n / n!$.

## Formalization Notes

* Section 5 (p. 17, unnumbered display between `\eqref{eq23}` and the concluding paragraph) writes
  $\prod_{\sqrt{n + 1} < p \le n + 1} p^{\vartheta_p(\sigma_n / n!)} =
  \prod_{p \in \mathscr{A}'_n} p$. Because $\mathscr{A}'_n$ ranges over positive integers
  $k < \sqrt{n + 1} + 1$, the boundary index $k = \lfloor \sqrt{n + 1} \rfloor$ can produce a prime
  $p = \lfloor n / k + 1 \rfloor \le \sqrt{n + 1}$ lying in $\mathscr{A}'_n$ but excluded from the
  left-hand product: for every prime $q$, setting $n = q^2 - 1$ and $k = q$ yields
  $q \in \mathscr{A}'_{q^2 - 1}$ with $q = \sqrt{n + 1}$ (for instance, at $n = 3$ the left-hand
  side is $1$ whereas $\mathscr{A}'_3 = \{2\}$ gives right-hand side $2$; see
  `prod_large_primes_ne_prod_primeFloorNearSet_sq_sub_one` and
  `prod_large_primes_sigma_div_factorial_ne_prod_primeFloorNearSet_three`). Filtering
  $\mathscr{A}'_n$ to primes $p > \sqrt{n + 1}$ restores equality for all $n \ge 1$
  (`prod_large_primes_sigma_div_factorial_eq`), while the unfiltered product remains a multiple of
  the left-hand side (`prod_large_primes_sigma_div_factorial_dvd`), leaving all downstream upper and
  lower asymptotic estimates unaffected.
-/

public section

namespace Papers.arxiv_2207_07957

/-! ### Private Helpers -/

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

private lemma sigma_div_factorial_eq_prod_primesLE {n : ℕ} (hn : 1 ≤ n) :
    sigma n / n.factorial =
      ∏ p ∈ Nat.primesLE (n + 1), p ^ multiplicity p (sigma n / n.factorial) := by
  have hdiv_pos : 0 < sigma n / n.factorial :=
    Nat.div_pos (Nat.le_of_dvd (sigma_pos n) (factorial_dvd_sigma n)) (Nat.factorial_pos n)
  have hrhs_pos :
      0 < ∏ p ∈ Nat.primesLE (n + 1), p ^ multiplicity p (sigma n / n.factorial) :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  rw [Nat.eq_iff_prime_multiplicity_eq _ _ hdiv_pos.ne' hrhs_pos.ne']
  intro p hp
  rw [multiplicity_prod_prime_pow (fun _ ↦ Nat.prime_of_mem_primesLE) hp]
  split_ifs with hmem
  · rfl
  · rw [Nat.mem_primesLE] at hmem
    have hgt : n + 1 < p := lt_of_not_ge fun hle ↦ hmem ⟨hle, hp⟩
    rw [multiplicity_sigma_div_factorial hp, Nat.digits_of_lt p n (by omega) (by omega),
      List.sum_singleton]
    exact Nat.div_eq_zero_iff.mpr (Or.inr (by omega))

private lemma list_sum_le_length_mul {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) :
    l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, add_mul, one_mul, add_comm (l.length * B) B]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma filter_primesLE_le_sqrt_eq (n : ℕ) :
    (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)) =
      Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊ := by
  ext p
  simp only [Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_, hp⟩, hle⟩
    exact ⟨(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hle, hp⟩
  · rintro ⟨hle, hp⟩
    have hle_real : (p : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hle
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩
    exact ⟨⟨Nat.cast_le.mp (hle_real.trans hsqrt_le), hp⟩, hle_real⟩

/-! ### Prime-Factorization Split of $\sigma_n / n!$ at $\sqrt{n + 1}$ -/

/-- For every positive integer $n$, the integer quotient $\sigma_n / n!$ splits as the product of
$p^{\vartheta_p(\sigma_n / n!)}$ over primes $p \le \sqrt{n + 1}$ multiplied by the product of
$p^{\vartheta_p(\sigma_n / n!)}$ over primes $\sqrt{n + 1} < p \le n + 1$. -/
theorem sigma_div_factorial_eq_mul_prod {n : ℕ} (hn : 1 ≤ n) :
    sigma n / n.factorial =
      (∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)),
        p ^ multiplicity p (sigma n / n.factorial)) *
      (∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
        p ^ multiplicity p (sigma n / n.factorial)) := by
  classical
  conv_lhs => rw [sigma_div_factorial_eq_prod_primesLE hn]
  have hfilter :
      (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)) =
        (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ Real.sqrt (n + 1)) :=
    Finset.filter_congr fun _ _ ↦ not_le.symm
  rw [hfilter, Finset.prod_filter_mul_prod_filter_not]

/-! ### Small-Prime Valuation and Chebyshev Bounds -/

/-- For every positive integer $n$ and prime $p$, the $p$-adic valuation of $\sigma_n / n!$ is at
most $\lfloor \log_p n \rfloor + 1$, the number of base-$p$ digits of $n$. -/
theorem multiplicity_sigma_div_factorial_le_log_add_one {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    multiplicity p (sigma n / n.factorial) ≤ Nat.log p n + 1 := by
  rw [multiplicity_sigma_div_factorial hp]
  have hn0 : n ≠ 0 := by omega
  have hsum : (p.digits n).sum ≤ (Nat.log p n + 1) * (p - 1) := by
    rw [← Nat.length_digits p n hp.one_lt hn0]
    exact list_sum_le_length_mul fun d hd ↦ Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hd)
  calc
    (p.digits n).sum / (p - 1) ≤ ((Nat.log p n + 1) * (p - 1)) / (p - 1) :=
      Nat.div_le_div_right hsum
    _ = Nat.log p n + 1 := Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)

/-- For every positive integer $n$ and prime $p$, the prime-power factor
$p^{\vartheta_p(\sigma_n / n!)}$ is bounded above by $p n$. -/
theorem pow_multiplicity_sigma_div_factorial_le {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    p ^ multiplicity p (sigma n / n.factorial) ≤ p * n := by
  calc
    p ^ multiplicity p (sigma n / n.factorial) ≤ p ^ (Nat.log p n + 1) :=
      Nat.pow_le_pow_right hp.pos (multiplicity_sigma_div_factorial_le_log_add_one hn hp)
    _ = p * p ^ Nat.log p n := pow_succ' p (Nat.log p n)
    _ ≤ p * n := Nat.mul_le_mul_left p (Nat.pow_log_le_self p (by omega))

/-- For every positive integer $n$, the product of $p^{\vartheta_p(\sigma_n / n!)}$ over primes
$p \le \sqrt{n + 1}$ is at most
$\left(\prod_{p \le \sqrt{n + 1}} p\right) \cdot n^{\pi(\sqrt{n + 1})}$. -/
theorem prod_small_primes_sigma_div_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)),
        p ^ multiplicity p (sigma n / n.factorial) ≤
      (∏ p ∈ Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊, p) *
        n ^ Nat.primeCounting ⌊Real.sqrt (n + 1)⌋₊ := by
  rw [filter_primesLE_le_sqrt_eq]
  calc
    ∏ p ∈ Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊, p ^ multiplicity p (sigma n / n.factorial)
      ≤ ∏ p ∈ Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊, (p * n) :=
        Finset.prod_le_prod fun p hp ↦
          pow_multiplicity_sigma_div_factorial_le hn (Nat.prime_of_mem_primesLE hp)
    _ = (∏ p ∈ Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊, p) *
          n ^ (Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊).card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = (∏ p ∈ Nat.primesLE ⌊Real.sqrt (n + 1)⌋₊, p) *
          n ^ Nat.primeCounting ⌊Real.sqrt (n + 1)⌋₊ := by
        rw [Nat.primesLE_card_eq_primeCounting]

/-- There exists an absolute constant $c_1 > 1$ such that for every positive integer $n$,
$\prod_{p \le \sqrt{n + 1}} p^{\vartheta_p(\sigma_n / n!)} \le c_1^{\sqrt{n}}$. -/
theorem exists_prod_small_primes_sigma_div_factorial_le_rpow :
    ∃ c₁ : ℝ, 1 < c₁ ∧
      ∀ n : ℕ, 1 ≤ n →
        ((∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)),
          p ^ multiplicity p (sigma n / n.factorial) : ℕ) : ℝ) ≤ c₁ ^ Real.sqrt n := by
  let B : ℝ := 10 * Real.log 4 + 8
  have hB_pos : 0 < B := by positivity
  refine ⟨Real.exp B, Real.one_lt_exp_iff.mpr hB_pos, fun n hn ↦ ?_⟩
  set P : ℕ :=
    ∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)),
      p ^ multiplicity p (sigma n / n.factorial)
  set m : ℕ := ⌊Real.sqrt ((n : ℝ) + 1)⌋₊
  set Q : ℕ := (∏ p ∈ Nat.primesLE m, p) * n ^ Nat.primeCounting m
  have hP_pos : 0 < P :=
    Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_filter p hp)).pos _
  have hprod_pos : 0 < ∏ p ∈ Nat.primesLE m, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos
  have hpow_pos : 0 < n ^ Nat.primeCounting m := pow_pos (by omega) _
  have hPQ : P ≤ Q := prod_small_primes_sigma_div_factorial_le hn
  have hlog_PQ : Real.log (P : ℝ) ≤
      Real.log ((∏ p ∈ Nat.primesLE m, p : ℕ) : ℝ) + (Nat.primeCounting m : ℝ) * Real.log n := by
    calc
      Real.log (P : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hP_pos) (Nat.cast_le.mpr hPQ)
      _ = Real.log (((∏ p ∈ Nat.primesLE m, p : ℕ) : ℝ) * ((n ^ Nat.primeCounting m : ℕ) : ℝ)) := by
        simp [Q]
      _ = Real.log ((∏ p ∈ Nat.primesLE m, p : ℕ) : ℝ) +
            Real.log ((n ^ Nat.primeCounting m : ℕ) : ℝ) :=
        Real.log_mul (Nat.cast_ne_zero.mpr hprod_pos.ne') (Nat.cast_ne_zero.mpr hpow_pos.ne')
      _ = Real.log ((∏ p ∈ Nat.primesLE m, p : ℕ) : ℝ) +
            (Nat.primeCounting m : ℝ) * Real.log n := by
        rw [Nat.cast_pow, Real.log_pow]
  set x : ℝ := Real.sqrt ((n : ℝ) + 1)
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hterm1 : Real.log ((∏ p ∈ Nat.primesLE m, p : ℕ) : ℝ) ≤ Real.log 4 * x := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero),
      ← Chebyshev.theta_eq_sum_primesLE_log, ← Chebyshev.theta_eq_theta_coe_floor]
    exact Chebyshev.theta_le_log4_mul_x hx_nonneg
  have hterm2 : (Nat.primeCounting m : ℝ) * Real.log n ≤ (4 * Real.log 4 + 4) * x := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.cast_one, Real.log_one, mul_zero]
      positivity
    · have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have hx_gt1 : 1 < x := (Real.lt_sqrt zero_le_one).mpr (by linarith)
      set u : ℝ := Real.sqrt x
      have hu_gt1 : 1 < u := (Real.lt_sqrt zero_le_one).mpr (by linarith)
      have hu_pos : 0 < u := by linarith
      have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
      have hlogn_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
      have hu2 : u ^ 2 = x := Real.sq_sqrt hx_nonneg
      have hx2 : x ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hu4 : u ^ 4 = (n : ℝ) + 1 := by nlinarith
      have hlogn_le : Real.log n ≤ 4 * Real.log u := by
        calc
          Real.log n ≤ Real.log ((n : ℝ) + 1) :=
            Real.log_le_log (by positivity) (by linarith)
          _ = Real.log (u ^ 4) := by rw [hu4]
          _ = 4 * Real.log u := by rw [Real.log_pow]; norm_num
      have hlogu_le : Real.log u ≤ u :=
        (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      have hpi := Chebyshev.pi_le_log4_mul_div hx_gt1
      calc
        (Nat.primeCounting m : ℝ) * Real.log n
          ≤ (Real.log 4 * x / Real.log u + u) * Real.log n :=
            mul_le_mul_of_nonneg_right hpi hlogn_nonneg
        _ ≤ (Real.log 4 * x / Real.log u + u) * (4 * Real.log u) := by
            refine mul_le_mul_of_nonneg_left hlogn_le ?_
            positivity
        _ = 4 * Real.log 4 * x + 4 * u * Real.log u := by
            have hne : Real.log u ≠ 0 := hlogu_pos.ne'
            field_simp [hne]
        _ ≤ 4 * Real.log 4 * x + 4 * u * u := by nlinarith
        _ = (4 * Real.log 4 + 4) * x := by nlinarith [hu2]
  have hx_le : x ≤ 2 * Real.sqrt n := by
    have hn1_real : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq : (2 * Real.sqrt n) ^ 2 = 4 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      ring
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by linarith⟩
  have hlog_bound : Real.log (P : ℝ) ≤ B * Real.sqrt n := by
    have hc_nonneg : 0 ≤ 5 * Real.log 4 + 4 := by positivity
    calc
      Real.log (P : ℝ) ≤ Real.log 4 * x + (4 * Real.log 4 + 4) * x :=
        hlog_PQ.trans (add_le_add hterm1 hterm2)
      _ = (5 * Real.log 4 + 4) * x := by ring
      _ ≤ (5 * Real.log 4 + 4) * (2 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hx_le hc_nonneg
      _ = B * Real.sqrt n := by ring
  rw [← Real.exp_mul, ← Real.exp_log (Nat.cast_pos.mpr hP_pos)]
  exact Real.exp_le_exp.mpr hlog_bound

/-! ### Large-Prime Factor Identity and Boundary-Prime Discrepancy -/

/-- For every positive integer $n$, the product of $p^{\vartheta_p(\sigma_n / n!)}$ over primes
$\sqrt{n + 1} < p \le n + 1$ equals the product of $p$ over the primes in $\mathscr{A}'_n$
satisfying $\sqrt{n + 1} < p$. -/
theorem prod_large_primes_sigma_div_factorial_eq {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
        p ^ multiplicity p (sigma n / n.factorial) =
      ∏ p ∈ (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)), p := by
  let L := (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ))
  let R := (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ))
  have hsub : R ⊆ L := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hp_near, hp_gt⟩ := hp
    rw [mem_primeFloorNearSet] at hp_near
    obtain ⟨⟨k, hk1, -, hp_eq⟩, hp_prime⟩ := hp_near
    rw [natFloor_div_add_one] at hp_eq
    have hp_le : p ≤ n + 1 := by
      rw [← hp_eq]
      exact Nat.add_le_add_right (Nat.div_le_self n k) 1
    exact ⟨Nat.mem_primesLE.mpr ⟨hp_le, hp_prime⟩, hp_gt⟩
  symm
  calc
    ∏ p ∈ R, p = ∏ p ∈ R, p ^ multiplicity p (sigma n / n.factorial) := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpL := hsub hp
      rw [Finset.mem_filter] at hp hpL
      have hp_le : p ≤ n + 1 := (Nat.mem_primesLE.mp hpL.1).1
      have hp_prime : p.Prime := (Nat.mem_primesLE.mp hpL.1).2
      have hval : multiplicity p (sigma n / n.factorial) = 1 :=
        (multiplicity_sigma_div_factorial_eq_one_iff_mem_primeFloorNearSet hn hp_prime hp.2
          hp_le).mpr hp.1
      rw [hval, pow_one]
    _ = ∏ p ∈ L, p ^ multiplicity p (sigma n / n.factorial) := by
      refine Finset.prod_subset hsub fun p hpL hpR ↦ ?_
      rw [Finset.mem_filter] at hpL hpR
      have hp_le : p ≤ n + 1 := (Nat.mem_primesLE.mp hpL.1).1
      have hp_prime : p.Prime := (Nat.mem_primesLE.mp hpL.1).2
      have hnot_near : p ∉ primeFloorNearSet n := fun hmem ↦ hpR ⟨hmem, hpL.2⟩
      have hne1 : multiplicity p (sigma n / n.factorial) ≠ 1 := by
        rw [ne_eq, multiplicity_sigma_div_factorial_eq_one_iff_mem_primeFloorNearSet hn hp_prime
          hpL.2 hp_le]
        exact hnot_near
      rcases multiplicity_sigma_div_factorial_eq_zero_or_one hn hp_prime hpL.2 hp_le with h0 | h1
      · rw [h0, pow_zero]
      · exact absurd h1 hne1

/-- For every positive integer $n$, the product of $p^{\vartheta_p(\sigma_n / n!)}$ over primes
$\sqrt{n + 1} < p \le n + 1$ divides the unfiltered product $\prod_{p \in \mathscr{A}'_n} p$. -/
theorem prod_large_primes_sigma_div_factorial_dvd {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
      p ^ multiplicity p (sigma n / n.factorial)) ∣
      ∏ p ∈ primeFloorNearSet n, p := by
  classical
  rw [prod_large_primes_sigma_div_factorial_eq hn,
    ← Finset.prod_filter_mul_prod_filter_not (primeFloorNearSet n)
      (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)) (fun p ↦ p)]
  exact dvd_mul_right _ _

/-- For every prime $q$, at $n = q^2 - 1$ the boundary prime $q = \sqrt{n + 1}$ belongs to
$\mathscr{A}'_{q^2 - 1}$, so the product of $p^{\vartheta_p(\sigma_n / n!)}$ over primes
$\sqrt{n + 1} < p \le n + 1$ is strictly smaller than (and in particular unequal to)
$\prod_{p \in \mathscr{A}'_{q^2 - 1}} p$. -/
theorem prod_large_primes_ne_prod_primeFloorNearSet_sq_sub_one {q : ℕ} (hq : q.Prime) :
    (∏ p ∈ (Nat.primesLE (q ^ 2 - 1 + 1)).filter
        (fun p : ℕ ↦ Real.sqrt ((q ^ 2 - 1 : ℕ) + 1) < (p : ℝ)),
      p ^ multiplicity p (sigma (q ^ 2 - 1) / (q ^ 2 - 1).factorial)) ≠
      ∏ p ∈ primeFloorNearSet (q ^ 2 - 1), p := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq_sq : 4 ≤ q ^ 2 := by nlinarith
  have hn1 : 1 ≤ q ^ 2 - 1 := by omega
  have hsqrt_eq : Real.sqrt (((q ^ 2 - 1 : ℕ) : ℝ) + 1) = (q : ℝ) := by
    have hcast : ((q ^ 2 - 1 : ℕ) : ℝ) + 1 = (q : ℝ) ^ 2 := by
      have hadd : (q ^ 2 - 1) + 1 = q ^ 2 := by omega
      exact_mod_cast hadd
    rw [hcast, Real.sqrt_sq (Nat.cast_nonneg q)]
  have hq_mem : q ∈ primeFloorNearSet (q ^ 2 - 1) := by
    rw [mem_primeFloorNearSet]
    refine ⟨⟨q, hq.one_le, ?_, ?_⟩, hq⟩
    · rw [hsqrt_eq]
      linarith
    · rw [natFloor_div_add_one]
      have hdecomp : q * (q - 1) + (q - 1) = q ^ 2 - 1 := by
        have hq1 : 1 ≤ q := hq.one_le
        have hq_sq1 : 1 ≤ q ^ 2 := by omega
        zify [hq1, hq_sq1]
        ring
      have hdiv : (q ^ 2 - 1) / q = q - 1 := by
        rw [← hdecomp, Nat.mul_add_div hq.pos,
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]
      omega
  intro heq
  rw [prod_large_primes_sigma_div_factorial_eq hn1] at heq
  let R := (primeFloorNearSet (q ^ 2 - 1)).filter
    (fun p : ℕ ↦ Real.sqrt (((q ^ 2 - 1 : ℕ) : ℝ) + 1) < (p : ℝ))
  have hmul_eq :
      multiplicity q (∏ p ∈ R, p ^ 1) =
        multiplicity q (∏ p ∈ primeFloorNearSet (q ^ 2 - 1), p ^ 1) := by
    simpa [pow_one, R] using congrArg (multiplicity q) heq
  rw [multiplicity_prod_prime_pow
      (fun p hp ↦ (mem_primeFloorNearSet.mp (Finset.mem_of_mem_filter p hp)).2) hq,
    multiplicity_prod_prime_pow (fun p hp ↦ (mem_primeFloorNearSet.mp hp).2) hq] at hmul_eq
  simp [hq_mem, hsqrt_eq] at hmul_eq

/-- Explicit counterexample at $n = 3$ ($q = 2$): the product of $p^{\vartheta_p(\sigma_3 / 3!)}$
over primes $\sqrt{4} < p \le 4$ does not equal $\prod_{p \in \mathscr{A}'_3} p$. -/
theorem prod_large_primes_sigma_div_factorial_ne_prod_primeFloorNearSet_three :
    (∏ p ∈ (Nat.primesLE (3 + 1)).filter (fun p : ℕ ↦ Real.sqrt (3 + 1) < (p : ℝ)),
      p ^ multiplicity p (sigma 3 / (3 : ℕ).factorial)) ≠
      ∏ p ∈ primeFloorNearSet 3, p := by
  simpa using prod_large_primes_ne_prod_primeFloorNearSet_sq_sub_one Nat.prime_two

/-! ### Comparison Between $\mathscr{A}_n$ and $\mathscr{A}'_n$ -/

private lemma primeFloorSet_subset_filter_primeFloorNearSet (n : ℕ) :
    primeFloorSet n ⊆
      (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)) := by
  intro p hp
  rw [mem_primeFloorSet] at hp
  obtain ⟨⟨k, hk1, hk_le, hp_eq⟩, hp_prime⟩ := hp
  have hk_lt_near : (k : ℝ) < Real.sqrt ((n : ℝ) + 1) + 1 := by
    have hle : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  rw [Finset.mem_filter, mem_primeFloorNearSet]
  refine ⟨⟨⟨k, hk1, hk_lt_near, hp_eq⟩, hp_prime⟩, ?_⟩
  rw [natFloor_div_add_one] at hp_eq
  have hkk_real : (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    calc
      (k : ℝ) ^ 2 ≤ Real.sqrt n ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2
      _ = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hkk : k * k ≤ n := by
    have : k ^ 2 ≤ n := by exact_mod_cast hkk_real
    simpa [sq] using this
  have hk_pos : 0 < k := by omega
  have hkq : k ≤ n / k := (Nat.le_div_iff_mul_le hk_pos).mpr hkk
  have hmod : n % k < k := Nat.mod_lt n hk_pos
  have hdecomp : k * (n / k) + n % k = n := Nat.div_add_mod n k
  have hsq_gt : n + 1 < p ^ 2 := by
    rw [← hp_eq]
    generalize n / k = q at hkq hdecomp ⊢
    nlinarith
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  refine (Real.sqrt_lt' hp_pos).mpr ?_
  exact_mod_cast hsq_gt

/-- For every natural number $n$, $\mathscr{A}_n \subseteq \mathscr{A}'_n$. -/
theorem primeFloorSet_subset_primeFloorNearSet (n : ℕ) :
    primeFloorSet n ⊆ primeFloorNearSet n :=
  (primeFloorSet_subset_filter_primeFloorNearSet n).trans (Finset.filter_subset _ _)

/-- For every natural number $n$,
$\mathrm{Card}\,\mathscr{A}'_n \le \mathrm{Card}\,\mathscr{A}_n + 1$. -/
theorem card_primeFloorNearSet_le (n : ℕ) :
    (primeFloorNearSet n).card ≤ (primeFloorSet n).card + 1 := by
  classical
  let s : ℕ := ⌊Real.sqrt n⌋₊
  have hsub : primeFloorNearSet n ⊆ insert (n / (s + 1) + 1) (primeFloorSet n) := by
    intro p hp
    rw [mem_primeFloorNearSet] at hp
    obtain ⟨⟨k, hk1, hk_lt, hp_eq⟩, hp_prime⟩ := hp
    by_cases hk_le : (k : ℝ) ≤ Real.sqrt n
    · exact Finset.mem_insert_of_mem (mem_primeFloorSet.mpr ⟨⟨k, hk1, hk_le, hp_eq⟩, hp_prime⟩)
    · have hk_gt : Real.sqrt n < (k : ℝ) := lt_of_not_ge hk_le
      have hs_le : (s : ℝ) ≤ Real.sqrt n := Nat.floor_le (Real.sqrt_nonneg n)
      have hs_lt_k : s < k := Nat.cast_lt.mp (hs_le.trans_lt hk_gt)
      have hsqrt_lt_succ : Real.sqrt n < ((s + 1 : ℕ) : ℝ) := by
        simpa [s] using Nat.lt_floor_add_one (Real.sqrt n)
      have hn_lt_sq : n < (s + 1) ^ 2 := by
        have hreal : (n : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 2 :=
          (Real.sqrt_lt' (by positivity)).mp hsqrt_lt_succ
        exact_mod_cast hreal
      have hn1_le_sq : n + 1 ≤ (s + 1) ^ 2 := by omega
      have hsqrt_n1_le : Real.sqrt ((n : ℝ) + 1) ≤ ((s + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        exact_mod_cast hn1_le_sq
      have hk_lt_s2 : (k : ℝ) < ((s + 2 : ℕ) : ℝ) := by
        push_cast at hsqrt_n1_le ⊢
        linarith
      have hk_eq : k = s + 1 := by
        have : k < s + 2 := Nat.cast_lt.mp hk_lt_s2
        omega
      rw [natFloor_div_add_one, hk_eq] at hp_eq
      exact Finset.mem_insert.mpr (Or.inl hp_eq.symm)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-! ### Unconditional and Conditional Exponential Bounds on $\sigma_n / n!$ -/

private lemma primeCounting_sqrt_mul_log_le {n : ℕ} (hn : 2 ≤ n) :
    (Nat.primeCounting ⌊Real.sqrt n * (Real.sqrt (Real.log n) + 1) + 1⌋₊ : ℝ) * Real.log n ≤
      (8 * Real.log 4 * (1 + (Real.sqrt (Real.log 2))⁻¹) + 7) *
        Real.sqrt ((n : ℝ) * Real.log n) := by
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2_real
  have hlogn_pos : 0 < Real.log n := hlog2_pos.trans_le hlogn_ge
  set t : ℝ := Real.sqrt (Real.log n) + 1
  have ht_gt1 : 1 < t := by
    have : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlogn_pos
    linarith
  set x : ℝ := Real.sqrt n * t + 1
  have hsqrt_n_gt1 : 1 < Real.sqrt n := (Real.lt_sqrt zero_le_one).mpr (by linarith)
  have hx_gt_sqrtn : Real.sqrt n < x := by nlinarith
  have hx_gt1 : 1 < x := hsqrt_n_gt1.trans hx_gt_sqrtn
  have hx_pos : 0 < x := by linarith
  have hlog_sqrtx_ge : (1 / 4 : ℝ) * Real.log n ≤ Real.log (Real.sqrt x) := by
    set w : ℝ := Real.sqrt (Real.sqrt n)
    have hw_pos : 0 < w := by positivity
    have hw4 : w ^ 4 = n := by
      have hw2 : w ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg n)
      have hw4' : (w ^ 2) ^ 2 = n := by rw [hw2]; exact Real.sq_sqrt hn_pos.le
      nlinarith
    have hlogw : Real.log n = 4 * Real.log w := by rw [← hw4, Real.log_pow]; norm_num
    have hw_lt : w < Real.sqrt x := Real.sqrt_lt_sqrt (Real.sqrt_nonneg n) hx_gt_sqrtn
    have hle : Real.log w ≤ Real.log (Real.sqrt x) := Real.log_le_log hw_pos hw_lt.le
    linarith
  have ht_le : t ≤ (1 + (Real.sqrt (Real.log 2))⁻¹) * Real.sqrt (Real.log n) := by
    have hsqrt_le : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log n) := Real.sqrt_le_sqrt hlogn_ge
    have hsqrt2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
    have hone_le : 1 ≤ (Real.sqrt (Real.log 2))⁻¹ * Real.sqrt (Real.log n) := by
      rw [inv_mul_eq_div, one_le_div hsqrt2_pos]
      exact hsqrt_le
    linarith
  have hx_le : x ≤ 2 * (1 + (Real.sqrt (Real.log 2))⁻¹) * Real.sqrt ((n : ℝ) * Real.log n) := by
    have hprod_gt1 : 1 < Real.sqrt n * t := by nlinarith
    calc
      x ≤ 2 * (Real.sqrt n * t) := by linarith
      _ ≤ 2 * (Real.sqrt n * ((1 + (Real.sqrt (Real.log 2))⁻¹) * Real.sqrt (Real.log n))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ht_le (Real.sqrt_nonneg n)) (by norm_num)
      _ = 2 * (1 + (Real.sqrt (Real.log 2))⁻¹) * (Real.sqrt n * Real.sqrt (Real.log n)) := by ring
      _ = 2 * (1 + (Real.sqrt (Real.log 2))⁻¹) * Real.sqrt ((n : ℝ) * Real.log n) := by
        rw [Real.sqrt_mul hn_pos.le]
  have hsqrtx_mul_log : Real.sqrt x * Real.log n ≤ 7 * Real.sqrt ((n : ℝ) * Real.log n) := by
    set v : ℝ := Real.sqrt (Real.sqrt (Real.sqrt n))
    have hv_ge1 : 1 ≤ v :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith)))
    have hv_pos : 0 < v := by positivity
    have hv2 : v ^ 2 = Real.sqrt (Real.sqrt n) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hv4 : v ^ 4 = Real.sqrt n := by
      have : (v ^ 2) ^ 2 = Real.sqrt n := by rw [hv2]; exact Real.sq_sqrt (Real.sqrt_nonneg _)
      nlinarith
    have hv8 : v ^ 8 = n := by
      have : (v ^ 4) ^ 2 = n := by rw [hv4]; exact Real.sq_sqrt hn_pos.le
      nlinarith
    have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hv_pos).trans (by linarith)
    have hlogn_v : Real.log n ≤ 8 * v := by
      calc
        Real.log n = Real.log (v ^ 8) := by rw [hv8]
        _ = 8 * Real.log v := by rw [Real.log_pow]; norm_num
        _ ≤ 8 * v := by linarith
    have hsqrt_logn_v : Real.sqrt (Real.log n) ≤ 3 * v := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    have hx_v : x ≤ 5 * v ^ 5 := by
      have hv5_ge1 : 1 ≤ v ^ 5 := one_le_pow₀ hv_ge1
      have ht_v : t ≤ 4 * v := by linarith
      calc
        x = v ^ 4 * t + 1 := by rw [hv4]
        _ ≤ v ^ 4 * (4 * v) + v ^ 5 := by nlinarith [pow_nonneg hv_pos.le 4]
        _ = 5 * v ^ 5 := by ring
    have hv6_le_v8 : v ^ 6 ≤ v ^ 8 := pow_le_pow_right₀ hv_ge1 (by omega)
    have hxmullog : x * Real.log n ≤ 40 * n := by
      calc
        x * Real.log n ≤ (5 * v ^ 5) * (8 * v) :=
          mul_le_mul hx_v hlogn_v hlogn_pos.le (by positivity)
        _ = 40 * v ^ 6 := by ring
        _ ≤ 40 * v ^ 8 := by linarith
        _ = 40 * n := by rw [hv8]
    have hsq_le : (Real.sqrt x * Real.log n) ^ 2 ≤ (7 * Real.sqrt ((n : ℝ) * Real.log n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx_pos.le, mul_pow, Real.sq_sqrt (by positivity)]
      calc
        x * Real.log n ^ 2 = (x * Real.log n) * Real.log n := by ring
        _ ≤ (40 * n) * Real.log n := mul_le_mul_of_nonneg_right hxmullog hlogn_pos.le
        _ ≤ 7 ^ 2 * ((n : ℝ) * Real.log n) := by nlinarith [mul_pos hn_pos hlogn_pos]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith)
  have hpi := Chebyshev.pi_le_log4_mul_div hx_gt1
  have hdiv_le :
      (Real.log 4 * x / Real.log (Real.sqrt x)) * Real.log n ≤ 4 * Real.log 4 * x := by
    calc
      (Real.log 4 * x / Real.log (Real.sqrt x)) * Real.log n
        ≤ (Real.log 4 * x / ((1 / 4 : ℝ) * Real.log n)) * Real.log n :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_sqrtx_ge)
            hlogn_pos.le
      _ = 4 * Real.log 4 * x := by
        field_simp [hlogn_pos.ne']
  have h4log4_nonneg : 0 ≤ 4 * Real.log 4 := by positivity
  calc
    (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log n
      ≤ (Real.log 4 * x / Real.log (Real.sqrt x) + Real.sqrt x) * Real.log n :=
        mul_le_mul_of_nonneg_right hpi hlogn_pos.le
    _ = (Real.log 4 * x / Real.log (Real.sqrt x)) * Real.log n + Real.sqrt x * Real.log n := by
      ring
    _ ≤ 4 * Real.log 4 * x + 7 * Real.sqrt ((n : ℝ) * Real.log n) :=
      add_le_add hdiv_le hsqrtx_mul_log
    _ ≤ 4 * Real.log 4 *
          (2 * (1 + (Real.sqrt (Real.log 2))⁻¹) * Real.sqrt ((n : ℝ) * Real.log n)) +
          7 * Real.sqrt ((n : ℝ) * Real.log n) :=
      add_le_add (mul_le_mul_of_nonneg_left hx_le h4log4_nonneg) le_rfl
    _ = (8 * Real.log 4 * (1 + (Real.sqrt (Real.log 2))⁻¹) + 7) *
          Real.sqrt ((n : ℝ) * Real.log n) := by ring

private lemma card_primeFloorSet_mul_log_le {n : ℕ} (hn : 2 ≤ n) :
    ((primeFloorSet n).card : ℝ) * Real.log n ≤
      (24 * Real.log 4 * (1 + (Real.sqrt (Real.log 2))⁻¹) + 8) *
        Real.sqrt ((n : ℝ) * Real.log n) := by
  classical
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  set t : ℝ := Real.sqrt (Real.log n) + 1
  have ht_pos : 0 < t := by positivity
  set x : ℝ := Real.sqrt n * t + 1
  let S_small := (primeFloorSet n).filter (fun p : ℕ ↦ (p : ℝ) ≤ x)
  let S_big := (primeFloorSet n).filter (fun p : ℕ ↦ ¬(p : ℝ) ≤ x)
  have hcard_split : (primeFloorSet n).card = S_small.card + S_big.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hsmall_sub : S_small ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (by positivity)).mpr hp.2, (mem_primeFloorSet.mp hp.1).2⟩
  have hsmall_card : (S_small.card : ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card hsmall_sub
  have hbig_sub :
      S_big ⊆ (Finset.Icc 1 ⌊Real.sqrt n / t⌋₊).image (fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊) := by
    intro p hp
    rw [Finset.mem_filter, not_le] at hp
    obtain ⟨hp_mem, hp_gt⟩ := hp
    obtain ⟨⟨k, hk1, -, hp_eq⟩, -⟩ := mem_primeFloorSet.mp hp_mem
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, ?_⟩, hp_eq⟩
    rw [Nat.le_floor_iff (by positivity)]
    have hp_le_div : (p : ℝ) ≤ (n : ℝ) / k + 1 := by
      rw [← hp_eq]
      exact Nat.floor_le (by positivity)
    have hlt_div : Real.sqrt n * t < (n : ℝ) / k := by linarith
    have hk_pos_real : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hmul : Real.sqrt n * t * (k : ℝ) < n := (lt_div_iff₀ hk_pos_real).mp hlt_div
    have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
    rw [le_div_iff₀ ht_pos]
    have hk_lt : (k : ℝ) * t < Real.sqrt n := by
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      nlinarith
    exact hk_lt.le
  have hbig_card : (S_big.card : ℝ) ≤ Real.sqrt n / Real.sqrt (Real.log n) := by
    have h1 : S_big.card ≤ ⌊Real.sqrt n / t⌋₊ := by
      calc
        S_big.card ≤ ((Finset.Icc 1 ⌊Real.sqrt n / t⌋₊).image
            (fun k : ℕ ↦ ⌊(n : ℝ) / k + 1⌋₊)).card := Finset.card_le_card hbig_sub
        _ ≤ (Finset.Icc 1 ⌊Real.sqrt n / t⌋₊).card := Finset.card_image_le
        _ = ⌊Real.sqrt n / t⌋₊ := by simp
    have h2 : (⌊Real.sqrt n / t⌋₊ : ℝ) ≤ Real.sqrt n / t := Nat.floor_le (by positivity)
    have h3 : Real.sqrt n / t ≤ Real.sqrt n / Real.sqrt (Real.log n) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg n) (Real.sqrt_pos.mpr hlogn_pos) (by linarith)
    exact (Nat.cast_le.mpr h1).trans (h2.trans h3)
  have hbig_mul :
      (S_big.card : ℝ) * Real.log n ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    calc
      (S_big.card : ℝ) * Real.log n ≤ (Real.sqrt n / Real.sqrt (Real.log n)) * Real.log n :=
        mul_le_mul_of_nonneg_right hbig_card hlogn_pos.le
      _ = Real.sqrt n * Real.sqrt (Real.log n) := by
        have hsqrt_log_ne : Real.sqrt (Real.log n) ≠ 0 := (Real.sqrt_pos.mpr hlogn_pos).ne'
        have hsq : Real.sqrt (Real.log n) * Real.sqrt (Real.log n) = Real.log n :=
          Real.mul_self_sqrt hlogn_pos.le
        field_simp [hsqrt_log_ne]
        linarith
      _ = Real.sqrt ((n : ℝ) * Real.log n) := (Real.sqrt_mul hn_pos.le _).symm
  have hsmall_mul :
      (S_small.card : ℝ) * Real.log n ≤
        (8 * Real.log 4 * (1 + (Real.sqrt (Real.log 2))⁻¹) + 7) *
          Real.sqrt ((n : ℝ) * Real.log n) :=
    (mul_le_mul_of_nonneg_right hsmall_card hlogn_pos.le).trans (primeCounting_sqrt_mul_log_le hn)
  have hpos_coeff :
      0 ≤ 16 * Real.log 4 * (1 + (Real.sqrt (Real.log 2))⁻¹) *
        Real.sqrt ((n : ℝ) * Real.log n) := by positivity
  rw [hcard_split, Nat.cast_add, add_mul]
  linarith

private lemma log_prod_filter_primeFloorNearSet_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((∏ p ∈ (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
      p : ℕ) : ℝ) ≤ (((primeFloorSet n).card : ℝ) + 1) * (2 * Real.log n) := by
  let R := (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ))
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog_n1_le : Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
    calc
      Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hcard_R : (R.card : ℝ) ≤ (primeFloorSet n).card + 1 := by
    have h1 : R.card ≤ (primeFloorSet n).card + 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_primeFloorNearSet_le n)
    exact_mod_cast h1
  rw [Nat.cast_prod, Real.log_prod fun p hp ↦
    Nat.cast_ne_zero.mpr (mem_primeFloorNearSet.mp (Finset.mem_of_mem_filter p hp)).2.ne_zero]
  calc
    ∑ p ∈ R, Real.log (p : ℝ) ≤ ∑ _p ∈ R, (2 * Real.log n) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨⟨k, _, -, hp_eq⟩, hp_prime⟩ :=
        mem_primeFloorNearSet.mp (Finset.mem_of_mem_filter p hp)
      rw [natFloor_div_add_one] at hp_eq
      have hp_le : (p : ℝ) ≤ (n : ℝ) + 1 := by
        have : p ≤ n + 1 := by
          rw [← hp_eq]
          exact Nat.add_le_add_right (Nat.div_le_self n k) 1
        exact_mod_cast this
      exact (Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) hp_le).trans hlog_n1_le
    _ = (R.card : ℝ) * (2 * Real.log n) := by simp
    _ ≤ (((primeFloorSet n).card : ℝ) + 1) * (2 * Real.log n) :=
      mul_le_mul_of_nonneg_right hcard_R (by positivity)

/-- There exists an absolute constant $c_3 > 1$ such that for every integer $n \ge 2$,
$\prod_{\sqrt{n + 1} < p \le n + 1} p^{\vartheta_p(\sigma_n / n!)} \le c_3^{\sqrt{n \log n}}$. -/
theorem exists_prod_large_primes_le_rpow_sqrt_mul_log :
    ∃ c₃ : ℝ, 1 < c₃ ∧
      ∀ n : ℕ, 2 ≤ n →
        ((∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
          p ^ multiplicity p (sigma n / n.factorial) : ℕ) : ℝ) ≤
            c₃ ^ Real.sqrt ((n : ℝ) * Real.log n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 24 * Real.log 4 * (1 + (Real.sqrt (Real.log 2))⁻¹) + 8
  let B : ℝ := 2 * K + 2
  have hB_pos : 0 < B := by positivity
  refine ⟨Real.exp B, Real.one_lt_exp_iff.mpr hB_pos, fun n hn ↦ ?_⟩
  rw [prod_large_primes_sigma_div_factorial_eq (by omega)]
  let R := (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ))
  have hprod_pos : 0 < ∏ p ∈ R, p :=
    Finset.prod_pos fun p hp ↦ (mem_primeFloorNearSet.mp (Finset.mem_of_mem_filter p hp)).2.pos
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogn_le_sqrt : Real.log n ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
    have hlog_le_n : Real.log n ≤ n := (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
    conv_lhs => rw [← Real.sqrt_sq hlogn_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hlog_bound : Real.log ((∏ p ∈ R, p : ℕ) : ℝ) ≤ B * Real.sqrt ((n : ℝ) * Real.log n) := by
    have hcard := card_primeFloorSet_mul_log_le hn
    have hprod_log := log_prod_filter_primeFloorNearSet_le hn
    calc
      Real.log ((∏ p ∈ R, p : ℕ) : ℝ)
        ≤ 2 * (((primeFloorSet n).card : ℝ) * Real.log n) + 2 * Real.log n := by linarith
      _ ≤ 2 * (K * Real.sqrt ((n : ℝ) * Real.log n)) +
            2 * Real.sqrt ((n : ℝ) * Real.log n) := by linarith
      _ = B * Real.sqrt ((n : ℝ) * Real.log n) := by ring
  rw [← Real.exp_mul, ← Real.exp_log (Nat.cast_pos.mpr hprod_pos)]
  exact Real.exp_le_exp.mpr hlog_bound

/-- There exists an absolute constant $c_4 > 1$ such that for every integer $n \ge 2$,
$\sigma_n / n! \le c_4^{\sqrt{n \log n}}$. -/
theorem exists_sigma_div_factorial_le_rpow_sqrt_mul_log :
    ∃ c₄ : ℝ, 1 < c₄ ∧
      ∀ n : ℕ, 2 ≤ n →
        ((sigma n / n.factorial : ℕ) : ℝ) ≤ c₄ ^ Real.sqrt ((n : ℝ) * Real.log n) := by
  obtain ⟨c₁, hc₁, hsmall⟩ := exists_prod_small_primes_sigma_div_factorial_le_rpow
  obtain ⟨c₃, hc₃, hlarge⟩ := exists_prod_large_primes_le_rpow_sqrt_mul_log
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  let d : ℝ := (Real.sqrt (Real.log 2))⁻¹
  have hd_pos : 0 < d := by positivity
  have hc₁_d : 1 < c₁ ^ d := Real.one_lt_rpow hc₁ hd_pos
  refine ⟨c₁ ^ d * c₃, by nlinarith, fun n hn ↦ ?_⟩
  rw [sigma_div_factorial_eq_mul_prod (by omega), Nat.cast_mul]
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2_real
  have hsqrt_le : Real.sqrt n ≤ d * Real.sqrt ((n : ℝ) * Real.log n) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
    have hone : 1 ≤ d * Real.sqrt (Real.log n) := by
      dsimp [d]
      rw [inv_mul_eq_div, one_le_div hsqrt2_pos]
      exact Real.sqrt_le_sqrt hlogn_ge
    calc
      Real.sqrt n = Real.sqrt n * 1 := (mul_one _).symm
      _ ≤ Real.sqrt n * (d * Real.sqrt (Real.log n)) :=
        mul_le_mul_of_nonneg_left hone (Real.sqrt_nonneg n)
      _ = d * (Real.sqrt n * Real.sqrt (Real.log n)) := by ring
  have hc₁_pos : 0 ≤ c₁ := by linarith
  have hc₃_pos : 0 ≤ c₃ := by linarith
  have hsmall_n :
      ((∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)),
        p ^ multiplicity p (sigma n / n.factorial) : ℕ) : ℝ) ≤
          (c₁ ^ d) ^ Real.sqrt ((n : ℝ) * Real.log n) := by
    calc
      _ ≤ c₁ ^ Real.sqrt n := hsmall n (by omega)
      _ ≤ c₁ ^ (d * Real.sqrt ((n : ℝ) * Real.log n)) :=
        Real.rpow_le_rpow_of_exponent_le hc₁.le hsqrt_le
      _ = (c₁ ^ d) ^ Real.sqrt ((n : ℝ) * Real.log n) := Real.rpow_mul hc₁_pos _ _
  calc
    _ ≤ (c₁ ^ d) ^ Real.sqrt ((n : ℝ) * Real.log n) * c₃ ^ Real.sqrt ((n : ℝ) * Real.log n) :=
      mul_le_mul hsmall_n (hlarge n hn) (by positivity) (by positivity)
    _ = (c₁ ^ d * c₃) ^ Real.sqrt ((n : ℝ) * Real.log n) :=
      (Real.mul_rpow (by positivity) hc₃_pos).symm

/-- Assuming `PrimeFloorCountConjecture`, there exist constants $c_2 > 1$ and $c_3 > 1$ such that
$c_2^{\sqrt{n}} \le \prod_{\sqrt{n + 1} < p \le n + 1} p^{\vartheta_p(\sigma_n / n!)} \le
c_3^{\sqrt{n}}$ for all sufficiently large $n$. -/
theorem exists_prod_large_primes_rpow_bounds_of_conjecture (h : PrimeFloorCountConjecture) :
    ∃ c₂ c₃ : ℝ, 1 < c₂ ∧ 1 < c₃ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c₂ ^ Real.sqrt n ≤
          ((∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
            p ^ multiplicity p (sigma n / n.factorial) : ℕ) : ℝ) ∧
        ((∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
            p ^ multiplicity p (sigma n / n.factorial) : ℕ) : ℝ) ≤ c₃ ^ Real.sqrt n := by
  rcases primeFloorCountConjecture_def.mp h with ⟨α, β, hα, hβ, -, hcard⟩
  refine ⟨Real.exp (α / 2), Real.exp (2 * β + 4),
    Real.one_lt_exp_iff.mpr (by positivity), Real.one_lt_exp_iff.mpr (by positivity), ?_⟩
  filter_upwards [hcard, Filter.eventually_ge_atTop 2] with n ⟨hcard_low, hcard_upp⟩ hn
  rw [prod_large_primes_sigma_div_factorial_eq (by omega)]
  let R := (primeFloorNearSet n).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ))
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hR_pos : 0 < ∏ p ∈ R, p :=
    Finset.prod_pos fun p hp ↦ (mem_primeFloorNearSet.mp (Finset.mem_of_mem_filter p hp)).2.pos
  have hA_pos : 0 < ∏ p ∈ primeFloorSet n, p :=
    Finset.prod_pos fun p hp ↦ (mem_primeFloorSet.mp hp).2.pos
  constructor
  · have hprod_le : (∏ p ∈ primeFloorSet n, p) ≤ ∏ p ∈ R, p :=
      Finset.prod_le_prod_of_subset_of_one_le (primeFloorSet_subset_filter_primeFloorNearSet n)
        fun p hp _ ↦ (mem_primeFloorNearSet.mp (Finset.mem_of_mem_filter p hp)).2.one_le
    have hlog_low : (α / 2) * Real.sqrt n ≤ Real.log ((∏ p ∈ primeFloorSet n, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod fun p hp ↦
        Nat.cast_ne_zero.mpr (mem_primeFloorSet.mp hp).2.ne_zero]
      have hterm_low :
          ∀ p ∈ primeFloorSet n, (1 / 2 : ℝ) * Real.log n ≤ Real.log (p : ℝ) := by
        intro p hp
        have hpR := primeFloorSet_subset_filter_primeFloorNearSet n hp
        rw [Finset.mem_filter] at hpR
        have hsqrtn_lt : Real.sqrt n < (p : ℝ) :=
          (Real.sqrt_le_sqrt (by linarith)).trans_lt hpR.2
        have hlog_sqrt : Real.log (Real.sqrt n) = (1 / 2 : ℝ) * Real.log n := by
          have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
          have : Real.log n = 2 * Real.log (Real.sqrt n) := by rw [← hsq, Real.log_pow]; norm_num
          linarith
        rw [← hlog_sqrt]
        exact Real.log_le_log (Real.sqrt_pos.mpr hn_pos) hsqrtn_lt.le
      calc
        (α / 2) * Real.sqrt n
          = (α * (Real.sqrt n / Real.log n)) * ((1 / 2 : ℝ) * Real.log n) := by
            field_simp [hlogn_pos.ne']
        _ ≤ ((primeFloorSet n).card : ℝ) * ((1 / 2 : ℝ) * Real.log n) :=
          mul_le_mul_of_nonneg_right hcard_low (by positivity)
        _ = ∑ _p ∈ primeFloorSet n, ((1 / 2 : ℝ) * Real.log n) := by simp
        _ ≤ ∑ p ∈ primeFloorSet n, Real.log (p : ℝ) := Finset.sum_le_sum hterm_low
    calc
      Real.exp (α / 2) ^ Real.sqrt n = Real.exp ((α / 2) * Real.sqrt n) :=
        (Real.exp_mul _ _).symm
      _ ≤ Real.exp (Real.log ((∏ p ∈ primeFloorSet n, p : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr hlog_low
      _ = ((∏ p ∈ primeFloorSet n, p : ℕ) : ℝ) := Real.exp_log (Nat.cast_pos.mpr hA_pos)
      _ ≤ ((∏ p ∈ R, p : ℕ) : ℝ) := Nat.cast_le.mpr hprod_le
  · have hlog_sqrt : Real.log n ≤ 2 * Real.sqrt n := by
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
      have h1 : Real.log (Real.sqrt n) ≤ Real.sqrt n :=
        (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
      calc
        Real.log n = Real.log (Real.sqrt n ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt n) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt n := by linarith
    have hlog_upp : Real.log ((∏ p ∈ R, p : ℕ) : ℝ) ≤ (2 * β + 4) * Real.sqrt n := by
      calc
        Real.log ((∏ p ∈ R, p : ℕ) : ℝ)
          ≤ (((primeFloorSet n).card : ℝ) + 1) * (2 * Real.log n) :=
            log_prod_filter_primeFloorNearSet_le hn
        _ ≤ (β * (Real.sqrt n / Real.log n) + 1) * (2 * Real.log n) := by
          gcongr
        _ = 2 * β * Real.sqrt n + 2 * Real.log n := by
          field_simp [hlogn_pos.ne']
        _ ≤ 2 * β * Real.sqrt n + 4 * Real.sqrt n := by linarith
        _ = (2 * β + 4) * Real.sqrt n := by ring
    rw [← Real.exp_mul, ← Real.exp_log (Nat.cast_pos.mpr hR_pos)]
    exact Real.exp_le_exp.mpr hlog_upp

/-- Assuming `PrimeFloorCountConjecture`, there exist constants $c_2 > 1$ and $c_4 > 1$ such that
$c_2^{\sqrt{n}} \le \sigma_n / n! \le c_4^{\sqrt{n}}$ for all sufficiently large $n$. -/
theorem exists_sigma_div_factorial_rpow_bounds_of_conjecture (h : PrimeFloorCountConjecture) :
    ∃ c₂ c₄ : ℝ, 1 < c₂ ∧ 1 < c₄ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        c₂ ^ Real.sqrt n ≤ ((sigma n / n.factorial : ℕ) : ℝ) ∧
          ((sigma n / n.factorial : ℕ) : ℝ) ≤ c₄ ^ Real.sqrt n := by
  obtain ⟨c₁, hc₁, hsmall⟩ := exists_prod_small_primes_sigma_div_factorial_le_rpow
  obtain ⟨c₂, c₃, hc₂, hc₃, hlarge⟩ := exists_prod_large_primes_rpow_bounds_of_conjecture h
  refine ⟨c₂, c₁ * c₃, hc₂, by nlinarith, ?_⟩
  filter_upwards [hlarge, Filter.eventually_ge_atTop 1] with n ⟨hl_low, hl_upp⟩ hn
  rw [sigma_div_factorial_eq_mul_prod hn, Nat.cast_mul]
  let P_small :=
    ∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt (n + 1)),
      p ^ multiplicity p (sigma n / n.factorial)
  let P_large :=
    ∏ p ∈ (Nat.primesLE (n + 1)).filter (fun p : ℕ ↦ Real.sqrt (n + 1) < (p : ℝ)),
      p ^ multiplicity p (sigma n / n.factorial)
  have hsmall_one : (1 : ℝ) ≤ (P_small : ℝ) := by
    have : 1 ≤ P_small :=
      Nat.one_le_iff_ne_zero.mpr
        (Finset.prod_pos fun p hp ↦
          pow_pos (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_filter p hp)).pos _).ne'
    exact_mod_cast this
  constructor
  · calc
      c₂ ^ Real.sqrt n ≤ (P_large : ℝ) := hl_low
      _ = 1 * (P_large : ℝ) := (one_mul _).symm
      _ ≤ (P_small : ℝ) * (P_large : ℝ) :=
        mul_le_mul_of_nonneg_right hsmall_one (Nat.cast_nonneg _)
  · calc
      (P_small : ℝ) * (P_large : ℝ) ≤ c₁ ^ Real.sqrt n * c₃ ^ Real.sqrt n :=
        mul_le_mul (hsmall n hn) hl_upp (Nat.cast_nonneg _) (by positivity)
      _ = (c₁ * c₃) ^ Real.sqrt n := (Real.mul_rpow (by linarith) (by linarith)).symm

end Papers.arxiv_2207_07957

end
