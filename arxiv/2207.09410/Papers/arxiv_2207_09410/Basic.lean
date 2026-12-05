module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Proof of a Theorem of Hardy and Ramanujan", arXiv:2207.09410,
   https://arxiv.org/abs/2207.09410, DOI: https://doi.org/10.1007/s11139-023-00808-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Jacobsthal.Basic
public import Mathlib.NumberTheory.Chebyshev

import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.NumberTheory.PrimeCounting

/-!
# Numbers with Non-Increasing Prime Factorization Exponents and the Primorial Recurrence

Foundational definitions, structural characterizations, counting identities, and elementary
Chebyshev estimates for Asaf Cohen Antonir and Asaf Shapira, *"An Elementary Proof of a Theorem
of Hardy and Ramanujan"* (`main.tex`).

For $k \in \mathbb{N}$, let $\ell_k = \prod_{i < k} p_{i+1}$ denote the product of the first $k$
prime numbers (`firstPrimesProd`, defined as an abbreviation for `Nat.primorialProd`). An integer
$q \ge 1$ belongs to $\mathcal{Q}$ (`primeExpAntitoneSet`) when it can be written as
$\prod_{i=1}^{t} \ell_i^{b_i}$ for some $t \ge 1$ and $b_1, \dots, b_t \in \mathbb{N}$;
equivalently (`IsPrimeExpAntitone`), its prime factorization $q = \prod_{i=1}^{t} p_i^{a_i}$ has
non-increasing exponents $a_1 \ge a_2 \ge \dots \ge a_t$. Furthermore, the primorial exponents
$b_k = a_k - a_{k+1}$ (`primorialExp`) are uniquely determined by $q$.

Setting $Q(n) = |\mathcal{Q} \cap [1, n]|$ (`primeExpAntitoneCount`) and
$W(n) = \prod_{m \in \mathcal{Q} \cap [1, n]} m$ (`primeExpAntitoneProd`), unique primorial
factorization yields the multiplicative pseudo-recurrence
$$W(n) = \prod_{k \ge 1} \ell_k^{\sum_{s \ge 1} Q(\lfloor n / \ell_k^s \rfloor)}$$
together with its finite and logarithmic double-series forms, elementary upper and lower bounds
relating $\log W(n)$ to $Q(n)$, and elementary Chebyshev linear bounds for $\vartheta(x)$ and
$\log \ell_k \asymp \lceil k \log(k + 1) \rceil$.

## Main declarations

* `firstPrimesProd`: abbreviation for `Nat.primorialProd` giving the product $\ell_k$ of the first
  $k$ primes, connected to `primorial` and `Chebyshev.theta` via
  `firstPrimesProd_eq_primorial_nth` and `log_firstPrimesProd_eq_theta_nth`.
* `primeExpAntitoneSet`, `IsPrimeExpAntitone`, `primorialExp`: both definitions of
  $\mathcal{Q}$, their equivalence (`mem_primeExpAntitoneSet_iff_isPrimeExpAntitone`,
  `isPrimeExpAntitone_iff_exists_prod_prime_pow`, and
  `isPrimeExpAntitone_iff_exists_prod_prime_pow_pos`), unique primorial exponent extraction
  (`primorialExp_eq_of_eq_prod_Icc`, `primorialExp_eq_zero_of_eq_prod_Icc_of_lt`),
  divisibility characterization (`le_primorialExp_iff_exists_mul`), and concrete membership and
  non-membership benchmarks.
* `primeExpAntitoneFinset`, `primeExpAntitoneCount`, `primeExpAntitoneProd`: the finite
  slice $\mathcal{Q} \cap [1, n]$, its cardinality $Q(n)$, its product $W(n)$, and logarithmic
  sandwich bounds `log_primeExpAntitoneProd_le` and
  `log_primeExpAntitoneProd_ge_of_floor`.
* `primeExpAntitoneProd_eq_finprod_pow_tsum`,
  `primeExpAntitoneProd_eq_finprod_pow_tsum_floor`, `primeExpAntitoneProd_eq_prod_Icc`,
  `log_primeExpAntitoneProd_eq_sum_Icc`, `log_primeExpAntitoneProd_eq_tsum`: finite and
  infinite product/series formulations of the primorial recurrence for $W(n)$ and $\log W(n)$,
  paired with explicit summability proofs.
* `exists_chebyshev_theta_linear_bounds`, `exists_log_firstPrimesProd_ceil_bounds`,
  `self_le_ceil_mul_log_add_one`, `ceil_mul_log_add_one_strictMonoOn`: elementary linear
  Chebyshev bounds for $\vartheta(x)$ and $\log \ell_k$, and strict monotonicity of
  $k \mapsto \lceil k \log(k + 1) \rceil$ on $[1, \infty)$.

## Source correspondence

* Abstract & Section 1 (definitions of $\ell_k$, $\mathcal{Q}$, and $Q(n)$): `firstPrimesProd`,
  `primeExpAntitoneSet`, `IsPrimeExpAntitone`,
  `mem_primeExpAntitoneSet_iff_isPrimeExpAntitone`,
  `isPrimeExpAntitone_iff_exists_prod_prime_pow`,
  `isPrimeExpAntitone_iff_exists_prod_prime_pow_pos`, `primeExpAntitoneCount`.
* Section 1, `lem:recursion_Q` and `eq:W`: `primorialExp`,
  `primorialExp_eq_of_eq_prod_Icc`, `le_primorialExp_iff_exists_mul`,
  `primeExpAntitoneProd`, `summable_primeExpAntitoneCount_div_pow`,
  `primeExpAntitoneProd_eq_finprod_pow_tsum`,
  `primeExpAntitoneProd_eq_finprod_pow_tsum_floor`, `primeExpAntitoneProd_eq_prod_Icc`,
  `log_primeExpAntitoneProd_eq_sum_Icc`, `log_primeExpAntitoneProd_eq_tsum`.
* Section 2 & Section 4 (`\log W(n)` bounds and ceiling bounds on $\log \ell_k$):
  `log_primeExpAntitoneProd_ge_of_floor`, `log_primeExpAntitoneProd_le`,
  `exists_log_firstPrimesProd_ceil_bounds`, `self_le_ceil_mul_log_add_one`,
  `ceil_mul_log_add_one_strictMonoOn`.
* Section 3 (elementary Chebyshev bounds on $\vartheta(x)$):
  `exists_chebyshev_theta_linear_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09410

open Nat

/-! ### Product of the first `k` primes -/

/-- Product $\ell_k = \prod_{i < k} p_i$ of the first `k` prime numbers, reusing the canonical
primorial product `Nat.primorialProd` from `PaperLib.NumberTheory.Jacobsthal.Basic`. -/
public noncomputable abbrev firstPrimesProd : ℕ → ℕ := Nat.primorialProd

/-- Unfolding formula for `firstPrimesProd`. -/
theorem firstPrimesProd_def (k : ℕ) :
    firstPrimesProd k = ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i :=
  Nat.primorialProd_def k

/-- The empty product of the first zero primes is $1$. -/
theorem firstPrimesProd_zero : firstPrimesProd 0 = 1 :=
  Nat.primorialProd_zero

@[simp]
theorem firstPrimesProd_one : firstPrimesProd 1 = 2 :=
  Nat.primorialProd_one

/-- The product of the first two primes is $2 \cdot 3 = 6$. -/
theorem firstPrimesProd_two : firstPrimesProd 2 = 6 :=
  Nat.primorialProd_two

/-- The product of the first three primes is $2 \cdot 3 \cdot 5 = 30$. -/
theorem firstPrimesProd_three : firstPrimesProd 3 = 30 :=
  Nat.primorialProd_three

/-- Step recurrence $\ell_{k+1} = \ell_k \cdot p_{k+1}$ for `firstPrimesProd`. -/
theorem firstPrimesProd_succ (k : ℕ) :
    firstPrimesProd (k + 1) = firstPrimesProd k * Nat.nth Nat.Prime k :=
  Nat.primorialProd_succ k

/-- For every `k`, the product `firstPrimesProd k` is strictly positive. -/
theorem firstPrimesProd_pos (k : ℕ) : 0 < firstPrimesProd k :=
  Nat.primorialProd_pos k

@[simp]
theorem firstPrimesProd_ne_zero (k : ℕ) : firstPrimesProd k ≠ 0 :=
  Nat.primorialProd_ne_zero k

/-- Lower bound $2^k \le \ell_k$ obtained by bounding each prime factor from below by $2$. -/
theorem two_pow_le_firstPrimesProd (k : ℕ) : 2 ^ k ≤ firstPrimesProd k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, firstPrimesProd_succ]
    exact Nat.mul_le_mul ih (prime_nth_prime k).two_le

/-- The sequence `firstPrimesProd` is strictly increasing on `ℕ`. -/
theorem firstPrimesProd_strictMono : StrictMono firstPrimesProd :=
  Nat.strictMono_primorialProd

/-- The sequence `firstPrimesProd` is monotone on `ℕ`. -/
theorem firstPrimesProd_mono : Monotone firstPrimesProd :=
  Nat.strictMono_primorialProd.monotone

/-- For `1 ≤ k`, the product of the first `k` primes is at least `2`. -/
theorem two_le_firstPrimesProd {k : ℕ} (hk : 1 ≤ k) : 2 ≤ firstPrimesProd k := by
  simpa only [firstPrimesProd_one] using firstPrimesProd_mono hk

/-- For `1 ≤ k`, the product of the first `k` primes equals the primorial of the `k`-th prime. -/
theorem firstPrimesProd_eq_primorial_nth {k : ℕ} (hk : 1 ≤ k) :
    firstPrimesProd k = primorial (Nat.nth Nat.Prime (k - 1)) := by
  rw [primorial_eq_prod_primesLE, prod_primesLE_eq_prod_range_nth, primeCounting_nth_prime,
    Nat.sub_add_cancel hk, firstPrimesProd_def]

/-- For `1 ≤ k`, the real logarithm of `firstPrimesProd k` equals Chebyshev's $\vartheta$
function evaluated at the `k`-th prime. -/
theorem log_firstPrimesProd_eq_theta_nth {k : ℕ} (hk : 1 ≤ k) :
    Real.log (firstPrimesProd k : ℝ) = Chebyshev.theta (Nat.nth Nat.Prime (k - 1) : ℝ) := by
  rw [firstPrimesProd_eq_primorial_nth hk, Chebyshev.theta_eq_log_primorial, floor_natCast]

/-- Valuation of `firstPrimesProd k` at the `(i + 1)`-st prime `Nat.nth Nat.Prime i`. -/
theorem factorization_firstPrimesProd_nth (k i : ℕ) :
    (firstPrimesProd k).factorization (Nat.nth Nat.Prime i) = if i < k then 1 else 0 := by
  rw [firstPrimesProd_def, factorization_prod_apply fun j _ ↦ (prime_nth_prime j).ne_zero]
  have hterm : ∀ j ∈ Finset.range k,
      (Nat.nth Nat.Prime j).factorization (Nat.nth Nat.Prime i) = if j = i then 1 else 0 := by
    intro j _
    simp only [(prime_nth_prime j).factorization, Finsupp.single_apply,
      (nth_injective infinite_setOfPred_prime).eq_iff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

/-! ### Prime-exponent-antitone integers and unique primorial representation -/

/-- The set $\mathcal{Q}$ of positive integers expressible as a finite product
$\prod_{i=1}^{t} \ell_i^{b_i}$ of powers of `firstPrimesProd` with $t \ge 1$. -/
def primeExpAntitoneSet : Set ℕ :=
  {q : ℕ | ∃ (t : ℕ) (b : ℕ → ℕ), 1 ≤ t ∧ q = ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i}

/-- Unfolding formula for `primeExpAntitoneSet`. -/
theorem primeExpAntitoneSet_def :
    primeExpAntitoneSet =
      {q : ℕ |
        ∃ (t : ℕ) (b : ℕ → ℕ), 1 ≤ t ∧ q = ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i} := by
  rfl

/-- Membership characterization for `primeExpAntitoneSet`. -/
theorem mem_primeExpAntitoneSet {q : ℕ} :
    q ∈ primeExpAntitoneSet ↔
      ∃ (t : ℕ) (b : ℕ → ℕ), 1 ≤ t ∧ q = ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i :=
  Iff.rfl

/-- Every element of `primeExpAntitoneSet` is at least `1`. -/
theorem one_le_of_mem_primeExpAntitoneSet {q : ℕ} (hq : q ∈ primeExpAntitoneSet) : 1 ≤ q := by
  rcases hq with ⟨t, b, _, rfl⟩
  exact Finset.prod_pos fun i _ ↦ Nat.pow_pos (firstPrimesProd_pos i)

/-- Predicate characterizing positive integers `q ≥ 1` whose prime-factorization valuations
`i ↦ q.factorization (Nat.nth Nat.Prime i)` form an antitone sequence. -/
def IsPrimeExpAntitone (q : ℕ) : Prop :=
  1 ≤ q ∧ Antitone (fun i : ℕ ↦ q.factorization (Nat.nth Nat.Prime i))

/-- Unfolding equivalence for `IsPrimeExpAntitone`. -/
theorem isPrimeExpAntitone_def (q : ℕ) :
    IsPrimeExpAntitone q ↔ 1 ≤ q ∧ Antitone (fun i : ℕ ↦ q.factorization (Nat.nth Nat.Prime i)) :=
  Iff.rfl

@[simp, grind =]
theorem isPrimeExpAntitone_iff {q : ℕ} :
    IsPrimeExpAntitone q ↔ 1 ≤ q ∧ Antitone (fun i : ℕ ↦ q.factorization (Nat.nth Nat.Prime i)) :=
  Iff.rfl

/-- Primorial exponent $b_k(q) = v_{p_k}(q) - v_{p_{k+1}}(q)$ for $k \ge 1$ (and $0$ at $k = 0$). -/
noncomputable def primorialExp (q k : ℕ) : ℕ :=
  if k = 0 then 0 else q.factorization (Nat.nth Nat.Prime (k - 1)) -
    q.factorization (Nat.nth Nat.Prime k)

/-- Unfolding formula for `primorialExp`. -/
theorem primorialExp_def (q k : ℕ) :
    primorialExp q k =
      if k = 0 then 0 else q.factorization (Nat.nth Nat.Prime (k - 1)) -
        q.factorization (Nat.nth Nat.Prime k) := by
  rfl

@[simp]
theorem primorialExp_zero_right (q : ℕ) : primorialExp q 0 = 0 := by
  rfl

@[simp]
theorem primorialExp_zero_left (k : ℕ) : primorialExp 0 k = 0 := by
  simp [primorialExp_def]

@[simp]
theorem primorialExp_one_left (k : ℕ) : primorialExp 1 k = 0 := by
  simp [primorialExp_def]

/-- Formula for `primorialExp q k` when `1 ≤ k`. -/
theorem primorialExp_of_one_le (q : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    primorialExp q k =
      q.factorization (Nat.nth Nat.Prime (k - 1)) - q.factorization (Nat.nth Nat.Prime k) := by
  rw [primorialExp_def, ite_eq_right (by omega)]

private lemma factorization_prod_Icc_firstPrimesProd_pow (t : ℕ) (b : ℕ → ℕ) (i : ℕ) :
    (∏ m ∈ Finset.Icc 1 t, firstPrimesProd m ^ b m).factorization (Nat.nth Nat.Prime i) =
      ∑ m ∈ Finset.Icc (i + 1) t, b m := by
  rw [factorization_prod_apply fun m _ ↦ pow_ne_zero _ (firstPrimesProd_ne_zero m)]
  have hterm : ∀ m ∈ Finset.Icc 1 t,
      (firstPrimesProd m ^ b m).factorization (Nat.nth Nat.Prime i) =
        if i + 1 ≤ m then b m else 0 := by
    intro m _
    rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_firstPrimesProd_nth]
    split_ifs with h1 h2 <;> omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private lemma factorization_nth_prime_eq_zero_of_le {q i : ℕ} (hqi : q ≤ i) :
    q.factorization (Nat.nth Nat.Prime i) = 0 :=
  factorization_eq_zero_of_lt (by have := add_two_le_nth_prime i; omega)

private lemma sum_Icc_primorialExp_of_antitone {q t i : ℕ}
    (hanti : Antitone (fun j : ℕ ↦ q.factorization (Nat.nth Nat.Prime j))) (hqt : q ≤ t) :
    ∑ m ∈ Finset.Icc (i + 1) t, primorialExp q m =
      q.factorization (Nat.nth Nat.Prime i) := by
  rcases le_or_gt t i with hti | hit
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      factorization_nth_prime_eq_zero_of_le (hqt.trans hti)]
  · have htelescope : ∀ n : ℕ, i ≤ n →
        ∑ m ∈ Finset.Icc (i + 1) n, primorialExp q m +
          q.factorization (Nat.nth Nat.Prime n) =
          q.factorization (Nat.nth Nat.Prime i) := by
      intro n hin
      induction n, hin using Nat.le_induction with
      | base => simp
      | succ n hin ih =>
        rw [Finset.sum_Icc_succ_top (by omega), primorialExp_of_one_le q (by omega),
          Nat.add_sub_cancel, add_assoc, Nat.sub_add_cancel (hanti (Nat.le_succ n)), ih]
    have hspec := htelescope t hit.le
    rwa [factorization_nth_prime_eq_zero_of_le hqt, add_zero] at hspec

/-- Piecewise recovery of primorial exponents from any product representation
$q = \prod_{i=1}^{t} \ell_i^{b_i}$. -/
theorem primorialExp_eq_ite_of_eq_prod_Icc {q t : ℕ} {b : ℕ → ℕ}
    (hq : q = ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i) (k : ℕ) :
    primorialExp q k = if 1 ≤ k ∧ k ≤ t then b k else 0 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [hq, primorialExp_of_one_le _ hk1,
      factorization_prod_Icc_firstPrimesProd_pow t b (k - 1),
      factorization_prod_Icc_firstPrimesProd_pow t b k, Nat.sub_add_cancel hk1]
    rcases le_or_gt k t with hkt | htk
    · rw [ite_eq_left ⟨hk1, hkt⟩, ← Finset.insert_Icc_add_one_left_eq_Icc hkt,
        Finset.sum_insert (by simp), Nat.add_sub_cancel]
    · rw [ite_eq_right (by omega), Finset.Icc_eq_empty (by omega),
        Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      rfl

/-- Uniqueness of primorial representation within the range $1 \le k \le t$: if
$q = \prod_{i=1}^{t} \ell_i^{b_i}$, then `primorialExp q k = b k`. -/
theorem primorialExp_eq_of_eq_prod_Icc {q t k : ℕ} {b : ℕ → ℕ}
    (hq : q = ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i) (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    primorialExp q k = b k := by
  rw [primorialExp_eq_ite_of_eq_prod_Icc hq k, ite_eq_left ⟨hk1, hkt⟩]

/-- Vanishing of primorial exponents beyond $t$: if $q = \prod_{i=1}^{t} \ell_i^{b_i}$ and $t < k$,
then `primorialExp q k = 0`. -/
theorem primorialExp_eq_zero_of_eq_prod_Icc_of_lt {q t k : ℕ} {b : ℕ → ℕ}
    (hq : q = ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i) (hkt : t < k) :
    primorialExp q k = 0 := by
  rw [primorialExp_eq_ite_of_eq_prod_Icc hq k, ite_eq_right (by omega)]

/-- Equivalence between primorial-product membership (`primeExpAntitoneSet`) and antitone
prime-factorization valuations (`IsPrimeExpAntitone`). -/
theorem mem_primeExpAntitoneSet_iff_isPrimeExpAntitone {q : ℕ} :
    q ∈ primeExpAntitoneSet ↔ IsPrimeExpAntitone q := by
  refine ⟨fun hq ↦ ?_, fun ⟨hq1, hanti⟩ ↦ ?_⟩
  · refine ⟨one_le_of_mem_primeExpAntitoneSet hq, ?_⟩
    rcases hq with ⟨t, b, _, rfl⟩
    intro i j hij
    dsimp only
    rw [factorization_prod_Icc_firstPrimesProd_pow, factorization_prod_Icc_firstPrimesProd_pow]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.add_le_add_right hij 1))
  · refine ⟨q, primorialExp q, hq1, ?_⟩
    have hq0 : q ≠ 0 := by omega
    have hp0 : ∏ i ∈ Finset.Icc 1 q, firstPrimesProd i ^ primorialExp q i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (firstPrimesProd_ne_zero i)
    refine factorization_inj hq0 hp0 ?_
    ext p
    by_cases hp : p.Prime
    · obtain ⟨i, rfl⟩ : ∃ i, Nat.nth Nat.Prime i = p := ⟨Nat.count Nat.Prime p, nth_count hp⟩
      rw [factorization_prod_Icc_firstPrimesProd_pow, sum_Icc_primorialExp_of_antitone hanti le_rfl]
    · simp [factorization_eq_zero_of_not_prime _ hp]

/-- Canonical primorial reconstruction of $q \in \mathcal{Q}$ over `[1, t]` for any $t \ge q$. -/
theorem prod_Icc_firstPrimesProd_pow_primorialExp {q t : ℕ}
    (hq : q ∈ primeExpAntitoneSet) (hqt : q ≤ t) :
    ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ primorialExp q i = q := by
  obtain ⟨hq1, hanti⟩ := mem_primeExpAntitoneSet_iff_isPrimeExpAntitone.mp hq
  have hq0 : q ≠ 0 := by omega
  have hp0 : ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ primorialExp q i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (firstPrimesProd_ne_zero i)
  refine factorization_inj hp0 hq0 ?_
  ext p
  by_cases hp : p.Prime
  · obtain ⟨i, rfl⟩ : ∃ i, Nat.nth Nat.Prime i = p := ⟨Nat.count Nat.Prime p, nth_count hp⟩
    rw [factorization_prod_Icc_firstPrimesProd_pow, sum_Icc_primorialExp_of_antitone hanti hqt]
  · simp [factorization_eq_zero_of_not_prime _ hp]

private lemma factorization_prod_Icc_nth_prime_pow (t : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i).factorization
      (Nat.nth Nat.Prime k) = if k < t then a (k + 1) else 0 := by
  rw [factorization_prod_apply fun i _ ↦ pow_ne_zero _ (prime_nth_prime _).ne_zero]
  have hterm : ∀ i ∈ Finset.Icc 1 t,
      ((Nat.nth Nat.Prime (i - 1)) ^ a i).factorization (Nat.nth Nat.Prime k) =
        if i = k + 1 then a (k + 1) else 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      (prime_nth_prime (i - 1)).factorization, Finsupp.single_apply]
    simp only [(nth_injective infinite_setOfPred_prime).eq_iff]
    split_ifs with h1 h2
    · subst h2; simp
    · omega
    · omega
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc]
  split_ifs with h1 h2 <;> omega

/-- Explicit prime-factorization characterization $q = \prod_{i=1}^{t} p_i^{a_i}$ with
$a_1 \ge a_2 \ge \dots \ge a_t$ for `IsPrimeExpAntitone`. -/
theorem isPrimeExpAntitone_iff_exists_prod_prime_pow {q : ℕ} :
    IsPrimeExpAntitone q ↔
      ∃ (t : ℕ) (a : ℕ → ℕ), (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → a j ≤ a i) ∧
        q = ∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i := by
  refine ⟨fun ⟨hq1, hanti⟩ ↦ ?_, fun ⟨t, a, ha, hq⟩ ↦ ?_⟩
  · refine ⟨q, fun i ↦ q.factorization (Nat.nth Nat.Prime (i - 1)),
      fun i j hi hij _ ↦ hanti (by omega), ?_⟩
    have hq0 : q ≠ 0 := by omega
    have hp0 : ∏ i ∈ Finset.Icc 1 q,
        (Nat.nth Nat.Prime (i - 1)) ^ q.factorization (Nat.nth Nat.Prime (i - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (prime_nth_prime _).ne_zero
    refine factorization_inj hq0 hp0 ?_
    ext p
    by_cases hp : p.Prime
    · obtain ⟨k, rfl⟩ : ∃ k, Nat.nth Nat.Prime k = p := ⟨Nat.count Nat.Prime p, nth_count hp⟩
      rw [factorization_prod_Icc_nth_prime_pow]
      rcases lt_or_ge k q with hkq | hqk
      · rw [ite_eq_left hkq, Nat.add_sub_cancel]
      · rw [ite_eq_right (by omega), factorization_nth_prime_eq_zero_of_le hqk]
    · simp [factorization_eq_zero_of_not_prime _ hp]
  · subst hq
    refine ⟨Finset.prod_pos fun i _ ↦ Nat.pow_pos (prime_nth_prime _).pos, fun k₁ k₂ hk ↦ ?_⟩
    dsimp only
    rw [factorization_prod_Icc_nth_prime_pow, factorization_prod_Icc_nth_prime_pow]
    split_ifs with h1 h2
    · exact ha (k₁ + 1) (k₂ + 1) (by omega) (by omega) (by omega)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl

/-- Explicit prime-factorization characterization $q = \prod_{i=1}^{t} p_i^{a_i}$ with
$t \ge 1$ and $a_1 \ge a_2 \ge \dots \ge a_t$ for `IsPrimeExpAntitone`, matching the
indexing convention in the Abstract and Section 1. -/
theorem isPrimeExpAntitone_iff_exists_prod_prime_pow_pos {q : ℕ} :
    IsPrimeExpAntitone q ↔
      ∃ (t : ℕ) (a : ℕ → ℕ), 1 ≤ t ∧
        (∀ i j, 1 ≤ i → i ≤ j → j ≤ t → a j ≤ a i) ∧
        q = ∏ i ∈ Finset.Icc 1 t, (Nat.nth Nat.Prime (i - 1)) ^ a i := by
  refine ⟨fun hq ↦ ?_, fun ⟨t, a, _, ha, hq⟩ ↦
    isPrimeExpAntitone_iff_exists_prod_prime_pow.mpr ⟨t, a, ha, hq⟩⟩
  obtain ⟨t, a, ha, rfl⟩ := isPrimeExpAntitone_iff_exists_prod_prime_pow.mp hq
  rcases eq_or_ne t 0 with rfl | ht0
  · refine ⟨1, fun _ ↦ 0, le_rfl, fun _ _ _ _ _ ↦ le_rfl, by simp⟩
  · exact ⟨t, a, Nat.pos_of_ne_zero ht0, ha, rfl⟩

private lemma prod_Icc_max_add_ite (t k s : ℕ) (b : ℕ → ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Icc 1 (max t k),
      firstPrimesProd i ^ ((if i = k then s else 0) + (if i ≤ t then b i else 0))) =
      firstPrimesProd k ^ s * ∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i := by
  have hsplit : ∀ i ∈ Finset.Icc 1 (max t k),
      firstPrimesProd i ^ ((if i = k then s else 0) + (if i ≤ t then b i else 0)) =
        firstPrimesProd i ^ (if i = k then s else 0) *
          firstPrimesProd i ^ (if i ≤ t then b i else 0) :=
    fun i _ ↦ pow_add _ _ _
  rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hkmem
      exfalso
      exact hkmem (Finset.mem_Icc.mpr ⟨hk, le_max_right t k⟩)
  · rw [← Finset.prod_subset (Finset.Icc_subset_Icc_right (le_max_left t k))]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_Icc.mp hi).2]
    · intro i hi hnot
      have hit : ¬ i ≤ t := by
        rw [Finset.mem_Icc] at hi hnot
        omega
      simp [hit]

/-- Multiplying an element of `primeExpAntitoneSet` by a primorial power `ℓ_k ^ s` (for `1 ≤ k`)
preserves membership in `primeExpAntitoneSet`. -/
theorem mul_mem_primeExpAntitoneSet_of_mem {q k s : ℕ}
    (hq : q ∈ primeExpAntitoneSet) (hk : 1 ≤ k) :
    firstPrimesProd k ^ s * q ∈ primeExpAntitoneSet := by
  rcases hq with ⟨t, b, ht, rfl⟩
  exact ⟨max t k, fun i ↦ (if i = k then s else 0) + (if i ≤ t then b i else 0),
    le_max_of_le_left ht, (prod_Icc_max_add_ite t k s b hk).symm⟩

/-- For $q \in \mathcal{Q}$ and $k \ge 1$, the exponent bound $s \le b_k(q)$ holds if and only if
$q = \ell_k^s \cdot r$ for some $r \in \mathcal{Q}$. -/
theorem le_primorialExp_iff_exists_mul {q k s : ℕ}
    (hq : q ∈ primeExpAntitoneSet) (hk : 1 ≤ k) :
    s ≤ primorialExp q k ↔ ∃ r ∈ primeExpAntitoneSet, q = firstPrimesProd k ^ s * r := by
  refine ⟨fun hs ↦ ?_, fun ⟨r, hr, hqr⟩ ↦ ?_⟩
  · rcases hq with ⟨t, b, ht, rfl⟩
    rcases le_or_gt k t with hkt | htk
    · rw [primorialExp_eq_of_eq_prod_Icc rfl hk hkt] at hs
      refine ⟨∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ (if i = k then b k - s else b i),
        ⟨t, _, ht, rfl⟩, ?_⟩
      have hkmem : k ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨hk, hkt⟩
      rw [← Finset.mul_prod_erase (Finset.Icc 1 t) (fun i ↦ firstPrimesProd i ^ b i) hkmem,
        ← Finset.mul_prod_erase (Finset.Icc 1 t)
          (fun i ↦ firstPrimesProd i ^ (if i = k then b k - s else b i)) hkmem,
        ite_eq_left rfl, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hs]
      congr 1
      exact Finset.prod_congr rfl fun i hi ↦ by rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    · rw [primorialExp_eq_zero_of_eq_prod_Icc_of_lt rfl htk] at hs
      obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
      exact ⟨∏ i ∈ Finset.Icc 1 t, firstPrimesProd i ^ b i, ⟨t, b, ht, rfl⟩, by simp⟩
  · rcases hr with ⟨t, b, ht, rfl⟩
    have hqB : q = ∏ i ∈ Finset.Icc 1 (max t k),
        firstPrimesProd i ^ ((if i = k then s else 0) + (if i ≤ t then b i else 0)) := by
      rw [hqr, prod_Icc_max_add_ite t k s b hk]
    rw [primorialExp_eq_of_eq_prod_Icc hqB hk (le_max_right t k)]
    simp

/-! ### Concrete membership and non-membership benchmarks for `primeExpAntitoneSet` -/

/-- The integer `1` belongs to `primeExpAntitoneSet` (via $1 = \ell_1^0$). -/
theorem one_mem_primeExpAntitoneSet : 1 ∈ primeExpAntitoneSet :=
  ⟨1, fun _ ↦ 0, le_rfl, by simp⟩

/-- The integer `2` belongs to `primeExpAntitoneSet` (via $2 = \ell_1^1$). -/
theorem two_mem_primeExpAntitoneSet : 2 ∈ primeExpAntitoneSet := by
  simpa using mul_mem_primeExpAntitoneSet_of_mem (s := 1) one_mem_primeExpAntitoneSet le_rfl

/-- The integer `4` belongs to `primeExpAntitoneSet` (via $4 = \ell_1^2$). -/
theorem four_mem_primeExpAntitoneSet : 4 ∈ primeExpAntitoneSet := by
  simpa using mul_mem_primeExpAntitoneSet_of_mem (s := 2) one_mem_primeExpAntitoneSet le_rfl

/-- The integer `6` belongs to `primeExpAntitoneSet` (via $6 = \ell_2^1$). -/
theorem six_mem_primeExpAntitoneSet : 6 ∈ primeExpAntitoneSet := by
  simpa [firstPrimesProd_two] using
    mul_mem_primeExpAntitoneSet_of_mem (k := 2) (s := 1) one_mem_primeExpAntitoneSet (by omega)

/-- The integer `12` belongs to `primeExpAntitoneSet` (via $12 = \ell_1^1 \cdot \ell_2^1$). -/
theorem twelve_mem_primeExpAntitoneSet : 12 ∈ primeExpAntitoneSet := by
  simpa using mul_mem_primeExpAntitoneSet_of_mem (k := 1) (s := 1) six_mem_primeExpAntitoneSet
    le_rfl

/-- The integer `30` belongs to `primeExpAntitoneSet` (via $30 = \ell_3^1$). -/
theorem thirty_mem_primeExpAntitoneSet : 30 ∈ primeExpAntitoneSet := by
  simpa [firstPrimesProd_three] using
    mul_mem_primeExpAntitoneSet_of_mem (k := 3) (s := 1) one_mem_primeExpAntitoneSet (by omega)

/-- The integer `0` does not belong to `primeExpAntitoneSet`. -/
theorem zero_notMem_primeExpAntitoneSet : 0 ∉ primeExpAntitoneSet := by
  intro h
  have := one_le_of_mem_primeExpAntitoneSet h
  omega

/-- The integer `3` does not belong to `primeExpAntitoneSet` since $v_2(3) = 0 < 1 = v_3(3)$. -/
theorem three_notMem_primeExpAntitoneSet : 3 ∉ primeExpAntitoneSet := by
  rw [mem_primeExpAntitoneSet_iff_isPrimeExpAntitone, isPrimeExpAntitone_iff]
  rintro ⟨_, hanti⟩
  have h := hanti (zero_le 1)
  dsimp only at h
  rw [nth_prime_zero_eq_two, nth_prime_one_eq_three, prime_three.factorization_self,
    factorization_eq_zero_of_not_dvd (by decide)] at h
  omega

/-- The integer `5` does not belong to `primeExpAntitoneSet` since $v_2(5) = 0 < 1 = v_5(5)$. -/
theorem five_notMem_primeExpAntitoneSet : 5 ∉ primeExpAntitoneSet := by
  rw [mem_primeExpAntitoneSet_iff_isPrimeExpAntitone, isPrimeExpAntitone_iff]
  rintro ⟨_, hanti⟩
  have h := hanti (zero_le 2)
  dsimp only at h
  rw [nth_prime_zero_eq_two, nth_prime_two_eq_five, prime_five.factorization_self,
    factorization_eq_zero_of_not_dvd (by decide)] at h
  omega

/-- The integer `10` does not belong to `primeExpAntitoneSet` since
$v_3(10) = 0 < 1 = v_5(10)$. -/
theorem ten_notMem_primeExpAntitoneSet : 10 ∉ primeExpAntitoneSet := by
  rw [mem_primeExpAntitoneSet_iff_isPrimeExpAntitone, isPrimeExpAntitone_iff]
  rintro ⟨_, hanti⟩
  have h := hanti (show 1 ≤ 2 by omega)
  dsimp only at h
  rw [nth_prime_one_eq_three, nth_prime_two_eq_five,
    factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 10), show (10 : ℕ) = 2 * 5 by rfl,
    factorization_mul (by decide) (by decide), Finsupp.add_apply,
    prime_five.factorization_self] at h
  omega

/-! ### Counting function $Q(n)$ and product $W(n)$ -/

/-- The finite set $\mathcal{Q} \cap [1, n]$ of prime-exponent-antitone integers at most `n`. -/
noncomputable def primeExpAntitoneFinset (n : ℕ) : Finset ℕ :=
  (Set.Finite.subset (Set.finite_Icc 1 n)
    (Set.inter_subset_right : primeExpAntitoneSet ∩ Set.Icc 1 n ⊆ Set.Icc 1 n)).toFinset

/-- Unfolding formula for `primeExpAntitoneFinset`. -/
theorem primeExpAntitoneFinset_def (n : ℕ) :
    primeExpAntitoneFinset n =
      (Set.Finite.subset (Set.finite_Icc 1 n)
        (Set.inter_subset_right : primeExpAntitoneSet ∩ Set.Icc 1 n ⊆ Set.Icc 1 n)).toFinset := by
  rfl

@[simp]
theorem mem_primeExpAntitoneFinset {n m : ℕ} :
    m ∈ primeExpAntitoneFinset n ↔ m ∈ primeExpAntitoneSet ∧ 1 ≤ m ∧ m ≤ n := by
  simp [primeExpAntitoneFinset_def]

/-- The family `primeExpAntitoneFinset` is monotone with respect to `n`. -/
theorem primeExpAntitoneFinset_mono : Monotone primeExpAntitoneFinset := by
  intro a b hab m hm
  rw [mem_primeExpAntitoneFinset] at hm ⊢
  exact ⟨hm.1, hm.2.1, hm.2.2.trans hab⟩

@[simp]
theorem primeExpAntitoneFinset_zero : primeExpAntitoneFinset 0 = ∅ := by
  ext m
  simp only [mem_primeExpAntitoneFinset, Finset.notMem_empty, iff_false]
  omega

@[simp]
theorem primeExpAntitoneFinset_one : primeExpAntitoneFinset 1 = {1} := by
  ext m
  simp only [mem_primeExpAntitoneFinset, Finset.mem_singleton]
  refine ⟨fun h ↦ by omega, ?_⟩
  rintro rfl
  exact ⟨one_mem_primeExpAntitoneSet, le_rfl, le_rfl⟩

/-- Counting function $Q(n) = |\mathcal{Q} \cap [1, n]|$ of prime-exponent-antitone integers up to
`n`. -/
noncomputable def primeExpAntitoneCount (n : ℕ) : ℕ :=
  (primeExpAntitoneFinset n).card

/-- Unfolding formula for `primeExpAntitoneCount`. -/
theorem primeExpAntitoneCount_def (n : ℕ) :
    primeExpAntitoneCount n = (primeExpAntitoneFinset n).card := by
  rfl

/-- Agreement of `primeExpAntitoneCount n` with `(primeExpAntitoneSet ∩ Set.Icc 1 n).ncard`. -/
theorem primeExpAntitoneCount_eq_ncard (n : ℕ) :
    primeExpAntitoneCount n = (primeExpAntitoneSet ∩ Set.Icc 1 n).ncard := by
  rw [primeExpAntitoneCount_def, primeExpAntitoneFinset_def,
    Set.ncard_eq_toFinset_card _ (Set.Finite.subset (Set.finite_Icc 1 n) Set.inter_subset_right)]

@[simp]
theorem primeExpAntitoneCount_zero : primeExpAntitoneCount 0 = 0 := by
  simp [primeExpAntitoneCount_def]

@[simp]
theorem primeExpAntitoneCount_one : primeExpAntitoneCount 1 = 1 := by
  simp [primeExpAntitoneCount_def]

/-- Evaluation $Q(2) = 2$, reflecting $\mathcal{Q} \cap [1, 2] = \{1, 2\}$. -/
theorem primeExpAntitoneCount_two : primeExpAntitoneCount 2 = 2 := by
  have hfin : primeExpAntitoneFinset 2 = {1, 2} := by
    ext m
    simp only [mem_primeExpAntitoneFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨_, hm1, hm2⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨one_mem_primeExpAntitoneSet, le_rfl, by omega⟩
    · exact ⟨two_mem_primeExpAntitoneSet, by omega, le_rfl⟩
  rw [primeExpAntitoneCount_def, hfin]
  decide

/-- The counting function `primeExpAntitoneCount` is monotone. -/
theorem primeExpAntitoneCount_mono : Monotone primeExpAntitoneCount :=
  fun _ _ h ↦ Finset.card_le_card (primeExpAntitoneFinset_mono h)

/-- For `1 ≤ n`, `primeExpAntitoneCount n` is strictly positive. -/
theorem primeExpAntitoneCount_pos {n : ℕ} (hn : 1 ≤ n) : 0 < primeExpAntitoneCount n := by
  have h := primeExpAntitoneCount_mono hn
  rwa [primeExpAntitoneCount_one] at h

/-- For `2 ≤ n`, `primeExpAntitoneCount n` is at least `2`. -/
theorem two_le_primeExpAntitoneCount {n : ℕ} (hn : 2 ≤ n) : 2 ≤ primeExpAntitoneCount n := by
  simpa only [primeExpAntitoneCount_two] using primeExpAntitoneCount_mono hn

/-- Product $W(n) = \prod_{m \in \mathcal{Q} \cap [1, n]} m$ of all prime-exponent-antitone
integers up to `n`. -/
noncomputable def primeExpAntitoneProd (n : ℕ) : ℕ :=
  ∏ m ∈ primeExpAntitoneFinset n, m

/-- Unfolding formula for `primeExpAntitoneProd`. -/
theorem primeExpAntitoneProd_def (n : ℕ) :
    primeExpAntitoneProd n = ∏ m ∈ primeExpAntitoneFinset n, m := by
  rfl

@[simp]
theorem primeExpAntitoneProd_zero : primeExpAntitoneProd 0 = 1 := by
  simp [primeExpAntitoneProd_def]

@[simp]
theorem primeExpAntitoneProd_one : primeExpAntitoneProd 1 = 1 := by
  simp [primeExpAntitoneProd_def]

/-- For every `n`, the product `primeExpAntitoneProd n` is strictly positive. -/
theorem primeExpAntitoneProd_pos (n : ℕ) : 0 < primeExpAntitoneProd n :=
  Finset.prod_pos fun _ hm ↦ (mem_primeExpAntitoneFinset.mp hm).2.1

@[simp]
theorem primeExpAntitoneProd_ne_zero (n : ℕ) : primeExpAntitoneProd n ≠ 0 :=
  (primeExpAntitoneProd_pos n).ne'

/-- Upper bound $\log W(n) \le (\log n) Q(n)$ for every $n \ge 1$. -/
theorem log_primeExpAntitoneProd_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (primeExpAntitoneProd n : ℝ) ≤
      Real.log (n : ℝ) * (primeExpAntitoneCount n : ℝ) := by
  rw [← Real.exp_le_exp, Real.exp_log (Nat.cast_pos.mpr (primeExpAntitoneProd_pos n)),
    Real.exp_mul, Real.exp_log (Nat.cast_pos.mpr hn), Real.rpow_natCast]
  exact_mod_cast Finset.prod_le_pow_card (primeExpAntitoneFinset n) id n
    fun m hm ↦ (mem_primeExpAntitoneFinset.mp hm).2.2

/-- Lower bound $(\log x)(Q(n) - Q(\lfloor x \rfloor)) \le \log W(n)$ for any real cutoff
$x \ge 1$. -/
theorem log_primeExpAntitoneProd_ge_of_floor {n : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    Real.log x * ((primeExpAntitoneCount n : ℝ) - (primeExpAntitoneCount ⌊x⌋₊ : ℝ)) ≤
      Real.log (primeExpAntitoneProd n : ℝ) := by
  classical
  let S : Finset ℕ := primeExpAntitoneFinset n \ primeExpAntitoneFinset ⌊x⌋₊
  have hcard_nat : primeExpAntitoneCount n ≤ S.card + primeExpAntitoneCount ⌊x⌋₊ := by
    simpa only [primeExpAntitoneCount_def, S] using Finset.card_le_card_sdiff_add_card
  have hcard : (primeExpAntitoneCount n : ℝ) - (primeExpAntitoneCount ⌊x⌋₊ : ℝ) ≤ (S.card : ℝ) := by
    have hcast : (primeExpAntitoneCount n : ℝ) ≤
        (S.card : ℝ) + (primeExpAntitoneCount ⌊x⌋₊ : ℝ) := by exact_mod_cast hcard_nat
    linarith
  calc
    Real.log x * ((primeExpAntitoneCount n : ℝ) - (primeExpAntitoneCount ⌊x⌋₊ : ℝ))
        ≤ Real.log x * (S.card : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (Real.log_nonneg hx)
    _ = ∑ _m ∈ S, Real.log x := by simp [mul_comm]
    _ ≤ ∑ m ∈ S, Real.log (m : ℝ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [Finset.mem_sdiff, mem_primeExpAntitoneFinset, mem_primeExpAntitoneFinset] at hm
          have hxm : ⌊x⌋₊ < m := by
            by_contra hle
            exact hm.2 ⟨hm.1.1, hm.1.2.1, not_lt.mp hle⟩
          have hx_lt_m : x < (m : ℝ) := (Nat.floor_lt (by linarith)).mp hxm
          exact Real.log_le_log (by linarith) hx_lt_m.le
    _ ≤ ∑ m ∈ primeExpAntitoneFinset n, Real.log (m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun m hm _ ↦ ?_
          have hm1 : 1 ≤ m := (mem_primeExpAntitoneFinset.mp hm).2.1
          exact Real.log_nonneg (Nat.one_le_cast.mpr hm1)
    _ = Real.log (primeExpAntitoneProd n : ℝ) := by
          rw [primeExpAntitoneProd_def, Nat.cast_prod, Real.log_prod]
          intro m hm
          have hm1 : 1 ≤ m := (mem_primeExpAntitoneFinset.mp hm).2.1
          exact Nat.cast_ne_zero.mpr (by omega)

/-! ### Primorial recurrence for $W(n)$ and $\log W(n)$ -/

private lemma div_firstPrimesProd_pow_eq_zero_of_lt_right {n k s : ℕ}
    (hk : 1 ≤ k) (hns : n < s) :
    n / firstPrimesProd k ^ s = 0 := by
  apply Nat.div_eq_of_lt
  calc
    n < s := hns
    _ < 2 ^ s := s.lt_two_pow_self
    _ ≤ firstPrimesProd k ^ s := Nat.pow_le_pow_left (two_le_firstPrimesProd hk) s

private lemma div_firstPrimesProd_pow_eq_zero_of_lt_left {n k s : ℕ}
    (hnk : n < k) (hs : 1 ≤ s) :
    n / firstPrimesProd k ^ s = 0 := by
  apply Nat.div_eq_of_lt
  calc
    n < k := hnk
    _ < 2 ^ k := k.lt_two_pow_self
    _ ≤ firstPrimesProd k := two_pow_le_firstPrimesProd k
    _ = firstPrimesProd k ^ 1 := (pow_one _).symm
    _ ≤ firstPrimesProd k ^ s := Nat.pow_le_pow_right (firstPrimesProd_pos k) hs

/-- Summability of `s ↦ Q(n / ℓ_k ^ (s + 1))` on `ℕ` for every `k ≥ 1`, as all terms with `s ≥ n`
vanish. -/
theorem summable_primeExpAntitoneCount_div_pow_succ (n k : ℕ) (hk : 1 ≤ k) :
    Summable (fun s : ℕ ↦ primeExpAntitoneCount (n / firstPrimesProd k ^ (s + 1))) := by
  refine summable_of_ne_finset_zero (s := Finset.range n) fun s hs ↦ ?_
  rw [Finset.mem_range, not_lt] at hs
  rw [div_firstPrimesProd_pow_eq_zero_of_lt_right hk (by omega), primeExpAntitoneCount_zero]

/-- Summability of `s ↦ Q(n / ℓ_k ^ s)` over `{s : ℕ // 1 ≤ s}` for every `k ≥ 1`. -/
theorem summable_primeExpAntitoneCount_div_pow (n k : ℕ) (hk : 1 ≤ k) :
    Summable (fun s : {s : ℕ // 1 ≤ s} ↦
      primeExpAntitoneCount (n / firstPrimesProd k ^ s.1)) := by
  refine summable_of_ne_finset_zero (s := (Finset.Icc 1 n).subtype (fun s ↦ 1 ≤ s)) fun s hs ↦ ?_
  rw [Finset.mem_subtype, Finset.mem_Icc] at hs
  have hns : n < s.1 := by
    have := s.2
    omega
  rw [div_firstPrimesProd_pow_eq_zero_of_lt_right hk hns, primeExpAntitoneCount_zero]

/-- Summability of the inner real series `s ↦ log(ℓ_{k+1}) * Q(n / ℓ_{k+1} ^ (s + 1))`. -/
theorem summable_log_mul_primeExpAntitoneCount_div_pow_succ (n k : ℕ) :
    Summable (fun s : ℕ ↦
      Real.log (firstPrimesProd (k + 1) : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ)) := by
  refine summable_of_ne_finset_zero (s := Finset.range n) fun s hs ↦ ?_
  rw [Finset.mem_range, not_lt] at hs
  rw [div_firstPrimesProd_pow_eq_zero_of_lt_right (by omega) (by omega),
    primeExpAntitoneCount_zero, Nat.cast_zero, mul_zero]

/-- Summability of the outer real series `k ↦ ∑' s, log(ℓ_{k+1}) * Q(n / ℓ_{k+1} ^ (s + 1))`. -/
theorem summable_tsum_log_mul_primeExpAntitoneCount_div_pow_succ (n : ℕ) :
    Summable (fun k : ℕ ↦ ∑' s : ℕ,
      Real.log (firstPrimesProd (k + 1) : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ)) := by
  refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  convert tsum_zero with s
  rw [div_firstPrimesProd_pow_eq_zero_of_lt_left (by omega) (by omega),
    primeExpAntitoneCount_zero, Nat.cast_zero, mul_zero]

private lemma card_filter_le_primorialExp_eq (n : ℕ) {k s : ℕ} (hk : 1 ≤ k) :
    ((primeExpAntitoneFinset n).filter (fun m ↦ s ≤ primorialExp m k)).card =
      primeExpAntitoneCount (n / firstPrimesProd k ^ s) := by
  rw [primeExpAntitoneCount_def]
  symm
  refine Finset.card_bij (fun r _ ↦ firstPrimesProd k ^ s * r) ?_ ?_ ?_
  · intro r hr
    rw [mem_primeExpAntitoneFinset] at hr
    rw [Finset.mem_filter, mem_primeExpAntitoneFinset]
    have hmul_mem : firstPrimesProd k ^ s * r ∈ primeExpAntitoneSet :=
      mul_mem_primeExpAntitoneSet_of_mem hr.1 hk
    refine ⟨⟨hmul_mem, one_le_of_mem_primeExpAntitoneSet hmul_mem, ?_⟩, ?_⟩
    · have hmul := (Nat.le_div_iff_mul_le (Nat.pow_pos (firstPrimesProd_pos k))).mp hr.2.2
      rwa [mul_comm]
    · exact (le_primorialExp_iff_exists_mul hmul_mem hk).mpr ⟨r, hr.1, rfl⟩
  · intro r₁ _ r₂ _ heq
    exact Nat.mul_left_cancel (Nat.pow_pos (firstPrimesProd_pos k)) heq
  · intro m hm
    rw [Finset.mem_filter, mem_primeExpAntitoneFinset] at hm
    obtain ⟨r, hr, rfl⟩ := (le_primorialExp_iff_exists_mul hm.1.1 hk).mp hm.2
    refine ⟨r, mem_primeExpAntitoneFinset.mpr ⟨hr, one_le_of_mem_primeExpAntitoneSet hr, ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (firstPrimesProd_pos k)), mul_comm]
    exact hm.1.2.2

private lemma primorialExp_le_of_mem_primeExpAntitoneFinset {n m k : ℕ}
    (hm : m ∈ primeExpAntitoneFinset n) (hk : 1 ≤ k) :
    primorialExp m k ≤ n := by
  rw [mem_primeExpAntitoneFinset] at hm
  obtain ⟨r, hr, hmr⟩ :=
    (le_primorialExp_iff_exists_mul hm.1 hk).mp (le_refl (primorialExp m k))
  have hr1 : 1 ≤ r := one_le_of_mem_primeExpAntitoneSet hr
  have hpow : 2 ^ primorialExp m k ≤ m := by
    calc
      2 ^ primorialExp m k ≤ firstPrimesProd k ^ primorialExp m k :=
        Nat.pow_le_pow_left (two_le_firstPrimesProd hk) _
      _ ≤ firstPrimesProd k ^ primorialExp m k * r := Nat.le_mul_of_pos_right _ hr1
      _ = m := hmr.symm
  exact (Nat.lt_two_pow_self.le.trans hpow).trans hm.2.2

/-- Finite product recurrence $W(n) = \prod_{k=1}^{n} \ell_k^{\sum_{s=1}^{n} Q(n / \ell_k^s)}$. -/
theorem primeExpAntitoneProd_eq_prod_Icc (n : ℕ) :
    primeExpAntitoneProd n =
      ∏ k ∈ Finset.Icc 1 n, firstPrimesProd k ^
        (∑ s ∈ Finset.Icc 1 n, primeExpAntitoneCount (n / firstPrimesProd k ^ s)) := by
  classical
  rw [primeExpAntitoneProd_def]
  have hfactor : ∀ m ∈ primeExpAntitoneFinset n,
      m = ∏ k ∈ Finset.Icc 1 n, firstPrimesProd k ^ primorialExp m k := by
    intro m hm
    rw [mem_primeExpAntitoneFinset] at hm
    exact (prod_Icc_firstPrimesProd_pow_primorialExp hm.1 hm.2.2).symm
  rw [Finset.prod_congr rfl hfactor, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum_m : ∀ m ∈ primeExpAntitoneFinset n,
      primorialExp m k = ∑ s ∈ Finset.Icc 1 n, if s ≤ primorialExp m k then 1 else 0 := by
    intro m hm
    have hle : primorialExp m k ≤ n := primorialExp_le_of_mem_primeExpAntitoneFinset hm hk1
    rw [← Finset.card_filter]
    have hfilt : {s ∈ Finset.Icc 1 n | s ≤ primorialExp m k} = Finset.Icc 1 (primorialExp m k) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hsum_m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.card_filter, card_filter_le_primorialExp_eq n hk1]

/-- Multiplicative primorial recurrence
$W(n) = \prod_{k \ge 1} \ell_k^{\sum_{s \ge 1} Q(n / \ell_k^s)}$ with `finprod` and `tsum`. -/
theorem primeExpAntitoneProd_eq_finprod_pow_tsum (n : ℕ) :
    primeExpAntitoneProd n =
      ∏ᶠ k : {k : ℕ // 1 ≤ k},
        firstPrimesProd k.1 ^
          (∑' s : {s : ℕ // 1 ≤ s}, primeExpAntitoneCount (n / firstPrimesProd k.1 ^ s.1)) := by
  have htsum : ∀ k : {k : ℕ // 1 ≤ k},
      (∑' s : {s : ℕ // 1 ≤ s}, primeExpAntitoneCount (n / firstPrimesProd k.1 ^ s.1)) =
        ∑ s ∈ Finset.Icc 1 n, primeExpAntitoneCount (n / firstPrimesProd k.1 ^ s) := by
    intro k
    rw [tsum_eq_sum (s := (Finset.Icc 1 n).subtype (fun s ↦ 1 ≤ s))]
    · exact Finset.sum_subtype_of_mem
        (fun s ↦ primeExpAntitoneCount (n / firstPrimesProd k.1 ^ s))
        fun s hs ↦ (Finset.mem_Icc.mp hs).1
    · intro s hs
      rw [Finset.mem_subtype, Finset.mem_Icc] at hs
      have hns : n < s.1 := by
        have := s.2
        omega
      rw [div_firstPrimesProd_pow_eq_zero_of_lt_right k.2 hns, primeExpAntitoneCount_zero]
  simp_rw [htsum]
  rw [finprod_eq_prod_of_mulSupport_subset (s := (Finset.Icc 1 n).subtype (fun k ↦ 1 ≤ k))]
  · rw [Finset.prod_subtype_of_mem
      (fun k ↦ firstPrimesProd k ^
        (∑ s ∈ Finset.Icc 1 n, primeExpAntitoneCount (n / firstPrimesProd k ^ s)))
      fun k hk ↦ (Finset.mem_Icc.mp hk).1,
      primeExpAntitoneProd_eq_prod_Icc]
  · intro k hk
    rw [Function.mem_mulSupport] at hk
    rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_Icc]
    refine ⟨k.2, ?_⟩
    by_contra hnk
    apply hk
    have hzero : ∑ s ∈ Finset.Icc 1 n, primeExpAntitoneCount (n / firstPrimesProd k.1 ^ s) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [div_firstPrimesProd_pow_eq_zero_of_lt_left (not_le.mp hnk) (Finset.mem_Icc.mp hs).1,
        primeExpAntitoneCount_zero]
    rw [hzero, pow_zero]

/-- Multiplicative primorial recurrence
$W(n) = \prod_{k \ge 1} \ell_k^{\sum_{s \ge 1} Q(\lfloor n / \ell_k^s \rfloor)}$ written explicitly
with the real floor `⌊(n : ℝ) / (firstPrimesProd k : ℝ) ^ s⌋₊`. -/
theorem primeExpAntitoneProd_eq_finprod_pow_tsum_floor (n : ℕ) :
    primeExpAntitoneProd n =
      ∏ᶠ k : {k : ℕ // 1 ≤ k},
        firstPrimesProd k.1 ^
          (∑' s : {s : ℕ // 1 ≤ s},
            primeExpAntitoneCount ⌊(n : ℝ) / (firstPrimesProd k.1 : ℝ) ^ s.1⌋₊) := by
  simp_rw [← Nat.cast_pow, Nat.floor_div_eq_div]
  exact primeExpAntitoneProd_eq_finprod_pow_tsum n

/-- Finite double-sum identity for $\log W(n)$ over `1 ≤ k, s ≤ n`. -/
theorem log_primeExpAntitoneProd_eq_sum_Icc (n : ℕ) :
    Real.log (primeExpAntitoneProd n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        Real.log (firstPrimesProd k : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd k ^ s) : ℝ) := by
  rw [primeExpAntitoneProd_eq_prod_Icc, Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  rw [Real.log_prod fun k _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (firstPrimesProd_ne_zero k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.log_pow, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Infinite double-series identity
$\log W(n) = \sum_{k=0}^{\infty} \sum_{s=0}^{\infty} \log(\ell_{k+1}) Q(n / \ell_{k+1}^{s+1})$. -/
theorem log_primeExpAntitoneProd_eq_tsum (n : ℕ) :
    Real.log (primeExpAntitoneProd n : ℝ) =
      ∑' k : ℕ, ∑' s : ℕ,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ) := by
  have hinner : ∀ k : ℕ,
      (∑' s : ℕ, Real.log (firstPrimesProd (k + 1) : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ)) =
      ∑ s ∈ Finset.Icc 1 n,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ s) : ℝ) := by
    intro k
    rw [tsum_eq_sum (s := Finset.range n)]
    · rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
        (fun s ↦ Real.log (firstPrimesProd (k + 1) : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ s) : ℝ)) 0 n 1,
        zero_add, Finset.Ico_add_one_right_eq_Icc]
    · intro s hs
      rw [Finset.mem_range, not_lt] at hs
      rw [div_firstPrimesProd_pow_eq_zero_of_lt_right (by omega) (by omega),
        primeExpAntitoneCount_zero, Nat.cast_zero, mul_zero]
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.range n)]
  · rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
      (fun k ↦ ∑ s ∈ Finset.Icc 1 n, Real.log (firstPrimesProd k : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd k ^ s) : ℝ)) 0 n 1,
      zero_add, Finset.Ico_add_one_right_eq_Icc, log_primeExpAntitoneProd_eq_sum_Icc]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [div_firstPrimesProd_pow_eq_zero_of_lt_left (by omega) (Finset.mem_Icc.mp hs).1,
      primeExpAntitoneCount_zero, Nat.cast_zero, mul_zero]

/-! ### Elementary Chebyshev bounds and ceiling injection -/

private lemma one_half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 : ℝ) / 4) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 4)
    linarith
  have h2 : (9 : ℝ) / 16 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have hsq : ((3 : ℝ) / 4) ^ 2 ≤ (Real.exp (-(1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h1 2
    rw [← Real.exp_nat_mul] at hsq
    convert hsq using 2 <;> norm_num
  have h3 : Real.exp ((1 : ℝ) / 2) < 2 := by
    have hexp_pos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    have hinv : ((2 : ℝ))⁻¹ < (Real.exp ((1 : ℝ) / 2))⁻¹ := by
      rw [← Real.exp_neg]
      linarith
    exact (inv_lt_inv₀ (by norm_num) hexp_pos).mp hinv
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h3

private lemma sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
  have hs1 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x :=
    Real.sq_sqrt (Real.sqrt_nonneg x)
  calc
    (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
    _ = (Real.sqrt x) ^ 2 := by rw [hs1]
    _ = x := Real.sq_sqrt hx

private lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set y := Real.sqrt (Real.sqrt x)
  have hy0 : 0 < y := by positivity
  have hy4 : y ^ 4 = x := sqrt_sqrt_pow_four (by linarith)
  have hlog : Real.log x = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]
    norm_num
  have hly : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy0).trans (by linarith)
  linarith

/-- Elementary Chebyshev linear upper and lower bounds: there exist constants $0 < C_1 \le C_2$
such that $C_1 x \le \vartheta(x) \le C_2 x$ for every $x \ge 2$. -/
theorem exists_chebyshev_theta_linear_bounds :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ x : ℝ, 2 ≤ x → C₁ * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ C₂ * x := by
  let B : ℝ := (40 : ℝ) ^ 4
  let C₁ : ℝ := min (Chebyshev.theta 2 / B) (Real.log 2 / 4)
  let C₂ : ℝ := Real.log 4
  have hθ2 : 0 < Chebyshev.theta 2 := Chebyshev.theta_pos le_rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC₁_pos : 0 < C₁ := lt_min (by positivity) (by positivity)
  have hbounds : ∀ x : ℝ, 2 ≤ x → C₁ * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ C₂ * x := by
    intro x hx
    refine ⟨?_, Chebyshev.theta_le_log4_mul_x (by linarith)⟩
    rcases le_or_gt x B with hxB | hBx
    · calc
        C₁ * x ≤ (Chebyshev.theta 2 / B) * x :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ ≤ (Chebyshev.theta 2 / B) * B :=
          mul_le_mul_of_nonneg_left hxB (by positivity)
        _ = Chebyshev.theta 2 := div_mul_cancel₀ _ (by positivity)
        _ ≤ Chebyshev.theta x := Chebyshev.theta_mono hx
    · set y := Real.sqrt (Real.sqrt x)
      have hy_ge : 40 ≤ y := by
        have h1 : (40 : ℝ) ^ 2 ≤ Real.sqrt x :=
          Real.le_sqrt_of_sq_le (by
            have : (40 : ℝ) ^ 4 ≤ x := hBx.le
            linarith [show ((40 : ℝ) ^ 2) ^ 2 = (40 : ℝ) ^ 4 by ring])
        exact Real.le_sqrt_of_sq_le h1
      have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
      have hy4 : y ^ 4 = x := sqrt_sqrt_pow_four (by linarith)
      have hlogx : Real.log x ≤ 4 * y := log_le_four_mul_sqrt_sqrt (by linarith)
      have hlogx2 : Real.log (x + 2) ≤ 1 + 4 * y := by
        have hl2 : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        calc
          Real.log (x + 2) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + 4 * y := by linarith
      have hsqrt_log : 2 * Real.sqrt x * Real.log x ≤ 8 * y ^ 3 := by
        calc
          2 * Real.sqrt x * Real.log x ≤ 2 * y ^ 2 * (4 * y) := by
            rw [← hy2]
            exact mul_le_mul_of_nonneg_left hlogx (by positivity)
          _ = 8 * y ^ 3 := by ring
      have hθge := Chebyshev.theta_ge' (x := x) (by linarith)
      have hpoly : (Real.log 2 / 4) * x ≤
          (x - 1) * Real.log 2 - Real.log (x + 2) - 2 * Real.sqrt x * Real.log x := by
        have hl2_gt := one_half_lt_log_two
        have hy_pos : 0 < y := by linarith
        have hy3 : 40 * y ^ 3 ≤ y ^ 4 := by
          calc
            40 * y ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hy_ge (by positivity)
            _ = y ^ 4 := by ring
        have hy1_le_y3 : y ≤ y ^ 3 := by nlinarith [sq_nonneg y]
        have hy3_ge : (40 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy_ge 3
        have hstep1 : (Real.log 2 / 4) * y ^ 4 ≤
            (y ^ 4 - 1) * Real.log 2 - (1 + 4 * y) - 8 * y ^ 3 := by nlinarith
        calc
          (Real.log 2 / 4) * x = (Real.log 2 / 4) * y ^ 4 := by rw [hy4]
          _ ≤ (y ^ 4 - 1) * Real.log 2 - (1 + 4 * y) - 8 * y ^ 3 := hstep1
          _ = (x - 1) * Real.log 2 - (1 + 4 * y) - 8 * y ^ 3 := by rw [hy4]
          _ ≤ (x - 1) * Real.log 2 - Real.log (x + 2) - 2 * Real.sqrt x * Real.log x := by
            linarith [hlogx2, hsqrt_log]
      calc
        C₁ * x ≤ (Real.log 2 / 4) * x :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ ≤ Chebyshev.theta x := hpoly.trans hθge
  have hC₁C₂ : C₁ ≤ C₂ := by
    have h2 := hbounds 2 le_rfl
    linarith [h2.1, h2.2]
  exact ⟨C₁, C₂, hC₁_pos, hC₁C₂, hbounds⟩

private lemma mul_log_add_one_le_nth_prime {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log ((k : ℝ) + 1) ≤
      (2 * Real.log 4 + 4) * (Nat.nth Nat.Prime (k - 1) : ℝ) := by
  let p : ℕ := Nat.nth Nat.Prime (k - 1)
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (prime_nth_prime (k - 1)).two_le
  have hkp : k + 1 ≤ p := by have := add_two_le_nth_prime (k - 1); omega
  have hπp : p.primeCounting = k := by
    simp only [p, primeCounting_nth_prime, Nat.sub_add_cancel hk]
  have hpi_ub := Chebyshev.pi_le_log4_mul_div (x := (p : ℝ)) (by linarith)
  rw [floor_natCast, hπp, Real.log_sqrt (by linarith)] at hpi_ub
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hsqrt_logp : Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤ 4 * (p : ℝ) := by
    set y := Real.sqrt (Real.sqrt (p : ℝ))
    have hy1 : 1 ≤ y := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
    have hy2 : y ^ 2 = Real.sqrt (p : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hy4 : y ^ 4 = (p : ℝ) := sqrt_sqrt_pow_four (by linarith)
    have hlp : Real.log (p : ℝ) ≤ 4 * y := log_le_four_mul_sqrt_sqrt (by linarith)
    have hy34 : y ^ 3 ≤ y ^ 4 := by
      calc
        y ^ 3 = 1 * y ^ 3 := (one_mul _).symm
        _ ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hy1 (by positivity)
        _ = y ^ 4 := by ring
    calc
      Real.sqrt (p : ℝ) * Real.log (p : ℝ) ≤ y ^ 2 * (4 * y) := by
        rw [← hy2]
        exact mul_le_mul_of_nonneg_left hlp (by positivity)
      _ = 4 * y ^ 3 := by ring
      _ ≤ 4 * (p : ℝ) := by rw [← hy4]; linarith
  have hk_logp : (k : ℝ) * Real.log (p : ℝ) ≤ (2 * Real.log 4 + 4) * (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpi_ub hlogp_pos.le
    have hdiv : Real.log 4 * (p : ℝ) / (Real.log (p : ℝ) / 2) * Real.log (p : ℝ) =
        2 * Real.log 4 * (p : ℝ) := by field_simp [hlogp_pos.ne']
    linarith
  have hlog_kp : Real.log ((k : ℝ) + 1) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hkp)
  calc
    (k : ℝ) * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_kp (Nat.cast_nonneg k)
    _ ≤ (2 * Real.log 4 + 4) * (p : ℝ) := hk_logp

private lemma nth_prime_le_ceil_mul_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.nth Nat.Prime (k - 1) : ℝ) ≤
      (6 / Real.log 2) * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) := by
  let p : ℕ := Nat.nth Nat.Prime (k - 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (prime_nth_prime (k - 1)).two_le
  have hπp : p.primeCounting = k := by
    simp only [p, primeCounting_nth_prime, Nat.sub_add_cancel hk]
  have hk1_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  set u : ℝ := (k : ℝ) * Real.log ((k : ℝ) + 1)
  set g : ℝ := (⌈u⌉₊ : ℝ)
  have hu_le_g : u ≤ g := Nat.le_ceil u
  have hu_ge : Real.log 2 ≤ u := by
    have hlog_k1 : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log (by norm_num) (by linarith)
    calc
      Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
      _ ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) :=
        mul_le_mul hk1_real hlog_k1 hlog2_pos.le (by linarith)
  by_cases hp4 : 4 ≤ p
  · have hpi_lb := Chebyshev.pi_ge_of_four_le hp4
    rw [hπp] at hpi_lb
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hp_mul_log2 : (p : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (p : ℝ) :=
      (div_le_iff₀ hlogp_pos).mp hpi_lb
    set z : ℝ := Real.sqrt (p : ℝ)
    have hz_pos : 0 < z := Real.sqrt_pos.mpr (by linarith)
    have hz2 : z ^ 2 = (p : ℝ) := Real.sq_sqrt (by linarith)
    have hlogp_2z : Real.log (p : ℝ) ≤ 2 * z := by
      have hlz : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hz_pos).trans (by linarith)
      have hlog_sq : Real.log (p : ℝ) = 2 * Real.log z := by
        rw [← hz2, Real.log_pow]; norm_num
      linarith
    have hz_le_4k : z ≤ 4 * (k : ℝ) := by
      have h1 : z ^ 2 * Real.log 2 ≤ (k : ℝ) * (2 * z) := by
        rw [hz2]
        exact hp_mul_log2.trans (mul_le_mul_of_nonneg_left hlogp_2z (by linarith))
      have h2 : z * Real.log 2 ≤ 2 * (k : ℝ) := by nlinarith
      nlinarith [one_half_lt_log_two]
    have hp_le_pow6 : (p : ℝ) ≤ ((k : ℝ) + 1) ^ 6 := by
      have hp_le_16 : (p : ℝ) ≤ 16 * (k : ℝ) ^ 2 := by
        rw [← hz2]
        have hsq := pow_le_pow_left₀ hz_pos.le hz_le_4k 2
        linarith [show (4 * (k : ℝ)) ^ 2 = 16 * (k : ℝ) ^ 2 by ring]
      have h16 : (16 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := by
        calc
          (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ ((k : ℝ) + 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      have hk_sq : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc
        (p : ℝ) ≤ 16 * (k : ℝ) ^ 2 := hp_le_16
        _ ≤ ((k : ℝ) + 1) ^ 4 * ((k : ℝ) + 1) ^ 2 :=
          mul_le_mul h16 hk_sq (by positivity) (by positivity)
        _ = ((k : ℝ) + 1) ^ 6 := by ring
    have hlogp_6 : Real.log (p : ℝ) ≤ 6 * Real.log ((k : ℝ) + 1) := by
      calc
        Real.log (p : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ 6) :=
          Real.log_le_log (by linarith) hp_le_pow6
        _ = 6 * Real.log ((k : ℝ) + 1) := by rw [Real.log_pow]; norm_num
    have hp_u : (p : ℝ) * Real.log 2 ≤ 6 * u := by
      calc
        (p : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (p : ℝ) := hp_mul_log2
        _ ≤ (k : ℝ) * (6 * Real.log ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlogp_6 (by linarith)
        _ = 6 * u := by ring
    calc
      (p : ℝ) ≤ 6 * u / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hp_u
      _ = (6 / Real.log 2) * u := by ring
      _ ≤ (6 / Real.log 2) * g := mul_le_mul_of_nonneg_left hu_le_g (by positivity)
  · have hp_lt4 : (p : ℝ) ≤ 4 := by exact_mod_cast (not_le.mp hp4).le
    calc
      (p : ℝ) ≤ 4 := hp_lt4
      _ ≤ (6 / Real.log 2) * Real.log 2 := by rw [div_mul_cancel₀ _ hlog2_pos.ne']; norm_num
      _ ≤ (6 / Real.log 2) * u := mul_le_mul_of_nonneg_left hu_ge (by positivity)
      _ ≤ (6 / Real.log 2) * g := mul_le_mul_of_nonneg_left hu_le_g (by positivity)

/-- Elementary linear comparison between $\log \ell_k$ and $\lceil k \log(k + 1) \rceil$ for all
$k \ge 1$. -/
theorem exists_log_firstPrimesProd_ceil_bounds :
    ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧
      ∀ k : ℕ, 1 ≤ k →
        α * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) ≤ Real.log (firstPrimesProd k : ℝ) ∧
          Real.log (firstPrimesProd k : ℝ) ≤ β * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) := by
  obtain ⟨C₁, C₂, hC₁_pos, _, hθ⟩ := exists_chebyshev_theta_linear_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let D : ℝ := (1 + (Real.log 2)⁻¹) * (2 * Real.log 4 + 4)
  have hD_pos : 0 < D := by positivity
  let α : ℝ := C₁ / D
  let β : ℝ := C₂ * (6 / Real.log 2)
  have hα_pos : 0 < α := _root_.div_pos hC₁_pos hD_pos
  have hbounds : ∀ k : ℕ, 1 ≤ k →
      α * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) ≤ Real.log (firstPrimesProd k : ℝ) ∧
        Real.log (firstPrimesProd k : ℝ) ≤ β * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) := by
    intro k hk
    let p : ℕ := Nat.nth Nat.Prime (k - 1)
    have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast (prime_nth_prime (k - 1)).two_le
    have hθp := hθ (p : ℝ) hp2
    set u : ℝ := (k : ℝ) * Real.log ((k : ℝ) + 1)
    set g : ℝ := (⌈u⌉₊ : ℝ)
    have hk1_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hu_ge : Real.log 2 ≤ u := by
      have hlog_k1 : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      calc
        Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
        _ ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) :=
          mul_le_mul hk1_real hlog_k1 hlog2_pos.le (by linarith)
    have hg_le_Dp : g ≤ D * (p : ℝ) := by
      have hceil : g < u + 1 := Nat.ceil_lt_add_one (by linarith)
      have hone : 1 ≤ (Real.log 2)⁻¹ * u := by
        rw [inv_mul_eq_div, one_le_div hlog2_pos]
        exact hu_ge
      calc
        g ≤ (1 + (Real.log 2)⁻¹) * u := by linarith
        _ ≤ (1 + (Real.log 2)⁻¹) * ((2 * Real.log 4 + 4) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_log_add_one_le_nth_prime hk) (by positivity)
        _ = D * (p : ℝ) := by ring
    rw [log_firstPrimesProd_eq_theta_nth hk]
    refine ⟨?_, ?_⟩
    · calc
        α * g = C₁ * (g / D) := by ring
        _ ≤ C₁ * (p : ℝ) := mul_le_mul_of_nonneg_left
          ((div_le_iff₀' hD_pos).mpr hg_le_Dp) hC₁_pos.le
        _ ≤ Chebyshev.theta (p : ℝ) := hθp.1
    · calc
        Chebyshev.theta (p : ℝ) ≤ C₂ * (p : ℝ) := hθp.2
        _ ≤ C₂ * ((6 / Real.log 2) * g) :=
          mul_le_mul_of_nonneg_left (nth_prime_le_ceil_mul_log_add_one hk)
            (by linarith [hC₁_pos, hθ 2 le_rfl])
        _ = β * g := by ring
  have hαβ : α ≤ β := by
    have h1 := hbounds 1 le_rfl
    have hg1_pos : (0 : ℝ) < (⌈((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) + 1)⌉₊ : ℝ) := by
      norm_cast
      exact Nat.ceil_pos.mpr (by norm_num; exact hlog2_pos)
    exact le_of_mul_le_mul_right (h1.1.trans h1.2) hg1_pos
  exact ⟨α, β, hα_pos, hαβ, hbounds⟩

/-- For every `k ≥ 1`, `k ≤ ⌈k * log(k + 1)⌉₊`. -/
theorem self_le_ceil_mul_log_add_one {k : ℕ} (hk : 1 ≤ k) :
    k ≤ ⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ := by
  have hl2 := one_half_lt_log_two
  obtain rfl | rfl | hk3 : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  · exact Nat.ceil_pos.mpr (by norm_num; linarith)
  · have hgt1 : ((1 : ℕ) : ℝ) < (2 : ℝ) * Real.log ((2 : ℝ) + 1) := by
      have hl23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
      norm_num
      linarith
    exact Nat.lt_ceil.mpr hgt1
  · have hlog4 : (1 : ℝ) < Real.log ((k : ℝ) + 1) := by
      have hk4 : (4 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      linarith [Real.log_le_log (by norm_num) hk4, log_four_eq_two_mul_log_two]
    have hkle : (k : ℝ) ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg k) hlog4.le
    exact Nat.cast_le.mp (hkle.trans (Nat.le_ceil _))

/-- The sequence `k ↦ ⌈k * log(k + 1)⌉₊` is strictly increasing on `Set.Ici 1`. -/
theorem ceil_mul_log_add_one_strictMonoOn :
    StrictMonoOn (fun k : ℕ ↦ ⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊) (Set.Ici 1) := by
  have hl2 := one_half_lt_log_two
  refine (strictMono_nat_of_lt_succ fun k ↦ ?_).strictMonoOn (Set.Ici 1)
  obtain rfl | rfl | hk2 : k = 0 ∨ k = 1 ∨ 2 ≤ k := by omega
  · simp only [Nat.cast_zero, zero_mul, Nat.ceil_zero, zero_add, Nat.cast_one, one_mul]
    exact Nat.ceil_pos.mpr (by norm_num; linarith)
  · have hc1 : ⌈((1 : ℕ) : ℝ) * Real.log (((1 : ℕ) : ℝ) + 1)⌉₊ ≤ 1 := by
      refine Nat.ceil_le.mpr ?_
      norm_num
      exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hc2 : 2 ≤ ⌈((1 + 1 : ℕ) : ℝ) * Real.log (((1 + 1 : ℕ) : ℝ) + 1)⌉₊ :=
      self_le_ceil_mul_log_add_one (k := 2) (by omega)
    exact lt_of_le_of_lt hc1 (by omega)
  · have hk2_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hlog_k2 : (1 : ℝ) < Real.log ((k : ℝ) + 2) :=
      by linarith [Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (k : ℝ) + 2 by linarith),
        log_four_eq_two_mul_log_two]
    have hlog_mono : Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have ha_nonneg : 0 ≤ (k : ℝ) * Real.log ((k : ℝ) + 1) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    have hceil_lt : (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) <
        (k : ℝ) * Real.log ((k : ℝ) + 1) + 1 := Nat.ceil_lt_add_one ha_nonneg
    have hgap : (k : ℝ) * Real.log ((k : ℝ) + 1) + 1 <
        ((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      have hkmul : (k : ℝ) * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * Real.log ((k : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hlog_mono (by linarith)
      linarith
    exact Nat.cast_lt.mp ((hceil_lt.trans hgap).trans_le (Nat.le_ceil _))

end Papers.arxiv_2207_09410
