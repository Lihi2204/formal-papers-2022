module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Kalyabin, "Remainder in Modified
   Mertens Formula and Ramanujan Inequality", arXiv:2201.02663 (v1),
   https://arxiv.org/abs/2201.02663. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AbundancyEulerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PrimeLogError
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Canonical Prime-Index Factorizations and Prime-Power Reciprocal Tails

This module formalizes the multiplicative preliminaries of Section 1 and the prime-power reciprocal
tail analysis of Section 2 (Proposition 2) from Gennadiy Kalyabin, *Remainder in the Modified
Mertens Formula and Ramanujan Inequality* (`arXiv:2201.02663v1`):

* the harmonic limit representation $\gamma = \lim_{n \to \infty} (\sum_{k=1}^n 1 / k - \log n)$ of
  the Euler–Mascheroni constant;
* canonical prime-index factorization $N = \prod_{j=0}^k p_j^{v_{p_j}(N)}$ with $v_{p_k}(N) > 0$
  up to the unique prime index $k$ of the greatest prime factor $p_k = \mathrm{gpf}(N)$ of any
  integer $N > 1$ (indexed from $p_0 = 2$ via `Nat.nth Nat.Prime`), uniqueness of $(k, \alpha)$,
  and the geometric-sum and rational-quotient product formulas for the divisor-sum function
  $\sigma_1(N)$;
* the threshold $X_\lambda = \exp(\max(1, 2 / (\lambda - 1)))$, the prime-power reciprocal tail
  series $Y(x, \lambda) = \sum_{p > x} p^{-\lambda}$, the comparison integral
  $J(x, \lambda) = \int_x^\infty (t^\lambda \log t)^{-1}\,dt$, and the relative remainder
  $\delta(x, \lambda)$ satisfying
  $Y(x, \lambda) = (1 + \delta(x, \lambda)) / ((\lambda - 1) x^{\lambda - 1} \log x)$;
* the exact integration-by-parts identity and two-sided asymptotic bounds for $J(x, \lambda)$, the
  Stieltjes–Abel difference estimate between $Y(x, \lambda)$ and $J(x, \lambda)$ via Chebyshev's
  $\theta$-error bound, the uniform remainder bound
  $|\delta(x, \lambda)| < C_1 \lambda^2 / ((\lambda - 1) \log x)$ for all $\lambda > 1$ and
  $x > X_\lambda$ together with its specialization $|\delta(x, \lambda)| < C_1 / ((\lambda - 1)
  \log x)$ on any bounded exponent interval $1 < \lambda \le \Lambda$, and concrete counterexamples
  clarifying the two statement discrepancies in Proposition 2 of `arXiv:2201.02663v1`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2201_02663`:
* Harmonic Euler–Mascheroni limit:
  `tendsto_sum_range_one_div_nat_succ_sub_log_eulerMascheroniConstant`,
  `tendsto_sum_Icc_one_div_sub_log_eulerMascheroniConstant`.
* Canonical prime-index factorization and $\sigma_1$ products:
  `existsUnique_nth_prime_eq_greatestPrimeFactor`,
  `eq_prod_range_nth_prime_pow_factorization`,
  `factorization_nth_prime_pos_of_greatestPrimeFactor_eq`,
  `greatestPrimeFactor_and_factorization_eq_of_eq_prod_range_nth_prime`,
  `sigma_one_eq_prod_range_sum_nth_prime_pow`,
  `cast_sigma_one_eq_prod_range_nth_prime_pow_sub_div`.
* Prime-power reciprocal tail $Y(x, \lambda)$, comparison integral $J(x, \lambda)$, and remainder
  $\delta(x, \lambda)$:
  `primePowTailThreshold`, `primePowTailSum`,
  `primePowTailIntegral`, `primePowTailDelta`,
  `primePowTailSum_eq_one_add_delta_div`,
  `sub_primePowTailIntegral_pos`, `sub_primePowTailIntegral_lt_two_div`,
  `abs_primePowTailIntegral_sub_lt`,
  `exists_abs_primePowTailSum_sub_primePowTailIntegral_le`,
  `exists_abs_primePowTailDelta_lt_mul_sq_div`,
  `exists_abs_primePowTailDelta_lt_div_of_le`,
  `primePowTailIntegral_eight_two_sub_neg`,
  `tendsto_primePowTailDelta_four_atTop`,
  `not_exists_forall_abs_primePowTailDelta_lt_div`.

## Source correspondence

* `arXiv:2201.02663v1`, Section 1, `(1.1)`:
  `tendsto_sum_range_one_div_nat_succ_sub_log_eulerMascheroniConstant`,
  `tendsto_sum_Icc_one_div_sub_log_eulerMascheroniConstant`.
* `arXiv:2201.02663v1`, Section 1, `(1.3)`:
  `existsUnique_nth_prime_eq_greatestPrimeFactor`,
  `eq_prod_range_nth_prime_pow_factorization`,
  `factorization_nth_prime_pos_of_greatestPrimeFactor_eq`,
  `greatestPrimeFactor_and_factorization_eq_of_eq_prod_range_nth_prime`.
* `arXiv:2201.02663v1`, Section 1, `(1.4)`:
  `sigma_one_eq_prod_range_sum_nth_prime_pow`,
  `cast_sigma_one_eq_prod_range_nth_prime_pow_sub_div`.
* `arXiv:2201.02663v1`, Section 2, Proposition 2, `(2.2)`–`(2.6)`:
  `primePowTailThreshold`, `primePowTailThreshold_def`,
  `exp_one_le_primePowTailThreshold`, `one_lt_primePowTailThreshold`,
  `log_pos`, `inv_mul_log_lt_half`,
  `primePowTailSum`, `primePowTailSum_def`,
  `summable_primePowTailTerm`, `primePowTailSum_pos`,
  `primePowTailIntegral`, `primePowTailIntegral_def`,
  `integrableOn_primePowTailIntegral`,
  `mul_primePowTailIntegral_add_integral_eq`,
  `sub_primePowTailIntegral_pos`, `sub_primePowTailIntegral_lt`,
  `sub_primePowTailIntegral_lt_two_div`,
  `abs_primePowTailIntegral_sub_lt`,
  `primePowTailIntegral_eight_two_sub_neg`,
  `primePowTailDelta`, `primePowTailDelta_def`,
  `primePowTailSum_eq_one_add_delta_div`,
  `tendsto_primePowTailDelta_four_atTop`,
  `not_exists_forall_abs_primePowTailDelta_lt_div`,
  `exists_abs_primePowTailSum_sub_primePowTailIntegral_le`,
  `exists_abs_primePowTailDelta_lt_mul_sq_div`,
  `exists_abs_primePowTailDelta_lt_div_of_le`.

## Formalization Notes

Two minor statement discrepancies occur in Proposition 2 of `arXiv:2201.02663v1` (Section 2,
pp. 3–4; see `README.md#formalization-notes`):

1. **Sign of $J(x, \lambda) - \bigl((\lambda - 1) x^{\lambda - 1} \log x\bigr)^{-1}$ in `(2.5)`**:
   Rearranging `(2.4)` ($J = -x^{1 - \lambda} (\log x)^{-1} + \lambda J + \beta J (\log x)^{-1}$)
   gives $J(x, \lambda) = \bigl((\lambda - 1) x^{\lambda - 1} \log x \cdot (1 + \beta /
   ((\lambda - 1) \log x))\bigr)^{-1}$ with a plus sign rather than the minus sign printed before
   `(2.5)`. Consequently, $J(x, \lambda) < \bigl((\lambda - 1) x^{\lambda - 1} \log x\bigr)^{-1}$
   for every $\lambda > 1$ and $x > 1$ (`primePowTailIntegral_eight_two_sub_neg` gives
   a concrete witness at $\lambda = 2$, $x = 8 > X_2$), while the negated difference satisfies
   $0 < \bigl((\lambda - 1) x^{\lambda - 1} \log x\bigr)^{-1} - J(x, \lambda) < 2 / ((\lambda - 1)^2
   x^{\lambda - 1} (\log x)^2)$ (`sub_primePowTailIntegral_pos`,
   `sub_primePowTailIntegral_lt_two_div`), preserving the absolute-value bound
   `abs_primePowTailIntegral_sub_lt`.
2. **Dependence on $\lambda$ in `(2.6)` and `(2.2)` as $\lambda \to \infty$**:
   In `(2.6)`, bounding $\int_x^\infty |\theta(t) - t| (\lambda \log t + 1) t^{-\lambda - 1}
   (\log t)^{-2}\,dt$ via $|\theta(t) - t| \le C_0 t / \log t$ retains a factor $\lambda$
   multiplying $J(x, \lambda) / \log x$
   (`exists_abs_primePowTailSum_sub_primePowTailIntegral_le`).
   For fixed $x = 4$ and $\lambda \ge 3$, one has $X_\lambda = e < 4$ and
   $\lim_{\lambda \to \infty} \delta(4, \lambda) = -1$
   (`tendsto_primePowTailDelta_four_atTop`), whereas $C_1 / ((\lambda - 1) \log 4) \to
   0$, so no single constant $C_1$ independent of $\lambda$ satisfies `(2.2)` for all $\lambda > 1$
   and $x > X_\lambda$ (`not_exists_forall_abs_primePowTailDelta_lt_div`). Retaining
   the polynomial factor yields the uniform bound
   $|\delta(x, \lambda)| < C_1 \lambda^2 / ((\lambda - 1) \log x)$ for all $\lambda > 1$ and
   $x > X_\lambda$ (`exists_abs_primePowTailDelta_lt_mul_sq_div`), and hence the
   printed bound $|\delta(x, \lambda)| < C_1 / ((\lambda - 1) \log x)$ on every bounded exponent
   range $1 < \lambda \le \Lambda$ (`exists_abs_primePowTailDelta_lt_div_of_le`).
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped ArithmeticFunction.sigma Topology

namespace Papers.arxiv_2201_02663

/-! ### Section 1 Preliminaries: Harmonic Limit and Canonical Prime-Index Factorization -/

/-- The harmonic-logarithmic difference $\sum_{k=0}^{n-1} 1 / (k + 1) - \log n$ converges to the
Euler–Mascheroni constant $\gamma$ as $n \to \infty$. -/
theorem tendsto_sum_range_one_div_nat_succ_sub_log_eulerMascheroniConstant :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - Real.log (n : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun n ↦ ?_
  simp [harmonic, one_div]

/-- The harmonic-logarithmic difference $\sum_{k=1}^n 1 / k - \log n$ converges to the
Euler–Mascheroni constant $\gamma$ as $n \to \infty$. -/
theorem tendsto_sum_Icc_one_div_sub_log_eulerMascheroniConstant :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, (1 : ℝ) / (k : ℝ)) - Real.log (n : ℝ))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  refine tendsto_sum_range_one_div_nat_succ_sub_log_eulerMascheroniConstant.congr fun n ↦ ?_
  congr 1
  have hbij : ∑ k ∈ range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
      ∑ m ∈ Ico 1 (n + 1), (1 : ℝ) / (m : ℝ) := by
    have h := (Finset.sum_Ico_eq_sum_range (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) 1 (n + 1)).symm
    rw [Nat.add_sub_cancel] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]).trans h
  have hIco : Ico 1 (n + 1) = Icc 1 n := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hbij, hIco]

section CanonicalPrimeIndexFactorization

/-- Helper rewriting a product over the first `k + 1` primes as a product over `N.primeFactors`
whenever `N.greatestPrimeFactor = Nat.nth Nat.Prime k` and the factor is `1` at primes not dividing
`N`. -/
private lemma prod_range_nth_prime_eq_prod_primeFactors {M : Type*} [CommMonoid M]
    {N k : ℕ} (hk : N.greatestPrimeFactor = Nat.nth Nat.Prime k)
    (f : ℕ → M) (hf : ∀ p : ℕ, p.Prime → N.factorization p = 0 → f p = 1) :
    (∏ j ∈ range (k + 1), f (Nat.nth Nat.Prime j)) = ∏ p ∈ N.primeFactors, f p := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  rw [← Finset.prod_image (f := f) (g := Nat.nth Nat.Prime) (fun a _ b _ hab ↦ hmono.injective hab)]
  symm
  refine Finset.prod_subset (fun p hp ↦ ?_) (fun p hp hp_not ↦ ?_)
  · have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : p ≤ Nat.nth Nat.Prime k := hk ▸ Nat.le_greatestPrimeFactor_of_mem_primeFactors hp
    rw [← Nat.nth_count hpr, hmono.le_iff_le] at hle
    exact Finset.mem_image.mpr ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr (by omega),
      Nat.nth_count hpr⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact hf (Nat.nth Nat.Prime j) (Nat.prime_nth_prime j) (Finsupp.notMem_support_iff.mp
      (by rwa [Nat.support_factorization]))

/-- For every integer $N > 1$, there exists a unique index $k \in \mathbb{N}$ such that the $k$-th
prime $p_k$ equals the greatest prime factor of $N$. -/
theorem existsUnique_nth_prime_eq_greatestPrimeFactor {N : ℕ} (hN : 1 < N) :
    ∃! k : ℕ, Nat.nth Nat.Prime k = N.greatestPrimeFactor := by
  have hpr : N.greatestPrimeFactor.Prime := Nat.greatestPrimeFactor_prime (by omega)
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime N.greatestPrimeFactor, Nat.nth_count hpr, fun j hj ↦ ?_⟩
  exact hmono.injective (hj.trans (Nat.nth_count hpr).symm)

/-- For every integer $N > 1$ whose greatest prime factor is $p_k$, $N$ equals the canonical
prime-index product $\prod_{j=0}^k p_j^{v_{p_j}(N)}$. -/
theorem eq_prod_range_nth_prime_pow_factorization {N k : ℕ} (hN : 1 < N)
    (hk : N.greatestPrimeFactor = Nat.nth Nat.Prime k) :
    N = ∏ j ∈ range (k + 1), (Nat.nth Nat.Prime j) ^ (N.factorization (Nat.nth Nat.Prime j)) := by
  rw [prod_range_nth_prime_eq_prod_primeFactors hk (fun p ↦ p ^ N.factorization p)
    (fun p _ hp0 ↦ by simp [hp0])]
  symm
  simpa [Finsupp.prod, Nat.support_factorization] using
    Nat.prod_factorization_pow_eq_self (by omega)

/-- For every integer $N > 1$ whose greatest prime factor is $p_k$, the exponent $v_{p_k}(N)$ of
$p_k$ in the prime factorization of $N$ is strictly positive. -/
theorem factorization_nth_prime_pos_of_greatestPrimeFactor_eq {N k : ℕ} (hN : 1 < N)
    (hk : N.greatestPrimeFactor = Nat.nth Nat.Prime k) :
    0 < N.factorization (Nat.nth Nat.Prime k) := by
  rw [← hk]
  exact Nat.Prime.factorization_pos_of_dvd (Nat.greatestPrimeFactor_prime (by omega)) (by omega)
    (Nat.greatestPrimeFactor_dvd (by omega))

/-- Uniqueness of the canonical prime-index factorization: if $N = \prod_{j=0}^k p_j^{\alpha_j}$
with $\alpha_k > 0$, then $p_k$ is the greatest prime factor of $N$ and $\alpha_j = v_{p_j}(N)$ for
every $0 \le j \le k$. -/
theorem greatestPrimeFactor_and_factorization_eq_of_eq_prod_range_nth_prime
    {N k : ℕ} {α : ℕ → ℕ} (hα : 0 < α k)
    (hN : N = ∏ j ∈ range (k + 1), (Nat.nth Nat.Prime j) ^ (α j)) :
    N.greatestPrimeFactor = Nat.nth Nat.Prime k ∧
      ∀ j ∈ range (k + 1), α j = N.factorization (Nat.nth Nat.Prime j) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hN_pos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos fun j _ ↦ pow_pos (Nat.prime_nth_prime j).pos (α j)
  have hpk_dvd : Nat.nth Nat.Prime k ∣ N := by
    rw [hN]
    refine dvd_trans (dvd_pow_self _ hα.ne') ?_
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hN_ge2 : 2 ≤ N := le_trans (Nat.prime_nth_prime k).two_le (Nat.le_of_dvd hN_pos hpk_dvd)
  have hfact : ∀ j ∈ range (k + 1), N.factorization (Nat.nth Nat.Prime j) = α j := by
    intro j hj
    rw [hN, Nat.factorization_prod (fun i _ ↦ (pow_pos (Nat.prime_nth_prime i).pos (α i)).ne'),
      Finset.sum_apply']
    rw [Finset.sum_eq_single j]
    · simp [(Nat.prime_nth_prime j).factorization_pow]
    · intro i _ hij
      have hpne : Nat.nth Nat.Prime i ≠ Nat.nth Nat.Prime j := fun h ↦ hij (hmono.injective h)
      simp [(Nat.prime_nth_prime i).factorization_pow, hpne]
    · intro hj_not; exact absurd hj hj_not
  refine ⟨?_, fun j hj ↦ (hfact j hj).symm⟩
  rw [Nat.greatestPrimeFactor_eq_iff hN_ge2]
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_nth_prime k, hpk_dvd, hN_pos.ne'⟩, fun q hq ↦ ?_⟩
  have hq_ne : N.factorization q ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  rw [hN, Nat.factorization_prod (fun i _ ↦ (pow_pos (Nat.prime_nth_prime i).pos (α i)).ne'),
    Finset.sum_apply'] at hq_ne
  obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq_ne
  rw [(Nat.prime_nth_prime j).factorization_pow] at hj_ne
  have hq_eq : Nat.nth Nat.Prime j = q := by
    by_contra hne
    exact hj_ne (Finsupp.single_eq_of_ne (Ne.symm hne))
  rw [← hq_eq, hmono.le_iff_le]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- For every integer $N > 1$ whose greatest prime factor is $p_k$, the sum-of-divisors function
$\sigma_1(N)$ factors as $\prod_{j=0}^k \sum_{m=0}^{v_{p_j}(N)} p_j^m$. -/
theorem sigma_one_eq_prod_range_sum_nth_prime_pow {N k : ℕ} (hN : 1 < N)
    (hk : N.greatestPrimeFactor = Nat.nth Nat.Prime k) :
    σ 1 N = ∏ j ∈ range (k + 1),
      (∑ m ∈ range (N.factorization (Nat.nth Nat.Prime j) + 1), (Nat.nth Nat.Prime j) ^ m) := by
  rw [prod_range_nth_prime_eq_prod_primeFactors hk
    (fun p ↦ ∑ m ∈ range (N.factorization p + 1), p ^ m) (fun p _ hp0 ↦ by simp [hp0]),
    Nat.sigma_one_eq_prod_primeFactors (by omega)]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_prime_pow hpr]

/-- For every integer $N > 1$ whose greatest prime factor is $p_k$, the real cast of $\sigma_1(N)$
equals $\prod_{j=0}^k (p_j^{v_{p_j}(N) + 1} - 1) / (p_j - 1)$. -/
theorem cast_sigma_one_eq_prod_range_nth_prime_pow_sub_div {N k : ℕ} (hN : 1 < N)
    (hk : N.greatestPrimeFactor = Nat.nth Nat.Prime k) :
    (σ 1 N : ℝ) = ∏ j ∈ range (k + 1),
      (((Nat.nth Nat.Prime j : ℝ) ^ (N.factorization (Nat.nth Nat.Prime j) + 1) - 1) /
        ((Nat.nth Nat.Prime j : ℝ) - 1)) := by
  rw [prod_range_nth_prime_eq_prod_primeFactors hk
    (fun p ↦ (((p : ℝ) ^ (N.factorization p + 1) - 1) / ((p : ℝ) - 1)))
    (fun p hpr hp0 ↦ by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpr.two_le
        linarith
      simp [hp0, div_self hp1]),
    Nat.sigma_one_eq_prod_primeFactors (by omega), Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpr.two_le
  have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
  have hmul := congrArg (Nat.cast (R := ℝ))
    (Nat.mul_pred_sigma_one_prime_pow hpr (N.factorization p))
  have hone_le_pow : 1 ≤ p ^ (N.factorization p + 1) := Nat.one_le_pow _ _ hpr.pos
  rw [Nat.cast_mul, Nat.cast_sub hpr.one_lt.le, Nat.cast_sub hone_le_pow, Nat.cast_pow,
    Nat.cast_one] at hmul
  rw [eq_div_iff hp_sub]
  linarith

end CanonicalPrimeIndexFactorization

/-! ### Section 2 Proposition 2: Prime-Power Reciprocal Tail $Y(x, \lambda)$ -/

section ThresholdAndDefs

/-- The cutoff threshold $X_\lambda := \exp(\max(1, 2 / (\lambda - 1)))$ for prime-power
reciprocal tail estimates ($\lambda > 1$). -/
noncomputable def primePowTailThreshold (lam : ℝ) : ℝ :=
  Real.exp (max 1 (2 / (lam - 1)))

/-- Definitional unfolding of `EulerProduct.primePowTailThreshold`. -/
theorem primePowTailThreshold_def (lam : ℝ) :
    primePowTailThreshold lam = Real.exp (max 1 (2 / (lam - 1))) := rfl

@[simp]
theorem primePowTailThreshold_pos (lam : ℝ) : 0 < primePowTailThreshold lam :=
  Real.exp_pos _

/-- For every $\lambda \in \mathbb{R}$, $e \le X_\lambda$. -/
theorem exp_one_le_primePowTailThreshold (lam : ℝ) :
    Real.exp 1 ≤ primePowTailThreshold lam :=
  Real.exp_le_exp.mpr (le_max_left _ _)

/-- For every $\lambda \in \mathbb{R}$, $2 < X_\lambda$. -/
theorem two_lt_primePowTailThreshold (lam : ℝ) : 2 < primePowTailThreshold lam := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  exact h2.trans_le (exp_one_le_primePowTailThreshold lam)

/-- For every $\lambda \in \mathbb{R}$, $1 < X_\lambda$. -/
theorem one_lt_primePowTailThreshold (lam : ℝ) : 1 < primePowTailThreshold lam := by
  linarith [two_lt_primePowTailThreshold lam]

/-- For every $\lambda \ge 3$, $2 / (\lambda - 1) \le 1$, so $X_\lambda = e$. -/
theorem primePowTailThreshold_eq_exp_one_of_three_le {lam : ℝ} (hlam : 3 ≤ lam) :
    primePowTailThreshold lam = Real.exp 1 := by
  rw [primePowTailThreshold_def, max_eq_left]
  rw [div_le_one (by linarith)]
  linarith

@[simp]
theorem primePowTailThreshold_two : primePowTailThreshold 2 = Real.exp 2 := by
  rw [primePowTailThreshold_def]
  norm_num

@[simp]
theorem primePowTailThreshold_three : primePowTailThreshold 3 = Real.exp 1 :=
  primePowTailThreshold_eq_exp_one_of_three_le le_rfl

/-- Whenever $x > X_\lambda$, $\log x > 1$. -/
theorem one_lt_log_of_primePowTailThreshold_lt {lam x : ℝ}
    (hx : primePowTailThreshold lam < x) : 1 < Real.log x := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) ((exp_one_le_primePowTailThreshold lam).trans_lt hx)

/-- Whenever $x > X_\lambda$, $\log x > 0$. -/
theorem log_pos {lam x : ℝ} (hx : primePowTailThreshold lam < x) : 0 < Real.log x :=
  zero_lt_one.trans (one_lt_log_of_primePowTailThreshold_lt hx)

/-- For $\lambda > 1$ and $x > X_\lambda$, one has $1 / ((\lambda - 1) \log x) < 1 / 2$. -/
theorem inv_mul_log_lt_half {lam x : ℝ} (hlam : 1 < lam)
    (hx : primePowTailThreshold lam < x) :
    1 / ((lam - 1) * Real.log x) < 1 / 2 := by
  have hx_pos : 0 < x := (primePowTailThreshold_pos lam).trans hx
  have hexp_lt : Real.exp (2 / (lam - 1)) < x :=
    (Real.exp_le_exp.mpr (le_max_right 1 (2 / (lam - 1)))).trans_lt hx
  have hlog_gt : 2 / (lam - 1) < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hexp_lt
  have hmul_gt : 2 < (lam - 1) * Real.log x := by
    have hsub : 0 < lam - 1 := sub_pos.mpr hlam
    have := (div_lt_iff₀ hsub).mp hlog_gt
    linarith
  exact one_div_lt_one_div_of_lt zero_lt_two hmul_gt

/-- The prime-power reciprocal tail series $Y(x, \lambda) := \sum_{p > x} p^{-\lambda}$. -/
noncomputable def primePowTailSum (x lam : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0

/-- Definitional unfolding of `EulerProduct.primePowTailSum`. -/
theorem primePowTailSum_def (x lam : ℝ) :
    primePowTailSum x lam =
      ∑' p : ℕ, if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0 := rfl

/-- For every $\lambda > 1$ and cutoff $x \in \mathbb{R}$, the prime-power reciprocal tail family
$p \mapsto p^{-\lambda}$ over primes $p > x$ is summable. -/
theorem summable_primePowTailTerm {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    Summable (fun p : ℕ ↦ if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) :=
  (Real.summable_one_div_nat_rpow.mpr hlam).of_nonneg_of_le
    (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])

/-- `primePowTailSum x lam` is always nonnegative. -/
theorem primePowTailSum_nonneg (x lam : ℝ) : 0 ≤ primePowTailSum x lam :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity

/-- For every $\lambda > 1$ and $x \in \mathbb{R}$, the prime-power reciprocal tail series
$Y(x, \lambda)$ is strictly positive. -/
theorem primePowTailSum_pos {lam : ℝ} (hlam : 1 < lam) (x : ℝ) :
    0 < primePowTailSum x lam := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (⌊max x 0⌋₊ + 1)
  have hxp : x < (p : ℝ) := by
    have h1 : max x 0 < (⌊max x 0⌋₊ + 1 : ℝ) := Nat.lt_floor_add_one (max x 0)
    have h2 : (⌊max x 0⌋₊ + 1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    exact (le_max_left x 0).trans_lt (h1.trans_le h2)
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hle := (summable_primePowTailTerm hlam x).sum_le_tsum ({p} : Finset ℕ)
    (fun _ _ ↦ by split_ifs <;> positivity)
  rw [Finset.sum_singleton, ite_eq_left ⟨hp_prime, hxp⟩] at hle
  exact (div_pos one_pos (Real.rpow_pos_of_pos hp_pos lam)).trans_le hle

/-- The comparison integral $J(x, \lambda) := \int_x^\infty (t^\lambda \log t)^{-1}\,dt$. -/
noncomputable def primePowTailIntegral (x lam : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, 1 / (t ^ lam * Real.log t)

/-- Definitional unfolding of `EulerProduct.primePowTailIntegral`. -/
theorem primePowTailIntegral_def (x lam : ℝ) :
    primePowTailIntegral x lam = ∫ t in Set.Ioi x, 1 / (t ^ lam * Real.log t) := rfl

/-- The relative remainder $\delta(x, \lambda)$ defined by
$Y(x, \lambda) = (1 + \delta(x, \lambda)) / ((\lambda - 1) x^{\lambda - 1} \log x)$. -/
noncomputable def primePowTailDelta (x lam : ℝ) : ℝ :=
  primePowTailSum x lam * ((lam - 1) * x ^ (lam - 1) * Real.log x) - 1

/-- Definitional unfolding of `EulerProduct.primePowTailDelta`. -/
theorem primePowTailDelta_def (x lam : ℝ) :
    primePowTailDelta x lam =
      primePowTailSum x lam * ((lam - 1) * x ^ (lam - 1) * Real.log x) - 1 := rfl

/-- For $\lambda > 1$ and $x > 1$, the prime-power reciprocal tail decomposes as
$Y(x, \lambda) = (1 + \delta(x, \lambda)) / ((\lambda - 1) x^{\lambda - 1} \log x)$. -/
theorem primePowTailSum_eq_one_add_delta_div {lam x : ℝ} (hlam : 1 < lam) (hx : 1 < x) :
    primePowTailSum x lam =
      (1 + primePowTailDelta x lam) / ((lam - 1) * x ^ (lam - 1) * Real.log x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hden : (lam - 1) * x ^ (lam - 1) * Real.log x ≠ 0 :=
    (mul_pos (mul_pos (sub_pos.mpr hlam) (Real.rpow_pos_of_pos hx0 _)) hlog).ne'
  rw [primePowTailDelta_def, eq_div_iff hden]
  ring

end ThresholdAndDefs

/-! ### Asymptotic Bounds for the Comparison Integral $J(x, \lambda)$ -/

section ComparisonIntegralBounds

/-- Integrability of `t ↦ 1 / (t ^ lam * (Real.log t) ^ k)` on `(x, ∞)` for `lam > 1`, `x > 1`, and
any `k : ℕ`. -/
private lemma integrableOn_inv_rpow_mul_log_pow (k : ℕ) {lam x : ℝ}
    (hlam : 1 < lam) (hx : 1 < x) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t ^ lam * (Real.log t) ^ k)) (Set.Ioi x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hdom : IntegrableOn (fun t : ℝ ↦ (1 / (Real.log x) ^ k) * t ^ (-lam)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hx0).const_mul _
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t ^ lam * (Real.log t) ^ k)) (Set.Ioi x) := by
    intro t ht
    have ht1 : 1 < t := hx.trans ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.div
      ((Real.continuousAt_rpow_const t lam (Or.inl ht0.ne')).mul
        ((Real.continuousAt_log ht0.ne').pow k))
      (mul_pos (Real.rpow_pos_of_pos ht0 lam) (pow_pos (Real.log_pos ht1) k)).ne'
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hx0.trans ht
  have hlog_le : (Real.log x) ^ k ≤ (Real.log t) ^ k :=
    pow_le_pow_left₀ hlogx.le (Real.log_le_log hx0 ht.le) k
  rw [Real.norm_eq_abs, abs_of_pos
    (div_pos one_pos (mul_pos (Real.rpow_pos_of_pos ht0 lam) (pow_pos (hlogx.trans_le
      (Real.log_le_log hx0 ht.le)) k))),
    Real.rpow_neg ht0.le]
  calc 1 / (t ^ lam * (Real.log t) ^ k)
      ≤ 1 / (t ^ lam * (Real.log x) ^ k) := by gcongr
    _ = (1 / (Real.log x) ^ k) * (t ^ lam)⁻¹ := by ring

/-- For $\lambda > 1$ and $x > 1$, the integrand $(t^\lambda \log t)^{-1}$ of
`primePowTailIntegral` is integrable on $(x, \infty)$. -/
theorem integrableOn_primePowTailIntegral {lam x : ℝ} (hlam : 1 < lam) (hx : 1 < x) :
    IntegrableOn (fun t : ℝ ↦ 1 / (t ^ lam * Real.log t)) (Set.Ioi x) := by
  simpa only [pow_one] using integrableOn_inv_rpow_mul_log_pow 1 hlam hx

/-- Strict positivity of `∫_{x}^∞ 1 / (t ^ lam * (Real.log t) ^ k) dt` for `lam > 1` and `x > 1`. -/
private lemma setIntegral_Ioi_inv_rpow_mul_log_pow_pos (k : ℕ) {lam x : ℝ}
    (hlam : 1 < lam) (hx : 1 < x) :
    0 < ∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ k) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1_gt1 : 1 < x + 1 := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  set m : ℝ := 1 / ((x + 1) ^ lam * (Real.log (x + 1)) ^ k)
  have hm_pos : 0 < m :=
    div_pos one_pos (mul_pos (Real.rpow_pos_of_pos hx1_pos lam) (pow_pos (Real.log_pos hx1_gt1) k))
  have hint_Ioi := integrableOn_inv_rpow_mul_log_pow k hlam hx
  have hint_Ioc : IntegrableOn (fun t : ℝ ↦ 1 / (t ^ lam * (Real.log t) ^ k))
      (Set.Ioc x (x + 1)) := hint_Ioi.mono_set Set.Ioc_subset_Ioi_self
  have hconst_Ioc : IntegrableOn (fun _ : ℝ ↦ m) (Set.Ioc x (x + 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hle_sub : ∫ t in Set.Ioc x (x + 1), m ≤
      ∫ t in Set.Ioc x (x + 1), 1 / (t ^ lam * (Real.log t) ^ k) := by
    refine setIntegral_mono_on hconst_Ioc hint_Ioc measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := hx0.trans ht.1
    have ht1 : 1 < t := hx.trans ht.1
    have hrpow : t ^ lam ≤ (x + 1) ^ lam := Real.rpow_le_rpow ht0.le ht.2 (by linarith)
    have hlog : (Real.log t) ^ k ≤ (Real.log (x + 1)) ^ k :=
      pow_le_pow_left₀ (Real.log_pos ht1).le (Real.log_le_log ht0 ht.2) k
    dsimp only [m]
    exact one_div_le_one_div_of_le
      (mul_pos (Real.rpow_pos_of_pos ht0 lam) (pow_pos (Real.log_pos ht1) k))
      (mul_le_mul hrpow hlog (pow_nonneg (Real.log_pos ht1).le k)
        (Real.rpow_pos_of_pos hx1_pos lam).le)
  have hle_Ioi : ∫ t in Set.Ioc x (x + 1), 1 / (t ^ lam * (Real.log t) ^ k) ≤
      ∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ k) := by
    refine setIntegral_mono_set hint_Ioi ?_
      (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := hx.trans ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    exact (div_pos one_pos
      (mul_pos (Real.rpow_pos_of_pos ht0 lam) (pow_pos (Real.log_pos ht1) k))).le
  have hconst_val : ∫ _ in Set.Ioc x (x + 1), m = m := by
    rw [← intervalIntegral.integral_of_le (by linarith : x ≤ x + 1),
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

/-- For $\lambda > 1$ and $x > 1$, the comparison integral $J(x, \lambda)$ is strictly positive. -/
theorem primePowTailIntegral_pos {lam x : ℝ} (hlam : 1 < lam) (hx : 1 < x) :
    0 < primePowTailIntegral x lam := by
  simpa only [primePowTailIntegral_def, pow_one] using
    setIntegral_Ioi_inv_rpow_mul_log_pow_pos 1 hlam hx

/-- Derivative of `u ↦ 1 / (u ^ p * Real.log u)` on `(1, ∞)`. -/
private lemma hasDerivAt_inv_rpow_mul_log {p t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ 1 / (u ^ p * Real.log u))
      (-(p * Real.log t + 1) / (t ^ (p + 1) * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * t ^ (p - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hmul : HasDerivAt (fun u : ℝ ↦ u ^ p * Real.log u)
      (p * t ^ (p - 1) * Real.log t + t ^ p * t⁻¹) t :=
    hrpow.mul (Real.hasDerivAt_log ht0.ne')
  have hinv := (hasDerivAt_const t (1 : ℝ)).div hmul
    (mul_pos (Real.rpow_pos_of_pos ht0 p) hlog).ne'
  refine hinv.congr_deriv ?_
  have hp1 : t ^ (p + 1) = t ^ p * t := by rw [Real.rpow_add ht0, Real.rpow_one]
  have hp_sub : t ^ p = t ^ (p - 1) * t := by
    calc t ^ p = t ^ ((p - 1) + 1) := by ring_nf
      _ = t ^ (p - 1) * t := by rw [Real.rpow_add ht0, Real.rpow_one]
  have ht_ne : t ≠ 0 := ht0.ne'
  have htp_ne : t ^ p ≠ 0 := (Real.rpow_pos_of_pos ht0 p).ne'
  have hlog_ne : Real.log t ≠ 0 := hlog.ne'
  rw [hp1]
  field_simp [ht_ne, htp_ne, hlog_ne]
  rw [hp_sub]
  ring

/-- Derivative of `u ↦ -(1 / (u ^ p * Real.log u))` on `(1, ∞)`. -/
private lemma hasDerivAt_neg_inv_rpow_mul_log {p t : ℝ} (ht1 : 1 < t) :
    HasDerivAt (fun u : ℝ ↦ -(1 / (u ^ p * Real.log u)))
      (p / (t ^ (p + 1) * Real.log t) + 1 / (t ^ (p + 1) * (Real.log t) ^ 2)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlog : 0 < Real.log t := Real.log_pos ht1
  refine (hasDerivAt_inv_rpow_mul_log (p := p) ht1).neg.congr_deriv ?_
  have ht_ne : t ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ht0 (p + 1)).ne'
  have hlog_ne : Real.log t ≠ 0 := hlog.ne'
  field_simp [ht_ne, hlog_ne]

/-- Exact integration-by-parts identity for $J(x, \lambda)$: for $\lambda > 1$ and $x > 1$,
$(\lambda - 1) J(x, \lambda) + \int_x^\infty (t^\lambda (\log t)^2)^{-1}\,dt =
(x^{\lambda - 1} \log x)^{-1}$. -/
theorem mul_primePowTailIntegral_add_integral_eq {lam x : ℝ} (hlam : 1 < lam) (hx : 1 < x) :
    (lam - 1) * primePowTailIntegral x lam +
        (∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2)) =
      1 / (x ^ (lam - 1) * Real.log x) := by
  have hd : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun u : ℝ ↦ -(1 / (u ^ (lam - 1) * Real.log u)))
        ((lam - 1) * (1 / (t ^ lam * Real.log t)) +
          1 / (t ^ lam * (Real.log t) ^ 2)) t := by
    intro t ht
    convert hasDerivAt_neg_inv_rpow_mul_log (p := lam - 1) (hx.trans_le ht) using 1
    ring_nf
  have hint1 : IntegrableOn (fun t : ℝ ↦ (lam - 1) * (1 / (t ^ lam * Real.log t))) (Set.Ioi x) :=
    (integrableOn_primePowTailIntegral hlam hx).const_mul (lam - 1)
  have hint2 : IntegrableOn (fun t : ℝ ↦ 1 / (t ^ lam * (Real.log t) ^ 2)) (Set.Ioi x) :=
    integrableOn_inv_rpow_mul_log_pow 2 hlam hx
  have htend : Tendsto (fun u : ℝ ↦ -(1 / (u ^ (lam - 1) * Real.log u))) atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun u : ℝ ↦ u ^ (lam - 1) * Real.log u) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hlam)).atTop_mul_atTop₀ Real.tendsto_log_atTop
    have hinv0 : Tendsto (fun u : ℝ ↦ 1 / (u ^ (lam - 1) * Real.log u)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hmul_top
    simpa using hinv0.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint1.add hint2) htend
  rw [integral_add hint1 hint2, integral_const_mul, ← primePowTailIntegral_def,
    zero_sub, neg_neg] at hftc
  exact hftc

/-- Repaired lower bound in `(2.5)`: for every $\lambda > 1$ and $x > 1$,
$0 < \bigl((\lambda - 1) x^{\lambda - 1} \log x\bigr)^{-1} - J(x, \lambda)$. -/
theorem sub_primePowTailIntegral_pos {lam x : ℝ} (hlam : 1 < lam) (hx : 1 < x) :
    0 < 1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam := by
  have hsub : 0 < lam - 1 := sub_pos.mpr hlam
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hid := mul_primePowTailIntegral_add_integral_eq hlam hx
  have hint2_pos := setIntegral_Ioi_inv_rpow_mul_log_pow_pos 2 hlam hx
  have hrew : 1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam =
      (∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2)) / (lam - 1) := by
    have hxpow_ne : x ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    rw [eq_div_iff hsub.ne']
    calc (1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam) * (lam - 1)
        = 1 / (x ^ (lam - 1) * Real.log x) - (lam - 1) * primePowTailIntegral x lam := by
          field_simp [hsub.ne', hxpow_ne, hlog.ne']
      _ = ∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2) := by linarith
  rw [hrew]
  exact div_pos hint2_pos hsub

/-- Sharp upper bound on $\bigl((\lambda - 1) x^{\lambda - 1} \log x\bigr)^{-1} - J(x, \lambda)$:
for all $\lambda > 1$ and $x > 1$, the difference is strictly less than
$1 / ((\lambda - 1)^2 x^{\lambda - 1} (\log x)^2)$. -/
theorem sub_primePowTailIntegral_lt {lam x : ℝ} (hlam : 1 < lam) (hx : 1 < x) :
    1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam <
      1 / ((lam - 1) ^ 2 * x ^ (lam - 1) * (Real.log x) ^ 2) := by
  have hsub : 0 < lam - 1 := sub_pos.mpr hlam
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hxpow : 0 < x ^ (lam - 1) := Real.rpow_pos_of_pos hx0 _
  have hid := mul_primePowTailIntegral_add_integral_eq hlam hx
  have hJ_lt : primePowTailIntegral x lam < 1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) :=
    sub_pos.mp (sub_primePowTailIntegral_pos hlam hx)
  have hint2_le : (∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2)) ≤
      (1 / Real.log x) * primePowTailIntegral x lam := by
    rw [primePowTailIntegral_def, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_inv_rpow_mul_log_pow 2 hlam hx)
      ((integrableOn_primePowTailIntegral hlam hx).const_mul _) measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := hx0.trans ht
    have hlogt : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.le
    have hlogt_pos : 0 < Real.log t := hlog.trans_le hlogt
    calc 1 / (t ^ lam * (Real.log t) ^ 2)
        = (1 / Real.log t) * (1 / (t ^ lam * Real.log t)) := by ring
      _ ≤ (1 / Real.log x) * (1 / (t ^ lam * Real.log t)) := by gcongr
  have hrew : 1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam =
      (∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2)) / (lam - 1) := by
    rw [eq_div_iff hsub.ne']
    calc (1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam) * (lam - 1)
        = 1 / (x ^ (lam - 1) * Real.log x) - (lam - 1) * primePowTailIntegral x lam := by
          field_simp [hsub.ne', hxpow.ne', hlog.ne']
      _ = ∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2) := by linarith
  rw [hrew]
  calc (∫ t in Set.Ioi x, 1 / (t ^ lam * (Real.log t) ^ 2)) / (lam - 1)
      ≤ ((1 / Real.log x) * primePowTailIntegral x lam) / (lam - 1) :=
        div_le_div_of_nonneg_right hint2_le hsub.le
    _ < ((1 / Real.log x) * (1 / ((lam - 1) * x ^ (lam - 1) * Real.log x))) / (lam - 1) := by
        gcongr
    _ = 1 / ((lam - 1) ^ 2 * x ^ (lam - 1) * (Real.log x) ^ 2) := by
        field_simp [hsub.ne', hxpow.ne', hlog.ne']

/-- Repaired upper bound in `(2.5)`: for all $\lambda > 1$ and $x > X_\lambda$,
$\bigl((\lambda - 1) x^{\lambda - 1} \log x\bigr)^{-1} - J(x, \lambda) <
2 / ((\lambda - 1)^2 x^{\lambda - 1} (\log x)^2)$. -/
theorem sub_primePowTailIntegral_lt_two_div {lam x : ℝ} (hlam : 1 < lam)
    (hx : primePowTailThreshold lam < x) :
    1 / ((lam - 1) * x ^ (lam - 1) * Real.log x) - primePowTailIntegral x lam <
      2 / ((lam - 1) ^ 2 * x ^ (lam - 1) * (Real.log x) ^ 2) := by
  have hx1 : 1 < x := (one_lt_primePowTailThreshold lam).trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hden_pos : 0 < (lam - 1) ^ 2 * x ^ (lam - 1) * (Real.log x) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hlam)) (Real.rpow_pos_of_pos hx0 _))
      (sq_pos_of_pos (log_pos hx))
  refine (sub_primePowTailIntegral_lt hlam hx1).trans ?_
  exact div_lt_div_of_pos_right (by norm_num) hden_pos

/-- Absolute-value form of `(2.5)`: for all $\lambda > 1$ and $x > X_\lambda$,
$|J(x, \lambda) - ((\lambda - 1) x^{\lambda - 1} \log x)^{-1}| <
2 / ((\lambda - 1)^2 x^{\lambda - 1} (\log x)^2)$. -/
theorem abs_primePowTailIntegral_sub_lt {lam x : ℝ} (hlam : 1 < lam)
    (hx : primePowTailThreshold lam < x) :
    |primePowTailIntegral x lam - 1 / ((lam - 1) * x ^ (lam - 1) * Real.log x)| <
      2 / ((lam - 1) ^ 2 * x ^ (lam - 1) * (Real.log x) ^ 2) := by
  have hx1 : 1 < x := (one_lt_primePowTailThreshold lam).trans hx
  rw [abs_sub_comm, abs_of_pos (sub_primePowTailIntegral_pos hlam hx1)]
  exact sub_primePowTailIntegral_lt_two_div hlam hx

/-- Concrete counterexample to the unflipped left-hand inequality of `(2.5)` on its intended domain
($\lambda = 2 > 1$, $x = 8 > e^2 = X_2$): $J(8, 2) - 1 / ((2 - 1) \cdot 8^{2 - 1} \log 8) < 0$. -/
theorem primePowTailIntegral_eight_two_sub_neg :
    primePowTailThreshold 2 < 8 ∧
      primePowTailIntegral 8 2 -
        1 / (((2 : ℝ) - 1) * (8 : ℝ) ^ ((2 : ℝ) - 1) * Real.log 8) < 0 := by
  refine ⟨?_, ?_⟩
  · rw [primePowTailThreshold_two, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  · linarith [sub_primePowTailIntegral_pos (lam := 2) (x := 8) one_lt_two (by norm_num)]

end ComparisonIntegralBounds

/-! ### Counterexample to Unscaled Uniform `(2.2)` as $\lambda \to \infty$ -/

section CounterexampleAtFour

/-- Explicit upper bound on $Y(4, \lambda)$ for $\lambda \ge 2$ by comparison with
$5^{-\lambda} + \int_5^\infty t^{-\lambda}\,dt$:
$Y(4, \lambda) \le ((\lambda + 4) / (\lambda - 1)) / 5^\lambda$. -/
private lemma primePowTailSum_four_le {lam : ℝ} (hlam : 2 ≤ lam) :
    primePowTailSum 4 lam ≤ ((lam + 4) / (lam - 1)) / (5 : ℝ) ^ lam := by
  have hlam1 : 1 < lam := by linarith
  have hsub : 0 < lam - 1 := sub_pos.mpr hlam1
  rw [primePowTailSum_def]
  refine (summable_primePowTailTerm hlam1 4).tsum_le_of_sum_le fun s ↦ ?_
  set M : ℕ := max 6 (s.sup id + 1)
  have hM6 : 6 ≤ M := le_max_left _ _
  have hsub_s : (∑ p ∈ s, if p.Prime ∧ (4 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) ≤
      1 / (5 : ℝ) ^ lam + ∑ k ∈ Ico 6 (M + 1), 1 / (k : ℝ) ^ lam := by
    have hs_le : (∑ p ∈ s, if p.Prime ∧ (4 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) ≤
        ∑ p ∈ Ico 5 (M + 1), 1 / (p : ℝ) ^ lam := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun _ _ _ ↦ by positivity)
      rw [Finset.mem_filter] at hp
      have hp5 : 5 ≤ p := by
        have : 4 < p := by exact_mod_cast hp.2.2
        omega
      have hpM : p < M + 1 := by
        have : p ≤ s.sup id := Finset.le_sup (f := id) hp.1
        have : s.sup id + 1 ≤ M := le_max_right _ _
        omega
      exact Finset.mem_Ico.mpr ⟨hp5, hpM⟩
    have hsplit5 : Ico 5 (M + 1) = insert 5 (Ico 6 (M + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit5, Finset.sum_insert (by simp)] at hs_le
    exact hs_le.trans_eq (by norm_num)
  have hsum_int : (∑ k ∈ Ico 6 (M + 1), 1 / (k : ℝ) ^ lam) ≤
      ∫ t in Set.Ioi (5 : ℝ), t ^ (-lam) := by
    have hrw_range : (∑ k ∈ Ico 6 (M + 1), 1 / (k : ℝ) ^ lam) =
        ∑ j ∈ range (M - 5), 1 / ((j + 6 : ℕ) : ℝ) ^ lam := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hlen : M + 1 - 6 = M - 5 := by omega
      rw [hlen]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_comm 6 j]
    have hterm_le : ∀ j ∈ range (M - 5),
        1 / ((j + 6 : ℕ) : ℝ) ^ lam ≤
          ∫ t in ((j + 5 : ℕ) : ℝ)..((j + 6 : ℕ) : ℝ), t ^ (-lam) := by
      intro j _
      set a : ℝ := ((j + 5 : ℕ) : ℝ)
      set b : ℝ := ((j + 6 : ℕ) : ℝ)
      have hab : b = a + 1 := by simp [a, b]; ring
      have ha_pos : 0 < a := by positivity
      have hab_le : a ≤ b := by linarith
      have hint_ab : IntervalIntegrable (fun t : ℝ ↦ t ^ (-lam)) volume a b := by
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        rw [Set.uIcc_of_le hab_le] at ht
        exact (Real.continuousAt_rpow_const t (-lam)
          (Or.inl (ha_pos.trans_le ht.1).ne')).continuousWithinAt
      have hconst_val : (∫ _ in a..b, 1 / b ^ lam) = 1 / b ^ lam := by
        rw [intervalIntegral.integral_const, hab, add_sub_cancel_left, one_smul]
      rw [← hconst_val]
      refine intervalIntegral.integral_mono_on hab_le intervalIntegrable_const hint_ab
        fun t ht ↦ ?_
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      rw [Real.rpow_neg ht_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht_pos lam)
        (Real.rpow_le_rpow ht_pos.le ht.2 (by linarith))
    have hadj : (∑ j ∈ range (M - 5),
        ∫ t in ((j + 5 : ℕ) : ℝ)..((j + 6 : ℕ) : ℝ), t ^ (-lam)) =
        ∫ t in (5 : ℝ)..((M : ℝ)), t ^ (-lam) := by
      have hcont_int : ∀ k : ℕ, IntervalIntegrable (fun t : ℝ ↦ t ^ (-lam)) volume
          ((k + 5 : ℕ) : ℝ) ((k + 1 + 5 : ℕ) : ℝ) := by
        intro k
        have hk_le : ((k + 5 : ℕ) : ℝ) ≤ ((k + 1 + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
        rw [Set.uIcc_of_le hk_le] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        exact (Real.continuousAt_rpow_const t (-lam) (Or.inl ht_pos.ne')).continuousWithinAt
      have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun k : ℕ ↦ ((k + 5 : ℕ) : ℝ)) (n := M - 5) (fun k _ ↦ hcont_int k)
      have hM_end : ((M - 5 + 5 : ℕ) : ℝ) = (M : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega)
      have h0_start : ((0 + 5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
      rw [h0_start, hM_end] at hsum_adj
      exact (Finset.sum_congr rfl fun j _ ↦ by
        have : j + 1 + 5 = j + 6 := by omega
        rw [this]).trans hsum_adj
    have h5M_le : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 5 ≤ M)
    have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-lam)) (Set.Ioi (5 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    calc (∑ k ∈ Ico 6 (M + 1), 1 / (k : ℝ) ^ lam)
        = ∑ j ∈ range (M - 5), 1 / ((j + 6 : ℕ) : ℝ) ^ lam := hrw_range
      _ ≤ ∑ j ∈ range (M - 5), ∫ t in ((j + 5 : ℕ) : ℝ)..((j + 6 : ℕ) : ℝ), t ^ (-lam) :=
          Finset.sum_le_sum hterm_le
      _ = ∫ t in Set.Ioc (5 : ℝ) (M : ℝ), t ^ (-lam) := by
          rw [hadj, intervalIntegral.integral_of_le h5M_le]
      _ ≤ ∫ t in Set.Ioi (5 : ℝ), t ^ (-lam) := by
          refine setIntegral_mono_set hint_Ioi ?_
            (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp ht]) (-lam)
  have hint_val : (∫ t in Set.Ioi (5 : ℝ), t ^ (-lam)) =
      5 / ((lam - 1) * (5 : ℝ) ^ lam) := by
    rw [integral_Ioi_rpow_of_lt (by linarith) (by norm_num)]
    have h5_rpow : (5 : ℝ) ^ (-lam + 1) = (5 : ℝ) ^ (-lam) * 5 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h5_rpow, Real.rpow_neg (by norm_num)]
    have h5pow_ne : (5 : ℝ) ^ lam ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) lam).ne'
    have hden_ne : -lam + 1 ≠ 0 := by linarith
    field_simp [h5pow_ne, hden_ne, hsub.ne']
    ring
  calc (∑ p ∈ s, if p.Prime ∧ (4 : ℝ) < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0)
      ≤ 1 / (5 : ℝ) ^ lam + 5 / ((lam - 1) * (5 : ℝ) ^ lam) := by linarith
    _ = ((lam + 4) / (lam - 1)) / (5 : ℝ) ^ lam := by
        have h5pow_ne : (5 : ℝ) ^ lam ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) lam).ne'
        field_simp [h5pow_ne, hsub.ne']
        ring

/-- At $x = 4$, the relative remainder $\delta(4, \lambda)$ converges to $-1$ as
$\lambda \to +\infty$. -/
theorem tendsto_primePowTailDelta_four_atTop :
    Tendsto (fun lam : ℝ ↦ primePowTailDelta 4 lam) atTop (𝓝 (-1)) := by
  suffices h0 : Tendsto
      (fun lam : ℝ ↦ primePowTailSum 4 lam * ((lam - 1) * (4 : ℝ) ^ (lam - 1) * Real.log 4))
      atTop (𝓝 0) by
    simpa [primePowTailDelta_def] using h0.sub_const (1 : ℝ)
  set c : ℝ := Real.log (5 / 4)
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set K : ℝ := 3 * Real.log 4 / (2 * c ^ 2)
  have hmaj_tendsto : Tendsto (fun lam : ℝ ↦ K / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hmaj_tendsto
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with lam hlam
    have h1 : 0 ≤ primePowTailSum 4 lam := primePowTailSum_nonneg 4 lam
    have h2 : 0 ≤ (lam - 1) * (4 : ℝ) ^ (lam - 1) * Real.log 4 :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)) hlog4_pos.le
    exact mul_nonneg h1 h2
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    have hsub_pos : 0 < lam - 1 := by linarith
    have hsum_bd := primePowTailSum_four_le hlam
    have h4pow : (4 : ℝ) ^ (lam - 1) = (4 : ℝ) ^ lam / 4 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    have hratio : (4 : ℝ) ^ lam / (5 : ℝ) ^ lam = ((5 / 4 : ℝ) ^ lam)⁻¹ := by
      rw [← Real.div_rpow (by norm_num) (by norm_num), ← Real.inv_rpow (by norm_num)]
      congr 1; norm_num
    have hexp_sq : (c * lam) ^ 2 / 2 ≤ (5 / 4 : ℝ) ^ lam := by
      have hdef : (5 / 4 : ℝ) ^ lam = Real.exp (c * lam) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
      rw [hdef]
      simpa [Nat.factorial] using Real.pow_div_factorial_le_exp (c * lam) (by positivity) 2
    have hinv_le : ((5 / 4 : ℝ) ^ lam)⁻¹ ≤ 2 / (c * lam) ^ 2 := by
      rw [← one_div]
      exact ((one_div_le_one_div (Real.rpow_pos_of_pos (by norm_num) lam) (by positivity)).mpr
        hexp_sq).trans_eq (by ring)
    have hlam4_le : lam + 4 ≤ 3 * lam := by linarith
    calc primePowTailSum 4 lam * ((lam - 1) * (4 : ℝ) ^ (lam - 1) * Real.log 4)
        ≤ (((lam + 4) / (lam - 1)) / (5 : ℝ) ^ lam) *
            ((lam - 1) * (4 : ℝ) ^ (lam - 1) * Real.log 4) :=
          mul_le_mul_of_nonneg_right hsum_bd
            (mul_nonneg (mul_nonneg hsub_pos.le (Real.rpow_nonneg (by norm_num) _)) hlog4_pos.le)
      _ = (Real.log 4 / 4) * (lam + 4) * ((4 : ℝ) ^ lam / (5 : ℝ) ^ lam) := by
          rw [h4pow]
          have h5_ne : (5 : ℝ) ^ lam ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) lam).ne'
          field_simp [hsub_pos.ne', h5_ne]
      _ = (Real.log 4 / 4) * (lam + 4) * ((5 / 4 : ℝ) ^ lam)⁻¹ := by rw [hratio]
      _ ≤ (Real.log 4 / 4) * (3 * lam) * (2 / (c * lam) ^ 2) := by
          refine mul_le_mul ?_ hinv_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlam4_le (by positivity)
      _ = K / lam := by
          dsimp only [K]
          field_simp [hc_pos.ne', hlam_pos.ne']
          ring

/-- Disproof of the unscaled uniform remainder bound in `(2.2)`: there does not exist a single
constant $C_1 > 0$ independent of $\lambda$ such that $|\delta(x, \lambda)| <
C_1 / ((\lambda - 1) \log x)$ holds for all $\lambda > 1$ and all $x > X_\lambda$. -/
theorem not_exists_forall_abs_primePowTailDelta_lt_div :
    ¬ ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ lam : ℝ, 1 < lam → ∀ x : ℝ, primePowTailThreshold lam < x →
      |primePowTailDelta x lam| < C₁ / ((lam - 1) * Real.log x) := by
  rintro ⟨C₁, _, hC₁⟩
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hexp_lt_4 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlim_lhs : Tendsto (fun lam : ℝ ↦ |primePowTailDelta 4 lam|) atTop (𝓝 1) := by
    simpa using tendsto_primePowTailDelta_four_atTop.abs
  have hlim_rhs : Tendsto (fun lam : ℝ ↦ C₁ / ((lam - 1) * Real.log 4)) atTop (𝓝 0) := by
    have hden_top : Tendsto (fun lam : ℝ ↦ (lam - 1) * Real.log 4) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).atTop_mul_const hlog4_pos
    exact tendsto_const_nhds.div_atTop hden_top
  have hev : ∀ᶠ lam : ℝ in atTop,
      |primePowTailDelta 4 lam| ≤ C₁ / ((lam - 1) * Real.log 4) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with lam hlam
    have hlam1 : 1 < lam := by linarith
    have hx4 : primePowTailThreshold lam < 4 := by
      rw [primePowTailThreshold_eq_exp_one_of_three_le hlam]
      exact hexp_lt_4
    exact (hC₁ lam hlam1 4 hx4).le
  have h10 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  linarith

end CounterexampleAtFour

/-! ### Stieltjes–Abel Difference Bound `(2.6)` and Repaired Proposition 2 -/

section StieltjesAbelAndRepairedBound

/-- Rewriting the finite prime-power reciprocal sum on `(x, N]` as an `Ioc ⌊x⌋₊ N` sum. -/
private lemma sum_range_primePowTailTerm_eq_sum_Ioc {x lam : ℝ} (hx0 : 0 ≤ x)
    {N : ℕ} (hN : ⌊x⌋₊ + 1 ≤ N) :
    (∑ p ∈ range (N + 1), if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) =
      ∑ k ∈ Ioc ⌊x⌋₊ N, if k.Prime then 1 / (k : ℝ) ^ lam else 0 := by
  have hsplit : range (N + 1) = range (⌊x⌋₊ + 1) ∪ Ioc ⌊x⌋₊ N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (range (⌊x⌋₊ + 1)) (Ioc ⌊x⌋₊ N) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ioc] at hk2; omega
  have hzero : (∑ p ∈ range (⌊x⌋₊ + 1),
      if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun ⟨_, hxp⟩ ↦ ?_
    have hp_le : (p : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    linarith [Nat.floor_le hx0]
  rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hxk : x < (k : ℝ) := (Nat.floor_lt hx0).mp (Finset.mem_Ioc.mp hk).1
  by_cases hk_pr : k.Prime <;> simp [hk_pr, hxk]

/-- Continuity of `t ↦ -(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)` on `[x, b]`
for `x > 1`. -/
private lemma continuousOn_deriv_tailKernel {lam x b : ℝ} (hx1 : 1 < x) :
    ContinuousOn
      (fun t : ℝ ↦ -(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2))
      (Set.Icc x b) := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog_cont : ContinuousOn Real.log (Set.Icc x b) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc x b) ↦ (hx0.trans_le ht.1).ne'
  have hrpow_cont : ContinuousOn (fun t : ℝ ↦ t ^ (lam + 1)) (Set.Icc x b) :=
    fun t ht ↦ (Real.continuousAt_rpow_const t (lam + 1)
      (Or.inl (hx0.trans_le ht.1).ne')).continuousWithinAt
  exact ContinuousOn.div (((continuousOn_const.mul hlog_cont).add continuousOn_const).neg)
    (hrpow_cont.mul (hlog_cont.pow 2)) fun t ht ↦
      (mul_pos (Real.rpow_pos_of_pos (hx0.trans_le ht.1) (lam + 1))
        (sq_pos_of_pos (Real.log_pos (hx1.trans_le ht.1)))).ne'

private lemma abel_diff_alg {a b x₁ x₂ y₁ y₂ i₁ i₂ i₃ : ℝ} (hi : i₁ - i₂ = i₃) :
    (a * x₁ - b * y₁ - i₁) - (a * x₂ - b * y₂ - i₂) =
      a * (x₁ - x₂) - b * (y₁ - y₂) - i₃ := by
  rw [← hi]; ring

private lemma abs_sub_sub_le {u v w A B C : ℝ}
    (hu : |u| ≤ A) (hv : |v| ≤ B) (hw : |w| ≤ C) :
    |u - v - w| ≤ A + B + C :=
  ((abs_sub (u - v) w).trans (add_le_add (abs_sub u v) le_rfl)).trans
    (add_le_add (add_le_add hu hv) hw)

/-- Finite-cutoff Abel–Stieltjes identity on `(x, N]` together with integrability of the Chebyshev
error integrand. -/
private lemma sum_primePowTailTerm_sub_intervalIntegral_eq {lam x : ℝ} (hx1 : 1 < x)
    {N : ℕ} (hN_floor : ⌊x⌋₊ + 1 ≤ N) :
    IntegrableOn
      (fun t : ℝ ↦ (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
        (Chebyshev.theta t - t))
      (Set.Ioc x (N : ℝ)) ∧
    (∑ p ∈ range (N + 1), if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) -
        (∫ t in x..(N : ℝ), 1 / (t ^ lam * Real.log t)) =
      (1 / ((N : ℝ) ^ lam * Real.log (N : ℝ))) * (Chebyshev.theta (N : ℝ) - (N : ℝ)) -
        (1 / (x ^ lam * Real.log x)) * (Chebyshev.theta x - x) -
        ∫ t in Set.Ioc x (N : ℝ),
          (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
            (Chebyshev.theta t - t) := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hxN : x ≤ (N : ℝ) :=
    ((Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN_floor)).le
  have hc_sum : ∀ t : ℝ,
      (∑ k ∈ Icc 0 ⌊t⌋₊, if k.Prime then Real.log (k : ℝ) else 0) = Chebyshev.theta t :=
    fun t ↦ by rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hf_deriv : ∀ t ∈ Set.Icc x (N : ℝ),
      HasDerivAt (fun u : ℝ ↦ 1 / (u ^ lam * Real.log u))
        (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) t :=
    fun t ht ↦ hasDerivAt_inv_rpow_mul_log (hx1.trans_le ht.1)
  have hdf_cont := continuousOn_deriv_tailKernel (lam := lam) (b := (N : ℝ)) hx1
  have hf_int : IntegrableOn (deriv (fun u : ℝ ↦ 1 / (u ^ lam * Real.log u)))
      (Set.Icc x (N : ℝ)) :=
    hdf_cont.integrableOn_Icc.congr_fun
      (fun t ht ↦ ((hf_deriv t ht).deriv).symm) measurableSet_Icc
  have hf_cont : ContinuousOn (fun u : ℝ ↦ 1 / (u ^ lam * Real.log u)) (Set.Icc x (N : ℝ)) := by
    intro t ht
    exact (continuousAt_const.div
      ((Real.continuousAt_rpow_const t lam (Or.inl (hx0.trans_le ht.1).ne')).mul
        (Real.continuousAt_log (hx0.trans_le ht.1).ne'))
      (mul_pos (Real.rpow_pos_of_pos (hx0.trans_le ht.1) lam)
        (Real.log_pos (hx1.trans_le ht.1))).ne').continuousWithinAt
  have habel := sum_mul_eq_sub_sub_integral_mul
    (fun n : ℕ ↦ if n.Prime then Real.log (n : ℝ) else 0) hx0.le hxN
    (fun t ht ↦ (hf_deriv t ht).differentiableAt) hf_int
  have hθN : (∑ k ∈ Icc 0 N, if k.Prime then Real.log (k : ℝ) else 0) =
      Chebyshev.theta (N : ℝ) := by simpa using hc_sum (N : ℝ)
  rw [Nat.floor_natCast, hθN, hc_sum x] at habel
  have hSN_eq : (∑ p ∈ range (N + 1), if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) =
      (1 / ((N : ℝ) ^ lam * Real.log (N : ℝ))) * Chebyshev.theta (N : ℝ) -
        (1 / (x ^ lam * Real.log x)) * Chebyshev.theta x -
        ∫ t in Set.Ioc x (N : ℝ),
          (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
            Chebyshev.theta t := by
    rw [sum_range_primePowTailTerm_eq_sum_Ioc hx0.le hN_floor]
    have hlhs : (∑ k ∈ Ioc ⌊x⌋₊ N, if k.Prime then 1 / (k : ℝ) ^ lam else 0) =
        ∑ k ∈ Ioc ⌊x⌋₊ N, (1 / ((k : ℝ) ^ lam * Real.log (k : ℝ))) *
          (if k.Prime then Real.log (k : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hk.one_lt)).ne'
        field_simp [hlk]
      · ring
    rw [hlhs, habel]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hc_sum t, (hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]
  have hdf_id_int : IntegrableOn
      (fun t : ℝ ↦ (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t)
      (Set.Icc x (N : ℝ)) :=
    (hdf_cont.mul continuousOn_id).integrableOn_Icc
  have hJN_eq : (∫ t in x..(N : ℝ), 1 / (t ^ lam * Real.log t)) =
      (1 / ((N : ℝ) ^ lam * Real.log (N : ℝ))) * (N : ℝ) -
        (1 / (x ^ lam * Real.log x)) * x -
        ∫ t in Set.Ioc x (N : ℝ),
          (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t := by
    have hprod_deriv : ∀ t ∈ Set.uIcc x (N : ℝ),
        HasDerivAt (fun u : ℝ ↦ (1 / (u ^ lam * Real.log u)) * u)
          (1 / (t ^ lam * Real.log t) +
            (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t) t := by
      intro t ht
      rw [Set.uIcc_of_le hxN] at ht
      have hd : HasDerivAt (fun u : ℝ ↦ (1 / (u ^ lam * Real.log u)) * u)
          ((-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t +
            (1 / (t ^ lam * Real.log t)) * 1) t :=
        (hf_deriv t ht).mul (hasDerivAt_id t)
      exact hd.congr_deriv (by ring)
    have hint_f_iv : IntervalIntegrable (fun u : ℝ ↦ 1 / (u ^ lam * Real.log u))
        volume x (N : ℝ) := hf_cont.intervalIntegrable_of_Icc hxN
    have hint_df_iv : IntervalIntegrable
        (fun t : ℝ ↦ (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t)
        volume x (N : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxN).mpr
        (hdf_id_int.mono_set Set.Ioc_subset_Icc_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv
      (hint_f_iv.add hint_df_iv)
    rw [intervalIntegral.integral_add hint_f_iv hint_df_iv,
      intervalIntegral.integral_of_le hxN,
      intervalIntegral.integral_of_le hxN] at hftc
    rw [intervalIntegral.integral_of_le hxN]
    exact eq_sub_of_add_eq hftc
  have hint_theta : IntegrableOn
      (fun t : ℝ ↦ (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
        Chebyshev.theta t)
      (Set.Ioc x (N : ℝ)) := by
    refine ((integrableOn_mul_sum_Icc (m := 0)
      (fun n : ℕ ↦ if n.Prime then Real.log (n : ℝ) else 0) hx0.le hf_int).mono_set
      Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hc_sum t, (hf_deriv t (Set.Ioc_subset_Icc_self ht)).deriv]
  have hint_id : IntegrableOn
      (fun t : ℝ ↦ (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t)
      (Set.Ioc x (N : ℝ)) :=
    hdf_id_int.mono_set Set.Ioc_subset_Icc_self
  have hint_err : IntegrableOn
      (fun t : ℝ ↦ (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
        (Chebyshev.theta t - t))
      (Set.Ioc x (N : ℝ)) :=
    (hint_theta.sub hint_id).congr_fun (fun t _ ↦ by simp only [Pi.sub_apply]; ring)
      measurableSet_Ioc
  refine ⟨hint_err, ?_⟩
  have hsub_int :
      (∫ t in Set.Ioc x (N : ℝ),
        (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * Chebyshev.theta t) -
      (∫ t in Set.Ioc x (N : ℝ),
        (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) * t) =
      ∫ t in Set.Ioc x (N : ℝ),
        (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
          (Chebyshev.theta t - t) := by
    rw [← integral_sub hint_theta hint_id]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  rw [hSN_eq, hJN_eq]
  exact abel_diff_alg hsub_int

/-- Finite-cutoff error bound on `(x, N]` using `|θ(t) - t| ≤ C_θ * t / log t`. -/
private lemma abs_sum_primePowTailTerm_sub_intervalIntegral_le
    {C_θ : ℝ} (hC_θ : 0 < C_θ)
    (htheta : ∀ y : ℝ, 2 ≤ y → |Chebyshev.theta y - y| ≤ C_θ * y / (Real.log y) ^ 1)
    {lam x : ℝ} (hlam : 1 < lam) (hx : primePowTailThreshold lam < x)
    {N : ℕ} (hN_floor : ⌊x⌋₊ + 1 ≤ N) :
    |(∑ p ∈ range (N + 1), if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0) -
        ∫ t in x..(N : ℝ), 1 / (t ^ lam * Real.log t)| ≤
      C_θ / ((N : ℝ) ^ (lam - 1) * (Real.log (N : ℝ)) ^ 2) +
        C_θ / (x ^ (lam - 1) * (Real.log x) ^ 2) +
        2 * C_θ * lam * primePowTailIntegral x lam / Real.log x := by
  have hx2 : 2 < x := (two_lt_primePowTailThreshold lam).trans hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx1 : 1 < Real.log x := one_lt_log_of_primePowTailThreshold_lt hx
  have hlogx0 : 0 < Real.log x := zero_lt_one.trans hlogx1
  have hxN : x ≤ (N : ℝ) :=
    ((Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN_floor)).le
  have hN2 : 2 ≤ (N : ℝ) := hx2.le.trans hxN
  obtain ⟨hint_err, hdiff_eq⟩ := sum_primePowTailTerm_sub_intervalIntegral_eq
    (lam := lam) hx1 hN_floor
  have hbd_end : ∀ y : ℝ, 2 ≤ y →
      |(1 / (y ^ lam * Real.log y)) * (Chebyshev.theta y - y)| ≤
        C_θ / (y ^ (lam - 1) * (Real.log y) ^ 2) := by
    intro y hy2
    have hy0 : 0 < y := by linarith
    have hlogy0 : 0 < Real.log y := Real.log_pos (by linarith)
    have hfy_pos : 0 < 1 / (y ^ lam * Real.log y) :=
      div_pos one_pos (mul_pos (Real.rpow_pos_of_pos hy0 lam) hlogy0)
    have hth := htheta y hy2
    rw [pow_one] at hth
    rw [abs_mul, abs_of_pos hfy_pos]
    calc (1 / (y ^ lam * Real.log y)) * |Chebyshev.theta y - y|
        ≤ (1 / (y ^ lam * Real.log y)) * (C_θ * y / Real.log y) :=
          mul_le_mul_of_nonneg_left hth hfy_pos.le
      _ = C_θ / (y ^ (lam - 1) * (Real.log y) ^ 2) := by
          have hy_rpow : y ^ lam = y ^ (lam - 1) * y := by
            calc y ^ lam = y ^ ((lam - 1) + 1) := by ring_nf
              _ = y ^ (lam - 1) * y := by rw [Real.rpow_add hy0, Real.rpow_one]
          rw [hy_rpow]
          have hypow_ne : y ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hy0 _).ne'
          field_simp [hy0.ne', hypow_ne, hlogy0.ne']
  have hint_err_bd :
      |∫ t in Set.Ioc x (N : ℝ),
        (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
          (Chebyshev.theta t - t)| ≤
      2 * C_θ * lam * primePowTailIntegral x lam / Real.log x := by
    have hK_pos : 0 < 2 * C_θ * lam / Real.log x := by positivity
    have hint_Kf_Ioi : IntegrableOn
        (fun t : ℝ ↦ (2 * C_θ * lam / Real.log x) * (1 / (t ^ lam * Real.log t))) (Set.Ioi x) :=
      (integrableOn_primePowTailIntegral hlam hx1).const_mul _
    have hint_Kf_Ioc : IntegrableOn
        (fun t : ℝ ↦ (2 * C_θ * lam / Real.log x) * (1 / (t ^ lam * Real.log t)))
        (Set.Ioc x (N : ℝ)) := hint_Kf_Ioi.mono_set Set.Ioc_subset_Ioi_self
    have hpt : ∀ t ∈ Set.Ioc x (N : ℝ),
        ‖(-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
          (Chebyshev.theta t - t)‖ ≤
          (2 * C_θ * lam / Real.log x) * (1 / (t ^ lam * Real.log t)) := by
      intro t ht
      have ht2 : 2 < t := hx2.trans ht.1
      have ht0 : 0 < t := hx0.trans ht.1
      have hlogt : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.1.le
      have hlogt1 : 1 < Real.log t := hlogx1.trans_le hlogt
      have hlogt0 : 0 < Real.log t := zero_lt_one.trans hlogt1
      have hth := htheta t ht2.le
      rw [pow_one] at hth
      rw [Real.norm_eq_abs, abs_mul]
      have hdf_abs : |-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)| =
          (lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2) := by
        rw [neg_div, abs_neg, abs_of_pos (div_pos (by positivity)
          (mul_pos (Real.rpow_pos_of_pos ht0 (lam + 1)) (sq_pos_of_pos hlogt0)))]
      rw [hdf_abs]
      have hnum_le : lam * Real.log t + 1 ≤ 2 * lam * Real.log t := by
        linarith [one_le_mul_of_one_le_of_one_le hlam.le hlogt1.le]
      have ht_rpow : t ^ (lam + 1) = t ^ lam * t := by rw [Real.rpow_add ht0, Real.rpow_one]
      have hden_t_pos : 0 < t ^ (lam + 1) * (Real.log t) ^ 2 :=
        mul_pos (Real.rpow_pos_of_pos ht0 (lam + 1)) (sq_pos_of_pos hlogt0)
      calc (lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2) *
              |Chebyshev.theta t - t|
          ≤ (2 * lam * Real.log t) / (t ^ (lam + 1) * (Real.log t) ^ 2) *
              (C_θ * t / Real.log t) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hnum_le hden_t_pos.le)
              hth (abs_nonneg _) ?_
            exact div_nonneg (mul_nonneg (by linarith) hlogt0.le) hden_t_pos.le
        _ = (2 * C_θ * lam / Real.log t) * (1 / (t ^ lam * Real.log t)) := by
            rw [ht_rpow]
            have htp_ne : t ^ lam ≠ 0 := (Real.rpow_pos_of_pos ht0 lam).ne'
            field_simp [ht0.ne', htp_ne, hlogt0.ne']
        _ ≤ (2 * C_θ * lam / Real.log x) * (1 / (t ^ lam * Real.log t)) := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) hlogx0 hlogt)
              (div_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg ht0.le lam) hlogt0.le))
    calc |∫ t in Set.Ioc x (N : ℝ),
            (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
              (Chebyshev.theta t - t)|
        = ‖∫ t in Set.Ioc x (N : ℝ),
            (-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
              (Chebyshev.theta t - t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Set.Ioc x (N : ℝ),
            ‖(-(lam * Real.log t + 1) / (t ^ (lam + 1) * (Real.log t) ^ 2)) *
              (Chebyshev.theta t - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioc x (N : ℝ),
            (2 * C_θ * lam / Real.log x) * (1 / (t ^ lam * Real.log t)) :=
          setIntegral_mono_on hint_err.norm hint_Kf_Ioc measurableSet_Ioc hpt
      _ ≤ ∫ t in Set.Ioi x,
            (2 * C_θ * lam / Real.log x) * (1 / (t ^ lam * Real.log t)) := by
          refine setIntegral_mono_set hint_Kf_Ioi ?_
            (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht1 : 1 < t := hx1.trans ht
          have ht0 : 0 < t := zero_lt_one.trans ht1
          exact mul_nonneg hK_pos.le
            (div_nonneg zero_le_one
              (mul_nonneg (Real.rpow_nonneg ht0.le lam) (Real.log_pos ht1).le))
      _ = 2 * C_θ * lam * primePowTailIntegral x lam / Real.log x := by
          rw [integral_const_mul, ← primePowTailIntegral_def]
          ring
  rw [hdiff_eq]
  exact abs_sub_sub_le (hbd_end (N : ℝ) hN2) (hbd_end x hx2.le) hint_err_bd

/-- Repaired Stieltjes–Abel difference bound `(2.6)`: there exists an absolute constant $C_0 > 0$
such that for all $\lambda > 1$ and $x > X_\lambda$,
$|Y(x, \lambda) - J(x, \lambda)| \le C_0 \bigl(2 / (x^{\lambda - 1} (\log x)^2) +
\lambda J(x, \lambda) / \log x\bigr)$. -/
theorem exists_abs_primePowTailSum_sub_primePowTailIntegral_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ lam : ℝ, 1 < lam → ∀ x : ℝ, primePowTailThreshold lam < x →
      |primePowTailSum x lam - primePowTailIntegral x lam| ≤
        C₀ * (2 / (x ^ (lam - 1) * (Real.log x) ^ 2) +
          lam * primePowTailIntegral x lam / Real.log x) := by
  obtain ⟨C_θ, hC_θ, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le 1
  refine ⟨2 * C_θ, by positivity, fun lam hlam x hx ↦ ?_⟩
  have hx1 : 1 < x := (one_lt_primePowTailThreshold lam).trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hSN_lim : Tendsto
      (fun N : ℕ ↦ ∑ p ∈ range (N + 1), if p.Prime ∧ x < (p : ℝ) then 1 / (p : ℝ) ^ lam else 0)
      atTop (𝓝 (primePowTailSum x lam)) := by
    rw [primePowTailSum_def]
    exact ((summable_primePowTailTerm hlam x).hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  have hJN_lim : Tendsto (fun N : ℕ ↦ ∫ t in x..(N : ℝ), 1 / (t ^ lam * Real.log t))
      atTop (𝓝 (primePowTailIntegral x lam)) := by
    rw [primePowTailIntegral_def]
    exact intervalIntegral_tendsto_integral_Ioi x (integrableOn_primePowTailIntegral hlam hx1)
      tendsto_natCast_atTop_atTop
  have hlhs_lim := (hSN_lim.sub hJN_lim).abs
  have hrhs_lim : Tendsto
      (fun N : ℕ ↦ C_θ / ((N : ℝ) ^ (lam - 1) * (Real.log (N : ℝ)) ^ 2) +
        C_θ / (x ^ (lam - 1) * (Real.log x) ^ 2) +
        2 * C_θ * lam * primePowTailIntegral x lam / Real.log x)
      atTop (𝓝 (0 + C_θ / (x ^ (lam - 1) * (Real.log x) ^ 2) +
        2 * C_θ * lam * primePowTailIntegral x lam / Real.log x)) := by
    have h0 : Tendsto (fun N : ℕ ↦ C_θ / ((N : ℝ) ^ (lam - 1) * (Real.log (N : ℝ)) ^ 2))
        atTop (𝓝 0) := by
      have hden_real : Tendsto (fun u : ℝ ↦ u ^ (lam - 1) * (Real.log u) ^ 2) atTop atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hlam)).atTop_mul_atTop₀
          (Real.tendsto_log_atTop.atTop_mul_atTop₀ Real.tendsto_log_atTop |>.congr fun u ↦
            (sq (Real.log u)).symm)
      exact (tendsto_const_nhds.div_atTop hden_real).comp tendsto_natCast_atTop_atTop
    exact (h0.add tendsto_const_nhds).add tendsto_const_nhds
  have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
    (eventually_ge_atTop (⌊x⌋₊ + 1) |>.mono fun N hN ↦
      abs_sum_primePowTailTerm_sub_intervalIntegral_le hC_θ htheta hlam hx hN)
  rw [zero_add] at hlim_le
  have hpos1 : 0 ≤ C_θ / (x ^ (lam - 1) * (Real.log x) ^ 2) :=
    div_nonneg hC_θ.le (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _))
  have hrhs_expand : 2 * C_θ * (2 / (x ^ (lam - 1) * (Real.log x) ^ 2) +
      lam * primePowTailIntegral x lam / Real.log x) =
      4 * (C_θ / (x ^ (lam - 1) * (Real.log x) ^ 2)) +
        2 * C_θ * lam * primePowTailIntegral x lam / Real.log x := by ring
  rw [hrhs_expand]
  linarith

/-- Uniform prime-power tail remainder bound: there exists an absolute constant $C_1 > 0$ such that
for all $\lambda > 1$ and all $x > X_\lambda$,
$|\delta(x, \lambda)| < C_1 \lambda^2 / ((\lambda - 1) \log x)$. -/
theorem exists_abs_primePowTailDelta_lt_mul_sq_div :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ lam : ℝ, 1 < lam → ∀ x : ℝ, primePowTailThreshold lam < x →
      |primePowTailDelta x lam| < C₁ * lam ^ 2 / ((lam - 1) * Real.log x) := by
  obtain ⟨C₀, hC₀, hYJ⟩ := exists_abs_primePowTailSum_sub_primePowTailIntegral_le
  refine ⟨3 * C₀ + 1, by positivity, fun lam hlam x hx ↦ ?_⟩
  have hx1 : 1 < x := (one_lt_primePowTailThreshold lam).trans hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hsub : 0 < lam - 1 := sub_pos.mpr hlam
  have hlog : 0 < Real.log x := log_pos hx
  have hxpow : 0 < x ^ (lam - 1) := Real.rpow_pos_of_pos hx0 _
  set D : ℝ := (lam - 1) * x ^ (lam - 1) * Real.log x
  have hD_pos : 0 < D := mul_pos (mul_pos hsub hxpow) hlog
  have hJ_lt_invD : primePowTailIntegral x lam < 1 / D :=
    sub_pos.mp (sub_primePowTailIntegral_pos hlam hx1)
  have hJ_err : |primePowTailIntegral x lam - 1 / D| * D <
      lam ^ 2 / ((lam - 1) * Real.log x) := by
    have h1 := sub_primePowTailIntegral_lt hlam hx1
    rw [abs_sub_comm, abs_of_pos (sub_primePowTailIntegral_pos hlam hx1)]
    calc (1 / D - primePowTailIntegral x lam) * D
        < (1 / ((lam - 1) ^ 2 * x ^ (lam - 1) * (Real.log x) ^ 2)) * D :=
          mul_lt_mul_of_pos_right h1 hD_pos
      _ = 1 / ((lam - 1) * Real.log x) := by
          dsimp only [D]
          field_simp [hsub.ne', hxpow.ne', hlog.ne']
      _ < lam ^ 2 / ((lam - 1) * Real.log x) :=
          div_lt_div_of_pos_right (one_lt_pow₀ hlam two_ne_zero) (mul_pos hsub hlog)
  have hYJ_err : |primePowTailSum x lam - primePowTailIntegral x lam| * D ≤
      3 * C₀ * lam ^ 2 / ((lam - 1) * Real.log x) := by
    have h1 := mul_le_mul_of_nonneg_right (hYJ lam hlam x hx) hD_pos.le
    have hJ_D_le : primePowTailIntegral x lam * D ≤ 1 := by
      have := mul_lt_mul_of_pos_right hJ_lt_invD hD_pos
      rw [one_div_mul_cancel hD_pos.ne'] at this
      exact this.le
    have hpoly : (2 * (lam - 1) + lam) * (lam - 1) ≤ 3 * lam ^ 2 := by
      have hdiff : 3 * lam ^ 2 - (2 * (lam - 1) + lam) * (lam - 1) = 5 * lam - 2 := by ring
      linarith
    calc |primePowTailSum x lam - primePowTailIntegral x lam| * D
        ≤ C₀ * (2 / (x ^ (lam - 1) * (Real.log x) ^ 2) +
            lam * primePowTailIntegral x lam / Real.log x) * D := h1
      _ = C₀ * (2 * (lam - 1) / Real.log x +
            lam * (primePowTailIntegral x lam * D) / Real.log x) := by
          dsimp only [D]
          field_simp [hxpow.ne', hlog.ne']
      _ ≤ C₀ * (2 * (lam - 1) / Real.log x + lam * 1 / Real.log x) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC₀.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hJ_D_le (zero_lt_one.trans hlam).le) hlog.le
      _ = C₀ * ((2 * (lam - 1) + lam) * (lam - 1)) / ((lam - 1) * Real.log x) := by
          field_simp [hsub.ne', hlog.ne']
      _ ≤ C₀ * (3 * lam ^ 2) / ((lam - 1) * Real.log x) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC₀.le)
            (mul_pos hsub hlog).le
      _ = 3 * C₀ * lam ^ 2 / ((lam - 1) * Real.log x) := by ring
  have hsplit_delta : primePowTailDelta x lam =
      (primePowTailSum x lam - primePowTailIntegral x lam) * D +
        (primePowTailIntegral x lam - 1 / D) * D := by
    rw [primePowTailDelta_def]
    have : (1 / D) * D = 1 := one_div_mul_cancel hD_pos.ne'
    calc primePowTailSum x lam * D - 1
        = primePowTailSum x lam * D - (1 / D) * D := by rw [this]
      _ = (primePowTailSum x lam - primePowTailIntegral x lam) * D +
            (primePowTailIntegral x lam - 1 / D) * D := by ring
  rw [hsplit_delta]
  calc |(primePowTailSum x lam - primePowTailIntegral x lam) * D +
          (primePowTailIntegral x lam - 1 / D) * D|
      ≤ |primePowTailSum x lam - primePowTailIntegral x lam| * D +
          |primePowTailIntegral x lam - 1 / D| * D := by
        have htri := abs_add_le ((primePowTailSum x lam - primePowTailIntegral x lam) * D)
          ((primePowTailIntegral x lam - 1 / D) * D)
        rwa [abs_mul _ D, abs_mul _ D, abs_of_pos hD_pos] at htri
    _ < 3 * C₀ * lam ^ 2 / ((lam - 1) * Real.log x) +
          lam ^ 2 / ((lam - 1) * Real.log x) := add_lt_add_of_le_of_lt hYJ_err hJ_err
    _ = (3 * C₀ + 1) * lam ^ 2 / ((lam - 1) * Real.log x) := by ring

/-- Bounded-exponent specialization matching `(2.2)` verbatim on $(1, \Lambda]$: for every
$\Lambda > 1$, there exists $C_1 > 0$ such that for all $1 < \lambda \le \Lambda$ and all
$x > X_\lambda$, $|\delta(x, \lambda)| < C_1 / ((\lambda - 1) \log x)$. -/
theorem exists_abs_primePowTailDelta_lt_div_of_le (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ lam : ℝ, 1 < lam → lam ≤ Λ →
      ∀ x : ℝ, primePowTailThreshold lam < x →
        |primePowTailDelta x lam| < C₁ / ((lam - 1) * Real.log x) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_primePowTailDelta_lt_mul_sq_div
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  refine ⟨C₁ * Λ ^ 2, by positivity, fun lam hlam hlam_le x hx ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hden_pos : 0 < (lam - 1) * Real.log x := mul_pos (sub_pos.mpr hlam) (log_pos hx)
  refine (hbd lam hlam x hx).trans_le ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_pos.le hlam_le 2) hC₁.le) hden_pos.le

end StieltjesAbelAndRepairedBound

end Papers.arxiv_2201_02663
