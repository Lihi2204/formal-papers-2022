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

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Analytic Estimates for $\log \rho_n$ and Chebyshev Identities for $\log \sigma_n$

This file establishes the analytic estimates for the prime-series tail
$\sum_{p > x} \frac{\log p}{p(p - 1)}$, the higher prime-power sum
$\sum_p \sum_{i \ge 2} \lfloor n / p^i \rfloor \log p = \mathrm{c} \cdot n + O(\sqrt{n})$, the
asymptotic expansion $\log \rho_n = n \log n - (\mathrm{c} + 1) n + O(\sqrt{n})$, and the exact
Chebyshev $\theta$-function representations for $\log \rho_n$, $\log \sigma_n$, and their
difference $\log \sigma_n - \log \rho_n = \mathcal{S}(n)$.

## Main declarations

* `Papers.arxiv_2207_07957.summable_primeSeriesTerm_gt`,
  `Papers.arxiv_2207_07957.summable_primeSeriesTerm_ge`,
  `Papers.arxiv_2207_07957.tsum_primeSeriesTerm_gt_le`,
  `Papers.arxiv_2207_07957.tsum_primeSeriesTerm_ge_le`,
  `Papers.arxiv_2207_07957.isBigO_tsum_primeSeriesTerm_gt_Ici`,
  `Papers.arxiv_2207_07957.isBigO_tsum_primeSeriesTerm_gt_atTop`,
  `Papers.arxiv_2207_07957.isBigO_tsum_primeSeriesTerm_ge_Ici`,
  `Papers.arxiv_2207_07957.isBigO_tsum_primeSeriesTerm_ge_atTop`: summability and $O(1 / x)$
  tail bounds for $\sum_{p > x} \frac{\log p}{p(p - 1)}$ and
  $\sum_{p \ge x} \frac{\log p}{p(p - 1)}$ on $[1, \infty)$.
* `Papers.arxiv_2207_07957.exists_primeCounting_le_mul_div_log`: global Chebyshev upper bound
  $\pi(\lfloor x \rfloor) \le C \frac{x}{\log x}$ for all $x \ge 2$.
* `Papers.arxiv_2207_07957.primeHigherPowSum_le`,
  `Papers.arxiv_2207_07957.isBigO_primeHigherPowSum_sub_Ici`,
  `Papers.arxiv_2207_07957.isBigO_primeHigherPowSum_sub_atTop`: upper bound
  `primeHigherPowSum n ≤ primeSeriesConst * n` and $O(\sqrt{n})$ asymptotic approximation for
  $n \ge 1$.
* `Papers.arxiv_2207_07957.isBigO_log_factorial_sub`,
  `Papers.arxiv_2207_07957.log_factorial_eq_log_rho_add_primeHigherPowSum`,
  `Papers.arxiv_2207_07957.isBigO_log_rho_sub_atTop`: logarithmic Stirling bound
  $\log(n!) = n \log n - n + O(\log n)$, Legendre decomposition of $\log(n!)$, and the asymptotic
  expansion $\log \rho_n = n \log n - (\mathrm{c} + 1) n + O(\sqrt{n})$.
* `Papers.arxiv_2207_07957.log_rho_eq_sum_theta`,
  `Papers.arxiv_2207_07957.log_sigma_eq_sum_theta`,
  `Papers.arxiv_2207_07957.log_sigma_sub_log_rho_eq_primeFloorSum`: exact identities expressing
  $\log \rho_n$ and $\log \sigma_n$ as sums of Chebyshev's $\theta$-function and identifying
  $\log \sigma_n - \log \rho_n$ with $\mathcal{S}(n)$.

## Source correspondence

* `arXiv:2207.07957v1`, Section 4 (`\label{l2}`, pp. 10–11): $O(1 / x)$ estimate for
  $\sum_{p > x} \frac{\log p}{p(p - 1)}$ for $x \ge 1$.
* `arXiv:2207.07957v1`, Section 4 (`\label{p10}`, `\eqref{eq10}`, pp. 11–12): upper bound and
  $\mathrm{c} \cdot n + O(\sqrt{n})$ asymptotic for the higher prime-power sum.
* `arXiv:2207.07957v1`, Section 4 (`\label{t3}`, pp. 10, 12): asymptotic formula
  $\log \rho_n = n \log n - (\mathrm{c} + 1) n + O(\sqrt{n})$.
* `arXiv:2207.07957v1`, Section 4 (`\label{p4}`, `\eqref{eq14}`–`\eqref{eq16}`, pp. 12–13):
  Chebyshev $\theta$ representations of $\log \rho_n$, $\log \sigma_n$, and
  $\log \sigma_n - \log \rho_n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07957

open scoped Asymptotics

/-! ### Prime-Series Tail Estimates -/

/-- For every real cutoff $x$, the strict tail of `primeSeriesTerm` over $p > x$ is summable. -/
theorem summable_primeSeriesTerm_gt (x : ℝ) :
    Summable (fun p : ℕ ↦ if (x < p) then primeSeriesTerm p else 0) :=
  Summable.of_nonneg_of_le
    (fun p ↦ by split_ifs <;> [exact primeSeriesTerm_nonneg p; exact le_rfl])
    (fun p ↦ by split_ifs <;> [exact le_rfl; exact primeSeriesTerm_nonneg p])
    summable_primeSeriesTerm

/-- For every real cutoff $x$, the weak tail of `primeSeriesTerm` over $p \ge x$ is summable. -/
theorem summable_primeSeriesTerm_ge (x : ℝ) :
    Summable (fun p : ℕ ↦ if x ≤ (p : ℝ) then primeSeriesTerm p else 0) :=
  Summable.of_nonneg_of_le
    (fun p ↦ by split_ifs <;> [exact primeSeriesTerm_nonneg p; exact le_rfl])
    (fun p ↦ by split_ifs <;> [exact le_rfl; exact primeSeriesTerm_nonneg p])
    summable_primeSeriesTerm

private lemma sum_Ioc_dyadic_primeSeriesTerm_le {y : ℝ} (hy : 1 ≤ y) :
    ∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, primeSeriesTerm p ≤ 4 * Real.log 4 / y := by
  have hy0 : 0 < y := by linarith
  have hterm : ∀ p ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊,
      primeSeriesTerm p ≤ (2 / y ^ 2) * (if p.Prime then Real.log p else 0) := by
    intro p hp
    rw [Finset.mem_Ioc, Nat.floor_lt hy0.le] at hp
    by_cases hpp : p.Prime
    · simp only [primeSeriesTerm_of_prime hpp, hpp, ↓reduceIte]
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have hden : y ^ 2 / 2 ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith [hp.1]
      calc
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ Real.log p / (y ^ 2 / 2) := div_le_div₀ hlog_nn le_rfl (by positivity) hden
        _ = (2 / y ^ 2) * Real.log p := by ring
    · simp [hpp]
  have hsub : (Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊).filter Nat.Prime ⊆ Nat.primesLE ⌊2 * y⌋₊ := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have hsum_log : ∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, (if p.Prime then Real.log p else 0) ≤
      Chebyshev.theta (2 * y) := by
    rw [← Finset.sum_filter, Chebyshev.theta_eq_sum_primesLE]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
  calc
    ∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, primeSeriesTerm p
      ≤ ∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, (2 / y ^ 2) * (if p.Prime then Real.log p else 0) :=
        Finset.sum_le_sum hterm
    _ = (2 / y ^ 2) * ∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊2 * y⌋₊, (if p.Prime then Real.log p else 0) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 / y ^ 2) * Chebyshev.theta (2 * y) :=
        mul_le_mul_of_nonneg_left hsum_log (by positivity)
    _ ≤ (2 / y ^ 2) * (Real.log 4 * (2 * y)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (by positivity)
    _ = 4 * Real.log 4 / y := by
        field_simp [hy0.ne']
        ring

private lemma sum_Ioc_two_pow_primeSeriesTerm_le {x : ℝ} (hx : 1 ≤ x) (K : ℕ) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ K * x⌋₊, primeSeriesTerm p ≤
      (4 * Real.log 4 / x) * ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) := by
  have hx0 : 0 < x := by linarith
  have hdecomp : ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ K * x⌋₊, primeSeriesTerm p =
      ∑ k ∈ Finset.range K,
        ∑ p ∈ Finset.Ioc ⌊(2 : ℝ) ^ k * x⌋₊ ⌊(2 : ℝ) ^ (k + 1) * x⌋₊, primeSeriesTerm p := by
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 : ⌊x⌋₊ ≤ ⌊(2 : ℝ) ^ K * x⌋₊ := by
        refine Nat.floor_mono ?_
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        nlinarith
      have h2 : ⌊(2 : ℝ) ^ K * x⌋₊ ≤ ⌊(2 : ℝ) ^ (K + 1) * x⌋₊ := by
        refine Nat.floor_mono ?_
        rw [pow_succ']
        have hnn : 0 ≤ (2 : ℝ) ^ K * x := by positivity
        linarith
      rw [← Finset.sum_Ioc_consecutive _ h1 h2, ih, Finset.sum_range_succ]
  rw [hdecomp, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hy1 : 1 ≤ (2 : ℝ) ^ k * x := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hmul : (2 : ℝ) ^ (k + 1) * x = 2 * ((2 : ℝ) ^ k * x) := by ring
  rw [hmul]
  refine (sum_Ioc_dyadic_primeSeriesTerm_le hy1).trans_eq ?_
  rw [one_div_pow]
  field_simp [hx0.ne']

/-- Explicit uniform upper bound $\sum_{p > x} \frac{\log p}{p(p - 1)} \le \frac{8 \log 4}{x}$ for
all $x \ge 1$. -/
theorem tsum_primeSeriesTerm_gt_le {x : ℝ} (hx : 1 ≤ x) :
    (∑' p : ℕ, if x < (p : ℝ) then primeSeriesTerm p else 0) ≤ 8 * Real.log 4 / x := by
  have hx0 : 0 < x := by linarith
  refine (summable_primeSeriesTerm_gt x).tsum_le_of_sum_le fun s ↦ ?_
  let K : ℕ := s.sup id
  have hsub : s.filter (fun p : ℕ ↦ x < (p : ℝ)) ⊆ Finset.Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ K * x⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Ioc, Nat.floor_lt hx0.le]
    refine ⟨hp.2, Nat.le_floor ?_⟩
    have hpK : p ≤ K := Finset.le_sup (f := id) hp.1
    have hpow_nat : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
    have hp_pow : (p : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hpK.trans hpow_nat
    have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
    nlinarith
  have hgeom : ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
    have hsimp : ((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ K := by ring
    linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc
    (∑ p ∈ s, if x < (p : ℝ) then primeSeriesTerm p else 0)
      = ∑ p ∈ s.filter (fun p : ℕ ↦ x < (p : ℝ)), primeSeriesTerm p := by
        rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊(2 : ℝ) ^ K * x⌋₊, primeSeriesTerm p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ primeSeriesTerm_nonneg p
    _ ≤ (4 * Real.log 4 / x) * ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) :=
        sum_Ioc_two_pow_primeSeriesTerm_le hx K
    _ ≤ (4 * Real.log 4 / x) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 8 * Real.log 4 / x := by ring

/-- Explicit uniform upper bound $\sum_{p \ge x} \frac{\log p}{p(p - 1)} \le \frac{16 \log 4}{x}$
for all $x \ge 1$. -/
theorem tsum_primeSeriesTerm_ge_le {x : ℝ} (hx : 1 ≤ x) :
    (∑' p : ℕ, if x ≤ (p : ℝ) then primeSeriesTerm p else 0) ≤ 16 * Real.log 4 / x := by
  let y : ℝ := max 1 (x / 2)
  have hy1 : 1 ≤ y := le_max_left 1 (x / 2)
  have hx_div : x / 2 ≤ y := le_max_right 1 (x / 2)
  have hx0 : 0 < x := by linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hle : ∀ p : ℕ,
      (if x ≤ (p : ℝ) then primeSeriesTerm p else 0) ≤
        if y < (p : ℝ) then primeSeriesTerm p else 0 := by
    intro p
    by_cases hpp : p.Prime
    · split_ifs with hxp hyp
      · exact le_rfl
      · exfalso
        apply hyp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        exact max_lt (by linarith) (by linarith)
      · exact primeSeriesTerm_nonneg p
      · exact le_rfl
    · simp [primeSeriesTerm_of_not_prime hpp]
  calc
    (∑' p : ℕ, if x ≤ (p : ℝ) then primeSeriesTerm p else 0)
      ≤ ∑' p : ℕ, if y < (p : ℝ) then primeSeriesTerm p else 0 :=
        (summable_primeSeriesTerm_ge x).tsum_le_tsum hle (summable_primeSeriesTerm_gt y)
    _ ≤ 8 * Real.log 4 / y := tsum_primeSeriesTerm_gt_le hy1
    _ ≤ 8 * Real.log 4 / (x / 2) := div_le_div₀ (by positivity) le_rfl (by positivity) hx_div
    _ = 16 * Real.log 4 / x := by ring

/-- Uniform $O(1 / x)$ estimate on $[1, \infty)$ for the strict prime-series tail
$\sum_{p > x} \frac{\log p}{p(p - 1)}$. -/
theorem isBigO_tsum_primeSeriesTerm_gt_Ici :
    (fun x : ℝ ↦ ∑' p : ℕ, if x < (p : ℝ) then primeSeriesTerm p else 0) =O[
      Filter.principal (Set.Ici (1 : ℝ))] (fun x : ℝ ↦ 1 / x) := by
  refine Asymptotics.IsBigO.of_bound (8 * Real.log 4) ?_
  rw [Filter.eventually_principal]
  intro x hx
  rw [Set.mem_Ici] at hx
  have hnn : 0 ≤ ∑' p : ℕ, if x < (p : ℝ) then primeSeriesTerm p else 0 :=
    tsum_nonneg fun p ↦ by split_ifs <;> [exact primeSeriesTerm_nonneg p; exact le_rfl]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / x), mul_one_div]
  exact tsum_primeSeriesTerm_gt_le hx

/-- Asymptotic $O(1 / x)$ estimate as $x \to \infty$ for the strict prime-series tail
$\sum_{p > x} \frac{\log p}{p(p - 1)}$. -/
theorem isBigO_tsum_primeSeriesTerm_gt_atTop :
    (fun x : ℝ ↦ ∑' p : ℕ, if x < (p : ℝ) then primeSeriesTerm p else 0) =O[Filter.atTop]
      (fun x : ℝ ↦ 1 / x) :=
  isBigO_tsum_primeSeriesTerm_gt_Ici.mono
    (Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop 1))

/-- Uniform $O(1 / x)$ estimate on $[1, \infty)$ for the weak prime-series tail
$\sum_{p \ge x} \frac{\log p}{p(p - 1)}$. -/
theorem isBigO_tsum_primeSeriesTerm_ge_Ici :
    (fun x : ℝ ↦ ∑' p : ℕ, if x ≤ (p : ℝ) then primeSeriesTerm p else 0) =O[
      Filter.principal (Set.Ici (1 : ℝ))] (fun x : ℝ ↦ 1 / x) := by
  refine Asymptotics.IsBigO.of_bound (16 * Real.log 4) ?_
  rw [Filter.eventually_principal]
  intro x hx
  rw [Set.mem_Ici] at hx
  have hnn : 0 ≤ ∑' p : ℕ, if x ≤ (p : ℝ) then primeSeriesTerm p else 0 :=
    tsum_nonneg fun p ↦ by split_ifs <;> [exact primeSeriesTerm_nonneg p; exact le_rfl]
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / x), mul_one_div]
  exact tsum_primeSeriesTerm_ge_le hx

/-- Asymptotic $O(1 / x)$ estimate as $x \to \infty$ for the weak prime-series tail
$\sum_{p \ge x} \frac{\log p}{p(p - 1)}$. -/
theorem isBigO_tsum_primeSeriesTerm_ge_atTop :
    (fun x : ℝ ↦ ∑' p : ℕ, if x ≤ (p : ℝ) then primeSeriesTerm p else 0) =O[Filter.atTop]
      (fun x : ℝ ↦ 1 / x) :=
  isBigO_tsum_primeSeriesTerm_ge_Ici.mono
    (Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop 1))

/-! ### Chebyshev Upper Bound for Prime Counting -/

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith

/-- Global Chebyshev upper bound on the prime-counting function: there exists $C > 0$ such that
$\pi(\lfloor x \rfloor) \le C \frac{x}{\log x}$ for every real $x \ge 2$. -/
theorem exists_primeCounting_le_mul_div_log :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x) := by
  refine ⟨2 * Real.log 4 + 2, ?_, fun x hx ↦ ?_⟩
  · have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  · have hx1 : 1 < x := by linarith
    have hx0 : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hpi := Chebyshev.pi_le_log4_mul_div hx1
    rw [Real.log_sqrt hx0.le] at hpi
    have hsqrt : Real.sqrt x ≤ 2 * (x / Real.log x) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      have hlog := log_le_two_mul_sqrt hx0
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      nlinarith [Real.sqrt_nonneg x]
    have hfirst : Real.log 4 * x / (Real.log x / 2) = 2 * Real.log 4 * (x / Real.log x) := by ring
    linarith

/-! ### Asymptotics of the Higher Prime-Power Sum -/

/-- For every natural number $n$, the higher prime-power sum is bounded above by $\mathrm{c} n$,
where $\mathrm{c}$ is `primeSeriesConst`. -/
theorem primeHigherPowSum_le (n : ℕ) : primeHigherPowSum n ≤ primeSeriesConst * n := by
  rw [primeHigherPowSum_def, primeSeriesConst_def, ← tsum_mul_right]
  refine (summable_primeHigherPowTerm n).tsum_le_tsum (fun p ↦ ?_)
    (summable_primeSeriesTerm.mul_right (n : ℝ))
  by_cases hp : p.Prime
  · simp only [hp, ↓reduceIte, primeSeriesTerm_of_prime]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hgeom_hasSum : HasSum (fun j : ℕ ↦ ((n : ℝ) / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ j)
        (((n : ℝ) / (p : ℝ) ^ 2) * (1 - (p : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))).mul_left _
    have hterm_le : ∀ j : ℕ,
        ((n / p ^ (j + 2) : ℕ) : ℝ) ≤ ((n : ℝ) / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ j := by
      intro j
      have hdiv : ((n / p ^ (j + 2) : ℕ) : ℝ) * (p : ℝ) ^ (j + 2) ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n (p ^ (j + 2))
      rw [← le_div_iff₀ (by positivity)] at hdiv
      refine hdiv.trans_eq ?_
      rw [pow_add, inv_pow]
      ring
    have htsum_le : (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) ≤
        (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      calc
        (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ))
          ≤ ∑' j : ℕ, ((n : ℝ) / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ j :=
            (summable_div_pow_add_two hp.one_lt).tsum_le_tsum hterm_le hgeom_hasSum.summable
        _ = ((n : ℝ) / (p : ℝ) ^ 2) * (1 - (p : ℝ)⁻¹)⁻¹ := hgeom_hasSum.tsum_eq
        _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            field_simp [hp0.ne', hp1.ne']
    calc
      (∑' j : ℕ, ((n / p ^ (j + 2) : ℕ) : ℝ)) * Real.log p
        ≤ ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p :=
          mul_le_mul_of_nonneg_right htsum_le hlog_nn
      _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) * n := by ring
  · simp [hp]

private lemma primeHigherPowSum_nonneg (n : ℕ) : 0 ≤ primeHigherPowSum n := by
  rw [primeHigherPowSum_eq_sum]
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hsum : 0 ≤ ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact mul_nonneg hsum hlog

private lemma sum_Ico_inv_pow_eq {q : ℝ} (hq0 : q ≠ 0) (hq1 : q - 1 ≠ 0) {e : ℕ} (he : 2 ≤ e) :
    (∑ i ∈ Finset.Ico 2 (e + 1), (q⁻¹) ^ i) =
      1 / (q * (q - 1)) - 1 / (q ^ e * (q - 1)) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : e + 1 - 2 = e - 1 := by omega
  rw [hlen]
  have hterm : ∀ j : ℕ, (q⁻¹) ^ (2 + j) =
      (1 / (q - 1)) * ((q⁻¹) ^ (j + 1) - (q⁻¹) ^ (j + 2)) := by
    intro j
    rw [show 2 + j = j + 2 by omega, pow_succ, pow_succ]
    field_simp [hq0, hq1]
  simp_rw [hterm, ← Finset.mul_sum]
  let g : ℕ → ℝ := fun j ↦ (q⁻¹) ^ (j + 1)
  have hg : ∑ j ∈ Finset.range (e - 1), (g j - g (j + 1)) = g 0 - g (e - 1) :=
    Finset.sum_range_sub' g (e - 1)
  change (1 / (q - 1)) * ∑ j ∈ Finset.range (e - 1), (g j - g (j + 1)) = _
  rw [hg]
  simp only [g, zero_add, show e - 1 + 1 = e by omega, inv_pow]
  field_simp [hq0, hq1]

private lemma primeSeriesConst_sub_sum_primesLE_sqrt (n : ℕ) :
    primeSeriesConst - ∑ p ∈ Nat.primesLE (Nat.sqrt n), primeSeriesTerm p =
      ∑' p : ℕ, if Real.sqrt n < (p : ℝ) then primeSeriesTerm p else 0 := by
  have hfin : Summable (fun p : ℕ ↦
      if p ∈ Nat.primesLE (Nat.sqrt n) then primeSeriesTerm p else 0) :=
    summable_of_ne_finset_zero (s := Nat.primesLE (Nat.sqrt n)) fun p hp ↦ by simp [hp]
  have hsum_eq : (∑' p : ℕ, if p ∈ Nat.primesLE (Nat.sqrt n) then primeSeriesTerm p else 0) =
      ∑ p ∈ Nat.primesLE (Nat.sqrt n), primeSeriesTerm p := by
    rw [tsum_eq_sum (s := Nat.primesLE (Nat.sqrt n)) fun p hp ↦ by simp [hp]]
    exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
  have hsplit : primeSeriesConst =
      (∑ p ∈ Nat.primesLE (Nat.sqrt n), primeSeriesTerm p) +
        ∑' p : ℕ, if Real.sqrt n < (p : ℝ) then primeSeriesTerm p else 0 := by
    rw [primeSeriesConst_def, ← hsum_eq,
      ← hfin.tsum_add (summable_primeSeriesTerm_gt (Real.sqrt n))]
    congr 1 with p
    by_cases hp : p.Prime
    · have hiff : p ∈ Nat.primesLE (Nat.sqrt n) ↔ (p : ℝ) ≤ Real.sqrt n := by
        rw [Nat.mem_primesLE, and_iff_left hp, Nat.le_sqrt', Real.le_sqrt (Nat.cast_nonneg p)
          (Nat.cast_nonneg n)]
        exact_mod_cast Iff.rfl
      by_cases hle : (p : ℝ) ≤ Real.sqrt n
      · have h1 : p ∈ Nat.primesLE (Nat.sqrt n) := hiff.mpr hle
        have h2 : ¬Real.sqrt n < (p : ℝ) := not_lt.mpr hle
        simp [h1, h2]
      · have h1 : p ∉ Nat.primesLE (Nat.sqrt n) := mt hiff.mp hle
        have h2 : Real.sqrt n < (p : ℝ) := lt_of_not_ge hle
        simp [h1, h2]
    · have hnotmem : p ∉ Nat.primesLE (Nat.sqrt n) := fun hm ↦ hp (Nat.prime_of_mem_primesLE hm)
      simp [hnotmem, hp]
  linarith

private lemma primeSeriesConst_mul_sub_primeHigherPowSum_le_of_four_le {C : ℝ}
    (hpi : ∀ x : ℝ, 2 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x))
    {n : ℕ} (hn : 4 ≤ n) :
    primeSeriesConst * n - primeHigherPowSum n ≤ (10 * Real.log 4 + 2 * C) * Real.sqrt n := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsqrt_two : 2 ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsqrt_one : 1 ≤ Real.sqrt n := by linarith
  have hsqrt_pos : 0 < Real.sqrt n := by linarith
  -- Lower bound for each prime `p ≤ √n`
  have hterm_ge : ∀ p ∈ Nat.primesLE (Nat.sqrt n),
      (n : ℝ) * primeSeriesTerm p -
          (n : ℝ) * (Real.log p / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1))) -
          ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p ≤
        (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le : p ≤ Nat.sqrt n := Nat.le_of_mem_primesLE hp
    have hp2_le : p ^ 2 ≤ n := by
      have h1 := Nat.le_sqrt.mp hp_le
      nlinarith
    have he2 : 2 ≤ Nat.log p n := Nat.le_log_of_pow_le hpp.one_lt hp2_le
    have hp2_real : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hfloor_ge : ∀ i ∈ Finset.Ico 2 (Nat.log p n + 1),
        (n : ℝ) * ((p : ℝ)⁻¹) ^ i - 1 ≤ ((n / p ^ i : ℕ) : ℝ) := by
      intro i _
      have hpow_pos : (0 : ℝ) < (p : ℝ) ^ i := by positivity
      have hmod : n < p ^ i * (n / p ^ i) + p ^ i := by
        have hlt := Nat.mod_lt n (pow_pos hpp.pos i)
        have hdiv := Nat.div_add_mod n (p ^ i)
        omega
      have hmod_real : (n : ℝ) ≤ (p : ℝ) ^ i * ((n / p ^ i : ℕ) : ℝ) + (p : ℝ) ^ i := by
        exact_mod_cast hmod.le
      rw [inv_pow, ← div_eq_mul_inv, sub_le_iff_le_add, div_le_iff₀ hpow_pos]
      linarith
    have hsum_ge : (n : ℝ) * (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((p : ℝ)⁻¹) ^ i) -
          ((Nat.log p n - 1 : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) := by
      calc
        (n : ℝ) * (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((p : ℝ)⁻¹) ^ i) -
            ((Nat.log p n - 1 : ℕ) : ℝ)
          = ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n : ℝ) * ((p : ℝ)⁻¹) ^ i - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
              nsmul_eq_mul, mul_one, show Nat.log p n + 1 - 2 = Nat.log p n - 1 by omega]
        _ ≤ ∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ) :=
            Finset.sum_le_sum hfloor_ge
    rw [sum_Ico_inv_pow_eq hp0 hp1 he2] at hsum_ge
    have hmul := mul_le_mul_of_nonneg_right hsum_ge hlog_nn
    rw [primeSeriesTerm_of_prime hpp]
    refine le_trans ?_ hmul
    ring_nf
    exact le_rfl
  have hsum_lower := Finset.sum_le_sum hterm_ge
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_lower
  rw [← primeHigherPowSum_eq_sum] at hsum_lower
  -- Estimate T₁: tail of `primeSeriesTerm`
  have hT1 : (n : ℝ) * (primeSeriesConst - ∑ p ∈ Nat.primesLE (Nat.sqrt n), primeSeriesTerm p) ≤
      8 * Real.log 4 * Real.sqrt n := by
    rw [primeSeriesConst_sub_sum_primesLE_sqrt]
    calc
      (n : ℝ) * (∑' p : ℕ, if Real.sqrt n < (p : ℝ) then primeSeriesTerm p else 0)
        ≤ (n : ℝ) * (8 * Real.log 4 / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (tsum_primeSeriesTerm_gt_le hsqrt_one) hn_pos.le
      _ = 8 * Real.log 4 * Real.sqrt n := by
          have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
          field_simp [hsqrt_pos.ne']
          nlinarith
  -- Estimate T₂: `n * ∑ log p / (p ^ e_p * (p - 1))`
  have hT2 : (n : ℝ) *
      (∑ p ∈ Nat.primesLE (Nat.sqrt n), Real.log p / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1))) ≤
      2 * Real.log 4 * Real.sqrt n := by
    rw [Finset.mul_sum]
    have hpt : ∀ p ∈ Nat.primesLE (Nat.sqrt n),
        (n : ℝ) * (Real.log p / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1))) ≤ 2 * Real.log p := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp2_real : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have hpow_gt : (n : ℝ) ≤ (p : ℝ) ^ (Nat.log p n + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self hpp.one_lt n).le
      rw [pow_succ] at hpow_gt
      have hden : (n : ℝ) / 2 ≤ (p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1) := by
        have hp_sub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hpow_nn : (0 : ℝ) ≤ (p : ℝ) ^ Nat.log p n := by positivity
        nlinarith
      calc
        (n : ℝ) * (Real.log p / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1)))
          ≤ (n : ℝ) * (Real.log p / ((n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ hlog_nn le_rfl (by positivity) hden) hn_pos.le
        _ = 2 * Real.log p := by
            field_simp [hn_pos.ne']
    have hsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
      exact_mod_cast Nat.sqrt_le' n
    calc
      ∑ p ∈ Nat.primesLE (Nat.sqrt n),
          (n : ℝ) * (Real.log p / ((p : ℝ) ^ Nat.log p n * ((p : ℝ) - 1)))
        ≤ ∑ p ∈ Nat.primesLE (Nat.sqrt n), 2 * Real.log p := Finset.sum_le_sum hpt
      _ = 2 * Chebyshev.theta (Nat.sqrt n) := by
          rw [← Finset.mul_sum, Chebyshev.theta_eq_sum_primesLE_log]
      _ ≤ 2 * Chebyshev.theta (Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_mono hsqrt_le) (by norm_num)
      _ ≤ 2 * (Real.log 4 * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hsqrt_pos.le) (by norm_num)
      _ = 2 * Real.log 4 * Real.sqrt n := by ring
  -- Estimate T₃: `∑ (e_p - 1) * log p`
  have hT3 : (∑ p ∈ Nat.primesLE (Nat.sqrt n), ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p) ≤
      2 * C * Real.sqrt n := by
    have hpt : ∀ p ∈ Nat.primesLE (Nat.sqrt n),
        ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p ≤ Real.log n := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hlog_nn : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      have hsub_le : ((Nat.log p n - 1 : ℕ) : ℝ) ≤ (Nat.log p n : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      have hpow_le : (p : ℝ) ^ Nat.log p n ≤ n := by
        exact_mod_cast Nat.pow_log_le_self p (by omega : n ≠ 0)
      calc
        ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p
          ≤ (Nat.log p n : ℝ) * Real.log p := mul_le_mul_of_nonneg_right hsub_le hlog_nn
        _ = Real.log ((p : ℝ) ^ Nat.log p n) := (Real.log_pow (p : ℝ) (Nat.log p n)).symm
        _ ≤ Real.log n := Real.log_le_log (pow_pos hp_pos _) hpow_le
    have hfloor_sqrt : ⌊Real.sqrt n⌋₊ = Nat.sqrt n := by
      refine le_antisymm ?_ ?_
      · rw [Nat.le_sqrt]
        have hfl : (⌊Real.sqrt n⌋₊ : ℝ) ≤ Real.sqrt n := Nat.floor_le hsqrt_pos.le
        have hsq : (⌊Real.sqrt n⌋₊ : ℝ) * (⌊Real.sqrt n⌋₊ : ℝ) ≤ n := by
          have := mul_self_le_mul_self (Nat.cast_nonneg _) hfl
          rwa [Real.mul_self_sqrt hn_pos.le] at this
        exact_mod_cast hsq
      · refine Nat.le_floor ?_
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
        exact_mod_cast Nat.sqrt_le' n
    have hlog_sqrt_pos : 0 < Real.log (Real.sqrt n) := Real.log_pos (by linarith)
    have hlog_n_nn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    calc
      (∑ p ∈ Nat.primesLE (Nat.sqrt n), ((Nat.log p n - 1 : ℕ) : ℝ) * Real.log p)
        ≤ ∑ _p ∈ Nat.primesLE (Nat.sqrt n), Real.log n := Finset.sum_le_sum hpt
      _ = (Nat.primeCounting ⌊Real.sqrt n⌋₊ : ℝ) * Real.log n := by
          rw [Finset.sum_const, Nat.primesLE_card_eq_primeCounting, hfloor_sqrt, nsmul_eq_mul]
      _ ≤ (C * (Real.sqrt n / Real.log (Real.sqrt n))) * Real.log n :=
          mul_le_mul_of_nonneg_right (hpi (Real.sqrt n) hsqrt_two) hlog_n_nn
      _ = 2 * C * Real.sqrt n := by
          have hls : Real.log (Real.sqrt n) = Real.log n / 2 := Real.log_sqrt hn_pos.le
          have hln : Real.log n = 2 * Real.log (Real.sqrt n) := by linarith
          rw [hln]
          field_simp [hlog_sqrt_pos.ne']
  linarith

/-- Uniform $O(\sqrt{n})$ error bound for $n \ge 1$ approximating `primeHigherPowSum n` by
$\mathrm{c} \cdot n$. -/
theorem isBigO_primeHigherPowSum_sub_Ici :
    (fun n : ℕ ↦ primeHigherPowSum n - primeSeriesConst * n) =O[Filter.principal (Set.Ici 1)]
      (fun n : ℕ ↦ Real.sqrt n) := by
  obtain ⟨C, hC_pos, hpi⟩ := exists_primeCounting_le_mul_div_log
  let M : ℝ := max (3 * primeSeriesConst) (10 * Real.log 4 + 2 * C)
  refine Asymptotics.IsBigO.of_bound M ?_
  rw [Filter.eventually_principal]
  intro n hn
  rw [Set.mem_Ici] at hn
  have hle_top : primeHigherPowSum n ≤ primeSeriesConst * n := primeHigherPowSum_le n
  have hnorm_lhs : ‖primeHigherPowSum n - primeSeriesConst * n‖ =
      primeSeriesConst * n - primeHigherPowSum n := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_top)]
  rw [hnorm_lhs, Real.norm_of_nonneg (Real.sqrt_nonneg n)]
  rcases lt_or_ge n 4 with hn4 | hn4
  · have hn_le3 : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hsqrt_ge1 : 1 ≤ Real.sqrt n := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg n)]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hc_pos : 0 < primeSeriesConst := primeSeriesConst_pos
    have hM1 : 3 * primeSeriesConst ≤ M := le_max_left _ _
    have hnn : 0 ≤ primeHigherPowSum n := primeHigherPowSum_nonneg n
    nlinarith
  · have hM2 : 10 * Real.log 4 + 2 * C ≤ M := le_max_right _ _
    exact (primeSeriesConst_mul_sub_primeHigherPowSum_le_of_four_le hpi hn4).trans
      (mul_le_mul_of_nonneg_right hM2 (Real.sqrt_nonneg n))

/-- Asymptotic $O(\sqrt{n})$ error bound as $n \to \infty$ approximating `primeHigherPowSum n` by
$\mathrm{c} \cdot n$. -/
theorem isBigO_primeHigherPowSum_sub_atTop :
    (fun n : ℕ ↦ primeHigherPowSum n - primeSeriesConst * n) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.sqrt n) :=
  isBigO_primeHigherPowSum_sub_Ici.mono
    (Filter.le_principal_iff.mpr (Filter.eventually_ge_atTop 1))

/-! ### Stirling Approximation, Legendre Decomposition, and $\log \rho_n$ -/

/-- Logarithmic Stirling estimate $\log(n!) = n \log n - n + O(\log n)$ as $n \to \infty$. -/
theorem isBigO_log_factorial_sub :
    (fun n : ℕ ↦ Real.log n.factorial - ((n : ℝ) * Real.log n - n)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log n) := by
  refine Asymptotics.IsBigO.of_bound (1 / 2 + 1 / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlog_pos : 0 < Real.log n := hlog2_pos.trans_le hlog_ge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hform_n : Real.log (Stirling.stirlingSeq (m + 1)) =
      Real.log (m + 1).factorial - (Real.log 2 + Real.log (m + 1 : ℕ)) / 2 -
        ((m + 1 : ℕ) * Real.log (m + 1 : ℕ) - (m + 1 : ℕ)) := by
    rw [Stirling.log_stirlingSeq_formula (m + 1),
      Real.log_mul (by norm_num) hn_pos.ne',
      Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hlow := Stirling.log_stirlingSeq_bounded_by_constant m
  have hnonneg : 0 ≤ Real.log (m + 1).factorial -
      ((m + 1 : ℕ) * Real.log (m + 1 : ℕ) - (m + 1 : ℕ)) := by linarith
  have hanti : Real.log (Stirling.stirlingSeq (m + 1)) ≤ Real.log (Stirling.stirlingSeq 1) :=
    Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  have hform_1 : Real.log (Stirling.stirlingSeq 1) = 1 - Real.log 2 / 2 := by
    rw [Stirling.stirlingSeq_one, Real.log_div (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp, Real.log_sqrt (by norm_num)]
  have hupp1 : Real.log (m + 1).factorial - ((m + 1 : ℕ) * Real.log (m + 1 : ℕ) - (m + 1 : ℕ)) ≤
      Real.log (m + 1 : ℕ) / 2 + 1 := by linarith
  have hone_le : 1 ≤ (1 / Real.log 2) * Real.log (m + 1 : ℕ) := by
    rw [one_div_mul_eq_div, one_le_div hlog2_pos]
    exact hlog_ge
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hlog_pos.le]
  linarith

/-- Legendre decomposition of $\log(n!)$ into $\log \rho_n$ plus the higher prime-power sum
`primeHigherPowSum n`. -/
theorem log_factorial_eq_log_rho_add_primeHigherPowSum (n : ℕ) :
    Real.log n.factorial = Real.log (rho n) + primeHigherPowSum n := by
  have hsub_pf : n.factorial.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ n := le_of_not_gt fun hlt ↦ by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      exact hp (Nat.factorization_factorial_eq_zero_of_lt hlt)
    exact Nat.mem_primesLE.mpr ⟨hp_le, hpp⟩
  have hfac_eq : n.factorial = ∏ p ∈ Nat.primesLE n, p ^ (n.factorial.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_subset hsub_pf fun p _ hnot ↦ ?_
    rw [← Nat.support_factorization] at hnot
    rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]
  have hlog_fac : Real.log n.factorial =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * Real.log p := by
    conv_lhs => rw [hfac_eq]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero)
  have hsplit_p : ∀ p ∈ Nat.primesLE n,
      (n.factorial.factorization p : ℝ) * Real.log p =
        ((n / p : ℕ) : ℝ) * Real.log p +
          (∑ i ∈ Finset.Ico 2 (Nat.log p n + 1), ((n / p ^ i : ℕ) : ℝ)) * Real.log p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le : p ≤ n := Nat.le_of_mem_primesLE hp
    have hlog1 : 1 ≤ Nat.log p n := Nat.log_pos hpp.one_lt hp_le
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_self (Nat.log p n)),
      ← Finset.sum_Ico_consecutive (f := fun i ↦ n / p ^ i) (m := 1) (n := 2)
        (k := Nat.log p n + 1) (by omega) (by omega),
      Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one, Nat.cast_add, Nat.cast_sum, add_mul]
  rw [hlog_fac, Finset.sum_congr rfl hsplit_p, Finset.sum_add_distrib, ← log_rho,
    primeHigherPowSum_eq_sum]
  congr 1
  refine (Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)).symm
  · rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.sqrt_le_self n), hp.2⟩
  · have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    rw [Nat.mem_primesLE] at hnot
    have hgt : Nat.sqrt n < p := lt_of_not_ge fun hle ↦ hnot ⟨hle, hpp⟩
    have hn_lt : n < p ^ 2 := Nat.sqrt_lt'.mp hgt
    have hlog_lt : Nat.log p n < 2 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact (Nat.log_lt_iff_lt_pow hpp.one_lt hn0).mpr hn_lt
    have hempty : Finset.Ico 2 (Nat.log p n + 1) = ∅ :=
      Finset.Ico_eq_empty_of_le (by omega)
    simp [hempty]

/-- Asymptotic expansion $\log \rho_n = n \log n - (\mathrm{c} + 1) n + O(\sqrt{n})$ as
$n \to \infty$, where $\mathrm{c}$ is `primeSeriesConst`. -/
theorem isBigO_log_rho_sub_atTop :
    (fun n : ℕ ↦ Real.log (rho n) - ((n : ℝ) * Real.log n - (primeSeriesConst + 1) * n)) =O[
      Filter.atTop] (fun n : ℕ ↦ Real.sqrt n) := by
  have hlog_le_sqrt : (fun n : ℕ ↦ Real.log n) =O[Filter.atTop] (fun n : ℕ ↦ Real.sqrt n) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg (Real.sqrt_nonneg n)]
    exact log_le_two_mul_sqrt hn_pos
  have hstirling_sqrt := isBigO_log_factorial_sub.trans hlog_le_sqrt
  have hdiff := hstirling_sqrt.sub isBigO_primeHigherPowSum_sub_atTop
  refine hdiff.congr' (Filter.Eventually.of_forall fun n ↦ ?_) Filter.EventuallyEq.rfl
  have hleg := log_factorial_eq_log_rho_add_primeHigherPowSum n
  linarith

/-! ### Chebyshev $\theta$ Identities for $\log \rho_n$, $\log \sigma_n$, and $\mathcal{S}(n)$ -/

/-- Representation of $\log \rho_n$ in terms of Chebyshev's $\theta$-function:
$\log \rho_n = \sum_{k=1}^n \theta(n / k)$ for every natural number $n$. -/
theorem log_rho_eq_sum_theta (n : ℕ) :
    Real.log (rho n) = ∑ k ∈ Finset.Icc 1 n, Chebyshev.theta ((n : ℝ) / k) := by
  rw [log_rho]
  have htheta : ∀ k ∈ Finset.Icc 1 n,
      Chebyshev.theta ((n : ℝ) / k) =
        ∑ p ∈ Nat.primesLE n, if p ≤ n / k then Real.log p else 0 := by
    intro k hk
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_div_eq_div, ← Finset.sum_filter]
    have hfilt : (Nat.primesLE n).filter (fun p ↦ p ≤ n / k) = Nat.primesLE (n / k) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      have hdiv_le : n / k ≤ n := Nat.div_le_self n k
      exact ⟨fun ⟨⟨_, hp⟩, hpk⟩ ↦ ⟨hpk, hp⟩, fun ⟨hpk, hp⟩ ↦ ⟨⟨hpk.trans hdiv_le, hp⟩, hpk⟩⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl htheta, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  rw [← Finset.sum_filter]
  have hcard_set : (Finset.Icc 1 n).filter (fun k ↦ p ≤ n / k) = Finset.Icc 1 (n / p) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, _⟩, hpk⟩ ↦ ⟨hk1, ?_⟩,
      fun ⟨hk1, hkp⟩ ↦ ⟨⟨hk1, hkp.trans (Nat.div_le_self n p)⟩, ?_⟩⟩
    · rw [Nat.le_div_iff_mul_le hpp.pos]
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hpk
      linarith
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
      have hmul := (Nat.le_div_iff_mul_le hpp.pos).mp hkp
      linarith
  rw [hcard_set, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

/-- Representation of $\log \sigma_n$ in terms of Chebyshev's $\theta$-function:
$\log \sigma_n = \sum_{k=1}^n \theta(n / k + 1)$ for every natural number $n$. -/
theorem log_sigma_eq_sum_theta (n : ℕ) :
    Real.log (sigma n) = ∑ k ∈ Finset.Icc 1 n, Chebyshev.theta ((n : ℝ) / k + 1) := by
  rw [log_sigma]
  have htheta : ∀ k ∈ Finset.Icc 1 n,
      Chebyshev.theta ((n : ℝ) / k + 1) =
        ∑ p ∈ Nat.primesLE (n + 1), if p ≤ n / k + 1 then Real.log p else 0 := by
    intro k _
    rw [Chebyshev.theta_eq_sum_primesLE, natFloor_div_add_one, ← Finset.sum_filter]
    have hfilt : (Nat.primesLE (n + 1)).filter (fun p ↦ p ≤ n / k + 1) =
        Nat.primesLE (n / k + 1) := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE]
      have hdiv_le : n / k + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.div_le_self n k) 1
      exact ⟨fun ⟨⟨_, hp⟩, hpk⟩ ↦ ⟨hpk, hp⟩, fun ⟨hpk, hp⟩ ↦ ⟨⟨hpk.trans hdiv_le, hp⟩, hpk⟩⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl htheta, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hpp.one_lt
  rw [← Finset.sum_filter]
  have hcard_set : (Finset.Icc 1 n).filter (fun k ↦ p ≤ n / k + 1) =
      Finset.Icc 1 (n / (p - 1)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, _⟩, hpk⟩ ↦ ⟨hk1, ?_⟩,
      fun ⟨hk1, hkp⟩ ↦ ⟨⟨hk1, hkp.trans (Nat.div_le_self n (p - 1))⟩, ?_⟩⟩
    · rw [Nat.le_div_iff_mul_le hp1_pos]
      have hp_sub : p - 1 ≤ n / k := by omega
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mp hp_sub
      linarith
    · have hmul := (Nat.le_div_iff_mul_le hp1_pos).mp hkp
      have hp_sub : p - 1 ≤ n / k := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by linarith)
      omega
  rw [hcard_set, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp

/-- Exact identity $\log \sigma_n - \log \rho_n = \mathcal{S}(n)$ expressing the logarithmic gap
between $\sigma_n$ and $\rho_n$ as `primeFloorSum n`. -/
theorem log_sigma_sub_log_rho_eq_primeFloorSum (n : ℕ) :
    Real.log (sigma n) - Real.log (rho n) = primeFloorSum n := by
  rw [log_sigma_eq_sum_theta, log_rho_eq_sum_theta, ← Finset.sum_sub_distrib, primeFloorSum_def,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Chebyshev.theta_eq_sum_primesLE ((n : ℝ) / k + 1),
    Chebyshev.theta_eq_sum_primesLE ((n : ℝ) / k)]
  have hfl : ⌊(n : ℝ) / k + 1⌋₊ = ⌊(n : ℝ) / k⌋₊ + 1 := Nat.floor_add_one (by positivity)
  set m := ⌊(n : ℝ) / k⌋₊
  rw [hfl]
  by_cases hm : (m + 1).Prime
  · have hins : Nat.primesLE (m + 1) = insert (m + 1) (Nat.primesLE m) := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_insert]
      refine ⟨fun ⟨hle, hp⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hp⟩
      · rintro (rfl | ⟨hle, hp⟩)
        · exact ⟨le_rfl, hm⟩
        · exact ⟨by omega, hp⟩
    have hnotmem : m + 1 ∉ Nat.primesLE m := by
      rw [Nat.mem_primesLE]
      intro ⟨hle, _⟩
      omega
    simp only [hm, ↓reduceIte]
    rw [hins, Finset.sum_insert hnotmem, add_sub_cancel_right]
  · have heq : Nat.primesLE (m + 1) = Nat.primesLE m := by
      ext p
      simp only [Nat.mem_primesLE]
      refine ⟨fun ⟨hle, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨by omega, hp⟩⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hp hm
      · omega
    simp only [hm, ↓reduceIte, heq, sub_self]

end Papers.arxiv_2207_07957

end
