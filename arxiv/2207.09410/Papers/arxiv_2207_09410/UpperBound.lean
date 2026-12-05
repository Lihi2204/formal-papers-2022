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

public import Papers.arxiv_2207_09410.Basic
public import Papers.arxiv_2207_09410.ElementaryInequalities

import Mathlib.NumberTheory.ZetaValues
import Papers.arxiv_2207_09410.TechnicalSum

/-!
# Elementary Upper Bound for $Q(n)$ (`arXiv:2207.09410`, Section 2)

Elementary formalization of Section 2 of Asaf Cohen Antonir and
Asaf Shapira, *An Elementary Proof of a Theorem of Hardy and Ramanujan*
(`main.tex`).

Combining the primorial pseudo-recurrence for $\log W(n)$
(`log_primeExpAntitoneProd_eq_sum_Icc`), the first-order concavity bound for
$f(x) = \sqrt{x / \log x}$ (`sqrtDivLog_sub_le`), the elementary asymptotic upper bound for
$\Phi(\delta)$ (`exists_delta_primorialLogSeries_le`), Chebyshev ceiling comparisons for
$\log \ell_k$ (`exists_log_firstPrimesProd_ceil_bounds`), and
$\sum_{n=1}^{\infty} n^{-2} = \pi^2 / 6$ (`hasSum_zeta_two`), strong induction on $n$ establishes
that for every $0 < \varepsilon < 1 / 2$ there exists $K > 0$ such that
$$Q(n) \le K \exp\!\left((1 + \varepsilon) \frac{2\pi}{\sqrt{3}}
  \sqrt{\frac{\log((e^{10} + 1) n)}{\log \log((e^{10} + 1) n)}}\right)$$
for all $n \ge 1$, whence eventually for every $\varepsilon > 0$,
$$\log Q(n) \le (1 + \varepsilon) \frac{2\pi}{\sqrt{3}} \sqrt{\frac{\log n}{\log \log n}}.$$

## Main declarations

* `summable_tsum_log_firstPrimesProd_rpow`: summability of the outer series in the inductive
  upper bound for $\log W(n)$.
* `log_primeExpAntitoneProd_le_tsum_of_upper_bound`: inductive double-series upper bound on
  $\log W(n)$.
* `eventually_tsum_log_firstPrimesProd_rpow_le`: asymptotic bound
  $S_1 + S_2 \le (1 - \varepsilon / 2) \log n$ on the double series in
  `\eqref{eq:less_than_n_primes}`.
* `exists_primeExpAntitoneProd_log_upper_bound`: global upper bound on $\log W(n)$.
* `exists_primeExpAntitoneCount_upper_bound`: Section 2 main inductive upper bound on $Q(n)$.
* `eventually_log_primeExpAntitoneCount_le`: eventual logarithmic upper bound on $\log Q(n)$
  for every $\varepsilon > 0$.

## Source correspondence

* Section 2 `\label{sec:upper}` (lines 253–269), `\label{eq0}`:
  `exists_primeExpAntitoneCount_upper_bound`,
  `exists_primeExpAntitoneProd_log_upper_bound`,
  `eventually_log_primeExpAntitoneCount_le`.
* Section 2 `\label{eq:less_than_n_primes}` (lines 277–283):
  `summable_tsum_log_firstPrimesProd_rpow`,
  `log_primeExpAntitoneProd_le_tsum_of_upper_bound`.
* Section 2 $S_1 + S_2$ decomposition and bounds (lines 284–308):
  `eventually_tsum_log_firstPrimesProd_rpow_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09410

open Nat

open scoped Topology

/-! ### 1. Constants, summability, and the inductive recurrence bound -/

private lemma two_pi_div_sqrt_three_sq :
    (2 * Real.pi / Real.sqrt 3) ^ 2 = 4 * Real.pi ^ 2 / 3 := by
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma one_lt_two_pi_div_sqrt_three : 1 < 2 * Real.pi / Real.sqrt 3 := by
  have h6 : 6 ≤ Real.pi ^ 2 := by
    have hle : (∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
      rw [← hasSum_zeta_two.tsum_eq]
      exact hasSum_zeta_two.summable.sum_le_tsum {1} fun _ _ ↦ by positivity
    norm_num at hle
    linarith
  have hsq : 1 < (2 * Real.pi / Real.sqrt 3) ^ 2 := by
    rw [two_pi_div_sqrt_three_sq]
    linarith
  have hc_nn : 0 ≤ 2 * Real.pi / Real.sqrt 3 := by positivity
  nlinarith

private lemma exp_one_lt_ten : Real.exp 1 < 10 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * Real.exp (1 / 2))
    have he : Real.exp (-(1 / 2)) * (2 * Real.exp (1 / 2)) = 2 := by
      rw [mul_comm 2, ← mul_assoc, ← Real.exp_add]
      norm_num
    linarith
  have hsq : Real.exp 1 ≤ 4 := by
    have hmul := mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    exact hmul
  linarith

private lemma one_lt_exp_ten_add_one : 1 < Real.exp 10 + 1 := by
  linarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 10)]

private lemma ten_lt_log_exp_ten_add_one : 10 < Real.log (Real.exp 10 + 1) := by
  have hlt : Real.exp 10 < Real.exp 10 + 1 := lt_add_one _
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 10) hlt

private lemma ten_lt_log_exp_ten_add_one_mul {n : ℕ} (hn : 1 ≤ n) :
    10 < Real.log ((Real.exp 10 + 1) * (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hC_pos : 0 < Real.exp 10 + 1 := by positivity
  have hle : Real.exp 10 + 1 ≤ (Real.exp 10 + 1) * (n : ℝ) :=
    le_mul_of_one_le_right hC_pos.le hn1
  exact ten_lt_log_exp_ten_add_one.trans_le (Real.log_le_log hC_pos hle)

private lemma sqrtDivLogDeriv_log_exp_ten_add_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * (n : ℝ))) :=
  sqrtDivLogDeriv_pos (exp_one_lt_ten.trans (ten_lt_log_exp_ten_add_one_mul hn))

private lemma summable_primorialLogSeries_succ_mul {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun s : ℕ ↦ primorialLogSeries ((s + 1 : ℝ) * δ)) := by
  have hr0 : 0 ≤ (2 : ℝ) ^ (-δ) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (2 : ℝ) ^ (-δ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hδ)
  have hgeom : Summable (fun s : ℕ ↦ primorialLogSeries δ * ((2 : ℝ) ^ (-δ)) ^ s) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (primorialLogSeries δ)
  refine Summable.of_nonneg_of_le
    (fun s ↦ (primorialLogSeries_pos (mul_pos (by positivity) hδ)).le) (fun s ↦ ?_) hgeom
  rw [primorialLogSeries_def, primorialLogSeries_def, ← tsum_mul_right]
  refine (summable_primorialLogSeries (mul_pos (by positivity) hδ)).tsum_le_tsum (fun k ↦ ?_)
    ((summable_primorialLogSeries hδ).mul_right _)
  have hℓ2 : (2 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) := by
    exact_mod_cast two_le_firstPrimesProd (Nat.succ_pos k)
  have hℓ_pos : (0 : ℝ) < (firstPrimesProd (k + 1) : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (firstPrimesProd (k + 1) : ℝ) := Real.log_nonneg (by linarith)
  have hsplit : (firstPrimesProd (k + 1) : ℝ) ^ (-((s + 1 : ℝ) * δ)) =
      (firstPrimesProd (k + 1) : ℝ) ^ (-δ) * (firstPrimesProd (k + 1) : ℝ) ^ (-(s : ℝ) * δ) := by
    rw [← Real.rpow_add hℓ_pos]
    congr 1
    ring
  have hrpow_le : (firstPrimesProd (k + 1) : ℝ) ^ (-(s : ℝ) * δ) ≤ ((2 : ℝ) ^ (-δ)) ^ s := by
    have h1 : (firstPrimesProd (k + 1) : ℝ) ^ (-(s : ℝ) * δ) ≤ (2 : ℝ) ^ (-(s : ℝ) * δ) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two hℓ2 (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
    have h2 : (2 : ℝ) ^ (-(s : ℝ) * δ) = ((2 : ℝ) ^ (-δ)) ^ s := by
      rw [show -(s : ℝ) * δ = (-δ) * (s : ℝ) by ring, Real.rpow_mul (by norm_num),
        Real.rpow_natCast]
    exact h1.trans_eq h2
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hrpow_le
    (mul_nonneg hlog_nn (Real.rpow_nonneg hℓ_pos.le _))

private lemma inner_tsum_eq_primorialLogSeries (ε : ℝ) (n s : ℕ) :
    (∑' k : ℕ,
      Real.log (firstPrimesProd (k + 1) : ℝ) *
        (firstPrimesProd (k + 1) : ℝ) ^
          (-(1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
            sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) =
      primorialLogSeries
        ((s + 1 : ℝ) * ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) := by
  rw [primorialLogSeries_def]
  congr 1 with k
  congr 2
  ring

/-- Summability of the outer series in the inductive upper bound on $\log W(n)$ for
$\varepsilon > 0$ and $n \ge 1$. -/
theorem summable_tsum_log_firstPrimesProd_rpow {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 1 ≤ n) :
    Summable (fun s : ℕ ↦ ∑' k : ℕ,
      Real.log (firstPrimesProd (k + 1) : ℝ) *
        (firstPrimesProd (k + 1) : ℝ) ^
          (-(1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
            sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) := by
  have hc_pos : 0 < 2 * Real.pi / Real.sqrt 3 := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have hf'_pos := sqrtDivLogDeriv_log_exp_ten_add_one_pos hn
  have hδ : 0 < (1 + ε) * (2 * Real.pi / Real.sqrt 3) *
      sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)) := by positivity
  exact (summable_primorialLogSeries_succ_mul hδ).congr fun s ↦
    (inner_tsum_eq_primorialLogSeries ε n s).symm

private lemma log_firstPrimesProd_mul_count_div_le {ε K : ℝ} {n : ℕ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hn : 1 ≤ n)
    (hIH : ∀ m : ℕ, 1 ≤ m → m < n →
      (primeExpAntitoneCount m : ℝ) ≤
        K * Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLog (Real.log ((Real.exp 10 + 1) * m))))
    (s k : ℕ) :
    Real.log (firstPrimesProd (k + 1) : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ) ≤
      K * Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLog (Real.log ((Real.exp 10 + 1) * n))) *
        (Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
              sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) := by
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  set m : ℝ := Real.log (C * (n : ℝ))
  have hc_pos : 0 < c := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have hC_pos : 0 < C := by positivity
  have hm10 : 10 < m := ten_lt_log_exp_ten_add_one_mul hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hℓ2 : 2 ≤ firstPrimesProd (k + 1) := two_le_firstPrimesProd (Nat.succ_pos k)
  have hℓ_cast2 : (2 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) := by exact_mod_cast hℓ2
  have hℓ_pos : (0 : ℝ) < (firstPrimesProd (k + 1) : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log (firstPrimesProd (k + 1) : ℝ) := Real.log_nonneg (by linarith)
  set q : ℕ := n / firstPrimesProd (k + 1) ^ (s + 1)
  rcases eq_or_ne q 0 with hq0 | hq0
  · rw [hq0, primeExpAntitoneCount_zero, Nat.cast_zero, mul_zero]
    have := Real.rpow_nonneg hℓ_pos.le (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)
    positivity
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hpow_gt1 : 1 < firstPrimesProd (k + 1) ^ (s + 1) := by
      calc
        1 < 2 ^ 1 := by norm_num
        _ ≤ firstPrimesProd (k + 1) ^ 1 := Nat.pow_le_pow_left hℓ2 1
        _ ≤ firstPrimesProd (k + 1) ^ (s + 1) :=
          Nat.pow_le_pow_right (firstPrimesProd_pos _) (Nat.succ_pos s)
    have hqn : q < n := Nat.div_lt_self hn hpow_gt1
    have hmul_le_nat : q * firstPrimesProd (k + 1) ^ (s + 1) ≤ n :=
      Nat.div_mul_le_self n (firstPrimesProd (k + 1) ^ (s + 1))
    have hpow_le_n : firstPrimesProd (k + 1) ^ (s + 1) ≤ n :=
      (Nat.le_mul_of_pos_left _ hq1).trans hmul_le_nat
    have hpow_pos : (0 : ℝ) < (firstPrimesProd (k + 1) : ℝ) ^ (s + 1) := pow_pos hℓ_pos _
    have hq_le_div : (q : ℝ) ≤ (n : ℝ) / ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1)) := by
      rw [le_div_iff₀ hpow_pos]
      exact_mod_cast hmul_le_nat
    have hCq_le : C * (q : ℝ) ≤ (C * (n : ℝ)) / ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hq_le_div hC_pos.le
    have hlog_Cq_gt10 : 10 < Real.log (C * (q : ℝ)) := ten_lt_log_exp_ten_add_one_mul hq1
    have hlog_Cq_le : Real.log (C * (q : ℝ)) ≤
        m - Real.log ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1)) := by
      have hdiv := Real.log_le_log (by positivity) hCq_le
      rwa [Real.log_div (by positivity) hpow_pos.ne'] at hdiv
    have hf_mono : sqrtDivLog (Real.log (C * (q : ℝ))) ≤
        sqrtDivLog (m - Real.log ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1))) :=
      sqrtDivLog_strictMonoOn.monotoneOn
        (exp_one_lt_ten.trans hlog_Cq_gt10).le
        ((exp_one_lt_ten.trans hlog_Cq_gt10).le.trans hlog_Cq_le) hlog_Cq_le
    have hlog_pow_nn : 0 ≤ Real.log ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1)) :=
      Real.log_nonneg (one_le_pow₀ (by linarith))
    have hlog_pow_le : Real.log ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1)) ≤ m - 10 := by
      have h1 : Real.log ((firstPrimesProd (k + 1) : ℝ) ^ (s + 1)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hpow_pos (by exact_mod_cast hpow_le_n)
      have h2 : m = Real.log C + Real.log (n : ℝ) := Real.log_mul hC_pos.ne' hn_pos.ne'
      linarith [ten_lt_log_exp_ten_add_one]
    have hf_sub := sqrtDivLog_sub_le hm10.le hlog_pow_nn hlog_pow_le
    have hexp_le : Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * (q : ℝ)))) ≤
        Real.exp ((1 + ε) * c * sqrtDivLog m) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) := by
      have hlin : (1 + ε) * c * sqrtDivLog (Real.log (C * (q : ℝ))) ≤
          (1 + ε) * c * sqrtDivLog m +
            Real.log (firstPrimesProd (k + 1) : ℝ) *
              (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) := by
        have hstep := mul_le_mul_of_nonneg_left (hf_mono.trans hf_sub)
          (by positivity : 0 ≤ (1 + ε) * c)
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hstep
        linarith
      calc
        Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * (q : ℝ))))
            ≤ Real.exp ((1 + ε) * c * sqrtDivLog m +
                Real.log (firstPrimesProd (k + 1) : ℝ) *
                  (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)) :=
              Real.exp_le_exp.mpr hlin
        _ = Real.exp ((1 + ε) * c * sqrtDivLog m) *
              Real.exp (Real.log (firstPrimesProd (k + 1) : ℝ) *
                (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)) := Real.exp_add _ _
        _ = Real.exp ((1 + ε) * c * sqrtDivLog m) *
              (firstPrimesProd (k + 1) : ℝ) ^
                (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) := by
              rw [Real.rpow_def_of_pos hℓ_pos]
    have hQ_ub := (hIH q hq1 hqn).trans (mul_le_mul_of_nonneg_left hexp_le hK)
    calc
      Real.log (firstPrimesProd (k + 1) : ℝ) * (primeExpAntitoneCount q : ℝ)
          ≤ Real.log (firstPrimesProd (k + 1) : ℝ) *
              (K * (Real.exp ((1 + ε) * c * sqrtDivLog m) *
                (firstPrimesProd (k + 1) : ℝ) ^
                  (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m))) :=
            mul_le_mul_of_nonneg_left hQ_ub hlog_nn
      _ = K * Real.exp ((1 + ε) * c * sqrtDivLog m) *
            (Real.log (firstPrimesProd (k + 1) : ℝ) *
              (firstPrimesProd (k + 1) : ℝ) ^
                (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)) := by ring

/-- Inductive double-series upper bound on $\log W(n)$ from the primorial recurrence and the
first-order concavity inequality for $f(x) = \sqrt{x / \log x}$. -/
theorem log_primeExpAntitoneProd_le_tsum_of_upper_bound {ε K : ℝ} {n : ℕ}
    (hε : 0 < ε) (hK : 0 ≤ K) (hn : 1 ≤ n)
    (hIH : ∀ m : ℕ, 1 ≤ m → m < n →
      (primeExpAntitoneCount m : ℝ) ≤
        K * Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLog (Real.log ((Real.exp 10 + 1) * m)))) :
    Real.log (primeExpAntitoneProd n : ℝ) ≤
      K * Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
        sqrtDivLog (Real.log ((Real.exp 10 + 1) * n))) *
        ∑' s : ℕ, ∑' k : ℕ,
          Real.log (firstPrimesProd (k + 1) : ℝ) *
            (firstPrimesProd (k + 1) : ℝ) ^
              (-(1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
                sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n))) := by
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  set m : ℝ := Real.log (C * (n : ℝ))
  have hc_pos : 0 < c := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_log_exp_ten_add_one_pos hn
  have hrange_eq : Real.log (primeExpAntitoneProd n : ℝ) =
      ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ) := by
    rw [log_primeExpAntitoneProd_eq_sum_Icc]
    have h1 : ∀ k : ℕ,
        (∑ s ∈ Finset.Icc 1 n, Real.log (firstPrimesProd k : ℝ) *
            (primeExpAntitoneCount (n / firstPrimesProd k ^ s) : ℝ)) =
          ∑ s ∈ Finset.range n, Real.log (firstPrimesProd k : ℝ) *
            (primeExpAntitoneCount (n / firstPrimesProd k ^ (s + 1)) : ℝ) := fun k ↦ by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add'
        (fun s ↦ Real.log (firstPrimesProd k : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd k ^ s) : ℝ)) 0 n 1,
        zero_add, Finset.Ico_add_one_right_eq_Icc]
    simp_rw [h1]
    rw [← Finset.Ico_add_one_right_eq_Icc, ← zero_add 1, ← Finset.sum_Ico_add'
      (fun k ↦ ∑ s ∈ Finset.range n, Real.log (firstPrimesProd k : ℝ) *
        (primeExpAntitoneCount (n / firstPrimesProd k ^ (s + 1)) : ℝ)) 0 n 1,
      ← Finset.range_eq_Ico, Finset.sum_comm]
  have hterm := log_firstPrimesProd_mul_count_div_le hε hK hn hIH
  have hsum_finite :
      (∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ)) ≤
      K * Real.exp ((1 + ε) * c * sqrtDivLog m) *
        ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
          Real.log (firstPrimesProd (k + 1) : ℝ) *
            (firstPrimesProd (k + 1) : ℝ) ^
              (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) := by
    calc
      (∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
          Real.log (firstPrimesProd (k + 1) : ℝ) *
            (primeExpAntitoneCount (n / firstPrimesProd (k + 1) ^ (s + 1)) : ℝ))
          ≤ ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
              K * Real.exp ((1 + ε) * c * sqrtDivLog m) *
                (Real.log (firstPrimesProd (k + 1) : ℝ) *
                  (firstPrimesProd (k + 1) : ℝ) ^
                    (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)) :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun k _ ↦ hterm s k
      _ = K * Real.exp ((1 + ε) * c * sqrtDivLog m) *
            ∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
              Real.log (firstPrimesProd (k + 1) : ℝ) *
                (firstPrimesProd (k + 1) : ℝ) ^
                  (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) := by
            simp_rw [← Finset.mul_sum]
  have hinner_sum : ∀ s : ℕ,
      Summable (fun k : ℕ ↦
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)) := fun s ↦ by
    have hδs : 0 < (1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m := by positivity
    exact (summable_primorialLogSeries hδs).congr fun k ↦ by
      congr 2; ring
  have hfinite_le_tsum :
      (∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m)) ≤
      ∑' s : ℕ, ∑' k : ℕ,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) := by
    calc
      (∑ s ∈ Finset.range n, ∑ k ∈ Finset.range n,
          Real.log (firstPrimesProd (k + 1) : ℝ) *
            (firstPrimesProd (k + 1) : ℝ) ^
              (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m))
          ≤ ∑ s ∈ Finset.range n, ∑' k : ℕ,
              Real.log (firstPrimesProd (k + 1) : ℝ) *
                (firstPrimesProd (k + 1) : ℝ) ^
                  (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) :=
            Finset.sum_le_sum fun s _ ↦ (hinner_sum s).sum_le_tsum (Finset.range n) fun k _ ↦ by
              have hℓ2 : (2 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) := by
                exact_mod_cast two_le_firstPrimesProd (Nat.succ_pos k)
              exact mul_nonneg (Real.log_nonneg (by linarith))
                (Real.rpow_nonneg (by linarith) _)
      _ ≤ ∑' s : ℕ, ∑' k : ℕ,
            Real.log (firstPrimesProd (k + 1) : ℝ) *
              (firstPrimesProd (k + 1) : ℝ) ^
                (-(1 + ε) * c * (s + 1 : ℝ) * sqrtDivLogDeriv m) :=
          (summable_tsum_log_firstPrimesProd_rpow hε hn).sum_le_tsum (Finset.range n) fun s _ ↦ by
            rw [inner_tsum_eq_primorialLogSeries]
            exact (primorialLogSeries_pos (by positivity)).le
  rw [hrange_eq]
  exact hsum_finite.trans (mul_le_mul_of_nonneg_left hfinite_le_tsum (by positivity))

/-! ### 2. Asymptotic estimates for $S_1$ and $S_2$ -/

private lemma tsum_inv_succ_sq : (∑' s : ℕ, 1 / (s + 1 : ℝ) ^ 2) = Real.pi ^ 2 / 6 := by
  have hz := hasSum_zeta_two
  have h0 := hz.summable.tsum_eq_zero_add
  rw [hz.tsum_eq] at h0
  norm_num at h0
  simpa [Nat.cast_add, Nat.cast_one] using h0.symm

private lemma tendsto_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

private lemma tendsto_log_div_log_log_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := by
  have h0 : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_natCast_atTop
  have hpos : ∀ᶠ n : ℕ in Filter.atTop,
      0 < Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    filter_upwards [tendsto_log_log_natCast_atTop.eventually_gt_atTop 0,
        tendsto_log_natCast_atTop.eventually_gt_atTop 0] with n h1 h2
    exact _root_.div_pos h1 h2
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩)
  exact hinv.congr fun n ↦ inv_div _ _

private lemma tendsto_log_const_mul_div_log {C : ℝ} (hC : 1 < C) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (C * (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hinv : Filter.Tendsto (fun n : ℕ ↦ Real.log C * (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds (Real.log C * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop)
  have hadd : Filter.Tendsto (fun n : ℕ ↦ 1 + Real.log C * (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds (1 + Real.log C * 0)) :=
    tendsto_const_nhds.add hinv
  simp only [mul_zero, add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.log_mul hC_pos.ne' hn_pos.ne', add_div, div_self hlog_pos.ne', div_eq_mul_inv,
    add_comm]

private lemma tendsto_log_log_const_mul_div_log_log {C : ℝ} (hC : 1 < C) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hup : Filter.Tendsto
      (fun n : ℕ ↦ 1 + Real.log 2 * (Real.log (Real.log (n : ℝ)))⁻¹)
      Filter.atTop (nhds (1 + Real.log 2 * 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_log_log_natCast_atTop))
  simp only [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop 1,
      Filter.eventually_ge_atTop 1] with n hL1 hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hL1
    have hle1 : (n : ℝ) ≤ C * (n : ℝ) := le_mul_of_one_le_left (by positivity) hC.le
    have hle2 : Real.log (n : ℝ) ≤ Real.log (C * (n : ℝ)) :=
      Real.log_le_log (by positivity) hle1
    have hle3 : Real.log (Real.log (n : ℝ)) ≤ Real.log (Real.log (C * (n : ℝ))) :=
      Real.log_le_log (by positivity) hle2
    exact (one_le_div hLL_pos).mpr hle3
  · filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop (max 1 (Real.log C)),
      Filter.eventually_ge_atTop 1] with n hLm hn
    have hL1 : 1 < Real.log (n : ℝ) := (le_max_left _ _).trans_lt hLm
    have hLC : Real.log C < Real.log (n : ℝ) := (le_max_right _ _).trans_lt hLm
    have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hL1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hle_two : Real.log (C * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul hC_pos.ne' hn_pos.ne']
      linarith
    have hlog_le : Real.log (Real.log (C * (n : ℝ))) ≤
        Real.log 2 + Real.log (Real.log (n : ℝ)) := by
      have hC_mul_gt1 : 1 < C * (n : ℝ) := by
        calc
          (1 : ℝ) < C * 1 := by linarith
          _ ≤ C * (n : ℝ) := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr hn) hC_pos.le
      calc
        Real.log (Real.log (C * (n : ℝ))) ≤ Real.log (2 * Real.log (n : ℝ)) :=
          Real.log_le_log (Real.log_pos hC_mul_gt1) hle_two
        _ = Real.log 2 + Real.log (Real.log (n : ℝ)) :=
          Real.log_mul two_ne_zero (by positivity)
    calc
      Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ))
          ≤ (Real.log 2 + Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hlog_le hLL_pos.le
      _ = 1 + Real.log 2 * (Real.log (Real.log (n : ℝ)))⁻¹ := by
            rw [add_div, div_self hLL_pos.ne', add_comm, div_eq_mul_inv]

private lemma tendsto_inv_sq_sqrtDivLogDeriv_div {C : ℝ} (hC : 1 < C) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / sqrtDivLogDeriv (Real.log (C * (n : ℝ))) ^ 2) /
          (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))
      Filter.atTop (nhds 4) := by
  have hC_pos : 0 < C := zero_lt_one.trans hC
  have hm_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (C * (n : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hC_pos)
  have hlog_m_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (C * (n : ℝ))))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hm_atTop
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ (1 - (Real.log (Real.log (C * (n : ℝ))))⁻¹) ^ 2)
      Filter.atTop (nhds ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlog_m_atTop)).pow 2
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ 4 * (Real.log (C * (n : ℝ)) / Real.log (n : ℝ)) *
        (Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ))))
      Filter.atTop (nhds (4 * 1 * 1)) :=
    (tendsto_const_nhds.mul (tendsto_log_const_mul_div_log hC)).mul
      (tendsto_log_log_const_mul_div_log_log hC)
  have hquot := hnum.div hden (by norm_num)
  rw [show (4 * 1 * 1 : ℝ) / (1 - 0) ^ 2 = 4 by norm_num] at hquot
  refine hquot.congr' ?_
  filter_upwards [tendsto_log_natCast_atTop.eventually_gt_atTop (Real.exp 1),
      Filter.eventually_ge_atTop 1] with n hLe hn
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hL1 : 1 < Real.log (n : ℝ) := he1.trans hLe
  have hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
  have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hL1
  have hm_ge_L : Real.log (n : ℝ) ≤ Real.log (C * (n : ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr hn) (le_mul_of_one_le_left (by positivity) hC.le)
  have hm_gt_e : Real.exp 1 < Real.log (C * (n : ℝ)) := hLe.trans_le hm_ge_L
  have hm_pos : 0 < Real.log (C * (n : ℝ)) := (Real.exp_pos 1).trans hm_gt_e
  have hlogm_gt1 : 1 < Real.log (Real.log (C * (n : ℝ))) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hm_gt_e
  have hlogm_pos : 0 < Real.log (Real.log (C * (n : ℝ))) := zero_lt_one.trans hlogm_gt1
  have hsub_ne : 1 - (Real.log (Real.log (C * (n : ℝ))))⁻¹ ≠ 0 := by
    rw [← one_div]
    have hlt : 1 / Real.log (Real.log (C * (n : ℝ))) < 1 := (div_lt_one hlogm_pos).mpr hlogm_gt1
    linarith
  rw [Pi.div_apply, sqrtDivLogDeriv_def, div_pow, mul_pow,
    Real.sq_sqrt (mul_pos hm_pos hlogm_pos).le,
    one_div (Real.log (Real.log (C * (n : ℝ))))]
  have hL_ne : Real.log (n : ℝ) ≠ 0 := hL_pos.ne'
  have hLL_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hLL_pos.ne'
  have hm_ne : Real.log (C * (n : ℝ)) ≠ 0 := hm_pos.ne'
  have hlogm_ne : Real.log (Real.log (C * (n : ℝ))) ≠ 0 := hlogm_pos.ne'
  field_simp
  ring

private lemma tendsto_log_inv_cutoff_div_log_log {C a : ℝ} (hC : 1 < C) (ha : 0 < a) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
          sqrtDivLogDeriv (Real.log (C * (n : ℝ))))) /
          Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
  let A : ℕ → ℝ := fun n ↦
    (1 / sqrtDivLogDeriv (Real.log (C * (n : ℝ))) ^ 2) /
      (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hA : Filter.Tendsto A Filter.atTop (nhds 4) := tendsto_inv_sq_sqrtDivLogDeriv_div hC
  have hconst_term : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.sqrt (A n) / a) * (Real.log (Real.log (n : ℝ)))⁻¹)
      Filter.atTop (nhds (Real.log (Real.sqrt 4 / a) * 0)) := by
    have hsqrt_div : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (A n) / a)
        Filter.atTop (nhds (Real.sqrt 4 / a)) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hA).div_const a
    have hpos : Real.sqrt 4 / a ≠ 0 := by
      have hs4 : 0 < Real.sqrt 4 := Real.sqrt_pos.mpr (by norm_num)
      exact (_root_.div_pos hs4 ha).ne'
    exact ((Real.continuousAt_log hpos).tendsto.comp hsqrt_div).mul
      (tendsto_inv_atTop_zero.comp tendsto_log_log_natCast_atTop)
  have hlog3 : Filter.Tendsto
      (fun n : ℕ ↦ (3 / 2 : ℝ) *
        (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))))
      Filter.atTop (nhds ((3 / 2 : ℝ) * 0)) :=
    tendsto_const_nhds.mul
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_log_natCast_atTop)
  have hcomb := (hconst_term.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).sub hlog3
  simp only [mul_zero, zero_add, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [tendsto_log_log_natCast_atTop.eventually_gt_atTop 1,
      tendsto_log_natCast_atTop.eventually_gt_atTop (Real.exp 1),
      hA.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 4)),
      Filter.eventually_ge_atTop 1] with n hLL1 hLe hA_pos hn
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hL_pos : 0 < Real.log (n : ℝ) := (zero_lt_one.trans he1).trans hLe
  have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hLL1
  have hm_ge_L : Real.log (n : ℝ) ≤ Real.log (C * (n : ℝ)) :=
    Real.log_le_log (Nat.cast_pos.mpr hn)
      (le_mul_of_one_le_left (by positivity) hC.le)
  have hf'_pos : 0 < sqrtDivLogDeriv (Real.log (C * (n : ℝ))) :=
    sqrtDivLogDeriv_pos (hLe.trans_le hm_ge_L)
  have hinv_f' : 1 / sqrtDivLogDeriv (Real.log (C * (n : ℝ))) =
      Real.sqrt (A n) * Real.sqrt (Real.log (n : ℝ)) *
        Real.sqrt (Real.log (Real.log (n : ℝ))) := by
    have hAn_eq : A n * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        (1 / sqrtDivLogDeriv (Real.log (C * (n : ℝ)))) ^ 2 := by
      dsimp [A]
      rw [div_mul_cancel₀ _ (mul_pos hL_pos hLL_pos).ne', one_div_pow]
    have hsq := congrArg Real.sqrt hAn_eq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_mul hA_pos.le, Real.sqrt_mul hL_pos.le,
      ← mul_assoc] at hsq
    exact hsq.symm
  have harg_eq :
      1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
          sqrtDivLogDeriv (Real.log (C * (n : ℝ)))) =
        (Real.sqrt (A n) / a) * Real.sqrt (Real.log (n : ℝ)) *
          Real.sqrt (Real.log (Real.log (n : ℝ))) /
            Real.log (Real.log (n : ℝ)) ^ 2 := by
    calc
      1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
          sqrtDivLogDeriv (Real.log (C * (n : ℝ))))
          = (1 / (a * Real.log (Real.log (n : ℝ)) ^ 2)) *
              (1 / sqrtDivLogDeriv (Real.log (C * (n : ℝ)))) := by ring
      _ = (1 / (a * Real.log (Real.log (n : ℝ)) ^ 2)) *
            (Real.sqrt (A n) * Real.sqrt (Real.log (n : ℝ)) *
              Real.sqrt (Real.log (Real.log (n : ℝ)))) := by rw [hinv_f']
      _ = (Real.sqrt (A n) / a) * Real.sqrt (Real.log (n : ℝ)) *
            Real.sqrt (Real.log (Real.log (n : ℝ))) /
              Real.log (Real.log (n : ℝ)) ^ 2 := by ring
  have hsA_pos : 0 < Real.sqrt (A n) / a := _root_.div_pos (Real.sqrt_pos.mpr hA_pos) ha
  have hsL_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hL_pos
  have hsLL_pos : 0 < Real.sqrt (Real.log (Real.log (n : ℝ))) := Real.sqrt_pos.mpr hLL_pos
  rw [harg_eq, Real.log_div (mul_pos (mul_pos hsA_pos hsL_pos) hsLL_pos).ne'
      (pow_ne_zero 2 hLL_pos.ne'),
    Real.log_mul (mul_pos hsA_pos hsL_pos).ne' hsLL_pos.ne',
    Real.log_mul hsA_pos.ne' hsL_pos.ne',
    Real.log_sqrt hL_pos.le, Real.log_sqrt hLL_pos.le, Real.log_pow]
  have hLL_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hLL_pos.ne'
  field_simp
  ring

private lemma tendsto_log_inv_cutoff_atTop {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
          sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * (n : ℝ))))))
      Filter.atTop Filter.atTop := by
  have hLogCut := tendsto_log_inv_cutoff_div_log_log one_lt_exp_ten_add_one ha
  have hmul := hLogCut.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) tendsto_log_log_natCast_atTop
  refine hmul.congr' ?_
  filter_upwards [tendsto_log_log_natCast_atTop.eventually_gt_atTop 0] with n hLL_pos
  exact div_mul_cancel₀ _ hLL_pos.ne'

private lemma tendsto_inv_sq_sqrtDivLogDeriv_div_log_cutoff {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (1 / sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * (n : ℝ))) ^ 2) /
          (Real.log (n : ℝ) *
            Real.log (1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
              sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * (n : ℝ)))))))
      Filter.atTop (nhds 8) := by
  have hA := tendsto_inv_sq_sqrtDivLogDeriv_div one_lt_exp_ten_add_one
  have hLogCut := tendsto_log_inv_cutoff_div_log_log one_lt_exp_ten_add_one ha
  have hdiv := hA.div hLogCut (by norm_num)
  rw [show (4 : ℝ) / (1 / 2) = 8 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [tendsto_log_log_natCast_atTop.eventually_gt_atTop 0,
      tendsto_log_natCast_atTop.eventually_gt_atTop 0,
      (tendsto_log_inv_cutoff_atTop ha).eventually_gt_atTop 0,
      Filter.eventually_ge_atTop 1] with n hLL_pos hL_pos hLC_pos hn1
  rw [Pi.div_apply]
  have hLL_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hLL_pos.ne'
  have hL_ne : Real.log (n : ℝ) ≠ 0 := hL_pos.ne'
  have hLC_ne : Real.log (1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
      sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * (n : ℝ))))) ≠ 0 := hLC_pos.ne'
  have hf'_ne : sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * (n : ℝ))) ≠ 0 :=
    (sqrtDivLogDeriv_log_exp_ten_add_one_pos hn1).ne'
  field_simp

private lemma eventually_sum_S1_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ s ∈ Finset.range ⌊Real.log (Real.log (n : ℝ)) ^ 2⌋₊,
        primorialLogSeries
          ((1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
            sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) ≤
        (1 - ε) * Real.log (n : ℝ) := by
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  set a : ℝ := (1 + ε) * c
  have hc_pos : 0 < c := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have ha_pos : 0 < a := by positivity
  obtain ⟨δ₀, hδ₀, hPhi_ub⟩ :=
    exists_delta_primorialLogSeries_le (ε := ε / 12) (by positivity)
  have hLogCut_atTop := tendsto_log_inv_cutoff_atTop ha_pos
  have hRatio := tendsto_inv_sq_sqrtDivLogDeriv_div_log_cutoff ha_pos
  have hCut_gt : ∀ᶠ n : ℕ in Filter.atTop,
      max 1 (1 / δ₀) <
        1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
          sqrtDivLogDeriv (Real.log (C * (n : ℝ)))) := by
    filter_upwards [hLogCut_atTop.eventually_gt_atTop (Real.log (max 1 (1 / δ₀))),
        tendsto_log_log_natCast_atTop.eventually_gt_atTop 0,
        Filter.eventually_ge_atTop 1] with n hgt hLL_pos hn
    have hf'_pos : 0 < sqrtDivLogDeriv (Real.log (C * (n : ℝ))) :=
      sqrtDivLogDeriv_log_exp_ten_add_one_pos hn
    have hpos_inv : 0 < 1 / (a * Real.log (Real.log (n : ℝ)) ^ 2 *
        sqrtDivLogDeriv (Real.log (C * (n : ℝ)))) := by positivity
    exact (Real.log_lt_log_iff (by positivity) hpos_inv).mp hgt
  filter_upwards [hCut_gt,
      hRatio.eventually (Iic_mem_nhds (by linarith : (8 : ℝ) < 8 * (1 + ε / 12))),
      tendsto_log_log_natCast_atTop.eventually_gt_atTop 1,
      Filter.eventually_ge_atTop 2] with n hcut_gt hrat_le hLL1 hn2
  have hn1 : 1 ≤ n := by omega
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := zero_lt_one.trans hLL1
  set m : ℝ := Real.log (C * (n : ℝ))
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_log_exp_ten_add_one_pos hn1
  set T : ℕ := ⌊Real.log (Real.log (n : ℝ)) ^ 2⌋₊
  set δ_max : ℝ := a * Real.log (Real.log (n : ℝ)) ^ 2 * sqrtDivLogDeriv m
  have hδ_max_pos : 0 < δ_max := by positivity
  have hinv_gt1 : 1 < 1 / δ_max := (le_max_left _ _).trans_lt hcut_gt
  have hinv_gt_δ₀ : 1 / δ₀ < 1 / δ_max := (le_max_right _ _).trans_lt hcut_gt
  have hδ_max_lt_δ₀ : δ_max < δ₀ := by
    have h := one_div_lt_one_div_of_lt (by positivity) hinv_gt_δ₀
    simpa only [one_div_one_div] using h
  have hlog_inv_max_pos : 0 < Real.log (1 / δ_max) := Real.log_pos hinv_gt1
  have hf'_log_ub : (1 / sqrtDivLogDeriv m ^ 2) / Real.log (1 / δ_max) ≤
      8 * (1 + ε / 12) * Real.log (n : ℝ) := by
    have hden_pos : 0 < Real.log (n : ℝ) * Real.log (1 / δ_max) := mul_pos hL_pos hlog_inv_max_pos
    have hmul := (div_le_iff₀ hden_pos).mp hrat_le
    rw [div_le_iff₀ hlog_inv_max_pos]
    linarith
  have hterm : ∀ s ∈ Finset.range T,
      primorialLogSeries (a * (s + 1 : ℝ) * sqrtDivLogDeriv m) ≤
        (8 * (1 + ε / 12) ^ 2 * Real.log (n : ℝ) / a ^ 2) * (1 / (s + 1 : ℝ) ^ 2) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hs_le_T : (s + 1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs
    have hT_le : (T : ℝ) ≤ Real.log (Real.log (n : ℝ)) ^ 2 := Nat.floor_le (by positivity)
    set δ_s : ℝ := a * (s + 1 : ℝ) * sqrtDivLogDeriv m
    have hδ_s_pos : 0 < δ_s := by positivity
    have hδ_s_le : δ_s ≤ δ_max := by
      dsimp [δ_s, δ_max]
      have hs_sq := hs_le_T.trans hT_le
      nlinarith
    have hPhi := hPhi_ub δ_s hδ_s_pos (hδ_s_le.trans_lt hδ_max_lt_δ₀)
    have hlog_ge : Real.log (1 / δ_max) ≤ Real.log (1 / δ_s) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hδ_s_pos hδ_s_le)
    have hquot_le : (1 / sqrtDivLogDeriv m ^ 2) / Real.log (1 / δ_s) ≤
        8 * (1 + ε / 12) * Real.log (n : ℝ) :=
      (div_le_div_of_nonneg_left (by positivity) hlog_inv_max_pos hlog_ge).trans hf'_log_ub
    have hlog_s_pos : 0 < Real.log (1 / δ_s) := hlog_inv_max_pos.trans_le hlog_ge
    have ha_ne : a ≠ 0 := ha_pos.ne'
    have hs1_ne : (s + 1 : ℝ) ≠ 0 := by positivity
    have hf'_ne : sqrtDivLogDeriv m ≠ 0 := hf'_pos.ne'
    have hlogs_ne : Real.log (1 / δ_s) ≠ 0 := hlog_s_pos.ne'
    calc
      primorialLogSeries δ_s
          ≤ (1 + ε / 12) / (δ_s ^ 2 * Real.log (1 / δ_s)) := hPhi
      _ = ((1 + ε / 12) / (a ^ 2 * (s + 1 : ℝ) ^ 2)) *
            ((1 / sqrtDivLogDeriv m ^ 2) / Real.log (1 / δ_s)) := by
            dsimp [δ_s]
            field_simp
      _ ≤ ((1 + ε / 12) / (a ^ 2 * (s + 1 : ℝ) ^ 2)) *
            (8 * (1 + ε / 12) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hquot_le (by positivity)
      _ = (8 * (1 + ε / 12) ^ 2 * Real.log (n : ℝ) / a ^ 2) * (1 / (s + 1 : ℝ) ^ 2) := by
            field_simp
  have hzeta_sum : Summable (fun s : ℕ ↦ 1 / (s + 1 : ℝ) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (_root_.summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hsum_ub :
      (∑ s ∈ Finset.range T,
        primorialLogSeries (a * (s + 1 : ℝ) * sqrtDivLogDeriv m)) ≤
        ((1 + ε / 12) ^ 2 / (1 + ε) ^ 2) * Real.log (n : ℝ) := by
    calc
      (∑ s ∈ Finset.range T,
          primorialLogSeries (a * (s + 1 : ℝ) * sqrtDivLogDeriv m))
          ≤ ∑ s ∈ Finset.range T,
              (8 * (1 + ε / 12) ^ 2 * Real.log (n : ℝ) / a ^ 2) * (1 / (s + 1 : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm
      _ = (8 * (1 + ε / 12) ^ 2 * Real.log (n : ℝ) / a ^ 2) *
            ∑ s ∈ Finset.range T, 1 / (s + 1 : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (8 * (1 + ε / 12) ^ 2 * Real.log (n : ℝ) / a ^ 2) *
            ∑' s : ℕ, 1 / (s + 1 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (hzeta_sum.sum_le_tsum (Finset.range T) fun _ _ ↦ by positivity) (by positivity)
      _ = (8 * (1 + ε / 12) ^ 2 * Real.log (n : ℝ) / a ^ 2) * (Real.pi ^ 2 / 6) := by
            rw [tsum_inv_succ_sq]
      _ = ((1 + ε / 12) ^ 2 / (1 + ε) ^ 2) * Real.log (n : ℝ) := by
            have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
            have h1e_ne : 1 + ε ≠ 0 := by linarith
            have ha_sq : a ^ 2 = (1 + ε) ^ 2 * (4 * Real.pi ^ 2 / 3) := by
              dsimp [a, c]
              rw [mul_pow, two_pi_div_sqrt_three_sq]
            rw [ha_sq]
            field_simp
            norm_num
  have hcoef_le : (1 + ε / 12) ^ 2 / (1 + ε) ^ 2 ≤ 1 - ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]
  exact hsum_ub.trans (mul_le_mul_of_nonneg_right hcoef_le hL_pos.le)

private lemma primorialLogSeries_le_inv_sq {α β a r f' : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β)
    (hℓ : ∀ k : ℕ, 1 ≤ k →
      α * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ) ≤ Real.log (firstPrimesProd k : ℝ) ∧
        Real.log (firstPrimesProd k : ℝ) ≤ β * (⌈(k : ℝ) * Real.log ((k : ℝ) + 1)⌉₊ : ℝ))
    (ha : 1 ≤ a) (hr : 0 < r) (hf' : 0 < f') :
    primorialLogSeries (a * r * f') ≤ (β / (α ^ 2 * f' ^ 2)) * (1 / r ^ 2) := by
  let j : ℕ → ℕ := fun k ↦ ⌈((k + 1 : ℕ) : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) + 1)⌉₊
  have hj_strict : StrictMono j := fun k₁ k₂ hk ↦
    ceil_mul_log_add_one_strictMonoOn (Nat.succ_pos k₁) (Nat.succ_pos k₂)
      (Nat.add_lt_add_right hk 1)
  set z : ℝ := α * r * f'
  have hz_pos : 0 < z := by positivity
  set t : ℝ := Real.exp (-z)
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz_pos)
  have hδ_pos : 0 < a * r * f' := by positivity
  have hF_sum := summable_primorialLogSeries hδ_pos
  have hG_sum : Summable (fun m : ℕ ↦ β * ((m : ℝ) * t ^ m)) :=
    (summable_nat_mul_pow ht0.le ht1).mul_left β
  have hFG : ∀ k : ℕ,
      Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^ (-(a * r * f')) ≤
        β * ((j k : ℝ) * t ^ (j k)) := fun k ↦ by
    have hbds := hℓ (k + 1) (Nat.succ_pos k)
    have hℓ2 : (2 : ℝ) ≤ (firstPrimesProd (k + 1) : ℝ) := by
      exact_mod_cast two_le_firstPrimesProd (Nat.succ_pos k)
    have hℓ_pos : (0 : ℝ) < (firstPrimesProd (k + 1) : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (firstPrimesProd (k + 1) : ℝ) := Real.log_nonneg (by linarith)
    have hexp_ge : z * (j k : ℝ) ≤ a * r * f' * Real.log (firstPrimesProd (k + 1) : ℝ) := by
      calc
        z * (j k : ℝ) = 1 * (r * f' * (α * (j k : ℝ))) := by dsimp [z]; ring
        _ ≤ a * (r * f' * Real.log (firstPrimesProd (k + 1) : ℝ)) :=
          mul_le_mul ha (mul_le_mul_of_nonneg_left hbds.1 (by positivity))
            (by positivity) (by positivity)
        _ = a * r * f' * Real.log (firstPrimesProd (k + 1) : ℝ) := by ring
    have hrpow_le : (firstPrimesProd (k + 1) : ℝ) ^ (-(a * r * f')) ≤ t ^ (j k) := by
      rw [Real.rpow_def_of_pos hℓ_pos]
      calc
        Real.exp (Real.log (firstPrimesProd (k + 1) : ℝ) * -(a * r * f'))
            = Real.exp (-(a * r * f' * Real.log (firstPrimesProd (k + 1) : ℝ))) := by
              congr 1; ring
        _ ≤ Real.exp (-(z * (j k : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
        _ = t ^ (j k) := by
              dsimp [t]
              rw [← Real.exp_nat_mul]
              congr 1; ring
    calc
      Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^ (-(a * r * f'))
          ≤ (β * (j k : ℝ)) * t ^ (j k) :=
            mul_le_mul hbds.2 hrpow_le (Real.rpow_nonneg hℓ_pos.le _)
              (mul_nonneg hβ (Nat.cast_nonneg _))
      _ = β * ((j k : ℝ) * t ^ (j k)) := by ring
  rw [primorialLogSeries_def]
  calc
    (∑' k : ℕ, Real.log (firstPrimesProd (k + 1) : ℝ) *
        (firstPrimesProd (k + 1) : ℝ) ^ (-(a * r * f')))
        ≤ ∑' m : ℕ, β * ((m : ℝ) * t ^ m) :=
          hF_sum.tsum_le_tsum_of_inj j hj_strict.injective (fun m _ ↦ by positivity) hFG hG_sum
    _ = β * ∑' m : ℕ, (m : ℝ) * t ^ m := tsum_mul_left
    _ = β * (t / (1 - t) ^ 2) := by rw [tsum_nat_mul_pow_eq ht0.le ht1]
    _ ≤ β * (1 / z ^ 2) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_one_sub_exp_neg_sq_le_inv_sq hz_pos) hβ
    _ = (β / (α ^ 2 * f' ^ 2)) * (1 / r ^ 2) := by dsimp [z]; ring

private lemma eventually_tsum_S2_le {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑' s : ℕ,
        primorialLogSeries
          ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
            ((s + ⌊Real.log (Real.log (n : ℝ)) ^ 2⌋₊ : ℕ) + 1 : ℝ) *
            sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) ≤
        (ε / 2) * Real.log (n : ℝ) := by
  obtain ⟨α, β, hα_pos, hαβ, hℓ⟩ := exists_log_firstPrimesProd_ceil_bounds
  have hβ_pos : 0 < β := hα_pos.trans_le hαβ
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  set a : ℝ := (1 + ε) * c
  have hc1 : 1 < c := one_lt_two_pi_div_sqrt_three
  have ha1 : 1 ≤ a := by nlinarith
  have hA := tendsto_inv_sq_sqrtDivLogDeriv_div one_lt_exp_ten_add_one
  have htail_tend : Filter.Tendsto
      (fun n : ℕ ↦
        (β / α ^ 2) *
          ((1 / sqrtDivLogDeriv (Real.log (C * (n : ℝ))) ^ 2) /
            (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) *
          (2 * (Real.log (Real.log (n : ℝ)))⁻¹))
      Filter.atTop (nhds ((β / α ^ 2) * 4 * (2 * 0))) :=
    (tendsto_const_nhds.mul hA).mul
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_log_log_natCast_atTop))
  simp only [mul_zero] at htail_tend
  filter_upwards [htail_tend.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
      tendsto_log_log_natCast_atTop.eventually_gt_atTop 2,
      Filter.eventually_ge_atTop 2] with n hsmall hLL2 hn2
  have hn1 : 1 ≤ n := by omega
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hLL_pos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  set m : ℝ := Real.log (C * (n : ℝ))
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_log_exp_ten_add_one_pos hn1
  set T : ℕ := ⌊Real.log (Real.log (n : ℝ)) ^ 2⌋₊
  have hLL_sq4 : 4 < Real.log (Real.log (n : ℝ)) ^ 2 := by nlinarith
  have hT_gt : Real.log (Real.log (n : ℝ)) ^ 2 - 1 < (T : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.log (Real.log (n : ℝ)) ^ 2)]
  have hT_half : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 ≤ (T : ℝ) := by nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by linarith
  have hT1_ge2 : 2 ≤ T + 1 := by
    have h1T : 1 ≤ T :=
      Nat.le_floor (by simpa using (show (1 : ℝ) ≤ Real.log (Real.log (n : ℝ)) ^ 2 by linarith))
    omega
  have hδ_pos : 0 < a * sqrtDivLogDeriv m := by positivity
  have hsum_left : Summable (fun s : ℕ ↦
      primorialLogSeries (a * ((s + T : ℕ) + 1 : ℝ) * sqrtDivLogDeriv m)) := by
    have hshift := (_root_.summable_nat_add_iff T).mpr (summable_primorialLogSeries_succ_mul hδ_pos)
    exact hshift.congr fun s ↦ by congr 1; ring
  have hsum_right : Summable (fun s : ℕ ↦
      (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / ((s + (T + 1) : ℕ) : ℝ) ^ 2)) :=
    (summable_inv_sq_from (T + 1)).mul_left _
  have hterm_le : ∀ s : ℕ,
      primorialLogSeries (a * ((s + T : ℕ) + 1 : ℝ) * sqrtDivLogDeriv m) ≤
        (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) *
          (1 / ((s + (T + 1) : ℕ) : ℝ) ^ 2) := fun s ↦ by
    have heq_r : ((s + T : ℕ) + 1 : ℝ) = ((s + (T + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [heq_r]
    exact primorialLogSeries_le_inv_sq hα_pos hβ_pos.le hℓ ha1 (by positivity) hf'_pos
  have htsum_ub :
      (∑' s : ℕ, primorialLogSeries (a * ((s + T : ℕ) + 1 : ℝ) * sqrtDivLogDeriv m)) ≤
        (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / (T : ℝ)) := by
    calc
      (∑' s : ℕ, primorialLogSeries (a * ((s + T : ℕ) + 1 : ℝ) * sqrtDivLogDeriv m))
          ≤ ∑' s : ℕ,
              (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / ((s + (T + 1) : ℕ) : ℝ) ^ 2) :=
            hsum_left.tsum_le_tsum hterm_le hsum_right
      _ = (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) *
            ∑' s : ℕ, 1 / ((s + (T + 1) : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / (((T + 1 : ℕ) : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_sq_from_le hT1_ge2) (by positivity)
      _ = (β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / (T : ℝ)) := by push_cast; ring
  have hinv_T : 1 / (T : ℝ) ≤ 2 / Real.log (Real.log (n : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ hT_pos (sq_pos_of_pos hLL_pos)]
    linarith
  have hdiv_L :
      ((β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / (T : ℝ))) / Real.log (n : ℝ) ≤
        ε / 2 := by
    calc
      ((β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) * (1 / (T : ℝ))) / Real.log (n : ℝ)
          ≤ ((β / (α ^ 2 * sqrtDivLogDeriv m ^ 2)) *
              (2 / Real.log (Real.log (n : ℝ)) ^ 2)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_T (by positivity)) hL_pos.le
      _ = (β / α ^ 2) *
            ((1 / sqrtDivLogDeriv m ^ 2) /
              (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) *
            (2 * (Real.log (Real.log (n : ℝ)))⁻¹) := by
            have hLL_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hLL_pos.ne'
            have hL_ne : Real.log (n : ℝ) ≠ 0 := hL_pos.ne'
            have hα_ne : α ≠ 0 := hα_pos.ne'
            have hf'_ne : sqrtDivLogDeriv m ≠ 0 := hf'_pos.ne'
            field_simp
      _ ≤ ε / 2 := hsmall
  exact htsum_ub.trans ((div_le_iff₀ hL_pos).mp hdiv_L)

/-- Asymptotic upper bound on the primorial double series: for every $0 < \varepsilon < 1 / 2$,
eventually as $n \to \infty$,
$$\sum_{s=0}^{\infty} \sum_{k=0}^{\infty} \log(\ell_{k+1})
  \ell_{k+1}^{-(1+\varepsilon) \frac{2\pi}{\sqrt{3}} (s + 1) f'(\log((e^{10} + 1) n))}
  \le \left(1 - \frac{\varepsilon}{2}\right) \log n.$$ -/
theorem eventually_tsum_log_firstPrimesProd_rpow_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑' s : ℕ, ∑' k : ℕ,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
              sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) ≤
        (1 - ε / 2) * Real.log (n : ℝ) := by
  filter_upwards [eventually_sum_S1_le hε0 hε1, eventually_tsum_S2_le hε0,
      Filter.eventually_ge_atTop 1] with n hS1 hS2 hn1
  have houter := summable_tsum_log_firstPrimesProd_rpow hε0 hn1
  set T : ℕ := ⌊Real.log (Real.log (n : ℝ)) ^ 2⌋₊
  rw [← houter.sum_add_tsum_nat_add T]
  have hrew : ∀ s : ℕ,
      (∑' k : ℕ,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
              sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n)))) =
      primorialLogSeries
        ((1 + ε) * (2 * Real.pi / Real.sqrt 3) * (s + 1 : ℝ) *
          sqrtDivLogDeriv (Real.log ((Real.exp 10 + 1) * n))) := fun s ↦ by
    rw [inner_tsum_eq_primorialLogSeries]
    congr 1; ring
  simp_rw [hrew]
  linarith

/-! ### 3. Fractional-power shift estimate, strong induction, and main upper bounds -/

private lemma eventually_exp_sqrtDivLog_floor_rpow_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
        sqrtDivLog
          (Real.log ((Real.exp 10 + 1) * (⌊(n : ℝ) ^ (1 - ε / 4)⌋₊ : ℝ)))) ≤
        (ε / 8) *
          Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
            sqrtDivLog (Real.log ((Real.exp 10 + 1) * n))) := by
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  have hc_pos : 0 < c := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have hC_pos : 0 < C := by positivity
  have hA := tendsto_inv_sq_sqrtDivLogDeriv_div one_lt_exp_ten_add_one
  filter_upwards [hA.eventually (Iic_mem_nhds (by norm_num : (4 : ℝ) < 9)),
      tendsto_log_div_log_log_atTop.eventually_gt_atTop
        (9 * (Real.log (8 / ε) / ((1 + ε) * c * (ε / 4))) ^ 2 + 1),
      tendsto_log_log_natCast_atTop.eventually_gt_atTop 0,
      Filter.eventually_ge_atTop 2] with n hA_le hquot_gt hLL_pos hn2
  have hn1 : 1 ≤ n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set x : ℝ := (n : ℝ) ^ (1 - ε / 4)
  have hx1 : 1 ≤ x := Real.one_le_rpow hn_ge1 (by linarith)
  have hfloor1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx1 : ((1 : ℕ) : ℝ) ≤ x)
  have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  set m : ℝ := Real.log (C * (n : ℝ))
  have hm10 : 10 < m := ten_lt_log_exp_ten_add_one_mul hn1
  have hf'_pos : 0 < sqrtDivLogDeriv m := sqrtDivLogDeriv_log_exp_ten_add_one_pos hn1
  have hlog_floor_gt10 : 10 < Real.log (C * (⌊x⌋₊ : ℝ)) :=
    ten_lt_log_exp_ten_add_one_mul hfloor1
  have hlog_Cx_eq : Real.log (C * x) = m - (ε / 4) * Real.log (n : ℝ) := by
    dsimp [m, x]
    rw [Real.log_mul hC_pos.ne' (by positivity), Real.log_mul hC_pos.ne' hn_pos.ne',
      Real.log_rpow hn_pos]
    ring
  have hlog_floor_le : Real.log (C * (⌊x⌋₊ : ℝ)) ≤ m - (ε / 4) * Real.log (n : ℝ) := by
    rw [← hlog_Cx_eq]
    exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hfloor_le hC_pos.le)
  have hf_mono : sqrtDivLog (Real.log (C * (⌊x⌋₊ : ℝ))) ≤
      sqrtDivLog (m - (ε / 4) * Real.log (n : ℝ)) :=
    sqrtDivLog_strictMonoOn.monotoneOn
      (exp_one_lt_ten.trans hlog_floor_gt10).le
      ((exp_one_lt_ten.trans hlog_floor_gt10).le.trans hlog_floor_le) hlog_floor_le
  have hsub_le_m10 : (ε / 4) * Real.log (n : ℝ) ≤ m - 10 := by
    have hm_split : m = Real.log C + Real.log (n : ℝ) := Real.log_mul hC_pos.ne' hn_pos.ne'
    have hLC : 10 < Real.log C := ten_lt_log_exp_ten_add_one
    nlinarith
  have hf_sub := sqrtDivLog_sub_le hm10.le (by positivity) hsub_le_m10
  have hLf'_sq : Real.log (n : ℝ) / (9 * Real.log (Real.log (n : ℝ))) ≤
      (Real.log (n : ℝ) * sqrtDivLogDeriv m) ^ 2 := by
    have hinv_le : 1 / sqrtDivLogDeriv m ^ 2 ≤
        9 * (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      (div_le_iff₀ (mul_pos hL_pos hLL_pos)).mp hA_le
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hinv_le
      (sq_nonneg (Real.log (n : ℝ) * sqrtDivLogDeriv m))
    have hsimp : (Real.log (n : ℝ) * sqrtDivLogDeriv m) ^ 2 *
        (1 / sqrtDivLogDeriv m ^ 2) = Real.log (n : ℝ) ^ 2 := by
      have hf'_ne : sqrtDivLogDeriv m ≠ 0 := hf'_pos.ne'
      field_simp
    rw [hsimp] at hmul
    have hL_pos_ne : 0 < Real.log (n : ℝ) := hL_pos
    nlinarith
  have htarget_nn : 0 ≤ Real.log (8 / ε) / ((1 + ε) * c * (ε / 4)) := by
    have h8 : 1 < 8 / ε := (one_lt_div hε0).mpr (by linarith)
    have hlog8 : 0 < Real.log (8 / ε) := Real.log_pos h8
    positivity
  have hLf'_ge : Real.log (8 / ε) / ((1 + ε) * c * (ε / 4)) ≤
      Real.log (n : ℝ) * sqrtDivLogDeriv m := by
    have hsq_gt : (Real.log (8 / ε) / ((1 + ε) * c * (ε / 4))) ^ 2 <
        Real.log (n : ℝ) / (9 * Real.log (Real.log (n : ℝ))) := by
      have hdiv9 : Real.log (n : ℝ) / (9 * Real.log (Real.log (n : ℝ))) =
          (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) / 9 := by ring
      rw [hdiv9]
      linarith
    have hsq_le := hsq_gt.le.trans hLf'_sq
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hgap : Real.log (8 / ε) ≤
      (1 + ε) * c * (sqrtDivLog m - sqrtDivLog (Real.log (C * (⌊x⌋₊ : ℝ)))) := by
    have h1 : (ε / 4) * Real.log (n : ℝ) * sqrtDivLogDeriv m ≤
        sqrtDivLog m - sqrtDivLog (Real.log (C * (⌊x⌋₊ : ℝ))) := by
      linarith [hf_mono, hf_sub]
    have h2 : Real.log (8 / ε) ≤
        (1 + ε) * c * ((ε / 4) * Real.log (n : ℝ) * sqrtDivLogDeriv m) := by
      have hmul := (div_le_iff₀' (by positivity : 0 < (1 + ε) * c * (ε / 4))).mp hLf'_ge
      linarith [show (1 + ε) * c * (ε / 4) * (Real.log (n : ℝ) * sqrtDivLogDeriv m) =
        (1 + ε) * c * ((ε / 4) * Real.log (n : ℝ) * sqrtDivLogDeriv m) by ring]
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hexp_gap := Real.exp_le_exp.mpr hgap
  rw [Real.exp_log (by positivity), mul_sub, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at hexp_gap
  have hmul_eps := mul_le_mul_of_nonneg_left hexp_gap (by positivity : 0 ≤ ε / 8)
  have hcancel : (ε / 8) * ((8 / ε) *
      Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * (⌊x⌋₊ : ℝ))))) =
      Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * (⌊x⌋₊ : ℝ)))) := by
    have hε_ne : ε ≠ 0 := hε0.ne'
    field_simp
  linarith

private lemma exists_joint_primeExpAntitone_upper_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (primeExpAntitoneProd n : ℝ) ≤
        (1 - ε / 2) * Real.log (n : ℝ) * K *
          Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
            sqrtDivLog (Real.log ((Real.exp 10 + 1) * n))) ∧
      (primeExpAntitoneCount n : ℝ) ≤
        K * Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          sqrtDivLog (Real.log ((Real.exp 10 + 1) * n))) := by
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  have hc_pos : 0 < c := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧
      (∑' s : ℕ, ∑' k : ℕ,
        Real.log (firstPrimesProd (k + 1) : ℝ) *
          (firstPrimesProd (k + 1) : ℝ) ^
            (-(1 + ε) * c * (s + 1 : ℝ) *
              sqrtDivLogDeriv (Real.log (C * n)))) ≤
        (1 - ε / 2) * Real.log (n : ℝ) ∧
      Real.exp ((1 + ε) * c *
        sqrtDivLog (Real.log (C * (⌊(n : ℝ) ^ (1 - ε / 4)⌋₊ : ℝ)))) ≤
        (ε / 8) * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) :=
    (Filter.eventually_ge_atTop 2).and
      ((eventually_tsum_log_firstPrimesProd_rpow_le hε0 hε1).and
        (eventually_exp_sqrtDivLog_floor_rpow_le hε0 hε1))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hev
  let K : ℝ := ((primeExpAntitoneCount n₀ : ℝ) + 1) / (1 - ε / 2)
  have hK_pos : 0 < K := _root_.div_pos (by positivity) (by linarith)
  refine ⟨K, hK_pos, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    rcases le_or_gt n n₀ with hle | hgt
    · have hQ_mono : (primeExpAntitoneCount n : ℝ) ≤ (primeExpAntitoneCount n₀ : ℝ) := by
        exact_mod_cast primeExpAntitoneCount_mono hle
      have hexp_ge1 : 1 ≤ Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) :=
        Real.one_le_exp (mul_nonneg (by positivity) (sqrtDivLog_nonneg _))
      have hK_mul : (1 - ε / 2) * K = (primeExpAntitoneCount n₀ : ℝ) + 1 :=
        mul_div_cancel₀ _ (by linarith)
      have hQ_strong : (primeExpAntitoneCount n : ℝ) ≤
          (1 - ε / 2) * K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
        calc
          (primeExpAntitoneCount n : ℝ)
              ≤ ((primeExpAntitoneCount n₀ : ℝ) + 1) * 1 := by linarith
          _ ≤ ((1 - ε / 2) * K) *
                Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
                rw [hK_mul]
                exact mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
          _ = (1 - ε / 2) * K *
                Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by ring
      have hQ_ub : (primeExpAntitoneCount n : ℝ) ≤
          K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
        have hexp_pos : 0 < K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
          positivity
        nlinarith
      have hW_ub : Real.log (primeExpAntitoneProd n : ℝ) ≤
          (1 - ε / 2) * Real.log (n : ℝ) * K *
            Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
        calc
          Real.log (primeExpAntitoneProd n : ℝ)
              ≤ Real.log (n : ℝ) * (primeExpAntitoneCount n : ℝ) :=
                log_primeExpAntitoneProd_le hn1
          _ ≤ Real.log (n : ℝ) *
                ((1 - ε / 2) * K *
                  Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n)))) :=
              mul_le_mul_of_nonneg_left hQ_strong hlog_nn
          _ = (1 - ε / 2) * Real.log (n : ℝ) * K *
                Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by ring
      exact ⟨hW_ub, hQ_ub⟩
    · obtain ⟨hn2, hdbl_le, hfloor_exp_le⟩ := hn₀ n hgt.le
      have hIH_Q : ∀ m : ℕ, 1 ≤ m → m < n →
          (primeExpAntitoneCount m : ℝ) ≤
            K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * m))) :=
        fun m hm1 hmn ↦ (ih m hmn hm1).2
      have htsum_ub :=
        log_primeExpAntitoneProd_le_tsum_of_upper_bound hε0 hK_pos.le hn1 hIH_Q
      have hW_ub : Real.log (primeExpAntitoneProd n : ℝ) ≤
          (1 - ε / 2) * Real.log (n : ℝ) * K *
            Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
        calc
          Real.log (primeExpAntitoneProd n : ℝ)
              ≤ K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) *
                  ((1 - ε / 2) * Real.log (n : ℝ)) :=
                htsum_ub.trans (mul_le_mul_of_nonneg_left hdbl_le (by positivity))
          _ = (1 - ε / 2) * Real.log (n : ℝ) * K *
                Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by ring
      set x : ℝ := (n : ℝ) ^ (1 - ε / 4)
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      have hx1 : 1 ≤ x := Real.one_le_rpow hn_gt1.le (by linarith)
      have hx_lt_n : x < (n : ℝ) := by
        simpa [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith : 1 - ε / 4 < 1)
      set q : ℕ := ⌊x⌋₊
      have hq1 : 1 ≤ q := Nat.le_floor (by simpa using hx1 : ((1 : ℕ) : ℝ) ≤ x)
      have hqn : q < n := Nat.cast_lt.mp ((Nat.floor_le (by linarith)).trans_lt hx_lt_n)
      have hQq_ub : (primeExpAntitoneCount q : ℝ) ≤
          (ε / 8) * K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
        calc
          (primeExpAntitoneCount q : ℝ)
              ≤ K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * q))) :=
                hIH_Q q hq1 hqn
          _ ≤ K * ((ε / 8) * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n)))) :=
              mul_le_mul_of_nonneg_left hfloor_exp_le hK_pos.le
          _ = (ε / 8) * K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
              ring
      have hW_lb := log_primeExpAntitoneProd_ge_of_floor (n := n) hx1
      rw [Real.log_rpow (by positivity)] at hW_lb
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hfac_pos : 0 < (1 - ε / 4) * Real.log (n : ℝ) := mul_pos (by linarith) hlogn_pos
      have hdiff_ub : (primeExpAntitoneCount n : ℝ) - (primeExpAntitoneCount q : ℝ) ≤
          (1 - ε / 8) * K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
        have hcomb := hW_lb.trans hW_ub
        have hdiv : (primeExpAntitoneCount n : ℝ) - (primeExpAntitoneCount q : ℝ) ≤
            ((1 - ε / 2) / (1 - ε / 4)) * K *
              Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by
          rw [← le_div_iff₀' hfac_pos] at hcomb
          refine hcomb.trans_eq ?_
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
          have h1e_ne : 1 - ε / 4 ≠ 0 := by linarith
          field_simp
        have hrat : (1 - ε / 2) / (1 - ε / 4) ≤ 1 - ε / 8 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg ε]
        calc
          (primeExpAntitoneCount n : ℝ) - (primeExpAntitoneCount q : ℝ)
              ≤ ((1 - ε / 2) / (1 - ε / 4)) *
                  (K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n)))) := by
                linarith
          _ ≤ (1 - ε / 8) *
                (K * Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n)))) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = (1 - ε / 8) * K *
                Real.exp ((1 + ε) * c * sqrtDivLog (Real.log (C * n))) := by ring
      exact ⟨hW_ub, by linarith⟩

/-- Global upper bound on $\log W(n)$ for $0 < \varepsilon < 1 / 2$: there exists $K > 0$ such that
$\log W(n) \le (1 - \varepsilon / 2) (\log n) K
  \exp\!\left((1 + \varepsilon) \frac{2\pi}{\sqrt{3}}
    \sqrt{\frac{\log((e^{10} + 1) n)}{\log \log((e^{10} + 1) n)}}\right)$ for every $n \ge 1$. -/
theorem exists_primeExpAntitoneProd_log_upper_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      Real.log (primeExpAntitoneProd n : ℝ) ≤
        (1 - ε / 2) * Real.log (n : ℝ) * K *
          Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
            Real.sqrt (Real.log ((Real.exp 10 + 1) * n) /
              Real.log (Real.log ((Real.exp 10 + 1) * n)))) := by
  obtain ⟨K, hK, hbounds⟩ := exists_joint_primeExpAntitone_upper_bounds hε0 hε1
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  simpa only [sqrtDivLog_def] using (hbounds n hn).1

/-- Inductive upper bound on $Q(n)$ for $0 < \varepsilon < 1 / 2$: there exists $K > 0$ such that
$Q(n) \le K \exp\!\left((1 + \varepsilon) \frac{2\pi}{\sqrt{3}}
  \sqrt{\frac{\log((e^{10} + 1) n)}{\log \log((e^{10} + 1) n)}}\right)$ for every $n \ge 1$. -/
theorem exists_primeExpAntitoneCount_upper_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      (primeExpAntitoneCount n : ℝ) ≤
        K * Real.exp ((1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          Real.sqrt (Real.log ((Real.exp 10 + 1) * n) /
            Real.log (Real.log ((Real.exp 10 + 1) * n)))) := by
  obtain ⟨K, hK, hbounds⟩ := exists_joint_primeExpAntitone_upper_bounds hε0 hε1
  refine ⟨K, hK, fun n hn ↦ ?_⟩
  simpa only [sqrtDivLog_def] using (hbounds n hn).2

/-- Eventual logarithmic upper bound on $Q(n)$: for every $\varepsilon > 0$, eventually as
$n \to \infty$,
$$\log Q(n) \le (1 + \varepsilon) \frac{2\pi}{\sqrt{3}}
  \sqrt{\frac{\log n}{\log \log n}}.$$ -/
theorem eventually_log_primeExpAntitoneCount_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (primeExpAntitoneCount n : ℝ) ≤
        (1 + ε) * (2 * Real.pi / Real.sqrt 3) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
  let ε' : ℝ := min (ε / 2) (1 / 4)
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_lt : 1 + ε' < 1 + ε := by
    have : ε' ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨K, hK_pos, hQ⟩ := exists_primeExpAntitoneCount_upper_bound hε'0 hε'1
  set c : ℝ := 2 * Real.pi / Real.sqrt 3
  set C : ℝ := Real.exp 10 + 1
  have hc_pos : 0 < c := zero_lt_one.trans one_lt_two_pi_div_sqrt_three
  have hratio_sqrt : Filter.Tendsto
      (fun n : ℕ ↦
        Real.sqrt ((Real.log (C * (n : ℝ)) / Real.log (n : ℝ)) /
          (Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ)))))
      Filter.atTop (nhds 1) := by
    have hq : Filter.Tendsto
        (fun n : ℕ ↦ (Real.log (C * (n : ℝ)) / Real.log (n : ℝ)) /
          (Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ))))
        Filter.atTop (nhds (1 / 1)) :=
      (tendsto_log_const_mul_div_log one_lt_exp_ten_add_one).div
        (tendsto_log_log_const_mul_div_log_log one_lt_exp_ten_add_one) one_ne_zero
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hq
    rw [div_one, Real.sqrt_one] at hs
    exact hs
  have hsqrt_atTop : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp tendsto_log_div_log_log_atTop (max b 0 ^ 2)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc
      b ≤ max b 0 := le_max_left _ _
      _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
      _ ≤ Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
        Real.sqrt_le_sqrt (hN n hn)
  have hcomb_tend : Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log K / c) * (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))⁻¹ +
          (1 + ε') *
            Real.sqrt ((Real.log (C * (n : ℝ)) / Real.log (n : ℝ)) /
              (Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ)))))
      Filter.atTop (nhds ((Real.log K / c) * 0 + (1 + ε') * 1)) :=
    (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hsqrt_atTop)).add
      (tendsto_const_nhds.mul hratio_sqrt)
  simp only [mul_zero, zero_add, mul_one] at hcomb_tend
  filter_upwards [hcomb_tend.eventually (Iic_mem_nhds hε'_lt),
      tendsto_log_log_natCast_atTop.eventually_gt_atTop 0,
      tendsto_log_natCast_atTop.eventually_gt_atTop 1,
      Filter.eventually_ge_atTop 2] with n hsmall hLL_pos hL1 hn2
  have hn1 : 1 ≤ n := by omega
  have hL_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hL1
  have hQ_pos : 0 < (primeExpAntitoneCount n : ℝ) :=
    Nat.cast_pos.mpr (primeExpAntitoneCount_pos hn1)
  have hlog_Q_le : Real.log (primeExpAntitoneCount n : ℝ) ≤
      Real.log K + (1 + ε') * c *
        Real.sqrt (Real.log (C * (n : ℝ)) / Real.log (Real.log (C * (n : ℝ)))) := by
    have hlog := Real.log_le_log hQ_pos (hQ n hn1)
    rwa [Real.log_mul hK_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) :=
    Real.sqrt_pos.mpr (_root_.div_pos hL_pos hLL_pos)
  have hsqrt_split :
      Real.sqrt (Real.log (C * (n : ℝ)) / Real.log (Real.log (C * (n : ℝ)))) =
        Real.sqrt ((Real.log (C * (n : ℝ)) / Real.log (n : ℝ)) /
          (Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ)))) *
          Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    rw [← Real.sqrt_mul _ (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))]
    · congr 1
      have hL_ne : Real.log (n : ℝ) ≠ 0 := hL_pos.ne'
      have hLL_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hLL_pos.ne'
      field_simp
    · have hm_gt10 := ten_lt_log_exp_ten_add_one_mul hn1
      have hlogm_pos : 0 < Real.log (Real.log (C * (n : ℝ))) :=
        Real.log_pos (by linarith)
      positivity
  calc
    Real.log (primeExpAntitoneCount n : ℝ)
        ≤ Real.log K + (1 + ε') * c *
            Real.sqrt (Real.log (C * (n : ℝ)) / Real.log (Real.log (C * (n : ℝ)))) := hlog_Q_le
    _ = ((Real.log K / c) * (Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))⁻¹ +
          (1 + ε') *
            Real.sqrt ((Real.log (C * (n : ℝ)) / Real.log (n : ℝ)) /
              (Real.log (Real.log (C * (n : ℝ))) / Real.log (Real.log (n : ℝ))))) *
          (c * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) := by
        rw [hsqrt_split]
        have hc_ne : c ≠ 0 := hc_pos.ne'
        have hs_ne : Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≠ 0 :=
          hsqrt_pos.ne'
        field_simp
    _ ≤ (1 + ε) * (c * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = (1 + ε) * c * Real.sqrt (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by ring

end Papers.arxiv_2207_09410
