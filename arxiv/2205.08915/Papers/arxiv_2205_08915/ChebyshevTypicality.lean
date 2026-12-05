module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v2), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08915.ClassicalSubadditivity

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform i.i.d. Chebyshev Typicality and Majorization Approximation

This module formalizes the uniform i.i.d. typicality and majorization-approximation core underlying
Lemma 5 (Typicality) of Henrik Wilming, *"Correlations in typicality and an affirmative solution to
the exact catalytic entropy conjecture"*, `arXiv:2205.08915v2`.

For any fixed finite alphabet size `d : ℕ`, entropy gap parameter `δ > 0`, and accuracy `ε > 0`, we
construct a sample size `n : ℕ` (with `1 ≤ n`) depending **only** on `(d, δ, ε)` such that for any
two probability distributions `p, p' : Fin d → ℝ` (`IsProbDist p`, `IsProbDist p'`) satisfying the
base-2 Shannon entropy gap `shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p'`, the `n`-fold
i.i.d. product distribution `piVec p` majorizes a probability distribution `Q` on `Fin n → Fin d`
within trace distance `(1 / 2) * ∑ ω, |Q ω - piVec p' ω| ≤ ε` (and strictly `< ε`).

## Main declarations

* `Papers.arxiv_2205_08915.mul_log_sq_le_four`: `t * (Real.log t) ^ 2 ≤ 4` for `t ∈ [0, 1]`.
* `Papers.arxiv_2205_08915.sum_mul_centered_log_sq_le`: universal bound `≤ 4 * d` on the
  single-letter surprisal variance of any `IsProbDist q` on `Fin d`.
* `Papers.arxiv_2205_08915.siteDev`, `Papers.arxiv_2205_08915.totalDev`: single-site and total
  centered surprisal on `Fin n → Fin d`.
* `Papers.arxiv_2205_08915.sum_piVec_mul_totalDev_sq_le`: i.i.d. total surprisal variance bound
  `∑ ω, piVec q ω * (totalDev n q ω) ^ 2 ≤ 4 * n * d`.
* `Papers.arxiv_2205_08915.chebyshev_totalDev_tail_le`,
  `Papers.arxiv_2205_08915.piVec_upper_tail_le`,
  `Papers.arxiv_2205_08915.one_sub_le_sum_piVec_lower_typical`: Chebyshev tail bounds for
  `piVec q`.
* `Papers.arxiv_2205_08915.weaklySubmajorizedBy_of_le_of_sum_le_subset`: threshold criterion for
  `TauCeti.WeaklySubmajorizedBy`.
* `Papers.arxiv_2205_08915.exists_n_chebyshev_majorized_approx`,
  `Papers.arxiv_2205_08915.exists_n_chebyshev_majorized_approx_lt`: uniform sample-size existence
  theorems for majorized `ε`-approximation of `piVec p'` by `piVec p` whenever
  `shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p'`.

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):

* Lemma 5 (Typicality) proof (lines 252–276):
  `exists_n_chebyshev_majorized_approx` and `exists_n_chebyshev_majorized_approx_lt` formalize the
  uniform-in-`(p, p')` majorization-approximation step on line 269, proved unconditionally via
  elementary i.i.d. Chebyshev concentration and weak submajorization.
-/

public section

open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2205_08915

/-! ### 1. Universal second-moment bound on single-letter surprisal -/

/-- For every `t ∈ [0, 1]`, `t * (Real.log t) ^ 2 ≤ 4`. -/
theorem mul_log_sq_le_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (Real.log t) ^ 2 ≤ 4 := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  · set u := Real.sqrt t
    have hu_pos : 0 < u := Real.sqrt_pos.mpr ht_pos
    have hu_le_one : u ≤ 1 := Real.sqrt_le_one.mpr ht1
    have hlog_u_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu_le_one
    have hlog_inv : -Real.log u ≤ u⁻¹ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)).trans (sub_le_self _ zero_le_one)
    have hlog_t : Real.log t = 2 * Real.log u := by
      have h := Real.log_sqrt ht0
      linarith
    have hneg_log_t_nonneg : 0 ≤ -Real.log t := by linarith
    have hneg_log_t_le : -Real.log t ≤ 2 * u⁻¹ := by linarith
    have hsq : (Real.log t) ^ 2 ≤ (2 * u⁻¹) ^ 2 := by
      calc
        (Real.log t) ^ 2 = (-Real.log t) * (-Real.log t) := by ring
        _ ≤ (2 * u⁻¹) * (2 * u⁻¹) :=
          mul_le_mul hneg_log_t_le hneg_log_t_le hneg_log_t_nonneg (by positivity)
        _ = (2 * u⁻¹) ^ 2 := by ring
    have hu_sq : u ^ 2 = t := Real.sq_sqrt ht0
    calc
      t * (Real.log t) ^ 2 ≤ t * (2 * u⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hsq ht0
      _ = 4 * (t * (u ^ 2)⁻¹) := by ring
      _ = 4 * (t * t⁻¹) := by rw [hu_sq]
      _ = 4 := by rw [mul_inv_cancel₀ ht_pos.ne', mul_one]

private lemma finiteShannonEntropy_eq_sum_mul_neg_log {d : ℕ} (q : Fin d → ℝ) :
    finiteShannonEntropy q = ∑ a : Fin d, q a * (-Real.log (q a)) := by
  rw [finiteShannonEntropy_eq_sum_negMulLog]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Real.negMulLog]
  ring

/-- For any probability distribution `q : Fin d → ℝ`, the uncentered second moment of single-letter
surprisal satisfies `∑ a, q a * (Real.log (q a)) ^ 2 ≤ 4 * d`. -/
theorem sum_mul_log_sq_le {d : ℕ} {q : Fin d → ℝ} (hq : IsProbDist q) :
    ∑ a : Fin d, q a * (Real.log (q a)) ^ 2 ≤ 4 * (d : ℝ) := by
  calc
    ∑ a : Fin d, q a * (Real.log (q a)) ^ 2 ≤ ∑ _a : Fin d, (4 : ℝ) := by
      refine sum_le_sum fun a _ ↦ ?_
      have ha := hq.mem_Icc a
      exact mul_log_sq_le_four ha.1 ha.2
    _ = 4 * (d : ℝ) := by
      simp [mul_comm]

/-- For any probability distribution `q : Fin d → ℝ`, the centered single-letter surprisal has
expectation zero: `∑ a, q a * (-Real.log (q a) - finiteShannonEntropy q) = 0`. -/
theorem sum_mul_centered_log_eq_zero {d : ℕ} {q : Fin d → ℝ} (hq : IsProbDist q) :
    ∑ a : Fin d, q a * (-Real.log (q a) - finiteShannonEntropy q) = 0 := by
  calc
    ∑ a : Fin d, q a * (-Real.log (q a) - finiteShannonEntropy q)
        = (∑ a : Fin d, q a * (-Real.log (q a))) -
            (∑ a : Fin d, q a) * finiteShannonEntropy q := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    _ = finiteShannonEntropy q - 1 * finiteShannonEntropy q := by
          rw [← finiteShannonEntropy_eq_sum_mul_neg_log, hq.sum_eq_one]
    _ = 0 := by ring

/-- Universal single-letter surprisal variance bound for any probability distribution
`q : Fin d → ℝ`: `∑ a, q a * (-Real.log (q a) - finiteShannonEntropy q) ^ 2 ≤ 4 * d`. -/
theorem sum_mul_centered_log_sq_le {d : ℕ} {q : Fin d → ℝ} (hq : IsProbDist q) :
    ∑ a : Fin d, q a * (-Real.log (q a) - finiteShannonEntropy q) ^ 2 ≤ 4 * (d : ℝ) := by
  have hid :
      ∑ a : Fin d, q a * (-Real.log (q a) - finiteShannonEntropy q) ^ 2 =
        (∑ a : Fin d, q a * (Real.log (q a)) ^ 2) - (finiteShannonEntropy q) ^ 2 := by
    calc
      ∑ a : Fin d, q a * (-Real.log (q a) - finiteShannonEntropy q) ^ 2
          = ∑ a : Fin d,
              (q a * (Real.log (q a)) ^ 2 -
                2 * finiteShannonEntropy q * (q a * (-Real.log (q a))) +
                (finiteShannonEntropy q) ^ 2 * q a) := by
            refine sum_congr rfl fun a _ ↦ ?_
            ring
      _ = (∑ a : Fin d, q a * (Real.log (q a)) ^ 2) -
            2 * finiteShannonEntropy q * (∑ a : Fin d, q a * (-Real.log (q a))) +
            (finiteShannonEntropy q) ^ 2 * (∑ a : Fin d, q a) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
      _ = (∑ a : Fin d, q a * (Real.log (q a)) ^ 2) -
            2 * finiteShannonEntropy q * finiteShannonEntropy q +
            (finiteShannonEntropy q) ^ 2 * 1 := by
            rw [← finiteShannonEntropy_eq_sum_mul_neg_log, hq.sum_eq_one]
      _ = (∑ a : Fin d, q a * (Real.log (q a)) ^ 2) - (finiteShannonEntropy q) ^ 2 := by ring
  rw [hid]
  linarith [sq_nonneg (finiteShannonEntropy q), sum_mul_log_sq_le hq]

/-! ### 2. Product distribution on `Fin n → Fin d` and i.i.d. variance additivity -/

/-- Single-site centered surprisal `-log q(ω_k) - finiteShannonEntropy q` at coordinate `k`. -/
noncomputable def siteDev {d n : ℕ} (q : Fin d → ℝ) (k : Fin n) (ω : Fin n → Fin d) : ℝ :=
  -Real.log (q (ω k)) - finiteShannonEntropy q

/-- Definitional expansion of `siteDev`. -/
theorem siteDev_def {d n : ℕ} (q : Fin d → ℝ) (k : Fin n) (ω : Fin n → Fin d) :
    siteDev q k ω = -Real.log (q (ω k)) - finiteShannonEntropy q := by rfl

/-- Total centered surprisal `∑ k : Fin n, (-log q(ω_k) - finiteShannonEntropy q)` on
`Fin n → Fin d`. -/
noncomputable def totalDev {d : ℕ} (n : ℕ) (q : Fin d → ℝ) (ω : Fin n → Fin d) : ℝ :=
  ∑ k : Fin n, siteDev q k ω

/-- Definitional expansion of `totalDev`. -/
theorem totalDev_def {d : ℕ} (n : ℕ) (q : Fin d → ℝ) (ω : Fin n → Fin d) :
    totalDev n q ω = ∑ k : Fin n, siteDev q k ω := by rfl

/-- Single-site marginal expectation under `piVec q`. -/
theorem sum_piVec_mul_single {d n : ℕ} {q : Fin d → ℝ} (hq : IsProbDist q)
    (k : Fin n) (f : Fin d → ℝ) :
    ∑ ω : Fin n → Fin d, piVec q ω * f (ω k) = ∑ a : Fin d, q a * f a := by
  set g : Fin n → Fin d → ℝ := fun i a ↦ if i = k then q a * f a else q a
  have hterm : ∀ ω : Fin n → Fin d, piVec q ω * f (ω k) = ∏ i : Fin n, g i (ω i) := by
    intro ω
    rw [← mul_prod_erase univ (fun i ↦ g i (ω i)) (mem_univ k)]
    have herase : ∏ i ∈ univ.erase k, g i (ω i) = ∏ i ∈ univ.erase k, q (ω i) :=
      prod_congr rfl fun i hi ↦ by simp [g, (mem_erase.mp hi).1]
    simp only [g, ↓reduceIte, herase]
    calc
      piVec q ω * f (ω k)
          = (q (ω k) * ∏ i ∈ univ.erase k, q (ω i)) * f (ω k) := by
            rw [piVec_apply, ← mul_prod_erase univ (fun i ↦ q (ω i)) (mem_univ k)]
      _ = q (ω k) * f (ω k) * ∏ i ∈ univ.erase k, q (ω i) := by ring
  simp_rw [hterm, sum_prod_pi, ← mul_prod_erase univ (fun i ↦ ∑ a : Fin d, g i a) (mem_univ k)]
  have herase : ∏ i ∈ univ.erase k, (∑ a : Fin d, g i a) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    simp [g, (mem_erase.mp hi).1, hq.sum_eq_one]
  rw [herase]
  simp [g]

/-- Two-site marginal expectation of a product `f (ω j) * h (ω k)` (`j ≠ k`) under `piVec q`. -/
theorem sum_piVec_mul_pair {d n : ℕ} {q : Fin d → ℝ} (hq : IsProbDist q)
    {j k : Fin n} (hjk : j ≠ k) (f h : Fin d → ℝ) :
    ∑ ω : Fin n → Fin d, piVec q ω * (f (ω j) * h (ω k)) =
      (∑ a : Fin d, q a * f a) * (∑ a : Fin d, q a * h a) := by
  set g : Fin n → Fin d → ℝ :=
    fun i a ↦ if i = j then q a * f a else if i = k then q a * h a else q a
  have hkm : k ∈ univ.erase j := mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
  have hterm :
      ∀ ω : Fin n → Fin d, piVec q ω * (f (ω j) * h (ω k)) = ∏ i : Fin n, g i (ω i) := by
    intro ω
    rw [← mul_prod_erase univ (fun i ↦ g i (ω i)) (mem_univ j),
      ← mul_prod_erase (univ.erase j) (fun i ↦ g i (ω i)) hkm]
    have herase :
        ∏ i ∈ (univ.erase j).erase k, g i (ω i) = ∏ i ∈ (univ.erase j).erase k, q (ω i) :=
      prod_congr rfl fun i hi ↦ by
        have hik : i ≠ k := (mem_erase.mp hi).1
        have hij : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
        simp [g, hij, hik]
    have hgj : g j (ω j) = q (ω j) * f (ω j) := by simp [g]
    have hgk : g k (ω k) = q (ω k) * h (ω k) := by simp [g, hjk.symm]
    rw [hgj, hgk, herase]
    have hiid :
        piVec q ω = q (ω j) * (q (ω k) * ∏ i ∈ (univ.erase j).erase k, q (ω i)) := by
      rw [piVec_apply, ← mul_prod_erase univ (fun i ↦ q (ω i)) (mem_univ j),
        ← mul_prod_erase (univ.erase j) (fun i ↦ q (ω i)) hkm]
    rw [hiid]
    ring
  simp_rw [hterm, sum_prod_pi,
    ← mul_prod_erase univ (fun i ↦ ∑ a : Fin d, g i a) (mem_univ j),
    ← mul_prod_erase (univ.erase j) (fun i ↦ ∑ a : Fin d, g i a) hkm]
  have herase : ∏ i ∈ (univ.erase j).erase k, (∑ a : Fin d, g i a) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    have hik : i ≠ k := (mem_erase.mp hi).1
    have hij : i ≠ j := (mem_erase.mp (mem_erase.mp hi).2).1
    simp [g, hij, hik, hq.sum_eq_one]
  rw [herase]
  simp [g, hjk.symm]

/-- Each single-site centered surprisal `siteDev q k` has expectation zero under `piVec q`. -/
theorem sum_piVec_mul_siteDev_eq_zero {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) (k : Fin n) :
    ∑ ω : Fin n → Fin d, piVec q ω * siteDev q k ω = 0 := by
  unfold siteDev
  rw [sum_piVec_mul_single hq k (fun a ↦ -Real.log (q a) - finiteShannonEntropy q)]
  exact sum_mul_centered_log_eq_zero hq

/-- Distinct sites `j ≠ k` have zero centered-surprisal covariance under `piVec q`. -/
theorem sum_piVec_mul_siteDev_mul_siteDev_eq_zero {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) {j k : Fin n} (hjk : j ≠ k) :
    ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q j ω * siteDev q k ω) = 0 := by
  unfold siteDev
  rw [sum_piVec_mul_pair hq hjk
    (fun a ↦ -Real.log (q a) - finiteShannonEntropy q)
    (fun a ↦ -Real.log (q a) - finiteShannonEntropy q)]
  rw [sum_mul_centered_log_eq_zero hq, zero_mul]

/-- Each single-site centered surprisal has second moment at most `4 * d` under `piVec q`. -/
theorem sum_piVec_mul_siteDev_sq_le {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) (k : Fin n) :
    ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q k ω) ^ 2 ≤ 4 * (d : ℝ) := by
  have hsingle :=
    sum_piVec_mul_single hq k (fun a ↦ (-Real.log (q a) - finiteShannonEntropy q) ^ 2)
  simpa [siteDev] using hsingle.le.trans (sum_mul_centered_log_sq_le hq)

/-- The total centered surprisal `totalDev n q` has second moment at most `4 * n * d` under
`piVec q`. -/
theorem sum_piVec_mul_totalDev_sq_le {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) :
    ∑ ω : Fin n → Fin d, piVec q ω * (totalDev n q ω) ^ 2 ≤ 4 * (n : ℝ) * (d : ℝ) := by
  have hexpand :
      (∑ ω : Fin n → Fin d, piVec q ω * (totalDev n q ω) ^ 2) =
        ∑ j : Fin n, ∑ k : Fin n,
          ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q j ω * siteDev q k ω) := by
    calc
      (∑ ω : Fin n → Fin d, piVec q ω * (totalDev n q ω) ^ 2)
          = ∑ ω : Fin n → Fin d,
              ∑ j : Fin n, ∑ k : Fin n, piVec q ω * (siteDev q j ω * siteDev q k ω) := by
            refine sum_congr rfl fun ω _ ↦ ?_
            unfold totalDev
            rw [sq, sum_mul, mul_sum]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [mul_sum, mul_sum]
      _ = ∑ j : Fin n, ∑ ω : Fin n → Fin d,
            ∑ k : Fin n, piVec q ω * (siteDev q j ω * siteDev q k ω) := sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n,
            ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q j ω * siteDev q k ω) :=
          sum_congr rfl fun _ _ ↦ sum_comm
  rw [hexpand]
  have hdiag :
      (∑ j : Fin n, ∑ k : Fin n,
        ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q j ω * siteDev q k ω)) =
        ∑ j : Fin n, ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q j ω) ^ 2 := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [sum_eq_single j]
    · refine sum_congr rfl fun ω _ ↦ ?_
      ring
    · intro k _ hkj
      exact sum_piVec_mul_siteDev_mul_siteDev_eq_zero hq hkj.symm
    · intro hj
      exact absurd (mem_univ j) hj
  rw [hdiag]
  calc
    (∑ j : Fin n, ∑ ω : Fin n → Fin d, piVec q ω * (siteDev q j ω) ^ 2)
        ≤ ∑ _j : Fin n, (4 * (d : ℝ)) :=
          sum_le_sum fun j _ ↦ sum_piVec_mul_siteDev_sq_le hq j
    _ = 4 * (n : ℝ) * (d : ℝ) := by
          simp
          ring

/-! ### 3. Chebyshev tail bounds for `piVec q` -/

/-- Whenever `piVec q ω > 0`, the total centered surprisal equals
`-Real.log (piVec q ω) - n * finiteShannonEntropy q`. -/
theorem totalDev_eq_of_piVec_pos {d n : ℕ} {q : Fin d → ℝ}
    {ω : Fin n → Fin d} (hω : 0 < piVec q ω) :
    totalDev n q ω = -Real.log (piVec q ω) - (n : ℝ) * finiteShannonEntropy q := by
  have hne : ∀ k : Fin n, q (ω k) ≠ 0 := by
    intro k hk0
    have hprod0 : piVec q ω = 0 := by
      rw [piVec_apply]
      exact prod_eq_zero (mem_univ k) hk0
    exact hω.ne' hprod0
  unfold totalDev siteDev
  rw [piVec_apply, sum_sub_distrib, sum_neg_distrib, ← Real.log_prod (fun k _ ↦ hne k)]
  simp

/-- Chebyshev tail inequality for the total centered surprisal `totalDev n q`: for any `n ≥ 1`
and `η > 0`, the probability that `|totalDev n q ω| ≥ n * η` is at most `(4 * d) / (n * η ^ 2)`. -/
theorem chebyshev_totalDev_tail_le {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    (∑ ω ∈ univ.filter (fun ω : Fin n → Fin d ↦ (n : ℝ) * η ≤ |totalDev n q ω|),
      piVec q ω) ≤ (4 * (d : ℝ)) / ((n : ℝ) * η ^ 2) := by
  have hpi : IsProbDist (piVec (n := n) q) := isProbDist_piVec hq
  set S := univ.filter (fun ω : Fin n → Fin d ↦ (n : ℝ) * η ≤ |totalDev n q ω|)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnη_pos : 0 < (n : ℝ) * η := mul_pos hn_pos hη
  have hmarkov :
      ((n : ℝ) * η) ^ 2 * (∑ ω ∈ S, piVec q ω) ≤ 4 * (n : ℝ) * (d : ℝ) := by
    calc
      ((n : ℝ) * η) ^ 2 * (∑ ω ∈ S, piVec q ω)
          = ∑ ω ∈ S, piVec q ω * ((n : ℝ) * η) ^ 2 := by
            rw [mul_sum]
            refine sum_congr rfl fun ω _ ↦ mul_comm _ _
      _ ≤ ∑ ω ∈ S, piVec q ω * (totalDev n q ω) ^ 2 := by
            refine sum_le_sum fun ω hω ↦ ?_
            have hle : (n : ℝ) * η ≤ |totalDev n q ω| := (mem_filter.mp hω).2
            have hsq : ((n : ℝ) * η) ^ 2 ≤ (totalDev n q ω) ^ 2 := by
              rw [← sq_abs (totalDev n q ω)]
              exact pow_le_pow_left₀ hnη_pos.le hle 2
            exact mul_le_mul_of_nonneg_left hsq (hpi.nonneg ω)
      _ ≤ ∑ ω : Fin n → Fin d, piVec q ω * (totalDev n q ω) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun ω ↦
              mul_nonneg (hpi.nonneg ω) (sq_nonneg _)
      _ ≤ 4 * (n : ℝ) * (d : ℝ) := sum_piVec_mul_totalDev_sq_le hq
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hη))]
  calc
    (∑ ω ∈ S, piVec q ω) * ((n : ℝ) * η ^ 2)
        = (((n : ℝ) * η) ^ 2 * ∑ ω ∈ S, piVec q ω) / (n : ℝ) := by
          field_simp
    _ ≤ (4 * (n : ℝ) * (d : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hmarkov hn_pos.le
    _ = 4 * (d : ℝ) := by
          field_simp

/-- Upper-tail probability bound for `piVec q`: the total probability of outcomes `ω` with
`piVec q ω > exp (-n (finiteShannonEntropy q - η))` is at most `(4 * d) / (n * η ^ 2)`. -/
theorem piVec_upper_tail_le {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    (∑ ω ∈ univ.filter
        (fun ω : Fin n → Fin d ↦
          Real.exp (-(n : ℝ) * (finiteShannonEntropy q - η)) < piVec q ω),
      piVec q ω) ≤ (4 * (d : ℝ)) / ((n : ℝ) * η ^ 2) := by
  have hpi : IsProbDist (piVec (n := n) q) := isProbDist_piVec hq
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ ↦ hpi.nonneg ω)).trans
    (chebyshev_totalDev_tail_le hq hn hη)
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω ⊢
  have hexp_pos : 0 < Real.exp (-(n : ℝ) * (finiteShannonEntropy q - η)) := Real.exp_pos _
  have hiid_pos : 0 < piVec q ω := hexp_pos.trans hω
  have hlog : -(n : ℝ) * (finiteShannonEntropy q - η) < Real.log (piVec q ω) := by
    rw [← Real.log_exp (-(n : ℝ) * (finiteShannonEntropy q - η))]
    exact Real.log_lt_log hexp_pos hω
  have hdev := totalDev_eq_of_piVec_pos hiid_pos
  have hneg : (n : ℝ) * η ≤ -totalDev n q ω := by linarith
  exact hneg.trans (neg_le_abs _)

/-- Lower-typicality probability bound for `piVec q`: the total probability of outcomes `ω`
with `piVec q ω ≥ exp (-n (finiteShannonEntropy q + η))` is at least `1 - (4 * d) / (n * η ^ 2)`. -/
theorem one_sub_le_sum_piVec_lower_typical {d n : ℕ} {q : Fin d → ℝ}
    (hq : IsProbDist q) (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    1 - (4 * (d : ℝ)) / ((n : ℝ) * η ^ 2) ≤
      ∑ ω ∈ univ.filter
          (fun ω : Fin n → Fin d ↦
            Real.exp (-(n : ℝ) * (finiteShannonEntropy q + η)) ≤ piVec q ω),
        piVec q ω := by
  have hpi : IsProbDist (piVec (n := n) q) := isProbDist_piVec hq
  set P : (Fin n → Fin d) → Prop :=
    fun ω ↦ Real.exp (-(n : ℝ) * (finiteShannonEntropy q + η)) ≤ piVec q ω
  set S := univ.filter (fun ω : Fin n → Fin d ↦ (n : ℝ) * η ≤ |totalDev n q ω|)
  have hpart := sum_filter_add_sum_filter_not univ P (piVec q)
  rw [hpi.sum_eq_one] at hpart
  have hcompl :
      (∑ ω ∈ univ.filter (fun ω ↦ ¬P ω), piVec q ω) ≤ ∑ ω ∈ S, piVec q ω := by
    rw [sum_filter, sum_filter]
    refine sum_le_sum fun ω _ ↦ ?_
    by_cases hP : P ω
    · simp only [hP, not_true_eq_false, ↓reduceIte]
      split_ifs
      · exact hpi.nonneg ω
      · exact le_rfl
    · simp only [hP, not_false_eq_true, ↓reduceIte]
      rcases (hpi.nonneg ω).eq_or_lt with h0 | hpos
      · rw [← h0]
        split_ifs <;> exact le_rfl
      · have hlt : piVec q ω < Real.exp (-(n : ℝ) * (finiteShannonEntropy q + η)) :=
          not_le.mp hP
        have hlog : Real.log (piVec q ω) < -(n : ℝ) * (finiteShannonEntropy q + η) := by
          rw [← Real.log_exp (-(n : ℝ) * (finiteShannonEntropy q + η))]
          exact Real.log_lt_log hpos hlt
        have hdev := totalDev_eq_of_piVec_pos hpos
        have hS : (n : ℝ) * η ≤ |totalDev n q ω| :=
          (by linarith : (n : ℝ) * η ≤ totalDev n q ω).trans (le_abs_self _)
        simp only [hS, ↓reduceIte, le_rfl]
  have hcheb := chebyshev_totalDev_tail_le hq hn hη
  linarith

/-! ### 4. Weak submajorization criterion and majorized approximation -/

/-- Threshold criterion for weak submajorization (`TauCeti.WeaklySubmajorizedBy`):
if `u, v : Fin N → ℝ` are nonnegative, every coordinate of `u` is at most `M`, every coordinate
of `v` on a subset `T : Finset (Fin N)` is at least `M`, and `∑ i, u i ≤ ∑ i ∈ T, v i`, then
`TauCeti.WeaklySubmajorizedBy u v`. -/
theorem weaklySubmajorizedBy_of_le_of_sum_le_subset {N : ℕ} {u v : Fin N → ℝ} {M : ℝ}
    {T : Finset (Fin N)} (hu0 : ∀ i, 0 ≤ u i) (huM : ∀ i, u i ≤ M) (hv0 : ∀ i, 0 ≤ v i)
    (hvM : ∀ i ∈ T, M ≤ v i) (hsum : ∑ i, u i ≤ ∑ i ∈ T, v i) :
    TauCeti.WeaklySubmajorizedBy u v := by
  rw [TauCeti.weaklySubmajorizedBy_def]
  intro k
  rw [← TauCeti.prefixSum_min k (TauCeti.decSort u),
    ← TauCeti.prefixSum_min k (TauCeti.decSort v)]
  set m := min k N
  have hmN : m ≤ N := min_le_right k N
  have hdec_u0 : 0 ≤ TauCeti.decSort u := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hu0 _
  have hdec_v0 : 0 ≤ TauCeti.decSort v := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact hv0 _
  have hdec_uM : ∀ j, TauCeti.decSort u j ≤ M := fun j ↦ by
    rw [TauCeti.decSort_eq_comp_sortDesc]
    exact huM _
  rcases le_total m T.card with hmT | hTm
  · obtain ⟨S, hST, hScard⟩ := exists_subset_card_eq hmT
    calc
      TauCeti.prefixSum m (TauCeti.decSort u)
          = ∑ j : Fin m, TauCeti.decSort u (Fin.castLE hmN j) :=
            TauCeti.prefixSum_eq_sum_castLE hmN (TauCeti.decSort u)
      _ ≤ ∑ _j : Fin m, M := sum_le_sum fun j _ ↦ hdec_uM _
      _ = m • M := by simp
      _ = S.card • M := by rw [hScard]
      _ ≤ ∑ i ∈ S, v i := card_nsmul_le_sum S v M fun i hi ↦ hvM i (hST hi)
      _ ≤ TauCeti.prefixSum S.card (TauCeti.decSort v) := TauCeti.sum_le_prefixSum_decSort v S
      _ = TauCeti.prefixSum m (TauCeti.decSort v) := by rw [hScard]
  · calc
      TauCeti.prefixSum m (TauCeti.decSort u)
          ≤ TauCeti.prefixSum N (TauCeti.decSort u) :=
            TauCeti.monotone_prefixSum hdec_u0 hmN
      _ = ∑ i, TauCeti.decSort u i := TauCeti.prefixSum_of_le le_rfl (TauCeti.decSort u)
      _ = ∑ i, u i := TauCeti.sum_decSort u
      _ ≤ ∑ i ∈ T, v i := hsum
      _ ≤ TauCeti.prefixSum T.card (TauCeti.decSort v) := TauCeti.sum_le_prefixSum_decSort v T
      _ ≤ TauCeti.prefixSum m (TauCeti.decSort v) :=
            TauCeti.monotone_prefixSum hdec_v0 hTm

/-- Uniform i.i.d. Chebyshev typicality and majorized approximation (`≤ ε` form):
for every alphabet size `d : ℕ`, entropy gap `δ > 0`, and error tolerance `ε > 0`, there exists a
sample size `n : ℕ` (with `1 ≤ n`) depending only on `(d, δ, ε)` such that for all probability
distributions `p, p' : Fin d → ℝ` (`IsProbDist p`, `IsProbDist p'`) with
`shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p'`, there exists a probability distribution
`Q : (Fin n → Fin d) → ℝ` (`IsProbDist Q`) majorized by `piVec (n := n) p` (`ClassicalMajorizes
(piVec p) Q`) satisfying `(1 / 2 : ℝ) * ∑ ω, |Q ω - piVec p' ω| ≤ ε`. -/
theorem exists_n_chebyshev_majorized_approx (d : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {p p' : Fin d → ℝ},
        IsProbDist p →
        IsProbDist p' →
        shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p' →
        ∃ Q : (Fin n → Fin d) → ℝ,
          IsProbDist Q ∧
          ClassicalMajorizes (piVec (n := n) p) Q ∧
          (1 / 2 : ℝ) * (∑ ω : Fin n → Fin d, |Q ω - piVec (n := n) p' ω|) ≤ ε := by
  set η : ℝ := Real.log 2 * δ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hη : 0 < η := mul_pos hlog2 hδ
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  have hε'_le_ε : ε' ≤ ε := min_le_left ε 1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((8 * (d : ℝ)) / (ε' * η ^ 2))
  set n : ℕ := max 1 n₀
  have hn1 : 1 ≤ n := le_max_left 1 n₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htail_le : (4 * (d : ℝ)) / ((n : ℝ) * η ^ 2) ≤ ε' / 2 := by
    have hn_ge : (8 * (d : ℝ)) / (ε' * η ^ 2) ≤ (n : ℝ) :=
      hn₀.le.trans (Nat.cast_le.mpr (le_max_right 1 n₀))
    rw [div_le_iff₀ (mul_pos hn_pos (sq_pos_of_pos hη))]
    have h1 : 8 * (d : ℝ) ≤ (n : ℝ) * (ε' * η ^ 2) :=
      (div_le_iff₀ (mul_pos hε'_pos (sq_pos_of_pos hη))).mp hn_ge
    linarith
  refine ⟨n, hn1, ?_⟩
  intro p p' hp hp' hgap
  have hpi_p : IsProbDist (piVec (n := n) p) := isProbDist_piVec hp
  have hpi_p' : IsProbDist (piVec (n := n) p') := isProbDist_piVec hp'
  have hgap_nat : finiteShannonEntropy p + 2 * η < finiteShannonEntropy p' := by
    rw [finiteShannonEntropy_eq_log_two_mul p, finiteShannonEntropy_eq_log_two_mul p']
    have hmul := mul_lt_mul_of_pos_left hgap hlog2
    linarith
  set M_p : ℝ := Real.exp (-(n : ℝ) * (finiteShannonEntropy p + η))
  set M_p' : ℝ := Real.exp (-(n : ℝ) * (finiteShannonEntropy p' - η))
  have hM_le : M_p' ≤ M_p := by
    refine Real.exp_le_exp.mpr ?_
    have hlt : finiteShannonEntropy p + η < finiteShannonEntropy p' - η := by linarith
    nlinarith
  set G : Finset (Fin n → Fin d) :=
    univ.filter (fun ω : Fin n → Fin d ↦ piVec p' ω ≤ M_p')
  set x : (Fin n → Fin d) → ℝ :=
    fun ω ↦ if piVec p' ω ≤ M_p' then (1 - ε' / 2) * piVec p' ω else 0
  have hc_nonneg : 0 ≤ 1 - ε' / 2 := by linarith
  have hc_le_one : 1 - ε' / 2 ≤ 1 := by linarith
  have hx_nonneg : ∀ ω, 0 ≤ x ω := fun ω ↦ by
    dsimp [x]
    split_ifs
    · exact mul_nonneg hc_nonneg (hpi_p'.nonneg ω)
    · exact le_rfl
  have hx_le_iid : ∀ ω, x ω ≤ piVec p' ω := fun ω ↦ by
    dsimp [x]
    split_ifs
    · exact mul_le_of_le_one_left (hpi_p'.nonneg ω) hc_le_one
    · exact hpi_p'.nonneg ω
  have hx_le_Mp : ∀ ω, x ω ≤ M_p := fun ω ↦ by
    dsimp [x]
    split_ifs with hle
    · calc
        (1 - ε' / 2) * piVec p' ω ≤ 1 * M_p' :=
          mul_le_mul hc_le_one hle (hpi_p'.nonneg ω) zero_le_one
        _ = M_p' := one_mul M_p'
        _ ≤ M_p := hM_le
    · exact (Real.exp_pos _).le
  have hsum_x_le : ∑ ω : Fin n → Fin d, x ω ≤ 1 - ε' / 2 := by
    calc
      ∑ ω : Fin n → Fin d, x ω
          ≤ ∑ ω : Fin n → Fin d, (1 - ε' / 2) * piVec p' ω := by
            refine sum_le_sum fun ω _ ↦ ?_
            dsimp [x]
            split_ifs
            · exact le_rfl
            · exact mul_nonneg hc_nonneg (hpi_p'.nonneg ω)
      _ = (1 - ε' / 2) * ∑ ω : Fin n → Fin d, piVec p' ω := by rw [← mul_sum]
      _ = 1 - ε' / 2 := by rw [hpi_p'.sum_eq_one, mul_one]
  have hsum_x_ge : 1 - ε' ≤ ∑ ω : Fin n → Fin d, x ω := by
    have hpart :=
      sum_filter_add_sum_filter_not univ (fun ω : Fin n → Fin d ↦ piVec p' ω ≤ M_p')
        (piVec p')
    rw [hpi_p'.sum_eq_one] at hpart
    have hnot :
        univ.filter (fun ω : Fin n → Fin d ↦ ¬piVec p' ω ≤ M_p') =
          univ.filter (fun ω : Fin n → Fin d ↦ M_p' < piVec p' ω) := by
      ext ω
      simp [not_le]
    have htail_p' :
        (∑ ω ∈ univ.filter (fun ω : Fin n → Fin d ↦ ¬piVec p' ω ≤ M_p'),
          piVec p' ω) ≤ ε' / 2 := by
      rw [hnot]
      exact (piVec_upper_tail_le hp' hn1 hη).trans htail_le
    have hG_ge : 1 - ε' / 2 ≤ ∑ ω ∈ G, piVec p' ω := by linarith
    have hsum_x_eq : ∑ ω : Fin n → Fin d, x ω = (1 - ε' / 2) * ∑ ω ∈ G, piVec p' ω := by
      rw [mul_sum, sum_filter]
    have hsq_ge : 1 - ε' ≤ (1 - ε' / 2) * (1 - ε' / 2) := by nlinarith
    calc
      1 - ε' ≤ (1 - ε' / 2) * (1 - ε' / 2) := hsq_ge
      _ ≤ (1 - ε' / 2) * ∑ ω ∈ G, piVec p' ω :=
        mul_le_mul_of_nonneg_left hG_ge hc_nonneg
      _ = ∑ ω : Fin n → Fin d, x ω := hsum_x_eq.symm
  set T_p : Finset (Fin n → Fin d) :=
    univ.filter (fun ω : Fin n → Fin d ↦ M_p ≤ piVec p ω)
  have hTp_ge : 1 - ε' / 2 ≤ ∑ ω ∈ T_p, piVec p ω := by
    have hlow := one_sub_le_sum_piVec_lower_typical hp hn1 hη
    linarith
  let N := Fintype.card (Fin n → Fin d)
  let e : (Fin n → Fin d) ≃ Fin N := Fintype.equivFin (Fin n → Fin d)
  set T : Finset (Fin N) := T_p.map e.toEmbedding
  have hsub : TauCeti.WeaklySubmajorizedBy (x ∘ e.symm) (piVec p ∘ e.symm) := by
    refine weaklySubmajorizedBy_of_le_of_sum_le_subset (T := T) (M := M_p)
      (fun i ↦ hx_nonneg (e.symm i)) (fun i ↦ hx_le_Mp (e.symm i))
      (fun i ↦ hpi_p.nonneg (e.symm i)) (fun i hi ↦ ?_) ?_
    · simp only [T, T_p, mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply] at hi
      rcases hi with ⟨ω, hω, rfl⟩
      simpa using hω
    · have hsum_xe : ∑ i : Fin N, (x ∘ e.symm) i = ∑ ω : Fin n → Fin d, x ω :=
        Equiv.sum_comp e.symm x
      have hsum_Te : ∑ i ∈ T, (piVec p ∘ e.symm) i = ∑ ω ∈ T_p, piVec p ω := by
        rw [sum_map]
        refine sum_congr rfl fun ω _ ↦ ?_
        simp
      rw [hsum_xe, hsum_Te]
      exact hsum_x_le.trans hTp_ge
  obtain ⟨u, hxu, hmaj⟩ := hsub.exists_le_majorizedBy
  set Q : (Fin n → Fin d) → ℝ := u ∘ e
  have hQe : Q ∘ e.symm = u := by
    ext i
    simp [Q]
  have hmajQ : TauCeti.MajorizedBy (Q ∘ e.symm) (piVec p ∘ e.symm) := by
    rwa [hQe]
  have hcmaj : ClassicalMajorizes (piVec (n := n) p) Q :=
    (classicalMajorizes_iff_majorizedBy_equiv e).mpr hmajQ
  have hQ_prob : IsProbDist Q := hcmaj.isProbDist hpi_p
  have hxQ : ∀ ω, x ω ≤ Q ω := fun ω ↦ by
    simpa [Q] using hxu (e ω)
  have hdist :
      (∑ ω : Fin n → Fin d, |Q ω - piVec p' ω|) ≤ 2 * (1 - ∑ ω : Fin n → Fin d, x ω) := by
    calc
      (∑ ω : Fin n → Fin d, |Q ω - piVec p' ω|)
          ≤ ∑ ω : Fin n → Fin d, ((Q ω - x ω) + (piVec p' ω - x ω)) := by
            refine sum_le_sum fun ω _ ↦ ?_
            exact abs_le.mpr ⟨by linarith [hxQ ω], by linarith [hx_le_iid ω]⟩
      _ = (∑ ω : Fin n → Fin d, Q ω - ∑ ω : Fin n → Fin d, x ω) +
            (∑ ω : Fin n → Fin d, piVec p' ω - ∑ ω : Fin n → Fin d, x ω) := by
            simp only [sum_add_distrib, sum_sub_distrib]
      _ = 2 * (1 - ∑ ω : Fin n → Fin d, x ω) := by
            rw [hQ_prob.sum_eq_one, hpi_p'.sum_eq_one]
            ring
  refine ⟨Q, hQ_prob, hcmaj, ?_⟩
  linarith

/-- Strict-error version of `exists_n_chebyshev_majorized_approx` (`< ε` form):
for every alphabet size `d : ℕ`, entropy gap `δ > 0`, and error tolerance `ε > 0`, there exists a
sample size `n : ℕ` (with `1 ≤ n`) depending only on `(d, δ, ε)` such that for all probability
distributions `p, p' : Fin d → ℝ` (`IsProbDist p`, `IsProbDist p'`) with
`shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p'`, there exists `Q : (Fin n → Fin d) → ℝ`
(`IsProbDist Q`) majorized by `piVec (n := n) p` with strict trace-distance bound
`(1 / 2 : ℝ) * ∑ ω, |Q ω - piVec p' ω| < ε`. -/
theorem exists_n_chebyshev_majorized_approx_lt (d : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {p p' : Fin d → ℝ},
        IsProbDist p →
        IsProbDist p' →
        shannonEntropyBase2 p + 2 * δ < shannonEntropyBase2 p' →
        ∃ Q : (Fin n → Fin d) → ℝ,
          IsProbDist Q ∧
          ClassicalMajorizes (piVec (n := n) p) Q ∧
          (1 / 2 : ℝ) * (∑ ω : Fin n → Fin d, |Q ω - piVec (n := n) p' ω|) < ε := by
  obtain ⟨n, hn1, happrox⟩ := exists_n_chebyshev_majorized_approx d hδ (half_pos hε)
  refine ⟨n, hn1, ?_⟩
  intro p p' hp hp' hgap
  obtain ⟨Q, hQ, hmaj, hdist⟩ := happrox hp hp' hgap
  exact ⟨Q, hQ, hmaj, hdist.trans_lt (half_lt_self hε)⟩

end Papers.arxiv_2205_08915

end
