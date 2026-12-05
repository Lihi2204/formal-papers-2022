module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Van Dung Nguyen and Nguyen The Vinh,
"A Tseng type stochastic forward-backward algorithm for monotone inclusions", arXiv:2202.09759 (v1),
https://arxiv.org/abs/2202.09759. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_09759.Preliminaries
public import Papers.arxiv_2202_09759.AlgorithmConvergence
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import TauCeti.Analysis.Convex.Differentiability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rates and Composite Stochastic Optimization

This module formalizes the nonasymptotic and asymptotic convergence-rate analysis in Section 3
of Nguyen and Vinh (`arXiv:2202.09759v1`), including the auxiliary power-logarithm family
`\eqref{phi}`, integral comparison inequalities `\eqref{ineint}`, the sequence-recurrence lemma
(Lemma 3.7, ), the mean-squared error rate theorem (Theorem 3.8,  /
`\eqref{rate}`), the optimal `O(1/n)` rate remark (Remark 3.9(2)), and the composite convex
minimization corollary (Corollary 3.10, ).

## Main declarations

* `phiPower`, `monotoneOn_phiPower`, `phiPower_sub_le_sum_rpow`, `sum_rpow_le_phiPower`:
  the power-logarithm function `\eqref{phi}`, monotonicity on `(0, ∞)`, and partial-sum bounds
  `\eqref{ineint}`.
* `nonasymptotic_recurrence_bound_alpha_one`, `nonasymptotic_recurrence_bound_alpha_lt_one`:
  Lemma 3.7, nonasymptotic bounds `\eqref{alpha11}` and `\eqref{alpha01}`.
* `mean_sq_error_isBigO`: Theorem 3.8, mean-squared error decay rates `\eqref{rate}`
  under strong monotonicity.
* `best_rate_isBigO_inv_nat`: Remark 3.9(2), the optimal `O(1/n)` rate for `α = 1`, `θ ≥ 2`,
  and `a > 1`.
* `CompositeMinimization`, `composite_minimization_rate`,
  `composite_minimization_ae_weak_tendsto`: Corollary 3.10, composite convex
  minimization `f + h` via stochastic forward-backward-forward splitting.

## Source correspondence

* `main.tex`, Section 3:
  * Equation `\eqref{phi}` and `\eqref{ineint}`: `phiPower`, `monotoneOn_phiPower`,
    `phiPower_sub_le_sum_rpow`, `sum_rpow_le_phiPower`.
  * Lemma 3.7:
    `nonasymptotic_recurrence_bound_alpha_one`, `nonasymptotic_recurrence_bound_alpha_lt_one`.
  * Theorem 3.8: `mean_sq_error_isBigO`.
  * Remark 3.9(2): `best_rate_isBigO_inv_nat`.
  * Corollary 3.10:
    `CompositeMinimization`, `composite_minimization_rate`,
    `composite_minimization_ae_weak_tendsto`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2202_09759

section AuxiliaryPhiPower

/-- **Auxiliary power-logarithm family** (`\eqref{phi}`):
`φ_c(t) = (t ^ c - 1) / c` for `c ≠ 0` and `φ_0(t) = log t`. -/
@[expose] noncomputable def phiPower (c t : ℝ) : ℝ :=
  if c = 0 then Real.log t else (t ^ c - 1) / c

theorem phiPower_def (c t : ℝ) :
    phiPower c t = if c = 0 then Real.log t else (t ^ c - 1) / c :=
  rfl

@[simp] theorem phiPower_zero (t : ℝ) : phiPower 0 t = Real.log t := by simp [phiPower]

theorem phiPower_of_ne_zero {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    phiPower c t = (t ^ c - 1) / c := by simp [phiPower, hc]

@[simp] theorem phiPower_one_right (c : ℝ) : phiPower c 1 = 0 := by
  by_cases hc : c = 0 <;> simp [phiPower_def, hc]

/-- Monotonicity of `phiPower c` on `(0, ∞)` for every `c : ℝ`. -/
theorem monotoneOn_phiPower (c : ℝ) : MonotoneOn (phiPower c) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [phiPower_of_ne_zero hc.ne, phiPower_of_ne_zero hc.ne]
    have hrpow : y ^ c ≤ x ^ c := Real.rpow_le_rpow_of_nonpos hx hxy hc.le
    have hdiv := div_le_div_of_nonneg_right (show y ^ c - 1 ≤ x ^ c - 1 by linarith)
      (neg_nonneg.2 hc.le)
    rw [div_neg, div_neg] at hdiv; linarith
  · simp only [phiPower_zero]; exact Real.log_le_log hx hxy
  · rw [phiPower_of_ne_zero hc.ne', phiPower_of_ne_zero hc.ne']
    exact div_le_div_of_nonneg_right (by linarith [Real.rpow_le_rpow hx.le hxy hc.le]) hc.le

private lemma hasDerivAt_phiPower (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (phiPower c) (t ^ (c - 1)) t := by
  by_cases hc : c = 0
  · subst hc
    simpa [Real.rpow_neg_one] using
      (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  · have hdiv := ((Real.hasDerivAt_rpow_const (p := c) (Or.inl ht.ne')).sub_const 1).div_const c
    rw [mul_div_cancel_left₀ _ hc] at hdiv
    exact hdiv.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ phiPower_of_ne_zero hc x)

private lemma phiPower_unit_step_bounds {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a) :
    (a + 1) ^ (-δ) ≤ phiPower (1 - δ) (a + 1) - phiPower (1 - δ) a ∧
      phiPower (1 - δ) (a + 1) - phiPower (1 - δ) a ≤ a ^ (-δ) := by
  have hcont : ContinuousOn (phiPower (1 - δ)) (Set.Icc a (a + 1)) := fun x hx ↦
    (hasDerivAt_phiPower (1 - δ) (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo a (a + 1), HasDerivAt (phiPower (1 - δ)) (x ^ (-δ)) x :=
    fun x hx ↦ by
      simpa [sub_sub_cancel_left] using hasDerivAt_phiPower (1 - δ) (lt_trans ha hx.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (phiPower (1 - δ))
    (fun x ↦ x ^ (-δ)) (by linarith) hcont hderiv
  have hdiff : phiPower (1 - δ) (a + 1) - phiPower (1 - δ) a = ξ ^ (-δ) := by
    have h1 := (div_eq_iff (show (a + 1) - a ≠ 0 by linarith)).1 hslope.symm; linarith
  rw [hdiff]
  exact ⟨Real.rpow_le_rpow_of_nonpos (lt_trans ha hξ.1) hξ.2.le (neg_nonpos.2 hδ),
    Real.rpow_le_rpow_of_nonpos ha hξ.1.le (neg_nonpos.2 hδ)⟩

/-- **Integral comparison lower bound** (`\eqref{ineint}`): for `δ ≥ 0` and `2 ≤ m ≤ n`,
`φ_{1 - δ}(n + 1) - φ_{1 - δ}(m) ≤ ∑ k ∈ [m, n], k ^ (-δ)`. -/
theorem phiPower_sub_le_sum_rpow {δ : ℝ} (hδ : 0 ≤ δ) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    phiPower (1 - δ) (n + 1 : ℝ) - phiPower (1 - δ) (m : ℝ) ≤
      ∑ k ∈ Finset.Icc m n, (k : ℝ) ^ (-δ) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    exact (phiPower_unit_step_bounds hδ (by positivity)).2
  | succ k hmk ih =>
    have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep :=
      (phiPower_unit_step_bounds hδ (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ) by positivity)).2
    push_cast at hstep ⊢; linarith

/-- **Integral comparison upper bound** (`\eqref{ineint}`): for `δ ≥ 0` and `2 ≤ m ≤ n`,
`∑ k ∈ [m, n], k ^ (-δ) ≤ φ_{1 - δ}(n)`. -/
theorem sum_rpow_le_phiPower {δ : ℝ} (hδ : 0 ≤ δ) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc m n, (k : ℝ) ^ (-δ) ≤ phiPower (1 - δ) (n : ℝ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
  have htel : ∑ k ∈ Finset.Icc m n, (k : ℝ) ^ (-δ) ≤
      phiPower (1 - δ) (n : ℝ) - phiPower (1 - δ) ((m : ℝ) - 1) := by
    induction n, hmn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      have hstep := (phiPower_unit_step_bounds hδ (show (0 : ℝ) < (m : ℝ) - 1 by linarith)).1
      rwa [show ((m : ℝ) - 1) + 1 = (m : ℝ) by ring] at hstep
    | succ k hmk ih =>
      have hIcc : Finset.Icc m (k + 1) = insert (k + 1) (Finset.Icc m k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hk2 : 2 ≤ k := le_trans hm hmk
      have hstep := (phiPower_unit_step_bounds hδ (show (0 : ℝ) < (k : ℝ) by positivity)).1
      push_cast at hstep ⊢; linarith
  have hphi_nn : 0 ≤ phiPower (1 - δ) ((m : ℝ) - 1) := by
    rw [← phiPower_one_right (1 - δ)]
    exact monotoneOn_phiPower (1 - δ) (by norm_num)
      (show (0 : ℝ) < (m : ℝ) - 1 by linarith) (by linarith)
  linarith

end AuxiliaryPhiPower

section RecurrenceBounds

private lemma unroll_linear_recurrence {α_seq β_seq s : ℕ → ℝ} {n₀ : ℕ}
    (hα_lt : ∀ k ≥ n₀, α_seq k < 1)
    (hrec : ∀ k ≥ n₀, s (k + 1) ≤ (1 - α_seq k) * s k + β_seq k) {n : ℕ} (hn : n₀ ≤ n) :
    s (n + 1) ≤ s n₀ * (∏ k ∈ Finset.Icc n₀ n, (1 - α_seq k)) +
      ∑ k ∈ Finset.Icc n₀ n, (∏ i ∈ Finset.Icc (k + 1) n, (1 - α_seq i)) * β_seq k := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton, Finset.sum_singleton,
      Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self n₀), Finset.prod_empty, one_mul]
    linarith [hrec n₀ le_rfl]
  | succ k hmk ih =>
    have hfac_nn : 0 ≤ 1 - α_seq (k + 1) := sub_nonneg.2 (hα_lt (k + 1) (by omega)).le
    have hmul := mul_le_mul_of_nonneg_left ih hfac_nn
    have hstep := hrec (k + 1) (by omega)
    have hIcc : Finset.Icc n₀ (k + 1) = insert (k + 1) (Finset.Icc n₀ k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc_prod : ∏ j ∈ Finset.Icc n₀ (k + 1), (1 - α_seq j) =
        (1 - α_seq (k + 1)) * ∏ j ∈ Finset.Icc n₀ k, (1 - α_seq j) := by
      rw [hIcc, Finset.prod_insert (by simp)]
    have hIcc_sum :
        ∑ j ∈ Finset.Icc n₀ (k + 1),
          (∏ i ∈ Finset.Icc (j + 1) (k + 1), (1 - α_seq i)) * β_seq j =
        (1 - α_seq (k + 1)) *
          ∑ j ∈ Finset.Icc n₀ k, (∏ i ∈ Finset.Icc (j + 1) k, (1 - α_seq i)) * β_seq j +
          β_seq (k + 1) := by
      rw [hIcc, Finset.sum_insert (by simp),
        Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self (k + 1)), Finset.prod_empty, one_mul,
        Finset.mul_sum, add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := (Finset.mem_Icc.1 hj).2
      have hIcc' : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc', Finset.prod_insert (by simp)]; ring
    rw [hIcc_prod, hIcc_sum]; linarith

private lemma prod_one_sub_le_exp_neg_sum (α_seq : ℕ → ℝ) (A B : ℕ)
    (hα_le : ∀ k ∈ Finset.Icc A B, α_seq k ≤ 1) :
    ∏ k ∈ Finset.Icc A B, (1 - α_seq k) ≤ Real.exp (-∑ k ∈ Finset.Icc A B, α_seq k) := by
  have hprod : ∏ k ∈ Finset.Icc A B, (1 - α_seq k) ≤
      ∏ k ∈ Finset.Icc A B, Real.exp (-α_seq k) :=
    Finset.prod_le_prod₀ (fun k hk ↦ sub_nonneg.2 (hα_le k hk))
      (fun k _ ↦ by linarith [Real.add_one_le_exp (-α_seq k)])
  rwa [← Real.exp_sum, Finset.sum_neg_distrib] at hprod

private lemma prod_one_sub_inv_le_rpow {a : ℝ} {n₀ m n : ℕ} (ha : 0 < a) (han₀ : a < (n₀ : ℝ))
    (hm : 2 ≤ m) (hn₀m : n₀ ≤ m) (hmn : m ≤ n + 1) :
    ∏ i ∈ Finset.Icc m n, (1 - a / (i : ℝ)) ≤ ((m : ℝ) / (n + 1 : ℝ)) ^ a := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
  · push_cast; simp [div_self hn1_pos.ne']
  · have hmn' : m ≤ n := Nat.lt_succ_iff.1 hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hα_le : ∀ i ∈ Finset.Icc m n, a / (i : ℝ) ≤ 1 := fun i hi ↦ by
      have hi_ge : (n₀ : ℝ) ≤ (i : ℝ) := Nat.cast_le.2 (le_trans hn₀m (Finset.mem_Icc.1 hi).1)
      exact (div_le_one (lt_of_lt_of_le (lt_trans ha han₀) hi_ge)).2 (le_trans han₀.le hi_ge)
    have hsum_eq : ∑ i ∈ Finset.Icc m n, a / (i : ℝ) =
        a * ∑ i ∈ Finset.Icc m n, (i : ℝ) ^ (-1 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, Real.rpow_neg_one]
    have hint := phiPower_sub_le_sum_rpow zero_le_one hm hmn'
    rw [sub_self, phiPower_zero, phiPower_zero] at hint
    have hexp_le : -∑ i ∈ Finset.Icc m n, a / (i : ℝ) ≤
        Real.log ((m : ℝ) / (n + 1 : ℝ)) * a := by
      rw [hsum_eq, Real.log_div hm_pos.ne' hn1_pos.ne']; nlinarith
    calc ∏ i ∈ Finset.Icc m n, (1 - a / (i : ℝ))
        ≤ Real.exp (-∑ i ∈ Finset.Icc m n, a / (i : ℝ)) := prod_one_sub_le_exp_neg_sum _ m n hα_le
      _ ≤ Real.exp (Real.log ((m : ℝ) / (n + 1 : ℝ)) * a) := Real.exp_le_exp.2 hexp_le
      _ = ((m : ℝ) / (n + 1 : ℝ)) ^ a := (Real.rpow_def_of_pos (div_pos hm_pos hn1_pos) a).symm

private lemma prod_one_sub_rpow_le_exp {α a : ℝ} {n₀ m n : ℕ} (hα_pos : 0 < α) (hα_lt : α < 1)
    (ha : 0 < a) (hα_step : ∀ k ≥ n₀, a / (k : ℝ) ^ α < 1)
    (hm : 2 ≤ m) (hn₀m : n₀ ≤ m) (hmn : m ≤ n) :
    ∏ i ∈ Finset.Icc m n, (1 - a / (i : ℝ) ^ α) ≤
      Real.exp (a * ((m : ℝ) ^ (1 - α) - (n + 1 : ℝ) ^ (1 - α)) / (1 - α)) := by
  have hα_le : ∀ i ∈ Finset.Icc m n, a / (i : ℝ) ^ α ≤ 1 := fun i hi ↦
    (hα_step i (le_trans hn₀m (Finset.mem_Icc.1 hi).1)).le
  have hsum_eq : ∑ i ∈ Finset.Icc m n, a / (i : ℝ) ^ α =
      a * ∑ i ∈ Finset.Icc m n, (i : ℝ) ^ (-α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg i)]
  have hint := phiPower_sub_le_sum_rpow hα_pos.le hm hmn
  have h1α_ne : 1 - α ≠ 0 := sub_ne_zero.2 hα_lt.ne'
  rw [phiPower_of_ne_zero h1α_ne, phiPower_of_ne_zero h1α_ne] at hint
  rw [show ((n + 1 : ℝ) ^ (1 - α) - 1) / (1 - α) - ((m : ℝ) ^ (1 - α) - 1) / (1 - α) =
    ((n + 1 : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α) by ring] at hint
  have hexp_le : -∑ i ∈ Finset.Icc m n, a / (i : ℝ) ^ α ≤
      a * ((m : ℝ) ^ (1 - α) - (n + 1 : ℝ) ^ (1 - α)) / (1 - α) := by
    rw [hsum_eq]; have hmul := mul_le_mul_of_nonneg_left hint ha.le
    linarith [show -(a * (((n + 1 : ℝ) ^ (1 - α) - (m : ℝ) ^ (1 - α)) / (1 - α))) =
      a * ((m : ℝ) ^ (1 - α) - (n + 1 : ℝ) ^ (1 - α)) / (1 - α) by ring]
  exact (prod_one_sub_le_exp_neg_sum _ m n hα_le).trans (Real.exp_le_exp.2 hexp_le)

/-- **Nonasymptotic recurrence bound for `α = 1`** (Lemma 3.7(1), ,
): if `s (n + 1) ≤ (1 - a / n) * s n + b / n ^ β` for all `n ≥ n₀ > 1` with
`a < n₀` and `0 < a ≤ β`, `β > 1`, then `\eqref{alpha11}` holds for every `n ≥ 2 * n₀`. -/
theorem nonasymptotic_recurrence_bound_alpha_one {s : ℕ → ℝ} {a b β : ℝ} {n₀ : ℕ}
    (_hβ : 1 < β) (ha : 0 < a) (haβ : a ≤ β) (hb : 0 < b) (hn₀ : 1 < n₀)
    (han₀ : a < (n₀ : ℝ)) (hs_nn : ∀ n, 0 ≤ s n)
    (hrec : ∀ n ≥ n₀, s (n + 1) ≤ (1 - a / (n : ℝ)) * s n + b / (n : ℝ) ^ β)
    {n : ℕ} (hn : 2 * n₀ ≤ n) :
    s (n + 1) ≤
      s n₀ * ((n₀ : ℝ) / (n + 1 : ℝ)) ^ a +
        (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a *
          phiPower (a + 1 - β) (n : ℝ) := by
  have hn₀n : n₀ ≤ n := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hα_lt : ∀ k ≥ n₀, a / (k : ℝ) < 1 := fun k hk ↦
    (div_lt_one (lt_of_lt_of_le hn₀_pos (Nat.cast_le.2 hk))).2
      (lt_of_lt_of_le han₀ (Nat.cast_le.2 hk))
  have hunroll := unroll_linear_recurrence hα_lt hrec hn₀n
  have hfirst : s n₀ * (∏ k ∈ Finset.Icc n₀ n, (1 - a / (k : ℝ))) ≤
      s n₀ * ((n₀ : ℝ) / (n + 1 : ℝ)) ^ a :=
    mul_le_mul_of_nonneg_left
      (prod_one_sub_inv_le_rpow ha han₀ hn₀ le_rfl (Nat.le_succ_of_le hn₀n)) (hs_nn n₀)
  have hterm : ∀ k ∈ Finset.Icc n₀ n,
      (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ))) * (b / (k : ℝ) ^ β) ≤
        (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * (k : ℝ) ^ (-(β - a)) := by
    intro k hk; obtain ⟨hn₀k, hkn⟩ := Finset.mem_Icc.1 hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hn₀_pos (Nat.cast_le.2 hn₀k)
    have hstep1 := mul_le_mul_of_nonneg_right
      (prod_one_sub_inv_le_rpow ha han₀ (by omega) (by omega) (Nat.succ_le_succ hkn))
      (div_nonneg hb.le (Real.rpow_nonneg hk_pos.le β))
    have hk1_eq : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by
      push_cast; field_simp [hk_pos.ne']
    have h1k_le : 1 + 1 / (k : ℝ) ≤ 1 + 1 / (n₀ : ℝ) := by
      linarith [one_div_le_one_div_of_le hn₀_pos (Nat.cast_le.2 hn₀k : (n₀ : ℝ) ≤ (k : ℝ))]
    have hstep1' : (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ))) * (b / (k : ℝ) ^ β) ≤
        (b / (n + 1 : ℝ) ^ a) * (k : ℝ) ^ (-(β - a)) * (1 + 1 / (k : ℝ)) ^ a := by
      refine hstep1.trans_eq ?_
      rw [hk1_eq, Real.div_rpow (by positivity) hn1_pos.le,
        Real.mul_rpow hk_pos.le (by positivity),
        show (k : ℝ) ^ a * (1 + 1 / (k : ℝ)) ^ a / (n + 1 : ℝ) ^ a * (b / (k : ℝ) ^ β) =
          (b / (n + 1 : ℝ) ^ a) * ((k : ℝ) ^ a / (k : ℝ) ^ β) * (1 + 1 / (k : ℝ)) ^ a by ring,
        ← Real.rpow_sub hk_pos, show a - β = -(β - a) by ring]
    have hmul := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1k_le ha.le)
      (by positivity : 0 ≤ (b / (n + 1 : ℝ) ^ a) * (k : ℝ) ^ (-(β - a)))
    linarith [show (b / (n + 1 : ℝ) ^ a) * (k : ℝ) ^ (-(β - a)) * (1 + 1 / (n₀ : ℝ)) ^ a =
        (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * (k : ℝ) ^ (-(β - a)) by ring]
  have hsum_le : ∑ k ∈ Finset.Icc n₀ n,
      (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ))) * (b / (k : ℝ) ^ β) ≤
      (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * phiPower (a + 1 - β) (n : ℝ) := by
    have hint := sum_rpow_le_phiPower (sub_nonneg.2 haβ) hn₀ hn₀n
    rw [show 1 - (β - a) = a + 1 - β by ring] at hint
    calc ∑ k ∈ Finset.Icc n₀ n,
          (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ))) * (b / (k : ℝ) ^ β)
        ≤ (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a *
            ∑ k ∈ Finset.Icc n₀ n, (k : ℝ) ^ (-(β - a)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * phiPower (a + 1 - β) (n : ℝ) :=
          mul_le_mul_of_nonneg_left hint (by positivity)
  linarith

/-- **Nonasymptotic recurrence bound for `1 / 2 < α < 1`** (Lemma 3.7(2), ,
): if `s (n + 1) ≤ (1 - a / n ^ α) * s n + b / n ^ β` for all `n ≥ n₀ > 1` with
`a / n ^ α < 1`, `0 < a ≤ β`, and `β > 1`, then `\eqref{alpha01}` holds for every `n ≥ 2 * n₀`. -/
theorem nonasymptotic_recurrence_bound_alpha_lt_one {s : ℕ → ℝ} {α a b β : ℝ} {n₀ : ℕ}
    (hα_lo : 1 / 2 < α) (hα_hi : α < 1) (hβ : 1 < β) (ha : 0 < a) (_haβ : a ≤ β)
    (hb : 0 < b) (hn₀ : 1 < n₀) (hα_step : ∀ n ≥ n₀, a / (n : ℝ) ^ α < 1)
    (hs_nn : ∀ n, 0 ≤ s n)
    (hrec : ∀ n ≥ n₀, s (n + 1) ≤ (1 - a / (n : ℝ) ^ α) * s n + b / (n : ℝ) ^ β)
    {n : ℕ} (hn : 2 * n₀ ≤ n) :
    let t : ℝ := 1 - (2 : ℝ) ^ (α - 1)
    s (n + 1) ≤
      (b * phiPower (1 - β) (n : ℝ) +
          s n₀ * Real.exp (a * (n₀ : ℝ) ^ (1 - α) / (1 - α))) *
        Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) +
        b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α)) := by
  intro t
  have hα_pos : 0 < α := by linarith
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα_hi
  have hβα_pos : 0 < β - α := by linarith
  have hn₀n : n₀ ≤ n := by omega
  have hn_ge4 : 4 ≤ n := by omega
  have ht_lt_one : t < 1 := by
    dsimp only [t]; linarith [Real.rpow_pos_of_pos (zero_lt_two (α := ℝ)) (α - 1)]
  have hunroll := unroll_linear_recurrence hα_step hrec hn₀n
  have hfirst : s n₀ * (∏ k ∈ Finset.Icc n₀ n, (1 - a / (k : ℝ) ^ α)) ≤
      s n₀ * Real.exp (a * (n₀ : ℝ) ^ (1 - α) / (1 - α)) *
        Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) := by
    have hfirst_prod := prod_one_sub_rpow_le_exp hα_pos hα_hi ha hα_step hn₀ le_rfl hn₀n
    have hfirst_exp :
        Real.exp (a * ((n₀ : ℝ) ^ (1 - α) - (n + 1 : ℝ) ^ (1 - α)) / (1 - α)) ≤
          Real.exp (a * (n₀ : ℝ) ^ (1 - α) / (1 - α)) *
            Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
      have hat_le : a * t ≤ a := by simpa using mul_le_mul_of_nonneg_left ht_lt_one.le ha.le
      have hdiv :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hat_le hn1_pos.le) h1α_pos.le
      ring_nf at hdiv ⊢; linarith
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfirst_prod.trans hfirst_exp) (hs_nn n₀)
  let m : ℕ := (n - 1) / 2
  have hn₀_m1 : n₀ ≤ m + 1 := by omega
  have hm1_n : m + 1 ≤ n := by omega
  have hIcc_split : Finset.Icc n₀ n = Finset.Icc n₀ m ∪ Finset.Icc (m + 1) n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hIcc_disj : Disjoint (Finset.Icc n₀ m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_Icc.1 hx1).2; have := (Finset.mem_Icc.1 hx2).1; omega
  have hfac_nn : ∀ i ≥ n₀, 0 ≤ 1 - a / (i : ℝ) ^ α := fun i hi ↦ sub_nonneg.2 (hα_step i hi).le
  have hfac_le1 : ∀ i ≥ n₀, 1 - a / (i : ℝ) ^ α ≤ 1 := fun i _ ↦
    sub_le_self 1 (div_nonneg ha.le (Real.rpow_nonneg (Nat.cast_nonneg i) α))
  have hhalf1 :
      ∑ k ∈ Finset.Icc n₀ m, (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) *
        (b / (k : ℝ) ^ β) ≤
      b * phiPower (1 - β) (n : ℝ) * Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) := by
    by_cases hmn₀ : m < n₀
    · rw [Finset.Icc_eq_empty_of_lt hmn₀, Finset.sum_empty]
      have hphi_nn : 0 ≤ phiPower (1 - β) (n : ℝ) := by
        rw [← phiPower_one_right (1 - β)]
        exact monotoneOn_phiPower (1 - β) (by norm_num) (Nat.cast_pos.2 (by omega))
          (Nat.one_le_cast.2 (by omega))
      exact mul_nonneg (mul_nonneg hb.le hphi_nn) (Real.exp_nonneg _)
    · push Not at hmn₀
      have hprod_m : ∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α) ≤
          Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) := by
        have hp := prod_one_sub_rpow_le_exp hα_pos hα_hi ha hα_step (by omega) hn₀_m1 hm1_n
        have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) / 2 := by
          have hcast : (2 * (m + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * (m + 1) ≤ n + 1 by omega)
          push_cast at hcast ⊢; linarith
        have hpow_le : ((m + 1 : ℕ) : ℝ) ^ (1 - α) ≤
            (2 : ℝ) ^ (α - 1) * (n + 1 : ℝ) ^ (1 - α) := by
          have h1 := Real.rpow_le_rpow (by positivity) hm1_le h1α_pos.le
          have h2 :
              ((n + 1 : ℝ) / 2) ^ (1 - α) = (2 : ℝ) ^ (α - 1) * (n + 1 : ℝ) ^ (1 - α) := by
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_sub]; ring
          linarith
        have ht_eq : -t * (n + 1 : ℝ) ^ (1 - α) =
            (2 : ℝ) ^ (α - 1) * (n + 1 : ℝ) ^ (1 - α) - (n + 1 : ℝ) ^ (1 - α) := by
          dsimp only [t]; ring
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (show ((m + 1 : ℕ) : ℝ) ^ (1 - α) - (n + 1 : ℝ) ^ (1 - α) ≤
            -t * (n + 1 : ℝ) ^ (1 - α) by linarith) ha.le) h1α_pos.le
        refine hp.trans (Real.exp_le_exp.2 ?_); ring_nf at hdiv ⊢; linarith
      have hsum_m : ∑ k ∈ Finset.Icc n₀ m, b / (k : ℝ) ^ β ≤ b * phiPower (1 - β) (n : ℝ) := by
        have hsub_sum : ∑ k ∈ Finset.Icc n₀ m, (k : ℝ) ^ (-β) ≤
            ∑ k ∈ Finset.Icc n₀ n, (k : ℝ) ^ (-β) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            (fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
        have hint := sum_rpow_le_phiPower (by linarith : 0 ≤ β) hn₀ hn₀n
        rw [show ∑ k ∈ Finset.Icc n₀ m, b / (k : ℝ) ^ β =
            b * ∑ k ∈ Finset.Icc n₀ m, (k : ℝ) ^ (-β) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg k)]]
        exact mul_le_mul_of_nonneg_left (hsub_sum.trans hint) hb.le
      calc ∑ k ∈ Finset.Icc n₀ m,
            (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) * (b / (k : ℝ) ^ β)
          ≤ ∑ k ∈ Finset.Icc n₀ m,
              (∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α)) * (b / (k : ℝ) ^ β) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkm : k ≤ m := (Finset.mem_Icc.1 hk).2
            have hsplit_p : Finset.Icc (k + 1) n = Finset.Icc (k + 1) m ∪ Finset.Icc (m + 1) n := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj_p : Disjoint (Finset.Icc (k + 1) m) (Finset.Icc (m + 1) n) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have := (Finset.mem_Icc.1 hx1).2; have := (Finset.mem_Icc.1 hx2).1; omega
            have hple1 : ∏ i ∈ Finset.Icc (k + 1) m, (1 - a / (i : ℝ) ^ α) ≤ 1 :=
              Finset.prod_le_one₀
                (fun i hi ↦ hfac_nn i
                  (by have := (Finset.mem_Icc.1 hk).1; have := (Finset.mem_Icc.1 hi).1; omega))
                (fun i hi ↦ hfac_le1 i
                  (by have := (Finset.mem_Icc.1 hk).1; have := (Finset.mem_Icc.1 hi).1; omega))
            have hp2_nn : 0 ≤ ∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α) :=
              Finset.prod_nonneg fun i hi ↦ hfac_nn i (by have := (Finset.mem_Icc.1 hi).1; omega)
            have hple : ∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α) ≤
                ∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α) := by
              rw [hsplit_p, Finset.prod_union hdisj_p]; nlinarith
            exact mul_le_mul_of_nonneg_right hple
              (div_nonneg hb.le (Real.rpow_nonneg (Nat.cast_nonneg k) β))
        _ = (∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α)) *
              ∑ k ∈ Finset.Icc n₀ m, b / (k : ℝ) ^ β := (Finset.mul_sum _ _ _).symm
        _ ≤ Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) *
              (b * phiPower (1 - β) (n : ℝ)) :=
            mul_le_mul hprod_m hsum_m
              (Finset.sum_nonneg fun k _ ↦
                div_nonneg hb.le (Real.rpow_nonneg (Nat.cast_nonneg k) β))
              (Real.exp_nonneg _)
        _ = b * phiPower (1 - β) (n : ℝ) *
              Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)) := by ring
  have hhalf2 :
      ∑ k ∈ Finset.Icc (m + 1) n, (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) *
        (b / (k : ℝ) ^ β) ≤
      b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α)) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hcoeff_nn : 0 ≤ b / (a * (m : ℝ) ^ (β - α)) := by positivity
    have hterm2 : ∀ k ∈ Finset.Icc (m + 1) n,
        (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) * (b / (k : ℝ) ^ β) ≤
          (b / (a * (m : ℝ) ^ (β - α))) *
            (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α) -
              ∏ i ∈ Finset.Icc k n, (1 - a / (i : ℝ) ^ α)) := by
      intro k hk; obtain ⟨hmk1, hkn⟩ := Finset.mem_Icc.1 hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      have hIcc_k : Finset.Icc k n = insert k (Finset.Icc (k + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htel_k : ∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α) -
          ∏ i ∈ Finset.Icc k n, (1 - a / (i : ℝ) ^ α) =
          (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) * (a / (k : ℝ) ^ α) := by
        rw [hIcc_k, Finset.prod_insert (by simp)]; ring
      have hβ_split : b / (k : ℝ) ^ β = (b / (a * (k : ℝ) ^ (β - α))) * (a / (k : ℝ) ^ α) := by
        have hk_pow : (k : ℝ) ^ (β - α) * (k : ℝ) ^ α = (k : ℝ) ^ β := by
          rw [← Real.rpow_add hk_pos, sub_add_cancel]
        rw [div_mul_div_comm, mul_comm b a, mul_assoc a ((k : ℝ) ^ (β - α)), hk_pow,
          mul_div_mul_left _ _ ha.ne']
      have hratio_le : b / (a * (k : ℝ) ^ (β - α)) ≤ b / (a * (m : ℝ) ^ (β - α)) :=
        div_le_div_of_nonneg_left hb.le (mul_pos ha (Real.rpow_pos_of_pos hm_pos _))
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hm_pos.le (Nat.cast_le.2 (by omega)) hβα_pos.le) ha.le)
      have hprod_nn : 0 ≤ (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) *
          (a / (k : ℝ) ^ α) :=
        mul_nonneg (Finset.prod_nonneg fun i hi ↦
            hfac_nn i (by have := (Finset.mem_Icc.1 hi).1; omega))
          (div_nonneg ha.le (Real.rpow_nonneg hk_pos.le α))
      rw [htel_k, hβ_split, mul_left_comm]
      exact mul_le_mul_of_nonneg_right hratio_le hprod_nn
    have hsum_tel : ∑ k ∈ Finset.Icc (m + 1) n,
        (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α) -
          ∏ i ∈ Finset.Icc k n, (1 - a / (i : ℝ) ^ α)) ≤ 1 := by
      have hrec_tel : ∀ r : ℕ, m + 1 ≤ r → r ≤ n →
          ∑ k ∈ Finset.Icc (m + 1) r,
            (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α) -
              ∏ i ∈ Finset.Icc k n, (1 - a / (i : ℝ) ^ α)) =
          ∏ i ∈ Finset.Icc (r + 1) n, (1 - a / (i : ℝ) ^ α) -
            ∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α) := by
        intro r hmr hrn
        induction r, hmr using Nat.le_induction with
        | base => simp [Finset.Icc_self]
        | succ s hms ih =>
          have hIcc_s : Finset.Icc (m + 1) (s + 1) = insert (s + 1) (Finset.Icc (m + 1) s) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc_s, Finset.sum_insert (by simp), ih (by omega)]; ring
      rw [hrec_tel n hm1_n le_rfl, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self n),
        Finset.prod_empty]
      have hp_nn : 0 ≤ ∏ i ∈ Finset.Icc (m + 1) n, (1 - a / (i : ℝ) ^ α) :=
        Finset.prod_nonneg fun i hi ↦ hfac_nn i (by have := (Finset.mem_Icc.1 hi).1; omega)
      linarith
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn_ge4
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hm_ge_half : ((n : ℝ) - 2) / 2 ≤ (m : ℝ) := by
      have hcast : (n : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
      push_cast at hcast; linarith
    have hm_pow : ((n : ℝ) - 2) ^ (β - α) / (2 : ℝ) ^ (β - α) ≤ (m : ℝ) ^ (β - α) := by
      rw [← Real.div_rpow hn2_pos.le (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hm_ge_half hβα_pos.le
    calc ∑ k ∈ Finset.Icc (m + 1) n,
          (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α)) * (b / (k : ℝ) ^ β)
        ≤ (b / (a * (m : ℝ) ^ (β - α))) *
            ∑ k ∈ Finset.Icc (m + 1) n,
              (∏ i ∈ Finset.Icc (k + 1) n, (1 - a / (i : ℝ) ^ α) -
                ∏ i ∈ Finset.Icc k n, (1 - a / (i : ℝ) ^ α)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm2
      _ ≤ b / (a * (m : ℝ) ^ (β - α)) := by
          simpa using mul_le_mul_of_nonneg_left hsum_tel hcoeff_nn
      _ ≤ b / (a * (((n : ℝ) - 2) ^ (β - α) / (2 : ℝ) ^ (β - α))) :=
          div_le_div_of_nonneg_left hb.le
            (mul_pos ha (div_pos (Real.rpow_pos_of_pos hn2_pos _) (by positivity)))
            (mul_le_mul_of_nonneg_left hm_pow ha.le)
      _ = b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α)) := by
          rw [mul_div_assoc', div_div_eq_mul_div]
  nth_rw 2 [hIcc_split] at hunroll
  rw [Finset.sum_union hIcc_disj] at hunroll
  rw [add_mul, add_comm (b * phiPower (1 - β) (n : ℝ) * _)]; linarith

end RecurrenceBounds

section AsymptoticRates

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_sub_sq_ge_half_sub {E : Type*} [SeminormedAddCommGroup E]
    {eps : ℝ} {x w y p : E} (hxw : ‖x - w‖ ≤ eps) :
    ‖x - p‖ ^ 2 / 2 - 2 * eps ^ 2 - 2 * ‖w - y‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
  have hxp : ‖x - p‖ ^ 2 ≤ 2 * (‖x - y‖ ^ 2 + ‖y - p‖ ^ 2) := by
    simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul (x - y) (y - p)
  have hxy : ‖x - y‖ ^ 2 ≤ 2 * (‖x - w‖ ^ 2 + ‖w - y‖ ^ 2) := by
    simpa [sub_add_sub_cancel] using norm_add_sq_le_two_mul (x - w) (w - y)
  have hxw2 : ‖x - w‖ ^ 2 ≤ eps ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxw 2
  linarith

private lemma memLp_lipschitz_comp' {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {B : H → H} {L : ℝ≥0} (hB_lip : LipschitzWith L B)
    {f : Ω → H} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ B (f ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ B (f ω)) P :=
    hB_lip.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hdiff : MemLp (fun ω ↦ B (f ω) - B 0) 2 P := by
    refine hf.norm.of_le_mul (c := (L : ℝ)) (hmeas.sub aestronglyMeasurable_const) ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs, abs_of_nonneg L.coe_nonneg] using hB_lip.norm_sub_le (f ω) 0
  convert hdiff.add (memLp_const (B 0)) using 1; ext ω; simp

private lemma integrable_norm_sq_of_memLp' {H : Type*} [NormedAddCommGroup H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine (hf.norm.integrable_mul hf.norm).mono' hmeas ?_
  filter_upwards with ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, Pi.mul_apply]

private lemma expected_norm_sq_step_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    {μ : ℝ} (hμ : 0 < μ)
    (hstrong : MonotoneOperator.IsSetStronglyMonotone μ A ∨
      MonotoneOperator.IsSetStronglyMonotone μ (MonotoneOperator.ofFun B))
    {c : ℝ}
    (hvar : ∀ n, ∀ᵐ ω ∂P,
      P[fun ω' ↦ 2 * ‖alg.r n ω' - B (alg.w n ω')‖ ^ 2 +
        ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤ c)
    {p : H}
    (hp : p ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)))
    (n : ℕ) :
    ∫ ω, ‖alg.x (n + 1) ω - p‖ ^ 2 ∂P ≤
      (1 + alg.eps n - alg.lam n * μ / 2) * (∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P) -
        (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) *
          (∫ ω, ‖alg.w n ω - alg.y n ω‖ ^ 2 ∂P) +
        (alg.lam n) ^ 2 * (c * P.real Set.univ) +
        (2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n) *
          P.real Set.univ := by
  have hmod_or : VariationalAnalysis.IsMonotoneWithModulus
        (fun t ↦ ENNReal.ofReal (μ * t ^ 2)) A ∨
      VariationalAnalysis.IsMonotoneWithModulus
        (fun t ↦ ENNReal.ofReal (μ * t ^ 2)) (MonotoneOperator.ofFun B) :=
    hstrong.imp (VariationalAnalysis.isMonotoneWithModulus_quad_iff hμ.le).2
      (VariationalAnalysis.isMonotoneWithModulus_quad_iff hμ.le).2
  have hmod := opAdd_modulus_of_left_or_right hAssump.A_maxMono.isSetMonotone
    hAssump.B_mono hmod_or
  have hbase := condExp_norm_sq_le_of_modulus hAssump alg hmod n hp
  have hx_int : Integrable (fun ω ↦ ‖alg.x n ω - p‖ ^ 2) P :=
    integrable_norm_sq_of_memLp' ((alg.x_memLp n).sub (memLp_const p))
  have hwy_int : Integrable (fun ω ↦ ‖alg.w n ω - alg.y n ω‖ ^ 2) P :=
    integrable_norm_sq_of_memLp' ((alg.w_memLp n).sub (alg.y_memLp n))
  have hr_int : Integrable (fun ω ↦ ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) P :=
    integrable_norm_sq_of_memLp'
      ((alg.r_memLp n).sub (memLp_lipschitz_comp' hAssump.B_lip (alg.w_memLp n)))
  have hs_int : Integrable (fun ω ↦ ‖alg.s n ω - B (alg.y n ω)‖ ^ 2) P :=
    integrable_norm_sq_of_memLp'
      ((alg.s_memLp n).sub (memLp_lipschitz_comp' hAssump.B_lip (alg.y_memLp n)))
  have hvar_split : P[fun ω' ↦ 2 * ‖alg.r n ω' - B (alg.w n ω')‖ ^ 2 +
      ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] =ᵐ[P]
      fun ω ↦ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
        P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω := by
    have hr2_meas : StronglyMeasurable[ℱ n] (fun ω ↦ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) :=
      stronglyMeasurable_const.mul (((alg.r_adapted n).sub
        (hAssump.B_lip.continuous.comp_stronglyMeasurable (alg.w_adapted n))).norm.pow 2)
    have hadd := condExp_add (hr_int.const_mul 2) hs_int (ℱ n)
    have hself := condExp_of_stronglyMeasurable (ℱ.le n) hr2_meas (hr_int.const_mul 2)
    filter_upwards [hadd] with ω hω
    rw [Pi.add_def, hself] at hω; exact hω
  have hae_step : P[fun ω' ↦ ‖alg.x (n + 1) ω' - p‖ ^ 2 | ℱ n] ≤ᵐ[P] fun ω ↦
      (1 + alg.eps n - alg.lam n * μ / 2) * ‖alg.x n ω - p‖ ^ 2 -
        (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) *
          ‖alg.w n ω - alg.y n ω‖ ^ 2 +
        (alg.lam n) ^ 2 * c +
        (2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n) := by
    filter_upwards [hbase, hvar n, hvar_split] with ω hω hv hvs
    have hyoung : 2 * ⟪B (alg.y n ω) - B (alg.w n ω), B (alg.w n ω) - alg.r n ω⟫_ℝ ≤
        (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 + ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 := by
      have hcs := real_inner_le_norm (B (alg.y n ω) - B (alg.w n ω)) (B (alg.w n ω) - alg.r n ω)
      have hsq : 2 * (‖B (alg.y n ω) - B (alg.w n ω)‖ * ‖B (alg.w n ω) - alg.r n ω‖) ≤
          ‖B (alg.y n ω) - B (alg.w n ω)‖ ^ 2 + ‖B (alg.w n ω) - alg.r n ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖B (alg.y n ω) - B (alg.w n ω)‖ - ‖B (alg.w n ω) - alg.r n ω‖)]
      have hlip : ‖B (alg.y n ω) - B (alg.w n ω)‖ ^ 2 ≤
          (L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 := by
        rw [norm_sub_rev (alg.w n ω) (alg.y n ω)]
        have hl := hAssump.B_lip.norm_sub_le (alg.y n ω) (alg.w n ω)
        nlinarith [norm_nonneg (B (alg.y n ω) - B (alg.w n ω)),
          norm_nonneg (alg.y n ω - alg.w n ω), L.coe_nonneg]
      rw [norm_sub_rev (B (alg.w n ω)) (alg.r n ω)] at hcs hsq; linarith
    have hxw_bd : ‖alg.x n ω - alg.w n ω‖ ≤ alg.eps n := by
      rw [alg.w_eq n ω, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inertialParam_nonneg alg.θ_nonneg (alg.eps_nonneg n) _ _)]
      exact inertialParam_mul_norm_le (alg.eps_nonneg n) _ _
    have hy_lo := norm_sub_sq_ge_half_sub hxw_bd (y := alg.y n ω) (p := p)
    have hlam2_nn : 0 ≤ (alg.lam n) ^ 2 := sq_nonneg _
    have hlamμ_pos : 0 < alg.lam n * μ := mul_pos (alg.lam_pos n) hμ
    have hv' : 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
        P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤ c := by rwa [← hvs]
    have h1 := mul_le_mul_of_nonneg_left hyoung hlam2_nn
    have h2 := mul_le_mul_of_nonneg_left hy_lo hlamμ_pos.le
    have hy2_ge : alg.lam n * μ * ‖alg.y n ω - p‖ ^ 2 ≤
        2 * alg.lam n * μ * ‖alg.y n ω - p‖ ^ 2 := by
      nlinarith [hlamμ_pos, sq_nonneg ‖alg.y n ω - p‖]
    have h3 := mul_le_mul_of_nonneg_left hv' hlam2_nn
    have h1' : 2 * (alg.lam n) ^ 2 * ⟪B (alg.y n ω) - B (alg.w n ω),
        B (alg.w n ω) - alg.r n ω⟫_ℝ ≤
        (alg.lam n) ^ 2 * ((L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
          ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) := by linarith
    rw [ENNReal.toReal_ofReal (mul_nonneg hμ.le (sq_nonneg _)),
      ← mul_assoc (2 * alg.lam n) μ] at hω
    calc P[fun ω' ↦ ‖alg.x (n + 1) ω' - p‖ ^ 2 | ℱ n] ω
        ≤ (1 + alg.eps n) * ‖alg.x n ω - p‖ ^ 2 -
            (1 - (alg.lam n) ^ 2 * (L : ℝ) ^ 2) * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
            (alg.lam n) ^ 2 * P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω +
            (alg.lam n) ^ 2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
            (alg.lam n) ^ 2 * ((L : ℝ) ^ 2 * ‖alg.w n ω - alg.y n ω‖ ^ 2 +
              ‖alg.r n ω - B (alg.w n ω)‖ ^ 2) -
            (alg.lam n * μ) * (‖alg.x n ω - p‖ ^ 2 / 2 - 2 * (alg.eps n) ^ 2 -
              2 * ‖alg.w n ω - alg.y n ω‖ ^ 2) + ((alg.eps n) ^ 2 + alg.eps n) := by linarith
      _ = (1 + alg.eps n - alg.lam n * μ / 2) * ‖alg.x n ω - p‖ ^ 2 -
            (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) *
              ‖alg.w n ω - alg.y n ω‖ ^ 2 +
            (alg.lam n) ^ 2 * (2 * ‖alg.r n ω - B (alg.w n ω)‖ ^ 2 +
              P[fun ω' ↦ ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω) +
            (2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n) := by ring
      _ ≤ (1 + alg.eps n - alg.lam n * μ / 2) * ‖alg.x n ω - p‖ ^ 2 -
            (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) *
              ‖alg.w n ω - alg.y n ω‖ ^ 2 +
            (alg.lam n) ^ 2 * c +
            (2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n) := by linarith
  let f₁ : Ω → ℝ := fun ω ↦ (1 + alg.eps n - alg.lam n * μ / 2) * ‖alg.x n ω - p‖ ^ 2
  let f₂ : Ω → ℝ := fun ω ↦
    (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) * ‖alg.w n ω - alg.y n ω‖ ^ 2
  let c_term : ℝ := (alg.lam n) ^ 2 * c +
    (2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n)
  let f₃ : Ω → ℝ := fun _ ↦ c_term
  have hf₁ : Integrable f₁ P := hx_int.const_mul _
  have hf₂ : Integrable f₂ P := hwy_int.const_mul _
  have hf₃ : Integrable f₃ P := integrable_const c_term
  have hmono := integral_mono_ae
    (integrable_condExp (μ := P) (m := ℱ n) (f := fun ω' ↦ ‖alg.x (n + 1) ω' - p‖ ^ 2))
    ((hf₁.sub hf₂).add hf₃)
    (hae_step.mono fun _ hω ↦ by simp only [Pi.add_apply, Pi.sub_apply, f₁, f₂, f₃]; linarith)
  have hint_eq : ∫ ω, (f₁ - f₂ + f₃) ω ∂P =
      (1 + alg.eps n - alg.lam n * μ / 2) * (∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P) -
        (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) *
          (∫ ω, ‖alg.w n ω - alg.y n ω‖ ^ 2 ∂P) + c_term * P.real Set.univ := by
    rw [integral_add' (hf₁.sub hf₂) hf₃, integral_sub' hf₁ hf₂]
    dsimp only [f₁, f₂, f₃]
    rw [integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
      mul_comm (P.real Set.univ) c_term]
  rw [integral_condExp (ℱ.le n), hint_eq] at hmono; linarith

private lemma exp_neg_mul_rpow_isBigO {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) (δ : ℝ) :
    (fun n : ℕ ↦ Real.exp (-C * (n + 1 : ℝ) ^ γ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ δ) := by
  rw [Asymptotics.isBigO_iff]
  by_cases hδ : 0 ≤ δ
  · refine ⟨1, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (Nat.one_le_cast.2 hn) hδ
    have hexp_le : Real.exp (-C * (n + 1 : ℝ) ^ γ) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hC.le) (Real.rpow_nonneg (by positivity) γ))
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity)]; linarith
  · push Not at hδ
    let k : ℕ := Nat.ceil ((-δ) / γ) + 1
    have hkγ : -δ ≤ (k : ℝ) * γ := by
      have h1 : -δ ≤ (Nat.ceil ((-δ) / γ) : ℝ) * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
      have h2 : (Nat.ceil ((-δ) / γ) : ℝ) ≤ (k : ℝ) := by dsimp only [k]; push_cast; linarith
      nlinarith
    refine ⟨(k.factorial : ℝ) / C ^ k, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    let x : ℝ := C * (n + 1 : ℝ) ^ γ
    have hx_pos : 0 < x := mul_pos hC (Real.rpow_pos_of_pos (by positivity) γ)
    have hexp_ge : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
      (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx_pos.le i) (Nat.cast_nonneg _))
        (Finset.mem_range.2 (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg hx_pos.le (k + 1))
    have hexp_neg : Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
      rw [Real.exp_neg]
      have h1 := (div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos k))).1 hexp_ge
      rw [le_div_iff₀ (pow_pos hx_pos k), inv_mul_eq_div, div_le_iff₀ (Real.exp_pos x)]; linarith
    have hpow_ge : (n : ℝ) ^ (-δ) ≤ ((n + 1 : ℝ) ^ γ) ^ k := by
      rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ γ) k, ← Real.rpow_mul (by positivity)]
      exact (Real.rpow_le_rpow_of_exponent_le hn1_ge (by linarith)).trans
        (Real.rpow_le_rpow hn_pos.le (by linarith) (by positivity))
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hmain : Real.exp (-x) ≤ ((k.factorial : ℝ) / C ^ k) * (n : ℝ) ^ δ := by
      calc Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := hexp_neg
        _ ≤ (k.factorial : ℝ) / (C ^ k * (n : ℝ) ^ (-δ)) := by
              rw [show x ^ k = C ^ k * ((n + 1 : ℝ) ^ γ) ^ k from mul_pow _ _ _]
              exact div_le_div_of_nonneg_left (by positivity)
                (mul_pos (pow_pos hC k) (Real.rpow_pos_of_pos hn_pos _))
                (mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hC.le k))
        _ = ((k.factorial : ℝ) / C ^ k) * (n : ℝ) ^ δ := by
              rw [Real.rpow_neg hn_pos.le]
              field_simp [(pow_pos hC k).ne', (Real.rpow_pos_of_pos hn_pos δ).ne']
    simpa only [x, neg_mul] using hmain

private lemma isBigO_of_shift_one {s g : ℕ → ℝ} (hs_nn : ∀ n, 0 ≤ s n)
    (hg_pos : ∀ᶠ n in atTop, 0 < g n) {M : ℝ}
    (hg_shift : ∀ᶠ n in atTop, g (n - 1) ≤ M * g n)
    (hshift : (fun n ↦ s (n + 1)) =O[atTop] g) :
    s =O[atTop] g := by
  rw [Asymptotics.isBigO_iff] at hshift ⊢
  obtain ⟨C, hC⟩ := hshift
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hC
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hg_pos
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hg_shift
  refine ⟨max C 0 * M, eventually_atTop.2 ⟨max (max N₁ N₂) N₃ + 1, fun n hn ↦ ?_⟩⟩
  have h1 := hN₁ (n - 1) (by omega)
  have hgn1_nn : 0 ≤ g (n - 1) := (hN₂ (n - 1) (by omega)).le
  rw [show (n - 1) + 1 = n by omega, Real.norm_of_nonneg (hs_nn n),
    Real.norm_of_nonneg hgn1_nn] at h1
  rw [Real.norm_of_nonneg (hs_nn n), Real.norm_of_nonneg (hN₂ n (by omega)).le]
  calc s n ≤ C * g (n - 1) := h1
    _ ≤ max C 0 * g (n - 1) := mul_le_mul_of_nonneg_right (le_max_left C 0) hgn1_nn
    _ ≤ max C 0 * (M * g n) := mul_le_mul_of_nonneg_left (hN₃ n (by omega)) (le_max_right C 0)
    _ = max C 0 * M * g n := by ring

private lemma nat_sub_one_rpow_le {c : ℝ} (hc : c ≤ 0) :
    ∀ᶠ n : ℕ in atTop, ((n - 1 : ℕ) : ℝ) ^ c ≤ (2 : ℝ) ^ (-c) * (n : ℝ) ^ c := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have hcast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
    linarith
  calc ((n - 1 : ℕ) : ℝ) ^ c ≤ ((n : ℝ) / 2) ^ c :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hn1_ge hc
    _ = (2 : ℝ) ^ (-c) * (n : ℝ) ^ c := by
        rw [Real.div_rpow hn_pos.le (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring

private lemma nat_init_div_succ_rpow_le {a : ℝ} (ha : 0 ≤ a) {n₀ n : ℕ} (hn : 1 ≤ n)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    s₀ * ((n₀ : ℝ) / (n + 1 : ℝ)) ^ a ≤ (s₀ * (n₀ : ℝ) ^ a) * (n : ℝ) ^ (-a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg hn_pos.le, div_eq_mul_inv]
  have hdiv : (n₀ : ℝ) ^ a * ((n + 1 : ℝ) ^ a)⁻¹ ≤ (n₀ : ℝ) ^ a * ((n : ℝ) ^ a)⁻¹ :=
    mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hn_pos a)
      (Real.rpow_le_rpow hn_pos.le (by linarith) ha)) (by positivity)
  calc s₀ * ((n₀ : ℝ) ^ a * ((n + 1 : ℝ) ^ a)⁻¹)
      ≤ s₀ * ((n₀ : ℝ) ^ a * ((n : ℝ) ^ a)⁻¹) := mul_le_mul_of_nonneg_left hdiv hs₀
    _ = (s₀ * (n₀ : ℝ) ^ a) * ((n : ℝ) ^ a)⁻¹ := by ring

private lemma rate_of_recurrence_alpha_lt_one {s : ℕ → ℝ} {α a b β : ℝ} {n₀ : ℕ}
    (hα_lo : 1 / 2 < α) (hα_lt1 : α < 1) (hβ_gt_one : 1 < β) (ha : 0 < a) (haβ : a ≤ β)
    (hb_pos : 0 < b) (hn₀_gt1 : 1 < n₀) (hα_step_n₀ : ∀ n ≥ n₀, a / (n : ℝ) ^ α < 1)
    (hs_nn : ∀ n, 0 ≤ s n)
    (hrec_n₀ : ∀ n ≥ n₀, s (n + 1) ≤ (1 - a / (n : ℝ) ^ α) * s n + b / (n : ℝ) ^ β) :
    s =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α - β)) := by
  let t : ℝ := 1 - (2 : ℝ) ^ (α - 1)
  have ht_pos : 0 < t := by
    dsimp only [t]
    linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_neg.2 hα_lt1)]
  have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt1
  have hβα_pos : 0 < β - α := by linarith
  let M₁ : ℝ := b / (β - 1) + s n₀ * Real.exp (a * (n₀ : ℝ) ^ (1 - α) / (1 - α))
  have hM₁_pos : 0 < M₁ := add_pos_of_pos_of_nonneg (div_pos hb_pos (sub_pos.2 hβ_gt_one))
    (mul_nonneg (hs_nn n₀) (Real.exp_nonneg _))
  have hexp_O : (fun n : ℕ ↦
      M₁ * Real.exp (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α - β)) := by
    have h1 := exp_neg_mul_rpow_isBigO (C := a * t / (1 - α)) (γ := 1 - α)
      (div_pos (mul_pos ha ht_pos) h1α_pos) h1α_pos (α - β)
    convert h1.const_mul_left M₁ using 2 with n; ring_nf
  let M₂ : ℝ := b * (2 : ℝ) ^ (2 * (β - α)) / a
  have hsec_O : (fun n : ℕ ↦
      b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α))) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (α - β)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨|M₂| + 1, eventually_atTop.2 ⟨4, fun n hn ↦ ?_⟩⟩
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    have hpow_ge : (n : ℝ) ^ (β - α) / (2 : ℝ) ^ (β - α) ≤ ((n : ℝ) - 2) ^ (β - α) := by
      rw [← Real.div_rpow hn_pos.le (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβα_pos.le
    have hterm_le : b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α)) ≤
        M₂ * (n : ℝ) ^ (α - β) := by
      calc b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α))
          ≤ b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) ^ (β - α) / (2 : ℝ) ^ (β - α))) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos ha (div_pos (Real.rpow_pos_of_pos hn_pos _) (by positivity)))
              (mul_le_mul_of_nonneg_left hpow_ge ha.le)
        _ = M₂ * (n : ℝ) ^ (α - β) := by
            dsimp only [M₂]
            have h2eq : (2 : ℝ) ^ (2 * (β - α)) = (2 : ℝ) ^ (β - α) * (2 : ℝ) ^ (β - α) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf
            have hneq : ((n : ℝ) ^ (β - α))⁻¹ = (n : ℝ) ^ (α - β) := by
              rw [← Real.rpow_neg hn_pos.le]; ring_nf
            rw [h2eq, ← hneq]; field_simp [ha.ne',
              (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (β - α)).ne',
              (Real.rpow_pos_of_pos hn_pos (β - α)).ne']
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hterm_le.trans (mul_le_mul_of_nonneg_right
      (le_trans (le_abs_self M₂) (by linarith)) (by positivity))
  have hshift_O : (fun n ↦ s (n + 1)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α - β)) := by
    refine IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) (hexp_O.add hsec_O)
    refine eventually_atTop.2 ⟨max (2 * n₀) 4, fun n hn ↦ ?_⟩
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_of_max_le_right hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlem := nonasymptotic_recurrence_bound_alpha_lt_one hα_lo hα_lt1 hβ_gt_one ha haβ
      hb_pos hn₀_gt1 hα_step_n₀ hs_nn hrec_n₀ (le_of_max_le_left hn)
    dsimp only at hlem
    have hphi_le : phiPower (1 - β) (n : ℝ) ≤ 1 / (β - 1) := by
      rw [phiPower_of_ne_zero (by linarith : 1 - β ≠ 0),
        show ((n : ℝ) ^ (1 - β) - 1) / (1 - β) = (1 - (n : ℝ) ^ (1 - β)) / (β - 1) by
          rw [show 1 - β = -(β - 1) by ring, div_neg]; ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hn_pos.le (1 - β)])
        (by linarith : 0 ≤ β - 1)
    have hpref_le : b * phiPower (1 - β) (n : ℝ) +
        s n₀ * Real.exp (a * (n₀ : ℝ) ^ (1 - α) / (1 - α)) ≤ M₁ := by
      have := mul_le_mul_of_nonneg_left hphi_le hb_pos.le
      rw [mul_one_div] at this; dsimp only [M₁]; linarith
    have hprod_le := mul_le_mul_of_nonneg_right hpref_le
      (Real.exp_nonneg (-a * t * (n + 1 : ℝ) ^ (1 - α) / (1 - α)))
    have hsec_nn : 0 ≤ b * (2 : ℝ) ^ (β - α) / (a * ((n : ℝ) - 2) ^ (β - α)) :=
      div_nonneg (by positivity) (mul_nonneg ha.le (Real.rpow_nonneg (by linarith) _))
    rw [Real.norm_of_nonneg (hs_nn (n + 1)), one_mul,
      Real.norm_of_nonneg (add_nonneg (mul_nonneg hM₁_pos.le (Real.exp_nonneg _)) hsec_nn)]
    simp only [t] at hprod_le ⊢; linarith
  refine isBigO_of_shift_one hs_nn ?_ ?_ hshift_O (M := (2 : ℝ) ^ (β - α))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  · simpa [neg_sub] using nat_sub_one_rpow_le (c := α - β) (by linarith)

private lemma rate_of_recurrence_alpha_one_ne {s : ℕ → ℝ} {a b β : ℝ} {n₀ : ℕ}
    (hβ_gt_one : 1 < β) (ha : 0 < a) (haβ : a ≤ β) (hb_pos : 0 < b) (hn₀_gt1 : 1 < n₀)
    (han₀ : a < (n₀ : ℝ)) (hne : a ≠ β - 1) (hs_nn : ∀ n, 0 ≤ s n)
    (hrec_n₀' : ∀ n ≥ n₀, s (n + 1) ≤ (1 - a / (n : ℝ)) * s n + b / (n : ℝ) ^ β) :
    s =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) := by
  let c₀ : ℝ := a + 1 - β
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hne (by dsimp only [c₀] at h0; linarith)
  let K : ℝ := s n₀ * (n₀ : ℝ) ^ a + b * (1 + 1 / (n₀ : ℝ)) ^ a * (1 / |c₀|)
  have hshift_O : (fun n ↦ s (n + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨K, eventually_atTop.2 ⟨2 * n₀, fun n hn ↦ ?_⟩⟩
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlem := nonasymptotic_recurrence_bound_alpha_one hβ_gt_one ha haβ hb_pos
      hn₀_gt1 han₀ hs_nn hrec_n₀' hn
    have hpow_le := Real.rpow_le_rpow hn_pos.le (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) ha.le
    have hfirst_bd := nat_init_div_succ_rpow_le ha.le (n₀ := n₀) hn1 (hs_nn n₀)
    have hphi_bd : (1 / (n + 1 : ℝ) ^ a) * phiPower c₀ (n : ℝ) ≤
        (1 / |c₀|) * ((n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) := by
      rw [phiPower_of_ne_zero hc₀_ne]
      rcases lt_trichotomy c₀ 0 with hc0 | hc0 | hc0
      · have hphi_le : ((n : ℝ) ^ c₀ - 1) / c₀ ≤ 1 / |c₀| := by
          rw [abs_of_neg hc0, show ((n : ℝ) ^ c₀ - 1) / c₀ = (1 - (n : ℝ) ^ c₀) / (-c₀) by
            rw [div_neg]; ring]
          exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg hn_pos.le c₀])
            (neg_nonneg.2 hc0.le)
        calc (1 / (n + 1 : ℝ) ^ a) * (((n : ℝ) ^ c₀ - 1) / c₀)
            ≤ (1 / (n + 1 : ℝ) ^ a) * (1 / |c₀|) :=
              mul_le_mul_of_nonneg_left hphi_le (by positivity)
          _ ≤ (1 / |c₀|) * (n : ℝ) ^ (-a) := by
              rw [Real.rpow_neg hn_pos.le, mul_comm, ← one_div]
              exact mul_le_mul_of_nonneg_left
                (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos a) hpow_le) (by positivity)
          _ ≤ (1 / |c₀|) * ((n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      · exact absurd hc0 hc₀_ne
      · have hphi_le : ((n : ℝ) ^ c₀ - 1) / c₀ ≤ (n : ℝ) ^ c₀ / |c₀| := by
          rw [abs_of_pos hc0]; exact div_le_div_of_nonneg_right (by linarith) hc0.le
        have hprod_le : (1 / (n + 1 : ℝ) ^ a) * ((n : ℝ) ^ c₀ / |c₀|) ≤
            (1 / |c₀|) * (n : ℝ) ^ (1 - β) := by
          have h1 := mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos a) hpow_le)
            (by positivity : 0 ≤ (n : ℝ) ^ c₀ / |c₀|)
          rw [one_div, one_div] at h1
          have hc_eq : (n : ℝ) ^ c₀ * ((n : ℝ) ^ a)⁻¹ = (n : ℝ) ^ (1 - β) := by
            rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; dsimp only [c₀]; ring
          rw [one_div]
          calc ((n + 1 : ℝ) ^ a)⁻¹ * ((n : ℝ) ^ c₀ / |c₀|)
              ≤ ((n : ℝ) ^ a)⁻¹ * ((n : ℝ) ^ c₀ / |c₀|) := h1
            _ = (1 / |c₀|) * ((n : ℝ) ^ c₀ * ((n : ℝ) ^ a)⁻¹) := by ring
            _ = (1 / |c₀|) * (n : ℝ) ^ (1 - β) := by rw [hc_eq]
        calc (1 / (n + 1 : ℝ) ^ a) * (((n : ℝ) ^ c₀ - 1) / c₀)
            ≤ (1 / (n + 1 : ℝ) ^ a) * ((n : ℝ) ^ c₀ / |c₀|) :=
              mul_le_mul_of_nonneg_left hphi_le (by positivity)
          _ ≤ (1 / |c₀|) * (n : ℝ) ^ (1 - β) := hprod_le
          _ ≤ (1 / |c₀|) * ((n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    have hsec_bd : (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * phiPower c₀ (n : ℝ) ≤
        (b * (1 + 1 / (n₀ : ℝ)) ^ a * (1 / |c₀|)) * ((n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) := by
      rw [show (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * phiPower c₀ (n : ℝ) =
        (b * (1 + 1 / (n₀ : ℝ)) ^ a) * ((1 / (n + 1 : ℝ) ^ a) * phiPower c₀ (n : ℝ)) by ring]
      have hmul := mul_le_mul_of_nonneg_left hphi_bd
        (by positivity : 0 ≤ b * (1 + 1 / (n₀ : ℝ)) ^ a)
      linarith [show (b * (1 + 1 / (n₀ : ℝ)) ^ a) *
            ((1 / |c₀|) * ((n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β))) =
          (b * (1 + 1 / (n₀ : ℝ)) ^ a * (1 / |c₀|)) * ((n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β)) by ring]
    rw [Real.norm_of_nonneg (hs_nn (n + 1)),
      Real.norm_of_nonneg (add_nonneg (by positivity) (by positivity))]
    dsimp only [K]
    have ha_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := by positivity
    have hb_nn : (0 : ℝ) ≤ (n : ℝ) ^ (1 - β) := by positivity
    have hfirst_nn : 0 ≤ s n₀ * (n₀ : ℝ) ^ a := mul_nonneg (hs_nn n₀) (by positivity)
    nlinarith
  refine isBigO_of_shift_one hs_nn ?_ ?_ hshift_O (M := max ((2 : ℝ) ^ a) ((2 : ℝ) ^ (β - 1)))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < (n : ℝ) := by positivity
    positivity
  · filter_upwards [nat_sub_one_rpow_le (c := -a) (by linarith),
      nat_sub_one_rpow_le (c := 1 - β) (by linarith), eventually_ge_atTop 1] with n h1 h2 hn
    rw [neg_neg] at h1; rw [show -(1 - β) = β - 1 by ring] at h2
    have : (0 : ℝ) < (n : ℝ) := by positivity
    have ha_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := by positivity
    have hb_nn : (0 : ℝ) ≤ (n : ℝ) ^ (1 - β) := by positivity
    nlinarith [le_max_left ((2 : ℝ) ^ a) ((2 : ℝ) ^ (β - 1)),
      le_max_right ((2 : ℝ) ^ a) ((2 : ℝ) ^ (β - 1))]

private lemma rate_of_recurrence_alpha_one_eq {s : ℕ → ℝ} {a b β : ℝ} {n₀ : ℕ}
    (hβ_gt_one : 1 < β) (ha : 0 < a) (haβ : a ≤ β) (hb_pos : 0 < b) (hn₀_gt1 : 1 < n₀)
    (han₀ : a < (n₀ : ℝ)) (ha_eq : a = β - 1) (hs_nn : ∀ n, 0 ≤ s n)
    (hrec_n₀' : ∀ n ≥ n₀, s (n + 1) ≤ (1 - a / (n : ℝ)) * s n + b / (n : ℝ) ^ β) :
    s =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-a) + Real.log (n : ℝ) / (n : ℝ) ^ a) := by
  let K : ℝ := s n₀ * (n₀ : ℝ) ^ a + b * (1 + 1 / (n₀ : ℝ)) ^ a
  have hshift_O : (fun n ↦ s (n + 1)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-a) + Real.log (n : ℝ) / (n : ℝ) ^ a) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨K, eventually_atTop.2 ⟨2 * n₀, fun n hn ↦ ?_⟩⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlem := nonasymptotic_recurrence_bound_alpha_one hβ_gt_one ha haβ hb_pos
      hn₀_gt1 han₀ hs_nn hrec_n₀' hn
    rw [show a + 1 - β = 0 by linarith, phiPower_zero] at hlem
    have hpow_le := Real.rpow_le_rpow hn_pos.le (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) ha.le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hfirst_bd := nat_init_div_succ_rpow_le ha.le (n₀ := n₀) (show 1 ≤ n by omega) (hs_nn n₀)
    have hsec_bd : (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * Real.log (n : ℝ) ≤
        (b * (1 + 1 / (n₀ : ℝ)) ^ a) * (Real.log (n : ℝ) / (n : ℝ) ^ a) := by
      have hdiv := div_le_div_of_nonneg_left hb_pos.le (Real.rpow_pos_of_pos hn_pos a) hpow_le
      calc (b / (n + 1 : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * Real.log (n : ℝ)
          ≤ (b / (n : ℝ) ^ a) * (1 + 1 / (n₀ : ℝ)) ^ a * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (by positivity)) hlog_nn
        _ = (b * (1 + 1 / (n₀ : ℝ)) ^ a) * (Real.log (n : ℝ) / (n : ℝ) ^ a) := by ring
    rw [Real.norm_of_nonneg (hs_nn (n + 1)),
      Real.norm_of_nonneg (add_nonneg (by positivity) (div_nonneg hlog_nn (by positivity)))]
    dsimp only [K]
    have ha_nn : (0 : ℝ) ≤ (n : ℝ) ^ (-a) := by positivity
    have hlog_div_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ a := div_nonneg hlog_nn (by positivity)
    have h1_nn : 0 ≤ s n₀ * (n₀ : ℝ) ^ a := mul_nonneg (hs_nn n₀) (by positivity)
    have h2_nn : 0 ≤ b * (1 + 1 / (n₀ : ℝ)) ^ a := by positivity
    nlinarith
  refine isBigO_of_shift_one hs_nn ?_ ?_ hshift_O (M := (2 : ℝ) ^ a)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 ≤ Real.log (n : ℝ) / (n : ℝ) ^ a :=
      div_nonneg (Real.log_nonneg (Nat.one_le_cast.2 hn)) (by positivity)
    have : (0 : ℝ) < (n : ℝ) ^ (-a) := by positivity
    linarith
  · filter_upwards [nat_sub_one_rpow_le (c := -a) (by linarith), eventually_ge_atTop 2] with
      n h1 hn
    rw [neg_neg] at h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
      linarith
    have hn1_ge_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      have hcast : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n ≤ 2 * (n - 1) by omega)
      linarith
    have hlog_le := Real.log_le_log hn1_pos (by exact_mod_cast (show n - 1 ≤ n by omega) :
      ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    have hpow_ge : (n : ℝ) ^ a / (2 : ℝ) ^ a ≤ ((n - 1 : ℕ) : ℝ) ^ a := by
      rw [← Real.div_rpow hn_pos.le (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) hn1_ge_half ha.le
    have h2 : Real.log ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ a ≤
        (2 : ℝ) ^ a * (Real.log (n : ℝ) / (n : ℝ) ^ a) := by
      calc Real.log ((n - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ^ a
          ≤ Real.log (n : ℝ) / ((n - 1 : ℕ) : ℝ) ^ a :=
            div_le_div_of_nonneg_right hlog_le (by positivity)
        _ ≤ Real.log (n : ℝ) / ((n : ℝ) ^ a / (2 : ℝ) ^ a) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (Nat.one_le_cast.2 (by omega)))
              (div_pos (Real.rpow_pos_of_pos hn_pos a) (by positivity)) hpow_ge
        _ = (2 : ℝ) ^ a * (Real.log (n : ℝ) / (n : ℝ) ^ a) := by rw [div_div_eq_mul_div]; ring
    linarith

/-- **Mean-squared error convergence rates under strong monotonicity** (Theorem 3.8,
, ): when `A` or `B` is `μ`-strongly monotone, `λ_n = 4a / (μ n^α)`
for `α ∈ (1/2, 1]` and `0 < a ≤ β = min(2α, θ)`, `ε_n = O(n^{-θ})` (`θ > 1`), and conditional
gradient-estimator variances are uniformly bounded a.s., `E[‖x_n - p‖^2]` satisfies the three
asymptotic rate regimes `\eqref{rate}`. -/
theorem mean_sq_error_isBigO
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    {μ : ℝ} (hμ : 0 < μ)
    (hstrong : MonotoneOperator.IsSetStronglyMonotone μ A ∨
      MonotoneOperator.IsSetStronglyMonotone μ (MonotoneOperator.ofFun B))
    {α : ℝ} (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1)
    {a : ℝ} (ha : 0 < a)
    (hlam : ∃ N_step, ∀ n ≥ N_step, alg.lam n = 4 * a / (μ * (n : ℝ) ^ α))
    {c : ℝ} (hc : 0 ≤ c) {θ : ℝ} (hθ : 1 < θ)
    (hvar : ∀ n, ∀ᵐ ω ∂P,
      P[fun ω' ↦ 2 * ‖alg.r n ω' - B (alg.w n ω')‖ ^ 2 +
        ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤ c)
    (heps_O : alg.eps =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-θ)))
    {β : ℝ} (hβ : β = min (2 * α) θ) (haβ : a ≤ β)
    {p : H}
    (hp : p ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    (1 / 2 < α ∧ α < 1 →
      (fun n ↦ ∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α - β))) ∧
    (α = 1 ∧ a ≠ β - 1 →
      (fun n ↦ ∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-a) + (n : ℝ) ^ (1 - β))) ∧
    (α = 1 ∧ a = β - 1 →
      (fun n ↦ ∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-a) + Real.log (n : ℝ) / (n : ℝ) ^ a)) := by
  have hα_pos : 0 < α := by linarith
  have hβ_gt_one : 1 < β := by rw [hβ]; exact lt_min (by linarith) hθ
  have hβ_le_2α : β ≤ 2 * α := hβ ▸ min_le_left _ _
  have hβ_le_θ : β ≤ θ := hβ ▸ min_le_right _ _
  let s : ℕ → ℝ := fun n ↦ ∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P
  have hs_nn : ∀ n, 0 ≤ s n := fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨N_step, hN_step⟩ := hlam
  have hlam_lim : Tendsto alg.lam atTop (𝓝 0) := by
    have hmul_top : Tendsto (fun n : ℕ ↦ μ * (n : ℝ) ^ α) atTop atTop :=
      Tendsto.const_mul_atTop hμ ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)
    have hinv_zero : Tendsto (fun n : ℕ ↦ 4 * a / (μ * (n : ℝ) ^ α)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hmul_top).const_mul (4 * a)
    exact hinv_zero.congr' (eventually_atTop.2 ⟨N_step, fun n hn ↦ (hN_step n hn).symm⟩)
  rw [Asymptotics.isBigO_iff] at heps_O
  obtain ⟨C_eps_raw, hC_eps⟩ := heps_O; obtain ⟨N_eps, hN_eps⟩ := eventually_atTop.1 hC_eps
  let C_eps : ℝ := max C_eps_raw 1
  have hC_eps_pos : 0 < C_eps := by positivity
  have heps_bd : ∀ n ≥ max N_eps 1, alg.eps n ≤ C_eps * (n : ℝ) ^ (-θ) := fun n hn ↦ by
    have h1 := hN_eps n (le_of_max_le_left hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have : 1 ≤ n := le_of_max_le_right hn; positivity
    rw [Real.norm_of_nonneg (alg.eps_nonneg n), Real.norm_of_nonneg (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hev_coeff1 :
      ∀ᶠ n in atTop, 0 ≤ 1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ := by
    have hlim : Tendsto (fun n ↦ 1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ)
        atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds.sub ((hlam_lim.pow 2).const_mul 2 |>.mul_const _)).sub
        ((hlam_lim.const_mul 2).mul_const μ))
    exact ((tendsto_order.1 hlim).1 0 zero_lt_one).mono fun _ h ↦ h.le
  have hev_coeff2 : ∀ᶠ n in atTop, 2 * alg.lam n * μ ≤ 1 / 2 := by
    have hlim : Tendsto (fun n ↦ 2 * alg.lam n * μ) atTop (𝓝 0) := by
      simpa using (hlam_lim.const_mul 2).mul_const μ
    exact ((tendsto_order.1 hlim).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hev_eps_half : ∀ᶠ n in atTop, alg.eps n ≤ 1 / 2 :=
    ((tendsto_order.1 alg.eps_summable.tendsto_atTop_zero).2 (1 / 2) (by norm_num)).mono
      fun _ h ↦ h.le
  have hev_eps_lam : ∀ᶠ n in atTop, alg.eps n ≤ a * (n : ℝ) ^ (-α) := by
    have hlim : Tendsto (fun n : ℕ ↦ C_eps * (n : ℝ) ^ (-(θ - α))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < θ - α)).comp
        tendsto_natCast_atTop_atTop).const_mul C_eps
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 a ha)
    refine eventually_atTop.2 ⟨max N₁ (max N_eps 1), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one
      (le_trans (le_max_right _ _) (le_of_max_le_right hn)))
    have hpow : (n : ℝ) ^ (-θ) = (n : ℝ) ^ (-(θ - α)) * (n : ℝ) ^ (-α) := by
      rw [← Real.rpow_add hn_pos]; ring_nf
    calc alg.eps n ≤ C_eps * (n : ℝ) ^ (-θ) := heps_bd n (le_of_max_le_right hn)
      _ = (C_eps * (n : ℝ) ^ (-(θ - α))) * (n : ℝ) ^ (-α) := by rw [hpow]; ring
      _ ≤ a * (n : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right (hN₁ n (le_of_max_le_left hn)).le (by positivity)
  have hev_step : ∀ᶠ n : ℕ in atTop, a / (n : ℝ) ^ α < 1 := by
    have hlim : Tendsto (fun n : ℕ ↦ a / (n : ℝ) ^ α) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop)).const_mul a
    exact (tendsto_order.1 hlim).2 1 zero_lt_one
  obtain ⟨N₁, hN_all⟩ := eventually_atTop.1
    (hev_coeff1.and (hev_coeff2.and (hev_eps_half.and (hev_eps_lam.and hev_step))))
  let n₀ : ℕ := max (max N_step (max N_eps 1)) (max N₁ 2)
  have hn₀_gt1 : 1 < n₀ := by
    have : 2 ≤ n₀ := le_of_max_le_right (le_of_max_le_right le_rfl); omega
  let b : ℝ := 16 * (c * P.real Set.univ) * a ^ 2 / μ ^ 2 + 2 * C_eps * P.real Set.univ + 1
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hα_step_n₀ : ∀ n ≥ n₀, a / (n : ℝ) ^ α < 1 := fun n hn ↦
    (hN_all n (le_trans (le_of_max_le_left (le_of_max_le_right le_rfl)) hn)).2.2.2.2
  have hrec_n₀ : ∀ n ≥ n₀, s (n + 1) ≤ (1 - a / (n : ℝ) ^ α) * s n + b / (n : ℝ) ^ β := by
    intro n hn; have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn1
    have hlam_eq : alg.lam n = 4 * a / (μ * (n : ℝ) ^ α) :=
      hN_step n (le_trans (le_of_max_le_left (le_of_max_le_left le_rfl)) hn)
    have hbase_n := expected_norm_sq_step_bound hAssump alg hμ hstrong hvar hp n
    obtain ⟨hc1, hc2, hc3, hc4, _⟩ :=
      hN_all n (le_trans (le_of_max_le_left (le_of_max_le_right le_rfl)) hn)
    have heps_n := heps_bd n (le_trans (le_of_max_le_right (le_of_max_le_left le_rfl)) hn)
    have hwy_drop :
        0 ≤ (1 - 2 * (alg.lam n) ^ 2 * (L : ℝ) ^ 2 - 2 * alg.lam n * μ) *
          (∫ ω, ‖alg.w n ω - alg.y n ω‖ ^ 2 ∂P) :=
      mul_nonneg hc1 (integral_nonneg fun _ ↦ sq_nonneg _)
    have hlamμ_eq : alg.lam n * μ = 4 * a / (n : ℝ) ^ α := by
      rw [hlam_eq]; field_simp [hμ.ne', (Real.rpow_pos_of_pos hn_pos α).ne']
    have hcoeff_s : 1 + alg.eps n - alg.lam n * μ / 2 ≤ 1 - a / (n : ℝ) ^ α := by
      have heps' : alg.eps n ≤ a / (n : ℝ) ^ α := by
        rwa [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv] at hc4
      linarith [show (4 * a / (n : ℝ) ^ α) / 2 = 2 * (a / (n : ℝ) ^ α) by ring]
    have heps_quad : 2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n ≤
        2 * alg.eps n := by have heps_nn := alg.eps_nonneg n; nlinarith
    have hlam2_eq : (alg.lam n) ^ 2 = (16 * a ^ 2 / μ ^ 2) * (n : ℝ) ^ (-2 * α) := by
      rw [hlam_eq, div_pow, mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ α) 2,
        ← Real.rpow_mul hn_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring,
        show (-2 * α : ℝ) = -(2 * α) by ring, Real.rpow_neg hn_pos.le,
        div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      norm_num; ring
    have hrpow_2α := Real.rpow_le_rpow_of_exponent_le hn_ge1 (show -2 * α ≤ -β by linarith)
    have hrpow_θ := Real.rpow_le_rpow_of_exponent_le hn_ge1 (show -θ ≤ -β by linarith)
    have hrem_bd : (alg.lam n) ^ 2 * (c * P.real Set.univ) +
        (2 * alg.lam n * μ * (alg.eps n) ^ 2 + (alg.eps n) ^ 2 + alg.eps n) * P.real Set.univ ≤
        b / (n : ℝ) ^ β := by
      have h1 : (alg.lam n) ^ 2 * (c * P.real Set.univ) ≤
          (16 * (c * P.real Set.univ) * a ^ 2 / μ ^ 2) * (n : ℝ) ^ (-β) := by
        have hm := mul_le_mul_of_nonneg_left hrpow_2α
          (show 0 ≤ 16 * (c * P.real Set.univ) * a ^ 2 / μ ^ 2 by positivity)
        rw [hlam2_eq]
        linarith [show (16 * a ^ 2 / μ ^ 2) * (n : ℝ) ^ (-2 * α) * (c * P.real Set.univ) =
          (16 * (c * P.real Set.univ) * a ^ 2 / μ ^ 2) * (n : ℝ) ^ (-2 * α) by ring]
      have h2a := mul_le_mul_of_nonneg_right heps_quad (by positivity : 0 ≤ P.real Set.univ)
      have h2b : 2 * alg.eps n * P.real Set.univ ≤
          (2 * C_eps * P.real Set.univ) * (n : ℝ) ^ (-β) := by
        have hm1 := mul_le_mul_of_nonneg_right heps_n (by positivity : 0 ≤ P.real Set.univ)
        have hm2 := mul_le_mul_of_nonneg_left hrpow_θ
          (by positivity : 0 ≤ 2 * C_eps * P.real Set.univ)
        nlinarith [show (0 : ℝ) ≤ P.real Set.univ by positivity]
      have h2c : (0 : ℝ) ≤ (n : ℝ) ^ (-β) := by positivity
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]; dsimp only [b]; linarith
    have hs_mul := mul_le_mul_of_nonneg_right hcoeff_s (hs_nn n)
    change s (n + 1) ≤ _ at hbase_n; linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, hα_lt1⟩
    exact rate_of_recurrence_alpha_lt_one hα_lo hα_lt1 hβ_gt_one ha haβ hb_pos hn₀_gt1
      hα_step_n₀ hs_nn hrec_n₀
  · rintro ⟨rfl, hne⟩
    have han₀ : a < (n₀ : ℝ) := (div_lt_one (by positivity)).1 (by simpa using hα_step_n₀ n₀ le_rfl)
    exact rate_of_recurrence_alpha_one_ne hβ_gt_one ha haβ hb_pos hn₀_gt1 han₀ hne hs_nn
      (fun n hn ↦ by simpa [Real.rpow_one] using hrec_n₀ n hn)
  · rintro ⟨rfl, ha_eq⟩
    have han₀ : a < (n₀ : ℝ) := (div_lt_one (by positivity)).1 (by simpa using hα_step_n₀ n₀ le_rfl)
    exact rate_of_recurrence_alpha_one_eq hβ_gt_one ha haβ hb_pos hn₀_gt1 han₀ ha_eq hs_nn
      (fun n hn ↦ by simpa [Real.rpow_one] using hrec_n₀ n hn)

/-- **Optimal `O(1 / n)` mean-squared error rate** (Remark 3.9(2)): when `α = 1`, `θ ≥ 2`, and
`1 < a ≤ 2`, Theorem 3.8 yields `E[‖x_n - p‖^2] = O(n⁻¹)`. -/
theorem best_rate_isBigO_inv_nat
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {A : H → Set H} {B : H → H} {L : ℝ≥0} (hAssump : StandingAssumptions A B L)
    {ℱ : Filtration ℕ mΩ} (alg : StochasticTsengFB A B ℱ P)
    {μ : ℝ} (hμ : 0 < μ)
    (hstrong : MonotoneOperator.IsSetStronglyMonotone μ A ∨
      MonotoneOperator.IsSetStronglyMonotone μ (MonotoneOperator.ofFun B))
    {a : ℝ} (ha_gt_one : 1 < a)
    (hlam : ∃ N_step, ∀ n ≥ N_step, alg.lam n = 4 * a / (μ * (n : ℝ)))
    {c : ℝ} (hc : 0 ≤ c) {θ : ℝ} (hθ : 2 ≤ θ)
    (hvar : ∀ n, ∀ᵐ ω ∂P,
      P[fun ω' ↦ 2 * ‖alg.r n ω' - B (alg.w n ω')‖ ^ 2 +
        ‖alg.s n ω' - B (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤ c)
    (heps_O : alg.eps =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-θ)))
    (ha_le_two : a ≤ 2)
    {p : H}
    (hp : p ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B))) :
    (fun n ↦ ∫ ω, ‖alg.x n ω - p‖ ^ 2 ∂P) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hmain := (mean_sq_error_isBigO hAssump alg hμ hstrong (α := 1) (by norm_num) le_rfl
    (by linarith) (by simpa [Real.rpow_one] using hlam) hc (by linarith) hvar heps_O
    (β := 2) (by rw [show 2 * (1 : ℝ) = 2 by ring, min_eq_left hθ]) ha_le_two hp).2.1
    ⟨rfl, by linarith⟩
  refine hmain.trans (Asymptotics.IsBigO.of_bound 2 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have h1 : (n : ℝ) ^ (-a) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h2 : (n : ℝ) ^ (1 - (2 : ℝ)) = (n : ℝ)⁻¹ := by
    rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
  rw [Real.norm_of_nonneg (add_nonneg (by positivity) (by positivity)),
    Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
  linarith

end AsymptoticRates

section CompositeMinimization

/-- **Composite convex minimization problem and stochastic forward-backward-forward iteration**
(Corollary 3.10, , , ): minimizing
`f(x) + h(x)` where `f ∈ Γ_0(H)`, `h : H → ℝ` is convex and differentiable with `L`-Lipschitz
gradient, and `gradH` provides stochastic gradient samples at `w_n` and `y_n` with
`E[∇H(y_n, ξ'_n) | ℱ_n] = ∇h(y_n)` almost surely. -/
structure CompositeMinimization {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {Ξ : Type*}
    (f : H → EReal) (h : H → ℝ) (L : ℝ≥0)
    (ℱ : Filtration ℕ mΩ) (P : Measure Ω) (gradH : H → Ξ → H) where
  /-- Properness, lower semicontinuity, and convexity `f ∈ Γ_0(H)`. -/
  f_inGamma0 : VariationalAnalysis.InGamma0 f
  /-- Convexity of the smooth term `h` on `H`. -/ h_convex : ConvexOn ℝ Set.univ h
  /-- Fréchet differentiability of `h` on `H`. -/ h_diff : Differentiable ℝ h
  /-- `L`-Lipschitz continuity of `gradient h`. -/ grad_h_lip : LipschitzWith L (gradient h)
  /-- Nonemptiness of the composite optimality set `zer(∂f + ∇h)`. -/
  sol_nonempty : (MonotoneOperator.zeroSet
    (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
      (MonotoneOperator.ofFun (gradient h)))).Nonempty
  /-- Inertial extrapolation upper bound `θ ∈ [0, 1]`. -/ θ : ℝ
  θ_nonneg : 0 ≤ θ
  θ_le_one : θ ≤ 1
  /-- Positive step-size sequence `(λ_n)`. -/ lam : ℕ → ℝ
  lam_pos : ∀ n, 0 < lam n
  /-- Nonnegative inertial tolerance sequence `(ε_n)`. -/ eps : ℕ → ℝ
  eps_nonneg : ∀ n, 0 ≤ eps n
  eps_summable : Summable eps
  /-- Initial point `x_{-1}`. -/ xNeg1 : Ω → H
  /-- Main iterate sequence `(x_n)_{n ∈ ℕ}`. -/ x : ℕ → Ω → H
  /-- Extrapolated iterate sequence `(w_n)_{n ∈ ℕ}`. -/ w : ℕ → Ω → H
  /-- Proximal intermediate iterate sequence `(y_n)_{n ∈ ℕ}`. -/ y : ℕ → Ω → H
  /-- First i.i.d. stochastic sample sequence `(ξ_n)_{n ∈ ℕ}`. -/ ξ : ℕ → Ω → Ξ
  /-- Second i.i.d. stochastic sample sequence `(ξ'_n)_{n ∈ ℕ}`. -/ ξ' : ℕ → Ω → Ξ
  /-- Extrapolation step `w_n = x_n + α_n (x_n - x_{n-1})`. -/
  w_eq : ∀ n ω, w n ω = x n ω +
    inertialParam θ (eps n) (x n ω) (if n = 0 then xNeg1 ω else x (n - 1) ω) •
      (x n ω - (if n = 0 then xNeg1 ω else x (n - 1) ω))
  /-- Proximal forward-backward step `y_n = prox_{λ_n f}(w_n - λ_n ∇H(w_n, ξ_n))`. -/
  y_eq : ∀ n ω, y n ω =
    VariationalAnalysis.proximalOp f ⟨lam n, (lam_pos n).le⟩
      (w n ω - lam n • gradH (w n ω) (ξ n ω))
  /-- Correction step `x_{n+1} = y_n - λ_n (∇H(y_n, ξ'_n) - ∇H(w_n, ξ_n))`. -/
  x_succ_eq : ∀ n ω, x (n + 1) ω =
    y n ω - lam n • (gradH (y n ω) (ξ' n ω) - gradH (w n ω) (ξ n ω))
  x_adapted : StronglyAdapted ℱ x
  w_adapted : StronglyAdapted ℱ w
  y_adapted : StronglyAdapted ℱ y
  r_adapted : StronglyAdapted ℱ (fun n ω ↦ gradH (w n ω) (ξ n ω))
  s_measurable : ∀ n, Measurable (fun ω ↦ gradH (y n ω) (ξ' n ω))
  x_memLp : ∀ n, MemLp (x n) 2 P
  w_memLp : ∀ n, MemLp (w n) 2 P
  y_memLp : ∀ n, MemLp (y n) 2 P
  r_memLp : ∀ n, MemLp (fun ω ↦ gradH (w n ω) (ξ n ω)) 2 P
  s_memLp : ∀ n, MemLp (fun ω ↦ gradH (y n ω) (ξ' n ω)) 2 P
  /-- Conditional unbiasedness `E[∇H(y_n, ξ'_n) | ℱ_n] = ∇h(y_n)` almost surely. -/
  s_unbiased : ∀ n, P[fun ω' ↦ gradH (y n ω') (ξ' n ω') | ℱ n] =ᵐ[P] fun ω ↦ gradient h (y n ω)

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type*} {mΩ : MeasurableSpace Ω} {Ξ : Type*}
  {f : H → EReal} {h : H → ℝ} {L : ℝ≥0} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  {gradH : H → Ξ → H}

/-- Realizes the composite objective `(∂f, ∇h)` as a `StandingAssumptions` pair. -/
theorem CompositeMinimization.toStandingAssumptions
    (data : CompositeMinimization f h L ℱ P gradH) :
    StandingAssumptions (TauCeti.subdifferential (innerₗ H) f) (gradient h) L where
  B_mono := fun x y ↦ by
    have h1 := data.h_convex.inner_gradient_sub_le (data.h_diff x) y
    have h2 := data.h_convex.inner_gradient_sub_le (data.h_diff y) x
    rw [show x - y = -(y - x) by abel, inner_neg_right] at h2 ⊢; rw [inner_sub_left]; linarith
  B_lip := data.grad_h_lip
  A_maxMono := MonotoneOperator.isMaximalMonotone_subdifferential
    data.f_inGamma0.isProperPotential data.f_inGamma0.convex_epigraph
    data.f_inGamma0.lowerSemicontinuous
  sol_nonempty := data.sol_nonempty

/-- Realizes the proximal stochastic iteration `\eqref{algo:app1}` as an instance of
`StochasticTsengFB` for `A = ∂f` and `B = ∇h`. -/
@[expose] def CompositeMinimization.toStochasticTsengFB
    (data : CompositeMinimization f h L ℱ P gradH) :
    StochasticTsengFB (TauCeti.subdifferential (innerₗ H) f) (gradient h) ℱ P where
  θ := data.θ; θ_nonneg := data.θ_nonneg; θ_le_one := data.θ_le_one
  lam := data.lam; lam_pos := data.lam_pos
  eps := data.eps; eps_nonneg := data.eps_nonneg; eps_summable := data.eps_summable
  xNeg1 := data.xNeg1; x := data.x; w := data.w; y := data.y
  r := fun n ω ↦ gradH (data.w n ω) (data.ξ n ω)
  s := fun n ω ↦ gradH (data.y n ω) (data.ξ' n ω)
  w_eq := data.w_eq
  y_eq := fun n ω ↦ by
    rw [data.y_eq n ω, MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos
      data.f_inGamma0.isProperPotential data.f_inGamma0.convex_epigraph
      data.f_inGamma0.lowerSemicontinuous (data.lam_pos n)]
  x_succ_eq := data.x_succ_eq
  x_adapted := data.x_adapted; w_adapted := data.w_adapted; y_adapted := data.y_adapted
  r_adapted := data.r_adapted; s_measurable := data.s_measurable
  x_memLp := data.x_memLp; w_memLp := data.w_memLp; y_memLp := data.y_memLp
  r_memLp := data.r_memLp; s_memLp := data.s_memLp; s_unbiased := data.s_unbiased

section
variable (d : CompositeMinimization f h L ℱ P gradH)
@[simp] theorem CompositeMinimization.toStochasticTsengFB_lam :
    d.toStochasticTsengFB.lam = d.lam := rfl
@[simp] theorem CompositeMinimization.toStochasticTsengFB_eps :
    d.toStochasticTsengFB.eps = d.eps := rfl
@[simp] theorem CompositeMinimization.toStochasticTsengFB_x : d.toStochasticTsengFB.x = d.x := rfl
@[simp] theorem CompositeMinimization.toStochasticTsengFB_w : d.toStochasticTsengFB.w = d.w := rfl
@[simp] theorem CompositeMinimization.toStochasticTsengFB_y : d.toStochasticTsengFB.y = d.y := rfl
@[simp] theorem CompositeMinimization.toStochasticTsengFB_r :
    d.toStochasticTsengFB.r = fun n ω ↦ gradH (d.w n ω) (d.ξ n ω) := rfl
@[simp] theorem CompositeMinimization.toStochasticTsengFB_s :
    d.toStochasticTsengFB.s = fun n ω ↦ gradH (d.y n ω) (d.ξ' n ω) := rfl
end
end

/-- **Mean-squared error rate `O(1 / n)` for strongly convex composite minimization**
(Corollary 3.10(1), ): if `f` is `μ`-strongly convex (`μ > 0`), `λ_n = 8 / (μ n)`
for `n ≥ 1`, `ε_n = O(n⁻²)`, and conditional stochastic gradient variances are uniformly bounded
a.s., then `zer(∂f + ∇h) = {p}` is a singleton and `E[‖x_n - p‖^2] = O(n⁻¹)`. -/
theorem composite_minimization_rate
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Ξ : Type*} {f : H → EReal} {h : H → ℝ} {L : ℝ≥0}
    {ℱ : Filtration ℕ mΩ} {gradH : H → Ξ → H}
    (data : CompositeMinimization f h L ℱ P gradH)
    {μ : ℝ} (hμ : 0 < μ)
    (hf_strong : VariationalAnalysis.IsStronglyConvexWith μ f)
    (hlam : ∀ n ≥ 1, data.lam n = 8 / (μ * (n : ℝ)))
    (heps_O : data.eps =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)))
    {c : ℝ} (hc : 0 ≤ c)
    (hvar : ∀ n, ∀ᵐ ω ∂P,
      P[fun ω' ↦ ‖gradH (data.y n ω') (data.ξ' n ω') - gradient h (data.y n ω')‖ ^ 2 +
        ‖gradH (data.w n ω') (data.ξ n ω') - gradient h (data.w n ω')‖ ^ 2 | ℱ n] ω ≤ c) :
    ∃! p : H,
      p ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
          (MonotoneOperator.ofFun (gradient h))) ∧
      (fun n ↦ ∫ ω, ‖data.x n ω - p‖ ^ 2 ∂P) =O[atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hAssump := data.toStandingAssumptions
  let alg := data.toStochasticTsengFB
  have hA_str : MonotoneOperator.IsSetStronglyMonotone μ
      (TauCeti.subdifferential (innerₗ H) f) :=
    hf_strong.isSetStronglyMonotone_subdifferential
  have hAB_mod := opAdd_modulus_of_left_or_right hAssump.A_maxMono.isSetMonotone hAssump.B_mono
    (Or.inl ((VariationalAnalysis.isMonotoneWithModulus_quad_iff hμ.le).2 hA_str))
  obtain ⟨p, hp⟩ := hAssump.sol_nonempty
  have hp_uniq : ∀ q ∈ MonotoneOperator.zeroSet
      (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
        (MonotoneOperator.ofFun (gradient h))), q = p := by
    intro q hq; by_contra hne
    have hpos : 0 < ‖q - p‖ := norm_sub_pos_iff.2 hne
    have hle := hAB_mod (MonotoneOperator.mem_zeroSet_iff.1 hq)
      (MonotoneOperator.mem_zeroSet_iff.1 hp)
    rw [sub_self, inner_zero_right, EReal.coe_zero, EReal.coe_ennreal_ofReal,
      max_eq_left (mul_nonneg hμ.le (sq_nonneg _)), EReal.coe_nonpos] at hle
    have : 0 < μ * ‖q - p‖ ^ 2 := mul_pos hμ (sq_pos_of_pos hpos)
    linarith
  have hlam' : ∃ N_step, ∀ n ≥ N_step, alg.lam n = 4 * (2 : ℝ) / (μ * (n : ℝ)) :=
    ⟨1, fun n hn ↦ by change data.lam n = 4 * 2 / (μ * (n : ℝ)); rw [hlam n hn]; ring⟩
  have hvar' : ∀ n, ∀ᵐ ω ∂P,
      P[fun ω' ↦ 2 * ‖alg.r n ω' - gradient h (alg.w n ω')‖ ^ 2 +
        ‖alg.s n ω' - gradient h (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤ 2 * c := by
    intro n
    have hr_int := integrable_norm_sq_of_memLp'
      ((alg.r_memLp n).sub (memLp_lipschitz_comp' data.grad_h_lip (alg.w_memLp n)))
    have hs_int := integrable_norm_sq_of_memLp'
      ((alg.s_memLp n).sub (memLp_lipschitz_comp' data.grad_h_lip (alg.y_memLp n)))
    have hmono_ce := condExp_mono (m := ℱ n) ((hr_int.const_mul 2).add hs_int)
      ((hs_int.add hr_int).const_mul 2) (Eventually.of_forall fun ω ↦ by
        simp only [Pi.add_apply, Pi.sub_apply]
        linarith [sq_nonneg ‖alg.s n ω - gradient h (alg.y n ω)‖])
    have hsmul_ce := condExp_smul (μ := P) (2 : ℝ) (fun ω ↦
      ‖alg.s n ω - gradient h (alg.y n ω)‖ ^ 2 + ‖alg.r n ω - gradient h (alg.w n ω)‖ ^ 2) (ℱ n)
    filter_upwards [hmono_ce, hsmul_ce, hvar n] with ω hm hs hv
    have hm' : P[fun ω' ↦ 2 * ‖alg.r n ω' - gradient h (alg.w n ω')‖ ^ 2 +
        ‖alg.s n ω' - gradient h (alg.y n ω')‖ ^ 2 | ℱ n] ω ≤
        P[(2 : ℝ) • (fun ω' ↦ ‖alg.s n ω' - gradient h (alg.y n ω')‖ ^ 2 +
          ‖alg.r n ω' - gradient h (alg.w n ω')‖ ^ 2) | ℱ n] ω := hm
    rw [hs, Pi.smul_apply, smul_eq_mul] at hm'
    exact hm'.trans (mul_le_mul_of_nonneg_left hv (by norm_num))
  have hrate := best_rate_isBigO_inv_nat hAssump alg hμ (Or.inl hA_str)
    (by norm_num : (1 : ℝ) < 2) hlam' (mul_nonneg (by norm_num) hc) le_rfl hvar' heps_O le_rfl hp
  exact ⟨p, ⟨hp, hrate⟩, fun q ⟨hq, _⟩ ↦ hp_uniq q hq⟩

/-- **Almost-sure weak convergence for general convex composite minimization**
(Corollary 3.10(2), ): in a separable real Hilbert space, when `L > 0`,
`0 < ε < 1` with `ε < λ_n` and `λ_n * L ≤ 1 - ε`, and the conditional stochastic gradient
variances are almost surely summable, `(x_n)` converges weakly almost surely to a
`zer(∂f + ∇h)`-valued measurable random variable. -/
theorem composite_minimization_ae_weak_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Ξ : Type*} {f : H → EReal} {h : H → ℝ} {L : ℝ≥0}
    {ℱ : Filtration ℕ mΩ} {gradH : H → Ξ → H}
    (data : CompositeMinimization f h L ℱ P gradH)
    (hL_pos : 0 < (L : ℝ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt_one : ε < 1)
    (hlam_lo : ∀ n, ε < data.lam n) (hlam_hi : ∀ n, data.lam n * (L : ℝ) ≤ 1 - ε)
    (hw_sum : ∀ᵐ ω ∂P,
      Summable (fun n ↦
        P[fun ω' ↦ ‖gradH (data.w n ω') (data.ξ n ω') - gradient h (data.w n ω')‖ ^ 2 | ℱ n] ω))
    (hy_sum : ∀ᵐ ω ∂P,
      Summable (fun n ↦
        P[fun ω' ↦ ‖gradH (data.y n ω') (data.ξ' n ω') - gradient h (data.y n ω')‖ ^ 2 | ℱ n] ω)) :
    ∃ xStar : Ω → H, Measurable xStar ∧
      (∀ᵐ ω ∂P, xStar ω ∈
        MonotoneOperator.zeroSet
          (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
            (MonotoneOperator.ofFun (gradient h)))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ toWeakSpace ℝ H (data.x n ω)) atTop
        (𝓝 (toWeakSpace ℝ H (xStar ω))) := by
  have hr_eq_ce : ∀ n,
      P[fun ω' ↦ ‖gradH (data.w n ω') (data.ξ n ω') - gradient h (data.w n ω')‖ ^ 2 | ℱ n] =ᵐ[P]
        fun ω ↦ ‖gradH (data.w n ω) (data.ξ n ω) - gradient h (data.w n ω)‖ ^ 2 := fun n ↦
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n)
      (((data.r_adapted n).sub
        (data.grad_h_lip.continuous.comp_stronglyMeasurable (data.w_adapted n))).norm.pow 2)
      (integrable_norm_sq_of_memLp'
        ((data.r_memLp n).sub (memLp_lipschitz_comp' data.grad_h_lip (data.w_memLp n)))))
  have hr_sum : ∀ᵐ ω ∂P,
      Summable (fun n ↦ ‖gradH (data.w n ω) (data.ξ n ω) - gradient h (data.w n ω)‖ ^ 2) := by
    filter_upwards [hw_sum, ae_all_iff.2 hr_eq_ce] with ω hω heq
    convert hω using 1; ext n; exact (heq n).symm
  exact ae_tendsto_toWeakSpace_zeroSet data.toStandingAssumptions hL_pos data.toStochasticTsengFB
    hε_pos hε_lt_one hlam_lo hlam_hi hy_sum hr_sum

end CompositeMinimization

end Papers.arxiv_2202_09759
