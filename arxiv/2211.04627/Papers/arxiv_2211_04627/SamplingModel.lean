module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerie King, Alex Thomo, Quinton Yong,
   "Computing (1+epsilon)-Approximate Degeneracy in Sublinear Time", arXiv:2211.04627,
   https://arxiv.org/abs/2211.04627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2211_04627.CorePreliminaries

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Parameters, Incident-List Sampling, and Chernoff Bounds

This module formalizes the parameter schedule of Algorithm 1 (`main.tex:185`, `211-212`) together
with the incident-list neighbor sampling model and the probabilistic building blocks of Section 5.1:
- Lemma `lem:uniformsample` (`main.tex:240-251`),
- Lemma `lem:expectedt(v)` (`main.tex:265-268`), and
- the multiplicative Chernoff tail inequalities underlying Lemma `lem:probbounds`
  (`main.tex:284-314`), built directly on `CslibFrontier.Probability.Chernoff` and
  `CslibFrontier.Probability.Product`.

## Main definitions

- `Papers.arxiv_2211_04627.eps1`, `Papers.arxiv_2211_04627.thresholdAt`,
  `Papers.arxiv_2211_04627.probAt`, `Papers.arxiv_2211_04627.lpProduct`,
  `Papers.arxiv_2211_04627.maxIters`: the threshold/probability schedule and iteration count of
  Algorithm 1.
- `Papers.arxiv_2211_04627.singleNeighborPMF`, `Papers.arxiv_2211_04627.vertexSamplePMF`:
  uniform with-replacement neighbor sampling via incident-list neighbor queries.
- `Papers.arxiv_2211_04627.sampledInCount`: number `t_H(v)` of sampled neighbors of `v` in `H`.

## Main results

- `Papers.arxiv_2211_04627.prob_singleNeighborPMF_mem`,
  `Papers.arxiv_2211_04627.prob_vertexSamplePMF_eval_mem`,
  `Papers.arxiv_2211_04627.iIndepFun_vertexSamplePMF_mem`: Lemma `lem:uniformsample`.
- `Papers.arxiv_2211_04627.expected_sampledInCount`: Lemma `lem:expectedt(v)`.
- `Papers.arxiv_2211_04627.chernoff_lower_tail`,
  `Papers.arxiv_2211_04627.chernoff_upper_tail`,
  `Papers.arxiv_2211_04627.exp_upper_tail_le_lower_tail`,
  `Papers.arxiv_2211_04627.exp_lpProduct_eq`: fixed-`H` Chernoff inequalities and exact
  high-probability failure calibration (`1 / (n^(1+c) * log_{1+ε₁} n)`).
-/

public section

namespace Papers.arxiv_2211_04627

open Finset SimpleGraph Cslib.Probability.PMF MeasureTheory ProbabilityTheory

section AlgorithmParameters

/-- Scaled error parameter `ε₁ = ε / 3` (`main.tex:185`). -/
noncomputable def eps1 (ε : ℝ) : ℝ := ε / 3

/-- The base-`(1 + ε₁)` logarithm `log_{1 + ε₁} n` appearing in Algorithm 1 (`main.tex:185`). -/
noncomputable def logbBase (n : ℕ) (ε : ℝ) : ℝ :=
  Real.logb (1 + eps1 ε) (n : ℝ)

/-- Initial sampling probability `p₀` at Line 1 of Algorithm 1 (`main.tex:185`). -/
noncomputable def initProb (n : ℕ) (ε c : ℝ) : ℝ :=
  2 * ((1 + c) * Real.log n + Real.log (logbBase n ε)) * (1 + eps1 ε) ^ 2 /
    ((eps1 ε) ^ 2 * (n : ℝ))

/-- Threshold `l_i = n / (1 + ε₁)^(i + 1)` at iteration `i` (0-indexed) of Algorithm 1. -/
noncomputable def thresholdAt (n : ℕ) (ε : ℝ) (i : ℕ) : ℝ :=
  (n : ℝ) / (1 + eps1 ε) ^ (i + 1)

/-- Sampling probability `p_i = p₀ * (1 + ε₁)^i` at iteration `i` (0-indexed) of Algorithm 1. -/
noncomputable def probAt (n : ℕ) (ε c : ℝ) (i : ℕ) : ℝ :=
  initProb n ε c * (1 + eps1 ε) ^ i

/-- The loop-invariant product `l_i * p_i` (`main.tex:313`). -/
noncomputable def lpProduct (n : ℕ) (ε c : ℝ) : ℝ :=
  2 * ((1 + c) * Real.log n + Real.log (logbBase n ε)) * (1 + eps1 ε) / (eps1 ε) ^ 2

/-- Number of while-loop iterations executed before `p ≥ 1`: the least `i` with `1 ≤ probAt i`. -/
noncomputable def maxIters (n : ℕ) (ε c : ℝ) : ℕ :=
  sInf {i : ℕ | 1 ≤ probAt n ε c i}

/-- For `0 < ε`, `0 < eps1 ε`. -/
theorem eps1_pos {ε : ℝ} (hε : 0 < ε) : 0 < eps1 ε := by
  rw [eps1]; linarith

/-- Value of `eps1 ε` as `ε / 3`. -/
theorem eps1_eq_div_three (ε : ℝ) : eps1 ε = ε / 3 := by
  rfl

/-- Change-of-base identity `logbBase n ε = log n / log (1 + eps1 ε)`. -/
theorem logbBase_eq_log_div (n : ℕ) (ε : ℝ) :
    logbBase n ε = Real.log (n : ℝ) / Real.log (1 + eps1 ε) := by
  rw [logbBase, Real.logb]

/-- Initial threshold value `thresholdAt n ε 0 = n / (1 + eps1 ε)`. -/
theorem thresholdAt_zero (n : ℕ) (ε : ℝ) :
    thresholdAt n ε 0 = (n : ℝ) / (1 + eps1 ε) := by
  rw [thresholdAt, pow_one]

/-- Monotonicity (antitonicity) of `thresholdAt` in the iteration index. -/
theorem thresholdAt_anti {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) {i j : ℕ} (hij : i ≤ j) :
    thresholdAt n ε j ≤ thresholdAt n ε i := by
  have h1gt : 1 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  rw [thresholdAt, thresholdAt]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos (by linarith) _)
    (pow_le_pow_right₀ h1gt.le (by omega))

/-- Geometric progression formula for `probAt`. -/
theorem probAt_eq_mul_pow (n : ℕ) (ε c : ℝ) (i : ℕ) :
    probAt n ε c i = initProb n ε c * (1 + eps1 ε) ^ i := by
  rfl

/-- Explicit rational formula for `lpProduct`. -/
theorem lpProduct_eq_div (n : ℕ) (ε c : ℝ) :
    lpProduct n ε c =
      2 * ((1 + c) * Real.log (n : ℝ) + Real.log (logbBase n ε)) * (1 + eps1 ε) / (eps1 ε) ^ 2 :=
  by rfl

/-- Quantitative lower bound `18 * Real.log n ≤ lpProduct n ε c` for `2 ≤ n`, `ε ∈ (0, 1]`,
`0 ≤ c`. -/
theorem eighteen_mul_log_le_lpProduct {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) : 18 * Real.log (n : ℝ) ≤ lpProduct n ε c := by
  have he1_pos : 0 < eps1 ε := eps1_pos hε0
  have he1_le : eps1 ε ≤ 1 / 3 := by rw [eps1]; linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.log_nonneg h2
  have hlogb_pos : 0 < Real.log (logbBase n ε) := by
    rw [logbBase, Real.logb]
    refine Real.log_pos ?_
    have h1 : 1 < 1 + eps1 ε := by linarith
    rw [one_lt_div (Real.log_pos h1)]
    refine Real.log_lt_log (by linarith) ?_
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [lpProduct, le_div_iff₀ (sq_pos_of_pos he1_pos)]
  have hsq : (eps1 ε) ^ 2 ≤ 1 / 9 := by nlinarith
  have h1 : 18 * Real.log (n : ℝ) * (eps1 ε) ^ 2 ≤ 2 * Real.log (n : ℝ) := by nlinarith
  have h2 : Real.log (n : ℝ) ≤ (1 + c) * Real.log (n : ℝ) + Real.log (logbBase n ε) := by
    nlinarith
  nlinarith

/-- For `ε ≤ 1`, `eps1 ε ≤ 1 / 3`. -/
theorem eps1_le_third {ε : ℝ} (hε : ε ≤ 1) : eps1 ε ≤ 1 / 3 := by
  rw [eps1]; linarith

/-- For `ε ≤ 1`, `eps1 ε ≤ 1`. -/
theorem eps1_le_one {ε : ℝ} (hε : ε ≤ 1) : eps1 ε ≤ 1 := by
  rw [eps1]; linarith

/-- For `0 < ε`, `1 < 1 + eps1 ε`. -/
theorem one_lt_one_add_eps1 {ε : ℝ} (hε : 0 < ε) : 1 < 1 + eps1 ε := by
  linarith [eps1_pos hε]

/-- For `2 ≤ n` and `ε ∈ (0, 1]`, `1 < log_{1 + ε₁} n`. -/
theorem one_lt_logbBase {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 < logbBase n ε := by
  rw [logbBase, Real.logb]
  have h1 : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  have hlog_pos : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1
  rw [one_lt_div hlog_pos]
  refine Real.log_lt_log (by linarith) ?_
  have hthird : eps1 ε ≤ 1 / 3 := eps1_le_third hε1
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- For `2 ≤ n` and `ε ∈ (0, 1]`, `0 < Real.log (logbBase n ε)`. -/
theorem log_logbBase_pos {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 < Real.log (logbBase n ε) :=
  Real.log_pos (one_lt_logbBase hn hε0 hε1)

/-- For `2 ≤ n`, `1 / 2 ≤ Real.log n`. -/
theorem half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact h2.trans (Real.log_le_log (by norm_num) hn')

/-- For `2 ≤ n`, `ε ∈ (0, 1]`, and `0 ≤ c`, the initial sampling probability satisfies
`(1 + ε₁)^2 / n < initProb n ε c`. -/
theorem sq_div_n_lt_initProb {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) : (1 + eps1 ε) ^ 2 / (n : ℝ) < initProb n ε c := by
  rw [initProb]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have he1_pos : 0 < eps1 ε := eps1_pos hε0
  have he1_le : eps1 ε ≤ 1 / 3 := eps1_le_third hε1
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le hn
  have hlogb : 0 < Real.log (logbBase n ε) := log_logbBase_pos hn hε0 hε1
  have hnum : (eps1 ε) ^ 2 < 2 * ((1 + c) * Real.log n + Real.log (logbBase n ε)) := by
    have hsq : (eps1 ε) ^ 2 ≤ 1 / 9 := by nlinarith
    have h1 : (1 / 2 : ℝ) ≤ (1 + c) * Real.log n := by nlinarith
    linarith
  have hfac : (1 + eps1 ε) ^ 2 / (n : ℝ) =
      (eps1 ε) ^ 2 * (1 + eps1 ε) ^ 2 / ((eps1 ε) ^ 2 * (n : ℝ)) := by
    field_simp
  rw [hfac]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hnum (by positivity)) (by positivity)

/-- For `2 ≤ n`, `ε ∈ (0, 1]`, and `0 ≤ c`, `0 < initProb n ε c`. -/
theorem initProb_pos {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c) :
    0 < initProb n ε c :=
  lt_trans (by have := eps1_pos hε0; positivity) (sq_div_n_lt_initProb hn hε0 hε1 hc)

/-- Loop invariant: `thresholdAt n ε i * probAt n ε c i = lpProduct n ε c` for every `i`. -/
theorem thresholdAt_mul_probAt {n : ℕ} {ε c : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (i : ℕ) :
    thresholdAt n ε i * probAt n ε c i = lpProduct n ε c := by
  rw [thresholdAt, probAt, initProb, lpProduct]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : (0 : ℝ) < 1 + eps1 ε := by linarith [eps1_pos hε0]
  have he : (0 : ℝ) < eps1 ε := eps1_pos hε0
  rw [pow_succ]
  field_simp

/-- Threshold recurrence (Line 27 of Algorithm 1). -/
theorem thresholdAt_succ (n : ℕ) (ε : ℝ) (i : ℕ) :
    thresholdAt n ε (i + 1) = thresholdAt n ε i / (1 + eps1 ε) := by
  rw [thresholdAt, thresholdAt, pow_succ, div_div]

/-- Probability recurrence (Line 28 of Algorithm 1). -/
theorem probAt_succ (n : ℕ) (ε c : ℝ) (i : ℕ) :
    probAt n ε c (i + 1) = probAt n ε c i * (1 + eps1 ε) := by
  rw [probAt, probAt, pow_succ, mul_assoc]

/-- Positive threshold in every iteration. -/
theorem thresholdAt_pos {n : ℕ} {ε : ℝ} (hn : 0 < n) (hε0 : 0 < ε) (i : ℕ) :
    0 < thresholdAt n ε i := by
  rw [thresholdAt]
  have h1 : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  positivity

/-- Positive sampling probability in every iteration. -/
theorem probAt_pos {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 ≤ c)
    (i : ℕ) : 0 < probAt n ε c i := by
  rw [probAt]
  have h1 : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  exact mul_pos (initProb_pos hn hε0 hε1 hc) (pow_pos h1 i)

/-- Termination of the while-loop (`probAt` eventually reaches `≥ 1`). -/
theorem exists_one_le_probAt {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) : ∃ i : ℕ, 1 ≤ probAt n ε c i := by
  have hp0 : 0 < initProb n ε c := initProb_pos hn hε0 hε1 hc
  have he1 : 0 < eps1 ε := eps1_pos hε0
  obtain ⟨i, hi⟩ := exists_nat_gt (1 / (initProb n ε c * eps1 ε))
  refine ⟨i, ?_⟩
  rw [probAt]
  have hbern : 1 + (i : ℝ) * eps1 ε ≤ (1 + eps1 ε) ^ i :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ eps1 ε) i
  have hlt : 1 / initProb n ε c < (i : ℝ) * eps1 ε := by
    rw [div_lt_iff₀ (mul_pos hp0 he1)] at hi
    rw [div_lt_iff₀ hp0]
    linarith
  have h1 : 1 / initProb n ε c ≤ (1 + eps1 ε) ^ i := by linarith
  have hmul := mul_le_mul_of_nonneg_left h1 hp0.le
  rwa [mul_one_div_cancel hp0.ne'] at hmul

/-- `probAt` reaches at least `1` at `maxIters n ε c`. -/
theorem one_le_probAt_maxIters {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) : 1 ≤ probAt n ε c (maxIters n ε c) :=
  Nat.sInf_mem (s := {i : ℕ | 1 ≤ probAt n ε c i}) (exists_one_le_probAt hn hε0 hε1 hc)

/-- Characterization of while-loop iterations: `i < maxIters n ε c` iff `probAt n ε c i < 1`. -/
theorem lt_maxIters_iff {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) {i : ℕ} : i < maxIters n ε c ↔ probAt n ε c i < 1 := by
  constructor
  · intro hi
    by_contra hge
    push Not at hge
    have hle : maxIters n ε c ≤ i := Nat.sInf_le hge
    omega
  · intro hlt
    by_contra hge
    push Not at hge
    have hmono : probAt n ε c (maxIters n ε c) ≤ probAt n ε c i := by
      rw [probAt, probAt]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_lt_one_add_eps1 hε0).le hge) (initProb_pos hn hε0 hε1 hc).le
    linarith [one_le_probAt_maxIters hn hε0 hε1 hc]

/-- For every while-loop iteration `i < maxIters n ε c`, `(1 + ε₁)^(i + 2) < n`. -/
theorem pow_add_two_lt_n_of_lt_maxIters {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hc : 0 ≤ c) {i : ℕ} (hi : i < maxIters n ε c) :
    (1 + eps1 ε) ^ (i + 2) < (n : ℝ) := by
  have hp : probAt n ε c i < 1 := (lt_maxIters_iff hn hε0 hε1 hc).mp hi
  have hsq := sq_div_n_lt_initProb hn hε0 hε1 hc
  have h1 : 0 < 1 + eps1 ε := by linarith [eps1_pos hε0]
  have hmul : (1 + eps1 ε) ^ 2 / (n : ℝ) * (1 + eps1 ε) ^ i < probAt n ε c i := by
    rw [probAt]
    exact mul_lt_mul_of_pos_right hsq (pow_pos h1 i)
  have hlt1 : (1 + eps1 ε) ^ (i + 2) / (n : ℝ) < 1 := by
    have heq : (1 + eps1 ε) ^ (i + 2) / (n : ℝ) =
        (1 + eps1 ε) ^ 2 / (n : ℝ) * (1 + eps1 ε) ^ i := by
      rw [pow_add, mul_comm ((1 + eps1 ε) ^ i), div_mul_eq_mul_div]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact (div_lt_one hn_pos).mp hlt1

/-- **Iteration count bound (`main.tex:313`)**: Algorithm 1 executes strictly fewer than
`log_{1 + ε₁} n` while-loop iterations. -/
theorem maxIters_lt_logbBase {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) : (maxIters n ε c : ℝ) < logbBase n ε := by
  cases hJ : maxIters n ε c with
  | zero =>
    simp only [Nat.cast_zero]
    linarith [one_lt_logbBase hn hε0 hε1]
  | succ j =>
    have hj : j < maxIters n ε c := by omega
    have hpow := pow_add_two_lt_n_of_lt_maxIters hn hε0 hε1 hc hj
    have h1 : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
    have hlog_pos : 0 < Real.log (1 + eps1 ε) := Real.log_pos h1
    have hlog : Real.log ((1 + eps1 ε) ^ (j + 2)) < Real.log (n : ℝ) :=
      Real.log_lt_log (pow_pos (by linarith) _) hpow
    rw [Real.log_pow] at hlog
    have hdiv : ((j + 2 : ℕ) : ℝ) < logbBase n ε := by
      rw [logbBase, Real.logb, lt_div_iff₀ hlog_pos]
      exact hlog
    push_cast at hdiv ⊢
    linarith

/-- In every while-loop iteration `i < maxIters n ε c`, the threshold strictly exceeds `1`
(so every vertex in `H₀ = {v | deg(v) ≥ l_i}` has strictly positive degree). -/
theorem one_lt_thresholdAt_of_lt_maxIters {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hc : 0 ≤ c) {i : ℕ} (hi : i < maxIters n ε c) :
    1 < thresholdAt n ε i := by
  have hpow := pow_add_two_lt_n_of_lt_maxIters hn hε0 hε1 hc hi
  have h1 : 1 < 1 + eps1 ε := one_lt_one_add_eps1 hε0
  rw [thresholdAt, one_lt_div (pow_pos (by linarith) _)]
  have hle : (1 + eps1 ε) ^ (i + 1) ≤ (1 + eps1 ε) ^ (i + 2) :=
    pow_le_pow_right₀ h1.le (by omega)
  linarith

/-- Approximation factor bounds for `ε₁ = ε / 3` and `ε ∈ (0, 1]` (`main.tex:341`):
`(1 + ε₁)^2 ≤ 1 + ε` and `1 + (3/2) * ε₁ ≤ 1 + ε`. -/
theorem approx_factors_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 + eps1 ε) ^ 2 ≤ 1 + ε ∧ 1 + (3 / 2 : ℝ) * eps1 ε ≤ 1 + ε := by
  rw [eps1]
  constructor <;> nlinarith

end AlgorithmParameters

section IncidentListSampling

/-- Single uniform neighbor draw of vertex `v` via an incident-list neighbor query
(`main.tex:194`). -/
noncomputable def singleNeighborPMF {n : ℕ} (A : IncidenceListGraph n) (v : Fin n)
    (hdeg : 0 < A.degQuery v) : PMF (Fin n) :=
  let _ : Nonempty (Fin (A.degQuery v)) := Fin.pos_iff_nonempty.mp hdeg
  (Cslib.Probability.PMF.uniformOfFintype (Fin (A.degQuery v))).map (A.neighborQuery v)

/-- `k` independent uniform with-replacement neighbor draws of vertex `v` (`main.tex:193-194`). -/
noncomputable def vertexSamplePMF {n : ℕ} (A : IncidenceListGraph n) (v : Fin n) (k : ℕ)
    (hdeg : 0 < A.degQuery v) : PMF (Fin k → Fin n) :=
  Cslib.Probability.PMF.pi (fun _ : Fin k ↦ singleNeighborPMF A v hdeg)

/-- The count `t_H(v)` of sampled neighbors of `v` that belong to `H : Finset (Fin n)`. -/
def sampledInCount {n k : ℕ} (S : Fin k → Fin n) (H : Finset (Fin n)) : ℕ :=
  #(Finset.univ.filter fun i : Fin k ↦ S i ∈ H)

/-- Cardinality characterization of `sampledInCount`. -/
theorem sampledInCount_eq_card_filter {n k : ℕ} (S : Fin k → Fin n) (H : Finset (Fin n)) :
    sampledInCount S H = #(Finset.univ.filter fun i : Fin k ↦ S i ∈ H) := by
  rfl

/-- Monotonicity of `sampledInCount` in the vertex subset `H`. -/
@[gcongr]
theorem sampledInCount_mono {n k : ℕ} (S : Fin k → Fin n) {H₁ H₂ : Finset (Fin n)}
    (hsub : H₁ ⊆ H₂) : sampledInCount S H₁ ≤ sampledInCount S H₂ :=
  Finset.card_le_card fun _ hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hi).2⟩

/-- `sampledInCount` equals the sum of `{0, 1}` indicators over the `k` draws. -/
theorem sampledInCount_cast_eq_sum {n k : ℕ} (S : Fin k → Fin n) (H : Finset (Fin n)) :
    (sampledInCount S H : ℝ) = ∑ i : Fin k, if S i ∈ H then (1 : ℝ) else 0 := by
  rw [sampledInCount, Finset.sum_boole]

/-- **Lemma `lem:uniformsample` part 1 (`main.tex:240-251`)**: a single execution of Line 10
samples a neighbor in `H` with exact probability `d_H(v) / deg(v)`. -/
theorem prob_singleNeighborPMF_mem {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (H : Finset (Fin n)) (v : Fin n) (hdeg : 0 < A.degQuery v) :
    ((singleNeighborPMF A v hdeg).toOuterMeasure (H : Set (Fin n))).toReal =
      (inducedDeg G H v : ℝ) / (G.degree v : ℝ) := by
  let _ : Nonempty (Fin (A.degQuery v)) := Fin.pos_iff_nonempty.mp hdeg
  rw [singleNeighborPMF, PMF.toOuterMeasure_map_apply]
  have hpre : A.neighborQuery v ⁻¹' (H : Set (Fin n)) =
      {i : Fin (A.degQuery v) | A.neighborQuery v i ∈ H} := rfl
  rw [hpre, toOuterMeasure_uniformOfFintype_toReal, Fintype.card_fin]
  have hcard : #(Finset.univ.filter fun i : Fin (A.degQuery v) ↦
      i ∈ {i : Fin (A.degQuery v) | A.neighborQuery v i ∈ H}) = inducedDeg G H v := by
    simpa only [Set.mem_ofPred_eq] using card_filter_neighborQuery_mem hA H v
  rw [hcard, hA.degQuery_eq_degree v]

/-- **Lemma `lem:uniformsample` part 2 (`main.tex:240-251`)**: for every index `i : Fin k`, the
`i`-th execution of Line 10 lands in `H` with probability `d_H(v) / deg(v)`. -/
theorem prob_vertexSamplePMF_eval_mem {n k : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (H : Finset (Fin n)) (v : Fin n) (hdeg : 0 < A.degQuery v) (i : Fin k) :
    ((vertexSamplePMF A v k hdeg).toOuterMeasure {S : Fin k → Fin n | S i ∈ H}).toReal =
      (inducedDeg G H v : ℝ) / (G.degree v : ℝ) := by
  have hmap := Cslib.Probability.PMF.pi_map_eval (fun _ : Fin k ↦ singleNeighborPMF A v hdeg) i
  have heq : (vertexSamplePMF A v k hdeg).toOuterMeasure {S : Fin k → Fin n | S i ∈ H} =
      (singleNeighborPMF A v hdeg).toOuterMeasure (H : Set (Fin n)) := by
    rw [← hmap, vertexSamplePMF, PMF.toOuterMeasure_map_apply]
    rfl
  rw [heq]
  exact prob_singleNeighborPMF_mem hA H v hdeg

/-- **Lemma `lem:uniformsample` part 3 (`main.tex:240-251`)**: the indicator events corresponding
to the `k` executions of Line 10 are mutually independent under `vertexSamplePMF`. -/
theorem iIndepFun_vertexSamplePMF_mem {n k : ℕ} (A : IncidenceListGraph n) (H : Finset (Fin n))
    (v : Fin n) (hdeg : 0 < A.degQuery v) :
    let _ : MeasurableSpace (Fin n) := ⊤
    let _ : MeasurableSpace Bool := ⊤
    iIndepFun (fun (i : Fin k) (S : Fin k → Fin n) ↦ decide (S i ∈ H))
      (vertexSamplePMF A v k hdeg).toMeasure := by
  let _ : MeasurableSpace (Fin n) := ⊤
  let _ : MeasurableSpace Bool := ⊤
  have hind := Cslib.Probability.PMF.iIndepFun_pi (fun _ : Fin k ↦ singleNeighborPMF A v hdeg)
  exact hind.comp (fun _ u ↦ decide (u ∈ H)) (fun _ ↦ measurable_of_countable _)

/-- Single-draw mean of the `H`-membership indicator equals `d_H(v) / deg(v)`. -/
theorem sum_singleNeighborPMF_indicator {n : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (H : Finset (Fin n)) (v : Fin n) (hdeg : 0 < A.degQuery v) :
    ∑ u : Fin n, (singleNeighborPMF A v hdeg u).toReal * (if u ∈ H then (1 : ℝ) else 0) =
      (inducedDeg G H v : ℝ) / (G.degree v : ℝ) := by
  have h := toOuterMeasure_toReal_eq_sum_ite (singleNeighborPMF A v hdeg) (H : Set (Fin n))
  simpa only [Finset.mem_coe, prob_singleNeighborPMF_mem hA H v hdeg] using h.symm

/-- **Lemma `lem:expectedt(v)` (`main.tex:265-268`)**: for any fixed subset `H`, the expected
number of sampled neighbors of `v` lying in `H` is `(d_H(v) / deg(v)) * k`. -/
theorem expected_sampledInCount {n k : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    (H : Finset (Fin n)) (v : Fin n) (hdeg : 0 < A.degQuery v) :
    ∑ S : Fin k → Fin n, (vertexSamplePMF A v k hdeg S).toReal * (sampledInCount S H : ℝ) =
      (inducedDeg G H v : ℝ) / (G.degree v : ℝ) * (k : ℝ) := by
  simp_rw [sampledInCount_cast_eq_sum]
  rw [vertexSamplePMF, Cslib.Probability.PMF.sum_pi_mul_sum
    (score := fun (_ : Fin k) (u : Fin n) ↦ if u ∈ H then (1 : ℝ) else 0)]
  simp_rw [sum_singleNeighborPMF_indicator hA H v hdeg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end IncidentListSampling

section ChernoffCalibration

/-- **Chernoff lower tail (`main.tex:295-298`, `307`, `311`)**: if `d_H(v) ≥ l * (1 + δ₁)` and
`k ≥ p * deg(v)`, then `Pr[t_H(v) < l * k / deg(v)] ≤ exp(-(δ₁^2 * l * p) / (2 * (1 + δ₁)))`. -/
theorem chernoff_lower_tail {n k : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    {H : Finset (Fin n)} {v : Fin n} (hdeg : 0 < A.degQuery v)
    {l p δ₁ : ℝ} (hl : 0 < l) (hδ₁ : 0 < δ₁)
    (hk : p * (G.degree v : ℝ) ≤ (k : ℝ))
    (hd : l * (1 + δ₁) ≤ (inducedDeg G H v : ℝ)) :
    ((vertexSamplePMF A v k hdeg).toOuterMeasure
        {S : Fin k → Fin n | (sampledInCount S H : ℝ) < l * (k : ℝ) / (G.degree v : ℝ)}).toReal ≤
      Real.exp (-(δ₁ ^ 2 * l * p / (2 * (1 + δ₁)))) := by
  have hdeg_pos : (0 : ℝ) < (G.degree v : ℝ) := by
    rw [← hA.degQuery_eq_degree v]; exact_mod_cast hdeg
  let score : Fin k → Fin n → ℝ := fun _ u ↦ if u ∈ H then 1 else 0
  have hscore : ∀ (i : Fin k) (u : Fin n), u ∈ (singleNeighborPMF A v hdeg).support →
      score i u ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ u _
    by_cases hu : u ∈ H <;> simp [score, hu]
  let μ' : ℝ := (1 + δ₁) * (l * (k : ℝ) / (G.degree v : ℝ))
  let δ' : ℝ := δ₁ / (1 + δ₁)
  have hmean : μ' ≤ ∑ i : Fin k, ∑ u : Fin n,
      (singleNeighborPMF A v hdeg u).toReal * score i u := by
    simp_rw [score, sum_singleNeighborPMF_indicator hA H v hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (1 + δ₁) * l * (k : ℝ) ≤ (inducedDeg G H v : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
    have hdiv := div_le_div_of_nonneg_right hmul hdeg_pos.le
    calc μ' = (1 + δ₁) * l * (k : ℝ) / (G.degree v : ℝ) := by ring
      _ ≤ (inducedDeg G H v : ℝ) * (k : ℝ) / (G.degree v : ℝ) := hdiv
      _ = (k : ℝ) * ((inducedDeg G H v : ℝ) / (G.degree v : ℝ)) := by ring
  have hδ'_nonneg : 0 ≤ δ' := by positivity
  have hsub_event :
      {S : Fin k → Fin n | (sampledInCount S H : ℝ) < l * (k : ℝ) / (G.degree v : ℝ)} ⊆
      {S : Fin k → Fin n | ∑ i : Fin k, score i (S i) ≤ (1 - δ') * μ'} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have hsum : ∑ i : Fin k, score i (S i) = (sampledInCount S H : ℝ) :=
      (sampledInCount_cast_eq_sum S H).symm
    have hthr : (1 - δ') * μ' = l * (k : ℝ) / (G.degree v : ℝ) := by
      have h1 : (0 : ℝ) < 1 + δ₁ := by linarith
      dsimp only [δ', μ']
      field_simp
      ring
    linarith
  have hmono : ((vertexSamplePMF A v k hdeg).toOuterMeasure
        {S : Fin k → Fin n | (sampledInCount S H : ℝ) < l * (k : ℝ) / (G.degree v : ℝ)}).toReal ≤
      ((vertexSamplePMF A v k hdeg).toOuterMeasure
        {S : Fin k → Fin n | ∑ i : Fin k, score i (S i) ≤ (1 - δ') * μ'}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub_event)
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (fun _ : Fin k ↦ singleNeighborPMF A v hdeg) score hscore hmean hδ'_nonneg
  refine hmono.trans (hch.trans (Real.exp_le_exp.mpr ?_))
  have h1 : (0 : ℝ) < 1 + δ₁ := by linarith
  have hlp : l * p ≤ l * (k : ℝ) / (G.degree v : ℝ) := by
    rw [le_div_iff₀ hdeg_pos]
    nlinarith
  have hexp_eq : δ' ^ 2 * μ' / 2 = δ₁ ^ 2 * (l * (k : ℝ) / (G.degree v : ℝ)) / (2 * (1 + δ₁)) := by
    dsimp only [δ', μ']
    field_simp
  rw [hexp_eq, neg_le_neg_iff]
  have hnum : δ₁ ^ 2 * (l * p) ≤ δ₁ ^ 2 * (l * (k : ℝ) / (G.degree v : ℝ)) :=
    mul_le_mul_of_nonneg_left hlp (sq_nonneg δ₁)
  have hdiv := div_le_div_of_nonneg_right hnum (show (0 : ℝ) ≤ 2 * (1 + δ₁) by linarith)
  simpa only [mul_assoc] using hdiv

/-- **Chernoff upper tail (`main.tex:300-303`, `309`, `311`)**: if `d_H(v) < l / (1 + δ₂)` and
`k ≥ p * deg(v)`, then
`Pr[t_H(v) ≥ l * k / deg(v)] ≤ exp(-(δ₂^2 * l * p) / ((1 + δ₂) * (2 + δ₂)))`. -/
theorem chernoff_upper_tail {n k : ℕ} {A : IncidenceListGraph n}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : A.Represents G)
    {H : Finset (Fin n)} {v : Fin n} (hdeg : 0 < A.degQuery v)
    {l p δ₂ : ℝ} (hl : 0 < l) (hδ₂ : 0 < δ₂)
    (hk : p * (G.degree v : ℝ) ≤ (k : ℝ))
    (hd : (inducedDeg G H v : ℝ) < l / (1 + δ₂)) :
    ((vertexSamplePMF A v k hdeg).toOuterMeasure
        {S : Fin k → Fin n | l * (k : ℝ) / (G.degree v : ℝ) ≤ (sampledInCount S H : ℝ)}).toReal ≤
      Real.exp (-(δ₂ ^ 2 * l * p / ((1 + δ₂) * (2 + δ₂)))) := by
  have hdeg_pos : (0 : ℝ) < (G.degree v : ℝ) := by
    rw [← hA.degQuery_eq_degree v]; exact_mod_cast hdeg
  let score : Fin k → Fin n → ℝ := fun _ u ↦ if u ∈ H then 1 else 0
  have hscore : ∀ (i : Fin k) (u : Fin n), u ∈ (singleNeighborPMF A v hdeg).support →
      score i u ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ u _
    by_cases hu : u ∈ H <;> simp [score, hu]
  let μ' : ℝ := (l / (1 + δ₂)) * ((k : ℝ) / (G.degree v : ℝ))
  have hmean : ∑ i : Fin k, ∑ u : Fin n,
      (singleNeighborPMF A v hdeg u).toReal * score i u ≤ μ' := by
    simp_rw [score, sum_singleNeighborPMF_indicator hA H v hdeg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (inducedDeg G H v : ℝ) * (k : ℝ) ≤ (l / (1 + δ₂)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg k)
    have hdiv := div_le_div_of_nonneg_right hmul hdeg_pos.le
    calc (k : ℝ) * ((inducedDeg G H v : ℝ) / (G.degree v : ℝ))
        = (inducedDeg G H v : ℝ) * (k : ℝ) / (G.degree v : ℝ) := by ring
      _ ≤ (l / (1 + δ₂)) * (k : ℝ) / (G.degree v : ℝ) := hdiv
      _ = μ' := by dsimp only [μ']; ring
  have hsub_event :
      {S : Fin k → Fin n | l * (k : ℝ) / (G.degree v : ℝ) ≤ (sampledInCount S H : ℝ)} ⊆
      {S : Fin k → Fin n | (1 + δ₂) * μ' ≤ ∑ i : Fin k, score i (S i)} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    have hsum : ∑ i : Fin k, score i (S i) = (sampledInCount S H : ℝ) :=
      (sampledInCount_cast_eq_sum S H).symm
    have hthr : (1 + δ₂) * μ' = l * (k : ℝ) / (G.degree v : ℝ) := by
      have h1 : (0 : ℝ) < 1 + δ₂ := by linarith
      dsimp only [μ']
      field_simp
    linarith
  have hmono : ((vertexSamplePMF A v k hdeg).toOuterMeasure
        {S : Fin k → Fin n | l * (k : ℝ) / (G.degree v : ℝ) ≤ (sampledInCount S H : ℝ)}).toReal ≤
      ((vertexSamplePMF A v k hdeg).toOuterMeasure
        {S : Fin k → Fin n | (1 + δ₂) * μ' ≤ ∑ i : Fin k, score i (S i)}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub_event)
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
    (fun _ : Fin k ↦ singleNeighborPMF A v hdeg) score hscore hmean hδ₂.le
  refine hmono.trans (hch.trans (Real.exp_le_exp.mpr ?_))
  have h1 : (0 : ℝ) < 1 + δ₂ := by linarith
  have h2 : (0 : ℝ) < 2 + δ₂ := by linarith
  have hlp : l * p ≤ l * (k : ℝ) / (G.degree v : ℝ) := by
    rw [le_div_iff₀ hdeg_pos]
    nlinarith
  have hexp_eq : δ₂ ^ 2 * μ' / (2 + δ₂) =
      δ₂ ^ 2 * (l * (k : ℝ) / (G.degree v : ℝ)) / ((1 + δ₂) * (2 + δ₂)) := by
    dsimp only [μ']
    field_simp
  rw [hexp_eq, neg_le_neg_iff]
  have hnum : δ₂ ^ 2 * (l * p) ≤ δ₂ ^ 2 * (l * (k : ℝ) / (G.degree v : ℝ)) :=
    mul_le_mul_of_nonneg_left hlp (sq_nonneg δ₂)
  have hdiv := div_le_div_of_nonneg_right hnum (mul_pos h1 h2).le
  simpa only [mul_assoc] using hdiv

/-- **Exponent comparison (`main.tex:311`)**: setting `δ₂ = (3/2) * δ₁` for `0 < δ₁ ≤ 1` makes the
upper-tail Chernoff bound at most the lower-tail Chernoff bound. -/
theorem exp_upper_tail_le_lower_tail {δ₁ lp : ℝ} (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ ≤ 1) (hlp : 0 ≤ lp) :
    Real.exp (-(((3 / 2 : ℝ) * δ₁) ^ 2 * lp / ((1 + (3 / 2 : ℝ) * δ₁) * (2 + (3 / 2 : ℝ) * δ₁)))) ≤
      Real.exp (-(δ₁ ^ 2 * lp / (2 * (1 + δ₁)))) := by
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have hden1 : (0 : ℝ) < 2 * (1 + δ₁) := by linarith
  have hden2 : (0 : ℝ) < (1 + (3 / 2 : ℝ) * δ₁) * (2 + (3 / 2 : ℝ) * δ₁) := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hpoly : (1 + (3 / 2 : ℝ) * δ₁) * (2 + (3 / 2 : ℝ) * δ₁) ≤
      (9 / 4 : ℝ) * (2 * (1 + δ₁)) := by nlinarith
  have hmul : δ₁ ^ 2 * lp * ((1 + (3 / 2 : ℝ) * δ₁) * (2 + (3 / 2 : ℝ) * δ₁)) ≤
      δ₁ ^ 2 * lp * ((9 / 4 : ℝ) * (2 * (1 + δ₁))) :=
    mul_le_mul_of_nonneg_left hpoly (by positivity)
  linarith [show ((3 / 2 : ℝ) * δ₁) ^ 2 * lp * (2 * (1 + δ₁)) =
      δ₁ ^ 2 * lp * ((9 / 4 : ℝ) * (2 * (1 + δ₁))) by ring]

/-- **Exact failure-probability calibration (`main.tex:313`)**: with `l * p = lpProduct n ε c`,
the single-vertex, single-iteration Chernoff failure bound equals
`1 / (n^(1 + c) * log_{1 + ε₁} n)`. -/
theorem exp_lpProduct_eq {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (-((eps1 ε) ^ 2 * lpProduct n ε c / (2 * (1 + eps1 ε)))) =
      1 / ((n : ℝ) ^ (1 + c) * logbBase n ε) := by
  have he : 0 < eps1 ε := eps1_pos hε0
  have h1 : 0 < 1 + eps1 ε := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogb_pos : 0 < logbBase n ε := lt_trans zero_lt_one (one_lt_logbBase hn hε0 hε1)
  have hexp_simp : -((eps1 ε) ^ 2 * lpProduct n ε c / (2 * (1 + eps1 ε))) =
      -((1 + c) * Real.log (n : ℝ) + Real.log (logbBase n ε)) := by
    rw [lpProduct]
    field_simp
  rw [hexp_simp, Real.exp_neg, Real.exp_add, Real.exp_log hlogb_pos, one_div]
  congr 1
  rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]

/-- Union bound arithmetic over all `maxIters n ε c` iterations and all `n` vertices
(`main.tex:313`). -/
theorem union_bound_iters_mul_n_le {n : ℕ} {ε c : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 ≤ c) :
    (maxIters n ε c : ℝ) * ((n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε))) ≤
      1 / (n : ℝ) ^ c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogb_pos : 0 < logbBase n ε := lt_trans zero_lt_one (one_lt_logbBase hn hε0 hε1)
  have hJ : (maxIters n ε c : ℝ) ≤ logbBase n ε := (maxIters_lt_logbBase hn hε0 hε1 hc).le
  have hrpow : (n : ℝ) ^ (1 + c) = (n : ℝ) * (n : ℝ) ^ c := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  calc (maxIters n ε c : ℝ) * ((n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε)))
      ≤ logbBase n ε * ((n : ℝ) * (1 / ((n : ℝ) ^ (1 + c) * logbBase n ε))) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = 1 / (n : ℝ) ^ c := by
        rw [hrpow]
        have hnc : (0 : ℝ) < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn_pos c
        field_simp

end ChernoffCalibration

end Papers.arxiv_2211_04627
