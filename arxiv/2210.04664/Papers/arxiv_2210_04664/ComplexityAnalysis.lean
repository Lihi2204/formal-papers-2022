module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxiang Guo, "Depth-First Grover Search
   Algorithm on Hybrid Quantum-Classical Computer", arXiv:2210.04664,
   https://arxiv.org/abs/2210.04664. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity and Correctness Analysis of Depth-First Grover Search (DFGS)

This module formalizes Section 3.3 ("Analysis on Performance: Time complexity and Correctness",
Equations (5)–(9), `main.tex:236-283`) of Haoxiang Guo, *Depth-First Grover Search Algorithm on
Hybrid Quantum-Classical Computer* (`arXiv:2210.04664`).

## Main definitions

* `Papers.arxiv_2210_04664.partialGroverCost`: single Partial Grover Search query cost
  `√(N / p^k) − √(N / p^(k + 1))` at recursion depth `k` (`main.tex:240`).
* `Papers.arxiv_2210_04664.dfgsQueryCost`: general DFGS query complexity sum of Equation (6)
  (`main.tex:246`).
* `Papers.arxiv_2210_04664.emptyBlockIndicator`, `Papers.arxiv_2210_04664.numEmptyBlocks`,
  `Papers.arxiv_2210_04664.numOccupiedBlocks`, `Papers.arxiv_2210_04664.uniformExpectation`:
  finite probability space model for Equation (7) (`main.tex:249-261`).
* `Papers.arxiv_2210_04664.expectedOccupied`: expected non-empty block count
  `α_k = p^k (1 − (1 − p^{-k})^m)` (`main.tex:261`).
* `Papers.arxiv_2210_04664.dfgsAvgQueryCost`: average-case DFGS complexity sum of Equation (8)
  (`main.tex:263`).
* `Papers.arxiv_2210_04664.layerFailureLimit`,
  `Papers.arxiv_2210_04664.adjustedLayerCostCoeff`,
  `Papers.arxiv_2210_04664.dfgsModifiedAvgQueryCost`: Section 3.3.2 failure-tolerant parameters
  `q_k = ⌈ν / (k + 1)⌉` and `α'_k = α_k + q_k` (`main.tex:278-282`).

## Main results

* `Papers.arxiv_2210_04664.recursionDepth_iff` and
  `Papers.arxiv_2210_04664.recursionDepth_nat`: Equation (5),
  `N / p^λ = p ↔ λ = log N / log p − 1`.
* `Papers.arxiv_2210_04664.dfgsQueryCost_singleSolution`: exact single-solution complexity `√N`.
* `Papers.arxiv_2210_04664.dfgsQueryCost_allSolutions_eq`,
  `Papers.arxiv_2210_04664.dfgsQueryCost_allSolutions_le`,
  `Papers.arxiv_2210_04664.dfgsAllSolutionsLeafCost_bounds`, and
  `Papers.arxiv_2210_04664.dfgsAllSolutionsLeafCost_lt_naiveGrover`: exact all-solutions
  closed forms, `Θ(√p · N)` bounds, and strict improvement over naive `N√N` multi-solution Grover.
* `Papers.arxiv_2210_04664.expected_numEmptyBlocks_eq_sum`,
  `Papers.arxiv_2210_04664.expected_emptyBlockIndicator`,
  `Papers.arxiv_2210_04664.expected_numEmptyBlocks`, and
  `Papers.arxiv_2210_04664.expected_numOccupiedBlocks`: Equation (7) expectation identities over
  the uniform finite probability space `Fin m → Fin N`.
* `Papers.arxiv_2210_04664.bernoulli_occupied_bound`,
  `Papers.arxiv_2210_04664.dfgsAvgQueryCost_le_eq9`, and
  `Papers.arxiv_2210_04664.dfgsAvgQueryCost_le`: Equations (8)–(9) via Bernoulli's inequality,
  establishing `dfgsAvgQueryCost N p λ m ≤ m√N` and `O(m√N)` asymptotics.
* `Papers.arxiv_2210_04664.adjustedLayerCostCoeff_le`,
  `Papers.arxiv_2210_04664.dfgsModifiedAvgQueryCost_le`, and
  `Papers.arxiv_2210_04664.prematureTerminationProb_le`: Section 3.3.2 `O((m + ν)√N)` bound and
  strict reduction of premature termination probability.
-/

public section

namespace Papers.arxiv_2210_04664

open Finset

/-! ### Equation (5): Maximum Recursion Depth `λ = log N / log p − 1` -/

/-- **Equation (5) (`main.tex:241-243`)**: for `N > 0` and `p > 1`, the maximum recursion depth
`λ : ℝ` satisfies `N / p^λ = p` if and only if `λ = log N / log p − 1`. -/
theorem recursionDepth_iff {N p lam : ℝ} (hN : 0 < N) (hp : 1 < p) :
    N / p ^ lam = p ↔ lam = Real.log N / Real.log p - 1 := by
  have hp0 : 0 < p := by linarith
  have hlogp : Real.log p ≠ 0 := ne_of_gt (Real.log_pos hp)
  have hpowpos : 0 < p ^ lam := Real.rpow_pos_of_pos hp0 lam
  constructor
  · intro h
    have hmul : N = p ^ (lam + 1) := by
      have h1 : N = p * p ^ lam := (div_eq_iff hpowpos.ne').mp h
      rw [h1, Real.rpow_add hp0, Real.rpow_one, mul_comm]
    have hlog : Real.log N = (lam + 1) * Real.log p := by
      rw [hmul, Real.log_rpow hp0]
    field_simp [hlogp]
    linarith
  · intro h
    have hlam1 : lam + 1 = Real.log N / Real.log p := by linarith
    have hpow : p ^ (lam + 1) = N := by
      rw [hlam1, Real.rpow_def_of_pos hp0]
      have hsimp : Real.log p * (Real.log N / Real.log p) = Real.log N :=
        mul_div_cancel₀ (Real.log N) hlogp
      rw [hsimp, Real.exp_log hN]
    rw [Real.rpow_add hp0, Real.rpow_one] at hpow
    rw [div_eq_iff hpowpos.ne', mul_comm]
    exact hpow.symm

/-- Natural-number specialization of Equation (5): when `N = p ^ (λ + 1)` with `p ≥ 2`,
`N / p^λ = p` and `λ = log N / log p − 1`. -/
theorem recursionDepth_nat {p lam : ℕ} (hp : 2 ≤ p) :
    ((p ^ (lam + 1) : ℕ) : ℝ) / (p : ℝ) ^ lam = (p : ℝ) ∧
      (lam : ℝ) = Real.log ((p ^ (lam + 1) : ℕ) : ℝ) / Real.log (p : ℝ) - 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hN : (0 : ℝ) < ((p ^ (lam + 1) : ℕ) : ℝ) := by positivity
  have hdiv : ((p ^ (lam + 1) : ℕ) : ℝ) / (p : ℝ) ^ lam = (p : ℝ) := by
    push_cast
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero lam hp0.ne')]
  refine ⟨hdiv, ?_⟩
  have hiff := recursionDepth_iff hN hp1 (lam := (lam : ℝ))
  rw [Real.rpow_natCast] at hiff
  exact hiff.mp hdiv

/-! ### Equation (6): General DFGS Query Complexity, Single-Solution and All-Solutions Cases -/

/-- Query cost of one Partial Grover Search at recursion depth `k` (`main.tex:240`):
`√(N / p^k) − √(N / p^(k + 1))`. -/
noncomputable def partialGroverCost (N p : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (N / p ^ k) - Real.sqrt (N / p ^ (k + 1))

/-- **Equation (6) (`main.tex:246`)**: general DFGS query complexity with `α k` partial searches
at depth `k < λ` and `α λ` leaf Grover searches at depth `λ`. -/
noncomputable def dfgsQueryCost (N p : ℝ) (lam : ℕ) (α : ℕ → ℝ) : ℝ :=
  (∑ k ∈ range lam, α k * partialGroverCost N p k) + α lam * Real.sqrt (N / p ^ lam)

/-- Each Partial Grover Search cost is nonnegative when `N ≥ 0` and `p ≥ 1`. -/
theorem partialGroverCost_nonneg {N p : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (k : ℕ) :
    0 ≤ partialGroverCost N p k := by
  unfold partialGroverCost
  rw [sub_nonneg]
  refine Real.sqrt_le_sqrt ?_
  have hp0 : 0 < p := by linarith
  have hpow_le : p ^ k ≤ p ^ (k + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg hp0.le k) hp
  exact div_le_div_of_nonneg_left hN (pow_pos hp0 k) hpow_le

/-- Exact telescoping identity for `partialGroverCost`:
`∑_{k=0}^{λ-1} (√(N / p^k) − √(N / p^(k+1))) + √(N / p^λ) = √N`. -/
theorem sum_partialGroverCost (N p : ℝ) (lam : ℕ) :
    (∑ k ∈ range lam, partialGroverCost N p k) + Real.sqrt (N / p ^ lam) = Real.sqrt N := by
  induction lam with
  | zero =>
    simp
  | succ lam ih =>
    rw [Finset.sum_range_succ, partialGroverCost]
    linarith

/-- **Single-solution complexity (`main.tex:248`)**: when `α_k = 1` for every layer `k`,
the DFGS query cost equals `√N` identically. -/
theorem dfgsQueryCost_singleSolution (N p : ℝ) (lam : ℕ) :
    dfgsQueryCost N p lam (fun _ ↦ 1) = Real.sqrt N := by
  unfold dfgsQueryCost
  simp only [one_mul]
  exact sum_partialGroverCost N p lam

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) :
    ∀ k : ℕ, Real.sqrt (x ^ k) = Real.sqrt x ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), sqrt_pow_eq hx k]

/-- Closed-form geometric sum for the all-solutions internal layers (`α_k = p^k`):
`∑_{k=0}^{λ-1} p^k (√(N / p^k) − √(N / p^(k+1))) = √(N / p) · ((√p)^λ − 1)`. -/
theorem sum_pow_mul_partialGroverCost {N p : ℝ} (hN : 0 ≤ N) (hp : 1 < p) (lam : ℕ) :
    ∑ k ∈ range lam, p ^ k * partialGroverCost N p k =
      Real.sqrt (N / p) * ((Real.sqrt p) ^ lam - 1) := by
  have hp0 : 0 < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hterm : ∀ k : ℕ,
      p ^ k * partialGroverCost N p k =
        Real.sqrt (N / p) * ((Real.sqrt p) ^ (k + 1) - (Real.sqrt p) ^ k) := by
    intro k
    unfold partialGroverCost
    have hsqk : Real.sqrt (p ^ k) = (Real.sqrt p) ^ k := sqrt_pow_eq hp0.le k
    have hsqk1 : Real.sqrt (p ^ (k + 1)) = (Real.sqrt p) ^ (k + 1) :=
      sqrt_pow_eq hp0.le (k + 1)
    have hpk : p ^ k = (Real.sqrt p) ^ k * (Real.sqrt p) ^ k := by
      rw [← mul_pow, ← sq, hsp_sq]
    rw [Real.sqrt_div hN, Real.sqrt_div hN, Real.sqrt_div hN, hsqk, hsqk1, hpk]
    have hpow_ne : (Real.sqrt p) ^ k ≠ 0 := pow_ne_zero k hsp.ne'
    have hsp_ne : Real.sqrt p ≠ 0 := hsp.ne'
    rw [pow_succ]
    field_simp [hpow_ne, hsp_ne]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  induction lam with
  | zero => simp
  | succ lam ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- **All-solutions closed form of Equation (6) (`main.tex:248`)**: when `α_k = p^k` and
`N = p^(λ + 1)` with `p > 1`,
`dfgsQueryCost N p λ (fun k ↦ p^k) = N · (1 / √p + 1 / p) − √(N / p)`. -/
theorem dfgsQueryCost_allSolutions_eq {p : ℝ} (hp : 1 < p) (lam : ℕ) :
    dfgsQueryCost (p ^ (lam + 1)) p lam (fun k ↦ p ^ k) =
      p ^ (lam + 1) * (1 / Real.sqrt p + 1 / p) - Real.sqrt (p ^ (lam + 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hN : 0 ≤ p ^ (lam + 1) := pow_nonneg hp0.le (lam + 1)
  unfold dfgsQueryCost
  rw [sum_pow_mul_partialGroverCost hN hp lam]
  have hdiv1 : p ^ (lam + 1) / p = p ^ lam := by
    rw [pow_succ, mul_div_cancel_right₀ _ hp0.ne']
  have hdiv2 : p ^ (lam + 1) / p ^ lam = p := by
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero lam hp0.ne')]
  have hsqrt_pow : Real.sqrt (p ^ lam) = (Real.sqrt p) ^ lam := sqrt_pow_eq hp0.le lam
  have hmul : (Real.sqrt p) ^ lam * (Real.sqrt p) ^ lam = p ^ lam := by
    rw [← mul_pow, ← sq, Real.sq_sqrt hp0.le]
  rw [hdiv1, hdiv2, hsqrt_pow]
  have h1 : (Real.sqrt p) ^ lam * ((Real.sqrt p) ^ lam - 1) = p ^ lam - (Real.sqrt p) ^ lam := by
    rw [mul_sub, hmul, mul_one]
  rw [h1, pow_succ]
  field_simp [hp0.ne', hsp.ne']
  have hsp_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  nlinarith [hsp_sq]

/-- **All-solutions upper bound for Equation (6)**: for `p ≥ 2` and `N = p^(λ + 1)`,
`dfgsQueryCost N p λ (fun k ↦ p^k) ≤ √p · N`. -/
theorem dfgsQueryCost_allSolutions_le {p : ℝ} (hp : 2 ≤ p) (lam : ℕ) :
    dfgsQueryCost (p ^ (lam + 1)) p lam (fun k ↦ p ^ k) ≤ Real.sqrt p * p ^ (lam + 1) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hN : 0 ≤ p ^ (lam + 1) := pow_nonneg hp0.le (lam + 1)
  rw [dfgsQueryCost_allSolutions_eq hp1 lam]
  have hcoeff : 1 / Real.sqrt p + 1 / p ≤ Real.sqrt p := by
    rw [div_add_div _ _ hsp.ne' hp0.ne', div_le_iff₀ (mul_pos hsp hp0)]
    have hsp_sq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
    have hge1 : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [hsp_sq, hge1]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (p ^ (lam + 1) / p) := Real.sqrt_nonneg _
  nlinarith

/-- All-solutions total query cost when all `N` solutions are extracted one by one at the leaf
layer (cost `N · √(N / p^λ) = N√p`), matching Equation (8) at `m = N`. -/
noncomputable def dfgsAllSolutionsLeafCost (N p : ℝ) (lam : ℕ) : ℝ :=
  (∑ k ∈ range lam, p ^ k * partialGroverCost N p k) + N * Real.sqrt (N / p ^ lam)

/-- Exact closed form for `dfgsAllSolutionsLeafCost` when `N = p^(λ + 1)` and `p > 1`:
`N · (√p + 1 / p) − √(N / p)`. -/
theorem dfgsAllSolutionsLeafCost_eq {p : ℝ} (hp : 1 < p) (lam : ℕ) :
    dfgsAllSolutionsLeafCost (p ^ (lam + 1)) p lam =
      p ^ (lam + 1) * (Real.sqrt p + 1 / p) - Real.sqrt (p ^ (lam + 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hN : 0 ≤ p ^ (lam + 1) := pow_nonneg hp0.le (lam + 1)
  unfold dfgsAllSolutionsLeafCost
  rw [sum_pow_mul_partialGroverCost hN hp lam]
  have hdiv1 : p ^ (lam + 1) / p = p ^ lam := by
    rw [pow_succ, mul_div_cancel_right₀ _ hp0.ne']
  have hdiv2 : p ^ (lam + 1) / p ^ lam = p := by
    rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero lam hp0.ne')]
  have hsqrt_pow : Real.sqrt (p ^ lam) = (Real.sqrt p) ^ lam := sqrt_pow_eq hp0.le lam
  have hmul : (Real.sqrt p) ^ lam * (Real.sqrt p) ^ lam = p ^ lam := by
    rw [← mul_pow, ← sq, Real.sq_sqrt hp0.le]
  rw [hdiv1, hdiv2, hsqrt_pow]
  have h1 : (Real.sqrt p) ^ lam * ((Real.sqrt p) ^ lam - 1) = p ^ lam - (Real.sqrt p) ^ lam := by
    rw [mul_sub, hmul, mul_one]
  rw [h1, pow_succ]
  field_simp [hp0.ne']
  ring

/-- **Tight `Θ(√p · N)` bounds for the all-solutions case (`main.tex:74, 248`)**:
for `p > 1` and `N = p^(λ + 1)`,
`√p · N ≤ dfgsAllSolutionsLeafCost N p λ ≤ (√p + 1) · N`. -/
theorem dfgsAllSolutionsLeafCost_bounds {p : ℝ} (hp : 1 < p) (lam : ℕ) :
    Real.sqrt p * p ^ (lam + 1) ≤ dfgsAllSolutionsLeafCost (p ^ (lam + 1)) p lam ∧
      dfgsAllSolutionsLeafCost (p ^ (lam + 1)) p lam ≤ (Real.sqrt p + 1) * p ^ (lam + 1) := by
  have hp0 : 0 < p := by linarith
  have hN : 0 ≤ p ^ (lam + 1) := pow_nonneg hp0.le (lam + 1)
  have hsp : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp.le
  rw [dfgsAllSolutionsLeafCost_eq hp lam]
  have hdiv1 : p ^ (lam + 1) / p = p ^ lam := by
    rw [pow_succ, mul_div_cancel_right₀ _ hp0.ne']
  rw [hdiv1]
  have hsq_le : Real.sqrt (p ^ lam) ≤ p ^ lam := by
    have h1 : (1 : ℝ) ≤ p ^ lam := one_le_pow₀ hp.le
    calc Real.sqrt (p ^ lam) ≤ Real.sqrt ((p ^ lam) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = p ^ lam := Real.sqrt_sq (by positivity)
  have hinv_le : 1 / p ≤ 1 := by
    rw [div_le_one hp0]
    exact hp.le
  have hplam : p ^ (lam + 1) * (1 / p) = p ^ lam := by
    rw [pow_succ]
    field_simp [hp0.ne']
  constructor
  · have hstep : p ^ (lam + 1) * (Real.sqrt p + 1 / p) =
        Real.sqrt p * p ^ (lam + 1) + p ^ lam := by
      rw [mul_add, hplam, mul_comm (p ^ (lam + 1)) (Real.sqrt p)]
    linarith
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (p ^ lam) := Real.sqrt_nonneg _
    nlinarith

/-- **Strict superiority over naive multi-solution Grover (`main.tex:74, 157, 272`)**:
for every `p ≥ 2` and `λ ≥ 1` (`N = p^(λ + 1)`), the all-solutions DFGS cost is strictly smaller
than naive multi-solution Grover's `N√N`. -/
theorem dfgsAllSolutionsLeafCost_lt_naiveGrover {p : ℝ} (hp : 2 ≤ p) {lam : ℕ} (hlam : 1 ≤ lam) :
    dfgsAllSolutionsLeafCost (p ^ (lam + 1)) p lam <
      p ^ (lam + 1) * Real.sqrt (p ^ (lam + 1)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hNpos : 0 < p ^ (lam + 1) := pow_pos hp0 (lam + 1)
  rw [dfgsAllSolutionsLeafCost_eq hp1 lam]
  have hsqrtN_ge : p ≤ Real.sqrt (p ^ (lam + 1)) := by
    rw [Real.le_sqrt hp0.le hNpos.le]
    have hle : 2 ≤ lam + 1 := by omega
    exact pow_le_pow_right₀ hp1.le hle
  have hsp_lt : Real.sqrt p + 1 / p < p := by
    have h1 : Real.sqrt p < p - 1 / p := by
      have hrhs : 0 < p - 1 / p := by
        have : 1 / p ≤ 1 := (div_le_one hp0).mpr hp1.le
        linarith
      rw [Real.sqrt_lt' hrhs]
      have hdiff : (p - 1 / p) ^ 2 - p = (p - 2) * (p + 1) + 1 / p ^ 2 := by
        field_simp [hp0.ne']
        ring
      have hpos1 : 0 ≤ (p - 2) * (p + 1) := by nlinarith
      have hpos2 : 0 < 1 / p ^ 2 := by positivity
      linarith
    linarith
  have hsqrt_pos : 0 < Real.sqrt (p ^ (lam + 1) / p) :=
    Real.sqrt_pos.mpr (div_pos hNpos hp0)
  nlinarith

/-! ### Equation (7): Finite Probability Space Model and Expected Empty/Occupied Blocks -/

/-- Uniform probability mass function on a nonempty finite sample space `Ω`. -/
noncomputable def uniformPMF (Ω : Type*) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ : Ω ↦ ((Fintype.card Ω : ENNReal)⁻¹)) <| by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard0 : (Fintype.card Ω : ENNReal) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    exact ENNReal.mul_inv_cancel hcard0 (ENNReal.natCast_ne_top _)

/-- Uniform expectation of a real random variable on a finite sample space `Ω`. -/
noncomputable def uniformExpectation {Ω : Type*} [Fintype Ω] (Z : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, Z ω) / (Fintype.card Ω : ℝ)

/-- `uniformExpectation` coincides with expectation against `uniformPMF Ω`. -/
theorem uniformExpectation_eq_pmf_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℝ) :
    uniformExpectation Z = ∑ ω : Ω, (uniformPMF Ω ω).toReal * Z ω := by
  unfold uniformExpectation uniformPMF
  simp only [PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [div_eq_inv_mul, Finset.mul_sum]

/-- Indicator random variable `x_i` (`main.tex:250-256`): equals `1` if block `i` (of size `B`)
contains none of the `m` placed solutions `ω : Fin m → Fin N`, and `0` otherwise. -/
def emptyBlockIndicator {N m p k : ℕ} (B : ℕ) (i : Fin (p ^ k)) (ω : Fin m → Fin N) : ℝ :=
  if ∀ j : Fin m, (ω j).val / B ≠ i.val then 1 else 0

/-- Total number `X = ∑_i x_i` of blocks on layer `k` containing no solutions (`main.tex:257`). -/
def numEmptyBlocks {N m : ℕ} (B p k : ℕ) (ω : Fin m → Fin N) : ℝ :=
  ∑ i : Fin (p ^ k), emptyBlockIndicator B i ω

/-- Total number `p^k − X` of blocks on layer `k` containing at least one solution
(`main.tex:261`). -/
def numOccupiedBlocks {N m : ℕ} (B p k : ℕ) (ω : Fin m → Fin N) : ℝ :=
  ((p ^ k : ℕ) : ℝ) - numEmptyBlocks B p k ω

/-- **Equation (7) (`main.tex:258-260`)**: linearity of expectation
`E(X) = E(∑_i x_i) = ∑_i E(x_i)`. -/
theorem expected_numEmptyBlocks_eq_sum {N m : ℕ} (B p k : ℕ) :
    uniformExpectation (numEmptyBlocks (N := N) (m := m) B p k) =
      ∑ i : Fin (p ^ k), uniformExpectation (emptyBlockIndicator (N := N) (m := m) B i) := by
  unfold uniformExpectation numEmptyBlocks
  rw [Finset.sum_comm, Finset.sum_div]

/-- Exact single-block emptiness probability (`main.tex:261`): when `N = p^k · B` with
`p > 0, B > 0`, `E(x_i) = (1 − p^{-k})^m`. -/
theorem expected_emptyBlockIndicator {m p k B : ℕ} (hp : 0 < p) (hB : 0 < B)
    (i : Fin (p ^ k)) :
    uniformExpectation (emptyBlockIndicator (N := p ^ k * B) (m := m) B i) =
      (1 - ((p : ℝ) ^ k)⁻¹) ^ m := by
  set N := p ^ k * B with hN_def
  have hpk : 0 < p ^ k := Nat.pow_pos hp
  have hNpos : 0 < N := Nat.mul_pos hpk hB
  let S : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ x.val / B ≠ i.val
  have hcardS : S.card = (p ^ k - 1) * B := by
    have hcomp : (Finset.univ.filter fun x : Fin N ↦ x.val / B = i.val).card = B := by
      have hlt (j : Fin B) : i.val * B + j.val < N := by
        have h1 : (i.val + 1) * B ≤ p ^ k * B := Nat.mul_le_mul_right B i.isLt
        have h2 : i.val * B + j.val < (i.val + 1) * B := by
          rw [Nat.succ_mul]
          exact Nat.add_lt_add_left j.isLt _
        exact lt_of_lt_of_le h2 h1
      let emb : Fin B ↪ Fin N :=
        ⟨fun j ↦ ⟨i.val * B + j.val, hlt j⟩, fun a b heq ↦ by
          have hv : i.val * B + a.val = i.val * B + b.val := congrArg Fin.val heq
          exact Fin.ext (by omega)⟩
      have hmap : (Finset.univ.filter fun x : Fin N ↦ x.val / B = i.val) =
          (Finset.univ : Finset (Fin B)).map emb := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_map]
        constructor
        · intro hx
          refine ⟨⟨x.val % B, Nat.mod_lt _ hB⟩, ?_⟩
          apply Fin.ext
          have hdm := Nat.div_add_mod x.val B
          rw [hx, mul_comm] at hdm
          exact hdm
        · rintro ⟨j, rfl⟩
          change (i.val * B + j.val) / B = i.val
          rw [Nat.mul_comm i.val B, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hsum := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x : Fin N ↦ x.val / B = i.val) (Finset.univ : Finset (Fin N)))
    rw [Finset.card_univ, Fintype.card_fin, hcomp] at hsum
    have heq : S = Finset.univ \ (Finset.univ.filter fun x : Fin N ↦ x.val / B = i.val) := by
      ext x
      simp [S]
    rw [heq]
    have hsub : (p ^ k - 1) * B = N - B := by
      rw [Nat.sub_mul, one_mul, hN_def]
    omega
  have hgood :
      (Finset.univ.filter fun ω : Fin m → Fin N ↦ ∀ j : Fin m, (ω j).val / B ≠ i.val).card =
        S.card ^ m := by
    have heq : (Finset.univ.filter fun ω : Fin m → Fin N ↦ ∀ j : Fin m, (ω j).val / B ≠ i.val) =
        Fintype.piFinset (fun _ : Fin m ↦ S) := by
      ext ω
      simp [S, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold uniformExpectation emptyBlockIndicator
  rw [Finset.sum_boole, hgood, hcardS, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hp) k
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hsub_cast : (((p ^ k - 1) * B : ℕ) : ℝ) = ((p : ℝ) ^ k - 1) * (B : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt hpk), Nat.cast_pow, Nat.cast_one]
  rw [Nat.cast_pow, Nat.cast_pow, hsub_cast, hN_def, Nat.cast_mul, Nat.cast_pow, ← div_pow]
  congr 1
  field_simp [hpk_pos.ne', hB_pos.ne']

/-- **Expected number of empty blocks (`main.tex:261`)**:
`E(X) = p^k · (1 − p^{-k})^m`. -/
theorem expected_numEmptyBlocks {m p k B : ℕ} (hp : 0 < p) (hB : 0 < B) :
    uniformExpectation (numEmptyBlocks (N := p ^ k * B) (m := m) B p k) =
      (p : ℝ) ^ k * (1 - ((p : ℝ) ^ k)⁻¹) ^ m := by
  rw [expected_numEmptyBlocks_eq_sum]
  simp_rw [expected_emptyBlockIndicator hp hB]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- Expected number of occupied (non-empty) blocks on layer `k` (`main.tex:261`):
`α_k = p^k · (1 − (1 − p^{-k})^m)`. -/
noncomputable def expectedOccupied (p : ℝ) (m k : ℕ) : ℝ :=
  p ^ k * (1 - (1 - (p ^ k)⁻¹) ^ m)

/-- **Expected number of occupied blocks (`main.tex:261`)**:
`E(p^k − X) = p^k · (1 − (1 − p^{-k})^m) = expectedOccupied p m k`. -/
theorem expected_numOccupiedBlocks {m p k B : ℕ} (hp : 0 < p) (hB : 0 < B) :
    uniformExpectation (numOccupiedBlocks (N := p ^ k * B) (m := m) B p k) =
      expectedOccupied (p : ℝ) m k := by
  have hpk : 0 < p ^ k := Nat.pow_pos hp
  have hNpos : 0 < p ^ k * B := Nat.mul_pos hpk hB
  have hcard : (Fintype.card (Fin m → Fin (p ^ k * B)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    positivity
  unfold numOccupiedBlocks uniformExpectation expectedOccupied
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_div,
    mul_div_cancel_left₀ _ hcard]
  have hempty := expected_numEmptyBlocks (m := m) (p := p) (k := k) (B := B) hp hB
  unfold uniformExpectation at hempty
  rw [hempty, Nat.cast_pow]
  ring

/-- Deterministic without-replacement bound: any subset `M` of `Fin N` intersects at most
`M.card` distinct blocks on layer `k`. -/
theorem card_occupiedBlocks_subset_le {N : ℕ} (B p k : ℕ) (M : Finset (Fin N)) :
    (Finset.univ.filter fun i : Fin (p ^ k) ↦ ∃ x ∈ M, x.val / B = i.val).card ≤ M.card := by
  let f : Fin N → ℕ := fun x ↦ x.val / B
  have hsub : (Finset.univ.filter fun i : Fin (p ^ k) ↦ ∃ x ∈ M, x.val / B = i.val).image Fin.val ⊆
      M.image f := by
    intro b hb
    rw [Finset.mem_image] at hb ⊢
    rcases hb with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    rcases hi.2 with ⟨x, hxM, hxi⟩
    exact ⟨x, hxM, hxi⟩
  calc (Finset.univ.filter fun i : Fin (p ^ k) ↦ ∃ x ∈ M, x.val / B = i.val).card
      = ((Finset.univ.filter fun i : Fin (p ^ k) ↦ ∃ x ∈ M, x.val / B = i.val).image
          Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (M.image f).card := Finset.card_le_card hsub
    _ ≤ M.card := Finset.card_image_le

/-! ### Equations (8) & (9): Average-Case Complexity `O(m√N)` via Bernoulli's Inequality -/

/-- **Equation (8) (`main.tex:263`)**: average-case DFGS query complexity with
`α_k = p^k (1 − (1 − p^{-k})^m)` and leaf cost `m √(N / p^λ)`. -/
noncomputable def dfgsAvgQueryCost (N p : ℝ) (lam m : ℕ) : ℝ :=
  (∑ k ∈ range lam, expectedOccupied p m k * partialGroverCost N p k) +
    (m : ℝ) * Real.sqrt (N / p ^ lam)

/-- **Bernoulli's inequality bound (`main.tex:265-266`)**: for `1 ≤ p`,
`1 − (1 − p^{-k})^m ≤ m · p^{-k}` and consequently `expectedOccupied p m k ≤ m`. -/
theorem bernoulli_occupied_bound {p : ℝ} (hp : 1 ≤ p) (m k : ℕ) :
    1 - (1 - (p ^ k)⁻¹) ^ m ≤ (m : ℝ) * (p ^ k)⁻¹ ∧ expectedOccupied p m k ≤ (m : ℝ) := by
  have hpk : 1 ≤ p ^ k := one_le_pow₀ hp
  have hpk_pos : 0 < p ^ k := by linarith
  have hinv_le : (p ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpk
  have hbern : 1 + (m : ℝ) * (-(p ^ k)⁻¹) ≤ (1 + (-(p ^ k)⁻¹)) ^ m :=
    one_add_mul_le_pow (by linarith) m
  have h1 : 1 - (1 - (p ^ k)⁻¹) ^ m ≤ (m : ℝ) * (p ^ k)⁻¹ := by
    rw [sub_eq_add_neg (1 : ℝ) ((p ^ k)⁻¹)]
    linarith
  refine ⟨h1, ?_⟩
  unfold expectedOccupied
  calc p ^ k * (1 - (1 - (p ^ k)⁻¹) ^ m)
      ≤ p ^ k * ((m : ℝ) * (p ^ k)⁻¹) := mul_le_mul_of_nonneg_left h1 hpk_pos.le
    _ = (m : ℝ) := by field_simp [hpk_pos.ne']

/-- **Equation (8) ≤ Equation (9) (`main.tex:267-271`)**: applying Bernoulli's inequality term by
term bounds Equation (8) by the telescoping sum of Equation (9). -/
theorem dfgsAvgQueryCost_le_eq9 {N p : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (lam m : ℕ) :
    dfgsAvgQueryCost N p lam m ≤
      (∑ k ∈ range lam, (m : ℝ) * partialGroverCost N p k) +
        (m : ℝ) * Real.sqrt (N / p ^ lam) := by
  unfold dfgsAvgQueryCost
  gcongr with k _
  · exact partialGroverCost_nonneg hN hp k
  · exact (bernoulli_occupied_bound hp m k).2

/-- **Main average-case complexity bound (`main.tex:74, 272`)**: evaluating the telescoping sum
of Equation (9) yields `dfgsAvgQueryCost N p λ m ≤ m√N`. -/
theorem dfgsAvgQueryCost_le {N p : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (lam m : ℕ) :
    dfgsAvgQueryCost N p lam m ≤ (m : ℝ) * Real.sqrt N := by
  calc dfgsAvgQueryCost N p lam m
      ≤ (∑ k ∈ range lam, (m : ℝ) * partialGroverCost N p k) +
          (m : ℝ) * Real.sqrt (N / p ^ lam) := dfgsAvgQueryCost_le_eq9 hN hp lam m
    _ = (m : ℝ) * ((∑ k ∈ range lam, partialGroverCost N p k) + Real.sqrt (N / p ^ lam)) := by
        rw [← Finset.mul_sum, mul_add]
    _ = (m : ℝ) * Real.sqrt N := by rw [sum_partialGroverCost]

/-- Nonnegativity of `expectedOccupied` for `p ≥ 1`. -/
theorem expectedOccupied_nonneg {p : ℝ} (hp : 1 ≤ p) (m k : ℕ) :
    0 ≤ expectedOccupied p m k := by
  have hpk : 1 ≤ p ^ k := one_le_pow₀ hp
  have hinv_nonneg : 0 ≤ (p ^ k)⁻¹ := by positivity
  have hinv_le : (p ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpk
  have hpow_le : (1 - (p ^ k)⁻¹) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold expectedOccupied
  exact mul_nonneg (by positivity) (by linarith)

/-- Nonnegativity of `dfgsAvgQueryCost` for `N ≥ 0, p ≥ 1`. -/
theorem dfgsAvgQueryCost_nonneg {N p : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (lam m : ℕ) :
    0 ≤ dfgsAvgQueryCost N p lam m := by
  unfold dfgsAvgQueryCost
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (by positivity)
  exact mul_nonneg (expectedOccupied_nonneg hp m k) (partialGroverCost_nonneg hN hp k)

/-- **Equation (8) in the all-solutions regime (`m = N = p^(λ + 1)`)**:
`√p · N ≤ dfgsAvgQueryCost N p λ N ≤ (√p + 1) · N`, confirming `Θ(√p · N)` complexity. -/
theorem dfgsAvgQueryCost_allSolutions_bounds {p : ℕ} (hp : 2 ≤ p) (lam : ℕ) :
    Real.sqrt (p : ℝ) * ((p ^ (lam + 1) : ℕ) : ℝ) ≤
        dfgsAvgQueryCost ((p ^ (lam + 1) : ℕ) : ℝ) (p : ℝ) lam (p ^ (lam + 1)) ∧
      dfgsAvgQueryCost ((p ^ (lam + 1) : ℕ) : ℝ) (p : ℝ) lam (p ^ (lam + 1)) ≤
        (Real.sqrt (p : ℝ) + 1) * ((p ^ (lam + 1) : ℕ) : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hNnonneg : (0 : ℝ) ≤ ((p ^ (lam + 1) : ℕ) : ℝ) := by positivity
  have hdiv : ((p ^ (lam + 1) : ℕ) : ℝ) / (p : ℝ) ^ lam = (p : ℝ) :=
    (recursionDepth_nat hp).1
  constructor
  · unfold dfgsAvgQueryCost
    have hsum_nonneg :
        0 ≤ ∑ k ∈ range lam,
          expectedOccupied (p : ℝ) (p ^ (lam + 1)) k *
            partialGroverCost ((p ^ (lam + 1) : ℕ) : ℝ) (p : ℝ) k :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (expectedOccupied_nonneg hp1.le _ k)
          (partialGroverCost_nonneg hNnonneg hp1.le k)
    rw [hdiv]
    linarith
  · have hle_leaf :
        dfgsAvgQueryCost ((p ^ (lam + 1) : ℕ) : ℝ) (p : ℝ) lam (p ^ (lam + 1)) ≤
          dfgsAllSolutionsLeafCost ((p : ℝ) ^ (lam + 1)) (p : ℝ) lam := by
      unfold dfgsAvgQueryCost dfgsAllSolutionsLeafCost
      push_cast
      gcongr with k _
      · exact partialGroverCost_nonneg (by positivity) hp1.le k
      · unfold expectedOccupied
        have hpk_pos : 0 < (p : ℝ) ^ k := pow_pos hp0 k
        have hinv_le : ((p : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
        have hpow_nonneg : 0 ≤ (1 - ((p : ℝ) ^ k)⁻¹) ^ (p ^ (lam + 1)) :=
          pow_nonneg (by linarith) _
        nlinarith
    have hbd := (dfgsAllSolutionsLeafCost_bounds hp1 lam).2
    push_cast at hle_leaf ⊢
    exact hle_leaf.trans hbd

/-- **Asymptotic average complexity `O(m√N)` (`main.tex:74, 272`)** in Mathlib's
`Asymptotics.IsBigO` over arbitrary `(N, m) : ℕ × ℕ` along `Filter.atTop`. -/
theorem dfgsAvgQueryCost_isBigO {p : ℕ} (hp : 2 ≤ p) :
    (fun nm : ℕ × ℕ ↦ dfgsAvgQueryCost (nm.1 : ℝ) (p : ℝ) (Nat.log p nm.1) nm.2) =O[Filter.atTop]
      (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) * Real.sqrt (nm.1 : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun nm ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (dfgsAvgQueryCost_nonneg (Nat.cast_nonneg _) hp1 _ _),
    Real.norm_of_nonneg (by positivity)]
  exact dfgsAvgQueryCost_le (Nat.cast_nonneg _) hp1 _ _

/-- **Asymptotic all-solutions complexity `O(√p · N)` (`main.tex:74, 248`)** in Mathlib's
`Asymptotics.IsBigO` as recursion depth `λ → ∞` (`N = p^(λ + 1)`). -/
theorem dfgsAllSolutions_isBigO {p : ℕ} (hp : 2 ≤ p) :
    (fun lam : ℕ ↦ dfgsAvgQueryCost ((p ^ (lam + 1) : ℕ) : ℝ) (p : ℝ) lam (p ^ (lam + 1)))
      =O[Filter.atTop]
      (fun lam : ℕ ↦ Real.sqrt (p : ℝ) * ((p ^ (lam + 1) : ℕ) : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hsp : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr hp1.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.Eventually.of_forall fun lam ↦ ?_⟩
  rw [Real.norm_of_nonneg (dfgsAvgQueryCost_nonneg (Nat.cast_nonneg _) hp1.le _ _),
    Real.norm_of_nonneg (by positivity)]
  have hbd := (dfgsAvgQueryCost_allSolutions_bounds hp lam).2
  have hN : (0 : ℝ) ≤ ((p ^ (lam + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Section 3.3.2: Modified Termination Criterion `q_k = ⌈ν / (k + 1)⌉` and Correctness -/

/-- Layer-dependent failure tolerance `q_k = ⌈ν / (k + 1)⌉` from Section 3.3.2 (`main.tex:279`). -/
noncomputable def layerFailureLimit (ν k : ℕ) : ℕ :=
  Nat.ceil ((ν : ℝ) / ((k : ℝ) + 1))

/-- Adjusted layer coefficient `α'_k = α_k + q_k` from Section 3.3.2 (`main.tex:279`). -/
noncomputable def adjustedLayerCostCoeff (p : ℝ) (m ν k : ℕ) : ℝ :=
  expectedOccupied p m k + (layerFailureLimit ν k : ℝ)

/-- Modified average-case DFGS query complexity with failure tolerance `q_k = ⌈ν / (k + 1)⌉`
(`main.tex:280-281`). -/
noncomputable def dfgsModifiedAvgQueryCost (N p : ℝ) (lam m ν : ℕ) : ℝ :=
  (∑ k ∈ range lam, adjustedLayerCostCoeff p m ν k * partialGroverCost N p k) +
    ((m + layerFailureLimit ν lam : ℕ) : ℝ) * Real.sqrt (N / p ^ lam)

/-- `q_k = ⌈ν / (k + 1)⌉ ≤ ν` for every `ν, k : ℕ`. -/
theorem layerFailureLimit_le (ν k : ℕ) : layerFailureLimit ν k ≤ ν := by
  unfold layerFailureLimit
  rw [Nat.ceil_le]
  exact div_le_self (Nat.cast_nonneg ν) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- `q_k` is monotonically non-increasing in depth `k` (`main.tex:278`). -/
theorem layerFailureLimit_antitone (ν : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    layerFailureLimit ν k₂ ≤ layerFailureLimit ν k₁ := by
  unfold layerFailureLimit
  refine Nat.ceil_mono ?_
  gcongr

/-- **Coefficient inequality of Section 3.3.2 (`main.tex:281`)**:
`α_k + ⌈ν / (k + 1)⌉ ≤ α_k + ν`. -/
theorem adjustedLayerCostCoeff_le (p : ℝ) (m ν k : ℕ) :
    adjustedLayerCostCoeff p m ν k ≤ expectedOccupied p m k + (ν : ℝ) := by
  unfold adjustedLayerCostCoeff
  have hle : (layerFailureLimit ν k : ℝ) ≤ (ν : ℝ) := by
    exact_mod_cast layerFailureLimit_le ν k
  linarith

/-- **Modified average complexity bound (`main.tex:280-281`)**:
with `q_k = ⌈ν / (k + 1)⌉`, the modified DFGS average complexity is at most `(m + ν)√N`,
establishing `O((m + ν)√N)`. -/
theorem dfgsModifiedAvgQueryCost_le {N p : ℝ} (hN : 0 ≤ N) (hp : 1 ≤ p) (lam m ν : ℕ) :
    dfgsModifiedAvgQueryCost N p lam m ν ≤ ((m + ν : ℕ) : ℝ) * Real.sqrt N := by
  have hcoeff : ∀ k : ℕ, adjustedLayerCostCoeff p m ν k ≤ ((m + ν : ℕ) : ℝ) := by
    intro k
    have h1 := adjustedLayerCostCoeff_le p m ν k
    have h2 := (bernoulli_occupied_bound hp m k).2
    push_cast
    linarith
  have hleaf : ((m + layerFailureLimit ν lam : ℕ) : ℝ) ≤ ((m + ν : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left (layerFailureLimit_le ν lam) m
  unfold dfgsModifiedAvgQueryCost
  calc (∑ k ∈ range lam, adjustedLayerCostCoeff p m ν k * partialGroverCost N p k) +
          ((m + layerFailureLimit ν lam : ℕ) : ℝ) * Real.sqrt (N / p ^ lam)
      ≤ (∑ k ∈ range lam, ((m + ν : ℕ) : ℝ) * partialGroverCost N p k) +
          ((m + ν : ℕ) : ℝ) * Real.sqrt (N / p ^ lam) := by
        gcongr with k _
        · exact partialGroverCost_nonneg hN hp k
        · exact hcoeff k
    _ = ((m + ν : ℕ) : ℝ) *
          ((∑ k ∈ range lam, partialGroverCost N p k) + Real.sqrt (N / p ^ lam)) := by
        rw [← Finset.mul_sum, mul_add]
    _ = ((m + ν : ℕ) : ℝ) * Real.sqrt N := by rw [sum_partialGroverCost]

/-- **Asymptotic modified average complexity `O((m + ν)√N)` (`main.tex:280`)**. -/
theorem dfgsModifiedAvgQueryCost_isBigO {p : ℕ} (hp : 2 ≤ p) :
    (fun t : ℕ × ℕ × ℕ ↦
        dfgsModifiedAvgQueryCost (t.1 : ℝ) (p : ℝ) (Nat.log p t.1) t.2.1 t.2.2)
      =O[Filter.atTop]
      (fun t : ℕ × ℕ × ℕ ↦ ((t.2.1 + t.2.2 : ℕ) : ℝ) * Real.sqrt (t.1 : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.Eventually.of_forall fun t ↦ ?_⟩
  have hnonneg :
      0 ≤ dfgsModifiedAvgQueryCost (t.1 : ℝ) (p : ℝ) (Nat.log p t.1) t.2.1 t.2.2 := by
    unfold dfgsModifiedAvgQueryCost
    refine add_nonneg (Finset.sum_nonneg fun k _ ↦ ?_) (by positivity)
    refine mul_nonneg ?_ (partialGroverCost_nonneg (Nat.cast_nonneg _) hp1 k)
    unfold adjustedLayerCostCoeff
    exact add_nonneg (expectedOccupied_nonneg hp1 _ k) (Nat.cast_nonneg _)
  rw [one_mul, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by positivity)]
  exact dfgsModifiedAvgQueryCost_le (Nat.cast_nonneg _) hp1 _ _ _

/-- **Premature termination probability reduction (`main.tex:282`)**: when each Partial Grover trial
at layer `k` fails independently with probability `ε ∈ [0, 1]` and `ν ≥ 1`, requiring
`q_k = ⌈ν / (k + 1)⌉ ≥ 1` failures before terminating reduces the premature-termination
probability from `ε` to `ε ^ q_k ≤ ε`, strictly whenever `0 < ε < 1` and `k + 1 < ν`. -/
theorem prematureTerminationProb_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {ν : ℕ} (hν : 1 ≤ ν)
    (k : ℕ) :
    1 ≤ layerFailureLimit ν k ∧ ε ^ layerFailureLimit ν k ≤ ε ∧
      (0 < ε → ε < 1 → k + 1 < ν → ε ^ layerFailureLimit ν k < ε) := by
  have hq_pos : 1 ≤ layerFailureLimit ν k := by
    unfold layerFailureLimit
    have hdiv : (0 : ℝ) < (ν : ℝ) / ((k : ℝ) + 1) := by positivity
    exact Nat.succ_le_of_lt (Nat.ceil_pos.mpr hdiv)
  refine ⟨hq_pos, pow_le_of_le_one hε0 hε1 (by omega : layerFailureLimit ν k ≠ 0), ?_⟩
  intro hpos hlt hklt
  have hq2 : 2 ≤ layerFailureLimit ν k := by
    unfold layerFailureLimit
    have hgt1 : (1 : ℝ) < (ν : ℝ) / ((k : ℝ) + 1) := by
      rw [one_lt_div (by positivity)]
      exact_mod_cast hklt
    have : 1 < Nat.ceil ((ν : ℝ) / ((k : ℝ) + 1)) := Nat.lt_ceil.mpr (by simpa using hgt1)
    omega
  calc ε ^ layerFailureLimit ν k ≤ ε ^ 2 := pow_le_pow_of_le_one hε0 hε1 hq2
    _ < ε ^ 1 := pow_lt_pow_right_of_lt_one₀ hpos hlt (by decide)
    _ = ε := pow_one ε

/-- Concrete non-vacuity witness for Section 3.3 on `p = 4, λ = 2, N = 64, m = 5, ν = 3`. -/
theorem nonvacuity_complexityAnalysis :
    ((4 ^ (2 + 1) : ℕ) : ℝ) / (4 : ℝ) ^ 2 = 4 ∧
      dfgsQueryCost 64 4 2 (fun _ ↦ 1) = 8 ∧
      dfgsAvgQueryCost 64 4 2 5 ≤ 40 ∧
      dfgsModifiedAvgQueryCost 64 4 2 5 3 ≤ 64 ∧
      dfgsAllSolutionsLeafCost (4 ^ (2 + 1)) 4 2 < 64 * 8 := by
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨(recursionDepth_nat (p := 4) (lam := 2) (by decide)).1, ?_, ?_, ?_, ?_⟩
  · rw [dfgsQueryCost_singleSolution, h64]
  · calc dfgsAvgQueryCost 64 4 2 5 ≤ (5 : ℝ) * Real.sqrt 64 :=
          dfgsAvgQueryCost_le (by norm_num) (by norm_num) 2 5
      _ = 40 := by rw [h64]; norm_num
  · calc dfgsModifiedAvgQueryCost 64 4 2 5 3 ≤ ((5 + 3 : ℕ) : ℝ) * Real.sqrt 64 :=
          dfgsModifiedAvgQueryCost_le (by norm_num) (by norm_num) 2 5 3
      _ = 64 := by rw [h64]; norm_num
  · have hlt :=
      dfgsAllSolutionsLeafCost_lt_naiveGrover (p := 4) (by norm_num) (lam := 2) (by decide)
    have hrhs : (4 : ℝ) ^ (2 + 1) * Real.sqrt ((4 : ℝ) ^ (2 + 1)) = 64 * 8 := by
      rw [show (4 : ℝ) ^ (2 + 1) = 64 by norm_num, h64]
    linarith

end Papers.arxiv_2210_04664
