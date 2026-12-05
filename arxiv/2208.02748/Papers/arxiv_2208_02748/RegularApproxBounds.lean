module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Györgyi, Tamás Kis, Tímea Tamási, "An
   online joint replenishment problem combined with single machine scheduling",
   arXiv:2208.02748 (v1), https://arxiv.org/abs/2208.02748v1, DOI:
   https://doi.org/10.1007/s10878-023-01064-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2208_02748.Defs
public import Papers.arxiv_2208_02748.OfflineOptimum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Bounds for `p`-Regular Inputs (`arXiv:2208.02748`)

Formalization of Section 6 approximation bounds (`lem:q_c-comp` and `lem:F_c-comp`) of Györgyi,
Kis, and Tamási, *An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- `replenishments_bounds_of_approx`: replenishment-count interval for `c`-approximate solutions on
  `p`-regular inputs.
- `maxFlowTime_bounds_of_approx`: repaired maximum-flow-time interval for general `K ≥ 1`.
- `maxFlowTime_bounds_of_approx_unitK`: exact `K = 1` maximum-flow-time interval.
- `not_lem_F_c_comp_general_K`: `K = 5`, `p = 1`, `c = 1` counterexample to the general-`K` lower
  bound claimed in the paper.

## Source correspondence

- `replenishments_bounds_of_approx`: Section 6, `\label{lem:q_c-comp}`.
- `maxFlowTime_bounds_of_approx_unitK`, `maxFlowTime_bounds_of_approx`, and
  `not_lem_F_c_comp_general_K`: Section 6, `\label{lem:F_c-comp}`.

## Formalization notes

- **`\label{lem:F_c-comp}` (`arXiv:2208.02748v1`, Section 6)**: The compiled lower bound
  `K^{3/2} * sqrt ((n - 1) * p) / ((2 + ε n) * c) - p + 1` and upper bound
  `c * (2 * sqrt (n * p / K) + K + 1)` contain wrong powers of `K`. At `K = 1` the stated bounds
  hold (`maxFlowTime_bounds_of_approx_unitK`), while for `K ≥ 5`, `p = 1`, `c = 1` every optimal
  solution violates the stated lower bound for sufficiently large `n`
  (`not_lem_F_c_comp_general_K`). The repaired general-`K` bounds replace
  `K^{3/2} * sqrt ((n - 1) * p)` and `sqrt (n * p / K)` with `sqrt ((n - 1) * p * K)` and
  `sqrt (n * p * K)` (`maxFlowTime_bounds_of_approx`).
-/

public section

namespace Papers.arxiv_2208_02748

private lemma tendsto_const_div_sqrt_atTop (a : ℝ) {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) :
    Filter.Tendsto (fun n : ℕ ↦ a / Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)))
      Filter.atTop (nhds 0) := by
  have hpK : (0 : ℝ) < (p : ℝ) * (K : ℝ) := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  have hmul : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((p : ℝ) * (K : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hpK tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)))
      Filter.atTop Filter.atTop := by
    have hcomp := Real.tendsto_sqrt_atTop.comp hmul
    simpa [Function.comp_def, mul_assoc] using hcomp
  exact tendsto_const_nhds.div_atTop hsqrt

private lemma sqrt_mul_eq_mul_sqrt_div {n : ℕ} {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K) :
    Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) =
      (K : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hpR : (0 : ℝ) ≤ p := by exact_mod_cast (by omega : 0 ≤ p)
  calc
    Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ))
        = Real.sqrt ((K : ℝ) ^ 2 * ((n : ℝ) * (p : ℝ) / (K : ℝ))) := by
          congr 1; field_simp
    _ = Real.sqrt ((K : ℝ) ^ 2) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) :=
          Real.sqrt_mul (sq_nonneg _) _
    _ = (K : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by
          rw [Real.sqrt_sq hKR.le]

/-- Bounds on the number of replenishments in any `c`-approximate feasible solution on a
`p`-regular input. -/
theorem replenishments_bounds_of_approx {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ (ε : ℕ → ℝ) (n₀ : ℕ),
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧ 1 ≤ n₀ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), n₀ ≤ n → ∀ sol : Solution,
        sol.IsFeasible (regularInput n p hn hp) →
        (sol.cost (regularInput n p hn hp) K : ℝ) ≤
          c * ((regularInput n p hn hp).optCost K : ℝ) →
        (1 / (2 * c + ε n)) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) ≤
            (sol.numReplenishments : ℝ) ∧
          (sol.numReplenishments : ℝ) ≤
            c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) + 2) := by
  let a : ℝ := c * ((K : ℝ) + 1) + (p : ℝ) - 1
  let ε : ℕ → ℝ := fun n ↦ a / Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ))
  refine ⟨ε, 1, tendsto_const_div_sqrt_atTop a hp hK, le_rfl, fun n hn _ sol hfeas happrox ↦ ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : 1 ≤ sol.numReplenishments := sol.one_le_numReplenishments
  have hqR : (0 : ℝ) < sol.numReplenishments := by exact_mod_cast hq
  have hopt_up := optCost_regularInput_le_two_sqrt_add hn hp hK
  have hcost_up : (sol.cost (regularInput n p hn hp) K : ℝ) ≤
      c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1) :=
    le_trans happrox (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hF_pos : (1 : ℝ) ≤ sol.maxFlowTime (regularInput n p hn hp) := by
    exact_mod_cast Solution.one_le_maxFlowTime hfeas
  have hcost_eq : (sol.cost (regularInput n p hn hp) K : ℝ) =
      (K : ℝ) * (sol.numReplenishments : ℝ) +
        (sol.maxFlowTime (regularInput n p hn hp) : ℝ) := by
    exact_mod_cast sol.cost_eq (regularInput n p hn hp) K
  have hsqrt_id := sqrt_mul_eq_mul_sqrt_div (n := n) hp hK
  have hS_pos : 0 < Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hSD_pos : 0 < Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_⟩
  · have hcost_low : (K : ℝ) * (sol.numReplenishments : ℝ) +
        ((ceilDivPos n sol.numReplenishments : ℝ) - 1) * (p : ℝ) + 1 ≤
        (sol.cost (regularInput n p hn hp) K : ℝ) := by
      exact_mod_cast cost_ge_ceil_div_regularInput hn hp hfeas K
    have hceil := div_le_ceilDivPos (n := n) hq
    have hdiv_low : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) + 1 ≤
        (sol.cost (regularInput n p hn hp) K : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (K : ℝ) * (sol.numReplenishments : ℝ) := by positivity
      have hp_le : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) ≤
          ((ceilDivPos n sol.numReplenishments : ℝ) - 1) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hnp_le : (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ) ≤
        2 * c * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + a := by
      have hsub : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) =
          (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ) - (p : ℝ) := by ring
      have hrhs : c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1) + (p : ℝ) - 1 =
          2 * c * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + a := by
        dsimp [a]; ring
      linarith
    have ha_pos : 0 ≤ a := by dsimp [a]; nlinarith
    have hε_nn : 0 ≤ ε n := div_nonneg ha_pos hS_pos.le
    have hden_pos : 0 < 2 * c + ε n := by linarith
    have hfac : 2 * c * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + a =
        (2 * c + ε n) * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by
      dsimp [ε]; field_simp [hS_pos.ne']
    have hmul_le : (n : ℝ) * (p : ℝ) ≤
        (2 * c + ε n) * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) *
          (sol.numReplenishments : ℝ) := by
      rw [← hfac]; exact (div_le_iff₀ hqR).mp hnp_le
    have hsq_prod : Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) *
        Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) = (n : ℝ) * (p : ℝ) := by
      rw [hsqrt_id]
      calc Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) *
            ((K : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)))
          = (K : ℝ) * (Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ))) ^ 2 := by ring
        _ = (K : ℝ) * ((n : ℝ) * (p : ℝ) / (K : ℝ)) := by
            rw [Real.sq_sqrt (by positivity)]
        _ = (n : ℝ) * (p : ℝ) := by field_simp
    rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
    nlinarith [show Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) * (2 * c + ε n) *
        Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) =
        (2 * c + ε n) * ((n : ℝ) * (p : ℝ)) by
      calc Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) * (2 * c + ε n) *
            Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ))
          = (2 * c + ε n) * (Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) *
              Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ))) := by ring
        _ = (2 * c + ε n) * ((n : ℝ) * (p : ℝ)) := by rw [hsq_prod]]
  · have hKq_le : (K : ℝ) * (sol.numReplenishments : ℝ) ≤
        c * ((K : ℝ) * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) + 2)) := by
      have hK_two : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
      have h2 : 2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1 ≤
          (K : ℝ) * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) + 2) := by
        rw [hsqrt_id]
        linarith [show (K : ℝ) * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) + 2) =
          2 * ((K : ℝ) * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ))) + 2 * (K : ℝ) by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c)
      linarith
    have hKq_le' : (K : ℝ) * (sol.numReplenishments : ℝ) ≤
        (K : ℝ) * (c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) / (K : ℝ)) + 2)) := by
      linarith
    exact le_of_mul_le_mul_left hKq_le' (by positivity)

/-- Repaired lower and upper bounds on the maximum flow time in any `c`-approximate feasible
solution on a `p`-regular input for general replenishment cost `K ≥ 1`. -/
theorem maxFlowTime_bounds_of_approx {p K : ℤ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    {c : ℝ} (hc : 1 ≤ c) :
    ∃ (ε : ℕ → ℝ) (n₁ : ℕ),
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧ 1 ≤ n₁ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), n₁ ≤ n → ∀ sol : Solution,
        sol.IsFeasible (regularInput n p hn hp) →
        (sol.cost (regularInput n p hn hp) K : ℝ) ≤
          c * ((regularInput n p hn hp).optCost K : ℝ) →
        Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (K : ℝ)) / ((2 + ε n) * c) - (p : ℝ) + 1 ≤
            (sol.maxFlowTime (regularInput n p hn hp) : ℝ) ∧
          (sol.maxFlowTime (regularInput n p hn hp) : ℝ) ≤
            c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1) := by
  let ε : ℕ → ℝ := fun n ↦ ((K : ℝ) + 1) / Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ))
  refine ⟨ε, 1, tendsto_const_div_sqrt_atTop ((K : ℝ) + 1) hp hK, le_rfl,
    fun n hn _ sol hfeas happrox ↦ ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hq : 1 ≤ sol.numReplenishments := sol.one_le_numReplenishments
  have hqR : (0 : ℝ) < sol.numReplenishments := by exact_mod_cast hq
  have hopt_up := optCost_regularInput_le_two_sqrt_add hn hp hK
  have hcost_up : (sol.cost (regularInput n p hn hp) K : ℝ) ≤
      c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1) :=
    le_trans happrox (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hcost_eq : (sol.cost (regularInput n p hn hp) K : ℝ) =
      (K : ℝ) * (sol.numReplenishments : ℝ) +
        (sol.maxFlowTime (regularInput n p hn hp) : ℝ) := by
    exact_mod_cast sol.cost_eq (regularInput n p hn hp) K
  have hKq_pos : (0 : ℝ) < (K : ℝ) * (sol.numReplenishments : ℝ) := by positivity
  have hS_pos : 0 < Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, by linarith⟩
  · obtain ⟨r, hr, hflow_ge⟩ := exists_flowTime_ge_ceil_div_regularInput hn hp hfeas
    have hF_ge : ((ceilDivPos n sol.numReplenishments : ℝ) - 1) * (p : ℝ) + 1 ≤
        (sol.maxFlowTime (regularInput n p hn hp) : ℝ) := by
      have h1 : (ceilDivPos n sol.numReplenishments - 1) * p + 1 ≤
          sol.maxFlowTime (regularInput n p hn hp) :=
        le_trans hflow_ge (sol.flowTime_le_maxFlowTime hr)
      exact_mod_cast h1
    have hceil := div_le_ceilDivPos (n := n) hq
    have hF_div : (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ) ≤
        (sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1 := by
      have hp_le : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) ≤
          ((ceilDivPos n sol.numReplenishments : ℝ) - 1) * (p : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hsub : ((n : ℝ) / (sol.numReplenishments : ℝ) - 1) * (p : ℝ) =
          (n : ℝ) * (p : ℝ) / (sol.numReplenishments : ℝ) - (p : ℝ) := by ring
      linarith
    have hF_pos : (1 : ℝ) ≤ sol.maxFlowTime (regularInput n p hn hp) := by
      exact_mod_cast Solution.one_le_maxFlowTime hfeas
    have hFp_pos : 0 < (sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1 := by linarith
    have hq_low : (n : ℝ) * (p : ℝ) * (K : ℝ) ≤
        ((K : ℝ) * (sol.numReplenishments : ℝ)) *
          ((sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1) := by
      have h1 : (n : ℝ) * (p : ℝ) ≤
          (sol.numReplenishments : ℝ) *
            ((sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1) := by
        linarith [(div_le_iff₀ hqR).mp hF_div]
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (K : ℝ))
      linarith
    have hKq_le : (K : ℝ) * (sol.numReplenishments : ℝ) ≤
        (2 + ε n) * c * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by
      have hfac : (2 + ε n) * c * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) =
          c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) + (K : ℝ) + 1) := by
        dsimp [ε]; field_simp [hS_pos.ne']; ring
      linarith
    have hε_nn : 0 ≤ ε n := div_nonneg (by positivity) hS_pos.le
    have hden_pos : 0 < (2 + ε n) * c := by positivity
    have hprod_le : (n : ℝ) * (p : ℝ) * (K : ℝ) ≤
        (2 + ε n) * c * Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) *
          ((sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1) :=
      le_trans hq_low (mul_le_mul_of_nonneg_right hKq_le hFp_pos.le)
    have hsq_n : Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) *
        Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) = (n : ℝ) * (p : ℝ) * (K : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hsqrt_mono : Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (K : ℝ)) ≤
        Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) := by
      apply Real.sqrt_le_sqrt
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn1 (by positivity))
        (by positivity)
    have hle_n : Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) / ((2 + ε n) * c) ≤
        (sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1 := by
      rw [div_le_iff₀ hden_pos]
      have hmul_S : Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) ≤
          (2 + ε n) * c * ((sol.maxFlowTime (regularInput n p hn hp) : ℝ) + (p : ℝ) - 1) := by
        by_contra hlt
        push Not at hlt
        have hbad := mul_lt_mul_of_pos_right hlt hS_pos
        rw [hsq_n] at hbad
        linarith
      linarith
    have hle_n1 : Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ) * (K : ℝ)) / ((2 + ε n) * c) ≤
        Real.sqrt ((n : ℝ) * (p : ℝ) * (K : ℝ)) / ((2 + ε n) * c) :=
      div_le_div_of_nonneg_right hsqrt_mono hden_pos.le
    linarith

/-- Exact flow-time interval at `K = 1` for any `c`-approximate feasible solution on a
`p`-regular input. -/
theorem maxFlowTime_bounds_of_approx_unitK {p : ℤ} (hp : 1 ≤ p) {c : ℝ} (hc : 1 ≤ c) :
    ∃ (ε : ℕ → ℝ) (n₁ : ℕ),
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧ 1 ≤ n₁ ∧
      ∀ (n : ℕ) (hn : 1 ≤ n), n₁ ≤ n → ∀ sol : Solution,
        sol.IsFeasible (regularInput n p hn hp) →
        (sol.cost (regularInput n p hn hp) 1 : ℝ) ≤
          c * ((regularInput n p hn hp).optCost 1 : ℝ) →
        Real.sqrt (((n - 1 : ℕ) : ℝ) * (p : ℝ)) / ((2 + ε n) * c) - (p : ℝ) + 1 ≤
            (sol.maxFlowTime (regularInput n p hn hp) : ℝ) ∧
          (sol.maxFlowTime (regularInput n p hn hp) : ℝ) ≤
            c * (2 * Real.sqrt ((n : ℝ) * (p : ℝ)) + 2) := by
  obtain ⟨ε, n₁, htend, hn₁, hbd⟩ := maxFlowTime_bounds_of_approx hp (K := 1) le_rfl hc
  refine ⟨ε, n₁, htend, hn₁, fun n hn hn_ge sol hfeas happrox ↦ ?_⟩
  simpa only [Int.cast_one, mul_one, show (1 : ℝ) + 1 = 2 by norm_num, add_assoc] using
    hbd n hn hn_ge sol hfeas happrox

/-- Counterexample refuting the general-`K` lower bound `K^{3/2} * sqrt ((n - 1) * p) / ((2 + ε n)
* c) - p + 1` at `K = 5`, `p = 1`, `c = 1`: for every `ε → 0` and every `n₁`, some optimal
solution on `R_n` (`n ≥ n₁`) has strictly smaller maximum flow time. -/
theorem not_lem_F_c_comp_general_K :
    ∀ (ε : ℕ → ℝ), Filter.Tendsto ε Filter.atTop (nhds 0) →
    ∀ n₁ : ℕ, ∃ (n : ℕ) (hn : 1 ≤ n) (sol : Solution),
      n₁ ≤ n ∧
      sol.IsFeasible (regularInput n 1 hn le_rfl) ∧
      (sol.cost (regularInput n 1 hn le_rfl) 5 : ℝ) ≤
        (1 : ℝ) * ((regularInput n 1 hn le_rfl).optCost 5 : ℝ) ∧
      (sol.maxFlowTime (regularInput n 1 hn le_rfl) : ℝ) <
        (5 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ((n - 1 : ℕ) : ℝ) / (2 + ε n) := by
  intro ε htend n₁
  have hball : ∀ᶠ m in Filter.atTop, ε m ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
    htend (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hball
  let n : ℕ := max n₁ (max N 100)
  have hn100 : 100 ≤ n := le_trans (le_max_right N 100) (le_max_right n₁ _)
  have hnN : N ≤ n := le_trans (le_max_left N 100) (le_max_right n₁ _)
  have hn_ge : n₁ ≤ n := le_max_left _ _
  have hn : 1 ≤ n := by omega
  let R := regularInput n 1 hn le_rfl
  obtain ⟨sol, hopt⟩ := R.exists_isOptimal (K := 5) (by omega)
  obtain ⟨hfeas, hcost⟩ := (R.isOptimal_iff_cost_eq_optCost (K := 5) (by omega)).mp hopt
  refine ⟨n, hn, sol, hn_ge, hfeas, by rw [hcost, one_mul], ?_⟩
  have hopt_up := optCost_regularInput_le_two_sqrt_add hn le_rfl (K := 5) (by omega)
  have hq : (5 : ℝ) ≤ 5 * (sol.numReplenishments : ℝ) := by
    have : (1 : ℝ) ≤ sol.numReplenishments := by exact_mod_cast sol.one_le_numReplenishments
    linarith
  have hcost_eq : (sol.cost R 5 : ℝ) =
      5 * (sol.numReplenishments : ℝ) + (sol.maxFlowTime R : ℝ) := by
    exact_mod_cast sol.cost_eq R 5
  have hF_up : (sol.maxFlowTime R : ℝ) ≤ 2 * Real.sqrt (5 * (n : ℝ)) + 1 := by
    have hopt' : (R.optCost 5 : ℝ) ≤ 2 * Real.sqrt (5 * (n : ℝ)) + 6 := by
      have hmul : (n : ℝ) * ((1 : ℤ) : ℝ) * ((5 : ℤ) : ℝ) = 5 * (n : ℝ) := by norm_num; ring
      rw [hmul] at hopt_up
      have : ((5 : ℤ) : ℝ) + 1 = 6 := by norm_num
      linarith
    have hcostR : (sol.cost R 5 : ℝ) = (R.optCost 5 : ℝ) := by exact_mod_cast hcost
    linarith
  have hεn := hN n hnN
  have hden_pos : 0 < 2 + ε n := by linarith [hεn.1]
  have hden_lt : 2 + ε n < 9 / 4 := by linarith [hεn.2]
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have h9_lt : (9 : ℝ) < Real.sqrt (5 * ((n - 1 : ℕ) : ℝ)) := by
    have h81 : (9 : ℝ) ^ 2 < 5 * ((n - 1 : ℕ) : ℝ) := by rw [hn1_eq]; linarith
    exact lt_of_eq_of_lt (Real.sqrt_sq (by norm_num)).symm
      (Real.sqrt_lt_sqrt (by norm_num) h81)
  have h18_lt : 18 * Real.sqrt (5 * (n : ℝ)) <
      19 * Real.sqrt (5 * ((n - 1 : ℕ) : ℝ)) := by
    have hsq : (18 * Real.sqrt (5 * (n : ℝ))) ^ 2 <
        (19 * Real.sqrt (5 * ((n - 1 : ℕ) : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hn1_eq]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have h20_gt : 2 * Real.sqrt (5 * (n : ℝ)) + 1 <
      (20 / 9 : ℝ) * Real.sqrt (5 * ((n - 1 : ℕ) : ℝ)) := by linarith
  have hrpow5 : (5 : ℝ) ^ ((3 : ℝ) / 2) = 5 * Real.sqrt 5 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hsqrt5 : 5 * Real.sqrt 5 * Real.sqrt ((n - 1 : ℕ) : ℝ) =
      5 * Real.sqrt (5 * ((n - 1 : ℕ) : ℝ)) := by
    rw [mul_assoc, ← Real.sqrt_mul (by norm_num)]
  have hdiv_lt : (20 / 9 : ℝ) * Real.sqrt (5 * ((n - 1 : ℕ) : ℝ)) <
      (5 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt ((n - 1 : ℕ) : ℝ) / (2 + ε n) := by
    rw [hrpow5, hsqrt5, lt_div_iff₀ hden_pos]
    have hnonneg : 0 ≤ Real.sqrt (5 * ((n - 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hden_lt.le hnonneg,
      show (20 / 9 : ℝ) * (9 / 4 : ℝ) = 5 by norm_num]
  linarith

end Papers.arxiv_2208_02748
