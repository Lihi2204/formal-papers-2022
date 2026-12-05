module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.WithBot
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2210_09681.ModelAndBelief

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Discounted MDP, Value Iteration, Vanishing Discount, and Threshold Optimality

Formalizes Sections 3.1–3.2 and Appendices A–B of Kriouile and Assaad, *"Minimizing the Age of
Incorrect Information for Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

* `bellmanOp`, `contractingWith_bellmanOp`, `discountedValue`, `valueIter`, `valueIter_tendsto`,
  `discountedValue_bellman`, `discountedValue_nonneg`, `discountedValue_le_inv`: discounted Bellman
  operator on `ℕ →ᵇ ℝ`, `β`-contraction, value iteration convergence, and fixed-point equation.
* `valueIter_monotone_of_monotone`, `discountedValue_monotone_of_monotone`,
  `discountedValue_monotone_in_maoii_of_oscillating`, `discountedValue_monotone_in_maoii`:
  monotonicity of `V_β(j)` in `j` (`|p - r| ≤ 1 - r`) and in `a_j` (strict monotone and
  oscillating volatile `1 - r < |p - r|`, `IsVolatileSource N p r` via Appendix A invariants).
* `discountedActionDiff`, `discounted_threshold_of_monotone`,
  `discounted_threshold_maoii_of_strict`, `discounted_decreasing_threshold_of_oscillating`,
  `erratum1_discounted_counterexample`: action-advantage decomposition, monotone threshold policy,
  oscillating volatile counterexample, and repaired decreasing-threshold optimality in `a_j`.
* `discountedValue_sub_zero_bound`, `vanishing_discount_subseq_limit`,
  `vanishing_discount_avg_bellman`, `average_bellman_threshold_of_monotone`,
  `average_bellman_decreasing_threshold_of_oscillating`, `avgCost_bellman_lower_bound`: uniform
  bound `0 ≤ V_β(j) - V_β(0) ≤ (1/r + λ)/ρ`, Theorem 2 vanishing-discount subsequence limit and
  average Bellman equation, average-cost threshold policies, and causal policy lower bound.

## Source correspondence

* `age_belief.tex`: Section 3.1 Eq. (10)
  (`vanishing_discount_avg_bellman`); Section 3.2 Eqs. (11)–(14) & Appendix A Lemma 5 (`bellmanOp`,
  `valueIter`, `discountedValue_monotone_in_maoii`); Section 3.2 Theorem 1 & Appendix A
  (`discounted_threshold_of_monotone`, `discounted_decreasing_threshold_of_oscillating`);
  Section 3.2 Theorems 2–4 & Appendix B (`vanishing_discount_subseq_limit`,
  `discountedValue_sub_zero_bound`, `avgCost_bellman_lower_bound`).

## Formalization Notes

* **Erratum 1 (Section 3.2, Theorems 1 & 4, Appendix A)**: `arXiv:2210.09681v1` claims an
  increasing threshold policy in `a_j` in both regimes. In the oscillating volatile regime
  (`1 - r < |p - r|`), `j ↦ j + 1` reverses `a_j` (`maoiiSeq_succ_antitone_of_oscillating`),
  making `ΔV_β(j)` increasing in `a_j`; the optimal policy is a decreasing threshold in `a_j`,
  witnessed at `N = 2, p = 1/10, r = 9/10, ρ = 1/2, β = 9/10, λ = 1/4`
  (`erratum1_discounted_counterexample`), where `a_0 < a_2` and `ΔV_β(0) < 0 < ΔV_β(2)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2210_09681

/-! ### Section 1: Discounted Bellman Operator and Value Iteration -/

section BellmanOperator
private lemma min_sub_min_le_max (x₁ y₁ x₂ y₂ : ℝ) :
    min x₁ y₁ - min x₂ y₂ ≤ max (x₁ - x₂) (y₁ - y₂) := by
  rcases le_total x₂ y₂ with h2 | h2
  · rw [min_eq_left h2]; exact (sub_le_sub_right (min_le_left x₁ y₁) x₂).trans (le_max_left _ _)
  · rw [min_eq_right h2]; exact (sub_le_sub_right (min_le_right x₁ y₁) y₂).trans (le_max_right _ _)
private lemma abs_min_sub_min_le (x₁ y₁ x₂ y₂ : ℝ) :
    |min x₁ y₁ - min x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| :=
  abs_sub_le_iff.mpr ⟨(min_sub_min_le_max x₁ y₁ x₂ y₂).trans (max_le_max (le_abs_self _)
    (le_abs_self _)), (min_sub_min_le_max x₂ y₂ x₁ y₁).trans
    (max_le_max (neg_sub x₁ x₂ ▸ neg_le_abs _) (neg_sub y₁ y₂ ▸ neg_le_abs _))⟩
private lemma min_self_add (x d : ℝ) : min x (x + d) = x + min 0 d := by
  rcases le_total 0 d with hd | hd
  · rw [min_eq_left (by linarith), min_eq_left hd, add_zero]
  · rw [min_eq_right (by linarith), min_eq_right hd]
/-- Discounted Bellman operator on bounded functions `ℕ →ᵇ ℝ` for the AoII scheduling MDP. -/
def bellmanOp (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) (V : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  let C := Classical.choose V.bounded
  BoundedContinuousFunction.mkOfDiscrete
    (fun j ↦ maoiiSeq N p r j +
      min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)))
    (1 / r + max (|β| * C) (|(1 - ρ) * β| * C)) (fun i j ↦ by
      have hC := Classical.choose_spec V.bounded; have : NeZero N := ⟨by omega⟩
      have ha_diff : |maoiiSeq N p r i - maoiiSeq N p r j| ≤ 1 / r := abs_sub_le_iff.mpr
        ⟨by linarith [maoiiSeq_lt_inv_r N hN hp hr hr1 hpr i, maoiiSeq_nonneg N hp hr.le hpr j],
         by linarith [maoiiSeq_lt_inv_r N hN hp hr hr1 hpr j, maoiiSeq_nonneg N hp hr.le hpr i]⟩
      have hV_diff : |V (i + 1) - V (j + 1)| ≤ C := by
        simpa [Real.dist_eq] using hC (i + 1) (j + 1)
      have hmin_diff :
          |min (β * V (i + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) -
           min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1))| ≤
            max (|β| * C) (|(1 - ρ) * β| * C) := by
        refine (abs_min_sub_min_le _ _ _ _).trans (max_le_max ?_ ?_)
        · rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hV_diff (abs_nonneg β)
        · rw [show (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) -
              (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) =
              (1 - ρ) * β * (V (i + 1) - V (j + 1)) by ring, abs_mul]
          exact mul_le_mul_of_nonneg_left hV_diff (abs_nonneg _)
      rw [Real.dist_eq, show (maoiiSeq N p r i +
          min (β * V (i + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1))) -
        (maoiiSeq N p r j +
          min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1))) =
        (maoiiSeq N p r i - maoiiSeq N p r j) +
          (min (β * V (i + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) -
           min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1))) by ring]
      linarith [abs_add_le (maoiiSeq N p r i - maoiiSeq N p r j)
        (min (β * V (i + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) -
         min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)))])
/-- Definitional unfolding of `bellmanOp`. -/
lemma bellmanOp_def (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) (V : ℕ →ᵇ ℝ) :
    (bellmanOp N hN p r hp hr hr1 hpr ρ β lam V : ℕ → ℝ) = fun j ↦ maoiiSeq N p r j +
      min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) := rfl
/-- Pointwise evaluation of `bellmanOp`. -/
@[simp, grind =]
lemma bellmanOp_apply (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) (V : ℕ →ᵇ ℝ) (j : ℕ) :
    bellmanOp N hN p r hp hr hr1 hpr ρ β lam V j = maoiiSeq N p r j +
      min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) := rfl
/-- Pointwise monotonicity of `bellmanOp` in the value function `V`. -/
theorem bellmanOp_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (lam : ℝ) {V W : ℕ →ᵇ ℝ} (hVW : ∀ j, V j ≤ W j) (j : ℕ) :
    bellmanOp N hN p r hp hr hr1 hpr ρ β lam V j ≤
      bellmanOp N hN p r hp hr hr1 hpr ρ β lam W j := by
  simp only [bellmanOp_apply]
  refine add_le_add le_rfl (min_le_min (mul_le_mul_of_nonneg_left (hVW (j + 1)) hβ0) ?_)
  linarith [mul_le_mul_of_nonneg_left (hVW 0) (mul_nonneg hρ0 hβ0),
    mul_le_mul_of_nonneg_left (hVW (j + 1)) (mul_nonneg (sub_nonneg.mpr hρ1) hβ0)]
/-- The discounted Bellman operator is a contraction with modulus `β` on `ℕ →ᵇ ℝ`. -/
theorem contractingWith_bellmanOp (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) :
    ContractingWith ⟨β, hβ0⟩ (bellmanOp N hN p r hp hr hr1 hpr ρ β lam) := by
  refine ⟨hβ1, LipschitzWith.of_dist_le_mul fun V W ↦ ?_⟩
  change dist (bellmanOp N hN p r hp hr hr1 hpr ρ β lam V)
    (bellmanOp N hN p r hp hr hr1 hpr ρ β lam W) ≤ β * dist V W
  rw [BoundedContinuousFunction.dist_le (mul_nonneg hβ0 dist_nonneg)]
  intro j; simp only [bellmanOp_apply, Real.dist_eq]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hpt : ∀ k : ℕ, |V k - W k| ≤ dist V W := fun k ↦ by
    simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist k (f := V) (g := W)
  have hb0 : |β * V (j + 1) - β * W (j + 1)| ≤ β * dist V W := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left (hpt (j + 1)) hβ0
  have hb1 : |(lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) -
      (lam + ρ * β * W 0 + (1 - ρ) * β * W (j + 1))| ≤ β * dist V W := by
    have htri := abs_add_le (ρ * β * (V 0 - W 0)) ((1 - ρ) * β * (V (j + 1) - W (j + 1)))
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hρ0, abs_of_nonneg hβ0, abs_of_nonneg h1ρ] at htri
    rw [show (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) -
        (lam + ρ * β * W 0 + (1 - ρ) * β * W (j + 1)) =
        ρ * β * (V 0 - W 0) + (1 - ρ) * β * (V (j + 1) - W (j + 1)) by ring]
    linarith [mul_le_mul_of_nonneg_left (hpt 0) (mul_nonneg hρ0 hβ0),
      mul_le_mul_of_nonneg_left (hpt (j + 1)) (mul_nonneg h1ρ hβ0)]
  have hmin := (abs_min_sub_min_le (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1))
    (β * W (j + 1)) (lam + ρ * β * W 0 + (1 - ρ) * β * W (j + 1))).trans (max_le hb0 hb1)
  rwa [show (maoiiSeq N p r j +
      min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1))) -
    (maoiiSeq N p r j +
      min (β * W (j + 1)) (lam + ρ * β * W 0 + (1 - ρ) * β * W (j + 1))) =
    min (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) -
    min (β * W (j + 1)) (lam + ρ * β * W 0 + (1 - ρ) * β * W (j + 1)) by ring]
/-- Optimal `β`-discounted value function `V_β` as the unique fixed point of `bellmanOp`. -/
def discountedValue (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) : ℕ →ᵇ ℝ :=
  (contractingWith_bellmanOp N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam).fixedPoint
    (bellmanOp N hN p r hp hr hr1 hpr ρ β lam)
/-- Value-iteration sequence `V^t_β` initialized at `V^0_β = 0`. -/
def valueIter (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) : ℕ → (ℕ →ᵇ ℝ)
  | 0 => 0
  | t + 1 => bellmanOp N hN p r hp hr hr1 hpr ρ β lam (valueIter N hN p r hp hr hr1 hpr ρ β lam t)

@[simp]
theorem valueIter_zero (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) :
    valueIter N hN p r hp hr hr1 hpr ρ β lam 0 = 0 := rfl

@[simp]
theorem valueIter_succ (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) (t : ℕ) :
    valueIter N hN p r hp hr hr1 hpr ρ β lam (t + 1) =
      bellmanOp N hN p r hp hr hr1 hpr ρ β lam (valueIter N hN p r hp hr hr1 hpr ρ β lam t) := rfl
theorem valueIter_eq_iterate (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ β lam : ℝ) (t : ℕ) :
    valueIter N hN p r hp hr hr1 hpr ρ β lam t =
      (bellmanOp N hN p r hp hr hr1 hpr ρ β lam)^[t] 0 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [valueIter_succ, ih, Function.iterate_succ_apply']
/-- Value iteration converges uniformly in `ℕ →ᵇ ℝ` to `discountedValue`. -/
theorem valueIter_tendsto (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) :
    Tendsto (valueIter N hN p r hp hr hr1 hpr ρ β lam) atTop
      (𝓝 (discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam)) := by
  rw [show valueIter N hN p r hp hr hr1 hpr ρ β lam =
      fun t ↦ (bellmanOp N hN p r hp hr hr1 hpr ρ β lam)^[t] 0 from
    funext (valueIter_eq_iterate N hN p r hp hr hr1 hpr ρ β lam)]
  exact (contractingWith_bellmanOp N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1
    lam).tendsto_iterate_fixedPoint 0
/-- Pointwise convergence of value iteration `V^t_β(j) → V_β(j)` as `t → ∞`. -/
theorem valueIter_tendsto_apply (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) (j : ℕ) :
    Tendsto (fun t ↦ valueIter N hN p r hp hr hr1 hpr ρ β lam t j) atTop
      (𝓝 (discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j)) :=
  (BoundedContinuousFunction.lipschitz_eval_const j).continuous.continuousAt.tendsto.comp
    (valueIter_tendsto N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam)
/-- Discounted Bellman optimality equation satisfied by `discountedValue`. -/
theorem discountedValue_bellman (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) (j : ℕ) :
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j =
      maoiiSeq N p r j +
        min (β * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1))
          (lam + ρ * β * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam 0 +
            (1 - ρ) * β *
              discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1)) :=
  (DFunLike.congr_fun (contractingWith_bellmanOp N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1
    lam).fixedPoint_isFixedPt j).symm.trans
    (bellmanOp_apply N hN p r hp hr hr1 hpr ρ β lam _ j)
/-- Nonnegativity of `discountedValue` when `0 ≤ lam`. -/
theorem discountedValue_nonneg (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) (hlam : 0 ≤ lam) (j : ℕ) :
    0 ≤ discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j := by
  have hiter : ∀ t k : ℕ, 0 ≤ valueIter N hN p r hp hr hr1 hpr ρ β lam t k := fun t ↦ by
    induction t with
    | zero => intro k; simp
    | succ t ih =>
      intro k; rw [valueIter_succ, bellmanOp_apply]; have : NeZero N := ⟨by omega⟩
      exact add_nonneg (maoiiSeq_nonneg N hp hr.le hpr k) (le_min (mul_nonneg hβ0 (ih (k + 1)))
        (by linarith [mul_nonneg (mul_nonneg hρ0 hβ0) (ih 0),
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hβ0) (ih (k + 1))]))
  exact ge_of_tendsto (valueIter_tendsto_apply N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j)
    (Eventually.of_forall fun t ↦ hiter t j)
/-- Uniform upper bound `(1 - β) * V_β(j) ≤ 1 / r` on the discounted value function. -/
theorem discountedValue_le_inv (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) (j : ℕ) :
    (1 - β) * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j ≤ 1 / r := by
  let V := discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam
  let S : ℝ := ⨆ k : ℕ, V k
  have hbdd : BddAbove (Set.range (V : ℕ → ℝ)) := V.isBounded_range.bddAbove
  have hS_le : S ≤ 1 / r + β * S := ciSup_le fun k ↦ by
    linarith [discountedValue_bellman N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam k,
      (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr k).le,
      mul_le_mul_of_nonneg_left (le_ciSup hbdd (k + 1)) hβ0,
      min_le_left (β * V (k + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (k + 1))]
  linarith [mul_le_mul_of_nonneg_left (le_ciSup hbdd j) (sub_nonneg.mpr hβ1.le)]
end BellmanOperator

/-! ### Section 2: Monotonicity of the Discounted Value Function -/

section ValueMonotonicity
/-- In the monotone MAoII regime (`|p - r| ≤ 1 - r`), every value iterate is monotone in `j`. -/
theorem valueIter_monotone_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ) (hρ1 : ρ ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (lam : ℝ) (t : ℕ) :
    Monotone (valueIter N hN p r hp hr hr1 hpr ρ β lam t) := by
  have ha_mono := maoiiSeq_monotone N hN hr hpr habs
  induction t with
  | zero => intro j i _; simp
  | succ t ih =>
    intro j i hji; simp only [valueIter_succ, bellmanOp_apply]
    have hV_ji := ih (Nat.succ_le_succ hji)
    refine add_le_add (ha_mono hji) (min_le_min (mul_le_mul_of_nonneg_left hV_ji hβ0) ?_)
    linarith [mul_le_mul_of_nonneg_left hV_ji (mul_nonneg (sub_nonneg.mpr hρ1) hβ0)]
/-- In the monotone MAoII regime (`|p - r| ≤ 1 - r`), `discountedValue` is monotone in `j`. -/
theorem discountedValue_monotone_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) :
    Monotone (discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam) :=
  fun _ _ hji ↦ le_of_tendsto_of_tendsto
    (valueIter_tendsto_apply N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam _)
    (valueIter_tendsto_apply N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam _)
    (Eventually.of_forall fun t ↦
      valueIter_monotone_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ1 β hβ0 lam t hji)
/-- Under strict monotonicity (`|p - r| < 1 - r`), `discountedValue` is monotone in `a_j`. -/
theorem discountedValue_monotone_in_maoii_of_strict (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| < 1 - r) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ)
    {j i : ℕ} (hji : maoiiSeq N p r j ≤ maoiiSeq N p r i) :
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j ≤
      discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam i :=
  discountedValue_monotone_of_monotone N hN p r hp hr hr1 hpr habs.le ρ hρ0 hρ1 β hβ0 hβ1 lam
    ((maoiiSeq_strictMono N hN hr hpr habs).le_iff_le.mp hji)

private lemma bellmanOp_sub_of_le (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (lam : ℝ) (V : ℕ →ᵇ ℝ) (j i : ℕ) (hV : V (j + 1) ≤ V (i + 1)) :
    bellmanOp N hN p r hp hr hr1 hpr ρ β lam V j - bellmanOp N hN p r hp hr hr1 hpr ρ β lam V i ≤
      maoiiSeq N p r j - maoiiSeq N p r i := by
  simp only [bellmanOp_apply]
  have h0 : β * V (j + 1) - β * V (i + 1) ≤ 0 := (mul_sub β (V (j + 1)) (V (i + 1))).symm ▸
    mul_nonpos_of_nonneg_of_nonpos hβ0 (sub_nonpos.mpr hV)
  have h1 : (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) -
      (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) ≤ 0 := by
    rw [show (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1)) -
        (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) =
        (1 - ρ) * β * (V (j + 1) - V (i + 1)) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hρ1) hβ0) (sub_nonpos.mpr hV)
  linarith [(min_sub_min_le_max (β * V (j + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1))
    (β * V (i + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1))).trans (max_le h0 h1)]

private lemma bellmanOp_le_of_step_bound (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ1 : β < 1) (lam : ℝ) (V : ℕ →ᵇ ℝ) (j i : ℕ) (hV_nn : 0 ≤ V (j + 1) - V (i + 1))
    (hV_le : V (j + 1) - V (i + 1) ≤ maoiiSeq N p r i - maoiiSeq N p r j) :
    bellmanOp N hN p r hp hr hr1 hpr ρ β lam V j ≤
      bellmanOp N hN p r hp hr hr1 hpr ρ β lam V i := by
  simp only [bellmanOp_apply]
  have hb0 : β * V (j + 1) ≤ β * V (i + 1) + (maoiiSeq N p r i - maoiiSeq N p r j) := by
    linarith [mul_le_mul_of_nonneg_right hβ1.le hV_nn]
  have hb1 : lam + ρ * β * V 0 + (1 - ρ) * β * V (j + 1) ≤
      (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) + (maoiiSeq N p r i - maoiiSeq N p r j) := by
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : (1 - ρ) * β ≤ 1) hV_nn]
  have hmin := (min_add_add_right (β * V (i + 1))
    (lam + ρ * β * V 0 + (1 - ρ) * β * V (i + 1)) (maoiiSeq N p r i - maoiiSeq N p r j)).symm ▸
    le_min ((min_le_left _ _).trans hb0) ((min_le_right _ _).trans hb1)
  linarith

/-- Four-invariant simultaneous induction for value iteration in the oscillating volatile
regime (`1 - r < |p - r|`, `IsVolatileSource N p r`). -/
theorem valueIter_oscillating_invariants (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) (t : ℕ) :
    let V := valueIter N hN p r hp hr hr1 hpr ρ β lam t
    (∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → V j ≤ V i) ∧
    (∀ k : ℕ, V (2 * k + 1) - V (2 * k + 3) ≤
      maoiiSeq N p r (2 * k + 2) - maoiiSeq N p r (2 * k)) ∧
    (∀ k : ℕ, V (2 * k + 4) - V (2 * k + 2) ≤
      maoiiSeq N p r (2 * k + 1) - maoiiSeq N p r (2 * k + 3)) ∧
    (∀ k : ℕ, V (2 * k + 1) - V (2 * k + 2) ≤
      maoiiSeq N p r (2 * k + 1) - maoiiSeq N p r (2 * k)) := by
  have heven_mono := maoiiSeq_even_monotone N hN hp hr hpr habs
  have hodd_anti := maoiiSeq_odd_antitone N hN hp hr hpr habs hvol
  have heven_le_odd := maoiiSeq_even_le_odd N hN hp hr hpr habs hvol
  have habs_anti := abs_maoiiSeq_add_two_sub_antitone N hN hp hr hpr habs hvol
  have hev_step : ∀ m : ℕ, maoiiSeq N p r (2 * m) ≤ maoiiSeq N p r (2 * m + 2) := fun m ↦ by
    simpa [Nat.succ_eq_add_one, Nat.mul_add] using heven_mono (Nat.le_succ m)
  have hod_step : ∀ m : ℕ, maoiiSeq N p r (2 * m + 3) ≤ maoiiSeq N p r (2 * m + 1) := fun m ↦ by
    simpa [Nat.succ_eq_add_one, Nat.mul_add] using hodd_anti (Nat.le_succ m)
  induction t with
  | zero =>
    exact ⟨fun j i _ ↦ by simp, fun k ↦ by simp [hev_step k], fun k ↦ by simp [hod_step k],
      fun k ↦ by simp [heven_le_odd k k]⟩
  | succ t ih =>
    rcases ih with ⟨ih_a, ih_b, ih_c, ih_d⟩
    let V := valueIter N hN p r hp hr hr1 hpr ρ β lam t
    let V' := valueIter N hN p r hp hr hr1 hpr ρ β lam (t + 1)
    have hV'_even_step : ∀ k : ℕ, V' (2 * k) ≤ V' (2 * k + 2) := fun k ↦
      bellmanOp_le_of_step_bound N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ1 lam V
        (2 * k) (2 * k + 2) (sub_nonneg.mpr (ih_a _ _ (hod_step k))) (ih_b k)
    have hV'_even_mono : Monotone (fun k ↦ V' (2 * k)) :=
      monotone_nat_of_le_succ fun k ↦ (hV'_even_step k).trans_eq (by ring_nf)
    have hV'_odd_step : ∀ k : ℕ, V' (2 * k + 3) ≤ V' (2 * k + 1) := fun k ↦
      bellmanOp_le_of_step_bound N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ1 lam V
        (2 * k + 3) (2 * k + 1) (sub_nonneg.mpr (ih_a _ _ (hev_step (k + 1)))) (ih_c k)
    have hV'_odd_anti : Antitone (fun k ↦ V' (2 * k + 1)) :=
      antitone_nat_of_succ_le fun k ↦ by simpa [Nat.mul_add, Nat.add_assoc] using hV'_odd_step k
    have hV'_even_le_odd_same : ∀ k : ℕ, V' (2 * k) ≤ V' (2 * k + 1) := fun k ↦
      bellmanOp_le_of_step_bound N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ1 lam V (2 * k) (2 * k + 1)
        (sub_nonneg.mpr (ih_a _ _ (by simpa [Nat.mul_add] using heven_le_odd (k + 1) k))) (ih_d k)
    have h_a' : ∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → V' j ≤ V' i := by
      intro j i hji
      rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
        rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show k + k = 2 * k by ring, show m + m = 2 * m by ring] at hji ⊢
        exact hV'_even_mono ((maoiiSeq_even_strictMono N hN hp hr hr1 hpr habs).le_iff_le.mp hji)
      · rw [show k + k = 2 * k by ring]
        rcases le_total k m with hkm | hmk
        · exact (hV'_even_mono hkm).trans (hV'_even_le_odd_same m)
        · exact (hV'_even_le_odd_same k).trans (hV'_odd_anti hmk)
      · rw [show m + m = 2 * m by ring] at hji
        exact absurd hji (not_le_of_gt (maoiiSeq_even_lt_odd N hN hp hr hr1 hpr habs hvol m k))
      · exact hV'_odd_anti (not_lt.mp fun hlt ↦
          absurd (maoiiSeq_odd_strictAnti N hN hp hr hr1 hpr habs hvol hlt) (not_lt_of_ge hji))
    have h_b' : ∀ k : ℕ, V' (2 * k + 1) - V' (2 * k + 3) ≤
        maoiiSeq N p r (2 * k + 2) - maoiiSeq N p r (2 * k) := fun k ↦ by
      have hsub1 : V' (2 * k + 1) - V' (2 * k + 3) ≤
          maoiiSeq N p r (2 * k + 1) - maoiiSeq N p r (2 * k + 3) :=
        bellmanOp_sub_of_le N hN p r hp hr hr1 hpr ρ hρ1 β hβ0 lam V
          (2 * k + 1) (2 * k + 3) (ih_a _ _ (hev_step (k + 1)))
      have habs_k := habs_anti (Nat.le_succ (2 * k)); dsimp only at habs_k
      rw [abs_of_nonpos (sub_nonpos.mpr (hod_step k)),
        abs_of_nonneg (sub_nonneg.mpr (hev_step k))] at habs_k
      linarith
    have h_c' : ∀ k : ℕ, V' (2 * k + 4) - V' (2 * k + 2) ≤
        maoiiSeq N p r (2 * k + 1) - maoiiSeq N p r (2 * k + 3) := fun k ↦ by
      have hsub1 : V' (2 * k + 4) - V' (2 * k + 2) ≤
          maoiiSeq N p r (2 * k + 4) - maoiiSeq N p r (2 * k + 2) :=
        bellmanOp_sub_of_le N hN p r hp hr hr1 hpr ρ hρ1 β hβ0 lam V
          (2 * k + 4) (2 * k + 2) (ih_a _ _ (hod_step (k + 1)))
      have habs_k := habs_anti (Nat.le_succ (2 * k + 1)); dsimp only at habs_k
      have h24 : maoiiSeq N p r (2 * k + 2) ≤ maoiiSeq N p r (2 * k + 2 + 2) := by
        simpa [Nat.mul_add] using hev_step (k + 1)
      have h31 : maoiiSeq N p r (2 * k + 1 + 2) ≤ maoiiSeq N p r (2 * k + 1) := by
        simpa [Nat.add_assoc] using hod_step k
      rw [show (2 * k + 1).succ = 2 * k + 2 by omega,
        abs_of_nonneg (sub_nonneg.mpr h24), abs_of_nonpos (sub_nonpos.mpr h31)] at habs_k
      linarith
    have h_d' : ∀ k : ℕ, V' (2 * k + 1) - V' (2 * k + 2) ≤
        maoiiSeq N p r (2 * k + 1) - maoiiSeq N p r (2 * k) := fun k ↦ by
      have h23 : maoiiSeq N p r (2 * k + 2) ≤ maoiiSeq N p r (2 * k + 3) := by
        simpa [Nat.mul_add] using heven_le_odd (k + 1) (k + 1)
      have hsub1 : V' (2 * k + 1) - V' (2 * k + 2) ≤
          maoiiSeq N p r (2 * k + 1) - maoiiSeq N p r (2 * k + 2) :=
        bellmanOp_sub_of_le N hN p r hp hr hr1 hpr ρ hρ1 β hβ0 lam V
          (2 * k + 1) (2 * k + 2) (ih_a _ _ h23)
      linarith [hev_step k]
    exact ⟨h_a', h_b', h_c', h_d'⟩

/-- In the oscillating volatile regime (`1 - r < |p - r|`, `IsVolatileSource N p r`),
`discountedValue` is monotone in `a_j`. -/
theorem discountedValue_monotone_in_maoii_of_oscillating (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) {j i : ℕ} (hji : maoiiSeq N p r j ≤ maoiiSeq N p r i) :
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j ≤
      discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam i :=
  le_of_tendsto_of_tendsto
    (valueIter_tendsto_apply N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j)
    (valueIter_tendsto_apply N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam i)
    (Eventually.of_forall fun t ↦ (valueIter_oscillating_invariants N hN p r hp hr hr1 hpr habs hvol
      ρ hρ0 hρ1 β hβ0 hβ1 lam t).1 j i hji)

/-- Monotonicity of `discountedValue` in `a_j` across both non-boundary regimes. -/
theorem discountedValue_monotone_in_maoii (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ)
    (hreg : |p - r| < 1 - r ∨ (1 - r < |p - r| ∧ IsVolatileSource N p r))
    {j i : ℕ} (hji : maoiiSeq N p r j ≤ maoiiSeq N p r i) :
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j ≤
      discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam i := by
  rcases hreg with hlt | ⟨hgt, hvol⟩
  · exact discountedValue_monotone_in_maoii_of_strict N hN p r hp hr hr1 hpr hlt ρ hρ0 hρ1 β hβ0
      hβ1 lam hji
  · exact discountedValue_monotone_in_maoii_of_oscillating N hN p r hp hr hr1 hpr hgt hvol ρ hρ0
      hρ1 β hβ0 hβ1 lam hji

end ValueMonotonicity

/-! ### Section 3: Discounted Threshold Policy and Erratum 1 Counterexample -/

section DiscountedThreshold

/-- Action-advantage function `ΔV_β(j) = λ + ρ β (V_β(0) - V_β(j + 1))` comparing active (`1`)
versus passive (`0`) scheduling at state `j`. -/
def discountedActionDiff (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) (j : ℕ) : ℝ :=
  lam + ρ * β * (discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam 0 -
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1))

lemma discountedActionDiff_def (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) (j : ℕ) :
    discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j =
      lam + ρ * β * (discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam 0 -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1)) := rfl

/-- Decomposition of the discounted Bellman equation in terms of `discountedActionDiff`. -/
theorem discountedValue_eq_add_min_actionDiff (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) (j : ℕ) :
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j =
      maoiiSeq N p r j +
        β * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1) +
        min 0 (discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j) := by
  rw [discountedValue_bellman N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j,
    show lam + ρ * β * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam 0 +
      (1 - ρ) * β * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1) =
      β * discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam (j + 1) +
        discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j by
      simp only [discountedActionDiff]; ring, min_self_add]; ring

/-- In the monotone regime (`|p - r| ≤ 1 - r`), `discountedActionDiff` is antitone in `j`. -/
theorem discountedActionDiff_antitone_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) :
    Antitone (discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam) := by
  intro j i hji; simp only [discountedActionDiff]
  have hV := discountedValue_monotone_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ0 hρ1 β hβ0 hβ1
    lam (Nat.succ_le_succ hji)
  nlinarith [mul_nonneg hρ0 hβ0]

/-- In the monotone regime (`|p - r| ≤ 1 - r`), the optimal discounted policy is an increasing
threshold policy in `j` (with threshold `⊤` when passive is always optimal). -/
theorem discounted_threshold_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) :
    ∃ n : WithTop ℕ, ∀ j : ℕ,
      ((j : WithTop ℕ) < n →
        0 ≤ discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j) ∧
      (n ≤ (j : WithTop ℕ) →
        discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j < 0) := by
  classical
  let Δ := discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam
  by_cases hneg : ∃ j : ℕ, Δ j < 0
  · refine ⟨(Nat.find hneg : WithTop ℕ), fun j ↦
      ⟨fun hj ↦ not_lt.mp (Nat.find_min hneg (WithTop.coe_lt_coe.mp hj)),
       fun hj ↦ (discountedActionDiff_antitone_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ0 hρ1
         β hβ0 hβ1 lam (WithTop.coe_le_coe.mp hj)).trans_lt (Nat.find_spec hneg)⟩⟩
  · push Not at hneg; exact ⟨⊤, fun j ↦ ⟨fun _ ↦ hneg j, fun htop ↦ by simp at htop⟩⟩

/-- Under strict monotonicity (`|p - r| < 1 - r`), the optimal discounted policy is an increasing
threshold policy in the MAoII value `a_j`. -/
theorem discounted_threshold_maoii_of_strict (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| < 1 - r) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (lam : ℝ) :
    ∃ τ : ℝ, ∀ j : ℕ,
      (maoiiSeq N p r j < τ →
        0 ≤ discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j) ∧
      (τ ≤ maoiiSeq N p r j →
        discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j < 0) := by
  obtain ⟨n, hn⟩ :=
    discounted_threshold_of_monotone N hN p r hp hr hr1 hpr habs.le ρ hρ0 hρ1 β hβ0 hβ1 lam
  cases n with
  | top =>
    exact ⟨1 / r, fun j ↦ ⟨fun _ ↦ (hn j).1 (WithTop.coe_lt_top j),
      fun hge ↦ absurd (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr j) (not_lt_of_ge hge)⟩⟩
  | coe m =>
    have hsmono := maoiiSeq_strictMono N hN hr hpr habs
    exact ⟨maoiiSeq N p r m, fun j ↦
      ⟨fun hlt ↦ (hn j).1 (WithTop.coe_lt_coe.mpr (hsmono.lt_iff_lt.mp hlt)),
       fun hge ↦ (hn j).2 (WithTop.coe_le_coe.mpr (hsmono.le_iff_le.mp hge))⟩⟩

/-- In the oscillating volatile regime (`1 - r < |p - r|`, `IsVolatileSource N p r`), the shift
`j ↦ j + 1` reverses the order of `a_j`: `a_j ≤ a_i → a_{i + 1} ≤ a_{j + 1}`. -/
theorem maoiiSeq_succ_antitone_of_oscillating (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) {j i : ℕ} (hji : maoiiSeq N p r j ≤ maoiiSeq N p r i) :
    maoiiSeq N p r (i + 1) ≤ maoiiSeq N p r (j + 1) := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show k + k = 2 * k by ring, show m + m = 2 * m by ring] at hji ⊢
    exact maoiiSeq_odd_antitone N hN hp hr hpr habs hvol
      ((maoiiSeq_even_strictMono N hN hp hr hr1 hpr habs).le_iff_le.mp hji)
  · rw [show k + k = 2 * k by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    exact maoiiSeq_even_le_odd N hN hp hr hpr habs hvol (m + 1) k
  · rw [show m + m = 2 * m by ring] at hji
    exact absurd hji (not_le_of_gt (maoiiSeq_even_lt_odd N hN hp hr hr1 hpr habs hvol m k))
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    exact maoiiSeq_even_monotone N hN hp hr hpr habs (Nat.succ_le_succ (not_lt.mp fun hlt ↦
      absurd (maoiiSeq_odd_strictAnti N hN hp hr hr1 hpr habs hvol hlt) (not_lt_of_ge hji)))

/-- In the oscillating volatile regime (`1 - r < |p - r|`, `IsVolatileSource N p r`),
`discountedActionDiff` is *monotone* (increasing) in `a_j`, opposite to the monotone regime. -/
theorem discountedActionDiff_monotone_in_maoii (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) {j i : ℕ} (hji : maoiiSeq N p r j ≤ maoiiSeq N p r i) :
    discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j ≤
      discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam i := by
  simp only [discountedActionDiff]
  have hV := discountedValue_monotone_in_maoii_of_oscillating N hN p r hp hr hr1 hpr habs hvol
    ρ hρ0 hρ1 β hβ0 hβ1 lam
    (maoiiSeq_succ_antitone_of_oscillating N hN p r hp hr hr1 hpr habs hvol hji)
  nlinarith [mul_nonneg hρ0 hβ0]

private lemma decreasing_threshold_of_monotone_in_maoii (N : ℕ) (hN : 2 ≤ N) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (f : ℕ → ℝ)
    (hf_mono : ∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → f j ≤ f i) :
    ∃ τ : ℝ, ∀ j : ℕ, (maoiiSeq N p r j < τ → f j ≤ 0) ∧ (τ < maoiiSeq N p r j → 0 < f j) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S : Set ℕ := {j : ℕ | f j ≤ 0}
  by_cases hS_empty : S = ∅
  · exact ⟨-1, fun j ↦ ⟨fun hlt ↦
      absurd (maoiiSeq_nonneg N hp hr.le hpr j) (not_le_of_gt (by linarith)),
      fun _ ↦ not_le.mp fun hj : j ∈ S ↦ by rw [hS_empty] at hj; exact hj⟩⟩
  · obtain ⟨j₀, hj₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
    by_cases hS_univ : S = Set.univ
    · exact ⟨1 / r, fun j ↦ ⟨fun _ ↦ show j ∈ S from hS_univ ▸ Set.mem_univ j,
        fun hgt ↦ absurd (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr j) (not_lt_of_gt hgt)⟩⟩
    · have hA_ne : (maoiiSeq N p r '' S).Nonempty := ⟨maoiiSeq N p r j₀, j₀, hj₀, rfl⟩
      have hA_bdd : BddAbove (maoiiSeq N p r '' S) :=
        ⟨1 / r, fun x ⟨k, _, hkx⟩ ↦ hkx ▸ (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr k).le⟩
      refine ⟨sSup (maoiiSeq N p r '' S), fun j ↦ ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩⟩
      · obtain ⟨x, ⟨i, hiS, rfl⟩, hjx⟩ := (lt_csSup_iff hA_bdd hA_ne).mp hlt
        exact (hf_mono j i hjx.le).trans hiS
      · exact not_le.mp fun hj ↦ absurd (le_csSup hA_bdd ⟨j, hj, rfl⟩) (not_le_of_gt hgt)

/-- Index-set characterization of the repaired decreasing threshold policy in the oscillating
volatile regime (`1 - r < |p - r|`, `IsVolatileSource N p r`). -/
theorem discounted_decreasing_threshold_index_of_oscillating (N : ℕ) (hN : 2 ≤ N) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) :
    let Δ := discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam
    (∃ K : WithTop ℕ,
      (∀ k : ℕ, ((k : WithTop ℕ) < K → Δ (2 * k) ≤ 0) ∧
        (K ≤ (k : WithTop ℕ) → 0 < Δ (2 * k))) ∧
      (∀ m : ℕ, 0 < Δ (2 * m + 1))) ∨
    (∃ M : WithTop ℕ,
      (∀ k : ℕ, Δ (2 * k) ≤ 0) ∧
      (∀ m : ℕ, (M ≤ (m : WithTop ℕ) → Δ (2 * m + 1) ≤ 0) ∧
        ((m : WithTop ℕ) < M → 0 < Δ (2 * m + 1)))) := by
  classical
  intro Δ
  have hΔ_mono : ∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → Δ j ≤ Δ i := fun j i hji ↦
    @discountedActionDiff_monotone_in_maoii N hN p r hp hr hr1 hpr habs hvol ρ hρ0 hρ1 β hβ0 hβ1
      lam j i hji
  by_cases hodd_le : ∃ m : ℕ, Δ (2 * m + 1) ≤ 0
  · refine Or.inr ⟨(Nat.find hodd_le : WithTop ℕ), fun k ↦ ?_, fun m ↦ ⟨fun hm ↦
      (hΔ_mono _ _ (maoiiSeq_odd_antitone N hN hp hr hpr habs hvol
        (WithTop.coe_le_coe.mp hm))).trans (Nat.find_spec hodd_le),
      fun hm ↦ not_le.mp (Nat.find_min hodd_le (WithTop.coe_lt_coe.mp hm))⟩⟩
    obtain ⟨m₀, hm₀⟩ := hodd_le
    exact (hΔ_mono _ _ (maoiiSeq_even_le_odd N hN hp hr hpr habs hvol k m₀)).trans hm₀
  · push Not at hodd_le
    by_cases heven_gt : ∃ k : ℕ, 0 < Δ (2 * k)
    · exact Or.inl ⟨(Nat.find heven_gt : WithTop ℕ), fun k ↦
        ⟨fun hk ↦ not_lt.mp (Nat.find_min heven_gt (WithTop.coe_lt_coe.mp hk)),
         fun hk ↦ (Nat.find_spec heven_gt).trans_le (hΔ_mono _ _
           (maoiiSeq_even_monotone N hN hp hr hpr habs (WithTop.coe_le_coe.mp hk)))⟩, hodd_le⟩
    · push Not at heven_gt
      exact Or.inl ⟨⊤, fun k ↦ ⟨fun _ ↦ heven_gt k, fun htop ↦ by simp at htop⟩, hodd_le⟩

/-- Repaired Theorem 1 (oscillating volatile regime): in `1 - r < |p - r|` with
`IsVolatileSource N p r`, the optimal discounted policy is a *decreasing* threshold policy in `a_j`,
choosing active (`ΔV_β(j) ≤ 0`) for `a_j < τ` and passive (`0 < ΔV_β(j)`) for `τ < a_j`. -/
theorem discounted_decreasing_threshold_of_oscillating (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (lam : ℝ) :
    ∃ τ : ℝ, ∀ j : ℕ,
      (maoiiSeq N p r j < τ →
        discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j ≤ 0) ∧
      (τ < maoiiSeq N p r j →
        0 < discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j) :=
  decreasing_threshold_of_monotone_in_maoii N hN p r hp hr hr1 hpr
    (discountedActionDiff N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam)
    (fun j i hji ↦ @discountedActionDiff_monotone_in_maoii N hN p r hp hr hr1 hpr habs hvol ρ hρ0
      hρ1 β hβ0 hβ1 lam j i hji)

/-- **Erratum 1 counterexample (Section 3.2, Theorem 1, Appendix A)**: at `N = 2`, `p = 1 / 10`,
`r = 9 / 10`, `ρ = 1 / 2`, `β = 9 / 10`, `λ = 1 / 4`, the source is volatile and oscillating
(`1 - r < |p - r|`), and `a_0 < a_2`, yet active scheduling is strictly optimal at `a_0`
(`ΔV_β(0) = -685 / 43043 < 0`) while passive idling is strictly optimal at `a_2`
(`ΔV_β(2) = 104461 / 8608600 > 0`), refuting the claimed increasing threshold in `a_j`. -/
theorem erratum1_discounted_counterexample :
    IsVolatileSource 2 (1 / 10 : ℝ) (9 / 10) ∧
    1 - (9 / 10 : ℝ) < |(1 / 10 : ℝ) - 9 / 10| ∧
    maoiiSeq 2 (1 / 10) (9 / 10) 0 < maoiiSeq 2 (1 / 10) (9 / 10) 2 ∧
    discountedActionDiff 2 le_rfl (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (1 / 2) (by norm_num) (by norm_num) (9 / 10) (by norm_num) (by norm_num)
      (1 / 4) 0 < 0 ∧
    0 < discountedActionDiff 2 le_rfl (1 / 10) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (1 / 2) (by norm_num) (by norm_num) (9 / 10) (by norm_num) (by norm_num)
      (1 / 4) 2 := by
  have ha_formula : ∀ j : ℕ, maoiiSeq 2 (1 / 10 : ℝ) (9 / 10) j =
      5 / 9 + (5 / 9) * (-4 / 5 : ℝ) ^ (j + 1) - (10 / 9) * (1 / 10 : ℝ) ^ (j + 1) := fun j ↦ by
    rw [maoiiSeq_eq 2 le_rfl (by norm_num) (by norm_num) j]; ring
  have ha0 : maoiiSeq 2 (1 / 10 : ℝ) (9 / 10) 0 = 0 := by rw [ha_formula 0]; norm_num
  have ha2 : maoiiSeq 2 (1 / 10 : ℝ) (9 / 10) 2 = 27 / 100 := by rw [ha_formula 2]; norm_num
  let vFun : ℕ → ℝ
    | 0 => 222065 / 43043
    | j + 1 => 50 / 9 + (125 / 387) * (-4 / 5 : ℝ) ^ (j + 2) -
        (1000 / 819) * (1 / 10 : ℝ) ^ (j + 2)
  have hv_bdd : ∀ x y : ℕ, dist (vFun x) (vFun y) ≤ 20 := by
    have hpt : ∀ k : ℕ, |vFun k - 50 / 9| ≤ 5 := fun k ↦ by
      cases k with
      | zero => simp [vFun]; norm_num
      | succ j =>
        dsimp only [vFun]
        have htri := abs_add_le (125 / 387 * (-4 / 5 : ℝ) ^ (j + 2))
          ((-(1000 / 819)) * (1 / 10 : ℝ) ^ (j + 2))
        have h1 : |125 / 387 * (-4 / 5 : ℝ) ^ (j + 2)| ≤ 125 / 387 := by
          rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 125 / 387)]
          exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (abs_nonneg _) (by norm_num))
        have h2 : |(-(1000 / 819)) * (1 / 10 : ℝ) ^ (j + 2)| ≤ 1000 / 819 := by
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1000 / 819)]
          exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (abs_nonneg _) (by norm_num))
        rw [show (50 / 9 + 125 / 387 * (-4 / 5 : ℝ) ^ (j + 2) -
            1000 / 819 * (1 / 10 : ℝ) ^ (j + 2)) - 50 / 9 =
            125 / 387 * (-4 / 5 : ℝ) ^ (j + 2) + (-(1000 / 819)) * (1 / 10 : ℝ) ^ (j + 2) by ring]
        linarith
    intro x y
    rw [Real.dist_eq, show vFun x - vFun y = (vFun x - 50 / 9) - (vFun y - 50 / 9) by ring]
    linarith [abs_sub (vFun x - 50 / 9) (vFun y - 50 / 9), hpt x, hpt y]
  let V_exact : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfDiscrete vFun 20 hv_bdd
  have hV_fix : bellmanOp 2 le_rfl (1 / 10 : ℝ) (9 / 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (1 / 2) (9 / 10) (1 / 4) V_exact = V_exact := by
    ext j; rw [bellmanOp_apply]
    change maoiiSeq 2 (1 / 10) (9 / 10) j + min ((9 / 10 : ℝ) * vFun (j + 1))
      ((1 / 4 : ℝ) + (1 / 2 : ℝ) * (9 / 10 : ℝ) * vFun 0 +
        (1 - (1 / 2 : ℝ)) * (9 / 10 : ℝ) * vFun (j + 1)) = vFun j
    cases j with
    | zero => rw [ha0]; dsimp only [vFun]; norm_num
    | succ k =>
      have hv_le : vFun (k + 2) ≤ vFun 0 + 5 / 9 := by
        change 50 / 9 + (125 / 387) * (-4 / 5 : ℝ) ^ (k + 3) -
            (1000 / 819) * (1 / 10 : ℝ) ^ (k + 3) ≤ 222065 / 43043 + 5 / 9
        have hpow5 : (-4 / 5 : ℝ) ^ (k + 3) ≤ (4 / 5 : ℝ) ^ 4 := by
          cases k with
          | zero => norm_num
          | succ k' =>
            have habs : |(-4 / 5 : ℝ) ^ (k' + 4)| ≤ (4 / 5 : ℝ) ^ 4 := by
              have hbase : |(-4 / 5 : ℝ)| ≤ (4 / 5 : ℝ) := by norm_num
              calc |(-4 / 5 : ℝ) ^ (k' + 4)|
                  = |(-4 / 5 : ℝ)| ^ (k' + 4) := abs_pow _ _
                _ ≤ (4 / 5 : ℝ) ^ (k' + 4) := pow_le_pow_left₀ (abs_nonneg _) hbase _
                _ ≤ (4 / 5 : ℝ) ^ 4 :=
                  pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            linarith [le_abs_self ((-4 / 5 : ℝ) ^ (k' + 4))]
        linarith [show (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (k + 3) by positivity]
      have hmin_eq : min ((9 / 10 : ℝ) * vFun (k + 2))
          ((1 / 4 : ℝ) + (1 / 2 : ℝ) * (9 / 10 : ℝ) * vFun 0 +
            (1 - (1 / 2 : ℝ)) * (9 / 10 : ℝ) * vFun (k + 2)) =
          (9 / 10 : ℝ) * vFun (k + 2) := min_eq_left (by linarith)
      rw [hmin_eq, ha_formula (k + 1)]
      change (5 / 9 + (5 / 9) * (-4 / 5 : ℝ) ^ (k + 2) - (10 / 9) * (1 / 10 : ℝ) ^ (k + 2)) +
        (9 / 10 : ℝ) * (50 / 9 + (125 / 387) * (-4 / 5 : ℝ) ^ (k + 3) -
          (1000 / 819) * (1 / 10 : ℝ) ^ (k + 3)) =
        50 / 9 + (125 / 387) * (-4 / 5 : ℝ) ^ (k + 2) - (1000 / 819) * (1 / 10 : ℝ) ^ (k + 2)
      rw [pow_succ (-4 / 5 : ℝ) (k + 2), pow_succ (1 / 10 : ℝ) (k + 2)]; ring
  have hV_eq : V_exact = discountedValue 2 le_rfl (1 / 10 : ℝ) (9 / 10) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) (9 / 10)
      (by norm_num) (by norm_num) (1 / 4) :=
    (contractingWith_bellmanOp 2 le_rfl (1 / 10 : ℝ) (9 / 10) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) (9 / 10) (by norm_num)
      (by norm_num) (1 / 4)).fixedPoint_unique hV_fix
  refine ⟨by rw [isVolatileSource_iff]; norm_num, by norm_num, by linarith, ?_, ?_⟩
  · rw [discountedActionDiff_def, ← hV_eq]; simp [V_exact, vFun]; norm_num
  · rw [discountedActionDiff_def, ← hV_eq]; simp [V_exact, vFun]; norm_num

end DiscountedThreshold

/-! ### Section 4: Uniform Oscillation Bound, Vanishing Discount, and Average Bellman Optimality -/

section VanishingDiscount

private lemma discountedValue_sub_zero_le_explicit_aux (N : ℕ) (hN : 2 ≤ N) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (lam : ℝ) (hlam : 0 ≤ lam) (j : ℕ) :
    discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
      discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0 ≤
      (1 / r + lam) / ρ := by
  let V := discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam
  let S : ℝ := ⨆ k : ℕ, V k
  have hbdd : BddAbove (Set.range (V : ℕ → ℝ)) := V.isBounded_range.bddAbove
  have hV0_nn := discountedValue_nonneg N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam hlam 0
  have hS_nn : 0 ≤ S := hV0_nn.trans (le_ciSup hbdd 0)
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hS_le : S ≤ 1 / r + lam + ρ * V 0 + (1 - ρ) * S := ciSup_le fun k ↦ by
    linarith [discountedValue_bellman N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam k,
      (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr k).le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hV0_nn hβ1.le) hρ0.le,
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h1ρ hβ1.le) hS_nn,
      mul_le_mul_of_nonneg_left (le_ciSup hbdd (k + 1)) (mul_nonneg h1ρ hβ0),
      min_le_right (β * V (k + 1)) (lam + ρ * β * V 0 + (1 - ρ) * β * V (k + 1))]
  have hS_sub : S - V 0 ≤ (1 / r + lam) / ρ := (le_div_iff₀' hρ0).mpr (by linarith)
  linarith [le_ciSup hbdd j]

private lemma discountedValue_sub_zero_bound_of_ge_zero (N : ℕ) (hN : 2 ≤ N) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlow_all : ∀ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : ℕ),
      discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0 ≤
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : ℕ),
      0 ≤ discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0 ∧
      |discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0| ≤ K := by
  refine ⟨(1 / r + lam) / ρ, by positivity, fun β hβ0 hβ1 j ↦ ?_⟩
  have hlow := sub_nonneg.mpr (hlow_all β hβ0 hβ1 j)
  exact ⟨hlow, (abs_of_nonneg hlow).le.trans
    (discountedValue_sub_zero_le_explicit_aux N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam
      hlam j)⟩

/-- Uniform relative oscillation bound for `discountedValue` in the monotone regime
(`|p - r| ≤ 1 - r`). -/
theorem discountedValue_sub_zero_bound_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : ℕ),
      0 ≤ discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0 ∧
      |discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0| ≤ K :=
  discountedValue_sub_zero_bound_of_ge_zero N hN p r hp hr hr1 hpr ρ hρ0 hρ1 lam hlam
    fun β hβ0 hβ1 j ↦ discountedValue_monotone_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ0.le
      hρ1 β hβ0 hβ1 lam (Nat.zero_le j)

/-- **Uniform relative value bound (Theorem 3a)**: for a volatile source with `0 < ρ ≤ 1` and
`0 ≤ λ`, `0 ≤ V_β(j) - V_β(0) ≤ (1 / r + λ) / ρ` uniformly over all `0 ≤ β < 1` and `j : ℕ`. -/
theorem discountedValue_sub_zero_bound (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (hvol : IsVolatileSource N p r) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : ℕ),
      0 ≤ discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0 ∧
      |discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0 hβ1 lam 0| ≤ K := by
  refine discountedValue_sub_zero_bound_of_ge_zero N hN p r hp hr hr1 hpr ρ hρ0 hρ1 lam hlam
    fun β hβ0 hβ1 j ↦ ?_
  rcases le_or_gt |p - r| (1 - r) with habs | habs
  · exact discountedValue_monotone_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ0.le hρ1 β hβ0 hβ1
      lam (Nat.zero_le j)
  · have : NeZero N := ⟨by omega⟩
    exact discountedValue_monotone_in_maoii_of_oscillating N hN p r hp hr hr1 hpr habs hvol ρ
      hρ0.le hρ1 β hβ0 hβ1 lam (by rw [maoiiSeq_zero]; exact maoiiSeq_nonneg N hp hr.le hpr j)

private def vanishingBeta (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma vanishingBeta_nonneg (n : ℕ) : 0 ≤ vanishingBeta n :=
  sub_nonneg.mpr <| div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private lemma vanishingBeta_lt_one (n : ℕ) : vanishingBeta n < 1 :=
  sub_lt_self _ <| div_pos one_pos (by positivity)

/-- **Theorem 2**: under the uniform boundedness
hypothesis `|V_β(j) - V_β(0)| ≤ K` for all `0 ≤ β < 1` and `j : ℕ`, there exist a discount
sequence `βseq n → 1⁻`, an average cost `θ = lim_{n → ∞} (1 - βseq n) V_{βseq n}(0)`, and a
bounded differential value function `V j = lim_{n → ∞} (V_{βseq n}(j) - V_{βseq n}(0))` solving
the average-cost Bellman optimality equation. -/
theorem vanishing_discount_subseq_limit (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (lam : ℝ)
    (hlam : 0 ≤ lam) (K : ℝ)
    (hbound : ∀ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (j : ℕ),
      |discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 β hβ0 hβ1 lam 0| ≤ K) :
    ∃ (θ : ℝ) (V : ℕ → ℝ) (βseq : ℕ → ℝ) (hβ0 : ∀ n, 0 ≤ βseq n) (hβ1 : ∀ n, βseq n < 1),
      Tendsto βseq atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (1 - βseq n) *
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 (βseq n) (hβ0 n) (hβ1 n) lam 0)
        atTop (𝓝 θ) ∧
      (∀ j : ℕ, Tendsto (fun n ↦
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 (βseq n) (hβ0 n) (hβ1 n) lam j -
        discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1 (βseq n) (hβ0 n) (hβ1 n) lam 0)
        atTop (𝓝 (V j))) ∧
      V 0 = 0 ∧ (∀ j : ℕ, |V j| ≤ K) ∧
      (∀ j : ℕ, θ + V j = maoiiSeq N p r j +
        min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) := by
  have hβ_lim : Tendsto vanishingBeta atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    change Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
    simpa using tendsto_const_nhds.sub hinv
  let Vn : ℕ → (ℕ →ᵇ ℝ) := fun n ↦ discountedValue N hN p r hp hr hr1 hpr ρ hρ0 hρ1
    (vanishingBeta n) (vanishingBeta_nonneg n) (vanishingBeta_lt_one n) lam
  let xSeq : ℕ → Set.Icc (0 : ℝ) (1 / r) × (ℕ → Set.Icc (-K) K) := fun n ↦
    (⟨(1 - vanishingBeta n) * Vn n 0,
      mul_nonneg (sub_nonneg.mpr (vanishingBeta_lt_one n).le)
        (discountedValue_nonneg N hN p r hp hr hr1 hpr ρ hρ0 hρ1 _ _ _ lam hlam 0),
      discountedValue_le_inv N hN p r hp hr hr1 hpr ρ hρ0 hρ1 _ _ _ lam 0⟩,
     fun j ↦ ⟨Vn n j - Vn n 0, abs_le.mp (hbound _ _ _ j)⟩)
  have : CompactSpace (Set.Icc (0 : ℝ) (1 / r)) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (Set.Icc (-K) K) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨xLim, _, φ, hφ_mono, hx_lim⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (xSeq n))
  let θ : ℝ := (xLim.1 : ℝ); let V : ℕ → ℝ := fun j ↦ (xLim.2 j : ℝ)
  have hβ_sub : Tendsto (fun m ↦ vanishingBeta (φ m)) atTop (𝓝 1) :=
    hβ_lim.comp hφ_mono.tendsto_atTop
  have hθ_lim : Tendsto (fun m ↦ (1 - vanishingBeta (φ m)) * Vn (φ m) 0) atTop (𝓝 θ) :=
    (continuous_subtype_val.comp continuous_fst).tendsto xLim |>.comp hx_lim
  have hV_lim : ∀ j : ℕ, Tendsto (fun m ↦ Vn (φ m) j - Vn (φ m) 0) atTop (𝓝 (V j)) := fun j ↦
    (continuous_subtype_val.comp
      ((continuous_apply (A := fun _ : ℕ ↦ Set.Icc (-K) K) j).comp continuous_snd)).tendsto
      xLim |>.comp hx_lim
  have hV0 : V 0 = 0 := tendsto_nhds_unique (hV_lim 0) (by simp)
  have hBell : ∀ j : ℕ, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)) := fun j ↦ by
    have hb0 : Tendsto (fun m ↦ vanishingBeta (φ m) * (Vn (φ m) (j + 1) - Vn (φ m) 0)) atTop
        (𝓝 (V (j + 1))) := by have := hβ_sub.mul (hV_lim (j + 1)); rwa [one_mul] at this
    have hb1 : Tendsto (fun m ↦ lam + ρ * (Vn (φ m) 0 - Vn (φ m) 0) +
        (1 - ρ) * vanishingBeta (φ m) * (Vn (φ m) (j + 1) - Vn (φ m) 0)) atTop
        (𝓝 (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (hV_lim 0))).add
        (by simpa [mul_assoc] using (tendsto_const_nhds.mul (hβ_sub.mul (hV_lim (j + 1)))))
    have heq_m : ∀ m : ℕ,
        maoiiSeq N p r j + min (vanishingBeta (φ m) * (Vn (φ m) (j + 1) - Vn (φ m) 0))
          (lam + ρ * (Vn (φ m) 0 - Vn (φ m) 0) +
            (1 - ρ) * vanishingBeta (φ m) * (Vn (φ m) (j + 1) - Vn (φ m) 0)) =
        (1 - vanishingBeta (φ m)) * Vn (φ m) 0 + (Vn (φ m) j - Vn (φ m) 0) := fun m ↦ by
      have hbell_m : Vn (φ m) j = maoiiSeq N p r j + min (vanishingBeta (φ m) * Vn (φ m) (j + 1))
          (lam + ρ * vanishingBeta (φ m) * Vn (φ m) 0 +
            (1 - ρ) * vanishingBeta (φ m) * Vn (φ m) (j + 1)) :=
        discountedValue_bellman N hN p r hp hr hr1 hpr ρ hρ0 hρ1 (vanishingBeta (φ m))
          (vanishingBeta_nonneg (φ m)) (vanishingBeta_lt_one (φ m)) lam j
      rw [show vanishingBeta (φ m) * (Vn (φ m) (j + 1) - Vn (φ m) 0) =
          vanishingBeta (φ m) * Vn (φ m) (j + 1) - vanishingBeta (φ m) * Vn (φ m) 0 by ring,
        show lam + ρ * (Vn (φ m) 0 - Vn (φ m) 0) +
          (1 - ρ) * vanishingBeta (φ m) * (Vn (φ m) (j + 1) - Vn (φ m) 0) =
          (lam + ρ * vanishingBeta (φ m) * Vn (φ m) 0 +
            (1 - ρ) * vanishingBeta (φ m) * Vn (φ m) (j + 1)) -
            vanishingBeta (φ m) * Vn (φ m) 0 by ring, min_sub_sub_right]
      linarith
    exact tendsto_nhds_unique (hθ_lim.add (hV_lim j))
      ((tendsto_const_nhds.add (hb0.min hb1)).congr heq_m)
  exact ⟨θ, V, fun m ↦ vanishingBeta (φ m), fun m ↦ vanishingBeta_nonneg (φ m),
    fun m ↦ vanishingBeta_lt_one (φ m), hβ_sub, hθ_lim, hV_lim, hV0,
    fun j ↦ abs_le.mpr (xLim.2 j).2, hBell⟩

/-- Vanishing-discount average Bellman equation in the monotone regime (`|p - r| ≤ 1 - r`). -/
theorem vanishing_discount_avg_bellman_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (θ : ℝ) (V : ℕ → ℝ),
      V 0 = 0 ∧ (∀ j : ℕ, 0 ≤ V j ∧ V j ≤ (1 / r + lam) / ρ) ∧ Monotone V ∧
      (∀ j : ℕ, θ + V j = maoiiSeq N p r j +
        min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) := by
  obtain ⟨θ, V, βseq, hβ0, hβ1, _, _, hV_lim, hV0, hV_abs, hBell⟩ :=
    vanishing_discount_subseq_limit N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 lam hlam
      ((1 / r + lam) / ρ) fun β hβ0 hβ1 j ↦ by
        have hlo := discountedValue_monotone_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ0.le hρ1
          β hβ0 hβ1 lam (Nat.zero_le j)
        have hhi := discountedValue_sub_zero_le_explicit_aux N hN p r hp hr hr1 hpr ρ hρ0 hρ1
          β hβ0 hβ1 lam hlam j
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; exact hhi
  have hmono : Monotone V := fun j i hji ↦ le_of_tendsto_of_tendsto (hV_lim j) (hV_lim i)
    (Eventually.of_forall fun m ↦ sub_le_sub_right (discountedValue_monotone_of_monotone N hN p r
      hp hr hr1 hpr habs ρ hρ0.le hρ1 (βseq m) (hβ0 m) (hβ1 m) lam hji) _)
  exact ⟨θ, V, hV0, fun j ↦ ⟨hV0 ▸ hmono (Nat.zero_le j), (abs_le.mp (hV_abs j)).2⟩, hmono, hBell⟩

/-- **Vanishing-discount average Bellman equation (Theorems 2–3)**: combining
`vanishing_discount_subseq_limit` with the explicit uniform bound `(1/r + λ)/ρ` yields an average
cost `θ` and bounded differential value function `V` (`V 0 = 0`, `0 ≤ V j ≤ (1/r + λ)/ρ`,
monotone in `a_j`) solving the average Bellman optimality equation. -/
theorem vanishing_discount_avg_bellman (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ)
    (hlam : 0 ≤ lam) (hreg : |p - r| < 1 - r ∨ (1 - r < |p - r| ∧ IsVolatileSource N p r)) :
    ∃ (θ : ℝ) (V : ℕ → ℝ),
      V 0 = 0 ∧ (∀ j : ℕ, 0 ≤ V j ∧ V j ≤ (1 / r + lam) / ρ) ∧
      (∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → V j ≤ V i) ∧
      (∀ j : ℕ, θ + V j = maoiiSeq N p r j +
        min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) := by
  have : NeZero N := ⟨by omega⟩
  have h0j : ∀ j : ℕ, maoiiSeq N p r 0 ≤ maoiiSeq N p r j := fun j ↦ by
    rw [maoiiSeq_zero]; exact maoiiSeq_nonneg N hp hr.le hpr j
  obtain ⟨θ, V, βseq, hβ0, hβ1, _, _, hV_lim, hV0, hV_abs, hBell⟩ :=
    vanishing_discount_subseq_limit N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 lam hlam
      ((1 / r + lam) / ρ) fun β hβ0 hβ1 j ↦ by
        have hlo := discountedValue_monotone_in_maoii N hN p r hp hr hr1 hpr ρ hρ0.le hρ1 β hβ0
          hβ1 lam hreg (h0j j)
        have hhi := discountedValue_sub_zero_le_explicit_aux N hN p r hp hr hr1 hpr ρ hρ0 hρ1
          β hβ0 hβ1 lam hlam j
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; exact hhi
  have hmono : ∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → V j ≤ V i := fun j i hji ↦
    le_of_tendsto_of_tendsto (hV_lim j) (hV_lim i) (Eventually.of_forall fun m ↦
      sub_le_sub_right (discountedValue_monotone_in_maoii N hN p r hp hr hr1 hpr ρ hρ0.le hρ1
        (βseq m) (hβ0 m) (hβ1 m) lam hreg hji) _)
  exact ⟨θ, V, hV0, fun j ↦ ⟨hV0 ▸ hmono 0 j (h0j j), (abs_le.mp (hV_abs j)).2⟩, hmono, hBell⟩

/-- Average-cost action-advantage function `ΔV(j) = λ + ρ (V(0) - V(j + 1))`. -/
def avgActionDiff (V : ℕ → ℝ) (ρ lam : ℝ) (j : ℕ) : ℝ := lam + ρ * (V 0 - V (j + 1))

lemma avgActionDiff_def (V : ℕ → ℝ) (ρ lam : ℝ) (j : ℕ) :
    avgActionDiff V ρ lam j = lam + ρ * (V 0 - V (j + 1)) := rfl

/-- **Theorem 4 (monotone regime)**: in `|p - r| ≤ 1 - r`, there exists a solution `(θ, V)` to
the average Bellman equation whose optimal stationary policy is an increasing threshold policy in
the age index `j` (with threshold `⊤` when passive is always optimal). -/
theorem average_bellman_threshold_of_monotone (N : ℕ) (hN : 2 ≤ N) (p r : ℝ) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (θ : ℝ) (V : ℕ → ℝ) (n : WithTop ℕ),
      V 0 = 0 ∧ (∀ j : ℕ, 0 ≤ V j ∧ V j ≤ (1 / r + lam) / ρ) ∧ Monotone V ∧
      (∀ j : ℕ, θ + V j = maoiiSeq N p r j +
        min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) ∧
      (∀ j : ℕ, ((j : WithTop ℕ) < n → 0 ≤ avgActionDiff V ρ lam j) ∧
        (n ≤ (j : WithTop ℕ) → avgActionDiff V ρ lam j < 0)) := by
  classical
  obtain ⟨θ, V, hV0, hV_bounds, hV_mono, hBell⟩ :=
    vanishing_discount_avg_bellman_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ0 hρ1 lam hlam
  have hanti : Antitone (avgActionDiff V ρ lam) := fun j i hji ↦ by
    simp only [avgActionDiff]; nlinarith [hV_mono (Nat.succ_le_succ hji)]
  by_cases hneg : ∃ j : ℕ, avgActionDiff V ρ lam j < 0
  · exact ⟨θ, V, (Nat.find hneg : WithTop ℕ), hV0, hV_bounds, hV_mono, hBell, fun j ↦
      ⟨fun hj ↦ not_lt.mp (Nat.find_min hneg (WithTop.coe_lt_coe.mp hj)),
       fun hj ↦ (hanti (WithTop.coe_le_coe.mp hj)).trans_lt (Nat.find_spec hneg)⟩⟩
  · exact ⟨θ, V, ⊤, hV0, hV_bounds, hV_mono, hBell,
      fun j ↦ ⟨fun _ ↦ not_lt.mp fun h ↦ hneg ⟨j, h⟩, fun htop ↦ by simp at htop⟩⟩

/-- **Repaired Theorem 4 (oscillating volatile regime)**: in `1 - r < |p - r|` with
`IsVolatileSource N p r`, there exists a solution `(θ, V)` to the average Bellman equation whose
optimal stationary policy is a *decreasing* threshold policy in `a_j` (active below `τ`, passive
above `τ`). -/
theorem average_bellman_decreasing_threshold_of_oscillating (N : ℕ) (hN : 2 ≤ N) (p r : ℝ)
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (habs : 1 - r < |p - r|)
    (hvol : IsVolatileSource N p r) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ (θ : ℝ) (V : ℕ → ℝ) (τ : ℝ),
      V 0 = 0 ∧ (∀ j : ℕ, 0 ≤ V j ∧ V j ≤ (1 / r + lam) / ρ) ∧
      (∀ j i : ℕ, maoiiSeq N p r j ≤ maoiiSeq N p r i → V j ≤ V i) ∧
      (∀ j : ℕ, θ + V j = maoiiSeq N p r j +
        min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) ∧
      (∀ j : ℕ, (maoiiSeq N p r j < τ → avgActionDiff V ρ lam j ≤ 0) ∧
        (τ < maoiiSeq N p r j → 0 < avgActionDiff V ρ lam j)) := by
  obtain ⟨θ, V, hV0, hV_bounds, hV_mono, hBell⟩ :=
    vanishing_discount_avg_bellman N hN p r hp hr hr1 hpr ρ hρ0 hρ1 lam hlam (Or.inr ⟨habs, hvol⟩)
  obtain ⟨τ, hτ⟩ := decreasing_threshold_of_monotone_in_maoii N hN p r hp hr hr1 hpr
    (avgActionDiff V ρ lam) fun j i hji ↦ by
      simp only [avgActionDiff]
      nlinarith [hV_mono _ _ (maoiiSeq_succ_antitone_of_oscillating N hN p r hp hr hr1 hpr habs hvol
        hji)]
  exact ⟨θ, V, τ, hV0, hV_bounds, hV_mono, hBell, hτ⟩

private lemma obsHistory_eq_iff_factor {N : ℕ} (φ : CausalPolicy N) (t : ℕ)
    (h : Fin (t + 1) → Option (Fin N)) (X : ℕ → Fin N) (c : ℕ → Bool) :
    let d_step : Fin t → Bool := fun s ↦
      φ.act (s.1 + 1) fun j ↦ h ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩
    obsHistory φ X c (t + 1) = h ↔
      (h ⟨0, Nat.zero_lt_succ t⟩ = some (X 0) ∧
        ∀ s : Fin t, match h s.succ with | some y => X (s.1 + 1) = y | none => True) ∧
      (∀ s : Fin t, match h s.succ with
        | some _ => d_step s = true ∧ c (s.1 + 1) = true
        | none => d_step s = true → c (s.1 + 1) = false) := by
  intro d_step; constructor
  · intro hω
    refine ⟨⟨by simpa [obsHistory_apply, obsOutcome_zero] using
        (congrFun hω ⟨0, Nat.zero_lt_succ t⟩).symm, fun s ↦ ?_⟩, fun s ↦ ?_⟩
    · have hs := congrFun hω s.succ
      simp only [obsHistory_apply, Fin.val_succ, obsOutcome_succ] at hs
      cases hcase : h s.succ with
      | none => trivial
      | some y => rw [hcase] at hs; split_ifs at hs; exact Option.some.inj hs
    · have hs := congrFun hω s.succ
      simp only [obsHistory_apply, Fin.val_succ, obsOutcome_succ] at hs
      rw [show obsHistory φ X c (s.1 + 1) =
          fun j ↦ h ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩ from
        funext fun j ↦ congrFun hω ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩] at hs
      change (if d_step s && c (s.1 + 1) then some (X (s.1 + 1)) else none) = h s.succ at hs
      cases hcase : h s.succ with
      | some y => rw [hcase] at hs; split_ifs at hs with hcond; simpa using hcond
      | none =>
        rw [hcase] at hs; intro hd; by_contra hc
        simp [hd, Bool.eq_true_of_not_eq_false hc] at hs
  · rintro ⟨⟨h0, hX⟩, hc⟩
    suffices haux : ∀ (k : ℕ) (hk : k ≤ t), obsHistory φ X c (k + 1) = fun i : Fin (k + 1) ↦
        h ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hk)⟩ from haux t le_rfl
    intro k; induction k with
    | zero =>
      intro _; funext i; rw [Fin.fin_one_eq_zero i]
      change obsOutcome φ X c 0 = h ⟨0, Nat.zero_lt_succ t⟩; rw [obsOutcome_zero, h0]
    | succ k ih =>
      intro hk; specialize ih (Nat.le_of_succ_le hk); funext i
      refine Fin.lastCases ?_ (fun j ↦ congrFun ih j) i
      simp only [obsHistory_apply, Fin.val_last, obsOutcome_succ]; rw [ih]
      let s : Fin t := ⟨k, Nat.lt_of_succ_le hk⟩; have hcs := hc s; have hXs := hX s
      change (if d_step s && c (s.1 + 1) then some (X (s.1 + 1)) else none) = h s.succ
      cases hcase : h s.succ with
      | none => rw [hcase] at hcs; by_cases hd : d_step s = true <;> simp [hd, hcs]
      | some y => rw [hcase] at hcs hXs; dsimp only [s] at hcs hXs ⊢; simp [hcs, hXs]

private lemma measure_obsHistory_inter_channelGood (N : ℕ) [NeZero N] (μ₀ : Measure (Fin N))
    (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (φ : CausalPolicy N)
    (t : ℕ) (h : Fin (t + 1) → Option (Fin N)) (b : Bool) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    let H_set : Set (SourceChannelSpace N) :=
      {ω | obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) (t + 1) = h}
    μ (H_set ∩ {ω | channelGood N (t + 1) ω = b}) =
      μ H_set * ENNReal.ofReal (if b then ρ else 1 - ρ) := by
  classical
  intro μ H_set
  let d_step : Fin t → Bool := fun s ↦
    φ.act (s.1 + 1) fun j ↦ h ⟨j.1, Nat.lt_trans j.2 (Nat.succ_lt_succ s.2)⟩
  let A_X : Set (ℕ → Fin N) := {X | h ⟨0, Nat.zero_lt_succ t⟩ = some (X 0) ∧
    ∀ s : Fin t, match h s.succ with | some y => X (s.1 + 1) = y | none => True}
  let E_c : Set (ℕ → Bool) := {c | ∀ s : Fin t, match h s.succ with
    | some _ => d_step s = true ∧ c (s.1 + 1) = true
    | none => d_step s = true → c (s.1 + 1) = false}
  have hH_prod : H_set = A_X ×ˢ E_c := Set.ext fun ⟨X, c⟩ ↦
    by simpa [H_set, A_X, E_c, sourceState_apply, channelGood_apply] using
      obsHistory_eq_iff_factor φ t h X c
  have hHint_prod : H_set ∩ {ω | channelGood N (t + 1) ω = b} =
      A_X ×ˢ (E_c ∩ {c : ℕ → Bool | c (t + 1) = b}) := Set.ext fun ⟨X, c⟩ ↦ by
    rw [Set.mem_inter_iff, hH_prod]; simp [channelGood_apply]; tauto
  let sets : ℕ → Set Bool := fun k ↦ if hk : 1 ≤ k ∧ k ≤ t then
    let s : Fin t := ⟨k - 1, by omega⟩
    {x : Bool | match h s.succ with
      | some _ => d_step s = true ∧ x = true | none => d_step s = true → x = false}
    else Set.univ
  have hEc_eq : E_c = ⋂ k ∈ Finset.Icc 1 t, (fun c : ℕ → Bool ↦ c k) ⁻¹' sets k := by
    ext c
    simp only [E_c, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc, Set.mem_preimage, sets]
    refine ⟨fun hc k hk ↦ ?_, fun hc s ↦ ?_⟩
    · rw [dite_eq_left hk]; have hs := hc ⟨k - 1, by omega⟩
      rwa [show (⟨k - 1, by omega⟩ : Fin t).1 + 1 = k from Nat.sub_add_cancel hk.1] at hs
    · have hk := hc (s.1 + 1) ⟨by omega, s.2⟩; rw [dite_eq_left ⟨by omega, s.2⟩] at hk
      rwa [show (⟨s.1 + 1 - 1, by omega⟩ : Fin t) = s from Fin.ext (by simp)] at hk
  have hindep := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (iIndepFun_infinitePi
    (P := fun _ : ℕ ↦ bernoulliMeasure true false ⟨ρ, hρ₀, hρ₁⟩) fun _ ↦ measurable_id)
  have hEc_meas : channelMeasure ρ hρ₀ hρ₁ E_c =
      ∏ k ∈ Finset.Icc 1 t, channelMeasure ρ hρ₀ hρ₁ ((fun c : ℕ → Bool ↦ c k) ⁻¹' sets k) := by
    rw [hEc_eq]; exact hindep (Finset.Icc 1 t) fun k _ ↦ .of_discrete
  let sets' : ℕ → Set Bool := fun k ↦ if k = t + 1 then {b} else sets k
  have hEc'_eq : E_c ∩ {c : ℕ → Bool | c (t + 1) = b} =
      ⋂ k ∈ insert (t + 1) (Finset.Icc 1 t), (fun c : ℕ → Bool ↦ c k) ⁻¹' sets' k := by
    ext c
    simp only [Set.mem_inter_iff, hEc_eq, Set.mem_iInter, Finset.mem_Icc, Set.mem_preimage,
      Set.mem_ofPred_eq, Finset.mem_insert]
    refine ⟨fun ⟨hc1, hc2⟩ k hk ↦ ?_, fun hc ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
    · rcases hk with rfl | hk
      · simp [sets', hc2]
      · simp [sets', show k ≠ t + 1 by omega, hc1 k hk]
    · have hk' := hc k (Or.inr hk)
      simp only [sets', show k ≠ t + 1 by omega, ↓reduceIte] at hk'; exact hk'
    · have ht1 := hc (t + 1) (Or.inl rfl)
      simp only [sets', ↓reduceIte, Set.mem_singleton_iff] at ht1; exact ht1
  have hEc'_meas : channelMeasure ρ hρ₀ hρ₁ (E_c ∩ {c : ℕ → Bool | c (t + 1) = b}) =
      channelMeasure ρ hρ₀ hρ₁ E_c * channelMeasure ρ hρ₀ hρ₁ {c : ℕ → Bool | c (t + 1) = b} := by
    have h1 : channelMeasure ρ hρ₀ hρ₁ (E_c ∩ {c : ℕ → Bool | c (t + 1) = b}) =
        ∏ k ∈ insert (t + 1) (Finset.Icc 1 t),
          channelMeasure ρ hρ₀ hρ₁ ((fun c : ℕ → Bool ↦ c k) ⁻¹' sets' k) := by
      rw [hEc'_eq]; exact hindep (insert (t + 1) (Finset.Icc 1 t)) fun k _ ↦ .of_discrete
    rw [h1, Finset.prod_insert (by simp : t + 1 ∉ Finset.Icc 1 t), hEc_meas]
    have hprod_eq : (∏ k ∈ (Finset.Icc 1 t : Finset ℕ),
        channelMeasure ρ hρ₀ hρ₁ ((fun c : ℕ → Bool ↦ c k) ⁻¹' sets' k)) =
        ∏ k ∈ (Finset.Icc 1 t : Finset ℕ),
          channelMeasure ρ hρ₀ hρ₁ ((fun c : ℕ → Bool ↦ c k) ⁻¹' sets k) :=
      Finset.prod_congr rfl fun k (hk : k ∈ Finset.Icc 1 t) ↦ by
        have hk' : k ≠ t + 1 := by rw [Finset.mem_Icc] at hk; omega
        dsimp only [sets']; rw [ite_eq_right hk']
    rw [hprod_eq, mul_comm]; simp [sets', Set.preimage, Set.mem_singleton_iff]
  have hb_meas : channelMeasure ρ hρ₀ hρ₁ {c : ℕ → Bool | c (t + 1) = b} =
      ENNReal.ofReal (if b then ρ else 1 - ρ) := by
    cases b
    · exact channelMeasure_singleton_false ρ hρ₀ hρ₁ (t + 1)
    · exact channelMeasure_singleton_true ρ hρ₀ hρ₁ (t + 1)
  rw [hHint_prod, hH_prod]
  change (TauCeti.Probability.markovChainLaw μ₀ (sourceKernel N p r hp hr hpr)).prod
      (channelMeasure ρ hρ₀ hρ₁) (A_X ×ˢ (E_c ∩ {c | c (t + 1) = b})) =
    (TauCeti.Probability.markovChainLaw μ₀ (sourceKernel N p r hp hr hpr)).prod
      (channelMeasure ρ hρ₀ hρ₁) (A_X ×ˢ E_c) * ENNReal.ofReal (if b then ρ else 1 - ρ)
  rw [Measure.prod_prod, Measure.prod_prod, hEc'_meas, hb_meas, mul_assoc]

private lemma measurable_act {N : ℕ} (φ : CausalPolicy N) (t : ℕ) :
    Measurable (fun ω : SourceChannelSpace N ↦
      φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)) := by
  cases t with
  | zero =>
    rw [show (fun ω : SourceChannelSpace N ↦ φ.act 0
        (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) 0)) =
        fun _ ↦ φ.act 0 (fun i : Fin 0 ↦ Fin.elim0 i) from
      funext fun _ ↦ congrArg (φ.act 0) (funext fun i ↦ Fin.elim0 i)]
    exact measurable_const
  | succ s =>
    refine measurable_to_countable' fun b ↦ ?_
    rw [show (fun ω : SourceChannelSpace N ↦ φ.act (s + 1)
        (obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1))) ⁻¹' {b} =
        ⋃ h ∈ (Finset.univ : Finset (Fin (s + 1) → Option (Fin N))).filter
          (fun h ↦ φ.act (s + 1) h = b), {ω | obsHistory φ (fun u ↦ sourceState N u ω)
            (fun u ↦ channelGood N u ω) (s + 1) = h} from Set.ext fun ω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hh, rfl⟩ ↦ hh⟩]
    exact Finset.measurableSet_biUnion _ fun h _ ↦ measurableSet_obsHistory_eq φ s h

private lemma sup_obsHistory_succ {N : ℕ} (φ : CausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) :
    (Finset.univ : Finset (Fin (t + 2))).sup
        (fun i ↦ if (obsHistory φ X c (t + 2) i).isSome then i.1 else 0) =
      max ((Finset.univ : Finset (Fin (t + 1))).sup
          (fun i ↦ if (obsHistory φ X c (t + 1) i).isSome then i.1 else 0))
        (if (obsOutcome φ X c (t + 1)).isSome then t + 1 else 0) := by
  rw [Fin.univ_succAbove _ (Fin.last (t + 1)), Finset.sup_cons]
  simp only [Finset.sup_map, Function.comp_def, obsHistory_apply, Fin.val_last,
    Fin.succAboveEmb_apply, Fin.succAbove_last, Fin.val_castSucc, max_comm]; rfl

private lemma histLastRec_eq_lastReceptionTime' {N : ℕ} (φ : CausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    (Finset.univ : Finset (Fin (t + 1))).sup
        (fun i ↦ if (obsHistory φ X c (t + 1) i).isSome then i.1 else 0) =
      lastReceptionTime φ X c t := by
  induction t with
  | zero =>
    rw [(Finset.univ_unique : (Finset.univ : Finset (Fin 1)) = {0}), Finset.sup_singleton]
    simp [obsHistory_apply, obsOutcome_zero]
  | succ t ih =>
    rw [sup_obsHistory_succ, ih, lastReceptionTime_succ, obsOutcome_succ]
    cases hact : φ.act (t + 1) (obsHistory φ X c (t + 1)) && c (t + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact max_eq_left (Nat.zero_le _)
    · simp only [↓reduceIte]
      exact max_eq_right ((lastReceptionTime_le φ X c t).trans (Nat.le_succ t))

private lemma maoiiSeq_le_inv_r_of_neZero (N : ℕ) [NeZero N] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (j : ℕ) : maoiiSeq N p r j ≤ 1 / r := by
  by_cases hN2 : 2 ≤ N
  · exact (maoiiSeq_lt_inv_r N hN2 hp hr hr1 hpr j).le
  · obtain rfl : N = 1 := by have := NeZero.ne N; omega
    simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at hpr
    have h0 : maoiiSeq 1 p r j = 0 := by
      have hp1 : p = 1 := by linarith
      induction j with
      | zero => exact maoiiSeq_zero 1 p r
      | succ j ih => rw [maoiiSeq_succ 1 p r j, ih, hp1]; simp
    rw [h0]; positivity

private lemma one_step_bellman_integral_le {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (lam θ : ℝ)
    (V : ℕ → ℝ) (K : ℝ) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) (φ : CausalPolicy N) (t : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0 hρ1
    let J : ℕ → SourceChannelSpace N → ℕ := fun s ω ↦
      s - lastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s
    let act : ℕ → SourceChannelSpace N → Bool := fun s ω ↦
      φ.act s (obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s)
    θ + ∫ ω, V (J t ω) ∂μ ≤
      ∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ +
      ∫ ω, V (J (t + 1) ω) ∂μ := by
  intro μ J act
  have hJ_meas : ∀ s, Measurable (J s) :=
    fun s ↦ measurable_const.sub (measurable_lastReceptionTime φ s)
  have hint_nat : ∀ (f : SourceChannelSpace N → ℕ) (g : ℕ → ℝ) (B : ℝ), Measurable f →
      (∀ n, 0 ≤ g n ∧ g n ≤ B) → Integrable (fun ω ↦ g (f ω)) μ := fun f g B hf hg ↦
    Integrable.of_bound ((measurable_of_countable g).comp hf).aestronglyMeasurable B
      (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (hg _).1]; exact (hg _).2)
  have hVJ_int : ∀ s, Integrable (fun ω ↦ V (J s ω)) μ :=
    fun s ↦ hint_nat (J s) V K (hJ_meas s) hVK
  have haJ_int : Integrable (fun ω ↦ maoiiSeq N p r (J t ω)) μ := hint_nat (J t) (maoiiSeq N p r)
    (1 / r) (hJ_meas t) fun n ↦ ⟨maoiiSeq_nonneg N hp hr.le hpr n,
      maoiiSeq_le_inv_r_of_neZero N hp hr hr1 hpr n⟩
  have hact_int : Integrable (fun ω ↦ if act (t + 1) ω then lam else 0) μ := Integrable.of_bound
    ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
      (measurable_act φ (t + 1))).aestronglyMeasurable |lam|
    (ae_of_all μ fun ω ↦ by cases act (t + 1) ω <;> simp)
  let F : SourceChannelSpace N → ℝ := fun ω ↦
    (maoiiSeq N p r (J t ω) + (if act (t + 1) ω then lam else 0)) + V (J (t + 1) ω) - V (J t ω)
  have hF_int : Integrable F μ := ((haJ_int.add hact_int).add (hVJ_int (t + 1))).sub (hVJ_int t)
  have hF_eq : ∫ ω, F ω ∂μ = (∫ ω, maoiiSeq N p r (J t ω) ∂μ +
      ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ + ∫ ω, V (J (t + 1) ω) ∂μ) -
      ∫ ω, V (J t ω) ∂μ :=
    (integral_sub ((haJ_int.add hact_int).add (hVJ_int (t + 1))) (hVJ_int t)).trans
      (congrArg (· - _) ((integral_add (haJ_int.add hact_int) (hVJ_int (t + 1))).trans
        (congrArg (· + _) (integral_add haJ_int hact_int))))
  let H : SourceChannelSpace N → (Fin (t + 1) → Option (Fin N)) := fun ω ↦
    obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (t + 1)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (t + 1) → Option (Fin N))) :
      Set (Fin (t + 1) → Option (Fin N))) fun h ↦ {ω | H ω = h} :=
    fun h₁ _ h₂ _ hne ↦ Set.disjoint_left.mpr fun ω (h1 : H ω = h₁) (h2 : H ω = h₂) ↦
      hne (h1.symm.trans h2)
  have huniv_eq : (Set.univ : Set (SourceChannelSpace N)) =
      ⋃ h ∈ (Finset.univ : Finset (Fin (t + 1) → Option (Fin N))), {ω | H ω = h} := by ext ω; simp
  have hF_sum : ∫ ω, F ω ∂μ =
      ∑ h : Fin (t + 1) → Option (Fin N), ∫ ω in {ω | H ω = h}, F ω ∂μ := by
    rw [← setIntegral_univ (f := F) (μ := μ), huniv_eq, integral_biUnion_finset Finset.univ
      (fun h _ ↦ measurableSet_obsHistory_eq φ t h) hdisj fun _ _ ↦ hF_int.integrableOn]
  have hsum_prob : (∑ h : Fin (t + 1) → Option (Fin N), μ.real {ω | H ω = h}) = 1 := by
    rw [← measureReal_biUnion_finset hdisj fun h _ ↦ measurableSet_obsHistory_eq φ t h,
      ← huniv_eq, probReal_univ]
  have hterm_ge : ∀ h : Fin (t + 1) → Option (Fin N),
      μ.real {ω | H ω = h} * θ ≤ ∫ ω in {ω | H ω = h}, F ω ∂μ := fun h ↦ by
    let j := t - Finset.univ.sup fun i : Fin (t + 1) ↦ if (h i).isSome then i.1 else 0
    have hJt_on : ∀ ω ∈ {ω | H ω = h}, J t ω = j := fun ω (hω : H ω = h) ↦ by
      dsimp only [J, j]; rw [← hω, histLastRec_eq_lastReceptionTime']
    have hact_on : ∀ ω ∈ {ω | H ω = h}, act (t + 1) ω = φ.act (t + 1) h := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, H] at hω; simp only [act, hω]
    have hJt1_of_false : ∀ ω ∈ {ω | H ω = h},
        (act (t + 1) ω && channelGood N (t + 1) ω) = false → J (t + 1) ω = j + 1 :=
      fun ω hω hcond ↦ by
        have h1 := hJt_on ω hω
        have hle := lastReceptionTime_le φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) t
        dsimp only [J, j] at h1 ⊢; rw [lastReceptionTime_succ, hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
    cases hd : φ.act (t + 1) h
    · have hF_const : ∀ ω ∈ {ω | H ω = h}, F ω = maoiiSeq N p r j + V (j + 1) - V j :=
        fun ω hω ↦ by
          simp only [F, hJt_on ω hω, hact_on ω hω, hd, Bool.false_eq_true, ↓reduceIte, add_zero,
            hJt1_of_false ω hω (by rw [hact_on ω hω, hd, Bool.false_and])]
      rw [setIntegral_congr_fun (measurableSet_obsHistory_eq φ t h) hF_const,
        setIntegral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hBell j, min_le_left (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))])
        measureReal_nonneg
    · let S : Bool → Set (SourceChannelSpace N) :=
        fun b ↦ {ω | H ω = h} ∩ {ω | channelGood N (t + 1) ω = b}
      have hS_meas : ∀ b, MeasurableSet (S b) := fun b ↦ (measurableSet_obsHistory_eq φ t h).inter
        ((measurable_channelGood N (t + 1)) (measurableSet_singleton b))
      have hH_union : {ω | H ω = h} = S true ∪ S false := Set.ext fun ω ↦ by
        simp only [S, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        cases channelGood N (t + 1) ω <;> tauto
      have hH_disj : Disjoint (S true) (S false) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        rw [h1.2] at h2; exact Bool.noConfusion h2.2
      have hF_branch : ∀ (b : Bool) (ω : SourceChannelSpace N), ω ∈ S b →
          F ω = maoiiSeq N p r j + lam + V (if b then 0 else j + 1) - V j :=
        fun b ω ⟨hω, hc⟩ ↦ by
          simp only [Set.mem_ofPred_eq] at hc
          cases b
          · have hJt1 := hJt1_of_false ω hω (by rw [hact_on ω hω, hd, hc, Bool.and_false])
            simp only [F, hJt_on ω hω, hact_on ω hω, hd, ↓reduceIte, Bool.false_eq_true, hJt1]
          · have hJt1 : J (t + 1) ω = 0 := by
              dsimp only [J]; rw [lastReceptionTime_succ]
              change (t + 1) - (if act (t + 1) ω && channelGood N (t + 1) ω then t + 1 else _) = 0
              rw [hact_on ω hω, hd, hc, Bool.and_true]; simp
            simp only [F, hJt_on ω hω, hact_on ω hω, hd, ↓reduceIte, hJt1]
      have hm_real : ∀ b : Bool,
          μ.real (S b) = μ.real {ω | H ω = h} * (if b then ρ else 1 - ρ) := fun b ↦ by
        rw [measureReal_def, measureReal_def, measure_obsHistory_inter_channelGood N μ₀ p r hp hr.le
          hpr ρ hρ0 hρ1 φ t h b, ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (by cases b <;> [exact sub_nonneg.mpr hρ1; exact hρ0])]
      nth_rw 2 [hH_union]
      rw [setIntegral_union (μ := μ) hH_disj (hS_meas false) hF_int.integrableOn
          hF_int.integrableOn, setIntegral_congr_fun (hS_meas true) (hF_branch true),
        setIntegral_congr_fun (hS_meas false) (hF_branch false), setIntegral_const,
        setIntegral_const, smul_eq_mul, smul_eq_mul, hm_real true, hm_real false]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [show (μ.real {ω | H ω = h} * ρ) * (maoiiSeq N p r j + lam + V 0 - V j) +
          (μ.real {ω | H ω = h} * (1 - ρ)) * (maoiiSeq N p r j + lam + V (j + 1) - V j) =
          μ.real {ω | H ω = h} *
            (maoiiSeq N p r j + lam + ρ * V 0 + (1 - ρ) * V (j + 1) - V j) by ring]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hBell j, min_le_right (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))])
        measureReal_nonneg
  have hsum_le := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hterm_ge h
  rw [← Finset.sum_mul, hsum_prob, one_mul, ← hF_sum] at hsum_le; linarith

private lemma integral_le_of_bounds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (c : ℝ) (h0 : ∀ x, 0 ≤ f x) (hc : ∀ x, f x ≤ c) :
    ∫ x, f x ∂μ ≤ c :=
  (integral_mono_of_nonneg (ae_of_all μ h0) (integrable_const c) (ae_of_all μ hc)).trans_eq
    (by simp)

private def stageCost {N : ℕ} (φ : CausalPolicy N) (lam : ℝ) (t : ℕ)
    (ω : SourceChannelSpace N) : ℝ :=
  (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
    if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
    then lam else 0

private lemma integral_stageCost_eq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (lam : ℝ)
    (φ : CausalPolicy N) (t : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ0 hρ1
    let J : SourceChannelSpace N → ℕ := fun ω ↦
      t - lastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) t
    let act : SourceChannelSpace N → Bool := fun ω ↦
      φ.act t (obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) t)
    ∫ ω, stageCost φ lam t ω ∂μ =
      ∫ ω, maoiiSeq N p r (J ω) ∂μ + ∫ ω, (if act ω then lam else 0) ∂μ := by
  intro μ J act
  have haoii_int : Integrable (fun ω ↦
      (aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)) μ :=
    Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_aoiiRV φ t)).aestronglyMeasurable (t : ℝ) (ae_of_all μ fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (aoiiRV_le_self _ _ _ t))
  have hact_int : Integrable (fun ω ↦ if act ω then lam else 0) μ := Integrable.of_bound
    ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
      (measurable_act φ t)).aestronglyMeasurable |lam| (ae_of_all μ fun ω ↦ by cases act ω <;> simp)
  exact (integral_add haoii_int hact_int).trans (congrArg (· + _)
    (integral_aoiiRV_eq_maoiiSeq N μ₀ p r hp hr hpr ρ hρ0 hρ1 φ t))

/-- Finite-horizon Bellman lower bound for any causal scheduling policy `φ : CausalPolicy N`. -/
theorem finiteHorizon_avgCost_bellman_lower_bound (N : ℕ) [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hV0 : V 0 = 0) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) (φ : CausalPolicy N) (T : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0 hρ1
    (T : ℝ) * θ - (K + lam) ≤
      ∑ t ∈ Finset.range T, ∫ ω,
        ((aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
          if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
          then lam else 0) ∂μ := by
  intro μ
  let J : ℕ → SourceChannelSpace N → ℕ := fun s ω ↦
    s - lastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s
  let act : ℕ → SourceChannelSpace N → Bool := fun s ω ↦
    φ.act s (obsHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s)
  have h_step := one_step_bellman_integral_le μ₀ p r hp hr hr1 hpr ρ hρ0 hρ1 lam θ V K hVK hBell φ
  have h_sum_shift : (T : ℝ) * θ + ∫ ω, V (J 0 ω) ∂μ ≤ (∑ t ∈ Finset.range T,
      (∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ)) +
      ∫ ω, V (J T ω) ∂μ := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]; linarith [h_step T]
  have hV_J0 : ∫ ω, V (J 0 ω) ∂μ = 0 := by simp [J, hV0]
  have hV_JT :=
    integral_le_of_bounds μ (fun ω ↦ V (J T ω)) K (fun ω ↦ (hVK _).1) fun ω ↦ (hVK _).2
  have h_act_diff : (∑ t ∈ Finset.range T, ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ) -
      (∑ t ∈ Finset.range T, ∫ ω, (if act t ω then lam else 0) ∂μ) ≤ lam := by
    rw [← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun t ↦ ∫ ω, (if act t ω then lam else 0) ∂μ) T]
    have hT_le := integral_le_of_bounds μ (fun ω ↦ if act T ω then lam else 0) lam
      (fun ω ↦ by cases act T ω <;> simp [hlam]) (fun ω ↦ by cases act T ω <;> simp [hlam])
    have h0_ge : 0 ≤ ∫ ω, (if act 0 ω then lam else 0) ∂μ :=
      integral_nonneg fun ω ↦ by cases act 0 ω <;> simp [hlam]
    linarith
  have hfn_eq : (fun t : ℕ ↦ ∫ ω, stageCost φ lam t ω ∂μ) = fun t : ℕ ↦
      ∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act t ω then lam else 0) ∂μ :=
    funext (integral_stageCost_eq μ₀ p r hp hr.le hpr ρ hρ0 hρ1 lam φ)
  change (T : ℝ) * θ - (K + lam) ≤ ∑ t ∈ Finset.range T, ∫ ω, stageCost φ lam t ω ∂μ
  rw [hfn_eq, Finset.sum_add_distrib]; rw [Finset.sum_add_distrib] at h_sum_shift; linarith

/-- **Average-cost Bellman optimality lower bound**: for any solution `(θ, V)` to the average
Bellman equation with `V 0 = 0` and `0 ≤ V j ≤ K`, every causal policy `φ : CausalPolicy N`
incurs asymptotic average expected cost at least `θ`. -/
theorem avgCost_bellman_lower_bound (N : ℕ) [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hV0 : V 0 = 0) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) (φ : CausalPolicy N) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0 hρ1
    θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω,
      ((aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
        if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
        then lam else 0) ∂μ) atTop := by
  intro μ
  let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, stageCost φ lam t ω ∂μ
  have h_ge : ∀ T : ℕ, 1 ≤ T → θ - (K + lam) / (T : ℝ) ≤ avg T := fun T hT ↦ by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hfin : (T : ℝ) * θ - (K + lam) ≤ ∑ t ∈ Finset.range T, ∫ ω, stageCost φ lam t ω ∂μ :=
      finiteHorizon_avgCost_bellman_lower_bound N μ₀ p r hp hr hr1 hpr ρ hρ0 hρ1 lam
        hlam θ V K hV0 hVK hBell φ T
    dsimp only [avg]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hT_pos, sub_mul, div_mul_cancel₀ _ hT_pos.ne']
    linarith
  have h_le : ∀ T : ℕ, 1 ≤ T → avg T ≤ 1 / r + lam := fun T hT ↦ by
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hterm : ∀ t : ℕ, ∫ ω, stageCost φ lam t ω ∂μ ≤ 1 / r + lam := fun t ↦ by
      rw [integral_stageCost_eq μ₀ p r hp hr.le hpr ρ hρ0 hρ1 lam φ t]
      linarith [integral_le_of_bounds μ (fun ω ↦ maoiiSeq N p r
          (t - lastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) t))
          (1 / r) (fun _ ↦ maoiiSeq_nonneg N hp hr.le hpr _)
          (fun _ ↦ maoiiSeq_le_inv_r_of_neZero N hp hr hr1 hpr _),
        integral_le_of_bounds μ (fun ω ↦ if φ.act t (obsHistory φ (fun u ↦ sourceState N u ω)
          (fun u ↦ channelGood N u ω) t) then lam else 0) lam
          (fun ω ↦ by cases φ.act t _ <;> simp [hlam])
          (fun ω ↦ by cases φ.act t _ <;> simp [hlam])]
    have hsum_le : (∑ t ∈ Finset.range T, ∫ ω, stageCost φ lam t ω ∂μ) ≤
        (T : ℝ) * r⁻¹ + (T : ℝ) * lam := by
      calc (∑ t ∈ Finset.range T, ∫ ω, stageCost φ lam t ω ∂μ)
          ≤ ∑ _t ∈ Finset.range T, (1 / r + lam) := Finset.sum_le_sum fun t _ ↦ hterm t
        _ = (T : ℝ) * r⁻¹ + (T : ℝ) * lam := by simp [Finset.sum_const, nsmul_eq_mul]
    dsimp only [avg]; rw [one_div, inv_mul_eq_div, div_le_iff₀ hT_pos]
    linarith [hsum_le, show (1 / r + lam) * (T : ℝ) = (T : ℝ) * r⁻¹ + (T : ℝ) * lam by ring]
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop avg := ⟨1 / r + lam, fun a ha ↦ by
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_map.mp ha)
    linarith [hT₀ (max T₀ 1) (le_max_left _ _), h_le (max T₀ 1) (le_max_right _ _)]⟩
  suffices h_all : ∀ y < θ, y ≤ Filter.liminf avg atTop by
    by_contra! hlt; obtain ⟨y, hy1, hy2⟩ := exists_between hlt
    exact absurd (h_all y hy2) (not_le_of_gt hy1)
  intro y hy; refine le_liminf_of_le hcob ?_
  have htend : Tendsto (fun T : ℕ ↦ θ - (K + lam) / (T : ℝ)) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun T : ℕ ↦ (K + lam) / (T : ℝ)) atTop (𝓝 0))
  filter_upwards [(tendsto_order.1 htend).1 y hy, eventually_ge_atTop 1] with T hT_lt hT1
  exact hT_lt.le.trans (h_ge T hT1)

/-- Existence of a vanishing-discount average-cost value `θ` that minorizes the asymptotic
average expected cost of every causal scheduling policy `φ : CausalPolicy N`. -/
theorem vanishing_discount_avgCost_lower_bound (N : ℕ) [NeZero N] (hN : 2 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (lam : ℝ)
    (hlam : 0 ≤ lam) (hreg : |p - r| < 1 - r ∨ (1 - r < |p - r| ∧ IsVolatileSource N p r)) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0.le hρ1
    ∃ θ : ℝ, ∀ φ : CausalPolicy N,
      θ ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω,
        ((aoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
          if φ.act t (obsHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t)
          then lam else 0) ∂μ) atTop := by
  obtain ⟨θ, V, hV0, hVK, _, hBell⟩ :=
    vanishing_discount_avg_bellman N hN p r hp hr hr1 hpr ρ hρ0 hρ1 lam hlam hreg
  exact ⟨θ, fun φ ↦ avgCost_bellman_lower_bound N μ₀ p r hp hr hr1 hpr ρ hρ0.le hρ1 lam hlam θ V
    ((1 / r + lam) / ρ) hV0 hVK hBell φ⟩

end VanishingDiscount

end Papers.arxiv_2210_09681
