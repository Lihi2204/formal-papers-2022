module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11525.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: The Tsaknakis–Spirakis Framework, LP Duality, and Descent Analysis

This module formalizes Section 3 of
*A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in Bimatrix Games*
(`arXiv:2204.11525`, `main.tex:158–368`).

## Main results

* `exists_regretEqualization`: existence of a regret-equalized profile with non-increasing
  maximum regret (`RegretEqualization`, `main.tex:172–185`).
* `primal_weak_duality`, `exists_primal_dual_optimal_on`, `exists_primal_dual_optimal`:
  weak and strong LP duality for `Primal(x, y)` and `Dual(x, y)` (`main.tex:190–197, 228–243`),
  proved via `Matrix.exists_isGreatest_isLeast_dotProduct`.
* `fact_lambda_mu_bounds`: Fact (`main.tex:260–261`) bounding `λ, μ ≤ 1`, `R(w, z) ≥ λ`,
  `C(w, z) ≥ μ`.
* `stationary_bound_of_dualOptimal` and `StationaryDualData.ofDualOptimal`:
  Lemma `lem:stationary-bound` (`main.tex:290–298`).
* `maxRegret_le_min_mul_add`, `lemma_TS_lambda_mu_bound`, `corollary_lambda_mu`:
  Lemma `lem:TS-lambda-mu-bound` (`main.tex:323–326`) and Corollary `cor:lambda-mu`
  (`main.tex:340–343`), together with `counterexample_TS_lambda_mu_bound_neg` documenting the
  positivity requirement `λ > 0, μ > 0` (witnessed on a genuine game in `ImprovedStrategy.lean`).
* `lemma_TS_good_cases`: Lemma `lem:TS-good-cases` (`main.tex:353–356`) for Cases 1–3.
* `ts_strategy_construction_case4`, `ts_strategy_construction_case5`, `ts_constant_gt_03393`:
  analysis of Cases 4–5 of the original TS algorithm (`main.tex:265–280`).
* `exact_descent_step_can_increase_regret`: counterexample showing the exact-best-response
  fixed-step Descent Phase box (`main.tex:210–223`) can strictly increase maximum regret,
  paired with `repaired_descent_step_decrease` for the `ρ`-active-set descent phase.
-/

public section

open Finset Matrix Cslib.GameTheory

namespace Papers.arxiv_2204_11525

section RegretEqualization

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

omit [Nonempty M] [Nonempty N] in
private theorem continuous_payoff₁_left (G : BimatrixGame M N) (y : N → ℝ) (x₀ x₁ : M → ℝ) :
    Continuous fun t : ℝ => G.payoff₁ (mix (1 - t) x₀ x₁) y := by
  have h : (fun t : ℝ => G.payoff₁ (mix (1 - t) x₀ x₁) y) =
      fun t : ℝ => (1 - t) * G.payoff₁ x₀ y + t * G.payoff₁ x₁ y := by
    ext t
    rw [payoff₁_mix_left, sub_sub_cancel]
  rw [h]
  fun_prop

omit [Nonempty M] [Nonempty N] in
private theorem continuous_payoff₂_left (G : BimatrixGame M N) (y : N → ℝ) (x₀ x₁ : M → ℝ) :
    Continuous fun t : ℝ => G.payoff₂ (mix (1 - t) x₀ x₁) y := by
  have h : (fun t : ℝ => G.payoff₂ (mix (1 - t) x₀ x₁) y) =
      fun t : ℝ => (1 - t) * G.payoff₂ x₀ y + t * G.payoff₂ x₁ y := by
    ext t
    rw [payoff₂_mix_left, sub_sub_cancel]
  rw [h]
  fun_prop

omit [Nonempty M] in
private theorem continuous_maxColPayoff_mix (G : BimatrixGame M N) (x₀ x₁ : M → ℝ) :
    Continuous fun t : ℝ => maxColPayoff G (mix (1 - t) x₀ x₁) := by
  have h : (fun t : ℝ => maxColPayoff G (mix (1 - t) x₀ x₁)) =
      fun t : ℝ => univ.sup' univ_nonempty fun j =>
        (1 - t) * (x₀ ᵥ* G.B) j + t * (x₁ ᵥ* G.B) j := by
    ext t
    rw [maxColPayoff_eq]
    refine Finset.sup'_congr univ_nonempty rfl fun j _ => ?_
    simp only [mix_apply, vecMul, dotProduct, add_mul, sum_add_distrib, sub_sub_cancel]
    have h1 : ∑ i, (1 - t) * x₀ i * G.B i j = (1 - t) * ∑ i, x₀ i * G.B i j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, t * x₁ i * G.B i j = t * ∑ i, x₁ i * G.B i j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [h1, h2]
  rw [h]
  have hsup : ∀ (s : Finset N) (hs : s.Nonempty),
      Continuous fun t : ℝ => s.sup' hs fun j =>
        (1 - t) * (x₀ ᵥ* G.B) j + t * (x₁ ᵥ* G.B) j := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton j =>
      simp only [sup'_singleton]
      fun_prop
    | cons j s hjs hs' ih =>
      have heq : (fun t : ℝ => (s.cons j hjs).sup' (cons_nonempty hjs) fun k =>
          (1 - t) * (x₀ ᵥ* G.B) k + t * (x₁ ᵥ* G.B) k) =
          fun t : ℝ => max ((1 - t) * (x₀ ᵥ* G.B) j + t * (x₁ ᵥ* G.B) j)
            (s.sup' hs' fun k => (1 - t) * (x₀ ᵥ* G.B) k + t * (x₁ ᵥ* G.B) k) := by
        ext t; exact sup'_cons hs' _
      rw [heq]
      exact Continuous.max (by fun_prop) ih
  exact hsup univ univ_nonempty

private theorem exists_equalize_row (G : BimatrixGame M N) {x₀ : M → ℝ} {y₀ : N → ℝ}
    (hx₀ : IsMixedStrategy x₀) (hy₀ : IsMixedStrategy y₀)
    (hge : colRegret G x₀ y₀ ≤ rowRegret G x₀ y₀) :
    ∃ x, IsMixedStrategy x ∧ rowRegret G x y₀ = colRegret G x y₀ ∧
      maxRegret G x y₀ ≤ maxRegret G x₀ y₀ := by
  obtain ⟨x₁, hx₁⟩ := exists_isBestResponse₁ G y₀
  let f : ℝ → ℝ := fun t =>
    rowRegret G (mix (1 - t) x₀ x₁) y₀ - colRegret G (mix (1 - t) x₀ x₁) y₀
  have hcont : Continuous f := by
    have hrow : Continuous fun t : ℝ => rowRegret G (mix (1 - t) x₀ x₁) y₀ := by
      simp only [rowRegret_eq]
      exact continuous_const.sub (continuous_payoff₁_left G y₀ x₀ x₁)
    have hcol : Continuous fun t : ℝ => colRegret G (mix (1 - t) x₀ x₁) y₀ := by
      simp only [colRegret_eq]
      exact (continuous_maxColPayoff_mix G x₀ x₁).sub (continuous_payoff₂_left G y₀ x₀ x₁)
    exact hrow.sub hcol
  have hf0 : 0 ≤ f 0 := by
    simp only [f, sub_zero, mix_one]
    linarith
  have hf1 : f 1 ≤ 0 := by
    simp only [f, sub_self, mix_zero]
    rw [isBestResponse₁_rowRegret_eq_zero hx₁]
    linarith [colRegret_nonneg G x₁ hy₀]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1, hf0⟩
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont.continuousOn hmem
  refine ⟨mix (1 - t) x₀ x₁,
    isMixedStrategy_mix (by linarith [ht.2]) (by linarith [ht.1]) hx₀ hx₁.isMixedStrategy,
    sub_eq_zero.1 hft, ?_⟩
  have hrr : rowRegret G (mix (1 - t) x₀ x₁) y₀ ≤ rowRegret G x₀ y₀ := by
    rw [rowRegret_mix_left, sub_sub_cancel, isBestResponse₁_rowRegret_eq_zero hx₁, mul_zero,
      add_zero]
    have hnn := rowRegret_nonneg G hx₀ y₀
    nlinarith [ht.1]
  rw [maxRegret_eq, ← sub_eq_zero.1 hft, max_self]
  exact hrr.trans (rowRegret_le_maxRegret G x₀ y₀)

/-- Existence and non-increase guarantee of `RegretEqualization` (`main.tex:172–185`):
starting from any mixed strategy profile `(x₀, y₀)`, one can equalize the two players'
regrets without increasing the maximum regret `g(x, y)`. -/
theorem exists_regretEqualization (G : BimatrixGame M N) {x₀ : M → ℝ} {y₀ : N → ℝ}
    (hx₀ : IsMixedStrategy x₀) (hy₀ : IsMixedStrategy y₀) :
    ∃ x y, IsMixedStrategy x ∧ IsMixedStrategy y ∧
      rowRegret G x y = colRegret G x y ∧ maxRegret G x y ≤ maxRegret G x₀ y₀ := by
  rcases le_total (colRegret G x₀ y₀) (rowRegret G x₀ y₀) with h | h
  · obtain ⟨x, hx, heq, hle⟩ := exists_equalize_row G hx₀ hy₀ h
    exact ⟨x, y₀, hx, hy₀, heq, hle⟩
  · have hswap : colRegret G.swap y₀ x₀ ≤ rowRegret G.swap y₀ x₀ := by
      simpa only [colRegret_swap, rowRegret_swap] using h
    obtain ⟨y, hy, heq, hle⟩ := exists_equalize_row G.swap hy₀ hx₀ hswap
    rw [rowRegret_swap, colRegret_swap] at heq
    rw [maxRegret_swap, maxRegret_swap] at hle
    exact ⟨x₀, y, hx₀, hy, heq.symm, hle⟩

end RegretEqualization

section LPDuality

variable {M N : Type*} [Fintype M] [Fintype N]

/-- Algebraic identity equating the dual-weighted primal constraints with the dual constraints. -/
private theorem primal_dual_sum_identity (G : BimatrixGame M N) (x x' : M → ℝ) (y y' : N → ℝ)
    (p : M → ℝ) (q : N → ℝ) (hx' : ∑ k, x' k = 1) (hy' : ∑ l, y' l = 1) :
    (∑ i, p i * ((G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y)) +
    (∑ j, q j * ((x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y)) =
    (∑ i, p i) * G.payoff₁ x y + (∑ j, q j) * G.payoff₂ x y +
      (∑ k, x' k * (∑ i, (-(G.A *ᵥ y) k) * p i + ∑ j, (-(G.B *ᵥ y) k + G.B k j) * q j)) +
      (∑ l, y' l * (∑ j, (-(x ᵥ* G.B) l) * q j + ∑ i, (-(x ᵥ* G.A) l + G.A i l) * p i)) := by
  have hRxy' : G.payoff₁ x y' = ∑ l, y' l * (x ᵥ* G.A) l := by
    rw [G.payoff₁_eq_dotProduct, dotProduct_mulVec, dotProduct_comm]; rfl
  have hRx'y : G.payoff₁ x' y = ∑ k, x' k * (G.A *ᵥ y) k := by
    rw [G.payoff₁_eq_dotProduct]; rfl
  have hCx'y : G.payoff₂ x' y = ∑ k, x' k * (G.B *ᵥ y) k := by
    rw [G.payoff₂_eq_dotProduct, dotProduct_comm, ← dotProduct_mulVec]; rfl
  have hCxy' : G.payoff₂ x y' = ∑ l, y' l * (x ᵥ* G.B) l := by
    rw [G.payoff₂_eq_dotProduct]; rfl
  have h1 : ∑ i, p i * (G.A *ᵥ y') i = ∑ l, y' l * ∑ i, G.A i l * p i := by
    calc ∑ i, p i * (G.A *ᵥ y') i
        = ∑ i, ∑ l, p i * (G.A i l * y' l) := by
          refine sum_congr rfl fun i _ => ?_
          rw [mulVec, dotProduct, mul_sum]
      _ = ∑ l, ∑ i, y' l * (G.A i l * p i) := by
          rw [sum_comm]
          refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
      _ = ∑ l, y' l * ∑ i, G.A i l * p i := by
          refine sum_congr rfl fun l _ => (mul_sum _ _ _).symm
  have h2 : ∑ j, q j * (x' ᵥ* G.B) j = ∑ k, x' k * ∑ j, G.B k j * q j := by
    calc ∑ j, q j * (x' ᵥ* G.B) j
        = ∑ j, ∑ k, q j * (x' k * G.B k j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [vecMul, dotProduct, mul_sum]
      _ = ∑ k, ∑ j, x' k * (G.B k j * q j) := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
      _ = ∑ k, x' k * ∑ j, G.B k j * q j := by
          refine sum_congr rfl fun k _ => (mul_sum _ _ _).symm
  have h3 : ∑ k, x' k * ∑ i, (-(G.A *ᵥ y) k) * p i = -((∑ i, p i) * G.payoff₁ x' y) := by
    rw [hRx'y, sum_mul, ← sum_neg_distrib]
    calc ∑ k, x' k * ∑ i, (-(G.A *ᵥ y) k) * p i
        = ∑ k, ∑ i, x' k * (-(G.A *ᵥ y) k * p i) :=
          sum_congr rfl fun k _ => mul_sum _ _ _
      _ = ∑ i, ∑ k, -(p i * (x' k * (G.A *ᵥ y) k)) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      _ = ∑ i, -(p i * ∑ k, x' k * (G.A *ᵥ y) k) := by
          refine sum_congr rfl fun i _ => by rw [sum_neg_distrib, ← mul_sum]
  have h4 : ∑ k, x' k * ∑ j, (-(G.B *ᵥ y) k) * q j = -((∑ j, q j) * G.payoff₂ x' y) := by
    rw [hCx'y, sum_mul, ← sum_neg_distrib]
    calc ∑ k, x' k * ∑ j, (-(G.B *ᵥ y) k) * q j
        = ∑ k, ∑ j, x' k * (-(G.B *ᵥ y) k * q j) :=
          sum_congr rfl fun k _ => mul_sum _ _ _
      _ = ∑ j, ∑ k, -(q j * (x' k * (G.B *ᵥ y) k)) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      _ = ∑ j, -(q j * ∑ k, x' k * (G.B *ᵥ y) k) := by
          refine sum_congr rfl fun j _ => by rw [sum_neg_distrib, ← mul_sum]
  have h5 : ∑ l, y' l * ∑ i, (-(x ᵥ* G.A) l) * p i = -((∑ i, p i) * G.payoff₁ x y') := by
    rw [hRxy', sum_mul, ← sum_neg_distrib]
    calc ∑ l, y' l * ∑ i, (-(x ᵥ* G.A) l) * p i
        = ∑ l, ∑ i, y' l * (-(x ᵥ* G.A) l * p i) :=
          sum_congr rfl fun l _ => mul_sum _ _ _
      _ = ∑ i, ∑ l, -(p i * (y' l * (x ᵥ* G.A) l)) := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
      _ = ∑ i, -(p i * ∑ l, y' l * (x ᵥ* G.A) l) := by
          refine sum_congr rfl fun i _ => by rw [sum_neg_distrib, ← mul_sum]
  have h6 : ∑ l, y' l * ∑ j, (-(x ᵥ* G.B) l) * q j = -((∑ j, q j) * G.payoff₂ x y') := by
    rw [hCxy', sum_mul, ← sum_neg_distrib]
    calc ∑ l, y' l * ∑ j, (-(x ᵥ* G.B) l) * q j
        = ∑ l, ∑ j, y' l * (-(x ᵥ* G.B) l * q j) :=
          sum_congr rfl fun l _ => mul_sum _ _ _
      _ = ∑ j, ∑ l, -(q j * (y' l * (x ᵥ* G.B) l)) := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
      _ = ∑ j, -(q j * ∑ l, y' l * (x ᵥ* G.B) l) := by
          refine sum_congr rfl fun j _ => by rw [sum_neg_distrib, ← mul_sum]
  have hL1 : ∑ i, p i * ((G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y) =
      (∑ i, p i * (G.A *ᵥ y') i) - (∑ i, p i) * G.payoff₁ x y' -
        (∑ i, p i) * G.payoff₁ x' y + (∑ i, p i) * G.payoff₁ x y := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have hL2 : ∑ j, q j * ((x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y) =
      (∑ j, q j * (x' ᵥ* G.B) j) - (∑ j, q j) * G.payoff₂ x' y -
        (∑ j, q j) * G.payoff₂ x y' + (∑ j, q j) * G.payoff₂ x y := by
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  have hR1 : ∑ k, x' k * (∑ i, (-(G.A *ᵥ y) k) * p i + ∑ j, (-(G.B *ᵥ y) k + G.B k j) * q j) =
      (∑ k, x' k * ∑ i, (-(G.A *ᵥ y) k) * p i) +
      (∑ k, x' k * ∑ j, (-(G.B *ᵥ y) k) * q j) +
      (∑ k, x' k * ∑ j, G.B k j * q j) := by
    simp only [add_mul, sum_add_distrib, mul_add]
    ring
  have hR2 : ∑ l, y' l * (∑ j, (-(x ᵥ* G.B) l) * q j + ∑ i, (-(x ᵥ* G.A) l + G.A i l) * p i) =
      (∑ l, y' l * ∑ j, (-(x ᵥ* G.B) l) * q j) +
      (∑ l, y' l * ∑ i, (-(x ᵥ* G.A) l) * p i) +
      (∑ l, y' l * ∑ i, G.A i l * p i) := by
    simp only [add_mul, sum_add_distrib, mul_add]
    ring
  have _ := hx'
  have _ := hy'
  rw [hL1, hL2, hR1, hR2, h1, h2, h3, h4, h5, h6]
  ring

/-- Weak LP duality between `PrimalFeasibleOn` and `DualFeasibleOn` (`main.tex:190–243`). -/
theorem primal_weak_duality (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (I : Set M) (J : Set N) {x' : M → ℝ} {y' : N → ℝ} {γ : ℝ}
    {p : M → ℝ} {q : N → ℝ} {a b : ℝ}
    (hP : PrimalFeasibleOn G x y I J x' y' γ)
    (hD : DualFeasibleOn G x y I J p q a b) :
    dualObj G x y p q a b ≤ γ := by
  obtain ⟨hx', hy', hI, hJ⟩ := primalFeasibleOn_iff.1 hP
  obtain ⟨hp0, hq0, hpI, hqJ, hpq, ha, hb⟩ := dualFeasibleOn_iff.1 hD
  have hsumI :
      ∑ i, p i * ((G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y) ≤
      (∑ i, p i) * γ := by
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ I
    · exact mul_le_mul_of_nonneg_left (hI i hi) (hp0 i)
    · rw [hpI i hi, zero_mul, zero_mul]
  have hsumJ :
      ∑ j, q j * ((x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y) ≤
      (∑ j, q j) * γ := by
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ J
    · exact mul_le_mul_of_nonneg_left (hJ j hj) (hq0 j)
    · rw [hqJ j hj, zero_mul, zero_mul]
  have ha_sum : a ≤ ∑ k, x' k *
      (∑ i, (-(G.A *ᵥ y) k) * p i + ∑ j, (-(G.B *ᵥ y) k + G.B k j) * q j) := by
    simpa [dotProduct] using dotProduct_ge_of_forall_ge hx' ha
  have hb_sum : b ≤ ∑ l, y' l *
      (∑ j, (-(x ᵥ* G.B) l) * q j + ∑ i, (-(x ᵥ* G.A) l + G.A i l) * p i) := by
    simpa [dotProduct] using dotProduct_ge_of_forall_ge hy' hb
  have hid := primal_dual_sum_identity G x x' y y' p q hx'.sum_eq_one hy'.sum_eq_one
  rw [dualObj_eq]
  have htot : (∑ i, p i) * γ + (∑ j, q j) * γ = γ := by
    rw [← add_mul, hpq, one_mul]
  linarith

/-- Variable index type for the matrix formulation of `Primal(x, y)`: `(γ, x', y')`. -/
private abbrev PrimalVar (M N : Type*) := Unit ⊕ (M ⊕ N)

/-- Constraint index type for the matrix formulation of `Primal(x, y)` on active sets `I, J`. -/
private abbrev PrimalRow (M N : Type*) (I : Set M) (J : Set N) :=
  ({i : M // i ∈ I} ⊕ {j : N // j ∈ J}) ⊕ ((M ⊕ N) ⊕ (Bool ⊕ Bool))

/-- Strong LP duality for `PrimalFeasibleOn` and `DualFeasibleOn` (`main.tex:302–306`),
proved directly from `Matrix.exists_isGreatest_isLeast_dotProduct`. -/
theorem exists_primal_dual_optimal_on [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ)
    (I : Set M) (J : Set N) (hIJ : I.Nonempty ∨ J.Nonempty) :
    ∃ x' y' γ p q a b,
      PrimalFeasibleOn G x y I J x' y' γ ∧
      DualFeasibleOn G x y I J p q a b ∧
      dualObj G x y p q a b = γ := by
  classical
  let A : Matrix (PrimalRow M N I J) (PrimalVar M N) ℝ := fun r c =>
    match r, c with
    | .inl (.inl _), .inl () => -1
    | .inl (.inl _), .inr (.inl k) => -(G.A *ᵥ y) k
    | .inl (.inl i), .inr (.inr l) => G.A i.1 l - (x ᵥ* G.A) l
    | .inl (.inr _), .inl () => -1
    | .inl (.inr j), .inr (.inl k) => G.B k j.1 - (G.B *ᵥ y) k
    | .inl (.inr _), .inr (.inr l) => -(x ᵥ* G.B) l
    | .inr (.inl (.inl k₁)), .inr (.inl k₂) => if k₁ = k₂ then -1 else 0
    | .inr (.inl (.inr l₁)), .inr (.inr l₂) => if l₁ = l₂ then -1 else 0
    | .inr (.inr (.inl true)), .inr (.inl _) => 1
    | .inr (.inr (.inl false)), .inr (.inl _) => -1
    | .inr (.inr (.inr true)), .inr (.inr _) => 1
    | .inr (.inr (.inr false)), .inr (.inr _) => -1
    | _, _ => 0
  let rhs : PrimalRow M N I J → ℝ := fun r =>
    match r with
    | .inl (.inl _) => -G.payoff₁ x y
    | .inl (.inr _) => -G.payoff₂ x y
    | .inr (.inl _) => 0
    | .inr (.inr (.inl true)) => 1
    | .inr (.inr (.inl false)) => -1
    | .inr (.inr (.inr true)) => 1
    | .inr (.inr (.inr false)) => -1
  let obj : PrimalVar M N → ℝ := fun c =>
    match c with
    | .inl () => -1
    | .inr _ => 0
  have hmul_inl_inl : ∀ (u : PrimalVar M N → ℝ) (i : {i : M // i ∈ I}),
      (A *ᵥ u) (.inl (.inl i)) =
        -u (.inl ()) - G.payoff₁ (fun k => u (.inr (.inl k))) y +
          (G.A *ᵥ (fun l => u (.inr (.inr l)))) i.1 -
          G.payoff₁ x (fun l => u (.inr (.inr l))) := by
    intro u i
    rw [mulVec, dotProduct]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, A]
    have hx' : ∑ k : M, (-(G.A *ᵥ y) k) * u (.inr (.inl k)) =
        -G.payoff₁ (fun k => u (.inr (.inl k))) y := by
      rw [G.payoff₁_eq_dotProduct, dotProduct, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => by ring
    have hy' : ∑ l : N, (G.A i.1 l - (x ᵥ* G.A) l) * u (.inr (.inr l)) =
        (G.A *ᵥ (fun l => u (.inr (.inr l)))) i.1 -
          G.payoff₁ x (fun l => u (.inr (.inr l))) := by
      rw [G.payoff₁_eq_dotProduct, dotProduct_mulVec, dotProduct_comm]
      simp only [mulVec, dotProduct, sub_mul, sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun l _ => by ring
    rw [hx', hy']
    ring
  have hmul_inl_inr : ∀ (u : PrimalVar M N → ℝ) (j : {j : N // j ∈ J}),
      (A *ᵥ u) (.inl (.inr j)) =
        -u (.inl ()) + ((fun k => u (.inr (.inl k))) ᵥ* G.B) j.1 -
          G.payoff₂ (fun k => u (.inr (.inl k))) y -
          G.payoff₂ x (fun l => u (.inr (.inr l))) := by
    intro u j
    rw [mulVec, dotProduct]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, A]
    have hx' : ∑ k : M, (G.B k j.1 - (G.B *ᵥ y) k) * u (.inr (.inl k)) =
        ((fun k => u (.inr (.inl k))) ᵥ* G.B) j.1 -
          G.payoff₂ (fun k => u (.inr (.inl k))) y := by
      rw [G.payoff₂_eq_dotProduct, dotProduct_comm, ← dotProduct_mulVec]
      simp only [vecMul, dotProduct, sub_mul, sum_sub_distrib]
      congr 1 <;> refine sum_congr rfl fun k _ => by ring
    have hy' : ∑ l : N, (-(x ᵥ* G.B) l) * u (.inr (.inr l)) =
        -G.payoff₂ x (fun l => u (.inr (.inr l))) := by
      rw [G.payoff₂_eq_dotProduct, dotProduct, ← sum_neg_distrib]
      refine sum_congr rfl fun l _ => by ring
    rw [hx', hy']
    ring
  have hP_iff : ∀ u : PrimalVar M N → ℝ, A *ᵥ u ≤ rhs ↔
      PrimalFeasibleOn G x y I J
        (fun k => u (.inr (.inl k))) (fun l => u (.inr (.inr l))) (u (.inl ())) := by
    intro u
    rw [primalFeasibleOn_iff, isMixedStrategy_iff, isMixedStrategy_iff]
    constructor
    · intro hu
      have hxnn : ∀ k, 0 ≤ u (.inr (.inl k)) := fun k => by
        have h := hu (.inr (.inl (.inl k)))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add, add_zero,
          ite_mul, neg_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte] at h
        linarith
      have hynn : ∀ l, 0 ≤ u (.inr (.inr l)) := fun l => by
        have h := hu (.inr (.inl (.inr l)))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add,
          ite_mul, neg_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte] at h
        linarith
      have hxsum : ∑ k, u (.inr (.inl k)) = 1 := by
        have h1 := hu (.inr (.inr (.inl true)))
        have h2 := hu (.inr (.inr (.inl false)))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add, add_zero,
          one_mul, neg_mul, sum_neg_distrib] at h1 h2
        linarith
      have hysum : ∑ l, u (.inr (.inr l)) = 1 := by
        have h1 := hu (.inr (.inr (.inr true)))
        have h2 := hu (.inr (.inr (.inr false)))
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add,
          one_mul, neg_mul, sum_neg_distrib] at h1 h2
        linarith
      refine ⟨⟨hxnn, hxsum⟩, ⟨hynn, hysum⟩, fun i hi => ?_, fun j hj => ?_⟩
      · have h := hu (.inl (.inl ⟨i, hi⟩))
        rw [hmul_inl_inl] at h
        simp only [rhs] at h
        linarith
      · have h := hu (.inl (.inr ⟨j, hj⟩))
        rw [hmul_inl_inr] at h
        simp only [rhs] at h
        linarith
    · rintro ⟨⟨hxnn, hxsum⟩, ⟨hynn, hysum⟩, hI, hJ⟩ r
      rcases r with (i | j) | ((k | l) | (b | b))
      · rw [hmul_inl_inl]
        simp only [rhs]
        linarith [hI i.1 i.2]
      · rw [hmul_inl_inr]
        simp only [rhs]
        linarith [hJ j.1 j.2]
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add, add_zero,
          ite_mul, neg_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        linarith [hxnn k]
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add,
          ite_mul, neg_mul, one_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        linarith [hynn l]
      · cases b <;>
          simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
            PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add, add_zero,
            one_mul, neg_mul, sum_neg_distrib] <;>
          linarith
      · cases b <;>
          simp only [mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
            PUnit.default_eq_unit, A, rhs, zero_mul, sum_const_zero, zero_add,
            one_mul, neg_mul, sum_neg_distrib] <;>
          linarith
  have hP_feas : ∃ u, A *ᵥ u ≤ rhs := by
    obtain ⟨i₀⟩ := ‹Nonempty M›
    obtain ⟨j₀⟩ := ‹Nonempty N›
    let x₀ : M → ℝ := Pi.single i₀ 1
    let y₀ : N → ℝ := Pi.single j₀ 1
    let γ₀ : ℝ := max
      (maxRowPayoff G y₀ - G.payoff₁ x y₀ - G.payoff₁ x₀ y + G.payoff₁ x y)
      (maxColPayoff G x₀ - G.payoff₂ x₀ y - G.payoff₂ x y₀ + G.payoff₂ x y)
    let u₀ : PrimalVar M N → ℝ := Sum.elim (fun _ => γ₀) (Sum.elim x₀ y₀)
    refine ⟨u₀, (hP_iff u₀).2 ?_⟩
    refine primalFeasibleOn_iff.2 ⟨isMixedStrategy_single i₀, isMixedStrategy_single j₀,
      fun i _ => ?_, fun j _ => ?_⟩
    · have h1 := mulVec_A_le_maxRowPayoff G y₀ i
      have h2 : maxRowPayoff G y₀ - G.payoff₁ x y₀ - G.payoff₁ x₀ y + G.payoff₁ x y ≤ γ₀ :=
        le_max_left _ _
      change (G.A *ᵥ y₀) i - G.payoff₁ x y₀ - G.payoff₁ x₀ y + G.payoff₁ x y ≤ γ₀
      linarith
    · have h1 := vecMul_B_le_maxColPayoff G x₀ j
      have h2 : maxColPayoff G x₀ - G.payoff₂ x₀ y - G.payoff₂ x y₀ + G.payoff₂ x y ≤ γ₀ :=
        le_max_right _ _
      change (x₀ ᵥ* G.B) j - G.payoff₂ x₀ y - G.payoff₂ x y₀ + G.payoff₂ x y ≤ γ₀
      linarith
  have hD_feas : ∃ v, 0 ≤ v ∧ v ᵥ* A = obj := by
    have hD_of_pq : ∀ (p₀ : {i : M // i ∈ I} → ℝ) (q₀ : {j : N // j ∈ J} → ℝ),
        (∀ i, 0 ≤ p₀ i) → (∀ j, 0 ≤ q₀ j) → (∑ i, p₀ i) + (∑ j, q₀ j) = 1 →
        ∃ v, 0 ≤ v ∧ v ᵥ* A = obj := by
      intro p₀ q₀ hp₀_nn hq₀_nn hpq₀
      let rx : M → ℝ := fun k =>
        ∑ i : {i : M // i ∈ I}, p₀ i * (-(G.A *ᵥ y) k) +
        ∑ j : {j : N // j ∈ J}, q₀ j * (G.B k j.1 - (G.B *ᵥ y) k)
      let ry : N → ℝ := fun l =>
        ∑ i : {i : M // i ∈ I}, p₀ i * (G.A i.1 l - (x ᵥ* G.A) l) +
        ∑ j : {j : N // j ∈ J}, q₀ j * (-(x ᵥ* G.B) l)
      let aNeg : ℝ := max 0 (-(univ.inf' univ_nonempty rx))
      let bNeg : ℝ := max 0 (-(univ.inf' univ_nonempty ry))
      let v₀ : PrimalRow M N I J → ℝ := fun r =>
        match r with
        | .inl (.inl i) => p₀ i
        | .inl (.inr j) => q₀ j
        | .inr (.inl (.inl k)) => rx k + aNeg
        | .inr (.inl (.inr l)) => ry l + bNeg
        | .inr (.inr (.inl true)) => aNeg
        | .inr (.inr (.inl false)) => 0
        | .inr (.inr (.inr true)) => bNeg
        | .inr (.inr (.inr false)) => 0
      refine ⟨v₀, fun r => ?_, ?_⟩
      · rcases r with (i | j) | ((k | l) | (b | b))
        · exact hp₀_nn i
        · exact hq₀_nn j
        · have hle : univ.inf' univ_nonempty rx ≤ rx k := inf'_le _ (mem_univ k)
          have h2 : -(univ.inf' univ_nonempty rx) ≤ aNeg := le_max_right _ _
          change 0 ≤ rx k + aNeg
          linarith
        · have hle : univ.inf' univ_nonempty ry ≤ ry l := inf'_le _ (mem_univ l)
          have h2 : -(univ.inf' univ_nonempty ry) ≤ bNeg := le_max_right _ _
          change 0 ≤ ry l + bNeg
          linarith
        · cases b
          · exact le_rfl
          · exact le_max_left _ _
        · cases b
          · exact le_rfl
          · exact le_max_left _ _
      · ext c
        rcases c with ⟨⟩ | (k | l)
        · rw [vecMul, dotProduct]
          simp only [Fintype.sum_sum_type, v₀, A, obj, mul_zero,
            sum_const_zero, add_zero, mul_neg, mul_one, sum_neg_distrib]
          linarith
        · rw [vecMul, dotProduct]
          simp only [Fintype.sum_sum_type, Fintype.sum_bool, v₀, A, obj, mul_zero,
            sum_const_zero, add_zero, mul_ite, mul_neg, mul_one,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          have hrx : ∑ i : {i : M // i ∈ I}, -(p₀ i * (G.A *ᵥ y) k) +
              ∑ j : {j : N // j ∈ J}, q₀ j * (G.B k j.1 - (G.B *ᵥ y) k) = rx k := by
            dsimp only [rx]
            congr 1
            refine sum_congr rfl fun i _ => by ring
          rw [hrx]; ring
        · rw [vecMul, dotProduct]
          simp only [Fintype.sum_sum_type, Fintype.sum_bool, v₀, A, obj, mul_zero,
            sum_const_zero, mul_ite, mul_neg, mul_one,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          have hry : ∑ i : {i : M // i ∈ I}, p₀ i * (G.A i.1 l - (x ᵥ* G.A) l) +
              ∑ j : {j : N // j ∈ J}, -(q₀ j * (x ᵥ* G.B) l) = ry l := by
            dsimp only [ry]
            congr 1
            refine sum_congr rfl fun j _ => by ring
          rw [hry]; ring
    rcases hIJ with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
    · refine hD_of_pq (fun i => if i = ⟨i₀, hi₀⟩ then 1 else 0) (fun _ => 0)
        (fun i => by split_ifs <;> norm_num) (fun _ => le_rfl) ?_
      simp
    · refine hD_of_pq (fun _ => 0) (fun j => if j = ⟨j₀, hj₀⟩ then 1 else 0)
        (fun _ => le_rfl) (fun j => by split_ifs <;> norm_num) ?_
      simp
  obtain ⟨val, ⟨⟨u, hu, hval_u⟩, _⟩, ⟨⟨v, ⟨hv0, hvA⟩, hval_v⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct A rhs obj hP_feas hD_feas
  let p : M → ℝ := fun i => if hi : i ∈ I then v (.inl (.inl ⟨i, hi⟩)) else 0
  let q : N → ℝ := fun j => if hj : j ∈ J then v (.inl (.inr ⟨j, hj⟩)) else 0
  let a : ℝ := v (.inr (.inr (.inl false))) - v (.inr (.inr (.inl true)))
  let b : ℝ := v (.inr (.inr (.inr false))) - v (.inr (.inr (.inr true)))
  have hp_sum : ∀ f : M → ℝ, ∑ i : M, f i * p i =
      ∑ i : {i : M // i ∈ I}, v (.inl (.inl i)) * f i.1 := by
    intro f
    calc ∑ i : M, f i * p i
        = ∑ i ∈ univ.filter (· ∈ I), f i * p i := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun i _ hi => ?_
          have hnot : i ∉ I := by simpa using hi
          simp [p, hnot]
      _ = ∑ i : {i : M // i ∈ I}, v (.inl (.inl i)) * f i.1 := by
          refine Finset.sum_bij (fun i hi => ⟨i, (mem_filter.1 hi).2⟩)
            (fun _ _ => mem_univ _)
            (fun i₁ _ i₂ _ h => congrArg Subtype.val h)
            (fun i _ => ⟨i.1, mem_filter.2 ⟨mem_univ _, i.2⟩, rfl⟩)
            (fun i hi => ?_)
          have hmem : i ∈ I := (mem_filter.1 hi).2
          simp [p, hmem, mul_comm]
  have hq_sum : ∀ g : N → ℝ, ∑ j : N, g j * q j =
      ∑ j : {j : N // j ∈ J}, v (.inl (.inr j)) * g j.1 := by
    intro g
    calc ∑ j : N, g j * q j
        = ∑ j ∈ univ.filter (· ∈ J), g j * q j := by
          symm
          refine Finset.sum_subset (filter_subset _ _) fun j _ hj => ?_
          have hnot : j ∉ J := by simpa using hj
          simp [q, hnot]
      _ = ∑ j : {j : N // j ∈ J}, v (.inl (.inr j)) * g j.1 := by
          refine Finset.sum_bij (fun j hj => ⟨j, (mem_filter.1 hj).2⟩)
            (fun _ _ => mem_univ _)
            (fun j₁ _ j₂ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, mem_filter.2 ⟨mem_univ _, j.2⟩, rfl⟩)
            (fun j hj => ?_)
          have hmem : j ∈ J := (mem_filter.1 hj).2
          simp [q, hmem, mul_comm]
  have hp_tot : ∑ i : M, p i = ∑ i : {i : M // i ∈ I}, v (.inl (.inl i)) := by
    simpa only [one_mul, mul_one] using hp_sum (fun _ => 1)
  have hq_tot : ∑ j : N, q j = ∑ j : {j : N // j ∈ J}, v (.inl (.inr j)) := by
    simpa only [one_mul, mul_one] using hq_sum (fun _ => 1)
  have hD_valid : DualFeasibleOn G x y I J p q a b := by
    refine dualFeasibleOn_iff.2 ⟨fun i => ?_, fun j => ?_, fun i hi => ?_, fun j hj => ?_,
      ?_, fun k => ?_, fun l => ?_⟩
    · dsimp only [p]; split_ifs
      · exact hv0 _
      · exact le_rfl
    · dsimp only [q]; split_ifs
      · exact hv0 _
      · exact le_rfl
    · dsimp only [p]; simp [hi]
    · dsimp only [q]; simp [hj]
    · have h0 := congr_fun hvA (.inl ())
      rw [vecMul, dotProduct] at h0
      simp only [Fintype.sum_sum_type, A, obj, mul_zero,
        sum_const_zero, add_zero, mul_neg, mul_one, sum_neg_distrib] at h0
      rw [hp_tot, hq_tot]
      linarith
    · have hk := congr_fun hvA (.inr (.inl k))
      rw [vecMul, dotProduct] at hk
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, A, obj, mul_zero,
        sum_const_zero, add_zero, mul_ite, mul_neg, mul_one,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hk
      rw [hp_sum (fun _ => -(G.A *ᵥ y) k), hq_sum (fun j => -(G.B *ᵥ y) k + G.B k j)]
      have heq1 : ∑ i : {i : M // i ∈ I}, v (.inl (.inl i)) * (-(G.A *ᵥ y) k) =
          ∑ i : {i : M // i ∈ I}, -(v (.inl (.inl i)) * (G.A *ᵥ y) k) :=
        sum_congr rfl fun i _ => by ring
      have heq2 : ∑ j : {j : N // j ∈ J}, v (.inl (.inr j)) * (-(G.B *ᵥ y) k + G.B k j.1) =
          ∑ j : {j : N // j ∈ J}, v (.inl (.inr j)) * (G.B k j.1 - (G.B *ᵥ y) k) :=
        sum_congr rfl fun j _ => by ring
      rw [heq1, heq2]
      have hr : 0 ≤ v (.inr (.inl (.inl k))) := hv0 _
      dsimp only [a]
      linarith
    · have hl := congr_fun hvA (.inr (.inr l))
      rw [vecMul, dotProduct] at hl
      simp only [Fintype.sum_sum_type, Fintype.sum_bool, A, obj, mul_zero,
        sum_const_zero, mul_ite, mul_neg, mul_one,
        Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hl
      rw [hq_sum (fun _ => -(x ᵥ* G.B) l), hp_sum (fun i => -(x ᵥ* G.A) l + G.A i l)]
      have heq1 : ∑ j : {j : N // j ∈ J}, v (.inl (.inr j)) * (-(x ᵥ* G.B) l) =
          ∑ j : {j : N // j ∈ J}, -(v (.inl (.inr j)) * (x ᵥ* G.B) l) :=
        sum_congr rfl fun j _ => by ring
      have heq2 : ∑ i : {i : M // i ∈ I}, v (.inl (.inl i)) * (-(x ᵥ* G.A) l + G.A i.1 l) =
          ∑ i : {i : M // i ∈ I}, v (.inl (.inl i)) * (G.A i.1 l - (x ᵥ* G.A) l) :=
        sum_congr rfl fun i _ => by ring
      rw [heq1, heq2]
      have hs : 0 ≤ v (.inr (.inl (.inr l))) := hv0 _
      dsimp only [b]
      linarith
  have hobj_u : obj ⬝ᵥ u = -u (.inl ()) := by
    rw [dotProduct]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, obj, zero_mul, sum_const_zero, add_zero, neg_mul, one_mul]
  have hobj_v : v ⬝ᵥ rhs = -dualObj G x y p q a b := by
    rw [dualObj_eq, hp_tot, hq_tot, dotProduct]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, rhs, mul_zero,
      sum_const_zero, mul_neg, mul_one, sum_neg_distrib, ← sum_mul, a, b]
    ring
  refine ⟨fun k => u (.inr (.inl k)), fun l => u (.inr (.inr l)), u (.inl ()), p, q, a, b,
    (hP_iff u).1 hu, hD_valid, ?_⟩
  linarith [hval_u, hval_v, hobj_u, hobj_v]

/-- Strong LP duality for the exact Tsaknakis–Spirakis pair `Primal(x, y)` and `Dual(x, y)`
(`main.tex:190–197, 228–243, 302–306`): both programs attain their optima and their optimal
objective values coincide. -/
theorem exists_primal_dual_optimal [Nonempty M] [Nonempty N]
    (G : BimatrixGame M N) (x : M → ℝ) (y : N → ℝ) :
    ∃ x' y' γ p q a b,
      IsPrimalOptimal G x y x' y' γ ∧
      IsDualOptimal G x y p q a b ∧
      dualObj G x y p q a b = γ := by
  obtain ⟨i₀, hi₀, -⟩ := exists_isPureBestResponse₁ G y
  obtain ⟨x', y', γ, p, q, a, b, hP, hD, heq⟩ :=
    exists_primal_dual_optimal_on G x y
      {i | G.IsPureBestResponse₁ y i} {j | G.IsPureBestResponse₂ x j} (.inl ⟨i₀, hi₀⟩)
  refine ⟨x', y', γ, p, q, a, b,
    isPrimalOptimal_iff.2 ⟨primalFeasible_iff.2 hP,
      fun x'' y'' γ'' hP'' => heq ▸ primal_weak_duality G x y _ _ (primalFeasible_iff.1 hP'') hD⟩,
    isDualOptimal_iff.2 ⟨dualFeasible_iff.2 hD,
      fun p' q' a' b' hD' =>
        heq.symm ▸ primal_weak_duality G x y _ _ hP (dualFeasible_iff.1 hD')⟩,
    heq⟩

/-- Optimal primal and dual solutions of `Primal(x, y)` and `Dual(x, y)` have equal objective
values (`main.tex:305`). -/
theorem dualObj_eq_of_optimal [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ}
    {x' : M → ℝ} {y' : N → ℝ} {γ : ℝ} {p : M → ℝ} {q : N → ℝ} {a b : ℝ}
    (hP : IsPrimalOptimal G x y x' y' γ) (hD : IsDualOptimal G x y p q a b) :
    dualObj G x y p q a b = γ := by
  obtain ⟨x₀, y₀, γ₀, p₀, q₀, a₀, b₀, hP₀, hD₀, heq₀⟩ := exists_primal_dual_optimal G x y
  have h1 : γ ≤ γ₀ := (isPrimalOptimal_iff.1 hP).2 x₀ y₀ γ₀ (isPrimalOptimal_iff.1 hP₀).1
  have h2 : γ₀ ≤ γ := (isPrimalOptimal_iff.1 hP₀).2 x' y' γ (isPrimalOptimal_iff.1 hP).1
  have h3 : dualObj G x y p₀ q₀ a₀ b₀ ≤ dualObj G x y p q a b :=
    (isDualOptimal_iff.1 hD).2 p₀ q₀ a₀ b₀ (isDualOptimal_iff.1 hD₀).1
  have h4 : dualObj G x y p q a b ≤ dualObj G x y p₀ q₀ a₀ b₀ :=
    (isDualOptimal_iff.1 hD₀).2 p q a b (isDualOptimal_iff.1 hD).1
  linarith

/-- Extract the dual row strategy `w` from dual weights `p`: normalized `p / ∑ p` when
`∑ p > 0`, falling back to a pure best response against `y` when `∑ p = 0` (`main.tex:248–249`). -/
@[nolint defsWithUnderscore]
noncomputable def dualRowStrategy [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ)
    (p : M → ℝ) : M → ℝ := by
  classical
  exact if ∑ i, p i = 0 then Pi.single (exists_isPureBestResponse₁ G y).choose 1
    else (∑ i, p i)⁻¹ • p

/-- Extract the dual column strategy `z` from dual weights `q`: normalized `q / ∑ q` when
`∑ q > 0`, falling back to a pure best response against `x` when `∑ q = 0` (`main.tex:250–252`). -/
@[nolint defsWithUnderscore]
noncomputable def dualColStrategy [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ)
    (q : N → ℝ) : N → ℝ := by
  classical
  exact if ∑ j, q j = 0 then Pi.single (exists_isPureBestResponse₂ G x).choose 1
    else (∑ j, q j)⁻¹ • q

/-- `dualRowStrategy` is a mixed strategy whenever `0 ≤ p`. -/
theorem isMixedStrategy_dualRowStrategy [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ)
    {p : M → ℝ} (hp : ∀ i, 0 ≤ p i) :
    IsMixedStrategy (dualRowStrategy G y p) := by
  classical
  rw [dualRowStrategy]
  split_ifs with h0
  · exact isMixedStrategy_single _
  · have hne : p ≠ 0 := by
      intro hp0; subst hp0; exact h0 (by simp)
    exact isMixedStrategy_inv_sum_smul hp hne

/-- `dualColStrategy` is a mixed strategy whenever `0 ≤ q`. -/
theorem isMixedStrategy_dualColStrategy [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ)
    {q : N → ℝ} (hq : ∀ j, 0 ≤ q j) :
    IsMixedStrategy (dualColStrategy G x q) := by
  classical
  rw [dualColStrategy]
  split_ifs with h0
  · exact isMixedStrategy_single _
  · have hne : q ≠ 0 := by
      intro hq0; subst hq0; exact h0 (by simp)
    exact isMixedStrategy_inv_sum_smul hq hne

/-- Scaling relation `(∑ p) • dualRowStrategy = p` for nonnegative `p`. -/
theorem sum_smul_dualRowStrategy [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ)
    {p : M → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) • dualRowStrategy G y p = p := by
  classical
  rw [dualRowStrategy]
  split_ifs with h0
  · rw [h0, zero_smul]
    ext i
    exact ((sum_eq_zero_iff_of_nonneg fun k _ => hp k).1 h0 i (mem_univ i)).symm
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- Scaling relation `(∑ q) • dualColStrategy = q` for nonnegative `q`. -/
theorem sum_smul_dualColStrategy [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ)
    {q : N → ℝ} (hq : ∀ j, 0 ≤ q j) :
    (∑ j, q j) • dualColStrategy G x q = q := by
  classical
  rw [dualColStrategy]
  split_ifs with h0
  · rw [h0, zero_smul]
    ext j
    exact ((sum_eq_zero_iff_of_nonneg fun k _ => hq k).1 h0 j (mem_univ j)).symm
  · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]

/-- When `p` is supported on `B_r(y)`, `dualRowStrategy G y p` is a best response to `y`
(`main.tex:249`). -/
theorem isBestResponse₁_dualRowStrategy [Nonempty M] (G : BimatrixGame M N) (y : N → ℝ)
    {p : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hsupp : ∀ i, ¬G.IsPureBestResponse₁ y i → p i = 0) :
    G.IsBestResponse₁ (dualRowStrategy G y p) y := by
  classical
  refine BimatrixGame.isBestResponse₁_iff.2 ⟨isMixedStrategy_dualRowStrategy G y hp, fun i hi => ?_⟩
  rw [dualRowStrategy] at hi
  split_ifs at hi with h0
  · by_cases heq : i = (exists_isPureBestResponse₁ G y).choose
    · subst heq; exact (exists_isPureBestResponse₁ G y).choose_spec.1
    · simp [Pi.single_eq_of_ne heq] at hi
  · by_contra hnot
    simp only [Pi.smul_apply, smul_eq_mul, hsupp i hnot, mul_zero] at hi
    exact lt_irrefl 0 hi

/-- When `q` is supported on `B_c(x)`, `dualColStrategy G x q` is a best response to `x`
(`main.tex:252`). -/
theorem isBestResponse₂_dualColStrategy [Nonempty N] (G : BimatrixGame M N) (x : M → ℝ)
    {q : N → ℝ} (hq : ∀ j, 0 ≤ q j)
    (hsupp : ∀ j, ¬G.IsPureBestResponse₂ x j → q j = 0) :
    G.IsBestResponse₂ (dualColStrategy G x q) x := by
  classical
  refine BimatrixGame.isBestResponse₂_iff.2 ⟨isMixedStrategy_dualColStrategy G x hq, fun j hj => ?_⟩
  rw [dualColStrategy] at hj
  split_ifs at hj with h0
  · by_cases heq : j = (exists_isPureBestResponse₂ G x).choose
    · subst heq; exact (exists_isPureBestResponse₂ G x).choose_spec.1
    · simp [Pi.single_eq_of_ne heq] at hj
  · by_contra hnot
    simp only [Pi.smul_apply, smul_eq_mul, hsupp j hnot, mul_zero] at hj
    exact lt_irrefl 0 hj

end LPDuality

section Section3Lemmas

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

omit [Nonempty M] [Nonempty N] in
/-- **Fact (`main.tex:260–261`)**: In a normalized bimatrix game, for any mixed strategies
`x_s, y_s, w, z`, we have `λ ≤ 1`, `μ ≤ 1`, `R(w, z) ≥ λ`, and `C(w, z) ≥ μ`. -/
theorem fact_lambda_mu_bounds {G : BimatrixGame M N} (hG : IsNormalized G)
    {x_s w : M → ℝ} {y_s z : N → ℝ}
    (hx_s : IsMixedStrategy x_s) (hy_s : IsMixedStrategy y_s)
    (hw : IsMixedStrategy w) (hz : IsMixedStrategy z) :
    lambdaParam G x_s w z ≤ 1 ∧ muParam G w y_s z ≤ 1 ∧
      lambdaParam G x_s w z ≤ G.payoff₁ w z ∧ muParam G w y_s z ≤ G.payoff₂ w z := by
  rw [lambdaParam_eq, muParam_eq]
  have h1 := payoff₁_nonneg hG hx_s hz
  have h2 := payoff₁_le_one hG hw hz
  have h3 := payoff₂_nonneg hG hw hy_s
  have h4 := payoff₂_le_one hG hw hz
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Lemma `lem:stationary-bound` (`main.tex:290–318`)**: From any `δ`-stationary point
`(x_s, y_s)` and any optimal dual solution `(p, q, a, b)` of `Dual(x_s, y_s)`, with
`w = dualRowStrategy G y_s p`, `z = dualColStrategy G x_s q`, and `P = ∑ i, p i`,
for every mixed profile `(x', y')`:
`g(x_s, y_s) ≤ P * (R(w, y') - R(x', y_s) - R(x_s, y') + R(x_s, y_s))`
`+ (1 - P) * (C(x', z) - C(x', y_s) - C(x_s, y') + C(x_s, y_s)) + δ`. -/
theorem stationary_bound_of_dualOptimal {G : BimatrixGame M N} {δ : ℝ}
    {x_s : M → ℝ} {y_s : N → ℝ} {p : M → ℝ} {q : N → ℝ} {a b : ℝ}
    (hstat : IsDeltaStationary G δ x_s y_s)
    (hD : IsDualOptimal G x_s y_s p q a b)
    {x' : M → ℝ} {y' : N → ℝ}
    (hx' : IsMixedStrategy x') (hy' : IsMixedStrategy y') :
    let w := dualRowStrategy G y_s p
    let z := dualColStrategy G x_s q
    let P := ∑ i, p i
    maxRegret G x_s y_s ≤
      P * (G.payoff₁ w y' - G.payoff₁ x' y_s - G.payoff₁ x_s y' + G.payoff₁ x_s y_s) +
      (1 - P) * (G.payoff₂ x' z - G.payoff₂ x' y_s - G.payoff₂ x_s y' + G.payoff₂ x_s y_s) + δ := by
  intro w z P
  obtain ⟨xP, yP, γ, p₀, q₀, a₀, b₀, hPopt, -, -⟩ := exists_primal_dual_optimal G x_s y_s
  have hγ_eq : dualObj G x_s y_s p q a b = γ := dualObj_eq_of_optimal hPopt hD
  have hstat_le : maxRegret G x_s y_s ≤ γ + δ :=
    (isDeltaStationary_iff.1 hstat).2.2 xP yP γ (isPrimalOptimal_iff.1 hPopt).1
  obtain ⟨hp0, hq0, -, -, hpq, ha, hb⟩ :=
    dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)
  have hQ : ∑ j, q j = 1 - P := by linarith
  have hw_scale : P • w = p := sum_smul_dualRowStrategy G y_s hp0
  have hz_scale : (1 - P) • z = q := by
    rw [← hQ]; exact sum_smul_dualColStrategy G x_s hq0
  have ha_le : a ≤ -P * G.payoff₁ x' y_s - (1 - P) * G.payoff₂ x' y_s +
      (1 - P) * G.payoff₂ x' z := by
    have hsum : a ≤ ∑ k, x' k *
        (∑ i, (-(G.A *ᵥ y_s) k) * p i + ∑ j, (-(G.B *ᵥ y_s) k + G.B k j) * q j) := by
      simpa [dotProduct] using dotProduct_ge_of_forall_ge hx' ha
    have hrewrite :
        ∑ k, x' k * (∑ i, (-(G.A *ᵥ y_s) k) * p i + ∑ j, (-(G.B *ᵥ y_s) k + G.B k j) * q j) =
        -P * G.payoff₁ x' y_s - (1 - P) * G.payoff₂ x' y_s + (1 - P) * G.payoff₂ x' z := by
      have h1 : ∑ k, x' k * ∑ i, (-(G.A *ᵥ y_s) k) * p i = -P * G.payoff₁ x' y_s := by
        rw [G.payoff₁_eq_dotProduct, dotProduct]
        calc ∑ k, x' k * ∑ i, (-(G.A *ᵥ y_s) k) * p i
            = ∑ k, (-(x' k * (G.A *ᵥ y_s) k)) * P := by
              refine sum_congr rfl fun k _ => by rw [← mul_sum]; ring
          _ = -P * ∑ k, x' k * (G.A *ᵥ y_s) k := by
              rw [← sum_mul, sum_neg_distrib]; ring
      have h2 : ∑ k, x' k * ∑ j, (-(G.B *ᵥ y_s) k) * q j = -(1 - P) * G.payoff₂ x' y_s := by
        rw [G.payoff₂_eq_dotProduct, dotProduct_comm, ← dotProduct_mulVec, dotProduct]
        calc ∑ k, x' k * ∑ j, (-(G.B *ᵥ y_s) k) * q j
            = ∑ k, (-(x' k * (G.B *ᵥ y_s) k)) * (∑ j, q j) := by
              refine sum_congr rfl fun k _ => by rw [← mul_sum]; ring
          _ = -(1 - P) * ∑ k, x' k * (G.B *ᵥ y_s) k := by
              rw [hQ, ← sum_mul, sum_neg_distrib]; ring
      have h3 : ∑ k, x' k * ∑ j, G.B k j * q j = (1 - P) * G.payoff₂ x' z := by
        rw [G.payoff₂_eq_dotProduct, ← hz_scale, ← smul_eq_mul, ← smul_dotProduct]
        calc ∑ k, x' k * ∑ j, G.B k j * ((1 - P) • z) j
            = ∑ j, ((1 - P) • z) j * ∑ k, x' k * G.B k j := by
              simp only [mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
          _ = ((1 - P) • z) ⬝ᵥ (x' ᵥ* G.B) := rfl
      calc ∑ k, x' k * (∑ i, (-(G.A *ᵥ y_s) k) * p i + ∑ j, (-(G.B *ᵥ y_s) k + G.B k j) * q j)
          = (∑ k, x' k * ∑ i, (-(G.A *ᵥ y_s) k) * p i) +
            (∑ k, x' k * ∑ j, (-(G.B *ᵥ y_s) k) * q j) +
            (∑ k, x' k * ∑ j, G.B k j * q j) := by
            simp only [add_mul, sum_add_distrib, mul_add]
            ring
        _ = -P * G.payoff₁ x' y_s + -(1 - P) * G.payoff₂ x' y_s +
            (1 - P) * G.payoff₂ x' z := by rw [h1, h2, h3]
        _ = _ := by ring
    linarith
  have hb_le : b ≤ -(1 - P) * G.payoff₂ x_s y' - P * G.payoff₁ x_s y' +
      P * G.payoff₁ w y' := by
    have hsum : b ≤ ∑ l, y' l *
        (∑ j, (-(x_s ᵥ* G.B) l) * q j + ∑ i, (-(x_s ᵥ* G.A) l + G.A i l) * p i) := by
      simpa [dotProduct] using dotProduct_ge_of_forall_ge hy' hb
    have hrewrite :
        ∑ l, y' l * (∑ j, (-(x_s ᵥ* G.B) l) * q j + ∑ i, (-(x_s ᵥ* G.A) l + G.A i l) * p i) =
        -(1 - P) * G.payoff₂ x_s y' - P * G.payoff₁ x_s y' + P * G.payoff₁ w y' := by
      have h1 : ∑ l, y' l * ∑ j, (-(x_s ᵥ* G.B) l) * q j = -(1 - P) * G.payoff₂ x_s y' := by
        rw [G.payoff₂_eq_dotProduct, dotProduct]
        calc ∑ l, y' l * ∑ j, (-(x_s ᵥ* G.B) l) * q j
            = ∑ l, (-(y' l * (x_s ᵥ* G.B) l)) * (∑ j, q j) := by
              refine sum_congr rfl fun l _ => by rw [← mul_sum]; ring
          _ = -(1 - P) * ∑ l, y' l * (x_s ᵥ* G.B) l := by
              rw [hQ, ← sum_mul, sum_neg_distrib]; ring
      have h2 : ∑ l, y' l * ∑ i, (-(x_s ᵥ* G.A) l) * p i = -P * G.payoff₁ x_s y' := by
        rw [G.payoff₁_eq_dotProduct, dotProduct_mulVec, dotProduct_comm, dotProduct]
        calc ∑ l, y' l * ∑ i, (-(x_s ᵥ* G.A) l) * p i
            = ∑ l, (-(y' l * (x_s ᵥ* G.A) l)) * P := by
              refine sum_congr rfl fun l _ => by rw [← mul_sum]; ring
          _ = -P * ∑ l, y' l * (x_s ᵥ* G.A) l := by
              rw [← sum_mul, sum_neg_distrib]; ring
      have h3 : ∑ l, y' l * ∑ i, G.A i l * p i = P * G.payoff₁ w y' := by
        rw [G.payoff₁_eq_dotProduct, ← hw_scale, ← smul_eq_mul, ← smul_dotProduct]
        calc ∑ l, y' l * ∑ i, G.A i l * (P • w) i
            = ∑ i, (P • w) i * ∑ l, G.A i l * y' l := by
              simp only [mul_sum]
              rw [sum_comm]
              refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
          _ = (P • w) ⬝ᵥ (G.A *ᵥ y') := rfl
      calc ∑ l, y' l * (∑ j, (-(x_s ᵥ* G.B) l) * q j + ∑ i, (-(x_s ᵥ* G.A) l + G.A i l) * p i)
          = (∑ l, y' l * ∑ j, (-(x_s ᵥ* G.B) l) * q j) +
            (∑ l, y' l * ∑ i, (-(x_s ᵥ* G.A) l) * p i) +
            (∑ l, y' l * ∑ i, G.A i l * p i) := by
            simp only [add_mul, sum_add_distrib, mul_add]
            ring
        _ = -(1 - P) * G.payoff₂ x_s y' + -P * G.payoff₁ x_s y' + P * G.payoff₁ w y' := by
            rw [h1, h2, h3]
        _ = _ := by ring
    linarith
  rw [dualObj_eq, hQ] at hγ_eq
  linarith

/-- Package an exact `δ`-stationary point and optimal dual solution into `StationaryDualData`
with `ρ = 0` (`main.tex:246–254, 290–298`). -/
@[nolint defsWithUnderscore]
noncomputable def StationaryDualData.ofDualOptimal {G : BimatrixGame M N} {δ : ℝ}
    {x_s : M → ℝ} {y_s : N → ℝ} {p : M → ℝ} {q : N → ℝ} {a b : ℝ}
    (hstat : IsDeltaStationary G δ x_s y_s)
    (hD : IsDualOptimal G x_s y_s p q a b) :
    StationaryDualData G δ 0 where
  x_s := x_s
  y_s := y_s
  w := dualRowStrategy G y_s p
  z := dualColStrategy G x_s q
  P := ∑ i, p i
  hx_s := (isDeltaStationary_iff.1 hstat).1
  hy_s := (isDeltaStationary_iff.1 hstat).2.1
  hw := isMixedStrategy_dualRowStrategy G y_s
    (dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)).1
  hz := isMixedStrategy_dualColStrategy G x_s
    (dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)).2.1
  hP0 := sum_nonneg fun i _ =>
    (dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)).1 i
  hP1 := by
    obtain ⟨-, hq0, -, -, hpq, -, -⟩ :=
      dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)
    have hq_nn : 0 ≤ ∑ j, q j := sum_nonneg fun j _ => hq0 j
    linarith
  hw_br := by
    obtain ⟨hp0, -, hpI, -, -, -, -⟩ :=
      dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)
    rw [isBestResponse₁_rowRegret_eq_zero (isBestResponse₁_dualRowStrategy G y_s hp0 hpI)]
  hz_br := by
    obtain ⟨-, hq0, -, hqJ, -, -, -⟩ :=
      dualFeasibleOn_iff.1 (dualFeasible_iff.1 (isDualOptimal_iff.1 hD).1)
    rw [isBestResponse₂_colRegret_eq_zero (isBestResponse₂_dualColStrategy G x_s hq0 hqJ)]
  bound := fun x' y' hx' hy' => stationary_bound_of_dualOptimal hstat hD hx' hy'

/-- First bound of Lemma `lem:TS-lambda-mu-bound` (`main.tex:323–333`), holding unconditionally
without any sign restriction on `λ` or `μ`:
`g(x_s, y_s) ≤ min {P * λ, (1 - P) * μ} + δ`. -/
theorem maxRegret_le_min_mul_add {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    maxRegret G D.x_s D.y_s ≤ min (D.P * lam) ((1 - D.P) * mu) + δ := by
  intro lam mu
  have h1 : maxRegret G D.x_s D.y_s ≤ D.P * lam + δ := by
    have hb := D.bound D.x_s D.z D.hx_s D.hz
    dsimp only [lam]; rw [lambdaParam_eq]
    linarith
  have h2 : maxRegret G D.x_s D.y_s ≤ (1 - D.P) * mu + δ := by
    have hb := D.bound D.w D.y_s D.hw D.hy_s
    dsimp only [mu]; rw [muParam_eq]
    linarith
  rw [← min_add_add_right]
  exact le_min h1 h2

/-- **Lemma `lem:TS-lambda-mu-bound` (`main.tex:323–336`)**: Assuming `λ > 0` and `μ > 0`
(justified by Corollary `cor:lambda-mu` immediately below),
`g(x_s, y_s) ≤ min {P * λ, (1 - P) * μ} + δ ≤ (λ * μ) / (λ + μ) + δ ≤ (λ + μ) / 4 + δ`. -/
theorem lemma_TS_lambda_mu_bound {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ)
    (hlam : 0 < lambdaParam G D.x_s D.w D.z)
    (hmu : 0 < muParam G D.w D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    maxRegret G D.x_s D.y_s ≤ min (D.P * lam) ((1 - D.P) * mu) + δ ∧
      min (D.P * lam) ((1 - D.P) * mu) + δ ≤ (lam * mu) / (lam + mu) + δ ∧
      (lam * mu) / (lam + mu) + δ ≤ (lam + mu) / 4 + δ := by
  intro lam mu
  have hsum : 0 < lam + mu := add_pos hlam hmu
  refine ⟨maxRegret_le_min_mul_add D, ?_, ?_⟩
  · have hmin : min (D.P * lam) ((1 - D.P) * mu) ≤ (lam * mu) / (lam + mu) := by
      rcases le_total D.P (mu / (lam + mu)) with hP | hP
      · calc min (D.P * lam) ((1 - D.P) * mu) ≤ D.P * lam := min_le_left _ _
          _ ≤ (mu / (lam + mu)) * lam := mul_le_mul_of_nonneg_right hP hlam.le
          _ = (lam * mu) / (lam + mu) := by ring
      · calc min (D.P * lam) ((1 - D.P) * mu) ≤ (1 - D.P) * mu := min_le_right _ _
          _ ≤ (1 - mu / (lam + mu)) * mu := mul_le_mul_of_nonneg_right (by linarith) hmu.le
          _ = (lam * mu) / (lam + mu) := by field_simp [hsum.ne']; ring
    linarith
  · have hquad : (lam * mu) / (lam + mu) ≤ (lam + mu) / 4 := by
      rw [div_le_div_iff₀ hsum (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (lam - mu)]
    linarith

/-- Counterexample showing that without `λ > 0` and `μ > 0`, the second and third inequalities
of Lemma `lem:TS-lambda-mu-bound` (`main.tex:325`) fail (`λ = -1/4, μ = 1/2, P = 0` violates
`min {P λ, (1 - P) μ} ≤ λ μ / (λ + μ)`, and `λ = -1/2, μ = 1/4` violates
`λ μ / (λ + μ) ≤ (λ + μ) / 4`). -/
theorem counterexample_TS_lambda_mu_bound_neg :
    (∃ (P lam mu : ℝ), 0 ≤ P ∧ P ≤ 1 ∧ lam ≤ 1 ∧ mu ≤ 1 ∧
      (lam * mu) / (lam + mu) < min (P * lam) ((1 - P) * mu)) ∧
    (∃ (lam mu : ℝ), lam ≤ 1 ∧ mu ≤ 1 ∧ lam + mu ≠ 0 ∧
      (lam + mu) / 4 < (lam * mu) / (lam + mu)) := by
  refine ⟨⟨0, -1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨-1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- **Corollary `cor:lambda-mu` (`main.tex:340–348`)**: If `λ ≤ 0` or `μ ≤ 0`, then `(x_s, y_s)`
is already a `δ`-Nash equilibrium. -/
theorem corollary_lambda_mu {G : BimatrixGame M N} {δ ρ : ℝ}
    (D : StationaryDualData G δ ρ)
    (h : lambdaParam G D.x_s D.w D.z ≤ 0 ∨ muParam G D.w D.y_s D.z ≤ 0) :
    IsApproxNash G δ D.x_s D.y_s := by
  refine isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, ?_⟩
  have hbound := maxRegret_le_min_mul_add D
  rcases h with hlam | hmu
  · have h1 : D.P * lambdaParam G D.x_s D.w D.z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos D.hP0 hlam
    linarith [min_le_left (D.P * lambdaParam G D.x_s D.w D.z)
      ((1 - D.P) * muParam G D.w D.y_s D.z)]
  · have h2 : (1 - D.P) * muParam G D.w D.y_s D.z ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 D.hP1) hmu
    linarith [min_le_right (D.P * lambdaParam G D.x_s D.w D.z)
      ((1 - D.P) * muParam G D.w D.y_s D.z)]

/-- **Lemma `lem:TS-good-cases` (`main.tex:353–365`)**: Cases 1–3 of the Strategy-construction
Phase each return a `(1/3 + δ)`-Nash equilibrium (for `δ ≥ 0`). -/
theorem lemma_TS_good_cases {G : BimatrixGame M N} (hG : IsNormalized G) {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (D : StationaryDualData G δ ρ) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    (min lam mu ≤ 1 / 2 → IsApproxNash G (1 / 3 + δ) D.x_s D.y_s) ∧
    (2 / 3 ≤ min lam mu → IsApproxNash G (1 / 3 + δ) D.w D.z) ∧
    (1 / 2 < min lam mu ∧ max lam mu ≤ 2 / 3 → IsApproxNash G (1 / 3 + δ) D.x_s D.y_s) := by
  intro lam mu
  obtain ⟨hlam1, hmu1, hlamR, hmuC⟩ := fact_lambda_mu_bounds hG D.hx_s D.hy_s D.hw D.hz
  refine ⟨fun hcase1 => ?_, fun hcase2 => ?_, fun ⟨hlo, hhi⟩ => ?_⟩
  · by_cases hpos : 0 < lam ∧ 0 < mu
    · obtain ⟨h1, h2, -⟩ := lemma_TS_lambda_mu_bound D hpos.1 hpos.2
      have hfrac : (lam * mu) / (lam + mu) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (add_pos hpos.1 hpos.2) (by norm_num : (0 : ℝ) < 3)]
        rcases min_cases lam mu with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
        · rw [hmin] at hcase1
          nlinarith
        · rw [hmin] at hcase1
          nlinarith
      exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
    · have hle : lam ≤ 0 ∨ mu ≤ 0 := by
        by_contra h
        push Not at h
        exact hpos h
      exact (corollary_lambda_mu D hle).mono (by linarith)
  · have hlam23 : 2 / 3 ≤ lam := hcase2.trans (min_le_left _ _)
    have hmu23 : 2 / 3 ≤ mu := hcase2.trans (min_le_right _ _)
    refine isApproxNash_iff.2 ⟨D.hw, D.hz, ?_⟩
    rw [maxRegret_eq]
    refine max_le ?_ ?_
    · linarith [rowRegret_le_one_sub_payoff₁ hG D.w D.hz]
    · linarith [colRegret_le_one_sub_payoff₂ hG D.hw D.z]
  · have hlam_pos : 0 < lam := by linarith [lt_of_lt_of_le hlo (min_le_left lam mu)]
    have hmu_pos : 0 < mu := by linarith [lt_of_lt_of_le hlo (min_le_right lam mu)]
    have hlam23 : lam ≤ 2 / 3 := (le_max_left lam mu).trans hhi
    have hmu23 : mu ≤ 2 / 3 := (le_max_right lam mu).trans hhi
    obtain ⟨h1, h2, -⟩ := lemma_TS_lambda_mu_bound D hlam_pos hmu_pos
    have hfrac : (lam * mu) / (lam + mu) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (add_pos hlam_pos hmu_pos) (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩

/-- Algebraic worst-case bound for Cases 4–5 of the original Tsaknakis–Spirakis
Strategy-construction Phase (`main.tex:274–280`): for any `c ∈ (0, 1)` satisfying
`(1 - 2 c^2)^2 ≤ 4 c (1 - c)^2` (in particular `c = 3394 / 10000`, approximating the exact
TS constant `≈ 0.339325`), either `λ μ / (λ + μ) ≤ c` or `(1 - μ) / (1 + λ - μ) ≤ c`. -/
theorem ts_case4_algebraic_bound {lam mu c : ℝ}
    (hmu_lo : 1 / 2 < mu) (hmu_hi : mu ≤ 2 / 3) (hlam_lo : 0 < lam) (hlam_hi : lam ≤ 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hdisc : (1 - 2 * c ^ 2) ^ 2 ≤ 4 * c * (1 - c) ^ 2) :
    (lam * mu) / (lam + mu) ≤ c ∨ (1 - mu) / (1 + lam - mu) ≤ c := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hsum : 0 < lam + mu := by linarith
  have hden : 0 < 1 + lam - mu := by linarith
  have h1' : c * (lam + mu) < lam * mu := (lt_div_iff₀ hsum).1 h1
  have h2' : c * (1 + lam - mu) < 1 - mu := (lt_div_iff₀ hden).1 h2
  have hmc : 0 < mu - c := by nlinarith
  have : c * mu < lam * (mu - c) := by linarith
  have h2'' : c * lam < 1 - mu - c + c * mu := by linarith
  have hprod : c ^ 2 * mu < (1 - mu - c + c * mu) * (mu - c) := by
    have hmul : c * (lam * (mu - c)) < (1 - mu - c + c * mu) * (mu - c) := by
      have : c * lam * (mu - c) < (1 - mu - c + c * mu) * (mu - c) :=
        mul_lt_mul_of_pos_right h2'' hmc
      linarith
    nlinarith
  have hpoly : (1 - c) * mu ^ 2 - (1 - 2 * c ^ 2) * mu + c * (1 - c) < 0 := by nlinarith
  have : 0 ≤ (2 * (1 - c) * mu - (1 - 2 * c ^ 2)) ^ 2 := sq_nonneg _
  have hmul4 : 4 * (1 - c) * ((1 - c) * mu ^ 2 - (1 - 2 * c ^ 2) * mu + c * (1 - c)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hpoly
  nlinarith

/-- Concrete TS Strategy-Construction Phase Case 4 bound (`main.tex:274, 278–280`) at
`c = 3394 / 10000` (and note `min (λ μ / (λ + μ)) ((1 - μ) / (1 + λ - μ)) > 0.3393` at
`λ = 808/1000, μ = 585/1000`, so `0.3393` in `main.tex:279` is a 4-decimal truncation of
the exact TS constant `≈ 0.339325`). -/
theorem ts_strategy_construction_case4 {G : BimatrixGame M N} (hG : IsNormalized G) {δ : ℝ}
    (_hδ : 0 ≤ δ) (D : StationaryDualData G δ 0)
    (hmu_lo : 1 / 2 < muParam G D.w D.y_s D.z)
    (hmu_hi : muParam G D.w D.y_s D.z ≤ 2 / 3)
    (hlam_lo : 2 / 3 < lambdaParam G D.x_s D.w D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let α := 1 / (1 + lam - mu)
    IsApproxNash G (3394 / 10000 + δ) D.x_s D.y_s ∨
      IsApproxNash G (3394 / 10000) (mix α D.w D.x_s) D.z := by
  intro lam mu α
  obtain ⟨hlam1, -, hlamR, hmuC⟩ := fact_lambda_mu_bounds hG D.hx_s D.hy_s D.hw D.hz
  have hdisc : (1 - 2 * (3394 / 10000 : ℝ) ^ 2) ^ 2 ≤
      4 * (3394 / 10000) * (1 - 3394 / 10000) ^ 2 := by norm_num
  rcases ts_case4_algebraic_bound hmu_lo hmu_hi (by linarith) hlam1 (by norm_num) (by norm_num)
      hdisc with h1 | h2
  · left
    obtain ⟨ha, hb, -⟩ := lemma_TS_lambda_mu_bound D (by linarith) (by linarith)
    exact isApproxNash_iff.2 ⟨D.hx_s, D.hy_s, by linarith⟩
  · right
    have hden : 0 < 1 + lam - mu := by linarith
    have hα0 : 0 ≤ α := div_nonneg (by norm_num) hden.le
    have hα1 : α ≤ 1 := (div_le_one hden).2 (by linarith)
    refine isApproxNash_iff.2 ⟨isMixedStrategy_mix hα0 hα1 D.hw D.hx_s, D.hz, ?_⟩
    rw [maxRegret_eq]
    refine max_le ?_ ?_
    · have hpay : α * lam ≤ G.payoff₁ (mix α D.w D.x_s) D.z := by
        rw [payoff₁_mix_left]
        have hdiff : G.payoff₁ D.x_s D.z = G.payoff₁ D.w D.z - lam := by
          dsimp only [lam]; rw [lambdaParam_eq]; ring
        rw [hdiff]
        nlinarith [hα0, hα1, hlamR]
      have hreg := rowRegret_le_one_sub_payoff₁ hG (mix α D.w D.x_s) D.hz
      have heq : 1 - α * lam = (1 - mu) / (1 + lam - mu) := by
        dsimp only [α]; field_simp [hden.ne']; ring
      linarith
    · have hcol := colRegret_mix_left_le G hα0 hα1 D.w D.x_s D.z
      have hcz : colRegret G D.x_s D.z ≤ 0 := D.hz_br
      have hcw : colRegret G D.w D.z ≤ 1 - mu := by
        linarith [colRegret_le_one_sub_payoff₂ hG D.hw D.z, hmuC]
      have hmul : α * (1 - mu) = (1 - mu) / (1 + lam - mu) := by
        dsimp only [α]; ring
      nlinarith

/-- Concrete TS Strategy-Construction Phase Case 5 bound (`main.tex:275, 278–280`) at
`c = 3394 / 10000` (symmetric to Case 4 by player swap). -/
theorem ts_strategy_construction_case5 {G : BimatrixGame M N} (hG : IsNormalized G) {δ : ℝ}
    (hδ : 0 ≤ δ) (D : StationaryDualData G δ 0)
    (hlam_lo : 1 / 2 < lambdaParam G D.x_s D.w D.z)
    (hlam_hi : lambdaParam G D.x_s D.w D.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G D.w D.y_s D.z) :
    let lam := lambdaParam G D.x_s D.w D.z
    let mu := muParam G D.w D.y_s D.z
    let α := 1 / (1 + mu - lam)
    IsApproxNash G (3394 / 10000 + δ) D.x_s D.y_s ∨
      IsApproxNash G (3394 / 10000) D.w (mix α D.z D.y_s) := by
  have h := ts_strategy_construction_case4 hG.swap hδ D.swap
    (by simpa using hlam_lo) (by simpa using hlam_hi) (by simpa using hmu_lo)
  simpa only [StationaryDualData.swap_x_s, StationaryDualData.swap_y_s,
    StationaryDualData.swap_w, StationaryDualData.swap_z,
    lambdaParam_swap, muParam_swap, isApproxNash_swap] using h

/-- Witness showing the TS Case 4/5 expression exceeds `0.3393` at `(λ, μ) = (808/1000, 585/1000)`
(confirming `0.3393` in `main.tex:279` is a 4-decimal rounding of `0.339325...`). -/
theorem ts_constant_gt_03393 :
    let lam : ℝ := 808 / 1000
    let mu : ℝ := 585 / 1000
    (3393 / 10000 : ℝ) < min ((lam * mu) / (lam + mu)) ((1 - mu) / (1 + lam - mu)) := by
  norm_num

end Section3Lemmas

section DescentAnalysis

variable {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]

omit [Nonempty M] [Nonempty N] in
/-- Bilinear expansion of row payoff difference under a convex step `(1 - ε) x + ε x'`,
`(1 - ε) y + ε y'` (`main.tex:221–222`). -/
theorem step_row_expansion {G : BimatrixGame M N} (hG : IsNormalized G)
    {x x' : M → ℝ} {y y' : N → ℝ} {ε : ℝ}
    (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hx' : IsMixedStrategy x') (hy' : IsMixedStrategy y') (i : M) :
    (G.A *ᵥ mix (1 - ε) y y') i - G.payoff₁ (mix (1 - ε) x x') (mix (1 - ε) y y') ≤
      (1 - ε) * ((G.A *ᵥ y) i - G.payoff₁ x y) +
      ε * ((G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y) +
      2 * ε ^ 2 := by
  have h1 : (G.A *ᵥ mix (1 - ε) y y') i = (1 - ε) * (G.A *ᵥ y) i + ε * (G.A *ᵥ y') i := by
    simp only [mulVec, dotProduct, mix_apply, mul_add, sum_add_distrib, sub_sub_cancel]
    have ha : ∑ j, G.A i j * ((1 - ε) * y j) = (1 - ε) * ∑ j, G.A i j * y j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    have hb : ∑ j, G.A i j * (ε * y' j) = ε * ∑ j, G.A i j * y' j := by
      rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
    rw [ha, hb]
  have h2 : G.payoff₁ (mix (1 - ε) x x') (mix (1 - ε) y y') =
      (1 - ε) ^ 2 * G.payoff₁ x y + (1 - ε) * ε * G.payoff₁ x y' +
      ε * (1 - ε) * G.payoff₁ x' y + ε ^ 2 * G.payoff₁ x' y' := by
    rw [payoff₁_mix_left, payoff₁_mix_right, payoff₁_mix_right, sub_sub_cancel]
    ring
  have hquad : G.payoff₁ x y' + G.payoff₁ x' y - G.payoff₁ x y - G.payoff₁ x' y' ≤ 2 := by
    linarith [payoff₁_le_one hG hx hy', payoff₁_le_one hG hx' hy,
      payoff₁_nonneg hG hx hy, payoff₁_nonneg hG hx' hy']
  rw [h1, h2]
  have hdiff : (1 - ε) * (G.A *ᵥ y) i + ε * (G.A *ᵥ y') i -
      ((1 - ε) ^ 2 * G.payoff₁ x y + (1 - ε) * ε * G.payoff₁ x y' +
        ε * (1 - ε) * G.payoff₁ x' y + ε ^ 2 * G.payoff₁ x' y') =
      (1 - ε) * ((G.A *ᵥ y) i - G.payoff₁ x y) +
      ε * ((G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y) +
      ε ^ 2 * (G.payoff₁ x y' + G.payoff₁ x' y - G.payoff₁ x y - G.payoff₁ x' y') := by ring
  rw [hdiff]
  nlinarith [sq_nonneg ε]

omit [Nonempty M] [Nonempty N] in
/-- Bilinear expansion of column payoff difference under a convex step `(1 - ε) x + ε x'`,
`(1 - ε) y + ε y'`. -/
theorem step_col_expansion {G : BimatrixGame M N} (hG : IsNormalized G)
    {x x' : M → ℝ} {y y' : N → ℝ} {ε : ℝ}
    (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hx' : IsMixedStrategy x') (hy' : IsMixedStrategy y') (j : N) :
    (mix (1 - ε) x x' ᵥ* G.B) j - G.payoff₂ (mix (1 - ε) x x') (mix (1 - ε) y y') ≤
      (1 - ε) * ((x ᵥ* G.B) j - G.payoff₂ x y) +
      ε * ((x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y) +
      2 * ε ^ 2 := by
  have h := step_row_expansion hG.swap hy hx hy' hx' (ε := ε) j
  simpa only [BimatrixGame.swap_A, mulVec_transpose, BimatrixGame.payoff₁_swap] using h

/-- **Repaired Descent Step Theorem** (`ρ`-active-set descent, repairing the exact-BR fixed-step
box in `main.tex:210–223`): if `(x', y', γ)` is feasible on the `ρ`-active constraint sets
`I = {i | R(e_i, y) - R(x, y) ≥ g(x, y) - ρ}` and `J = {j | C(x, e_j) - C(x, y) ≥ g(x, y) - ρ}`
with `γ - g(x, y) < -δ'`, and `0 < ε ≤ min (δ' / 4) (ρ / 5)` with `ρ ≤ 1 / 12`, then moving
by `ε` toward `(x', y')` strictly decreases maximum regret by at least `(1 / 2) * ε * δ'`. -/
theorem repaired_descent_step_decrease {G : BimatrixGame M N} (hG : IsNormalized G)
    {x x' : M → ℝ} {y y' : N → ℝ} {δ' ρ ε γ : ℝ}
    (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hδ' : 0 < δ') (hδ'1 : δ' ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 12)
    (hε0 : 0 < ε) (hε1 : ε ≤ δ' / 4) (hε2 : ε ≤ ρ / 5)
    (hP : PrimalFeasibleOn G x y
      {i | maxRegret G x y - ρ ≤ (G.A *ᵥ y) i - G.payoff₁ x y}
      {j | maxRegret G x y - ρ ≤ (x ᵥ* G.B) j - G.payoff₂ x y} x' y' γ)
    (hγ : γ - maxRegret G x y < -δ') :
    maxRegret G (mix (1 - ε) x x') (mix (1 - ε) y y') ≤
      maxRegret G x y - (1 / 2) * ε * δ' := by
  obtain ⟨hx', hy', hI, hJ⟩ := primalFeasibleOn_iff.1 hP
  have : ε ≤ 1 := by linarith
  have : 0 ≤ 1 - ε := by linarith
  have hg_nn : 0 ≤ maxRegret G x y := maxRegret_nonneg G hx hy
  rw [maxRegret_eq]
  refine max_le ?_ ?_
  · rw [rowRegret_eq, sub_le_iff_le_add, maxRowPayoff_le_iff]
    intro i
    rw [← sub_le_iff_le_add]
    have hexp := step_row_expansion hG hx hy hx' hy' (ε := ε) i
    by_cases hi : maxRegret G x y - ρ ≤ (G.A *ᵥ y) i - G.payoff₁ x y
    · have hri : (G.A *ᵥ y) i - G.payoff₁ x y ≤ maxRegret G x y := by
        have h1 : (G.A *ᵥ y) i - G.payoff₁ x y ≤ rowRegret G x y := by
          rw [rowRegret_eq]; linarith [mulVec_A_le_maxRowPayoff G y i]
        exact h1.trans (rowRegret_le_maxRegret G x y)
      have hci := hI i hi
      nlinarith
    · push Not at hi
      have hdir : (G.A *ᵥ y') i - G.payoff₁ x y' - G.payoff₁ x' y + G.payoff₁ x y ≤ 2 := by
        linarith [mulVec_A_le_one hG hy' i, payoff₁_le_one hG hx hy,
          payoff₁_nonneg hG hx hy', payoff₁_nonneg hG hx' hy]
      nlinarith
  · rw [colRegret_eq, sub_le_iff_le_add, maxColPayoff_le_iff]
    intro j
    rw [← sub_le_iff_le_add]
    have hexp := step_col_expansion hG hx hy hx' hy' (ε := ε) j
    by_cases hj : maxRegret G x y - ρ ≤ (x ᵥ* G.B) j - G.payoff₂ x y
    · have hcj : (x ᵥ* G.B) j - G.payoff₂ x y ≤ maxRegret G x y := by
        have h1 : (x ᵥ* G.B) j - G.payoff₂ x y ≤ colRegret G x y := by
          rw [colRegret_eq]; linarith [vecMul_B_le_maxColPayoff G x j]
        exact h1.trans (colRegret_le_maxRegret G x y)
      have hci := hJ j hj
      nlinarith
    · push Not at hj
      have hdir : (x' ᵥ* G.B) j - G.payoff₂ x' y - G.payoff₂ x y' + G.payoff₂ x y ≤ 2 := by
        linarith [vecMul_B_le_one hG hx' j, payoff₂_le_one hG hx hy,
          payoff₂_nonneg hG hx' hy, payoff₂_nonneg hG hx hy']
      nlinarith

/-- **Counterexample to the exact-best-response fixed-step Descent Phase box
(`main.tex:210–223`)**: On a normalized `3 × 3` game with equal regrets `g(x, y) = 1/2`,
`(x', y', γ) = (e₀, e₁, -1/2)` is optimal for exact `Primal(x, y)` (so `γ - g = -1 < -δ`
for `δ = 1/10`), yet the fixed step `ε = δ / (δ + 2) = 1/21` in Step 4 strictly *increases*
the maximum regret `g(x_new, y_new) > g(x, y)`. -/
theorem exact_descent_step_can_increase_regret :
    ∃ (G : BimatrixGame (Fin 3) (Fin 3)) (x y x' y' : Fin 3 → ℝ) (γ δ : ℝ),
      IsNormalized G ∧ 0 < δ ∧ δ < 1 / 3 ∧
      IsMixedStrategy x ∧ IsMixedStrategy y ∧
      rowRegret G x y = colRegret G x y ∧
      IsPrimalOptimal G x y x' y' γ ∧
      γ - maxRegret G x y < -δ ∧
      let ε := δ / (δ + 2)
      maxRegret G x y < maxRegret G (mix (1 - ε) x x') (mix (1 - ε) y y') := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 1, 0 => 499 / 1000
    | 1, 1 => 1
    | _, _ => 0
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match i.1, j.1 with
    | 2, 1 => 1 / 2
    | _, _ => 0
  let G : BimatrixGame (Fin 3) (Fin 3) := ⟨R, C⟩
  let x : Fin 3 → ℝ := Pi.single (2 : Fin 3) 1
  let y : Fin 3 → ℝ := Pi.single (0 : Fin 3) 1
  let x' : Fin 3 → ℝ := Pi.single (0 : Fin 3) 1
  let y' : Fin 3 → ℝ := Pi.single (1 : Fin 3) 1
  have hRy0 : (G.A *ᵥ y) 0 = 1 / 2 := by
    simp [G, R, y, mulVec, dotProduct, Fin.sum_univ_three]
  have hRy1 : (G.A *ᵥ y) 1 = 499 / 1000 := by
    simp [G, R, y, mulVec, dotProduct, Fin.sum_univ_three]
  have hRy2 : (G.A *ᵥ y) 2 = 0 := by
    simp [G, R, y, mulVec, dotProduct]
  have hCx0 : (x ᵥ* G.B) 0 = 0 := by
    simp [G, C, x, vecMul, dotProduct]
  have hCx1 : (x ᵥ* G.B) 1 = 1 / 2 := by
    simp [G, C, x, vecMul, dotProduct, Fin.sum_univ_three]
  have hCx2 : (x ᵥ* G.B) 2 = 0 := by
    simp [G, C, x, vecMul, dotProduct]
  have hmaxR : maxRowPayoff G y = 1 / 2 := by
    refine le_antisymm (maxRowPayoff_le_iff.2 fun i => ?_) ?_
    · fin_cases i
      · exact hRy0.le
      · rw [Fin.mk_one, hRy1]; norm_num
      · change (G.A *ᵥ y) 2 ≤ 1 / 2; rw [hRy2]; norm_num
    · have h0 := mulVec_A_le_maxRowPayoff G y 0; linarith
  have hmaxC : maxColPayoff G x = 1 / 2 := by
    refine le_antisymm (maxColPayoff_le_iff.2 fun j => ?_) ?_
    · fin_cases j
      · change (x ᵥ* G.B) 0 ≤ 1 / 2; rw [hCx0]; norm_num
      · exact hCx1.le
      · change (x ᵥ* G.B) 2 ≤ 1 / 2; rw [hCx2]; norm_num
    · have h1 := vecMul_B_le_maxColPayoff G x 1; linarith
  have hRxy : G.payoff₁ x y = 0 := by rw [payoff₁_single, hRy2]
  have hCxy : G.payoff₂ x y = 0 := by rw [payoff₂_single, hCx0]
  have hg : maxRegret G x y = 1 / 2 := by
    rw [maxRegret_eq, rowRegret_eq, colRegret_eq, hmaxR, hmaxC, hRxy, hCxy]; norm_num
  have hbrR : ∀ i : Fin 3, G.IsPureBestResponse₁ y i ↔ i = 0 := by
    intro i
    rw [isPureBestResponse₁_iff_eq_maxRowPayoff, hmaxR]
    fin_cases i
    · simp only [Fin.zero_eta, hRy0]
    · constructor
      · intro h; rw [Fin.mk_one, hRy1] at h; norm_num at h
      · intro h; simp at h
    · constructor
      · intro h; change (G.A *ᵥ y) 2 = 1 / 2 at h; rw [hRy2] at h; norm_num at h
      · intro h; simp at h
  have hbrC : ∀ j : Fin 3, G.IsPureBestResponse₂ x j ↔ j = 1 := by
    intro j
    rw [isPureBestResponse₂_iff_eq_maxColPayoff, hmaxC]
    fin_cases j
    · constructor
      · intro h; change (x ᵥ* G.B) 0 = 1 / 2 at h; rw [hCx0] at h; norm_num at h
      · intro h; simp at h
    · simp only [Fin.mk_one, hCx1]
    · constructor
      · intro h; change (x ᵥ* G.B) 2 = 1 / 2 at h; rw [hCx2] at h; norm_num at h
      · intro h; simp at h
  refine ⟨G, x, y, x', y', -1 / 2, 1 / 10, ?_, by norm_num, by norm_num,
    isMixedStrategy_single 2, isMixedStrategy_single 0, ?_, ?_, ?_, ?_⟩
  · refine isNormalized_iff.2 ⟨fun i j => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [G, R] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [G, C] ; norm_num
  · rw [rowRegret_eq, colRegret_eq, hmaxR, hmaxC, hRxy, hCxy]
  · refine isPrimalOptimal_iff.2 ⟨?_, ?_⟩
    · refine primalFeasible_iff.2 (primalFeasibleOn_iff.2 ⟨isMixedStrategy_single 0,
        isMixedStrategy_single 1, fun i hi => ?_, fun j hj => ?_⟩)
      · have hi0 : i = 0 := (hbrR i).1 hi
        subst hi0
        simp [G, R, x, y, x', y', BimatrixGame.payoff₁_eq_dotProduct, mulVec, dotProduct,
          Fin.sum_univ_three]
        norm_num
      · have hj1 : j = 1 := (hbrC j).1 hj
        subst hj1
        simp [G, C, x, y, x', y', BimatrixGame.payoff₂_eq_dotProduct, vecMul, dotProduct,
          Fin.sum_univ_three]
        norm_num
    · intro x'' y'' γ'' hP''
      obtain ⟨hx'', hy'', hI'', -⟩ := primalFeasibleOn_iff.1 (primalFeasible_iff.1 hP'')
      have h0 := hI'' 0 ((hbrR 0).2 rfl)
      have hval : (G.A *ᵥ y'') 0 - G.payoff₁ x y'' - G.payoff₁ x'' y + G.payoff₁ x y =
          (1 / 2) * y'' 0 - (1 / 2) * x'' 0 - (499 / 1000) * x'' 1 := by
        simp [G, R, x, y, BimatrixGame.payoff₁_eq_dotProduct, mulVec, dotProduct,
          Fin.sum_univ_three]
        ring
      rw [hval] at h0
      have : 0 ≤ x'' 0 := hx''.nonneg 0
      have hx1 : 0 ≤ x'' 1 := hx''.nonneg 1
      have hx2 : 0 ≤ x'' 2 := hx''.nonneg 2
      have hxsum : x'' 0 + x'' 1 + x'' 2 = 1 := by
        simpa [Fin.sum_univ_three] using hx''.sum_eq_one
      have hy0 : 0 ≤ y'' 0 := hy''.nonneg 0
      linarith
  · rw [hg]; norm_num
  · intro ε
    rw [hg]
    have hle : (G.A *ᵥ mix (1 - ε) y y') 1 -
        G.payoff₁ (mix (1 - ε) x x') (mix (1 - ε) y y') ≤
        maxRegret G (mix (1 - ε) x x') (mix (1 - ε) y y') := by
      refine le_trans ?_ (rowRegret_le_maxRegret G _ _)
      rw [rowRegret_eq]
      linarith [mulVec_A_le_maxRowPayoff G (mix (1 - ε) y y') 1]
    have hval : (G.A *ᵥ mix (1 - ε) y y') 1 -
        G.payoff₁ (mix (1 - ε) x x') (mix (1 - ε) y y') =
        (499 / 1000) * (1 - ε) + ε - ε * (1 - ε) * (1 / 2) := by
      simp [G, R, x, y, x', y', mix_apply, BimatrixGame.payoff₁_eq_dotProduct, mulVec, dotProduct,
        Fin.sum_univ_three]
      ring
    have hnum : (1 / 2 : ℝ) < (499 / 1000) * (1 - ε) + ε - ε * (1 - ε) * (1 / 2) := by
      dsimp only [ε]; norm_num
    exact lt_of_lt_of_le (hval.symm ▸ hnum) hle

end DescentAnalysis

end Papers.arxiv_2204_11525
