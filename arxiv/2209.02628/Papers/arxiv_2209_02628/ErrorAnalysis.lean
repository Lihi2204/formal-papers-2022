module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Error Analysis for Weak Collocation Regression (WCR): Steps 1 and 2

Formalization of Appendix A, Steps 1 and 2 (`Error Analysis`, `main.tex:1107–1261`) of Lu, Zeng,
Jiang, Zhu, and Hu (`arXiv:2209.02628`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.lmmErrorConst`, `abs_lmm_truncation_error_le`,
  `abs_lmm_truncation_error_le_nonvacuity`: Appendix A Step 1 $[0, T]$-local LMM temporal
  discretization error bound and unconditional non-vacuity witness.
- `Papers.arxiv_2209_02628.integrable_mul_schwartz_of_hasAlgebraicGrowth`,
  `densityExpectation_regularity_of_timeDeriv_hasAlgebraicGrowth`,
  `densityExpectation_regularity_of_timeDeriv_bdd`,
  `densityExpectation_regularity_of_timeDeriv_of_Icc`: Assumption 1(2)–(3) temporal derivative
  regularity bridges via parametric differentiation under the integral.
- `Papers.arxiv_2209_02628.schwartz_mul_algebraicGrowth_bdd`: uniform boundedness of
  algebraic-growth functions multiplied by a Schwartz test function and its partials.
- `Papers.arxiv_2209_02628.integral_sq_empiricalAvg_sub_expectation_le`,
  `integral_abs_empiricalAvg_sub_expectation_le`,
  `integral_abs_empiricalAvg_sub_expectation_le_of_bdd`,
  `integral_abs_monteCarlo_error_le`: Appendix A Step 2 Monte Carlo empirical error bounds
  with explicit integrability guarantees.
- `Papers.arxiv_2209_02628.integral_norm_residual_le`: combined stacked residual bound
  with explicit integrability.
- `Papers.arxiv_2209_02628.ols_error_eq_pseudoinv_mulVec_residual`: pointwise OLS error
  identity $\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star = \mathbf{A}^\dagger \mathbf{R}$.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory LinearMultistep
open scoped BigOperators NNReal ENNReal Matrix

/-! ### 0. Finite-Sum Helpers -/

private lemma integrable_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Appendix A, Step 1: LMM Temporal Discretization Error -/

/-- Explicit error constant $\sum_{j=0}^k \left(\frac{j^{\alpha+1}}{(\alpha+1)!}|\alpha_j| +
\frac{j^\alpha}{\alpha!}|\beta_j|\right)$ for an order-$\alpha$ linear multistep method. -/
noncomputable def lmmErrorConst {k : ℕ} (M : LinearMultistep k) (α : ℕ) : ℝ :=
  ∑ j : Fin (k + 1),
    ((((j : ℕ) : ℝ) ^ (α + 1) / ((α + 1).factorial : ℝ)) * |M.alpha j| +
      (((j : ℕ) : ℝ) ^ α / (α.factorial : ℝ)) * |M.beta j|)

lemma lmmErrorConst_def {k : ℕ} (M : LinearMultistep k) (α : ℕ) :
    lmmErrorConst M α =
      ∑ j : Fin (k + 1),
        ((((j : ℕ) : ℝ) ^ (α + 1) / ((α + 1).factorial : ℝ)) * |M.alpha j| +
          (((j : ℕ) : ℝ) ^ α / (α.factorial : ℝ)) * |M.beta j|) := by
  rfl

lemma lmmErrorConst_nonneg {k : ℕ} (M : LinearMultistep k) (α : ℕ) :
    0 ≤ lmmErrorConst M α := by
  rw [lmmErrorConst_def]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma norm_taylor_rem_le_real (g : ℝ → ℝ) (n : ℕ) (t x B : ℝ) (htx : t ≤ x)
    (hg_bound : ∀ s ∈ Set.Icc t x, ‖g s‖ ≤ B) :
    ‖∫ s in t..x, ((x - s) ^ n / (n.factorial : ℝ)) * g s‖ ≤
      B * (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hint : IntervalIntegrable (fun s ↦ ((x - s) ^ n / (n.factorial : ℝ)) * B)
      volume t x := Continuous.intervalIntegrable (by fun_prop) t x
  have hdom : ∀ s ∈ Set.Ioc t x,
      ‖((x - s) ^ n / (n.factorial : ℝ)) * g s‖ ≤
        ((x - s) ^ n / (n.factorial : ℝ)) * B := fun s hs ↦ by
    have hs0 : 0 ≤ x - s := sub_nonneg.mpr hs.2
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg_bound s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le htx
    (Filter.Eventually.of_forall hdom) hint
  have hint_pow : ∫ s in t..x, (x - s) ^ n / (n.factorial : ℝ) =
      (x - t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) x,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div,
      Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1; exact h1.trans_eq (by ring)

private lemma abs_multistepDefect_le_of_contDiffOn_Icc {k α : ℕ} (M : LinearMultistep k)
    (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    {y : ℝ → ℝ} {T t h M_bound : ℝ} (hT : 0 ≤ T) (hh : 0 < h)
    (ht : t ∈ Set.Icc 0 T) (htk : t + (k : ℝ) * h ∈ Set.Icc 0 T)
    (hy : ContDiffOn ℝ (α + 1 : ℕ) y (Set.Icc 0 T))
    (hy_diff : ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ y s)
    (hy_bound : ∀ s ∈ Set.Icc t (t + (k : ℝ) * h),
      ‖iteratedDerivWithin (α + 1) y (Set.Icc 0 T) s‖ ≤ M_bound) :
    |M.multistepDefect y (deriv y) t h| ≤ M_bound * h ^ (α + 1) * lmmErrorConst M α := by
  have hk0_case : k = 0 →
      |M.multistepDefect y (deriv y) t h| ≤ M_bound * h ^ (α + 1) * lmmErrorConst M α := by
    rintro rfl
    have hα0 : M.alpha 0 = 0 := by simpa [errorConstant_zero] using hcons 0 (Nat.zero_le α)
    have hβ0 : M.beta 0 = 0 := by
      have h1 := hcons 1 hα
      simp only [errorConstant_succ, Nat.zero_add] at h1
      simpa using h1
    simp [multistepDefect_apply, lmmErrorConst_def, hα0, hβ0]
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    have htk0 : t + (k : ℝ) * h = 0 := le_antisymm htk.2 htk.1
    have hkh : (k : ℝ) * h = 0 := by linarith
    exact hk0_case (by exact_mod_cast (mul_eq_zero.mp hkh).resolve_right hh.ne')
  rcases Nat.eq_zero_or_pos k with rfl | _hk_pos
  · exact hk0_case rfl
  have hUT : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : α ≠ 0)
  let y' : ℝ → ℝ := derivWithin y (Set.Icc 0 T)
  have hy'_eq : ∀ s ∈ Set.Icc 0 T, y' s = deriv y s := fun s hs ↦
    (hy_diff s hs).hasDerivAt.hasDerivWithinAt.derivWithin (hUT s hs)
  have hy'_cd : ContDiffOn ℝ (m + 1 : ℕ) y' (Set.Icc 0 T) := hy.derivWithin hUT (by norm_cast)
  have hy'_it : ∀ q, iteratedDerivWithin q y' (Set.Icc 0 T) =
      iteratedDerivWithin (q + 1) y (Set.Icc 0 T) := fun _ ↦ (iteratedDerivWithin_succ').symm
  let R (d : ℕ) (j : Fin (k + 1)) : ℝ := ∫ s in t..(t + (j : ℝ) * h),
    ((t + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ)) *
      iteratedDerivWithin (m + 2) y (Set.Icc 0 T) s
  have hexp_y (j : Fin (k + 1)) : y (t + (j : ℝ) * h) = (∑ q ∈ Finset.range (m + 2),
      (((j : ℝ) * h) ^ q / (q.factorial : ℝ)) *
        iteratedDerivWithin q y (Set.Icc 0 T) t) + R (m + 1) j := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · have hjr : (j : ℝ) = 0 := by exact_mod_cast hj0
      simp only [hjr, zero_mul, add_zero, R, intervalIntegral.integral_same]
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun q _ ↦ by simp, zero_add]
      simp
    · let b : ℝ := t + (j : ℝ) * h
      have htb : t < b := lt_add_of_pos_right t (mul_pos (Nat.cast_pos.mpr hj_pos) hh)
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
      have hsub_t : Set.Icc t b ⊆ Set.Icc t (t + (k : ℝ) * h) :=
        Set.Icc_subset_Icc_right (by linarith [mul_le_mul_of_nonneg_right hj_le hh.le])
      have hsub_T : Set.Icc t b ⊆ Set.Icc 0 T :=
        fun s hs ↦ ⟨ht.1.trans hs.1, (hsub_t hs).2.trans htk.2⟩
      have hUb : UniqueDiffOn ℝ (Set.Icc t b) := uniqueDiffOn_Icc htb
      have huIcc_eq : Set.uIcc t b = Set.Icc t b := Set.uIcc_of_le htb.le
      have hrem := taylor_integral_remainder (x₀ := t) (x := b) (n := m + 1)
        (by rw [huIcc_eq]; exact hy.mono hsub_T)
      have hsub_it : ∀ q ≤ m + 2, ∀ s ∈ Set.Icc t b,
          iteratedDerivWithin q y (Set.Icc t b) s = iteratedDerivWithin q y (Set.Icc 0 T) s :=
        fun q hq s hs ↦ by
          simp only [iteratedDerivWithin]
          exact congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ ℝ) ℝ ↦ f fun _ ↦ 1)
            (iteratedFDerivWithin_subset hsub_T hUb hUT (hy.of_le (by exact_mod_cast hq)) hs)
      have hpoly : taylorWithinEval y (m + 1) (Set.uIcc t b) t b =
          ∑ q ∈ Finset.range (m + 2),
            (((j : ℝ) * h) ^ q / (q.factorial : ℝ)) *
              iteratedDerivWithin q y (Set.Icc 0 T) t := by
        rw [taylor_within_apply, huIcc_eq]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hq_le : q ≤ m + 2 :=
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ _)
        rw [hsub_it q hq_le t (Set.left_mem_Icc.mpr htb.le), smul_eq_mul, div_eq_inv_mul]
        simp only [b, add_sub_cancel_left]
      have hint_eq : (∫ s in t..b, ((b - s) ^ (m + 1) / ((m + 1).factorial : ℝ)) •
            iteratedDerivWithin (m + 2) y (Set.uIcc t b) s) = R (m + 1) j := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [huIcc_eq] at hs ⊢
        rw [hsub_it (m + 2) le_rfl s hs, smul_eq_mul]
      rw [hpoly, hint_eq] at hrem
      exact eq_add_of_sub_eq' hrem
  have hexp_y' (j : Fin (k + 1)) : deriv y (t + (j : ℝ) * h) = (∑ r ∈ Finset.range (m + 1),
      (((j : ℝ) * h) ^ r / (r.factorial : ℝ)) *
        iteratedDerivWithin (r + 1) y (Set.Icc 0 T) t) + R m j := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hj_pos
    · have hjr : (j : ℝ) = 0 := by exact_mod_cast hj0
      simp only [hjr, zero_mul, add_zero, R, intervalIntegral.integral_same]
      rw [Finset.sum_range_succ', Finset.sum_eq_zero fun r _ ↦ by simp, zero_add]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add,
        iteratedDerivWithin_one]
      exact (hy'_eq t ht).symm
    · let b : ℝ := t + (j : ℝ) * h
      have htb : t < b := lt_add_of_pos_right t (mul_pos (Nat.cast_pos.mpr hj_pos) hh)
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
      have hsub_t : Set.Icc t b ⊆ Set.Icc t (t + (k : ℝ) * h) :=
        Set.Icc_subset_Icc_right (by linarith [mul_le_mul_of_nonneg_right hj_le hh.le])
      have hsub_T : Set.Icc t b ⊆ Set.Icc 0 T :=
        fun s hs ↦ ⟨ht.1.trans hs.1, (hsub_t hs).2.trans htk.2⟩
      have hb_mem : b ∈ Set.Icc 0 T := hsub_T (Set.right_mem_Icc.mpr htb.le)
      have hUb : UniqueDiffOn ℝ (Set.Icc t b) := uniqueDiffOn_Icc htb
      have huIcc_eq : Set.uIcc t b = Set.Icc t b := Set.uIcc_of_le htb.le
      have hrem := taylor_integral_remainder (x₀ := t) (x := b) (n := m)
        (by rw [huIcc_eq]; exact hy'_cd.mono hsub_T)
      have hsub_it : ∀ q ≤ m + 1, ∀ s ∈ Set.Icc t b,
          iteratedDerivWithin q y' (Set.Icc t b) s =
            iteratedDerivWithin (q + 1) y (Set.Icc 0 T) s := fun q hq s hs ↦ by
        rw [← hy'_it q]
        simp only [iteratedDerivWithin]
        exact congrArg (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin q ↦ ℝ) ℝ ↦ f fun _ ↦ 1)
          (iteratedFDerivWithin_subset hsub_T hUb hUT (hy'_cd.of_le (by exact_mod_cast hq)) hs)
      have hpoly : taylorWithinEval y' m (Set.uIcc t b) t b =
          ∑ r ∈ Finset.range (m + 1),
            (((j : ℝ) * h) ^ r / (r.factorial : ℝ)) *
              iteratedDerivWithin (r + 1) y (Set.Icc 0 T) t := by
        rw [taylor_within_apply, huIcc_eq]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ m + 1 :=
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (Nat.le_succ _)
        rw [hsub_it r hr_le t (Set.left_mem_Icc.mpr htb.le), smul_eq_mul, div_eq_inv_mul]
        simp only [b, add_sub_cancel_left]
      have hint_eq : (∫ s in t..b, ((b - s) ^ m / (m.factorial : ℝ)) •
            iteratedDerivWithin (m + 1) y' (Set.uIcc t b) s) = R m j := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [huIcc_eq] at hs ⊢
        rw [hsub_it (m + 1) le_rfl s hs, smul_eq_mul]
      rw [hpoly, hint_eq] at hrem
      rw [← hy'_eq b hb_mem]
      exact eq_add_of_sub_eq' hrem
  have hdefect_eq : M.multistepDefect y (deriv y) t h =
      ∑ j : Fin (k + 1), (M.alpha j * R (m + 1) j - (h * M.beta j) * R m j) := by
    simp only [multistepDefect_apply, smul_eq_mul]
    rw [show ∑ j : Fin (k + 1), (M.alpha j * y (t + (j : ℝ) * h) -
          (h * M.beta j) * deriv y (t + (j : ℝ) * h)) =
        (∑ j, M.alpha j * ∑ q ∈ Finset.range (m + 2),
          (((j : ℝ) * h) ^ q / (q.factorial : ℝ)) *
            iteratedDerivWithin q y (Set.Icc 0 T) t) -
        (∑ j, (h * M.beta j) * ∑ r ∈ Finset.range (m + 1),
          (((j : ℝ) * h) ^ r / (r.factorial : ℝ)) *
            iteratedDerivWithin (r + 1) y (Set.Icc 0 T) t) +
        ∑ j, (M.alpha j * R (m + 1) j - (h * M.beta j) * R m j) by
      simp only [hexp_y, hexp_y', mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hS1 : (∑ j : Fin (k + 1), M.alpha j * ∑ q ∈ Finset.range (m + 2),
          (((j : ℝ) * h) ^ q / (q.factorial : ℝ)) *
            iteratedDerivWithin q y (Set.Icc 0 T) t) =
        M.errorConstant 0 * y t + ∑ r ∈ Finset.range (m + 1),
          (∑ j, M.alpha j * (((j : ℝ) ^ (r + 1) / ((r + 1).factorial : ℝ)) * h ^ (r + 1))) *
            iteratedDerivWithin (r + 1) y (Set.Icc 0 T) t := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_range_succ', add_comm]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, iteratedDerivWithin_zero,
        ← Finset.sum_mul, errorConstant_zero]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun r _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    have hS2 : (∑ j : Fin (k + 1), (h * M.beta j) * ∑ r ∈ Finset.range (m + 1),
          (((j : ℝ) * h) ^ r / (r.factorial : ℝ)) *
            iteratedDerivWithin (r + 1) y (Set.Icc 0 T) t) =
        ∑ r ∈ Finset.range (m + 1),
          (∑ j, M.beta j * (((j : ℝ) ^ r / (r.factorial : ℝ)) * h ^ (r + 1))) *
            iteratedDerivWithin (r + 1) y (Set.Icc 0 T) t := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
    rw [hS1, hS2, hcons 0 (Nat.zero_le _), zero_mul, zero_add, ← Finset.sum_sub_distrib,
      Finset.sum_eq_zero fun r hr ↦ by
        rw [← sub_mul, show (∑ j : Fin (k + 1), M.alpha j * (((j : ℝ) ^ (r + 1) /
              ((r + 1).factorial : ℝ)) * h ^ (r + 1))) - ∑ j, M.beta j *
              (((j : ℝ) ^ r / (r.factorial : ℝ)) * h ^ (r + 1)) =
            h ^ (r + 1) * M.errorConstant (r + 1) by
          rw [errorConstant_succ, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          hcons (r + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hr)), mul_zero, zero_mul],
      zero_add]
  rw [hdefect_eq, lmmErrorConst_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
  have htj : t ≤ t + (j : ℝ) * h := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have hsub : Set.Icc t (t + (j : ℝ) * h) ⊆ Set.Icc t (t + (k : ℝ) * h) :=
    Set.Icc_subset_Icc_right (by linarith [mul_le_mul_of_nonneg_right hj_le hh.le])
  have hR_le (d : ℕ) :
      |R d j| ≤ M_bound * ((j : ℝ) * h) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    simpa [R, add_sub_cancel_left, Real.norm_eq_abs] using
      norm_taylor_rem_le_real (iteratedDerivWithin (m + 2) y (Set.Icc 0 T)) d
        t (t + (j : ℝ) * h) M_bound htj fun s hs ↦ hy_bound s (hsub hs)
  calc
    |M.alpha j * R (m + 1) j - (h * M.beta j) * R m j|
      ≤ |M.alpha j| * |R (m + 1) j| + (h * |M.beta j|) * |R m j| :=
        (abs_sub _ _).trans_eq <| by rw [abs_mul, abs_mul, abs_mul, abs_of_pos hh]
    _ ≤ |M.alpha j| * (M_bound * ((j : ℝ) * h) ^ (m + 2) / ((m + 2).factorial : ℝ)) +
          (h * |M.beta j|) * (M_bound * ((j : ℝ) * h) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hR_le (m + 1)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hR_le m) (by positivity))
    _ = M_bound * h ^ (m + 2) *
          ((((j : ℕ) : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) * |M.alpha j| +
            (((j : ℕ) : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * |M.beta j|) := by
        rw [mul_pow, mul_pow, pow_succ h (m + 1)]; ring

/-- Appendix A, Step 1 (`main.tex:1171–1196`): for an order-$\alpha$ ($\alpha \ge 1$) consistent
linear multistep method and a weak solution $\rho$ on $[0, T]$ with $C^{\alpha+1}$ test
expectation $y(t) = \int \rho(\mathbf{x}, t) \psi(\mathbf{x})\,d\mathbf{x}$ differentiable on
$[0, T]$ and satisfying $\|y^{(\alpha+1)}(s)\| \le M_{\mathrm{bound}}$ on
$[t, t + k\Delta t] \subseteq [0, T]$, the temporal truncation error satisfies
$|\mathcal{R}(\rho(\cdot, t), \psi) - \mathcal{R}_{\Delta t}(\rho(\cdot, t), \psi)| \le
M_{\mathrm{bound}} \, C_{\mathrm{LMM}}(M, \alpha) \, \Delta t^\alpha$. -/
theorem abs_lmm_truncation_error_le {d k : ℕ} (M : LinearMultistep k) {α : ℕ}
    (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    (μ : (Fin d → ℝ) → ℝ → Fin d → ℝ) (D : (Fin d → ℝ) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (ρ : (Fin d → ℝ) → ℝ → ℝ) (ψ : (Fin d → ℝ) → ℝ)
    {T t Δt M_bound : ℝ} (hT : 0 ≤ T) (hΔt : 0 < Δt)
    (ht : t ∈ Set.Icc 0 T) (htk : t + (k : ℝ) * Δt ∈ Set.Icc 0 T)
    (hweak : ∀ s ∈ Set.Icc 0 T, weakResidual μ D ρ ψ s = 0)
    (hy : ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation ρ ψ) (Set.Icc 0 T))
    (hy_diff : ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ (densityExpectation ρ ψ) s)
    (hy_bound : ∀ s ∈ Set.Icc t (t + (k : ℝ) * Δt),
      ‖iteratedDerivWithin (α + 1) (densityExpectation ρ ψ) (Set.Icc 0 T) s‖ ≤ M_bound) :
    |weakResidual μ D ρ ψ t - discreteWeakResidual M μ D ρ ψ t Δt| ≤
      M_bound * lmmErrorConst M α * Δt ^ α := by
  have hgen_grid : ∀ j : Fin (k + 1),
      (∫ x : Fin d → ℝ, ρ x (t + (j : ℕ) * Δt) *
        generatorAction μ D ψ x (t + (j : ℕ) * Δt)) =
      deriv (densityExpectation ρ ψ) (t + (j : ℕ) * Δt) := fun j ↦ by
    have hj_le : ((j : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
    have hs_mem : t + ((j : ℕ) : ℝ) * Δt ∈ Set.Icc 0 T :=
      ⟨ht.1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔt.le)),
        (by linarith [mul_le_mul_of_nonneg_right hj_le hΔt.le] :
          t + ((j : ℕ) : ℝ) * Δt ≤ t + (k : ℝ) * Δt).trans htk.2⟩
    have hs := hweak _ hs_mem
    rw [weakResidual_apply] at hs
    linarith
  have hdisc : discreteWeakResidual M μ D ρ ψ t Δt =
      (1 / Δt) * M.multistepDefect (densityExpectation ρ ψ)
        (deriv (densityExpectation ρ ψ)) t Δt := by
    rw [discreteWeakResidual_apply]
    have hrhs : lmmRightOp M (fun s ↦ ∫ x : Fin d → ℝ, ρ x s * generatorAction μ D ψ x s) t Δt =
        lmmRightOp M (deriv (densityExpectation ρ ψ)) t Δt := by
      simp only [lmmRightOp_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hgen_grid j]
    rw [hrhs]
    exact lmmLeftOp_sub_lmmRightOp_eq_div_multistepDefect M _ _ t hΔt.ne'
  rw [hweak t ht, zero_sub, abs_neg, hdisc, abs_mul, abs_of_pos (one_div_pos.mpr hΔt)]
  have hdef :=
    abs_multistepDefect_le_of_contDiffOn_Icc M hα hcons hT hΔt ht htk hy hy_diff hy_bound
  calc
    (1 / Δt) * |M.multistepDefect (densityExpectation ρ ψ)
        (deriv (densityExpectation ρ ψ)) t Δt|
      ≤ (1 / Δt) * (M_bound * Δt ^ (α + 1) * lmmErrorConst M α) :=
        mul_le_mul_of_nonneg_left hdef (one_div_nonneg.mpr hΔt.le)
    _ = M_bound * lmmErrorConst M α * Δt ^ α := by rw [pow_succ]; field_simp [hΔt.ne']

/-! ### 1B. Assumption 1(2) Temporal Derivative Regularity Bridge and Non-Vacuity -/

private lemma exists_integrable_bound_of_hasAlgebraicGrowth_mul_schwartz {d : ℕ}
    (ψ : SchwartzMap (Fin d → ℝ) ℝ) {H : (Fin d → ℝ) → ℝ} (hH : HasAlgebraicGrowth H) :
    ∃ bound : (Fin d → ℝ) → ℝ, (∀ x, 0 ≤ bound x) ∧ Integrable bound volume ∧
      ∀ x : Fin d → ℝ, |H x| * |ψ x| ≤ bound x := by
  obtain ⟨C, hC, m, hHb⟩ := hasAlgebraicGrowth_iff.mp hH
  refine ⟨fun x ↦ C * (2 : ℝ) ^ m * (‖ψ x‖ + ‖x‖ ^ m * ‖ψ x‖),
    fun x ↦ by positivity, ?_, fun x ↦ ?_⟩
  · exact ((ψ.integrable : Integrable (ψ : (Fin d → ℝ) → ℝ) volume).norm.add
      (ψ.integrable_pow_mul volume m : Integrable (fun x ↦ ‖x‖ ^ m * ‖ψ x‖) volume)).const_mul _
  · have hle : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
      linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
    have hpow : (1 + ‖x‖) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
      have hm : (max 1 ‖x‖) ^ m ≤ 1 + ‖x‖ ^ m := by
        rcases le_total 1 ‖x‖ with h1 | hx1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left hx1, one_pow]; linarith [pow_nonneg (norm_nonneg x) m]
      calc (1 + ‖x‖) ^ m ≤ (2 * max 1 ‖x‖) ^ m := pow_le_pow_left₀ (by positivity) hle m
        _ = (2 : ℝ) ^ m * (max 1 ‖x‖) ^ m := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := mul_le_mul_of_nonneg_left hm (by positivity)
    rw [← Real.norm_eq_abs (ψ x)]
    calc |H x| * ‖ψ x‖
        ≤ (C * (1 + ‖x‖) ^ m) * ‖ψ x‖ := mul_le_mul_of_nonneg_right (hHb x) (norm_nonneg _)
      _ ≤ (C * ((2 : ℝ) ^ m * (1 + ‖x‖ ^ m))) * ‖ψ x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (norm_nonneg _)
      _ = C * (2 : ℝ) ^ m * (‖ψ x‖ + ‖x‖ ^ m * ‖ψ x‖) := by ring

/-- Every `AEStronglyMeasurable` function with algebraic growth is integrable against any
Schwartz test function on $\mathbb{R}^d$. -/
theorem integrable_mul_schwartz_of_hasAlgebraicGrowth {d : ℕ}
    (ψ : SchwartzMap (Fin d → ℝ) ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg : HasAlgebraicGrowth g) :
    Integrable (fun x : Fin d → ℝ ↦ g x * ψ x) volume := by
  obtain ⟨bound, _, hbound_int, hbound_le⟩ :=
    exists_integrable_bound_of_hasAlgebraicGrowth_mul_schwartz ψ hg
  exact hbound_int.mono' (hg_meas.mul ψ.continuous.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact hbound_le x)

private lemma densityExpectation_regularity_core {d : ℕ}
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : SchwartzMap (Fin d → ℝ) ℝ) (α : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {U : Set ℝ} (hU : IsOpen U) (hTU : Set.Icc 0 T ⊆ U)
    {bound : (Fin d → ℝ) → ℝ} (hbound_nn : ∀ x, 0 ≤ bound x)
    (hbound_int : Integrable bound volume)
    (hp_meas : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_cd : ∀ x : Fin d → ℝ, ContDiffOn ℝ (α + 1 : ℕ) (p x) U)
    (hp0_int : ∀ t ∈ U, Integrable (fun x ↦ p x t * ψ x) volume)
    (hp_dom : ∀ j, 1 ≤ j → j ≤ α + 1 → ∀ x : Fin d → ℝ, ∀ t ∈ U,
      |iteratedDeriv j (p x) t * ψ x| ≤ bound x) :
    ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p ψ) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (densityExpectation p ψ) t) ∧
    (∀ j ≤ α + 1, ∀ t ∈ U,
      iteratedDeriv j (densityExpectation p ψ) t =
        ∫ x : Fin d → ℝ, iteratedDeriv j (p x) t * ψ x) ∧
    (∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p ψ) (Set.Icc 0 T) t‖ ≤
        ∫ x : Fin d → ℝ, bound x) := by
  have hdiff_p : ∀ j ≤ α, ∀ x : Fin d → ℝ, ∀ t ∈ U,
      DifferentiableAt ℝ (iteratedDeriv j (p x)) t := fun j hj x t ht ↦ by
    have hd_within : DifferentiableWithinAt ℝ (iteratedDerivWithin j (p x) U) U t :=
      (hp_cd x).differentiableOn_iteratedDerivWithin
        (by exact_mod_cast (by omega : j < α + 1)) hU.uniqueDiffOn t ht
    have hd_at : DifferentiableAt ℝ (iteratedDerivWithin j (p x) U) t :=
      hd_within.differentiableAt (hU.mem_nhds ht)
    exact hd_at.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) fun s hs ↦
        (iteratedDerivWithin_of_isOpen hU hs).symm)
  have hmeas_j : ∀ j ≤ α + 1, ∀ t ∈ U,
      AEStronglyMeasurable (fun x ↦ iteratedDeriv j (p x) t) volume := by
    intro j
    induction j with
    | zero => intro _ t ht; simpa only [iteratedDeriv_zero] using hp_meas t ht
    | succ j ih =>
      intro hj t ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ht
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
      let δ : ℕ → ℝ := fun k ↦ ((k + N₀ + 1 : ℕ) : ℝ)⁻¹
      have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
      have hδ_lt : ∀ k : ℕ, δ k < ε := fun k ↦ by
        refine lt_of_le_of_lt ?_ hN₀
        rw [one_div]; exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : N₀ + 1 ≤
          k + N₀ + 1))
      have ht_mem : ∀ k : ℕ, t + δ k ∈ U := fun k ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (hδ_pos k)]
        exact hδ_lt k)
      have ht_lim : Filter.Tendsto (fun k : ℕ ↦ t + δ k) Filter.atTop (nhdsWithin t {t}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k ↦ ?_⟩
        · have h0 : Filter.Tendsto δ Filter.atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
              (Filter.tendsto_add_atTop_nat (N₀ + 1)))
          simpa using tendsto_const_nhds.add h0
        · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [hδ_pos k]
      let approx : ℕ → (Fin d → ℝ) → ℝ := fun k x ↦
        slope (iteratedDeriv j (p x)) t (t + δ k)
      have happrox_meas : ∀ k : ℕ, AEStronglyMeasurable (approx k) volume := fun k ↦ by
        have h1 := ih (by omega) (t + δ k) (ht_mem k)
        have h2 := ih (by omega) t ht
        have hsub : AEStronglyMeasurable
            (fun x ↦ iteratedDeriv j (p x) (t + δ k) - iteratedDeriv j (p x) t) volume :=
          h1.sub h2
        simpa only [approx, slope_def_field, add_sub_cancel_left, div_eq_inv_mul] using
          hsub.const_mul (δ k)⁻¹
      have happrox_lim : ∀ x : Fin d → ℝ,
          Filter.Tendsto (fun k ↦ approx k x) Filter.atTop
            (nhds (iteratedDeriv (j + 1) (p x) t)) := fun x ↦ by
        have hdiff : DifferentiableAt ℝ (iteratedDeriv j (p x)) t :=
          hdiff_p j (by omega) x t ht
        rw [iteratedDeriv_succ]
        exact (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp ht_lim
      exact aestronglyMeasurable_of_tendsto_ae Filter.atTop happrox_meas
        (Filter.Eventually.of_forall happrox_lim)
  let G : ℕ → ℝ → ℝ := fun j t ↦ ∫ x : Fin d → ℝ, iteratedDeriv j (p x) t * ψ x
  have hG_hasDeriv : ∀ j ≤ α, ∀ t₀ ∈ U, HasDerivAt (G j) (G (j + 1) t₀) t₀ := by
    intro j hj t₀ ht₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
    have hball_mem : Metric.ball t₀ ε ∈ nhds t₀ := Metric.ball_mem_nhds t₀ hε
    have hF_meas : ∀ᶠ t in nhds t₀,
        AEStronglyMeasurable (fun x ↦ iteratedDeriv j (p x) t * ψ x) volume := by
      filter_upwards [hball_mem] with t ht
      exact (hmeas_j j (by omega) t (hball ht)).mul ψ.continuous.aestronglyMeasurable
    have hF_int : Integrable (fun x ↦ iteratedDeriv j (p x) t₀ * ψ x) volume := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · simpa only [iteratedDeriv_zero] using hp0_int t₀ ht₀
      · exact hbound_int.mono'
          ((hmeas_j j (by omega) t₀ ht₀).mul ψ.continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact hp_dom j hj_pos (by omega) x t₀ ht₀)
    have hF'_meas : AEStronglyMeasurable (fun x ↦ iteratedDeriv (j + 1) (p x) t₀ * ψ x) volume :=
      (hmeas_j (j + 1) (by omega) t₀ ht₀).mul ψ.continuous.aestronglyMeasurable
    have h_lip : ∀ᵐ x ∂volume, LipschitzOnWith (Real.nnabs (bound x))
        (fun t ↦ iteratedDeriv j (p x) t * ψ x) (Metric.ball t₀ ε) := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      refine (convex_ball t₀ ε).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun t ↦ iteratedDeriv (j + 1) (p x) t * ψ x)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have hd : HasDerivAt (iteratedDeriv j (p x)) (iteratedDeriv (j + 1) (p x) t) t := by
          rw [iteratedDeriv_succ]
          exact (hdiff_p j hj x t (hball ht)).hasDerivAt
        exact (hd.mul_const (ψ x)).hasDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, Real.norm_eq_abs]
        exact (hp_dom (j + 1) (Nat.succ_pos j) (by omega) x t (hball ht)).trans
          (le_abs_self _)
    have h_diff : ∀ᵐ x ∂volume,
        HasDerivAt (fun t ↦ iteratedDeriv j (p x) t * ψ x)
          (iteratedDeriv (j + 1) (p x) t₀ * ψ x) t₀ :=
      Filter.Eventually.of_forall fun x ↦ by
        have hd : HasDerivAt (iteratedDeriv j (p x)) (iteratedDeriv (j + 1) (p x) t₀) t₀ := by
          rw [iteratedDeriv_succ]
          exact (hdiff_p j hj x t₀ ht₀).hasDerivAt
        exact hd.mul_const (ψ x)
    exact (hasDerivAt_integral_of_dominated_loc_of_lip hball_mem hF_meas hF_int hF'_meas
      h_lip hbound_int h_diff).2
  have hG_eq : ∀ j ≤ α + 1, ∀ t ∈ U,
      iteratedDeriv j (densityExpectation p ψ) t = G j t := by
    intro j
    induction j with
    | zero => intro _ t _; simp [G, densityExpectation_apply]
    | succ j ih =>
      intro hj t ht
      have hev : iteratedDeriv j (densityExpectation p ψ) =ᶠ[nhds t] G j := by
        filter_upwards [hU.mem_nhds ht] with s hs; exact ih (by omega) s hs
      have hd : HasDerivAt (iteratedDeriv j (densityExpectation p ψ)) (G (j + 1) t) t :=
        (hG_hasDeriv j (by omega) t ht).congr_of_eventuallyEq hev
      rw [iteratedDeriv_succ, hd.deriv]
  have hdiff_j : ∀ j ≤ α, ∀ t ∈ U,
      DifferentiableAt ℝ (iteratedDeriv j (densityExpectation p ψ)) t := fun j hj t ht ↦ by
    have hev : iteratedDeriv j (densityExpectation p ψ) =ᶠ[nhds t] G j := by
      filter_upwards [hU.mem_nhds ht] with s hs; exact hG_eq j (by omega) s hs
    exact ((hG_hasDeriv j hj t ht).congr_of_eventuallyEq hev).differentiableAt
  have hG_cont : ContinuousOn (G (α + 1)) U := by
    refine continuousOn_of_dominated (bound := bound)
      (fun t ht ↦ (hmeas_j (α + 1) le_rfl t ht).mul ψ.continuous.aestronglyMeasurable)
      (fun t ht ↦ Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hp_dom (α + 1) (Nat.succ_pos α) le_rfl x t ht)
      hbound_int (Filter.Eventually.of_forall fun x ↦ ?_)
    have hcont_x : ContinuousOn (iteratedDeriv (α + 1) (p x)) U := by
      have h1 := (hp_cd x).continuousOn_iteratedDerivWithin le_rfl hU.uniqueDiffOn
      exact h1.congr fun t ht ↦ (iteratedDerivWithin_of_isOpen hU ht).symm
    exact hcont_x.mul continuousOn_const
  have hcd_U : ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p ψ) U := by
    refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hj_nat : j ≤ α + 1 := by exact_mod_cast hj
      have heq : Set.EqOn (iteratedDerivWithin j (densityExpectation p ψ) U)
          (iteratedDeriv j (densityExpectation p ψ)) U := fun t ht ↦
        iteratedDerivWithin_of_isOpen hU ht
      rw [continuousOn_congr heq]
      rcases eq_or_lt_of_le hj_nat with rfl | hj_lt
      · exact hG_cont.congr fun t ht ↦ hG_eq (α + 1) le_rfl t ht
      · exact fun t ht ↦ (hdiff_j j (by omega) t ht).continuousAt.continuousWithinAt
    · have hj_lt : j < α + 1 := by exact_mod_cast hj
      intro t ht
      have hd : DifferentiableWithinAt ℝ (iteratedDeriv j (densityExpectation p ψ)) U t :=
        (hdiff_j j (by omega) t ht).differentiableWithinAt
      exact hd.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
          iteratedDerivWithin_of_isOpen hU hs)
        (iteratedDerivWithin_of_isOpen hU ht)
  refine ⟨hcd_U.mono hTU, fun t ht ↦ ?_, hG_eq, fun t ht ↦ ?_⟩
  · simpa only [iteratedDeriv_zero] using hdiff_j 0 (Nat.zero_le α) t (hTU ht)
  · rcases eq_or_lt_of_le hT with rfl | hT_pos
    · have ht0 : t = 0 := by simpa using ht
      subst ht0
      have hsub : Set.Icc (0 : ℝ) 0 = {0} := Set.Icc_self 0
      have hnacc : ¬ AccPt (0 : ℝ) (Filter.principal {0}) := by
        rw [accPt_iff_frequently, Filter.frequently_iff]
        intro h; obtain ⟨y, -, hy_ne, hy_mem⟩ := h Filter.univ_mem
        exact hy_ne (Set.mem_singleton_iff.mp hy_mem)
      rw [hsub, iteratedDerivWithin_succ, derivWithin_zero_of_not_accPt hnacc, norm_zero]
      exact integral_nonneg hbound_nn
    · have hUT : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT_pos
      have hit_eq : iteratedDerivWithin (α + 1) (densityExpectation p ψ) (Set.Icc 0 T) t =
          G (α + 1) t := by
        have h1 : iteratedDerivWithin (α + 1) (densityExpectation p ψ) (Set.Icc 0 T) t =
            iteratedDerivWithin (α + 1) (densityExpectation p ψ) U t := by
          simp only [iteratedDerivWithin]
          exact congrArg
            (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin (α + 1) ↦ ℝ) ℝ ↦ f fun _ ↦ 1)
            (iteratedFDerivWithin_subset hTU hUT hU.uniqueDiffOn hcd_U ht)
        rw [h1, iteratedDerivWithin_of_isOpen hU (hTU ht), hG_eq (α + 1) le_rfl t (hTU ht)]
      rw [hit_eq]
      have hint_g : Integrable (fun x : Fin d → ℝ ↦ iteratedDeriv (α + 1) (p x) t * ψ x) volume :=
        hbound_int.mono' ((hmeas_j (α + 1) le_rfl t (hTU ht)).mul
          ψ.continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs]; exact hp_dom (α + 1) (Nat.succ_pos α) le_rfl x t (hTU ht))
      calc
        ‖G (α + 1) t‖
          ≤ ∫ x : Fin d → ℝ, ‖iteratedDeriv (α + 1) (p x) t * ψ x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : Fin d → ℝ, bound x :=
            integral_mono hint_g.norm hbound_int fun x ↦ by
              rw [Real.norm_eq_abs]
              exact hp_dom (α + 1) (Nat.succ_pos α) le_rfl x t (hTU ht)

/-- Assumption 1(2)–(3) temporal derivative regularity bridge (`main.tex:1129–1132`):
if $t \mapsto p(\mathbf{x}, t)$ is $C^{\alpha+1}$ on an open neighborhood $U \supseteq [0, T]$
for every $\mathbf{x} \in \mathbb{R}^d$ and all time derivatives of order $j \le \alpha + 1$
are dominated uniformly in $t \in U$ by a single function $H(\mathbf{x})$ of algebraic growth,
then $t \mapsto \int_{\mathbb{R}^d} p(\mathbf{x}, t)\psi(\mathbf{x})\,d\mathbf{x}$ is
$C^{\alpha+1}$ on $[0, T]$, differentiable at every $t \in [0, T]$, satisfies
$\frac{d^j}{dt^j}\int p\,\psi = \int (\partial_t^j p)\,\psi$ on $U$, and has bounded
$(\alpha + 1)$-th derivative on $[0, T]$. -/
theorem densityExpectation_regularity_of_timeDeriv_hasAlgebraicGrowth {d : ℕ}
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : SchwartzMap (Fin d → ℝ) ℝ) (α : ℕ)
    {T : ℝ} (hT : 0 ≤ T) {U : Set ℝ} (hU : IsOpen U) (hTU : Set.Icc 0 T ⊆ U)
    (H : (Fin d → ℝ) → ℝ) (hH : HasAlgebraicGrowth H)
    (hp_meas : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_cd : ∀ x : Fin d → ℝ, ContDiffOn ℝ (α + 1 : ℕ) (p x) U)
    (hp_dom : ∀ j ≤ α + 1, ∀ x : Fin d → ℝ, ∀ t ∈ U, |iteratedDeriv j (p x) t| ≤ H x) :
    ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p ψ) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (densityExpectation p ψ) t) ∧
    (∀ j ≤ α + 1, ∀ t ∈ U,
      iteratedDeriv j (densityExpectation p ψ) t =
        ∫ x : Fin d → ℝ, iteratedDeriv j (p x) t * ψ x) ∧
    (∃ M_bound ≥ 0, ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p ψ) (Set.Icc 0 T) t‖ ≤ M_bound) := by
  obtain ⟨bound, hbound_nn, hbound_int, hbound_le⟩ :=
    exists_integrable_bound_of_hasAlgebraicGrowth_mul_schwartz ψ hH
  have hp0_int : ∀ t ∈ U, Integrable (fun x ↦ p x t * ψ x) volume := fun t ht ↦
    hbound_int.mono' ((hp_meas t ht).mul ψ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right
          ((hp_dom 0 (Nat.zero_le _) x t ht).trans (le_abs_self _)) (abs_nonneg _)).trans
          (hbound_le x))
  obtain ⟨hcd, hdiff, heq, hbd⟩ := densityExpectation_regularity_core p ψ α hT hU hTU
    hbound_nn hbound_int hp_meas hp_cd hp0_int fun j _ hj x t ht ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right
        ((hp_dom j hj x t ht).trans (le_abs_self _)) (abs_nonneg _)).trans (hbound_le x)
  exact ⟨hcd, hdiff, heq, ∫ x : Fin d → ℝ, bound x, integral_nonneg hbound_nn, hbd⟩

/-- Uniform-in-$x$ specialization of `densityExpectation_regularity_of_timeDeriv_hasAlgebraicGrowth`
matching Assumption 1(2)–(3) (`main.tex:1129–1132`): if $|\partial_t^j p(\mathbf{x}, t)| \le K$
uniformly on $U \supseteq [0, T]$ for all $j \le \alpha + 1$, then
$\|(\text{densityExpectation } p\ \psi)^{(\alpha+1)}(t)\| \le K \int_{\mathbb{R}^d}
|\psi(\mathbf{x})|\,d\mathbf{x}$
on $[0, T]$. -/
theorem densityExpectation_regularity_of_timeDeriv_bdd {d : ℕ}
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : SchwartzMap (Fin d → ℝ) ℝ) (α : ℕ)
    {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) {U : Set ℝ} (hU : IsOpen U) (hTU : Set.Icc 0 T ⊆ U)
    (hp_meas : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_cd : ∀ x : Fin d → ℝ, ContDiffOn ℝ (α + 1 : ℕ) (p x) U)
    (hp_dom : ∀ j ≤ α + 1, ∀ x : Fin d → ℝ, ∀ t ∈ U, |iteratedDeriv j (p x) t| ≤ K) :
    ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p ψ) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (densityExpectation p ψ) t) ∧
    (∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p ψ) (Set.Icc 0 T) t‖ ≤
        K * ∫ x : Fin d → ℝ, |ψ x|) := by
  have hbound_int : Integrable (fun x : Fin d → ℝ ↦ K * |ψ x|) volume :=
    (ψ.integrable : Integrable (ψ : (Fin d → ℝ) → ℝ) volume).norm.const_mul K
  have hp0_int : ∀ t ∈ U, Integrable (fun x ↦ p x t * ψ x) volume := fun t ht ↦
    hbound_int.mono' ((hp_meas t ht).mul ψ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hp_dom 0 (Nat.zero_le _) x t ht) (abs_nonneg _))
  obtain ⟨hcd, hdiff, _, hbd⟩ := densityExpectation_regularity_core p ψ α hT hU hTU
    (fun x ↦ mul_nonneg hK (abs_nonneg (ψ x))) hbound_int hp_meas hp_cd hp0_int
    fun j _ hj x t ht ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hp_dom j hj x t ht) (abs_nonneg _)
  refine ⟨hcd, hdiff, fun t ht ↦ (hbd t ht).trans_eq ?_⟩
  exact integral_const_mul K fun x ↦ |ψ x|

/-- Assumption 1(2)–(3) temporal derivative regularity bridge (`main.tex:1129–1132`) matching
the literal index range $1 \le j \le \alpha + 1$: if $p(\cdot, t)$ is integrable on $[0, T]$,
$t \mapsto p(\mathbf{x}, t)$ is $C^{\alpha+1}$ on an open neighborhood $U \supseteq [0, T]$, and
$|\partial_t^j p(\mathbf{x}, t)| \le K$ uniformly for $1 \le j \le \alpha + 1$ on $U$, then
$t \mapsto \int_{\mathbb{R}^d} p(\mathbf{x}, t)\psi(\mathbf{x})\,d\mathbf{x}$ is
$C^{\alpha+1}$ on $[0, T]$, differentiable on $[0, T]$, admits differentiation under the
integral on $[0, T]$, and satisfies
$\|(\text{densityExpectation } p\ \psi)^{(\alpha+1)}(t)\| \le K \int_{\mathbb{R}^d}
|\psi(\mathbf{x})|\,d\mathbf{x}$ on $[0, T]$. -/
theorem densityExpectation_regularity_of_timeDeriv_of_Icc {d : ℕ}
    (p : (Fin d → ℝ) → ℝ → ℝ) (ψ : SchwartzMap (Fin d → ℝ) ℝ) (α : ℕ)
    {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K) {U : Set ℝ} (hU : IsOpen U) (hTU : Set.Icc 0 T ⊆ U)
    (hp_meas : ∀ t ∈ U, AEStronglyMeasurable (fun x ↦ p x t) volume)
    (hp_cd : ∀ x : Fin d → ℝ, ContDiffOn ℝ (α + 1 : ℕ) (p x) U)
    (hp_int : ∀ t ∈ Set.Icc 0 T, Integrable (fun x ↦ p x t) volume)
    (hp_dom : ∀ j, 1 ≤ j → j ≤ α + 1 → ∀ x : Fin d → ℝ, ∀ t ∈ U,
      |iteratedDeriv j (p x) t| ≤ K) :
    ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p ψ) (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (densityExpectation p ψ) t) ∧
    (∀ j ≤ α + 1, ∀ t ∈ Set.Icc 0 T,
      iteratedDeriv j (densityExpectation p ψ) t =
        ∫ x : Fin d → ℝ, iteratedDeriv j (p x) t * ψ x) ∧
    (∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p ψ) (Set.Icc 0 T) t‖ ≤
        K * ∫ x : Fin d → ℝ, |ψ x|) := by
  obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hU hTU
  let U' : Set ℝ := Set.Ioo (-δ) (T + δ)
  have hU' : IsOpen U' := isOpen_Ioo
  have hTU' : Set.Icc 0 T ⊆ U' := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU'U : U' ⊆ U := fun t ht ↦ hthick <| Metric.mem_thickening_iff.mpr <| by
    rcases le_total t 0 with ht0 | ht0
    · exact ⟨0, Set.left_mem_Icc.mpr hT, by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht0)]; linarith [ht.1]⟩
    · rcases le_total t T with htT | htT
      · exact ⟨t, ⟨ht0, htT⟩, by simpa using hδ⟩
      · exact ⟨T, Set.right_mem_Icc.mpr hT, by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htT)]; linarith [ht.2]⟩
  obtain ⟨B₀, _, hB₀⟩ := ψ.decay 0 0
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hB₀
  have hp0_mul : Integrable (fun x ↦ p x 0 * ψ x) volume :=
    (hp_int 0 (Set.left_mem_Icc.mpr hT)).mul_bdd ψ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hB₀)
  have hdiff_on : ∀ x : Fin d → ℝ, ∀ s ∈ U', DifferentiableAt ℝ (p x) s := fun x s hs ↦
    ((hp_cd x).differentiableOn (by exact_mod_cast Nat.succ_ne_zero α) s
      (hU'U hs)).differentiableAt (hU.mem_nhds (hU'U hs))
  have hmvt : ∀ x : Fin d → ℝ, ∀ t ∈ U', |p x t - p x 0| ≤ K * |t| := fun x t ht ↦ by
    have hbd := (convex_Ioo (-δ) (T + δ)).norm_image_sub_le_of_norm_deriv_le (hdiff_on x)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, ← iteratedDeriv_one]
        exact hp_dom 1 le_rfl (Nat.le_add_left 1 α) x s (hU'U hs))
      (hTU' (Set.left_mem_Icc.mpr hT)) ht
    simpa only [Real.norm_eq_abs, sub_zero] using hbd
  have hp_mul_int : ∀ t ∈ U', Integrable (fun x ↦ p x t * ψ x) volume := fun t ht ↦
    (hp0_mul.norm.add ((ψ.integrable : Integrable (ψ : (Fin d → ℝ) → ℝ) volume).norm.const_mul
      (K * |t|))).mono' ((hp_meas t (hU'U ht)).mul ψ.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply,
          show p x t * ψ x = p x 0 * ψ x + (p x t - p x 0) * ψ x from by ring]
        refine (abs_add_le _ _).trans ?_
        simp only [Real.norm_eq_abs, abs_mul]; gcongr; exact hmvt x t ht)
  have hbound_int : Integrable (fun x : Fin d → ℝ ↦ K * |ψ x|) volume :=
    (ψ.integrable : Integrable (ψ : (Fin d → ℝ) → ℝ) volume).norm.const_mul K
  obtain ⟨hcd, hdiff, heq, hbd⟩ := densityExpectation_regularity_core p ψ α hT hU' hTU'
    (fun x ↦ mul_nonneg hK (abs_nonneg (ψ x))) hbound_int
    (fun t ht ↦ hp_meas t (hU'U ht)) (fun x ↦ (hp_cd x).mono hU'U) hp_mul_int
    fun j hj1 hj2 x t ht ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hp_dom j hj1 hj2 x t (hU'U ht)) (abs_nonneg _)
  refine ⟨hcd, hdiff, fun j hj t ht ↦ heq j hj t (hTU' ht),
    fun t ht ↦ (hbd t ht).trans_eq (integral_const_mul K fun x ↦ |ψ x|)⟩

/-- Unconditional non-vacuity witness for `abs_lmm_truncation_error_le`: 1D pure-drift
transport $p(x, t) = \mathcal{N}(t, 1)(x_0)$ solving $\partial_t p + \partial_x p = 0$
($\mu \equiv 1$, $D \equiv 0$) tested against $\psi(x) = x_0^2$ under backward Euler (`BDF1`,
order $\alpha = 1$) on $[0, 1]$ at $t = 0$, $\Delta t = 1/2$, with strictly positive truncation
error $1/2 \le 2 \cdot C_{\mathrm{LMM}} \cdot (1/2)$. -/
theorem abs_lmm_truncation_error_le_nonvacuity :
    let M : LinearMultistep 1 := ⟨![-1, 1], ![0, 1]⟩
    let μ : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let D : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ _ ↦ 0
    let ρ : (Fin 1 → ℝ) → ℝ → ℝ := fun x s ↦ gaussianPDFReal s 1 (x 0)
    let ψ : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    M.IsConsistentOfOrder 1 ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, weakResidual μ D ρ ψ s = 0) ∧
    ContDiffOn ℝ (1 + 1 : ℕ) (densityExpectation ρ ψ) (Set.Icc 0 1) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (densityExpectation ρ ψ) s) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) + (1 : ℝ) * (1 / 2)),
      ‖iteratedDerivWithin (1 + 1) (densityExpectation ρ ψ) (Set.Icc 0 1) s‖ ≤ 2) ∧
    |weakResidual μ D ρ ψ 0 - discreteWeakResidual M μ D ρ ψ 0 (1 / 2)| = 1 / 2 ∧
    |weakResidual μ D ρ ψ 0 - discreteWeakResidual M μ D ρ ψ 0 (1 / 2)| ≤
      2 * lmmErrorConst M 1 * (1 / 2 : ℝ) ^ 1 := by
  intro M μ D ρ ψ
  have hcons : M.IsConsistentOfOrder 1 := by
    intro q hq; interval_cases q
    · simp [M, errorConstant_zero, Fin.sum_univ_two]
    · simp [M, errorConstant_succ, Fin.sum_univ_two, Nat.factorial]
  have h1d : ∀ g : ℝ → ℝ, (∫ x : Fin 1 → ℝ, g (x 0)) = ∫ z : ℝ, g z := fun g ↦
    (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g
  have hexp_eq : densityExpectation ρ ψ = fun s : ℝ ↦ s ^ 2 + 1 := by
    ext s; rw [densityExpectation_apply, h1d (fun z ↦ gaussianPDFReal s 1 z * z ^ 2)]
    have hsmul : (∫ z : ℝ, gaussianPDFReal s 1 z * z ^ 2) =
        ∫ z : ℝ, z ^ 2 ∂(gaussianReal s 1) := by
      rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]; simp [smul_eq_mul]
    rw [hsmul]
    have hm2 : MemLp (fun z : ℝ ↦ z) 2 (gaussianReal s 1) := memLp_id_gaussianReal 2
    have hvar : Var[fun z : ℝ ↦ z; gaussianReal s 1] = 1 := by simp
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
    have hint_sub : Integrable (fun z : ℝ ↦ z ^ 2 - 2 * s * z) (gaussianReal s 1) :=
      hm2.integrable_sq.sub ((hm2.integrable one_le_two).const_mul (2 * s))
    have hvar_eq : ∫ z : ℝ, (z - s) ^ 2 ∂(gaussianReal s 1) =
        (∫ z : ℝ, z ^ 2 ∂(gaussianReal s 1)) - 2 * s * (∫ z : ℝ, z ∂(gaussianReal s 1)) +
          s ^ 2 := by
      have he : (fun z : ℝ ↦ (z - s) ^ 2) = fun z ↦ (z ^ 2 - 2 * s * z) + s ^ 2 := by ext z; ring
      rw [he, integral_add hint_sub (integrable_const _),
        integral_sub hm2.integrable_sq ((hm2.integrable one_le_two).const_mul (2 * s)),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hvar_eq, integral_id_gaussianReal] at hvar; linarith
  have hgen_eq : ∀ s : ℝ,
      (∫ x : Fin 1 → ℝ, ρ x s * generatorAction μ D ψ x s) = 2 * s := fun s ↦ by
    have hcp : ∀ x : Fin 1 → ℝ, coordPartial 0 ψ x = 2 * x 0 := fun x ↦ by
      rw [coordPartial_eq_deriv_update, show (fun w : ℝ ↦ (Function.update x 0 w 0) ^ 2) =
        fun w ↦ w ^ 2 from funext fun w ↦ by simp [Function.update_self]]
      exact ((hasDerivAt_pow 2 (x 0)).congr_deriv (by ring)).deriv
    have hga : ∀ x : Fin 1 → ℝ, generatorAction μ D ψ x s = 2 * x 0 := fun x ↦ by
      rw [generatorAction_apply, Fin.sum_univ_one, Fin.sum_univ_one]; simp [hcp, μ, D]
    simp_rw [hga]; rw [h1d (fun z ↦ gaussianPDFReal s 1 z * (2 * z))]
    have hsmul : (∫ z : ℝ, gaussianPDFReal s 1 z * (2 * z)) =
        ∫ z : ℝ, (2 * z) ∂(gaussianReal s 1) := by
      rw [integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero]; simp [smul_eq_mul]
    rw [hsmul, integral_const_mul, integral_id_gaussianReal]
  have hweak : ∀ s ∈ Set.Icc (0 : ℝ) 1, weakResidual μ D ρ ψ s = 0 := fun s _ ↦ by
    rw [weakResidual_apply, hexp_eq, hgen_eq s]
    have hd : deriv (fun u : ℝ ↦ u ^ 2 + 1) s = 2 * s :=
      ((hasDerivAt_pow 2 s).add_const 1).deriv.trans (by ring)
    rw [hd, sub_self]
  have hy_cd : ContDiffOn ℝ (1 + 1 : ℕ) (densityExpectation ρ ψ) (Set.Icc 0 1) := by
    rw [hexp_eq]; exact (by fun_prop : ContDiff ℝ (1 + 1 : ℕ) fun u : ℝ ↦ u ^ 2 + 1).contDiffOn
  have hy_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (densityExpectation ρ ψ) s :=
    fun s _ ↦ by rw [hexp_eq]; fun_prop
  have hy_bd : ∀ s ∈ Set.Icc (0 : ℝ) ((0 : ℝ) + (1 : ℝ) * (1 / 2)),
      ‖iteratedDerivWithin (1 + 1) (densityExpectation ρ ψ) (Set.Icc 0 1) s‖ ≤ 2 := fun s hs ↦ by
    have hit_eq : iteratedDerivWithin (1 + 1) (densityExpectation ρ ψ) (Set.Icc 0 1) s =
        iteratedDeriv 2 (fun u : ℝ ↦ u ^ 2 + 1) s := by
      rw [hexp_eq]; exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc one_pos)
        ((by fun_prop : ContDiff ℝ (2 : ℕ) fun u : ℝ ↦ u ^ 2 + 1).contDiffAt)
        ⟨hs.1, hs.2.trans (by norm_num)⟩
    have hit2 : iteratedDeriv 2 (fun u : ℝ ↦ u ^ 2 + 1) s = 2 := by
      have hd1 : deriv (fun u : ℝ ↦ u ^ 2 + 1) = fun u : ℝ ↦ 2 * u :=
        funext fun u ↦ ((hasDerivAt_pow 2 u).add_const 1).deriv.trans (by ring)
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
      exact ((hasDerivAt_id s).const_mul 2).deriv.trans (by ring)
    rw [hit_eq, hit2, Real.norm_eq_abs]; norm_num
  have hval : |weakResidual μ D ρ ψ 0 - discreteWeakResidual M μ D ρ ψ 0 (1 / 2)| = 1 / 2 := by
    rw [hweak 0 (Set.left_mem_Icc.mpr zero_le_one), zero_sub, abs_neg,
      discreteWeakResidual_apply, lmmLeftOp_apply, lmmRightOp_apply, hexp_eq]
    simp_rw [hgen_eq]; simp [M, Fin.sum_univ_two]; norm_num
  have hle := abs_lmm_truncation_error_le M le_rfl hcons μ D ρ ψ
    (T := 1) (t := 0) (Δt := 1 / 2) (M_bound := 2) zero_le_one (by norm_num)
    (Set.left_mem_Icc.mpr zero_le_one) ⟨by norm_num, by norm_num⟩ hweak hy_cd hy_diff
    (by simpa using hy_bd)
  exact ⟨hcons, hweak, hy_cd, hy_diff, hy_bd, hval, by simpa using hle⟩

/-! ### 2. Appendix A, Step 2: Schwartz Bounds and Monte Carlo Empirical Error -/

private lemma abs_coordPartial_le_norm_iteratedFDeriv_one {d : ℕ}
    (ψ : SchwartzMap (Fin d → ℝ) ℝ) (r : Fin d) (x : Fin d → ℝ) :
    |coordPartial r ψ x| ≤ ‖iteratedFDeriv ℝ 1 (ψ : (Fin d → ℝ) → ℝ) x‖ := by
  have hdiff : DifferentiableAt ℝ (ψ : (Fin d → ℝ) → ℝ) x :=
    (ψ.smooth 1).differentiable (by simp) x
  rw [coordPartial_apply, hdiff.lineDeriv_eq_fderiv, ← Real.norm_eq_abs, norm_iteratedFDeriv_one]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [Pi.norm_single, norm_one, mul_one])

private lemma abs_coordPartial_two_le_norm_iteratedFDeriv_two {d : ℕ}
    (ψ : SchwartzMap (Fin d → ℝ) ℝ) (r s : Fin d) (x : Fin d → ℝ) :
    |coordPartial r (coordPartial s (ψ : (Fin d → ℝ) → ℝ)) x| ≤
      ‖iteratedFDeriv ℝ 2 (ψ : (Fin d → ℝ) → ℝ) x‖ := by
  have hψ_smooth : ContDiff ℝ (2 : ℕ) (ψ : (Fin d → ℝ) → ℝ) := ψ.smooth 2
  have hψ_diff : Differentiable ℝ (ψ : (Fin d → ℝ) → ℝ) :=
    hψ_smooth.differentiable (by decide)
  have hf_diff : Differentiable ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) :=
    (hψ_smooth.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by decide)
  let er : Fin d → ℝ := Pi.single r (1 : ℝ)
  let es : Fin d → ℝ := Pi.single s (1 : ℝ)
  have hcs_eq : coordPartial s (ψ : (Fin d → ℝ) → ℝ) =
      fun y ↦ ContinuousLinearMap.apply ℝ ℝ es (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ) y) := by
    ext y; rw [coordPartial_apply, (hψ_diff y).lineDeriv_eq_fderiv]; rfl
  have hcs_has : HasFDerivAt (coordPartial s (ψ : (Fin d → ℝ) → ℝ))
      ((ContinuousLinearMap.apply ℝ ℝ es).comp
        (fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x)) x := by
    rw [hcs_eq]
    exact (ContinuousLinearMap.apply ℝ ℝ es).hasFDerivAt.comp x (hf_diff x).hasFDerivAt
  rw [coordPartial_apply, hcs_has.differentiableAt.lineDeriv_eq_fderiv, hcs_has.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ← Real.norm_eq_abs]
  have hnorm2 : ‖fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x‖ ≤
      ‖iteratedFDeriv ℝ 2 (ψ : (Fin d → ℝ) → ℝ) x‖ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_fderiv_iteratedFDeriv]
    have heq : iteratedFDeriv ℝ 1 (ψ : (Fin d → ℝ) → ℝ) =
        fun y ↦ (continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) ℝ).symm
          (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ) y) := by
      ext y m; simp [iteratedFDeriv_one_apply]
    have hcur : fderiv ℝ (iteratedFDeriv ℝ 1 (ψ : (Fin d → ℝ) → ℝ)) x =
        ((continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) ℝ).symm :
          ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Fin d → ℝ) ℝ).comp
          (fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x) := by
      rw [heq]
      exact ((continuousMultilinearCurryFin1 ℝ (Fin d → ℝ)
        ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x (hf_diff x).hasFDerivAt).fderiv
    rw [hcur]
    set L := (((continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) ℝ).symm :
      ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Fin d → ℝ) ℝ).comp
      (fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x))
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg L) fun v ↦ ?_
    calc
      ‖fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x v‖
        = ‖L v‖ := ((continuousMultilinearCurryFin1 ℝ (Fin d → ℝ) ℝ).symm.norm_map _).symm
      _ ≤ ‖L‖ * ‖v‖ := ContinuousLinearMap.le_opNorm L v
  have her : ‖er‖ = 1 := by dsimp [er]; rw [Pi.norm_single, norm_one]
  have hes : ‖es‖ = 1 := by dsimp [es]; rw [Pi.norm_single, norm_one]
  calc
    ‖(fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x er) es‖
      ≤ ‖fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x er‖ * ‖es‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x‖ * ‖er‖) * ‖es‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fderiv ℝ (ψ : (Fin d → ℝ) → ℝ)) x‖ := by rw [her, hes, mul_one, mul_one]
    _ ≤ ‖iteratedFDeriv ℝ 2 (ψ : (Fin d → ℝ) → ℝ) x‖ := hnorm2

/-- Uniform boundedness of the product of an algebraic-growth function with a Schwartz test
function and its first- and second-order coordinate partial derivatives (Assumption 1(3),
`main.tex:1130–1132`). -/
theorem schwartz_mul_algebraicGrowth_bdd {d : ℕ} (ψ : SchwartzMap (Fin d → ℝ) ℝ)
    {g : (Fin d → ℝ) → ℝ} (hg : HasAlgebraicGrowth g) :
    (∃ B₀ ≥ 0, ∀ x : Fin d → ℝ, |g x * ψ x| ≤ B₀) ∧
    (∀ r : Fin d, ∃ B₁ ≥ 0, ∀ x : Fin d → ℝ, |g x * coordPartial r ψ x| ≤ B₁) ∧
    (∀ r s : Fin d, ∃ B₂ ≥ 0, ∀ x : Fin d → ℝ,
      |g x * coordPartial r (coordPartial s ψ) x| ≤ B₂) := by
  obtain ⟨Cg, hCg, m, hgb⟩ := hasAlgebraicGrowth_iff.mp hg
  have hbound_k : ∀ n : ℕ, ∃ C ≥ 0, ∀ x : Fin d → ℝ,
      |g x| * ‖iteratedFDeriv ℝ n (ψ : (Fin d → ℝ) → ℝ) x‖ ≤ C := fun n ↦ by
    let sem : ℕ × ℕ → Seminorm ℝ (SchwartzMap (Fin d → ℝ) ℝ) :=
      fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2
    let S : ℝ := 2 ^ m * ((Finset.Iic (m, n)).sup sem ψ)
    refine ⟨Cg * S, mul_nonneg hCg (by positivity), fun x ↦ ?_⟩
    have hdec := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (m, n)) le_rfl le_rfl ψ x
    calc
      |g x| * ‖iteratedFDeriv ℝ n (ψ : (Fin d → ℝ) → ℝ) x‖
        ≤ (Cg * (1 + ‖x‖) ^ m) * ‖iteratedFDeriv ℝ n (ψ : (Fin d → ℝ) → ℝ) x‖ :=
          mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _)
      _ = Cg * ((1 + ‖x‖) ^ m * ‖iteratedFDeriv ℝ n (ψ : (Fin d → ℝ) → ℝ) x‖) := by ring
      _ ≤ Cg * S := mul_le_mul_of_nonneg_left hdec hCg
  refine ⟨?_, fun r ↦ ?_, fun r s ↦ ?_⟩
  · obtain ⟨B₀, hB₀, h0⟩ := hbound_k 0
    exact ⟨B₀, hB₀, fun x ↦ by
      rw [abs_mul, ← Real.norm_eq_abs (ψ x), ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact h0 x⟩
  · obtain ⟨B₁, hB₁, h1⟩ := hbound_k 1
    exact ⟨B₁, hB₁, fun x ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (abs_coordPartial_le_norm_iteratedFDeriv_one ψ r x) (abs_nonneg _)).trans (h1 x)⟩
  · obtain ⟨B₂, hB₂, h2⟩ := hbound_k 2
    exact ⟨B₂, hB₂, fun x ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (abs_coordPartial_two_le_norm_iteratedFDeriv_two ψ r s x) (abs_nonneg _)).trans (h2 x)⟩

/-- Mean-squared error bound and integrability for the sample average of pairwise independent
$L^2$ random variables with common mean `m` and variance bounded by `V`. -/
theorem integral_sq_empiricalAvg_sub_expectation_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (Z : Fin N → Ω → ℝ) (m V : ℝ)
    (hZ_mem : ∀ n : Fin N, MemLp (Z n) 2 P)
    (hZ_mean : ∀ n : Fin N, ∫ ω, Z n ω ∂P = m)
    (hZ_indep : Pairwise fun i j : Fin N ↦ IndepFun (Z i) (Z j) P)
    (hZ_var : ∀ n : Fin N, ∫ ω, (Z n ω - m) ^ 2 ∂P ≤ V) :
    Integrable (fun ω ↦ ((N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m) ^ 2) P ∧
      ∫ ω, ((N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m) ^ 2 ∂P ≤ V / (N : ℝ) := by
  have hS_mem : MemLp (fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m) 2 P :=
    ((memLp_sum_fun Finset.univ fun n _ ↦ hZ_mem n).const_mul (N : ℝ)⁻¹).sub (memLp_const m)
  refine ⟨hS_mem.integrable_sq, ?_⟩
  let Y : Fin N → Ω → ℝ := fun n ω ↦ Z n ω - m
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hY_mem : ∀ n : Fin N, MemLp (Y n) 2 P := fun n ↦ (hZ_mem n).sub (memLp_const m)
  have hY_mean : ∀ n : Fin N, ∫ ω, Y n ω ∂P = 0 := fun n ↦ by
    simpa [Y, hZ_mean n] using integral_sub ((hZ_mem n).integrable one_le_two) (integrable_const m)
  have hY_indep : Pairwise fun i j : Fin N ↦ IndepFun (Y i) (Y j) P := fun _ _ hij ↦
    (hZ_indep hij).comp (measurable_sub_const m) (measurable_sub_const m)
  have hsub : ∀ ω, ((N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m) ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N, Y i ω * Y j ω := fun ω ↦ by
    have h1 : (N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m = (N : ℝ)⁻¹ * ∑ n : Fin N, Y n ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]; field_simp [hN_ne]
    rw [h1, mul_pow]; congr 1; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hint_prod : ∀ i j : Fin N, Integrable (fun ω ↦ Y i ω * Y j ω) P := fun i j ↦
    (hY_mem i).integrable_mul (hY_mem j)
  simp_rw [hsub]
  rw [integral_const_mul, integral_sum_fun Finset.univ fun i _ ↦
    integrable_sum_fun Finset.univ fun j _ ↦ hint_prod i j]
  have hinner : ∀ i : Fin N,
      (∫ ω, ∑ j : Fin N, Y i ω * Y j ω ∂P) = ∫ ω, (Y i ω) ^ 2 ∂P := fun i ↦ by
    rw [integral_sum_fun Finset.univ fun j _ ↦ hint_prod i j, Finset.sum_eq_single i]
    · simp only [sq]
    · intro j _ hji
      rw [(hY_indep hji.symm).integral_fun_mul_eq_mul_integral
        (hY_mem i).aestronglyMeasurable (hY_mem j).aestronglyMeasurable, hY_mean i, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner]
  calc
    (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∫ ω, (Y i ω) ^ 2 ∂P
      ≤ (N : ℝ)⁻¹ ^ 2 * ∑ _i : Fin N, V := by gcongr with i; exact hZ_var i
    _ = V / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_ne]

/-- Elementary $L^1$ sample-mean error bound and integrability for pairwise independent $L^2$
random variables with common mean `m` and variance bounded by `V`:
$\mathbb{E}\!\left[\left|\frac{1}{N}\sum_{n=1}^N Z_n - m\right|\right] \le
\frac{\sqrt{V}}{\sqrt{N}}$. -/
theorem integral_abs_empiricalAvg_sub_expectation_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (Z : Fin N → Ω → ℝ) (m V : ℝ)
    (hZ_mem : ∀ n : Fin N, MemLp (Z n) 2 P)
    (hZ_mean : ∀ n : Fin N, ∫ ω, Z n ω ∂P = m)
    (hZ_indep : Pairwise fun i j : Fin N ↦ IndepFun (Z i) (Z j) P)
    (hZ_var : ∀ n : Fin N, ∫ ω, (Z n ω - m) ^ 2 ∂P ≤ V) :
    Integrable (fun ω ↦ |(N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m|) P ∧
      ∫ ω, |(N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m| ∂P ≤ Real.sqrt V / Real.sqrt (N : ℝ) := by
  let S : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m
  have hS_mem : MemLp S 2 P :=
    ((memLp_sum_fun Finset.univ fun n _ ↦ hZ_mem n).const_mul (N : ℝ)⁻¹).sub (memLp_const m)
  have hS_sq_int : Integrable (fun ω ↦ (S ω) ^ 2) P := hS_mem.integrable_sq
  have hS_abs_int : Integrable (fun ω ↦ |S ω|) P := (hS_mem.integrable one_le_two).abs
  refine ⟨hS_abs_int, ?_⟩
  let μS : ℝ := ∫ ω, |S ω| ∂P
  have hcs : μS ^ 2 ≤ ∫ ω, (S ω) ^ 2 ∂P := by
    have h0 : 0 ≤ ∫ ω, (|S ω| - μS) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (|S ω| - μS) ^ 2) = fun ω ↦ (S ω) ^ 2 - 2 * μS * |S ω| + μS ^ 2 := by
      ext ω; rw [sub_sq, sq_abs]; ring
    have hsub_int : Integrable (fun ω ↦ (S ω) ^ 2 - 2 * μS * |S ω|) P :=
      hS_sq_int.sub (hS_abs_int.const_mul (2 * μS))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hS_sq_int (hS_abs_int.const_mul (2 * μS)), integral_const_mul, integral_const]
      at h0
    simp only [probReal_univ, smul_eq_mul, one_mul] at h0; linarith
  have hV_nonneg : 0 ≤ V := (integral_nonneg fun _ ↦ sq_nonneg _).trans (hZ_var ⟨0, hN⟩)
  calc
    μS = Real.sqrt (μS ^ 2) := (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ Real.sqrt (V / (N : ℝ)) := Real.sqrt_le_sqrt (hcs.trans
        (integral_sq_empiricalAvg_sub_expectation_le P hN Z m V hZ_mem hZ_mean hZ_indep hZ_var).2)
    _ = Real.sqrt V / Real.sqrt (N : ℝ) := Real.sqrt_div hV_nonneg _

private lemma memLp_two_of_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ}
    (hf_meas : AEStronglyMeasurable f P) (hf_bdd : ∀ ω, |f ω| ≤ B) : MemLp f 2 P :=
  MemLp.of_bound hf_meas B (Filter.Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using hf_bdd ω)

private lemma variance_le_sq_of_bdd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} {m B : ℝ}
    (hf_mem : MemLp f 2 P) (hf_mean : ∫ ω, f ω ∂P = m) (hf_bdd : ∀ ω, |f ω| ≤ B) :
    ∫ ω, (f ω - m) ^ 2 ∂P ≤ B ^ 2 := by
  have hsq_int : Integrable (fun ω ↦ (f ω) ^ 2) P := hf_mem.integrable_sq
  have hf_int : Integrable f P := hf_mem.integrable one_le_two
  have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * m * f ω + m ^ 2 := by ext ω; ring
  have hsub_int : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) P :=
    hsq_int.sub (hf_int.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const _),
    integral_sub hsq_int (hf_int.const_mul (2 * m)), integral_const_mul, hf_mean, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  have hle : ∫ ω, (f ω) ^ 2 ∂P ≤ ∫ _ω, B ^ 2 ∂P :=
    integral_mono hsq_int (integrable_const _) fun ω ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd ω) 2
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  nlinarith [sq_nonneg m]

/-- Bounded-$|Z_n| \le B$ specialization of the $L^1$ sample-mean error bound and integrability:
$\mathbb{E}\!\left[\left|\frac{1}{N}\sum_{n=1}^N Z_n - m\right|\right] \le \frac{B}{\sqrt{N}}$. -/
theorem integral_abs_empiricalAvg_sub_expectation_le_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    (Z : Fin N → Ω → ℝ) (m B : ℝ) (hB : 0 ≤ B)
    (hZ_meas : ∀ n : Fin N, AEStronglyMeasurable (Z n) P)
    (hZ_bdd : ∀ n : Fin N, ∀ ω, |Z n ω| ≤ B)
    (hZ_mean : ∀ n : Fin N, ∫ ω, Z n ω ∂P = m)
    (hZ_indep : Pairwise fun i j : Fin N ↦ IndepFun (Z i) (Z j) P) :
    Integrable (fun ω ↦ |(N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m|) P ∧
      ∫ ω, |(N : ℝ)⁻¹ * ∑ n : Fin N, Z n ω - m| ∂P ≤ B / Real.sqrt (N : ℝ) := by
  have hZ_mem : ∀ n : Fin N, MemLp (Z n) 2 P := fun n ↦ memLp_two_of_bdd P (hZ_meas n) (hZ_bdd n)
  have h := integral_abs_empiricalAvg_sub_expectation_le P hN Z m (B ^ 2) hZ_mem hZ_mean hZ_indep
    fun n ↦ variance_le_sq_of_bdd P (hZ_mem n) (hZ_mean n) (hZ_bdd n)
  refine ⟨h.1, ?_⟩
  simpa [Real.sqrt_sq hB] using h.2

private lemma integral_comp_sample_eq_densityExpectation {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → Fin d → ℝ} {p : (Fin d → ℝ) → ℝ → ℝ} {t : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hX_meas : Measurable X) (hp_nonneg : ∀ x, 0 ≤ p x t) (hp_meas : Measurable (fun x ↦ p x t))
    (hX_law : Measure.map X P = volume.withDensity (fun x ↦ ENNReal.ofReal (p x t)))
    (hg_meas : Measurable g) :
    ∫ ω, g (X ω) ∂P = densityExpectation p g t := by
  rw [densityExpectation_apply,
    (integral_map hX_meas.aemeasurable hg_meas.aestronglyMeasurable).symm,
    hX_law, integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp_nonneg x)]

private lemma integral_abs_empiricalAvg_sub_densityExpectation_le {d L N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (hN : 0 < N)
    (p : (Fin d → ℝ) → ℝ → ℝ) (times : Fin L → ℝ)
    (samples : Ω → Fin L → Fin N → Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hp_nonneg : ∀ l : Fin L, ∀ x, 0 ≤ p x (times l))
    (hp_meas : ∀ l : Fin L, Measurable (fun x ↦ p x (times l)))
    (hs_meas : ∀ l n, Measurable (fun ω ↦ samples ω l n))
    (hs_indep : ∀ l, Pairwise fun n₁ n₂ : Fin N ↦
      IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P)
    (hs_law : ∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l))))
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ B) (l : Fin L) :
    ∫ ω, |empiricalAvg (samples ω l) g - densityExpectation p g (times l)| ∂P ≤
      B / Real.sqrt (N : ℝ) := by
  simp_rw [empiricalAvg_apply]
  exact (integral_abs_empiricalAvg_sub_expectation_le_of_bdd P hN
    (fun n ω ↦ g (samples ω l n)) (densityExpectation p g (times l)) B hB
    (fun n ↦ (hg_meas.comp (hs_meas l n)).aestronglyMeasurable)
    (fun n ω ↦ hg_bdd (samples ω l n))
    (fun n ↦ integral_comp_sample_eq_densityExpectation P (hs_meas l n)
      (hp_nonneg l) (hp_meas l) (hs_law l n) hg_meas)
    (fun _ _ hne ↦ (hs_indep l hne).comp hg_meas hg_meas)).2

private lemma integrable_const_mul_abs_empiricalAvg_sub {d N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → Fin N → Fin d → ℝ} {g : (Fin d → ℝ) → ℝ} {c m B : ℝ}
    (hX_meas : ∀ n, Measurable (fun ω ↦ X ω n)) (hg_meas : Measurable g)
    (hg_bdd : ∀ x, |g x| ≤ B) :
    Integrable (fun ω ↦ c * |empiricalAvg (X ω) g - m|) P := by
  simp_rw [empiricalAvg_apply]
  exact (((((integrable_sum_fun Finset.univ fun n _ ↦
    (memLp_two_of_bdd P (hg_meas.comp (hX_meas n)).aestronglyMeasurable
      (fun ω ↦ hg_bdd _)).integrable one_le_two).const_mul _).sub
    (integrable_const _)).abs).const_mul _)

/-- Appendix A, Step 2 (`main.tex:1199–1242`): for $N \ge 1$ i.i.d. snapshot samples per time
level in $[0, T]$ with density $p(\cdot, t_l)$, uniform step size $0 < \Delta t \le T$, and
uniform bounds $|\psi| \le B_0$ and $|\mathcal{L}^* \psi| \le B_1$, the Monte Carlo residual
error is integrable and satisfies
$\mathbb{E}[|\mathcal{R}_{\Delta t}(p, \psi) - \mathcal{R}_{\Delta t}(p^N, \psi)|] \le
\frac{(\sum_j |\alpha_j|) B_0 + T (\sum_j |\beta_j|) B_1}{\sqrt{N} \Delta t}$. -/
theorem integral_abs_monteCarlo_error_le {d k L N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearMultistep k)
    (μ : (Fin d → ℝ) → Fin d → ℝ) (D : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (times : Fin L → ℝ) (ψ : (Fin d → ℝ) → ℝ)
    (samples : Ω → Fin L → Fin N → Fin d → ℝ)
    {Δt T B₀ B₁ : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ T)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (i : Fin (L - k))
    (htimes_mem : ∀ l : Fin L, times l ∈ Set.Icc 0 T)
    (htimes : ∀ j : Fin (k + 1),
      times ⟨i.1 + j.1, by omega⟩ = times ⟨i.1, by omega⟩ + (j : ℝ) * Δt)
    (hp_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_meas : ∀ t ∈ Set.Icc 0 T, Measurable (fun x ↦ p x t))
    (hs_meas : ∀ l n, Measurable (fun ω ↦ samples ω l n))
    (hs_indep : ∀ l, Pairwise fun n₁ n₂ : Fin N ↦
      IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P)
    (hs_law : ∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l))))
    (hψ_meas : Measurable ψ)
    (hgen_meas : Measurable (fun x ↦ generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x 0))
    (hψ_bdd : ∀ x, |ψ x| ≤ B₀)
    (hgen_bdd : ∀ x, |generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x 0| ≤ B₁) :
    Integrable (fun ω ↦ |discreteWeakResidual M (fun y _ ↦ μ y) (fun y _ ↦ D y) p ψ
        (times ⟨i.1, by omega⟩) Δt -
      empiricalDiscreteResidual M μ D (samples ω) ψ Δt i|) P ∧
    ∫ ω, |discreteWeakResidual M (fun y _ ↦ μ y) (fun y _ ↦ D y) p ψ
        (times ⟨i.1, by omega⟩) Δt -
      empiricalDiscreteResidual M μ D (samples ω) ψ Δt i| ∂P ≤
      ((∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
        T * (∑ j : Fin (k + 1), |M.beta j|) * B₁) / (Real.sqrt (N : ℝ) * Δt) := by
  rcases eq_or_lt_of_le hT with rfl | _hT_pos
  · exact absurd hΔt_le (not_le.mpr hΔt_pos)
  let genψ : (Fin d → ℝ) → ℝ := fun x ↦ generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x 0
  let idx : Fin (k + 1) → Fin L := fun j ↦ ⟨i.1 + j.1, by omega⟩
  let Aterm : Fin (k + 1) → Ω → ℝ := fun j ω ↦
    |M.alpha j| * |empiricalAvg (samples ω (idx j)) ψ - densityExpectation p ψ (times (idx j))|
  let Bterm : Fin (k + 1) → Ω → ℝ := fun j ω ↦
    |M.beta j| * |empiricalAvg (samples ω (idx j)) genψ -
      densityExpectation p genψ (times (idx j))|
  have hpt : ∀ ω, |discreteWeakResidual M (fun y _ ↦ μ y) (fun y _ ↦ D y) p ψ
        (times ⟨i.1, by omega⟩) Δt -
      empiricalDiscreteResidual M μ D (samples ω) ψ Δt i| ≤
      (1 / Δt) * ∑ j : Fin (k + 1), Aterm j ω + ∑ j : Fin (k + 1), Bterm j ω := fun ω ↦ by
    have hdiff : discreteWeakResidual M (fun y _ ↦ μ y) (fun y _ ↦ D y) p ψ
          (times ⟨i.1, by omega⟩) Δt -
        empiricalDiscreteResidual M μ D (samples ω) ψ Δt i =
        (1 / Δt) * (∑ j : Fin (k + 1), M.alpha j *
          (densityExpectation p ψ (times (idx j)) - empiricalAvg (samples ω (idx j)) ψ)) -
        ∑ j : Fin (k + 1), M.beta j *
          (densityExpectation p genψ (times (idx j)) -
            empiricalAvg (samples ω (idx j)) genψ) := by
      simp only [discreteWeakResidual_apply, lmmLeftOp_apply, lmmRightOp_apply,
        empiricalDiscreteResidual_apply, idx]
      simp_rw [← htimes]
      have hgen_t : ∀ (j : Fin (k + 1)),
          (∫ x, p x (times ⟨i.1 + j.1, by omega⟩) *
            generatorAction (fun y _ ↦ μ y) (fun y _ ↦ D y) ψ x (times ⟨i.1 + j.1, by omega⟩)) =
          densityExpectation p genψ (times ⟨i.1 + j.1, by omega⟩) := fun _ ↦ by
        rw [densityExpectation_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [genψ, generatorAction_apply]
      simp_rw [hgen_t, mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
    rw [hdiff]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hΔt_pos)]
    gcongr
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_sub_comm]
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_sub_comm]
  have hA_int : ∀ j : Fin (k + 1), Integrable (Aterm j) P := fun j ↦
    integrable_const_mul_abs_empiricalAvg_sub P (hs_meas (idx j)) hψ_meas hψ_bdd
  have hB_int : ∀ j : Fin (k + 1), Integrable (Bterm j) P := fun j ↦
    integrable_const_mul_abs_empiricalAvg_sub P (hs_meas (idx j)) hgen_meas hgen_bdd
  have hrhs_int : Integrable (fun ω ↦ (1 / Δt) * ∑ j, Aterm j ω + ∑ j, Bterm j ω) P :=
    ((integrable_sum_fun Finset.univ fun j _ ↦ hA_int j).const_mul _).add
      (integrable_sum_fun Finset.univ fun j _ ↦ hB_int j)
  have hlhs_meas : Measurable (fun ω ↦ |discreteWeakResidual M (fun y _ ↦ μ y)
      (fun y _ ↦ D y) p ψ (times ⟨i.1, by omega⟩) Δt -
      empiricalDiscreteResidual M μ D (samples ω) ψ Δt i|) := by
    have hemp_meas : Measurable (fun ω ↦ empiricalDiscreteResidual M μ D (samples ω) ψ Δt i) := by
      simp_rw [empiricalDiscreteResidual_apply, empiricalAvg_apply]
      refine Measurable.sub (Measurable.const_mul ?_ _) ?_
      · exact Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
          (Measurable.const_mul (Finset.measurable_sum _ fun n _ ↦
            hψ_meas.comp (hs_meas _ n)) _) _
      · exact Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
          (Measurable.const_mul (Finset.measurable_sum _ fun n _ ↦
            hgen_meas.comp (hs_meas _ n)) _) _
    exact continuous_abs.measurable.comp (measurable_const.sub hemp_meas)
  have hlhs_int : Integrable (fun ω ↦ |discreteWeakResidual M (fun y _ ↦ μ y)
      (fun y _ ↦ D y) p ψ (times ⟨i.1, by omega⟩) Δt -
      empiricalDiscreteResidual M μ D (samples ω) ψ Δt i|) P :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact hpt ω)
  refine ⟨hlhs_int, ?_⟩
  have hstep := integral_mono hlhs_int hrhs_int hpt
  rw [integral_add ((integrable_sum_fun Finset.univ fun j _ ↦ hA_int j).const_mul _)
    (integrable_sum_fun Finset.univ fun j _ ↦ hB_int j), integral_const_mul,
    integral_sum_fun Finset.univ fun j _ ↦ hA_int j,
    integral_sum_fun Finset.univ fun j _ ↦ hB_int j] at hstep
  have hA_bd : ∑ j : Fin (k + 1), ∫ ω, Aterm j ω ∂P ≤
      (∑ j : Fin (k + 1), |M.alpha j|) * (B₀ / Real.sqrt (N : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp [Aterm]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_empiricalAvg_sub_densityExpectation_le P hN p times samples ψ hB₀
        (fun l x ↦ hp_nonneg x (times l) (htimes_mem l)) (fun l ↦ hp_meas (times l) (htimes_mem l))
        hs_meas hs_indep hs_law hψ_meas hψ_bdd (idx j)) (abs_nonneg _)
  have hB_bd : ∑ j : Fin (k + 1), ∫ ω, Bterm j ω ∂P ≤
      (∑ j : Fin (k + 1), |M.beta j|) * (B₁ / Real.sqrt (N : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    dsimp [Bterm]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_empiricalAvg_sub_densityExpectation_le P hN p times samples genψ hB₁
        (fun l x ↦ hp_nonneg x (times l) (htimes_mem l)) (fun l ↦ hp_meas (times l) (htimes_mem l))
        hs_meas hs_indep hs_law hgen_meas hgen_bdd (idx j)) (abs_nonneg _)
  have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  calc
    ∫ ω, |discreteWeakResidual M (fun y _ ↦ μ y) (fun y _ ↦ D y) p ψ
          (times ⟨i.1, by omega⟩) Δt -
        empiricalDiscreteResidual M μ D (samples ω) ψ Δt i| ∂P
      ≤ (1 / Δt) * ((∑ j : Fin (k + 1), |M.alpha j|) * (B₀ / Real.sqrt (N : ℝ))) +
          (∑ j : Fin (k + 1), |M.beta j|) * (B₁ / Real.sqrt (N : ℝ)) :=
        hstep.trans (add_le_add (mul_le_mul_of_nonneg_left hA_bd (one_div_nonneg.mpr hΔt_pos.le))
          hB_bd)
    _ = ((∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
          Δt * (∑ j : Fin (k + 1), |M.beta j|) * B₁) / (Real.sqrt (N : ℝ) * Δt) := by
        field_simp [hΔt_pos.ne', hsqrtN.ne']
    _ ≤ ((∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
          T * (∑ j : Fin (k + 1), |M.beta j|) * B₁) / (Real.sqrt (N : ℝ) * Δt) := by gcongr

/-! ### 3. Combined Residual Bound -/

private lemma norm_le_sum_abs {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖v‖ ≤ ∑ i : ι, |v i| := by
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

private lemma measurable_pi_norm {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
    {v : Ω → ι → ℝ} (hv : ∀ i, Measurable (fun ω ↦ v ω i)) :
    Measurable (fun ω ↦ ‖v ω‖) :=
  (Measurable.of_eval hv).norm

/-- Combined stacked empirical residual bound (`main.tex:1256–1260`): combining Step 1
(LMM truncation error) and Step 2 (Monte Carlo error) yields
$\mathbb{E}[\|\mathbf{R}\|_\infty] \le C' \left(\frac{1}{\sqrt{N}\Delta t} + \Delta t^\alpha\right)$
for an explicit constant $C'$ independent of $N$ and $\Delta t$, together with integrability. -/
theorem integral_norm_residual_le {d b k L N Mtest α : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearMultistep k) (hα : 1 ≤ α) (hcons : M.IsConsistentOfOrder α)
    (Λ : Fin b → (Fin d → ℝ) → ℝ) (ζstar : CoeffIdx d b → ℝ)
    (p : (Fin d → ℝ) → ℝ → ℝ) (times : Fin L → ℝ)
    (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (samples : Ω → Fin L → Fin N → Fin d → ℝ)
    {Δt T B₀ B₁ M_bound : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hΔt_pos : 0 < Δt) (hΔt_le : Δt ≤ T)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (htimes_mem : ∀ l : Fin L, times l ∈ Set.Icc 0 T)
    (htimes_step : ∀ (i : Fin (L - k)) (j : Fin (k + 1)),
      times ⟨i.1 + j.1, by omega⟩ = times ⟨i.1, by omega⟩ + (j : ℝ) * Δt)
    (hp_nonneg : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ p x t)
    (hp_meas : ∀ t ∈ Set.Icc 0 T, Measurable (fun x ↦ p x t))
    (hs_meas : ∀ l n, Measurable (fun ω ↦ samples ω l n))
    (hs_indep : ∀ l, Pairwise fun n₁ n₂ : Fin N ↦
      IndepFun (fun ω ↦ samples ω l n₁) (fun ω ↦ samples ω l n₂) P)
    (hs_law : ∀ l n, Measure.map (fun ω ↦ samples ω l n) P =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x (times l))))
    (hψ_meas : ∀ m, Measurable (ψ m))
    (hgen_meas : ∀ m, Measurable (fun x ↦
      generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (ψ m) x 0))
    (hψ_bdd : ∀ m x, |ψ m x| ≤ B₀)
    (hgen_bdd : ∀ m x,
      |generatorAction (fun y _ ↦ evalDrift Λ ζstar y)
        (fun y _ ↦ evalDiffusion Λ ζstar y) (ψ m) x 0| ≤ B₁)
    (hweak : ∀ m, ∀ s ∈ Set.Icc 0 T, weakResidual (fun y _ ↦ evalDrift Λ ζstar y)
      (fun y _ ↦ evalDiffusion Λ ζstar y) p (ψ m) s = 0)
    (hy_smooth : ∀ m, ContDiffOn ℝ (α + 1 : ℕ) (densityExpectation p (ψ m)) (Set.Icc 0 T))
    (hy_diff : ∀ m, ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ (densityExpectation p (ψ m)) s)
    (hy_bound : ∀ m, ∀ s ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin (α + 1) (densityExpectation p (ψ m)) (Set.Icc 0 T) s‖ ≤ M_bound) :
    let R : Ω → Fin Mtest × Fin (L - k) → ℝ := fun ω r ↦
      empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
        (samples ω) (ψ r.1) Δt r.2
    let C' : ℝ := ((Mtest * (L - k) : ℕ) : ℝ) *
      max ((∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
        T * (∑ j : Fin (k + 1), |M.beta j|) * B₁)
        (M_bound * lmmErrorConst M α)
    Integrable (fun ω ↦ ‖R ω‖) P ∧
      ∫ ω, ‖R ω‖ ∂P ≤ C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
  intro R C'
  let μ := evalDrift Λ ζstar
  let D := evalDiffusion Λ ζstar
  let C_mc : ℝ := (∑ j : Fin (k + 1), |M.alpha j|) * B₀ +
    T * (∑ j : Fin (k + 1), |M.beta j|) * B₁
  let C_lmm : ℝ := M_bound * lmmErrorConst M α
  have hR_meas : ∀ r : Fin Mtest × Fin (L - k), Measurable (fun ω ↦ R ω r) := fun r ↦ by
    dsimp [R]; simp_rw [empiricalDiscreteResidual_apply, empiricalAvg_apply]
    exact (Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
      (Measurable.const_mul (Finset.measurable_sum _ fun n _ ↦
        (hψ_meas r.1).comp (hs_meas _ n)) _) _) _).sub
      (Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul (Measurable.const_mul
        (Finset.measurable_sum _ fun n _ ↦ (hgen_meas r.1).comp (hs_meas _ n)) _) _)
  have hR_int : ∀ r : Fin Mtest × Fin (L - k), Integrable (fun ω ↦ R ω r) P := fun r ↦ by
    dsimp [R]; simp_rw [empiricalDiscreteResidual_apply, empiricalAvg_apply]
    refine ((integrable_sum_fun Finset.univ fun j _ ↦ ((integrable_sum_fun Finset.univ fun n _ ↦
      (memLp_two_of_bdd P ((hψ_meas r.1).comp (hs_meas _ n)).aestronglyMeasurable
        (fun ω ↦ hψ_bdd r.1 _)).integrable one_le_two).const_mul _).const_mul _).const_mul _).sub
      (integrable_sum_fun Finset.univ fun j _ ↦ ((integrable_sum_fun Finset.univ fun n _ ↦
        (memLp_two_of_bdd P ((hgen_meas r.1).comp (hs_meas _ n)).aestronglyMeasurable
          (fun ω ↦ hgen_bdd r.1 _)).integrable one_le_two).const_mul _).const_mul _)
  have hR_abs_int : ∀ r : Fin Mtest × Fin (L - k), Integrable (fun ω ↦ |R ω r|) P :=
    fun r ↦ (hR_int r).abs
  have hsup_int : Integrable (fun ω ↦ ‖R ω‖) P :=
    (integrable_sum_fun Finset.univ fun r _ ↦ hR_abs_int r).mono'
      (measurable_pi_norm hR_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_le_sum_abs (R ω))
  refine ⟨hsup_int, ?_⟩
  have hrow_bd : ∀ r : Fin Mtest × Fin (L - k),
      ∫ ω, |R ω r| ∂P ≤ C_mc / (Real.sqrt (N : ℝ) * Δt) + C_lmm * Δt ^ α := fun r ↦ by
    let t₀ : ℝ := times ⟨r.2.1, by omega⟩
    let dwr : ℝ := discreteWeakResidual M (fun y _ ↦ μ y) (fun y _ ↦ D y) p (ψ r.1) t₀ Δt
    have ht₀ : t₀ ∈ Set.Icc 0 T := htimes_mem ⟨r.2.1, by omega⟩
    have hlast := htimes_step r.2 ⟨k, Nat.lt_succ_self k⟩
    have htk : t₀ + (k : ℝ) * Δt ∈ Set.Icc 0 T := by
      dsimp only [t₀]; change times ⟨r.2.1, by omega⟩ + ((k : ℕ) : ℝ) * Δt ∈ Set.Icc 0 T
      rw [← hlast]; exact htimes_mem ⟨r.2.1 + k, by omega⟩
    have hy_bd_sub : ∀ s ∈ Set.Icc t₀ (t₀ + (k : ℝ) * Δt),
        ‖iteratedDerivWithin (α + 1) (densityExpectation p (ψ r.1)) (Set.Icc 0 T) s‖ ≤
          M_bound := fun s hs ↦ hy_bound r.1 s ⟨ht₀.1.trans hs.1, hs.2.trans htk.2⟩
    have h1 := abs_lmm_truncation_error_le M hα hcons (fun y _ ↦ μ y) (fun y _ ↦ D y)
      p (ψ r.1) hT hΔt_pos ht₀ htk (hweak r.1) (hy_smooth r.1) (hy_diff r.1) hy_bd_sub
    have h2 := (integral_abs_monteCarlo_error_le P M μ D p times (ψ r.1) samples
      hN hT hΔt_pos hΔt_le hB₀ hB₁ r.2 htimes_mem (htimes_step r.2) hp_nonneg hp_meas
      hs_meas hs_indep hs_law (hψ_meas r.1) (hgen_meas r.1) (hψ_bdd r.1) (hgen_bdd r.1)).2
    have hpt : ∀ ω, |R ω r| ≤ |dwr - R ω r| +
        |weakResidual (fun y _ ↦ μ y) (fun y _ ↦ D y) p (ψ r.1) t₀ - dwr| := fun ω ↦ by
      rw [hweak r.1 t₀ ht₀, zero_sub, abs_neg]
      have htri : |R ω r| = |(R ω r - dwr) + dwr| := by ring_nf
      rw [htri, abs_sub_comm dwr]; exact abs_add_le _ _
    have hdiff_int : Integrable (fun ω ↦ |dwr - R ω r|) P :=
      ((integrable_const dwr).sub (hR_int r)).abs
    have hstep := integral_mono (hR_abs_int r) (hdiff_int.add (integrable_const _)) hpt
    dsimp only [Pi.add_apply] at hstep
    rw [integral_add hdiff_int (integrable_const _), integral_const] at hstep
    simp only [probReal_univ, smul_eq_mul, one_mul] at hstep
    exact hstep.trans (add_le_add h2 h1)
  calc
    ∫ ω, ‖R ω‖ ∂P
      ≤ ∫ ω, ∑ r : Fin Mtest × Fin (L - k), |R ω r| ∂P :=
        integral_mono hsup_int (integrable_sum_fun Finset.univ fun r _ ↦ hR_abs_int r)
          fun ω ↦ norm_le_sum_abs (R ω)
    _ = ∑ r : Fin Mtest × Fin (L - k), ∫ ω, |R ω r| ∂P :=
        integral_sum_fun Finset.univ fun r _ ↦ hR_abs_int r
    _ ≤ ∑ _r : Fin Mtest × Fin (L - k), (C_mc / (Real.sqrt (N : ℝ) * Δt) + C_lmm * Δt ^ α) :=
        Finset.sum_le_sum fun r _ ↦ hrow_bd r
    _ = ((Mtest * (L - k) : ℕ) : ℝ) * (C_mc / (Real.sqrt (N : ℝ) * Δt) + C_lmm * Δt ^ α) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ C' * (1 / (Real.sqrt (N : ℝ) * Δt) + Δt ^ α) := by
        dsimp only [C', C_mc, C_lmm]; rw [mul_assoc ((Mtest * (L - k) : ℕ) : ℝ)]
        have hnn : (0 : ℝ) ≤ ((Mtest * (L - k) : ℕ) : ℝ) := Nat.cast_nonneg _
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [mul_add, mul_one_div]; gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

/-! ### 4. Pointwise OLS Error Identity -/

private lemma stackedRhs_eq_residual_add_stackedMatrix_mulVec {d b k L N Mtest : ℕ}
    (M : LinearMultistep k) (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (ζ : CoeffIdx d b → ℝ) (Δt : ℝ) :
    stackedRhs M samples ψ Δt =
      (fun r ↦ empiricalDiscreteResidual M (evalDrift Λ ζ) (evalDiffusion Λ ζ)
        samples (ψ r.1) Δt r.2) +
      (stackedMatrix M Λ samples ψ).mulVec ζ := by
  ext r
  simp only [Pi.add_apply, stackedRhs_apply, empiricalDiscreteResidual_apply,
    Matrix.mulVec, dotProduct, stackedMatrix_apply, lmmBlockMatrix_apply, snapshotMatrix_apply]
  have hgen : ∀ x : Fin d → ℝ,
      generatorAction (fun y _ ↦ evalDrift Λ ζ y) (fun y _ ↦ evalDiffusion Λ ζ y) (ψ r.1) x 0 =
        ∑ col : CoeffIdx d b, basisTestFeature Λ (ψ r.1) col x * ζ col := fun x ↦ by
    rw [generatorAction_apply, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalDrift_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [basisTestFeature_inl]; ring
    · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evalDiffusion_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [basisTestFeature_inr]; ring
  have hrhs_eq :
      ∑ col : CoeffIdx d b,
        (∑ j : Fin (k + 1), M.beta j *
          empiricalAvg (samples ⟨r.2.1 + j.1, by omega⟩) (basisTestFeature Λ (ψ r.1) col)) *
        ζ col =
      ∑ j : Fin (k + 1), M.beta j *
        empiricalAvg (samples ⟨r.2.1 + j.1, by omega⟩)
          (fun x ↦ generatorAction (fun y _ ↦ evalDrift Λ ζ y)
            (fun y _ ↦ evalDiffusion Λ ζ y) (ψ r.1) x 0) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hgen, empiricalAvg_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun col _ ↦ by ring
  linarith

/-- Pointwise identity on the full-column-rank event (`main.tex:1261`):
$\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star = \mathbf{A}^\dagger \mathbf{R}$. -/
theorem ols_error_eq_pseudoinv_mulVec_residual {d b k L N Mtest : ℕ}
    (M : LinearMultistep k) (Λ : Fin b → (Fin d → ℝ) → ℝ)
    (samples : Fin L → Fin N → Fin d → ℝ) (ψ : Fin Mtest → (Fin d → ℝ) → ℝ)
    (ζstar : CoeffIdx d b → ℝ) (Δt : ℝ)
    (hA : Function.Injective (stackedMatrix M Λ samples ψ).mulVec) :
    (stackedMatrix M Λ samples ψ).pinv.mulVec (stackedRhs M samples ψ Δt) - ζstar =
      (stackedMatrix M Λ samples ψ).pinv.mulVec
        (fun r ↦ empiricalDiscreteResidual M (evalDrift Λ ζstar) (evalDiffusion Λ ζstar)
          samples (ψ r.1) Δt r.2) := by
  have hunit : IsUnit ((stackedMatrix M Λ samples ψ)ᵀ * stackedMatrix M Λ samples ψ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective
        (stackedMatrix M Λ samples ψ)).mpr hA
  have hpinv := Matrix.pinv_eq_of_mulVec_injective hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpinv
  have hpinv_mul : (stackedMatrix M Λ samples ψ).pinv * stackedMatrix M Λ samples ψ = 1 := by
    rw [hpinv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  have hb := stackedRhs_eq_residual_add_stackedMatrix_mulVec M Λ samples ψ ζstar Δt
  rw [hb, Matrix.mulVec_add, Matrix.mulVec_mulVec, hpinv_mul,
    Matrix.one_mulVec, add_sub_cancel_right]

end Papers.arxiv_2209_02628
