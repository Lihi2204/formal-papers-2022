module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.AnnealedIdentities
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Papers.arxiv_2212_08462.IncompleteGammaBounds
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Absence of Dust and Isolated Vertex Asymptotics (Proposition 4)

This module formalizes Section 2.3 (Proposition 4 / `\label{Th 3}`) and the concluding proof of
Section 6 of Avena, Garlaschelli, Hazra, and Lalli
(`arXiv:2212.08462`, v3, `RevisedversionOct2024.tex`) for $\mathbf{G}_n(\alpha, \varepsilon_n)$
with $\alpha \in (0, 1)$:

- **Proposition 4, Claim 1 — Case-1 Counterexample and Sharp Repair**:
  - `proposition3_expected_isolated_counterexample_nodust`, `proposition3_expected_isolated_false`:
    the literal asymptotic $\mathbf{E}[N_0] \sim n \mathbf{E}[\mathrm{e}^{-(n-1)\Gamma(1-\alpha)
    \varepsilon_n^\alpha W_1^\alpha}]$ is false for unrestricted $\varepsilon_n$ and even under the
    no-dust assumptions $\varepsilon_n \downarrow 0$ and $\varepsilon_n^\alpha n / \log n \to
    \infty$
    (counterexample at $\alpha = 1/2$, $\varepsilon_n = n^{-1/2}$ where the ratio tends to $0$).
  - `proposition3_expected_isolated_repaired`, `proposition3_expected_isolated_repaired_log_window`:
    sharp repair proving the asymptotic equivalence whenever $n \varepsilon_n \to 0$ and
    $n \varepsilon_n^{2\alpha} \to 0$, and in particular whenever
    $\varepsilon_n \le C (\log n / n)^{1/\alpha}$ (covering both $n^{-1/\alpha}$ and the
    $(\log n / n)^{1/\alpha}$ crossover window).
- **Proposition 4, Claim 2 (`proposition3_no_dust`)**: if $\varepsilon_n \to 0$ and
  $\varepsilon_n^\alpha n / \log n \to +\infty$, then $\mathbf{P}(N_0 = 0) \to 1$.
- **Proposition 4, Claim 3 (`proposition3_critical_isolated_fraction`)**: at
  $\varepsilon_n = n^{-1/\alpha}$,
  $\mathbf{E}[N_0] / n \to \mathbf{E}[\mathrm{e}^{-\Gamma(1-\alpha) W_1^\alpha}] > 0$.
- **Non-vacuity (`standing_hypotheses_nonvacuous`)**: explicit joint witness for all standing,
  critical, log-window, and no-dust hypotheses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `RevisedversionOct2024.tex`: Proposition 4 (`\label{Th 3}`, L415–431) and Section 6
  (`\label{Proof: Th 3}`,
  L1241–1265).

## Formalization notes

- **Proposition 4, Claim 1 (`RevisedversionOct2024.tex:420–422, 1254–1256`) — Case 1
  (repairable)**:
  Claim 1 replaces $\mathbf{E}_{W_1}[p_{12}]$ inside $(n - 1) \log(1 - \mathbf{E}_{W_1}[p_{12}])$
  by its leading term $\Gamma(1 - \alpha) \varepsilon_n^\alpha W_1^\alpha$, omitting the
  second-order quadratic log term $\Theta(n \varepsilon_n^{2\alpha})$ and the subleading
  correction $\Theta(n \varepsilon_n)$. Consequently Claim 1 fails already at $\alpha = 1/2$,
  $\varepsilon_n = n^{-1/2}$ (which satisfies $\varepsilon_n \downarrow 0$ and
  $\varepsilon_n^\alpha n / \log n \to \infty$), and is sharply repaired under
  $n \varepsilon_n \to 0$ and $n \varepsilon_n^{2\alpha} \to 0$.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set
open scoped Topology Finset ENNReal NNReal Asymptotics

/-! ### 1. Analytic Estimates for $\alpha = 1/2$ Counterexample -/

private lemma integral_exp_neg_alpha_pos {α c : ℝ} (hα0 : 0 < α) (hc : 0 ≤ c) :
    0 < ∫ w : ℝ, Real.exp (-c * w ^ α) ∂(paretoMeasure 1 α) := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (integrable_exp_neg_alpha hα0 hc)).mpr ?_
  rw [show Function.support (fun w : ℝ ↦ Real.exp (-c * w ^ α)) = Set.univ from
    Set.eq_univ_iff_forall.mpr fun _ ↦ Real.exp_ne_zero _, measure_univ]
  exact zero_lt_one

private lemma one_sub_le_exp_neg_sub_half_sq {y : ℝ} (hy : 0 ≤ y) :
    1 - y ≤ Real.exp (-(y + y ^ 2 / 2)) := by
  let φ : ℝ → ℝ := fun t ↦ -(Real.exp (t + t ^ 2 / 2) * (1 - t))
  have hderiv : ∀ t : ℝ, HasDerivAt φ (Real.exp (t + t ^ 2 / 2) * t ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      simpa using (hasDerivAt_id' t).fun_add (hsq.div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    convert (h1.exp.mul h2).neg using 1
    ring
  have hmono : Monotone φ := monotone_of_hasDerivAt_nonneg hderiv fun t ↦
    mul_nonneg (Real.exp_pos _).le (sq_nonneg t)
  have hle := hmono hy
  have h0 : φ 0 = -1 := by simp [φ]
  rw [h0] at hle
  have hmul : Real.exp (y + y ^ 2 / 2) * (1 - y) ≤ 1 := by dsimp only [φ] at hle; linarith
  calc 1 - y = Real.exp (-(y + y ^ 2 / 2)) * (Real.exp (y + y ^ 2 / 2) * (1 - y)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(y + y ^ 2 / 2)) * 1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = Real.exp (-(y + y ^ 2 / 2)) := mul_one _

private lemma exp_neg_sub_sq_le_one_sub {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp (-(y + y ^ 2)) ≤ 1 - y := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (t + t ^ 2) * (1 - t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt φ (Real.exp (t + t ^ 2) * (t * (1 - 2 * t))) (Icc 0 (1 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ t + t ^ 2) (1 + 2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_add (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    refine (h1.exp.mul h2).hasDerivWithinAt.congr_deriv ?_
    ring
  have hcont : ContinuousOn φ (Icc (0 : ℝ) (1 / 2)) :=
    (Continuous.continuousOn (by fun_prop : Continuous φ))
  have hmono : MonotoneOn φ (Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2)) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ by
        have ht' := interior_subset ht
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg ht'.1 (by linarith [ht'.2]))
  have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
  have h0 : φ 0 = 1 := by simp [φ]
  rw [h0] at hge
  calc Real.exp (-(y + y ^ 2)) ≤ Real.exp (-(y + y ^ 2)) * φ y :=
        le_mul_of_one_le_right (Real.exp_pos _).le hge
    _ = 1 - y := by
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

private lemma condEdgeProb_half_ge {x : ℝ} (hx : 0 < x) :
    √π * √x - x ≤ condEdgeProb (1 / 2) x := by
  have hid := integral_pareto_edgeConnProb_eq (α := 1 / 2) (by norm_num) hx
  rw [← condEdgeProb_eq, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hid
  have hgam := Real.upperIncompleteGamma_eq_gamma_sub (by norm_num : (0 : ℝ) < 1 / 2) x
  rw [Real.Gamma_one_half_eq, TauCeti.lowerIncompleteGamma_eq_integral hx.le,
    show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num] at hgam
  have h1exp : 1 - Real.exp (-x) = ∫ z in (0 : ℝ)..x, Real.exp (-z) := by
    have hF : ∀ z ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-z)) z := fun z _ ↦ by
      have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) z := by
        simpa only [zero_sub] using (hasDerivAt_const z (0 : ℝ)).fun_sub (hasDerivAt_id' z)
      convert hneg.exp.neg using 1
      ring
    have hint : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-z)) volume 0 x :=
      (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
    simp only [neg_zero, Real.exp_zero] at h
    rw [h]
    ring
  have hint_rpow : IntervalIntegrable (fun z : ℝ ↦ z ^ (-1 / 2 : ℝ)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
  have hint_low :
      IntervalIntegrable (fun z : ℝ ↦ z ^ (-1 / 2 : ℝ) * Real.exp (-z)) volume 0 x :=
    hint_rpow.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn
  have hint_exp : IntervalIntegrable (fun z : ℝ ↦ Real.exp (-z)) volume 0 x :=
    (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 x
  have hint_lhs :
      IntervalIntegrable (fun z : ℝ ↦ (√x * z ^ (-1 / 2 : ℝ) - 1) * Real.exp (-z)) volume 0 x :=
    (hint_rpow.const_mul √x |>.sub intervalIntegrable_const).mul_continuousOn
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hint_rhs :
      IntervalIntegrable (fun z : ℝ ↦ √x * z ^ (-1 / 2 : ℝ) - 1) volume 0 x :=
    (hint_rpow.const_mul √x).sub intervalIntegrable_const
  have hmono :
      ∫ z in (0 : ℝ)..x, (√x * z ^ (-1 / 2 : ℝ) - 1) * Real.exp (-z) ≤
        ∫ z in (0 : ℝ)..x, (√x * z ^ (-1 / 2 : ℝ) - 1) := by
    refine intervalIntegral.integral_mono_on hx.le hint_lhs hint_rhs fun z hz ↦ ?_
    rcases hz.1.eq_or_lt with rfl | hz0
    · simp only [Real.zero_rpow (by norm_num : (-1 / 2 : ℝ) ≠ 0), mul_zero, zero_sub,
        neg_zero, Real.exp_zero, mul_one, le_rfl]
    · have hzx : x ^ (-1 / 2 : ℝ) ≤ z ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hz0 hz.2 (by norm_num)
      have hsq_inv : √x * x ^ (-1 / 2 : ℝ) = 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show (1 / 2 + -1 / 2 : ℝ) = 0 by norm_num,
          Real.rpow_zero]
      have hnn : 0 ≤ √x * z ^ (-1 / 2 : ℝ) - 1 := by
        have hmul : 1 ≤ √x * z ^ (-1 / 2 : ℝ) := by
          calc (1 : ℝ) = √x * x ^ (-1 / 2 : ℝ) := hsq_inv.symm
            _ ≤ √x * z ^ (-1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hzx (Real.sqrt_nonneg _)
        linarith
      exact mul_le_of_le_one_right hnn (Real.exp_le_one_iff.mpr (by linarith))
  have hlhs_eq :
      ∫ z in (0 : ℝ)..x, (√x * z ^ (-1 / 2 : ℝ) - 1) * Real.exp (-z) =
        √x * (∫ z in (0 : ℝ)..x, z ^ (-1 / 2 : ℝ) * Real.exp (-z)) - (1 - Real.exp (-x)) := by
    have hrew : (fun z : ℝ ↦ (√x * z ^ (-1 / 2 : ℝ) - 1) * Real.exp (-z)) =
        fun z : ℝ ↦ √x * (z ^ (-1 / 2 : ℝ) * Real.exp (-z)) - Real.exp (-z) := by
      ext z; ring
    rw [hrew, intervalIntegral.integral_sub (hint_low.const_mul √x) hint_exp,
      intervalIntegral.integral_const_mul, h1exp]
  have hrhs_eq : ∫ z in (0 : ℝ)..x, (√x * z ^ (-1 / 2 : ℝ) - 1) = x := by
    rw [intervalIntegral.integral_sub (hint_rpow.const_mul √x) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
      Real.zero_rpow (by norm_num), sub_zero, show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    have hsq : √x * √x = x := Real.mul_self_sqrt hx.le
    calc √x * (√x / (1 / 2)) - x = 2 * (√x * √x) - x := by ring
      _ = 2 * x - x := by rw [hsq]
      _ = x := by ring
  rw [hlhs_eq, hrhs_eq] at hmono
  rw [hid, hgam]
  linarith

private lemma condEdgeProb_half_small_bound {x : ℝ} (hx0 : 0 < x) (hx_le : x ≤ 1 / 25) :
    1 - condEdgeProb (1 / 2) x ≤ Real.exp (-(√π * √x + (1 / 5) * x)) := by
  have hge := condEdgeProb_half_ge hx0
  have hsqrt_x : √x ≤ 1 / 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hpi_gt : 3.14 < π := Real.pi_gt_d2
  have hpi_lt : π < 3.15 := Real.pi_lt_d2
  have hsqrt_pi_gt : 1 < √π := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hp_low_nn : 0 ≤ √π * √x - x := by
    have hmul : √x ≤ √π * √x := le_mul_of_one_le_left (Real.sqrt_nonneg _) hsqrt_pi_gt.le
    have hx_le_sqrt : x ≤ √x := by
      calc x = √x * √x := (Real.mul_self_sqrt hx0.le).symm
        _ ≤ 1 * √x := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        _ = √x := one_mul _
    linarith
  have hp_ge : 0 ≤ condEdgeProb (1 / 2) x := (condEdgeProb_mem_Icc (by norm_num) hx0.le).1
  have h1 := one_sub_le_exp_neg_sub_half_sq hp_ge
  have hsq_ge : (√π * √x - x) ^ 2 ≤ (condEdgeProb (1 / 2) x) ^ 2 :=
    pow_le_pow_left₀ hp_low_nn hge 2
  have hprod_lt : √π * √x ≤ 9 / 25 := by
    have hsq : (√π * √x) ^ 2 ≤ (9 / 25 : ℝ) ^ 2 := by
      calc (√π * √x) ^ 2 = π * x := by rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hx0.le]
        _ ≤ 3.15 * (1 / 25) := by nlinarith
        _ ≤ (9 / 25 : ℝ) ^ 2 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hsq
  have hquad : √π * √x + (1 / 5) * x ≤
      condEdgeProb (1 / 2) x + (condEdgeProb (1 / 2) x) ^ 2 / 2 := by
    have h1' : (√π * √x - x) + (√π * √x - x) ^ 2 / 2 ≤
        condEdgeProb (1 / 2) x + (condEdgeProb (1 / 2) x) ^ 2 / 2 := by linarith
    have h2' : √π * √x + (1 / 5) * x ≤ (√π * √x - x) + (√π * √x - x) ^ 2 / 2 := by
      have hsq_pi : √π ^ 2 = π := Real.sq_sqrt (by linarith)
      have hsq_x : √x ^ 2 = x := Real.sq_sqrt hx0.le
      have hid : (√π * √x - x) + (√π * √x - x) ^ 2 / 2 - (√π * √x + (1 / 5) * x) =
          x * (π / 2 - 6 / 5 - √π * √x + x / 2) := by
        calc (√π * √x - x) + (√π * √x - x) ^ 2 / 2 - (√π * √x + (1 / 5) * x)
            = (√π ^ 2 * √x ^ 2) / 2 - (6 / 5) * x - x * (√π * √x) + x ^ 2 / 2 := by ring
          _ = (π * x) / 2 - (6 / 5) * x - x * (√π * √x) + x ^ 2 / 2 := by rw [hsq_pi, hsq_x]
          _ = x * (π / 2 - 6 / 5 - √π * √x + x / 2) := by ring
      have hcoeff : 0 ≤ π / 2 - 6 / 5 - √π * √x + x / 2 := by linarith
      nlinarith
    exact h2'.trans h1'
  exact h1.trans (Real.exp_le_exp.mpr (by linarith))

private lemma condEdgeProb_half_large_bound {x : ℝ} (hx : 1 / 25 < x) :
    1 - condEdgeProb (1 / 2) x ≤ 3 / 4 := by
  have hmono := condEdgeProb_mono_nonneg (α := 1 / 2) (by norm_num) (by norm_num) hx.le
  have hge := condEdgeProb_half_ge (x := 1 / 25) (by norm_num)
  have hpi : 3 < π := Real.pi_gt_three
  have hsqrt_pi : 3 / 2 < √π := Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hsqrt_25 : √(1 / 25 : ℝ) = 1 / 5 := by
    rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt_25] at hge
  linarith

/-! ### 2. Proposition 4, Claim 1: No-Dust Counterexample and Refutation -/

/-- Explicit counterexample in the no-dust regime showing the failure of the naive expected
isolated-vertex asymptotic: for $\alpha = 1/2$ and $\varepsilon_n = n^{-1/2}$, all no-dust
conditions ($\varepsilon_n > 0$ eventually, $\varepsilon_n \to 0$, and
$\varepsilon_n^\alpha n / \log n \to \infty$) hold, while the ratio of the expected isolated
vertex count $\mathbf{E}[N_0]$ to
$n \mathbf{E}[\mathrm{e}^{-(n-1)\Gamma(1-\alpha)\varepsilon_n^\alpha W^\alpha}]$
($W \sim \mathrm{Pareto}(1, \alpha)$) converges to $0$. -/
theorem proposition3_expected_isolated_counterexample_nodust :
    let α : ℝ := 1 / 2
    let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / 2 : ℝ)
    (∀ᶠ n : ℕ in atTop, 0 < ε n) ∧
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦
        (∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) /
          ((n : ℝ) * ∫ w : ℝ, Real.exp
            (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
            ∂(paretoMeasure 1 α))) atTop (𝓝 0) := by
  intro α ε
  have hα0 : 0 < α := by norm_num
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact h0.congr fun n ↦ by simp only [ε, neg_div]
  have hnodust : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hlo : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (3 / 4 : ℝ) :=
      isLittleO_log_rpow_atTop (by norm_num)
    have hdiv : Tendsto (fun x : ℝ ↦ x ^ (3 / 4 : ℝ) / Real.log x) atTop atTop := by
      have hinv := hlo.tendsto_div_nhds_zero
      have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x ^ (3 / 4 : ℝ) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _)
      have hlim := tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos)
      refine hlim.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun x _ ↦ ?_)
      simp only [Function.comp_apply, inv_div]
    have hcomp := hdiv.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply, ε, α]
    have hpow : ((n : ℝ) ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc ((n : ℝ) ^ (-1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * (n : ℝ)
          = (n : ℝ) ^ ((-1 / 2 : ℝ) * (1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
            rw [← Real.rpow_mul hn0.le, Real.rpow_one]
        _ = (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hn0]; congr 1; norm_num
    rw [hpow]
  refine ⟨hε_pos, hε_lim, hnodust, ?_⟩
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hae1 : ∀ᵐ w ∂μ, 1 ≤ w := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have hterm1_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5)) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5)
        atTop atTop := by
      have h12 : Tendsto (fun n : ℕ ↦ (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
      refine tendsto_atTop_mono' _ ((eventually_ge_atTop 2).mono fun n hn ↦ ?_) h12
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hinv : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hn0, show (1 / 2 + -1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
      have hhalf : (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      have hrew : (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) =
          ((n : ℝ) / 2) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5 := by
        calc (1 / 10 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)
            = ((n : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ))) / 10 := by
              rw [hinv, mul_one]; ring
          _ = (((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / 2) *
                (n : ℝ) ^ (-1 / 2 : ℝ) / 5 := by ring
          _ = ((n : ℝ) / 2) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5 := by rw [← hhalf]
      rw [hrew]
      have := mul_le_mul_of_nonneg_right hn1_ge (Real.rpow_nonneg hn0.le (-1 / 2 : ℝ))
      linarith
    have hneg := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hexp_lim)
    refine hneg.congr fun n ↦ by dsimp only [Function.comp_apply]; congr 1; ring
  have hterm2_lim : Tendsto (fun n : ℕ ↦
      2 * (3 / 4 : ℝ) ^ (n - 1) * Real.exp (2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    let c₀ : ℝ := Real.log (4 / 3)
    have hc₀ : 0 < c₀ := Real.log_pos (by norm_num)
    have hpow_exp : ∀ m : ℕ, (3 / 4 : ℝ) ^ m = Real.exp (-c₀ * m) := fun m ↦ by
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4 / 3), ← Real.exp_neg]
      congr 1; dsimp only [c₀]; ring
    have hexp_lim : Tendsto (fun n : ℕ ↦
        (c₀ - 2 * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) * ((n - 1 : ℕ) : ℝ)) atTop atTop := by
      have hcoeff : Tendsto (fun n : ℕ ↦ c₀ - 2 * √π * (n : ℝ) ^ (-1 / 4 : ℝ))
          atTop (𝓝 c₀) := by
        have hpow0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
        simpa using tendsto_const_nhds.sub ((hpow0.congr fun n ↦ by simp [neg_div]).const_mul
          (2 * √π))
      have hm_lim : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
      exact Tendsto.pos_mul_atTop hc₀ hcoeff hm_lim
    have h0 := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hexp_lim)).const_mul 2
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    dsimp only [Function.comp_apply]
    calc 2 * Real.exp (-((c₀ - 2 * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) * ((n - 1 : ℕ) : ℝ)))
        = 2 * Real.exp (-c₀ * ((n - 1 : ℕ) : ℝ) +
            2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) := by congr 2; ring
      _ = 2 * (Real.exp (-c₀ * ((n - 1 : ℕ) : ℝ)) *
            Real.exp (2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ))) := by rw [Real.exp_add]
      _ = 2 * (3 / 4 : ℝ) ^ (n - 1) *
            Real.exp (2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) := by
          rw [hpow_exp]; ring
  have hsum_lim : Tendsto (fun n : ℕ ↦
      Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) +
        2 * (3 / 4 : ℝ) ^ (n - 1) *
          Real.exp (2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa only [add_zero] using hterm1_lim.add hterm2_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hnum_nn : 0 ≤ ∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n)) :=
      integral_nonneg fun G ↦ Nat.cast_nonneg _
    have hden_nn : 0 ≤ (n : ℝ) * ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α) ∂μ :=
      mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    exact div_nonneg hnum_nn hden_nn
  · filter_upwards [eventually_ge_atTop 2] with n _
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hεn_pos : 0 < ε n := Real.rpow_pos_of_pos hn0 _
    let M : ℝ := (n : ℝ) ^ (1 / 2 : ℝ) / 25
    let F_n : ℝ → ℝ := fun w ↦ (1 - condEdgeProb α (ε n * w)) ^ (n - 1)
    let G_n : ℝ → ℝ := fun w ↦
      Real.exp (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
    have hF_int : Integrable F_n μ := integrable_condEdgeProb_pow hα0 hεn_pos.le (n - 1)
    have hG_int : Integrable G_n μ := by
      have hrew : G_n = fun w : ℝ ↦
          Real.exp (-(((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α) * w ^ α) := by
        ext w; dsimp only [G_n]; ring_nf
      rw [hrew]
      exact integrable_exp_neg_alpha hα0 (by positivity)
    have hG_rew : ∀ w : ℝ, 1 ≤ w →
        G_n w = Real.exp (-((n - 1 : ℕ) : ℝ) * √π * √(ε n * w)) := fun w _ ↦ by
      dsimp only [G_n, α]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        mul_assoc (-((n - 1 : ℕ) : ℝ) * √π) √(ε n) √w, ← Real.sqrt_mul hεn_pos.le]
    have hden_low :
        (1 / 2 : ℝ) * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) ≤
          ∫ w : ℝ, G_n w ∂μ := by
      have hset : ∫ w in Iic (4 : ℝ), G_n w ∂μ ≤ ∫ w : ℝ, G_n w ∂μ :=
        setIntegral_le_integral hG_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      have hμ_4 : μ.real (Iic (4 : ℝ)) = 1 / 2 := by
        rw [paretoMeasure_real_Iic_eq hα0 (by norm_num)]
        have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        dsimp only [α]
        rw [show -(1 / 2 : ℝ) = -(1 / 2 : ℝ) by rfl, h4]; ring
      have hlow_on : ∫ _w in Iic (4 : ℝ),
          Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) ∂μ ≤
          ∫ w in Iic (4 : ℝ), G_n w ∂μ := by
        refine integral_mono_ae (integrableOn_const (hs := measure_ne_top μ _))
          hG_int.integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae1] with w hw4 hw1
        rw [hG_rew w hw1, Real.exp_le_exp]
        have hsqrt_4 : √w ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Set.mem_Iic.mp hw4]⟩
        have hε_sqrt : √(ε n) = (n : ℝ) ^ (-1 / 4 : ℝ) := by
          dsimp only [ε]
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le]
          congr 1; norm_num
        rw [Real.sqrt_mul hεn_pos.le, hε_sqrt]
        have hnn : 0 ≤ ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ) := by positivity
        nlinarith
      rw [setIntegral_const, smul_eq_mul, hμ_4] at hlow_on
      exact hlow_on.trans hset
    have hden_pos : 0 < ∫ w : ℝ, G_n w ∂μ := lt_of_lt_of_le (by positivity) hden_low
    have hsplit_F :
        ∫ w : ℝ, F_n w ∂μ = (∫ w in Iic M, F_n w ∂μ) + ∫ w in Ioi M, F_n w ∂μ := by
      have hu := setIntegral_union (Set.Iic_disjoint_Ioi (le_refl M)) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn
      rwa [Iic_union_Ioi, setIntegral_univ] at hu
    have hM_mul : ε n * M = 1 / 25 := by
      dsimp only [ε, M]
      have hinv : (n : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hn0, show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero]
      calc (n : ℝ) ^ (-1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) / 25)
          = ((n : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) / 25 := by ring
        _ = 1 / 25 := by rw [hinv]
    have hpart1 :
        ∫ w in Iic M, F_n w ∂μ ≤
          Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) * ∫ w : ℝ, G_n w ∂μ := by
      have hle_on : ∫ w in Iic M, F_n w ∂μ ≤
          ∫ w in Iic M, Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) * G_n w ∂μ := by
        refine integral_mono_ae hF_int.integrableOn (hG_int.const_mul _).integrableOn ?_
        filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae1] with w hwM hw1
        have hxw_pos : 0 < ε n * w := mul_pos hεn_pos (zero_lt_one.trans_le hw1)
        have hxw_le : ε n * w ≤ 1 / 25 :=
          (mul_le_mul_of_nonneg_left (Set.mem_Iic.mp hwM) hεn_pos.le).trans_eq hM_mul
        have hbase := condEdgeProb_half_small_bound hxw_pos hxw_le
        have hp_mem := condEdgeProb_mem_Icc hα0 hxw_pos.le
        have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp_mem.2) hbase (n - 1)
        rw [← Real.exp_nat_mul] at hpow
        have hxw_ge : (n : ℝ) ^ (-1 / 2 : ℝ) ≤ ε n * w :=
          le_mul_of_one_le_right (Real.rpow_nonneg hn0.le _) hw1
        calc F_n w = (1 - condEdgeProb (1 / 2) (ε n * w)) ^ (n - 1) := rfl
          _ ≤ Real.exp (((n - 1 : ℕ) : ℝ) * -(√π * √(ε n * w) + (1 / 5) * (ε n * w))) := hpow
          _ ≤ Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5 +
                -((n - 1 : ℕ) : ℝ) * √π * √(ε n * w)) := by
              rw [Real.exp_le_exp]
              have hm_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
              nlinarith
          _ = Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) * G_n w := by
              rw [Real.exp_add, hG_rew w hw1]
      calc ∫ w in Iic M, F_n w ∂μ
          ≤ ∫ w in Iic M, Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) * G_n w ∂μ :=
            hle_on
        _ = Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) *
              ∫ w in Iic M, G_n w ∂μ := integral_const_mul _ _
        _ ≤ Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) *
              ∫ w : ℝ, G_n w ∂μ := mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hG_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
                (Real.exp_pos _).le
    have hpart2 : ∫ w in Ioi M, F_n w ∂μ ≤ (3 / 4 : ℝ) ^ (n - 1) := by
      have hle_on : ∫ w in Ioi M, F_n w ∂μ ≤ ∫ _w in Ioi M, (3 / 4 : ℝ) ^ (n - 1) ∂μ := by
        refine integral_mono_ae hF_int.integrableOn
          (integrableOn_const (hs := measure_ne_top μ _)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hwM : M < w)
        have hxw_gt : 1 / 25 < ε n * w := hM_mul.symm ▸ mul_lt_mul_of_pos_left hwM hεn_pos
        have hbase := condEdgeProb_half_large_bound hxw_gt
        have hp_mem := condEdgeProb_mem_Icc hα0 (by linarith : 0 ≤ ε n * w)
        exact pow_le_pow_left₀ (sub_nonneg.mpr hp_mem.2) hbase (n - 1)
      calc ∫ w in Ioi M, F_n w ∂μ
          ≤ ∫ _w in Ioi M, (3 / 4 : ℝ) ^ (n - 1) ∂μ := hle_on
        _ = μ.real (Ioi M) * (3 / 4 : ℝ) ^ (n - 1) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ 1 * (3 / 4 : ℝ) ^ (n - 1) :=
            mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
        _ = (3 / 4 : ℝ) ^ (n - 1) := one_mul _
    rw [isolated_expectation_eq hα0 hεn_pos.le, mul_div_mul_left _ _ hn0.ne']
    change (∫ w : ℝ, F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) ≤ _
    have hdiv1 : (∫ w in Iic M, F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) ≤
        Real.exp (-((n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) / 5) :=
      (div_le_iff₀ hden_pos).mpr hpart1
    have hdiv2 : (∫ w in Ioi M, F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) ≤
        2 * (3 / 4 : ℝ) ^ (n - 1) *
          Real.exp (2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) := by
      calc (∫ w in Ioi M, F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ)
          ≤ (3 / 4 : ℝ) ^ (n - 1) /
              ((1 / 2 : ℝ) * Real.exp (-2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ))) :=
            div_le_div₀ (by positivity) hpart2 (by positivity) hden_low
        _ = 2 * (3 / 4 : ℝ) ^ (n - 1) *
              Real.exp (2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) := by
            rw [show (-2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) =
              -(2 * ((n - 1 : ℕ) : ℝ) * √π * (n : ℝ) ^ (-1 / 4 : ℝ)) by ring, Real.exp_neg]
            field_simp
    rw [hsplit_F, add_div]
    exact add_le_add hdiv1 hdiv2

/-- Refutation of the unrestricted expected isolated-vertex asymptotic: the asymptotic
equivalence
$\mathbf{E}[N_0] \sim n \mathbf{E}[\mathrm{e}^{-(n-1)\Gamma(1-\alpha)\varepsilon_n^\alpha
W^\alpha}]$ ($W \sim \mathrm{Pareto}(1, \alpha)$) fails in general, even under the no-dust
hypotheses $\varepsilon_n > 0$ for all $n$, $\varepsilon_n \to 0$, and
$\varepsilon_n^\alpha n / \log n \to \infty$. -/
theorem proposition3_expected_isolated_false :
    ¬ (∀ {α : ℝ}, 0 < α → α < 1 → ∀ {ε : ℕ → ℝ}, (∀ n, 0 < ε n) →
      Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n ↦ (ε n) ^ α * (n : ℝ) / Real.log n) atTop atTop →
      (fun n ↦ ∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) ~[atTop]
        (fun n ↦ (n : ℝ) * ∫ w, Real.exp
          (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
          ∂(paretoMeasure 1 α))) := by
  intro h
  let α : ℝ := 1 / 2
  let ε : ℕ → ℝ := fun n ↦ ((max n 1 : ℕ) : ℝ) ^ (-1 / 2 : ℝ)
  let ε₀ : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / 2 : ℝ)
  obtain ⟨_, hε₀_lim, hε₀_nodust, hratio0⟩ := proposition3_expected_isolated_counterexample_nodust
  have heq : ε =ᶠ[atTop] ε₀ :=
    (eventually_ge_atTop 1).mono fun n hn ↦ by simp only [ε, ε₀, max_eq_left hn]
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1))) _
  have hε_lim : Tendsto ε atTop (𝓝 0) := hε₀_lim.congr' heq.symm
  have hε_nodust : Tendsto (fun n ↦ (ε n) ^ α * (n : ℝ) / Real.log n) atTop atTop :=
    hε₀_nodust.congr' (heq.mono fun n hn ↦ by dsimp only; rw [hn])
  have hequiv := h (by norm_num : 0 < α) (by norm_num : α < 1) hε_pos hε_lim hε_nodust
  have hden_ne : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
        ∂(paretoMeasure 1 α) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_int_pos : 0 < ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
        ∂(paretoMeasure 1 α) := by
      have hrew : (fun w : ℝ ↦ Real.exp
          (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)) =
          fun w : ℝ ↦ Real.exp
            (-(((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α) * w ^ α) := by
        ext w; ring_nf
      rw [hrew]
      exact integral_exp_neg_alpha_pos (by norm_num) (by positivity)
    exact (mul_pos hn0 h_int_pos).ne'
  have hratio1 := (Asymptotics.isEquivalent_iff_tendsto_one hden_ne).mp hequiv
  have hratio0' : Tendsto (fun n : ℕ ↦
      (∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) /
        ((n : ℝ) * ∫ w : ℝ, Real.exp
          (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
          ∂(paretoMeasure 1 α))) atTop (𝓝 0) :=
    hratio0.congr' (heq.mono fun n hn ↦ by dsimp only; rw [hn])
  exact zero_ne_one (tendsto_nhds_unique hratio0' hratio1)

/-! ### 3. Sharp Repair for Claim 1 (`proposition3_expected_isolated_repaired`) -/

private lemma good_interval_bounds {α ε M δ_lo δ_up : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε : 0 < ε) (m : ℕ)
    (hsmall : (1 + Real.Gamma (1 - α)) * (M * ε) ^ α ≤ 1 / 2)
    (hδlo : (m : ℝ) * (ε * M) +
      (1 + Real.Gamma (1 - α)) ^ 2 * (M ^ (2 * α) * ((m : ℝ) * ε ^ (2 * α))) ≤ δ_lo)
    (hδup : (m : ℝ) * (ε * M / (1 - α)) ≤ δ_up) :
    let lam : ℝ := (m : ℝ) * Real.Gamma (1 - α) * ε ^ α
    Real.exp (-δ_lo) * ∫ w in Iic M, Real.exp (-lam * w ^ α) ∂(paretoMeasure 1 α) ≤
        ∫ w in Iic M, (1 - condEdgeProb α (ε * w)) ^ m ∂(paretoMeasure 1 α) ∧
      ∫ w in Iic M, (1 - condEdgeProb α (ε * w)) ^ m ∂(paretoMeasure 1 α) ≤
        Real.exp δ_up * ∫ w in Iic M, Real.exp (-lam * w ^ α) ∂(paretoMeasure 1 α) := by
  intro lam
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hae1 : ∀ᵐ w ∂μ, 1 ≤ w := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have hlam_nn : 0 ≤ lam := mul_nonneg (mul_nonneg (Nat.cast_nonneg m)
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le) (Real.rpow_nonneg hε.le _)
  have hF_int : Integrable (fun w : ℝ ↦ (1 - condEdgeProb α (ε * w)) ^ m) μ :=
    integrable_condEdgeProb_pow hα0 hε.le m
  have hG_int : Integrable (fun w : ℝ ↦ Real.exp (-lam * w ^ α)) μ :=
    integrable_exp_neg_alpha hα0 hlam_nn
  constructor
  · rw [← integral_const_mul]
    refine integral_mono_ae ((hG_int.const_mul _).integrableOn) hF_int.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae1] with w hwM hw1
    have hwM' : w ≤ M := Set.mem_Iic.mp hwM
    have hw_pos : 0 < w := zero_lt_one.trans_le hw1
    have hxw_pos : 0 < ε * w := mul_pos hε hw_pos
    have hxw_le : ε * w ≤ M * ε := by nlinarith
    have hp_mem := condEdgeProb_mem_Icc hα0 hxw_pos.le
    have hp_le_ub : condEdgeProb α (ε * w) ≤ (1 + Real.Gamma (1 - α)) * (ε * w) ^ α :=
      condEdgeProb_le_mul_rpow hα0 hα1 hxw_pos
    have hp_le_half : condEdgeProb α (ε * w) ≤ 1 / 2 := by
      have hpow : (ε * w) ^ α ≤ (M * ε) ^ α := Real.rpow_le_rpow hxw_pos.le hxw_le hα0.le
      calc condEdgeProb α (ε * w) ≤ (1 + Real.Gamma (1 - α)) * (ε * w) ^ α := hp_le_ub
        _ ≤ (1 + Real.Gamma (1 - α)) * (M * ε) ^ α := by gcongr
        _ ≤ 1 / 2 := hsmall
    have hpow_ge := pow_le_pow_left₀ (Real.exp_pos _).le
      (exp_neg_sub_sq_le_one_sub hp_mem.1 hp_le_half) m
    rw [← Real.exp_nat_mul] at hpow_ge
    have hsub_ub := (condEdgeProb_sub_gamma_bounds hα0 hα1 hxw_pos).2
    have hwα_le : w ^ (2 * α) ≤ M ^ (2 * α) :=
      Real.rpow_le_rpow hw_pos.le hwM' (by positivity)
    have hp_sq_bound : (m : ℝ) * (condEdgeProb α (ε * w)) ^ 2 ≤
        (1 + Real.Gamma (1 - α)) ^ 2 * (M ^ (2 * α) * ((m : ℝ) * ε ^ (2 * α))) := by
      have hsq1 : (condEdgeProb α (ε * w)) ^ 2 ≤
          ((1 + Real.Gamma (1 - α)) * (ε * w) ^ α) ^ 2 :=
        pow_le_pow_left₀ hp_mem.1 hp_le_ub 2
      have hsq2 : ((ε * w) ^ α) ^ 2 = ε ^ (2 * α) * w ^ (2 * α) := by
        rw [Real.mul_rpow hε.le hw_pos.le, mul_pow, ← Real.rpow_natCast (ε ^ α) 2,
          ← Real.rpow_natCast (w ^ α) 2, ← Real.rpow_mul hε.le, ← Real.rpow_mul hw_pos.le]
        push_cast; ring_nf
      calc (m : ℝ) * (condEdgeProb α (ε * w)) ^ 2
          ≤ (m : ℝ) * ((1 + Real.Gamma (1 - α)) ^ 2 * (ε ^ (2 * α) * w ^ (2 * α))) := by
            rw [← hsq2, ← mul_pow]; exact mul_le_mul_of_nonneg_left hsq1 (Nat.cast_nonneg m)
        _ ≤ (m : ℝ) * ((1 + Real.Gamma (1 - α)) ^ 2 * (ε ^ (2 * α) * M ^ (2 * α))) := by gcongr
        _ = (1 + Real.Gamma (1 - α)) ^ 2 * (M ^ (2 * α) * ((m : ℝ) * ε ^ (2 * α))) := by ring
    have hlin_bound : (m : ℝ) * (ε * w) ≤ (m : ℝ) * (ε * M) := by gcongr
    have hmul_xw : (ε * w) ^ α = ε ^ α * w ^ α := Real.mul_rpow hε.le hw_pos.le
    calc Real.exp (-δ_lo) * Real.exp (-lam * w ^ α) = Real.exp (-δ_lo + -lam * w ^ α) := by
          rw [Real.exp_add]
      _ ≤ Real.exp ((m : ℝ) * -(condEdgeProb α (ε * w) + (condEdgeProb α (ε * w)) ^ 2)) := by
          rw [Real.exp_le_exp]
          dsimp only [lam]
          rw [hmul_xw] at hsub_ub
          nlinarith
      _ ≤ (1 - condEdgeProb α (ε * w)) ^ m := hpow_ge
  · rw [← integral_const_mul]
    refine integral_mono_ae hF_int.integrableOn ((hG_int.const_mul _).integrableOn) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae hae1] with w hwM hw1
    have hwM' : w ≤ M := Set.mem_Iic.mp hwM
    have hw_pos : 0 < w := zero_lt_one.trans_le hw1
    have hxw_pos : 0 < ε * w := mul_pos hε hw_pos
    have hp_mem := condEdgeProb_mem_Icc hα0 hxw_pos.le
    have h1_le : 1 - condEdgeProb α (ε * w) ≤ Real.exp (-condEdgeProb α (ε * w)) := by
      linarith [Real.add_one_le_exp (-condEdgeProb α (ε * w))]
    have hpow_le := pow_le_pow_left₀ (sub_nonneg.mpr hp_mem.2) h1_le m
    rw [← Real.exp_nat_mul] at hpow_le
    have hsub_lb := (condEdgeProb_sub_gamma_bounds hα0 hα1 hxw_pos).1
    have hlin_bound : (m : ℝ) * (ε * w / (1 - α)) ≤ δ_up := by
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      calc (m : ℝ) * (ε * w / (1 - α)) ≤ (m : ℝ) * (ε * M / (1 - α)) := by gcongr
        _ ≤ δ_up := hδup
    have hmul_xw : (ε * w) ^ α = ε ^ α * w ^ α := Real.mul_rpow hε.le hw_pos.le
    calc (1 - condEdgeProb α (ε * w)) ^ m
        ≤ Real.exp ((m : ℝ) * -condEdgeProb α (ε * w)) := hpow_le
      _ ≤ Real.exp (δ_up + -lam * w ^ α) := by
          rw [Real.exp_le_exp]
          dsimp only [lam]
          rw [hmul_xw] at hsub_lb
          have : -((ε * w) / (1 - α)) ≤ condEdgeProb α (ε * w) -
              Real.Gamma (1 - α) * (ε ^ α * w ^ α) := by
            simpa [neg_div] using hsub_lb
          nlinarith
      _ = Real.exp δ_up * Real.exp (-lam * w ^ α) := by rw [Real.exp_add]

/-- Asymptotic formula for the expected number of isolated vertices in the sparse regime: if
$\alpha \in (0, 1)$, $\varepsilon_n > 0$ eventually, $n \varepsilon_n \to 0$, and
$n \varepsilon_n^{2\alpha} \to 0$, then for $W \sim \mathrm{Pareto}(1, \alpha)$,
$$\mathbf{E}[N_0] \sim n \mathbf{E}\!\left[\mathrm{e}^{-(n-1)\Gamma(1-\alpha)
\varepsilon_n^\alpha W^\alpha}\right].$$ -/
theorem proposition3_expected_isolated_repaired {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n)
    (hε_n : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop (𝓝 0))
    (hε_2α : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ (2 * α)) atTop (𝓝 0)) :
    (fun n : ℕ ↦ ∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
        ∂(paretoMeasure 1 α)) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hae1 : ∀ᵐ w ∂μ, 1 ≤ w := TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hden_ne : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α) ∂μ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, hε_pos] with n hn _
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_int_pos : 0 < ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α) ∂μ := by
      have hrew : (fun w : ℝ ↦ Real.exp
          (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)) =
          fun w : ℝ ↦ Real.exp
            (-(((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α) * w ^ α) := by
        ext w; ring_nf
      rw [hrew]
      exact integral_exp_neg_alpha_pos hα0 (by positivity)
    exact (mul_pos hn0 h_int_pos).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hden_ne]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) * ((n : ℝ) * ε n)) atTop (𝓝 (0 * 0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hε_n
    rw [zero_mul] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  let u : ℕ → ℝ := fun n ↦
    max (|(n : ℝ) * ε n|) (max (|(n : ℝ) * (ε n) ^ (2 * α)| ^ (1 / (2 * α))) (|ε n|))
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ |(n : ℝ) * ε n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hε_n.abs
    have h2 : Tendsto (fun n : ℕ ↦ |(n : ℝ) * (ε n) ^ (2 * α)| ^ (1 / (2 * α))) atTop (𝓝 0) := by
      have habs : Tendsto (fun n : ℕ ↦ |(n : ℝ) * (ε n) ^ (2 * α)|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hε_2α.abs
      have hr : Tendsto (fun y : ℝ ↦ y ^ (1 / (2 * α))) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / (2 * α)))) :=
        (Real.continuousAt_rpow_const 0 (1 / (2 * α)) (Or.inr (by positivity))).tendsto
      rw [Real.zero_rpow (by positivity)] at hr
      exact hr.comp habs
    have h3 : Tendsto (fun n : ℕ ↦ |ε n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hε_lim.abs
    simpa only [max_self] using h1.max (h2.max h3)
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := by
    filter_upwards [eventually_ge_atTop 1, hε_pos] with n _ hεn
    exact lt_of_lt_of_le (abs_pos.mpr hεn.ne') ((le_max_right _ _).trans (le_max_right _ _))
  let M : ℕ → ℝ := fun n ↦ (u n) ^ (-1 / 2 : ℝ)
  have hM_top : Tendsto M atTop atTop := by
    have hgt : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hu_lim, hu_pos⟩
    exact (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 / 2 : ℝ) < 0)).comp hgt
  have hM_nε : Tendsto (fun n : ℕ ↦ M n * ((n : ℝ) * ε n)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (u n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ (u n) ^ (1 / 2 : ℝ)) atTop (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) := by
        simpa only [Function.comp_def] using
          (Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto.comp hu_lim
      rwa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hu_pos, hε_pos] with n hun hεn
      exact mul_nonneg (Real.rpow_nonneg hun.le _) (mul_nonneg (Nat.cast_nonneg n) hεn.le)
    · filter_upwards [hu_pos, hε_pos] with n hun hεn
      have hle_u : (n : ℝ) * ε n ≤ u n := (le_abs_self _).trans (le_max_left _ _)
      calc M n * ((n : ℝ) * ε n) ≤ (u n) ^ (-1 / 2 : ℝ) * u n :=
            mul_le_mul_of_nonneg_left hle_u (Real.rpow_nonneg hun.le _)
        _ = (u n) ^ (1 / 2 : ℝ) := by
            calc (u n) ^ (-1 / 2 : ℝ) * u n = (u n) ^ (-1 / 2 : ℝ) * (u n) ^ (1 : ℝ) := by
                  rw [Real.rpow_one]
              _ = (u n) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hun]; norm_num
  have hM_ε : Tendsto (fun n : ℕ ↦ M n * ε n) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hM_nε
    rw [zero_mul] at h0
    refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only [Function.comp_apply]
    field_simp [hn0]
  have hM_n2α : Tendsto (fun n : ℕ ↦ (M n) ^ (2 * α) * ((n : ℝ) * (ε n) ^ (2 * α)))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦ (u n) ^ α) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ (u n) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) := by
        simpa only [Function.comp_def] using
          (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp hu_lim
      rwa [Real.zero_rpow hα0.ne'] at hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hu_pos, hε_pos] with n hun hεn
      exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hun.le _) _)
        (mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hεn.le _))
    · filter_upwards [hu_pos, hε_pos] with n hun hεn
      have hb_nn : 0 ≤ (n : ℝ) * (ε n) ^ (2 * α) :=
        mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hεn.le _)
      have hle_u : (n : ℝ) * (ε n) ^ (2 * α) ≤ (u n) ^ (2 * α) := by
        have h1 : |(n : ℝ) * (ε n) ^ (2 * α)| ^ (1 / (2 * α)) ≤ u n :=
          (le_max_left _ _).trans (le_max_right _ _)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1
          (by positivity : 0 ≤ 2 * α)
        rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel (by positivity : 2 * α ≠ 0),
          Real.rpow_one, abs_of_nonneg hb_nn] at h2
        exact h2
      have hM_pow : (M n) ^ (2 * α) = (u n) ^ (-α) := by
        dsimp only [M]; rw [← Real.rpow_mul hun.le]; congr 1; ring
      calc (M n) ^ (2 * α) * ((n : ℝ) * (ε n) ^ (2 * α))
          = (u n) ^ (-α) * ((n : ℝ) * (ε n) ^ (2 * α)) := by rw [hM_pow]
        _ ≤ (u n) ^ (-α) * (u n) ^ (2 * α) :=
            mul_le_mul_of_nonneg_left hle_u (Real.rpow_nonneg hun.le _)
        _ = (u n) ^ α := by rw [← Real.rpow_add hun]; congr 1; ring
  let δ_up : ℕ → ℝ := fun n ↦ (1 / (1 - α)) * (M n * ((n : ℝ) * ε n))
  let δ_lo : ℕ → ℝ := fun n ↦
    M n * ((n : ℝ) * ε n) + (1 + Real.Gamma (1 - α)) ^ 2 *
      ((M n) ^ (2 * α) * ((n : ℝ) * (ε n) ^ (2 * α)))
  have hδ_up_lim : Tendsto δ_up atTop (𝓝 0) := by
    simpa only [mul_zero] using hM_nε.const_mul (1 / (1 - α))
  have hδ_lo_lim : Tendsto δ_lo atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hM_nε.add (hM_n2α.const_mul ((1 +
      Real.Gamma (1 - α)) ^ 2))
  let K_tail : ℕ → ℝ := fun n ↦ (1 / 2) * (M n) ^ α - 1
  have hK_top : Tendsto K_tail atTop atTop :=
    ((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ((tendsto_rpow_atTop hα0).comp hM_top)).atTop_add tendsto_const_nhds)
  let tailErr : ℕ → ℝ := fun n ↦
    max (2 * Real.exp 2 * (M n) ^ (-α))
      ((4 * Real.exp 1 / K_tail n) * Real.exp (-(K_tail n / 2)))
  have htailErr_lim : Tendsto tailErr atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ 2 * Real.exp 2 * (M n) ^ (-α)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_rpow_neg_atTop hα0).comp hM_top).const_mul (2 * Real.exp 2)
    have ht2 : Tendsto (fun n : ℕ ↦ (4 * Real.exp 1 / K_tail n) * Real.exp (-(K_tail n / 2)))
        atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ ↦ 4 * Real.exp 1 / K_tail n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hK_top
      have hb : Tendsto (fun n : ℕ ↦ Real.exp (-(K_tail n / 2))) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hK_top))
      simpa only [mul_zero] using ha.mul hb
    simpa only [max_self] using ht1.max ht2
  let c₀ : ℝ := (1 - α) * Real.Gamma (1 - α) / 2
  have hc₀_pos : 0 < c₀ := by positivity
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (1 + Real.Gamma (1 - α)) * (M n * ε n) ^ α ≤ 1 / 2 ∧
        (M n * ε n) ^ (1 - α) ≤ c₀ := by
    have h2 : Tendsto (fun n : ℕ ↦ (1 + Real.Gamma (1 - α)) * (M n * ε n) ^ α) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ (M n * ε n) ^ α) atTop (𝓝 ((0 : ℝ) ^ α)) := by
        simpa only [Function.comp_def] using
          (Real.continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp hM_ε
      rw [Real.zero_rpow hα0.ne'] at hr
      simpa only [mul_zero] using hr.const_mul (1 + Real.Gamma (1 - α))
    have h3 : Tendsto (fun n : ℕ ↦ (M n * ε n) ^ (1 - α)) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦ (M n * ε n) ^ (1 - α)) atTop (𝓝 ((0 : ℝ) ^ (1 - α))) := by
        simpa only [Function.comp_def] using
          (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr h1α.le)).tendsto.comp hM_ε
      rwa [Real.zero_rpow h1α.ne'] at hr
    exact (h2.eventually (eventually_le_nhds (by norm_num))).and
      (h3.eventually (eventually_le_nhds hc₀_pos))
  have hev_M : ∀ᶠ n : ℕ in atTop, 4 ^ (1 / α) ≤ M n ∧ 1 ≤ K_tail n :=
    (hM_top.eventually (eventually_ge_atTop (4 ^ (1 / α)))).and
      (hK_top.eventually (eventually_ge_atTop 1))
  have hev_bounds : ∀ᶠ n : ℕ in atTop,
      Real.exp (-δ_lo n) * (1 - tailErr n) ≤
        (∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) /
          ((n : ℝ) * ∫ w : ℝ, Real.exp
            (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α) ∂μ) ∧
      (∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) /
          ((n : ℝ) * ∫ w : ℝ, Real.exp
            (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α) ∂μ) ≤
        Real.exp (δ_up n) + tailErr n := by
    filter_upwards [eventually_ge_atTop 2, hε_pos, hu_pos, hev_small, hev_M] with
        n _ hεn hun hsmall hMn
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hM_pos : 0 < M n := Real.rpow_pos_of_pos hun _
    have hM_ge1 : 1 ≤ M n :=
      (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 4) (by positivity)).trans hMn.1
    let lam : ℝ := ((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α
    have hlam_pos : 0 < lam := by
      have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
      positivity
    let F_n : ℝ → ℝ := fun w ↦ (1 - condEdgeProb α (ε n * w)) ^ (n - 1)
    let G_n : ℝ → ℝ := fun w ↦ Real.exp (-lam * w ^ α)
    have hF_int : Integrable F_n μ := integrable_condEdgeProb_pow hα0 hεn.le (n - 1)
    have hG_int : Integrable G_n μ := integrable_exp_neg_alpha hα0 hlam_pos.le
    have hG_rew : ∀ w : ℝ, Real.exp (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α) =
        G_n w := fun w ↦ by dsimp only [G_n, lam]; ring_nf
    have hden_pos : 0 < ∫ w : ℝ, G_n w ∂μ := integral_exp_neg_alpha_pos hα0 hlam_pos.le
    have hsplit_F : ∫ w : ℝ, F_n w ∂μ =
      (∫ w in Iic (M n), F_n w ∂μ) + ∫ w in Ioi (M n), F_n w ∂μ := by
      have hu := setIntegral_union (Set.Iic_disjoint_Ioi (le_refl (M n))) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn
      rwa [Iic_union_Ioi, setIntegral_univ] at hu
    have hsplit_G : ∫ w : ℝ, G_n w ∂μ =
      (∫ w in Iic (M n), G_n w ∂μ) + ∫ w in Ioi (M n), G_n w ∂μ := by
      have hu := setIntegral_union (Set.Iic_disjoint_Ioi (le_refl (M n))) measurableSet_Ioi
        hG_int.integrableOn hG_int.integrableOn
      rwa [Iic_union_Ioi, setIntegral_univ] at hu
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hδlo_ge : ((n - 1 : ℕ) : ℝ) * (ε n * M n) +
        (1 + Real.Gamma (1 - α)) ^ 2 *
          ((M n) ^ (2 * α) * (((n - 1 : ℕ) : ℝ) * (ε n) ^ (2 * α))) ≤ δ_lo n := by
      dsimp only [δ_lo]
      have h1 : ((n - 1 : ℕ) : ℝ) * (ε n * M n) ≤ M n * ((n : ℝ) * ε n) := by
        calc ((n - 1 : ℕ) : ℝ) * (ε n * M n) ≤ (n : ℝ) * (ε n * M n) := by gcongr
          _ = M n * ((n : ℝ) * ε n) := by ring
      have h2 : ((M n) ^ (2 * α) * (((n - 1 : ℕ) : ℝ) * (ε n) ^ (2 * α))) ≤
          (M n) ^ (2 * α) * ((n : ℝ) * (ε n) ^ (2 * α)) := by gcongr
      gcongr
    have hδup_ge : ((n - 1 : ℕ) : ℝ) * (ε n * M n / (1 - α)) ≤ δ_up n := by
      dsimp only [δ_up]
      calc ((n - 1 : ℕ) : ℝ) * (ε n * M n / (1 - α))
          ≤ (n : ℝ) * (ε n * M n / (1 - α)) := by gcongr
        _ = (1 / (1 - α)) * (M n * ((n : ℝ) * ε n)) := by ring
    obtain ⟨hgood_lo, hgood_hi⟩ := good_interval_bounds hα0 hα1 hεn (n - 1)
      hsmall.1 hδlo_ge hδup_ge
    have htail_G : (∫ w in Ioi (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) ≤ tailErr n := by
      refine tail_ratio_le_tailErr hα0 hlam_pos hM_ge1 hMn.2 rfl hG_int
        (hae1.mono fun w hw1 ↦ by
          dsimp only [G_n]; rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam_pos.le)
            (Real.rpow_nonneg (zero_le_one.trans hw1) _))
        (fun _ ↦ by
          have hle_exp : ∫ w in Ioi (M n), G_n w ∂μ ≤
              ∫ _w in Ioi (M n), Real.exp (-(1 / 2) * lam * (M n) ^ α) ∂μ := by
            refine integral_mono_ae hG_int.integrableOn
              (integrableOn_const (hs := measure_ne_top μ _)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hwM : M n < w)
            dsimp only [G_n]; rw [Real.exp_le_exp]
            have hpow : (M n) ^ α ≤ w ^ α := Real.rpow_le_rpow hM_pos.le hwM.le hα0.le
            nlinarith [Real.rpow_pos_of_pos hM_pos α]
          calc ∫ w in Ioi (M n), G_n w ∂μ
              ≤ μ.real (Ioi (M n)) * Real.exp (-(1 / 2) * lam * (M n) ^ α) := by
                rwa [setIntegral_const, smul_eq_mul] at hle_exp
            _ ≤ 1 * Real.exp (-(1 / 2) * lam * (M n) ^ α) :=
                mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_pos _).le
            _ = Real.exp (-(1 / 2) * lam * (M n) ^ α) := one_mul _)
    have htail_F : (∫ w in Ioi (M n), F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) ≤ tailErr n := by
      refine tail_ratio_le_tailErr hα0 hlam_pos hM_ge1 hMn.2 rfl hF_int
        (hae1.mono fun w hw1 ↦ by
          obtain ⟨h0, h1⟩ := condEdgeProb_mem_Icc hα0 (mul_nonneg hεn.le (zero_le_one.trans hw1))
          exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 h0))
        (fun _ ↦ by
          have hxM : 0 < ε n * M n := mul_pos hεn hM_pos
          have hpM_lb : (1 / 2 : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * (M n) ^ α ≤
              condEdgeProb α (ε n * M n) := by
            have hsub := (condEdgeProb_sub_gamma_bounds hα0 hα1 hxM).1
            have hmul_div : (ε n * M n) / (1 - α) =
                (ε n * M n) ^ α * ((ε n * M n) ^ (1 - α) / (1 - α)) := by
              rw [mul_div_assoc' ((ε n * M n) ^ α), ← Real.rpow_add hxM,
                show α + (1 - α) = 1 by ring, Real.rpow_one]
            have hc0_step : (ε n * M n) ^ (1 - α) / (1 - α) ≤ Real.Gamma (1 - α) / 2 := by
              rw [div_le_iff₀ h1α]
              have h3 := hsmall.2
              rw [mul_comm (M n) (ε n)] at h3
              dsimp only [c₀] at h3
              linarith
            have hlow2 : Real.Gamma (1 - α) / 2 * (ε n * M n) ^ α ≤ condEdgeProb α (ε n * M n) := by
              have hmul : (ε n * M n) / (1 - α) ≤ (Real.Gamma (1 - α) / 2) * (ε n * M n) ^ α := by
                calc (ε n * M n) / (1 - α)
                    = (ε n * M n) ^ α * ((ε n * M n) ^ (1 - α) / (1 - α)) := hmul_div
                  _ ≤ (ε n * M n) ^ α * (Real.Gamma (1 - α) / 2) :=
                      mul_le_mul_of_nonneg_left hc0_step (Real.rpow_nonneg hxM.le α)
                  _ = (Real.Gamma (1 - α) / 2) * (ε n * M n) ^ α := by ring
              rw [neg_div] at hsub
              linarith
            rw [Real.mul_rpow hεn.le hM_pos.le] at hlow2
            linarith
          have hle_exp : ∫ w in Ioi (M n), F_n w ∂μ ≤
              ∫ _w in Ioi (M n), Real.exp (-(1 / 2) * lam * (M n) ^ α) ∂μ := by
            refine integral_mono_ae hF_int.integrableOn
              (integrableOn_const (hs := measure_ne_top μ _)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hwM : M n < w)
            have hxM_le : ε n * M n ≤ ε n * w := mul_le_mul_of_nonneg_left hwM.le hεn.le
            have hp_mono : condEdgeProb α (ε n * M n) ≤ condEdgeProb α (ε n * w) :=
              condEdgeProb_mono_nonneg hα0 hxM.le hxM_le
            have hp_mem := condEdgeProb_mem_Icc hα0 (mul_nonneg hεn.le (hM_pos.le.trans hwM.le))
            have h1_le : 1 - condEdgeProb α (ε n * w) ≤
                Real.exp (-condEdgeProb α (ε n * M n)) := by
              linarith [Real.add_one_le_exp (-condEdgeProb α (ε n * M n))]
            have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp_mem.2) h1_le (n - 1)
            rw [← Real.exp_nat_mul] at hpow
            refine hpow.trans ?_
            rw [Real.exp_le_exp]
            dsimp only [lam]
            have hm_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
          calc ∫ w in Ioi (M n), F_n w ∂μ
              ≤ μ.real (Ioi (M n)) * Real.exp (-(1 / 2) * lam * (M n) ^ α) := by
                rwa [setIntegral_const, smul_eq_mul] at hle_exp
            _ ≤ 1 * Real.exp (-(1 / 2) * lam * (M n) ^ α) :=
                mul_le_mul_of_nonneg_right measureReal_le_one (Real.exp_pos _).le
            _ = Real.exp (-(1 / 2) * lam * (M n) ^ α) := one_mul _)
    rw [isolated_expectation_eq hα0 hεn.le, mul_div_mul_left _ _ hn0.ne']
    simp_rw [hG_rew]
    have hgood_ratio_lo : 1 - tailErr n ≤ (∫ w in Iic (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) := by
      have hsum : (∫ w in Iic (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) +
          (∫ w in Ioi (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) = 1 := by
        rw [← add_div, ← hsplit_G, div_self hden_pos.ne']
      linarith
    have hgood_ratio_le1 : (∫ w in Iic (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) ≤ 1 :=
      (div_le_one hden_pos).mpr (setIntegral_le_integral hG_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
    constructor
    · calc Real.exp (-δ_lo n) * (1 - tailErr n)
          ≤ Real.exp (-δ_lo n) * ((∫ w in Iic (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ)) :=
            mul_le_mul_of_nonneg_left hgood_ratio_lo (Real.exp_pos _).le
        _ ≤ (∫ w in Iic (M n), F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) := by
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hgood_lo hden_pos.le
        _ ≤ (∫ w : ℝ, F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) := by
            rw [hsplit_F, add_div]
            have h0 : 0 ≤ (∫ w in Ioi (M n), F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) := by
              refine div_nonneg (setIntegral_nonneg_of_ae ?_) hden_pos.le
              filter_upwards [hae1] with w hw1
              exact pow_nonneg (sub_nonneg.mpr (condEdgeProb_mem_Icc hα0
                (mul_nonneg hεn.le (zero_le_one.trans hw1))).2) _
            linarith
    · calc (∫ w : ℝ, F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ)
          = (∫ w in Iic (M n), F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) +
              (∫ w in Ioi (M n), F_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ) := by rw [hsplit_F, add_div]
        _ ≤ Real.exp (δ_up n) * ((∫ w in Iic (M n), G_n w ∂μ) / (∫ w : ℝ, G_n w ∂μ)) +
              tailErr n := by
            refine add_le_add ?_ htail_F
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hgood_hi hden_pos.le
        _ ≤ Real.exp (δ_up n) * 1 + tailErr n := by gcongr
        _ = Real.exp (δ_up n) + tailErr n := by rw [mul_one]
  have hlo_lim : Tendsto (fun n : ℕ ↦ Real.exp (-δ_lo n) * (1 - tailErr n)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (-δ_lo n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hδ_lo_lim.neg
    have h2 : Tendsto (fun n : ℕ ↦ 1 - tailErr n) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htailErr_lim
    simpa only [mul_one] using h1.mul h2
  have hhi_lim : Tendsto (fun n : ℕ ↦ Real.exp (δ_up n) + tailErr n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (δ_up n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        Real.continuous_exp.continuousAt.tendsto.comp hδ_up_lim
    simpa only [add_zero] using h1.add htailErr_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hev_bounds.mono fun _ h ↦ h.1) (hev_bounds.mono fun _ h ↦ h.2)

/-- Log-window asymptotic for the expected number of isolated vertices: for $\alpha \in (0, 1)$
and eventually positive $\varepsilon_n$ satisfying
$\varepsilon_n \le C (\log n / n)^{1/\alpha}$ eventually for some $C > 0$,
$\mathbf{E}[N_0] \sim n \mathbf{E}[\mathrm{e}^{-(n-1)
\Gamma(1-\alpha)\varepsilon_n^\alpha W^\alpha}]$ ($W \sim \mathrm{Pareto}(1, \alpha)$),
covering both the critical scale $n^{-1/\alpha}$ and the $(\log n / n)^{1/\alpha}$
crossover window. -/
theorem proposition3_expected_isolated_repaired_log_window {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n)
    (hε_le : ∃ C > 0, ∀ᶠ n : ℕ in atTop, ε n ≤ C * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / α)) :
    (fun n : ℕ ↦ ∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * ∫ w : ℝ, Real.exp
        (-((n - 1 : ℕ) : ℝ) * Real.Gamma (1 - α) * (ε n) ^ α * w ^ α)
        ∂(paretoMeasure 1 α)) := by
  rcases hε_le with ⟨C, hC0, hC_ev⟩
  have hε_n : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n) atTop (𝓝 0) := by
    have hs : 0 < 1 / α - 1 := by linarith [one_lt_one_div hα0 hα1]
    have hlo := (isLittleO_log_rpow_rpow_atTop (1 / α) hs).tendsto_div_nhds_zero
    have hlim : Tendsto (fun n : ℕ ↦ C * (Real.log (n : ℝ) ^ (1 / α) / (n : ℝ) ^ (1 / α - 1)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        (hlo.comp tendsto_natCast_atTop_atTop).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hε_pos.mono fun n hn ↦ mul_nonneg (Nat.cast_nonneg n) hn.le) ?_
    filter_upwards [eventually_ge_atTop 2, hε_pos, hC_ev] with n hn _ hε_ub
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn)).le
    have hpow_div : (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / α) =
        Real.log (n : ℝ) ^ (1 / α) / (n : ℝ) ^ (1 / α - 1) := by
      calc (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / α)
          = (n : ℝ) ^ (1 : ℝ) * (Real.log (n : ℝ) ^ (1 / α) * (n : ℝ) ^ (-(1 / α))) := by
            rw [Real.rpow_one, Real.div_rpow hlog0 hn0.le, div_eq_mul_inv, Real.rpow_neg hn0.le]
        _ = Real.log (n : ℝ) ^ (1 / α) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / α))) := by ring
        _ = Real.log (n : ℝ) ^ (1 / α) * (n : ℝ) ^ (-(1 / α - 1)) := by
            rw [← Real.rpow_add hn0]; congr 2; ring
        _ = Real.log (n : ℝ) ^ (1 / α) / (n : ℝ) ^ (1 / α - 1) := by
            rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    calc (n : ℝ) * ε n ≤ (n : ℝ) * (C * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / α)) :=
          mul_le_mul_of_nonneg_left hε_ub hn0.le
      _ = C * ((n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ (1 / α)) := by ring
      _ = C * (Real.log (n : ℝ) ^ (1 / α) / (n : ℝ) ^ (1 / α - 1)) := by rw [hpow_div]
  have hε_2α : Tendsto (fun n : ℕ ↦ (n : ℝ) * (ε n) ^ (2 * α)) atTop (𝓝 0) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) zero_lt_one).tendsto_div_nhds_zero
    have hlim : Tendsto (fun n : ℕ ↦ C ^ (2 * α) * (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 := (hlo.comp tendsto_natCast_atTop_atTop).const_mul (C ^ (2 * α))
      simpa only [Function.comp_apply, mul_zero, Real.rpow_one] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hε_pos.mono fun n hn ↦ mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg hn.le _)) ?_
    filter_upwards [eventually_ge_atTop 2, hε_pos, hC_ev] with n hn hεn hε_ub
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn)).le
    have hrpow : (ε n) ^ (2 * α) ≤
        C ^ (2 * α) * (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ)) := by
      have h1 := Real.rpow_le_rpow hεn.le hε_ub (by positivity : 0 ≤ 2 * α)
      rw [Real.mul_rpow hC0.le (Real.rpow_nonneg (div_nonneg hlog0 hn0.le) _),
        ← Real.rpow_mul (div_nonneg hlog0 hn0.le),
        show (1 / α) * (2 * α) = 2 by field_simp [hα0.ne'],
        Real.div_rpow hlog0 hn0.le] at h1
      exact h1
    have hmul : (n : ℝ) * (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ)) =
        Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) := by
      simp_rw [Real.rpow_two]; field_simp [hn0.ne']
    calc (n : ℝ) * (ε n) ^ (2 * α)
        ≤ (n : ℝ) * (C ^ (2 * α) * (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow hn0.le
      _ = C ^ (2 * α) * ((n : ℝ) * (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (2 : ℝ))) := by ring
      _ = C ^ (2 * α) * (Real.log (n : ℝ) ^ (2 : ℝ) / (n : ℝ)) := by rw [hmul]
  exact proposition3_expected_isolated_repaired hα0 hα1 hε_pos hε_n hε_2α

/-! ### 4. Proposition 4, Claims 2 & 3, and Non-Vacuity -/

/-- Absence of dust in the supercritical regime: for $\alpha \in (0, 1)$ and eventually positive
$\varepsilon_n \to 0$ with $\varepsilon_n^\alpha n / \log n \to +\infty$, there are no isolated
vertices with high probability, i.e., $\mathbf{P}(N_0 = 0) \to 1$ (equivalently
$\mathbf{P}(\neg \mathrm{hasDust}\,G) \to 1$ via `not_hasDust_iff`). -/
theorem proposition3_no_dust {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hε_nodust : Tendsto (fun n : ℕ ↦ (ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (inhomogeneousGraphMeasure n α (ε n)).real {G | isolatedVertexCount G = 0})
      atTop (𝓝 1) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hEN0 : Tendsto (fun n : ℕ ↦
      ∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α (ε n))) atTop (𝓝 0) := by
    let up : ℕ → ℝ := fun n ↦
      Real.exp (Real.log (n : ℝ) * (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ((ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) * Real.exp (-(1 + α) * ε n)))
    have hup_lim : Tendsto up atTop (𝓝 0) := by
      have hn1_lim : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1
        refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        dsimp only [Function.comp_apply]
        rw [Nat.cast_sub hn, Nat.cast_one]
        field_simp [hn0]
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(1 + α) * ε n)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ -(1 + α) * ε n) atTop (𝓝 0) := by
          simpa only [mul_zero] using hε_lim.const_mul (-(1 + α))
        simpa only [Function.comp_def, Real.exp_zero] using
          Real.continuous_exp.continuousAt.tendsto.comp h0
      have hprod_top : Tendsto (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ((ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) * Real.exp (-(1 + α) * ε n)) atTop atTop :=
        ((Tendsto.pos_mul_atTop zero_lt_one hn1_lim hε_nodust).atTop_mul_pos
          zero_lt_one hexp_lim)
      have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hneg_prod : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * (1 - (((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
          ((ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) * Real.exp (-(1 + α) * ε n))) atTop atBot := by
        have hmul_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) * ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) *
            ((ε n) ^ α * (n : ℝ) / Real.log (n : ℝ)) * Real.exp (-(1 + α) * ε n) - 1))
            atTop atTop := by
          refine tendsto_atTop_mono' _ ?_ hlog_top
          filter_upwards [eventually_ge_atTop 2, hprod_top.eventually_ge_atTop 2] with n hn hge
          have hlog0 : 0 ≤ Real.log (n : ℝ) := (Real.log_pos (by exact_mod_cast hn)).le
          exact le_mul_of_one_le_right hlog0 (by linarith)
        refine (tendsto_neg_atTop_atBot.comp hmul_top).congr fun n ↦ ?_
        dsimp only [Function.comp_apply]; ring
      exact tendsto_exp_atBot.comp hneg_prod
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim
      (Eventually.of_forall fun n ↦ integral_nonneg fun G ↦ Nat.cast_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2, hε_pos] with n hn hεn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hlow1 := (lemma_cond_edge_prob_bounds hα0 hα1 hεn le_rfl).1
    rw [Real.one_rpow, mul_one, ← condEdgeProb_def] at hlow1
    change (ε n) ^ α * Real.exp (-(1 + α) * ε n * 1) ≤ condEdgeProb α (ε n) at hlow1
    rw [mul_one] at hlow1
    rw [isolated_expectation_eq hα0 hεn.le]
    have hint_le : ∫ w : ℝ, (1 - condEdgeProb α (ε n * w)) ^ (n - 1) ∂μ ≤
        Real.exp (-((n - 1 : ℕ) : ℝ) * ((ε n) ^ α * Real.exp (-(1 + α) * ε n))) := by
      have hle_const : ∫ w : ℝ, (1 - condEdgeProb α (ε n * w)) ^ (n - 1) ∂μ ≤
          ∫ _w : ℝ, Real.exp (-((n - 1 : ℕ) : ℝ) * ((ε n) ^ α * Real.exp (-(1 + α) * ε n))) ∂μ := by
        refine integral_mono_ae (integrable_condEdgeProb_pow hα0 hεn.le (n - 1))
          (integrable_const _) ?_
        filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw1
        have hmono : condEdgeProb α (ε n) ≤ condEdgeProb α (ε n * w) :=
          condEdgeProb_mono_nonneg hα0 hεn.le (le_mul_of_one_le_right hεn.le hw1)
        have hp_mem := condEdgeProb_mem_Icc hα0 (mul_nonneg hεn.le (zero_le_one.trans hw1))
        have h1_le : 1 - condEdgeProb α (ε n * w) ≤
            Real.exp (-((ε n) ^ α * Real.exp (-(1 + α) * ε n))) := by
          have := Real.add_one_le_exp (-((ε n) ^ α * Real.exp (-(1 + α) * ε n)))
          linarith
        have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hp_mem.2) h1_le (n - 1)
        rw [← Real.exp_nat_mul] at hpow
        exact hpow.trans_eq (congrArg Real.exp (by ring))
      simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle_const
    calc (n : ℝ) * ∫ w : ℝ, (1 - condEdgeProb α (ε n * w)) ^ (n - 1) ∂μ
        ≤ (n : ℝ) * Real.exp (-((n - 1 : ℕ) : ℝ) * ((ε n) ^ α * Real.exp (-(1 + α) * ε n))) :=
          mul_le_mul_of_nonneg_left hint_le hn0.le
      _ = Real.exp (Real.log (n : ℝ)) *
            Real.exp (-((n - 1 : ℕ) : ℝ) * ((ε n) ^ α * Real.exp (-(1 + α) * ε n))) := by
          rw [Real.exp_log hn0]
      _ = up n := by
          rw [← Real.exp_add]
          dsimp only [up]
          congr 1
          field_simp [hn0.ne', hlog_pos.ne']
          ring
  have hcompl_lim : Tendsto (fun n : ℕ ↦
      (inhomogeneousGraphMeasure n α (ε n)).real {G | isolatedVertexCount G ≠ 0}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEN0
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all (inhomogeneousGraphMeasure n α (ε n)) fun G ↦
        (Nat.cast_nonneg (isolatedVertexCount G) : 0 ≤ (isolatedVertexCount G : ℝ)))
      (integrable_inhomogeneousGraphMeasure hα0 (ε n) (fun G ↦ (isolatedVertexCount G : ℝ))) 1
    rw [one_mul] at hmarkov
    have hset : {G : SimpleGraph (Fin n) | isolatedVertexCount G ≠ 0} =
        {G : SimpleGraph (Fin n) | (1 : ℝ) ≤ (isolatedVertexCount G : ℝ)} := by
      ext G
      simp only [Set.mem_ofPred_eq, ne_eq]
      exact ⟨fun h ↦ Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h),
        fun h ↦ Nat.ne_of_gt (Nat.one_le_cast.mp h)⟩
    rw [hset]
    exact hmarkov
  have hres : (fun n : ℕ ↦ (inhomogeneousGraphMeasure n α (ε n)).real {G | isolatedVertexCount G =
    0}) =
      fun n : ℕ ↦ 1 - (inhomogeneousGraphMeasure n α (ε n)).real {G | isolatedVertexCount G ≠
        0} := by
    ext n
    have : IsProbabilityMeasure (inhomogeneousGraphMeasure n α (ε n)) :=
      isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 (ε n)
    have hcompl : {G : SimpleGraph (Fin n) | isolatedVertexCount G = 0} =
        ({G : SimpleGraph (Fin n) | isolatedVertexCount G ≠ 0})ᶜ := by ext G; simp
    rw [hcompl, measureReal_compl (measurableSet_simpleGraph _), probReal_univ]
  rw [hres]
  simpa only [sub_zero] using tendsto_const_nhds.sub hcompl_lim

/-- Critical isolated-vertex fraction: for $\alpha \in (0, 1)$ at the critical scale
$\varepsilon_n = n^{-1/\alpha}$, a positive limiting fraction of vertices remain isolated:
$$\frac{\mathbf{E}[N_0]}{n} \longrightarrow
\mathbf{E}\!\left[\mathrm{e}^{-\Gamma(1-\alpha) W_1^\alpha}\right] > 0.$$ -/
theorem proposition3_critical_isolated_fraction {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦
      (∫ G, (isolatedVertexCount G : ℝ) ∂(inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))) /
        (n : ℝ))
      atTop (𝓝 (∫ w : ℝ, Real.exp (-(Real.Gamma (1 - α) * w ^ α)) ∂(paretoMeasure 1 α))) ∧
    0 < ∫ w : ℝ, Real.exp (-(Real.Gamma (1 - α) * w ^ α)) ∂(paretoMeasure 1 α) := by
  let μ := paretoMeasure 1 α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hlim_rew : (fun w : ℝ ↦ Real.exp (-(Real.Gamma (1 - α) * w ^ α))) =
      fun w : ℝ ↦ Real.exp (-Real.Gamma (1 - α) * w ^ α) := by ext w; ring_nf
  refine ⟨?_, ?_⟩
  · let ε : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-1 / α)
    let F : ℕ → ℝ → ℝ := fun n w ↦ (1 - condEdgeProb α (ε n * w)) ^ (n - 1)
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp only [F, Nat.zero_sub, pow_zero]; exact aestronglyMeasurable_const
      · exact condEdgeProb_pow_aestronglyMeasurable hα0 (Real.rpow_nonneg (Nat.cast_nonneg n) _) _
    have hF_bound : ∀ n : ℕ, ∀ᵐ w ∂μ, ‖F n w‖ ≤ (1 : ℝ) := fun n ↦ by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
      obtain ⟨h0, h1⟩ := condEdgeProb_mem_Icc hα0
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (zero_le_one.trans hw))
      dsimp only [F]
      rw [Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr h1) _)]
      exact pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 h0)
    have hF_ptwise : ∀ᵐ w ∂μ,
        Tendsto (fun n : ℕ ↦ F n w) atTop (𝓝 (Real.exp (-(Real.Gamma (1 - α) * w ^ α)))) := by
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α] with w hw
      have hw0 : 0 < w := zero_lt_one.trans_le hw
      have hε_lim : Tendsto ε atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (one_div_pos.mpr hα0)).comp
          tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [ε, neg_div]
      have hε_gt : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
        ⟨hε_lim, (eventually_ge_atTop 1).mono fun n hn ↦
          Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _⟩
      have heq : (fun ε₀ : ℝ ↦ condEdgeProb α (ε₀ * w)) ~[𝓝[>] 0]
          (fun ε₀ : ℝ ↦ Real.Gamma (1 - α) * ε₀ ^ α * w ^ α) := by
        refine (lemma_cond_edge_prob_equiv hα0 hα1 hw).congr_left ?_
        filter_upwards [eventually_mem_nhdsWithin] with ε₀ _
        simp only [condEdgeProb_eq, edgeConnProb_apply]; congr 1; ext u; ring_nf
      have hratio : Tendsto (fun ε₀ : ℝ ↦
          condEdgeProb α (ε₀ * w) / (Real.Gamma (1 - α) * ε₀ ^ α * w ^ α)) (𝓝[>] 0) (𝓝 1) := by
        refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
        filter_upwards [eventually_mem_nhdsWithin] with ε₀ (hε₀ : 0 < ε₀)
        exact mul_ne_zero (mul_ne_zero hΓ_pos.ne' (Real.rpow_pos_of_pos hε₀ α).ne')
          (Real.rpow_pos_of_pos hw0 α).ne'
      let g : ℕ → ℝ := fun n ↦ -condEdgeProb α (ε n * w)
      have hng_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop
          (𝓝 (-(Real.Gamma (1 - α) * w ^ α))) := by
        have hcomp := (hratio.comp hε_gt).const_mul (-(Real.Gamma (1 - α) * w ^ α))
        rw [mul_one] at hcomp
        refine hcomp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hnα : (n : ℝ) * (ε n) ^ α = 1 := by
          dsimp only [ε]
          rw [← Real.rpow_mul hn0.le, show (-1 / α) * α = -1 by field_simp [hα0.ne'],
            Real.rpow_neg_one, mul_inv_cancel₀ hn0.ne']
        have hinv_α : ((ε n) ^ α)⁻¹ = (n : ℝ) := inv_eq_of_mul_eq_one_left hnα
        dsimp only [Function.comp_apply, g]
        have hden : Real.Gamma (1 - α) * (ε n) ^ α * w ^ α ≠ 0 :=
          mul_ne_zero
            (mul_ne_zero hΓ_pos.ne' (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn0 _) α).ne')
            (Real.rpow_pos_of_pos hw0 α).ne'
        calc -(Real.Gamma (1 - α) * w ^ α) *
              (condEdgeProb α (ε n * w) / (Real.Gamma (1 - α) * (ε n) ^ α * w ^ α))
            = -(condEdgeProb α (ε n * w) / (ε n) ^ α) := by field_simp [hden]
          _ = (n : ℝ) * -condEdgeProb α (ε n * w) := by
              rw [div_eq_mul_inv, hinv_α]; ring
      have hg0 : Tendsto g atTop (𝓝 0) := by
        have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hng_lim
        rw [zero_mul] at h0
        refine h0.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
        have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        dsimp only [Function.comp_apply]; rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      have h1g : Tendsto (fun n : ℕ ↦ 1 + g n) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add hg0
      have hpow := (Real.tendsto_one_add_pow_exp_of_tendsto hng_lim).div h1g one_ne_zero
      rw [div_one] at hpow
      refine hpow.congr' ?_
      filter_upwards [eventually_ge_atTop 1, h1g.eventually_ne one_ne_zero] with n hn1 hne
      dsimp only [Pi.div_apply, F, g]
      have hsub : (1 + g n) ^ n / (1 + g n) = (1 + g n) ^ (n - 1) := by
        calc (1 + g n) ^ n / (1 + g n) = (1 + g n) ^ n * ((1 + g n) ^ 1)⁻¹ := by
              rw [div_eq_mul_inv, pow_one]
          _ = (1 + g n) ^ (n - 1) := (pow_sub₀ (1 + g n) hne hn1).symm
      rw [sub_eq_add_neg, ← hsub]
    have hdom := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall hF_meas) (Eventually.of_forall hF_bound) (integrable_const (1 : ℝ))
      hF_ptwise
    refine hdom.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    dsimp only [F, ε]
    rw [isolated_expectation_eq hα0 (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      mul_div_cancel_left₀ _ hn0]
  · rw [hlim_rew]
    exact integral_exp_neg_alpha_pos hα0 hΓ_pos.le

/-- Joint non-vacuity witness showing that all standing model assumptions, probability-measure
instances, critical scaling, log-window scaling, and no-dust hypotheses are jointly inhabited at
$\alpha = 1/2$. -/
theorem standing_hypotheses_nonvacuous (n : ℕ) :
    ∃ (α : ℝ) (ε_crit ε_window ε_nodust : ℕ → ℝ),
      0 < α ∧ α < 1 ∧
        (∀ m, 0 ≤ ε_crit m) ∧ (∀ᶠ m : ℕ in atTop, 0 < ε_crit m) ∧
        (∀ m, ε_crit m = (m : ℝ) ^ (-1 / α)) ∧
        Tendsto (fun m : ℕ ↦ (m : ℝ) * ε_crit m) atTop (𝓝 0) ∧
        Tendsto (fun m : ℕ ↦ (m : ℝ) * (ε_crit m) ^ (2 * α)) atTop (𝓝 0) ∧
        (∀ m, 0 < ε_window m) ∧
        (∃ C > 0, ∀ᶠ m : ℕ in atTop,
          ε_window m ≤ C * (Real.log (m : ℝ) / (m : ℝ)) ^ (1 / α)) ∧
        (∀ m, 0 < ε_nodust m) ∧
        Tendsto ε_nodust atTop (𝓝 0) ∧
        Tendsto (fun m : ℕ ↦ (ε_nodust m) ^ α * (m : ℝ) / Real.log (m : ℝ)) atTop atTop ∧
        IsProbabilityMeasure (paretoWeightMeasure n α) ∧
        IsProbabilityMeasure (inhomogeneousGraphMeasure n α (ε_crit n)) ∧
        IsProbabilityMeasure (inhomogeneousGraphMeasure n α (ε_nodust n)) := by
  let α : ℝ := 1 / 2
  let ε_crit : ℕ → ℝ := fun m ↦ (m : ℝ) ^ (-2 : ℝ)
  let ε_window : ℕ → ℝ := fun m ↦
    (Real.log ((m + 2 : ℕ) : ℝ)) ^ (2 : ℝ) * ((max m 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  let ε_nodust : ℕ → ℝ := fun m ↦
    (Real.log ((m + 2 : ℕ) : ℝ)) ^ (4 : ℝ) * ((max m 1 : ℕ) : ℝ) ^ (-2 : ℝ)
  have hα0 : 0 < α := by norm_num
  have hα1 : α < 1 := by norm_num
  have hcrit_pos : ∀ᶠ m : ℕ in atTop, 0 < ε_crit m :=
    (eventually_ge_atTop 1).mono fun m hm ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _
  have hcrit_eq : ∀ m : ℕ, ε_crit m = (m : ℝ) ^ (-1 / α) := fun m ↦ by
    dsimp only [ε_crit, α]; norm_num
  have hcrit_n : Tendsto (fun m : ℕ ↦ (m : ℝ) * ε_crit m) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hinv.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    dsimp only [Function.comp_apply, ε_crit]
    calc (m : ℝ)⁻¹ = (m : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (m : ℝ)).symm
      _ = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hm0]; norm_num
      _ = (m : ℝ) * (m : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_one]
  have hcrit_2α : Tendsto (fun m : ℕ ↦ (m : ℝ) * (ε_crit m) ^ (2 * α)) atTop (𝓝 0) := by
    refine hcrit_n.congr fun m ↦ ?_
    simp [ε_crit, α]
  have hwin_pos : ∀ m : ℕ, 0 < ε_window m := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have hlog : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hmax : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right m 1))
    exact mul_pos (Real.rpow_pos_of_pos hlog _) (Real.rpow_pos_of_pos hmax _)
  have hwin_le : ∃ C > 0, ∀ᶠ m : ℕ in atTop,
      ε_window m ≤ C * (Real.log (m : ℝ) / (m : ℝ)) ^ (1 / α) := by
    refine ⟨4, by norm_num, (eventually_ge_atTop 2).mono fun m hm ↦ ?_⟩
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast; nlinarith
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have hlog2 : Real.log ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      calc Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hm2
        _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; ring
    have hsq : Real.log ((m + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ 4 * Real.log (m : ℝ) ^ (2 : ℝ) := by
      have h1 := Real.rpow_le_rpow (Real.log_pos (by exact_mod_cast (by omega : 2 ≤ m + 2))).le
        hlog2 zero_le_two
      rw [Real.rpow_two, Real.rpow_two] at h1 ⊢
      linarith
    have hmax : max m 1 = m := max_eq_left (by omega : 1 ≤ m)
    dsimp only [ε_window, α]
    rw [hmax, show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num, Real.div_rpow hlog_pos.le hm0.le,
      Real.rpow_neg hm0.le, div_eq_mul_inv]
    calc Real.log ((m + 2 : ℕ) : ℝ) ^ (2 : ℝ) * ((m : ℝ) ^ (2 : ℝ))⁻¹
        ≤ (4 * Real.log (m : ℝ) ^ (2 : ℝ)) * ((m : ℝ) ^ (2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (Real.rpow_nonneg hm0.le _))
      _ = 4 * (Real.log (m : ℝ) ^ (2 : ℝ) * ((m : ℝ) ^ (2 : ℝ))⁻¹) := by ring
  have hnd_pos : ∀ m : ℕ, 0 < ε_nodust m := fun m ↦ by
    have hm2 : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
    have hlog : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hmax : (0 : ℝ) < ((max m 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right m 1))
    exact mul_pos (Real.rpow_pos_of_pos hlog _) (Real.rpow_pos_of_pos hmax _)
  have hnd_lim : Tendsto ε_nodust atTop (𝓝 0) := by
    have hlo :=
      (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
    have hlim : Tendsto (fun m : ℕ ↦ 16 * (Real.log (m : ℝ) ^ (4 : ℝ) / (m : ℝ) ^ (2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply,
        mul_zero] using (hlo.comp tendsto_natCast_atTop_atTop).const_mul 16
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun m ↦ (hnd_pos m).le) ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast; nlinarith
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have hlog2 : Real.log ((m + 2 : ℕ) : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      calc Real.log ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hm2
        _ = 2 * Real.log (m : ℝ) := by rw [Real.log_pow]; ring
    have hpow4 : Real.log ((m + 2 : ℕ) : ℝ) ^ (4 : ℝ) ≤ 16 * Real.log (m : ℝ) ^ (4 : ℝ) := by
      have hlp : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
        (Real.log_pos (by exact_mod_cast (by omega : 2 ≤ m + 2))).le
      have h1 := Real.rpow_le_rpow hlp hlog2 (by norm_num : (0 : ℝ) ≤ 4)
      rw [Real.mul_rpow zero_le_two hlog_pos.le, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num] at h1
      exact h1
    have hmax : max m 1 = m := max_eq_left (by omega : 1 ≤ m)
    dsimp only [ε_nodust]
    rw [hmax, Real.rpow_neg hm0.le, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hpow4 (Real.rpow_nonneg hm0.le _)).trans_eq (by ring)
  have hnd_top :
      Tendsto (fun m : ℕ ↦ (ε_nodust m) ^ α * (m : ℝ) / Real.log (m : ℝ)) atTop atTop := by
    have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' _ ((eventually_ge_atTop 2).mono fun m hm ↦ ?_) hlog_top
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have hlog_mono : Real.log (m : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
      Real.log_le_log hm0 (by exact_mod_cast (by omega : m ≤ m + 2))
    have hmax : max m 1 = m := max_eq_left (by omega : 1 ≤ m)
    have hpow_m : (((m : ℝ) ^ (-2 : ℝ)) ^ (1 / 2 : ℝ)) * (m : ℝ) = 1 := by
      rw [← Real.rpow_mul hm0.le, show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
        inv_mul_cancel₀ hm0.ne']
    have hpow_log : (Real.log ((m + 2 : ℕ) : ℝ) ^ (4 : ℝ)) ^ (1 / 2 : ℝ) =
        Real.log ((m + 2 : ℕ) : ℝ) ^ 2 := by
      have hlp : 0 ≤ Real.log ((m + 2 : ℕ) : ℝ) := hlog_pos.le.trans hlog_mono
      rw [← Real.rpow_mul hlp, show (4 : ℝ) * (1 / 2 : ℝ) = 2 by norm_num, Real.rpow_two]
    dsimp only [Function.comp_apply, ε_nodust, α]
    rw [hmax, Real.mul_rpow (Real.rpow_nonneg (hlog_pos.le.trans hlog_mono) _)
      (Real.rpow_nonneg hm0.le _), hpow_log, mul_assoc, hpow_m, mul_one]
    calc Real.log (m : ℝ) = Real.log (m : ℝ) ^ 2 / Real.log (m : ℝ) := by
          rw [sq, mul_div_cancel_right₀ _ hlog_pos.ne']
      _ ≤ Real.log ((m + 2 : ℕ) : ℝ) ^ 2 / Real.log (m : ℝ) := by
          gcongr
  exact ⟨α, ε_crit, ε_window, ε_nodust, hα0, hα1,
    fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _, hcrit_pos, hcrit_eq, hcrit_n, hcrit_2α,
    hwin_pos, hwin_le, hnd_pos, hnd_lim, hnd_top,
    isProbabilityMeasure_paretoWeightMeasure n hα0,
    isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 (ε_crit n),
    isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 (ε_nodust n)⟩

end Papers.arxiv_2212_08462
