module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v1), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05455.DeltaAnalysis.Domain

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Laplace Integral and Euler–Maclaurin Trapezoidal Asymptotics for Lambert Sums

This module evaluates the improper Laplace integral `laplace_lambert_integral` and proves the
uniform second-order Euler–Maclaurin trapezoidal bound `trapezoidal_lambert_bound` for the
Lambert series `∑_{k ≥ 1} k e^{-4kw} / (1 - e^{-kw})` in the right half-plane
(`arXiv:2202.05455v1`, Section 4).

## Main declarations

* `Papers.arxiv_2202_05455.laplace_lambert_integral`.
* `Papers.arxiv_2202_05455.trapezoidal_lambert_bound`.

## Source correspondence

Section 4 (`\section{Asymptotics}`) of Helmut Prodinger, "Deepest nodes in marked ordered trees",
`arXiv:2202.05455v1`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Combinatorics.Analytic Filter MeasureTheory Metric Real
open scoped Topology Asymptotics

namespace Papers.arxiv_2202_05455

private lemma tendsto_mul_exp_neg_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t * Real.exp (-α * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun t : ℝ ↦ (α * t) ^ 1 * Real.exp (-(α * t))) atTop (𝓝 0) :=
    h1.comp (tendsto_id.const_mul_atTop hα)
  have h3 := h2.const_mul (1 / α)
  rw [mul_zero] at h3
  refine h3.congr fun t ↦ ?_
  rw [pow_one, neg_mul]
  field_simp [hα.ne']

private lemma tendsto_exp_neg_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 0 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
  have h2 : Tendsto (fun t : ℝ ↦ (α * t) ^ 0 * Real.exp (-(α * t))) atTop (𝓝 0) :=
    h1.comp (tendsto_id.const_mul_atTop hα)
  refine h2.congr fun t ↦ ?_
  rw [pow_zero, one_mul, neg_mul]

private lemma integral_Ioi_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t : ℝ ↦ t * Real.exp (-α * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-α * t) = 1 / α ^ 2 := by
  let G : ℝ → ℝ := fun t ↦ -(t / α + 1 / α ^ 2) * Real.exp (-α * t)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (t * Real.exp (-α * t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x / α + 1 / α ^ 2)) (-(1 / α)) t :=
      (((hasDerivAt_id t).div_const α).add_const (1 / α ^ 2)).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (-α * Real.exp (-α * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-α)).exp
    convert h1.mul h2 using 1
    field_simp [hα.ne']
    ring
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    have heq : G = fun t : ℝ ↦
        -(1 / α) * (t * Real.exp (-α * t)) - (1 / α ^ 2) * Real.exp (-α * t) := by
      ext t
      dsimp only [G]
      ring
    rw [heq]
    have hsub := ((tendsto_mul_exp_neg_atTop hα).const_mul (-(1 / α))).sub
      ((tendsto_exp_neg_atTop hα).const_mul (1 / α ^ 2))
    simpa only [mul_zero, sub_zero] using hsub
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-α * t)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hG_deriv 0).continuousAt.continuousWithinAt
      (fun t _ ↦ hG_deriv t) (fun t ht ↦ mul_nonneg (le_of_lt ht) (Real.exp_pos _).le) hG_lim
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hG_deriv t) hint hG_lim]
  dsimp only [G]
  simp

/-- Exact Laplace integral identity for `Re w > 0`:
`∫_{0}^{∞} t w e^{-4tw} / (1 - e^{-tw}) dt = (π^2 / 6 - 49 / 36) / w`. -/
theorem laplace_lambert_integral {w : ℂ} (hw : 0 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) * w * Complex.exp (-4 * (t : ℂ) * w) / (1 - Complex.exp (-(t : ℂ) * w)) =
      (c₀_exact : ℂ) / w := by
  have hw_ne : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl 0 hw
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) * w * Complex.exp (-((n + 4 : ℕ) : ℂ) * (t : ℂ) * w)
  have hF_term : ∀ (n : ℕ) (t : ℝ),
      IntegrableOn (F n) (Set.Ioi 0) ∧
        ∫ s in Set.Ioi (0 : ℝ), F n s = (1 / ((n + 4 : ℕ) : ℂ) ^ 2) / w := by
    intro n _
    let c : ℂ := ((n + 4 : ℕ) : ℂ) * w
    have hc_re : 0 < c.re := by
      dsimp only [c]
      rw [show (((n + 4 : ℕ) : ℂ) * w) = (((n + 4 : ℝ) : ℂ) * w) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      positivity
    have hc_ne : c ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hc_re; exact lt_irrefl 0 hc_re
    let Gc : ℝ → ℂ := fun t ↦ -w * ((t : ℂ) / c + 1 / c ^ 2) * Complex.exp (-c * (t : ℂ))
    have hGc_deriv : ∀ t : ℝ, HasDerivAt Gc (F n t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ -w * ((x : ℂ) / c + 1 / c ^ 2)) (-w * (1 / c)) t :=
        (((hasDerivAt_id t).ofReal_comp.div_const c).add_const (1 / c ^ 2)).const_mul (-w)
      have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ)))
          (-c * Complex.exp (-c * (t : ℂ))) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul (-c)).cexp
      convert h1.mul h2 using 1
      dsimp only [F, c]
      have hn4 : ((n + 4 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hc_ne, hw_ne, hn4]
      ring
    have hGc_lim : Tendsto Gc atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim_ub : Tendsto (fun t : ℝ ↦
          (‖w‖ / ‖c‖) * (t * Real.exp (-c.re * t)) +
            (‖w‖ / ‖c‖ ^ 2) * Real.exp (-c.re * t)) atTop (𝓝 0) := by
        simpa using ((tendsto_mul_exp_neg_atTop hc_re).const_mul (‖w‖ / ‖c‖)).add
          ((tendsto_exp_neg_atTop hc_re).const_mul (‖w‖ / ‖c‖ ^ 2))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_ub
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Gc]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp,
        show (-c * (t : ℂ)).re = -c.re * t by simp [Complex.mul_re]]
      have htri : ‖(t : ℂ) / c + 1 / c ^ 2‖ ≤ t / ‖c‖ + 1 / ‖c‖ ^ 2 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht]
      calc ‖w‖ * ‖(t : ℂ) / c + 1 / c ^ 2‖ * Real.exp (-c.re * t)
          ≤ ‖w‖ * (t / ‖c‖ + 1 / ‖c‖ ^ 2) * Real.exp (-c.re * t) := by
              gcongr
        _ = (‖w‖ / ‖c‖) * (t * Real.exp (-c.re * t)) +
              (‖w‖ / ‖c‖ ^ 2) * Real.exp (-c.re * t) := by ring
    have hreal_int := (integral_Ioi_mul_exp_neg hc_re).1
    have hF_int : IntegrableOn (F n) (Set.Ioi 0) := by
      have hcont : Continuous (F n) := by dsimp only [F]; fun_prop
      refine (hreal_int.const_mul ‖w‖).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [F]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
        Complex.norm_exp, show (-((n + 4 : ℕ) : ℂ) * (t : ℂ) * w).re = -c.re * t by
          dsimp only [c]
          simp [Complex.mul_re]
          ring]
      ring_nf
      exact le_rfl
    refine ⟨hF_int, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hGc_deriv t) hF_int hGc_lim]
    dsimp only [Gc, c]
    simp only [Complex.ofReal_zero, zero_div, zero_add, mul_zero, Complex.exp_zero, mul_one,
      zero_sub]
    field_simp [hw_ne]
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) := fun n ↦ (hF_term n 0).1
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    have hnorm_eq : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
        (‖w‖ / w.re ^ 2) * (1 / ((n + 4 : ℕ) : ℝ) ^ 2) := by
      intro n
      have hα : 0 < (n + 4 : ℝ) * w.re := by positivity
      have hcongr : Set.EqOn (fun t : ℝ ↦ ‖F n t‖)
          (fun t : ℝ ↦ ‖w‖ * (t * Real.exp (-((n + 4 : ℝ) * w.re) * t))) (Set.Ioi 0) := by
        intro t ht
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht),
          Complex.norm_exp, show (-((n + 4 : ℕ) : ℂ) * (t : ℂ) * w).re =
            -((n + 4 : ℝ) * w.re) * t by
            rw [show -((n + 4 : ℕ) : ℂ) * (t : ℂ) * w =
              -(((n + 4 : ℝ) * t : ℝ) : ℂ) * w by push_cast; ring]
            simp [Complex.mul_re]; ring]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        (integral_Ioi_mul_exp_neg hα).2]
      push_cast
      field_simp [hw.ne']
    simp_rw [hnorm_eq]
    have hzeta4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 4 : ℕ) : ℝ) ^ 2) := by
      have h := (summable_nat_add_iff 4).mpr hasSum_zeta_two.summable
      simpa using h
    exact hzeta4.mul_left (‖w‖ / w.re ^ 2)
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hfun_eq : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) * w * Complex.exp (-4 * (t : ℂ) * w) / (1 - Complex.exp (-(t : ℂ) * w)))
      (fun t : ℝ ↦ ∑' n : ℕ, F n t) (Set.Ioi 0) := by
    intro t ht
    have hlt1 : ‖Complex.exp (-(t : ℂ) * w)‖ < 1 := by
      rw [Complex.norm_exp, show (-(t : ℂ) * w).re = -t * w.re by
        rw [show -(t : ℂ) * w = ((-t : ℝ) : ℂ) * w by push_cast; ring]
        simp [Complex.mul_re]]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [ht.out])
    have hgeom : (1 - Complex.exp (-(t : ℂ) * w))⁻¹ =
        ∑' n : ℕ, Complex.exp (-(t : ℂ) * w) ^ n :=
      (tsum_geometric_of_norm_lt_one hlt1).symm
    have hmul : (t : ℂ) * w * Complex.exp (-4 * (t : ℂ) * w) *
        (∑' n : ℕ, Complex.exp (-(t : ℂ) * w) ^ n) =
        ∑' n : ℕ, ((t : ℂ) * w * Complex.exp (-4 * (t : ℂ) * w) *
          Complex.exp (-(t : ℂ) * w) ^ n) :=
      ((summable_geometric_of_norm_lt_one hlt1).tsum_mul_left
        ((t : ℂ) * w * Complex.exp (-4 * (t : ℂ) * w))).symm
    dsimp only
    rw [div_eq_mul_inv, hgeom, hmul]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [← Complex.exp_nat_mul, mul_assoc ((t : ℂ) * w), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun_eq, ← hswap]
  have hint_eq : (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), F n t) =
      fun n : ℕ ↦ (1 / ((n + 4 : ℕ) : ℂ) ^ 2) / w := funext fun n ↦ (hF_term n 0).2
  rw [hint_eq, tsum_div_const]
  congr 1
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  have hzeta4 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 4 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range 4, (1 : ℝ) / (i : ℝ) ^ 2) := by
    rw [hasSum_nat_add_iff' (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 4]
    exact hzeta
  have hreal_sum : ∑' n : ℕ, (1 : ℝ) / ((n + 4 : ℕ) : ℝ) ^ 2 = c₀_exact := by
    rw [hzeta4.tsum_eq, c₀_exact_def]
    norm_num [Finset.sum_range_succ]
  rw [← hreal_sum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  push_cast
  ring

private noncomputable def psiSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-z) ^ n / ((n + 1).factorial : ℂ)

private noncomputable def phiKernel (z : ℂ) : ℂ :=
  Complex.exp (-4 * z) / psiSeries z

private lemma mul_psiSeries_eq (z : ℂ) :
    z * psiSeries z = 1 - Complex.exp (-z) := by
  have hsum : Summable (fun n : ℕ ↦ (-z) ^ n / (n.factorial : ℂ)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun n ↦ ?_
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hshift : ∑' n : ℕ, (-z) ^ (n + 1) / ((n + 1).factorial : ℂ) = -z * psiSeries z := by
    rw [psiSeries, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']
    ring
  rw [hshift]
  ring

private lemma differentiable_psiSeries : Differentiable ℂ psiSeries := by
  intro z
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ‖z‖ < R := ⟨‖z‖ + 1, by linarith⟩
  have hR_pos : 0 < R := (norm_nonneg z).trans_lt hR
  let F : ℕ → ℂ → ℂ := fun n w ↦ (-w) ^ n / ((n + 1).factorial : ℂ)
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) (Metric.ball 0 R) := fun n ↦
    ((differentiableOn_id.neg.pow n).div_const _)
  let u : ℕ → ℝ := fun n ↦ R ^ n / (n.factorial : ℝ)
  have hu_sum : Summable u := Real.summable_pow_div_factorial R
  have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball 0 R → ‖F n w‖ ≤ u n := by
    intro n w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    dsimp only [F, u]
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    calc ‖w‖ ^ n / ((n + 1).factorial : ℝ)
        ≤ R ^ n / ((n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (by positivity)
      _ ≤ R ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg hR_pos.le n) (by positivity) hfac
  have hdiff_ball : DifferentiableOn ℂ psiSeries (Metric.ball 0 R) :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le
  exact hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hR)))

private lemma factorial_add_two_ge (n : ℕ) : 2 * 3 ^ n ≤ (n + 2).factorial := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    nlinarith

private lemma psiSeries_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    psiSeries z ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hsum : Summable (fun n : ℕ ↦ (-z) ^ n / ((n + 1).factorial : ℂ)) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial 1) fun n ↦ ?_
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
    have hfac : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    calc ‖z‖ ^ n / ((n + 1).factorial : ℝ)
        ≤ (1 : ℝ) ^ n / ((n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz.le n) (by positivity)
      _ ≤ (1 : ℝ) ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hsub : psiSeries z - 1 = ∑' n : ℕ, (-z) ^ (n + 1) / ((n + 2).factorial : ℂ) := by
    rw [psiSeries, hsum.tsum_eq_zero_add]
    simp
  have hmaj : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left (1 / 2)
  have hnorm_le : ‖psiSeries z - 1‖ ≤ 3 / 4 := by
    rw [hsub]
    have hterm : ∀ n : ℕ, ‖(-z) ^ (n + 1) / ((n + 2).factorial : ℂ)‖ ≤
        (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
      intro n
      rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
      have hnum : ‖z‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
      have hfac : (2 * 3 ^ n : ℝ) ≤ ((n + 2).factorial : ℝ) := by
        exact_mod_cast factorial_add_two_ge n
      calc ‖z‖ ^ (n + 1) / ((n + 2).factorial : ℝ)
          ≤ 1 / ((n + 2).factorial : ℝ) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ 1 / (2 * 3 ^ n : ℝ) := div_le_div_of_nonneg_left zero_le_one (by positivity) hfac
        _ = (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
            simp only [one_div, mul_inv, inv_pow]
    have hsum_norm : Summable (fun n : ℕ ↦ ‖(-z) ^ (n + 1) / ((n + 2).factorial : ℂ)‖) :=
      (hmaj.of_norm_bounded hterm).norm
    have hsum_le := norm_tsum_le_tsum_norm hsum_norm
    have htsum_maj : ∑' n : ℕ, ‖(-z) ^ (n + 1) / ((n + 2).factorial : ℂ)‖ ≤
        ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n :=
      hsum_norm.tsum_le_tsum hterm hmaj
    have htsum_val : ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 3 : ℝ) ^ n = 3 / 4 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hnorm_le
  norm_num at hnorm_le

private lemma phiKernel_zero : phiKernel 0 = 1 := by
  have hpsi0 : psiSeries 0 = 1 := by
    rw [psiSeries]
    have heq : (fun n : ℕ ↦ (-(0 : ℂ)) ^ n / ((n + 1).factorial : ℂ)) =
        fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0 := by
      ext n
      cases n <;> simp
    rw [heq, tsum_ite_eq]
  simp [phiKernel, hpsi0]

private lemma phiKernel_eq_of_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ∈ Metric.ball (0 : ℂ) 1) :
    phiKernel z = z * Complex.exp (-4 * z) / (1 - Complex.exp (-z)) := by
  have hpsi : psiSeries z ≠ 0 := psiSeries_ne_zero_of_mem_ball hz1
  have hmul : z * psiSeries z = 1 - Complex.exp (-z) := mul_psiSeries_eq z
  rw [phiKernel, ← hmul]
  field_simp [hz0, hpsi]

private lemma exists_bound_deriv_deriv_phiKernel :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2),
      ‖deriv (deriv phiKernel) z‖ ≤ M₁ := by
  have hdiff : DifferentiableOn ℂ phiKernel (Metric.ball 0 1) :=
    (differentiable_id.const_mul (-4)).cexp.differentiableOn.div
      differentiable_psiSeries.differentiableOn fun z hz ↦ psiSeries_ne_zero_of_mem_ball hz
  have hdiff2 : DifferentiableOn ℂ (deriv (deriv phiKernel)) (Metric.ball 0 1) :=
    (hdiff.deriv Metric.isOpen_ball).deriv Metric.isOpen_ball
  have hcball_sub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hdiff2.continuousOn.mono hcball_sub)
  refine ⟨max M₁ 0, le_max_right _ _, fun z hz ↦ (hM₁ z hz).trans (le_max_left _ _)⟩

private lemma second_ibp_unit_interval {g : ℝ → ℂ} {a : ℝ}
    (hg1 : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt g (deriv g t) t)
    (hg2 : ∀ t ∈ Set.Icc a (a + 1), HasDerivAt (deriv g) (deriv (deriv g) t) t)
    (hg2_cont : ContinuousOn (deriv (deriv g)) (Set.Icc a (a + 1))) :
    (1 / 2 : ℂ) * (g a + g (a + 1)) - ∫ t in a..(a + 1), g t =
      - ∫ t in a..(a + 1),
        (((1 / 2 : ℝ) * (t - a) * (t - (a + 1)) : ℝ) : ℂ) * deriv (deriv g) t := by
  have hab : a ≤ a + 1 := by linarith
  have hucc : Set.uIcc a (a + 1) = Set.Icc a (a + 1) := Set.uIcc_of_le hab
  have hg_cont : ContinuousOn g (Set.uIcc a (a + 1)) := by
    rw [hucc]
    exact fun t ht ↦ (hg1 t ht).continuousAt.continuousWithinAt
  have hg1_cont : ContinuousOn (deriv g) (Set.uIcc a (a + 1)) := by
    rw [hucc]
    exact fun t ht ↦ (hg2 t ht).continuousAt.continuousWithinAt
  let P₁ : ℝ → ℂ := fun t ↦ ((t - (a + 1 / 2) : ℝ) : ℂ)
  have hP₁_deriv : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt P₁ 1 t := by
    intro t _
    have h : HasDerivAt (fun x : ℝ ↦ x - (a + 1 / 2)) 1 t :=
      (hasDerivAt_id t).sub_const (a + 1 / 2)
    simpa [P₁] using h.ofReal_comp
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hg1 t (hucc ▸ ht)) hP₁_deriv
    hg1_cont.intervalIntegrable continuousOn_const.intervalIntegrable
  have hP₁_a : P₁ a = (-1 / 2 : ℂ) := by dsimp only [P₁]; push_cast; ring
  have hP₁_b : P₁ (a + 1) = (1 / 2 : ℂ) := by dsimp only [P₁]; push_cast; ring
  simp only [mul_one, hP₁_b, hP₁_a] at hibp1
  let P₂ : ℝ → ℂ := fun t ↦ (((1 / 2 : ℝ) * (t - a) * (t - (a + 1)) : ℝ) : ℂ)
  have hP₂_deriv : ∀ t ∈ Set.uIcc a (a + 1), HasDerivAt P₂ (P₁ t) t := by
    intro t _
    have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - a) * (x - (a + 1)))
        (t - (a + 1 / 2)) t := by
      have ha' : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - a)) (1 / 2) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (1 / 2 : ℝ)
      have hb' : HasDerivAt (fun x : ℝ ↦ x - (a + 1)) 1 t :=
        (hasDerivAt_id t).sub_const (a + 1)
      convert ha'.mul hb' using 1
      ring
    simpa [P₂, P₁] using h.ofReal_comp
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hg2 t (hucc ▸ ht)) hP₂_deriv
    (hucc ▸ hg2_cont).intervalIntegrable
    (by
      have hcontP₁ : Continuous P₁ := by dsimp only [P₁]; fun_prop
      exact hcontP₁.continuousOn.intervalIntegrable)
  have hP₂_a : P₂ a = 0 := by dsimp only [P₂]; simp
  have hP₂_b : P₂ (a + 1) = 0 := by dsimp only [P₂]; simp
  rw [hP₂_b, hP₂_a, mul_zero, mul_zero, sub_self, zero_sub] at hibp2
  have hcomm : ∫ t in a..(a + 1), deriv (deriv g) t * P₂ t =
      ∫ t in a..(a + 1), P₂ t * deriv (deriv g) t :=
    intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
  rw [hcomm] at hibp2
  dsimp only [P₂] at hibp2 ⊢
  linear_combination -hibp1 + hibp2

private lemma quad_kernel_norm_le {t a : ℝ} (ht : t ∈ Set.Icc a (a + 1)) :
    ‖(((1 / 2 : ℝ) * (t - a) * (t - (a + 1)) : ℝ) : ℂ)‖ ≤ 1 / 8 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h1 : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have h2 : t - (a + 1) ≤ 0 := sub_nonpos.mpr ht.2
  have hle0 : (1 / 2 : ℝ) * (t - a) * (t - (a + 1)) ≤ 0 := by nlinarith
  rw [abs_of_nonpos hle0]
  nlinarith [sq_nonneg (t - a - 1 / 2)]

private lemma integrableOn_ite_le_Ioi {a c : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ if t ≤ a then c else 0) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (if t ≤ a then c else 0) = a * c := by
  have heq : (fun t : ℝ ↦ if t ≤ a then c else 0) =ᶠ[ae (volume.restrict (Set.Ioi 0))]
      (Set.Ioc (0 : ℝ) a).indicator fun _ ↦ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases hle : t ≤ a
    · simp only [hle, ↓reduceIte]
      have hmem : t ∈ Set.Ioc (0 : ℝ) a := ⟨ht, hle⟩
      exact (Set.indicator_of_mem hmem (fun _ : ℝ ↦ c)).symm
    · have hnmem : t ∉ Set.Ioc (0 : ℝ) a := fun h ↦ hle h.2
      simp only [hle, ↓reduceIte, Set.indicator_of_notMem hnmem (fun _ : ℝ ↦ c)]
  have hi_ioc : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc 0 a) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_const
      (hs := ne_top_of_le_ne_top measure_Ioc_lt_top.ne (Measure.restrict_le_self _))
  have hi_ind : IntegrableOn ((Set.Ioc (0 : ℝ) a).indicator fun _ ↦ c) (Set.Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr hi_ioc
  refine ⟨hi_ind.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_indicator measurableSet_Ioc, Measure.restrict_restrict
    measurableSet_Ioc, Set.inter_eq_self_of_subset_left Set.Ioc_subset_Ioi_self,
    setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha,
    smul_eq_mul]

private noncomputable def lambertKernel (w : ℂ) (t : ℝ) : ℂ :=
  if t ≤ 0 then w⁻¹ * phiKernel ((t : ℂ) * w)
  else (t : ℂ) * Complex.exp (-4 * (t : ℂ) * w) / (1 - Complex.exp (-(t : ℂ) * w))

private lemma lambertKernel_deriv2_Icc_Ioi {w : ℂ} (hw_ne : w ≠ 0) (hw_re_pos : 0 < w.re) :
    let r : ℝ := ‖w‖
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (lambertKernel w) (deriv (lambertKernel w) t) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (deriv (lambertKernel w)) (deriv (deriv (lambertKernel w)) t) t) ∧
    ContinuousOn (deriv (deriv (lambertKernel w))) (Set.Ici 0) ∧
    (∀ t ∈ Metric.ball (0 : ℝ) (1 / r),
      deriv (deriv (lambertKernel w)) t = w * deriv (deriv phiKernel) ((t : ℂ) * w)) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (lambertKernel w)) t =
        ((-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)) *
          (1 - Complex.exp (-(t : ℂ) * w))⁻¹ +
        2 * (((1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)) *
          (-w * Complex.exp (-(t : ℂ) * w) / (1 - Complex.exp (-(t : ℂ) * w)) ^ 2)) +
        ((t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)) *
          (w ^ 2 * Complex.exp (-(t : ℂ) * w) * (1 + Complex.exp (-(t : ℂ) * w)) /
            (1 - Complex.exp (-(t : ℂ) * w)) ^ 3)) := by
  dsimp only
  set r : ℝ := ‖w‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hw_ne
  let g := lambertKernel w
  let I₁ : Set ℝ := Metric.ball (0 : ℝ) (1 / r)
  have hI₁_open : IsOpen I₁ := Metric.isOpen_ball
  have hg_on_I₁ : Set.EqOn g (fun t : ℝ ↦ w⁻¹ * phiKernel ((t : ℂ) * w)) I₁ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    dsimp only [g, lambertKernel]
    split_ifs with hle
    · rfl
    · push Not at hle
      have htw_ne : (t : ℂ) * w ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hle.ne') hw_ne
      have htw_ball : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hle.le]
        exact (lt_div_iff₀ hr_pos).mp (abs_lt.mp ht).2
      rw [phiKernel_eq_of_ne_zero htw_ne htw_ball]
      field_simp [hw_ne]
  let I₂ : Set ℝ := Set.Ioi (0 : ℝ)
  have hI₂_open : IsOpen I₂ := isOpen_Ioi
  have hg_on_I₂ : Set.EqOn g
      (fun t : ℝ ↦ (t : ℂ) * Complex.exp (-4 * (t : ℂ) * w) /
        (1 - Complex.exp (-(t : ℂ) * w))) I₂ := by
    intro t ht
    dsimp only [g, lambertKernel]
    simp [not_le.mpr ht]
  have hphi_diff : DifferentiableOn ℂ phiKernel (Metric.ball 0 1) :=
    (differentiable_id.const_mul (-4)).cexp.differentiableOn.div
      differentiable_psiSeries.differentiableOn fun z hz ↦ psiSeries_ne_zero_of_mem_ball hz
  have hphi_diff1 : DifferentiableOn ℂ (deriv phiKernel) (Metric.ball 0 1) :=
    hphi_diff.deriv Metric.isOpen_ball
  have hg_deriv_on_I₁ : ∀ t ∈ I₁,
      HasDerivAt g (deriv phiKernel ((t : ℂ) * w)) t ∧
      HasDerivAt (deriv g) (w * deriv (deriv phiKernel) ((t : ℂ) * w)) t := by
    intro t ht
    have htw_ball : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (lt_div_iff₀ hr_pos).mp ht
    have h1_aux : HasDerivAt (fun x : ℝ ↦ w⁻¹ * phiKernel ((x : ℂ) * w))
        (deriv phiKernel ((t : ℂ) * w)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
      have hphi_at : HasDerivAt phiKernel (deriv phiKernel ((t : ℂ) * w)) ((t : ℂ) * w) :=
        (hphi_diff.differentiableAt (Metric.isOpen_ball.mem_nhds htw_ball)).hasDerivAt
      have hcomp := (HasDerivAt.comp (h₂ := phiKernel) t hphi_at hlin).const_mul w⁻¹
      have hderiv_val : w⁻¹ * (deriv phiKernel ((t : ℂ) * w) * w) =
          deriv phiKernel ((t : ℂ) * w) := by
        rw [mul_left_comm, inv_mul_cancel₀ hw_ne, mul_one]
      have hcomp' : HasDerivAt (fun x : ℝ ↦ w⁻¹ * phiKernel ((x : ℂ) * w))
          (w⁻¹ * (deriv phiKernel ((t : ℂ) * w) * w)) t := by
        simpa [Function.comp_def, smul_eq_mul] using hcomp
      exact hderiv_val ▸ hcomp'
    have h1 : HasDerivAt g (deriv phiKernel ((t : ℂ) * w)) t :=
      h1_aux.congr_of_eventuallyEq (hg_on_I₁.eventuallyEq_of_mem (hI₁_open.mem_nhds ht))
    have hderiv_eq : deriv g =ᶠ[𝓝 t] fun x : ℝ ↦ deriv phiKernel ((x : ℂ) * w) := by
      filter_upwards [hI₁_open.mem_nhds ht] with x hx
      have hxw_ball : (x : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (lt_div_iff₀ hr_pos).mp hx
      have haux : HasDerivAt (fun y : ℝ ↦ w⁻¹ * phiKernel ((y : ℂ) * w))
          (deriv phiKernel ((x : ℂ) * w)) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * w) w x := by
          simpa using (hasDerivAt_id x).ofReal_comp.mul_const w
        have hphi_at : HasDerivAt phiKernel (deriv phiKernel ((x : ℂ) * w)) ((x : ℂ) * w) :=
          (hphi_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hxw_ball)).hasDerivAt
        have hcomp := (HasDerivAt.comp (h₂ := phiKernel) x hphi_at hlin).const_mul w⁻¹
        have hderiv_val : w⁻¹ * (deriv phiKernel ((x : ℂ) * w) * w) =
            deriv phiKernel ((x : ℂ) * w) := by
          rw [mul_left_comm, inv_mul_cancel₀ hw_ne, mul_one]
        have hcomp' : HasDerivAt (fun y : ℝ ↦ w⁻¹ * phiKernel ((y : ℂ) * w))
            (w⁻¹ * (deriv phiKernel ((x : ℂ) * w) * w)) x := by
          simpa [Function.comp_def, smul_eq_mul] using hcomp
        exact hderiv_val ▸ hcomp'
      exact (haux.congr_of_eventuallyEq
        (hg_on_I₁.eventuallyEq_of_mem (hI₁_open.mem_nhds hx))).deriv
    have h2_aux : HasDerivAt (fun x : ℝ ↦ deriv phiKernel ((x : ℂ) * w))
        (w * deriv (deriv phiKernel) ((t : ℂ) * w)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * w) w t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
      have hphi1_at : HasDerivAt (deriv phiKernel)
          (deriv (deriv phiKernel) ((t : ℂ) * w)) ((t : ℂ) * w) :=
        (hphi_diff1.differentiableAt (Metric.isOpen_ball.mem_nhds htw_ball)).hasDerivAt
      have hcomp := HasDerivAt.comp (h₂ := deriv phiKernel) t hphi1_at hlin
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using hcomp
    exact ⟨h1, h2_aux.congr_of_eventuallyEq hderiv_eq⟩
  let p0 : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)
  let p1 : ℝ → ℂ := fun t ↦ (1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)
  let p2 : ℝ → ℂ := fun t ↦ (-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)
  let h0 : ℝ → ℂ := fun t ↦ (1 - Complex.exp (-(t : ℂ) * w))⁻¹
  let h1 : ℝ → ℂ := fun t ↦
    -w * Complex.exp (-(t : ℂ) * w) / (1 - Complex.exp (-(t : ℂ) * w)) ^ 2
  let h2 : ℝ → ℂ := fun t ↦
    w ^ 2 * Complex.exp (-(t : ℂ) * w) * (1 + Complex.exp (-(t : ℂ) * w)) /
      (1 - Complex.exp (-(t : ℂ) * w)) ^ 3
  have hp_deriv : ∀ t : ℝ, HasDerivAt p0 (p1 t) t ∧ HasDerivAt p1 (p2 t) t := by
    intro t
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-4 * (x : ℂ) * w))
        ((-4 * w) * Complex.exp (-4 * (t : ℂ) * w)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -4 * (x : ℂ) * w) (-4 * w) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-4 : ℂ)).mul_const w
      simpa [mul_comm] using hlin.cexp
    refine ⟨?_, ?_⟩
    · have hmul : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-4 * (x : ℂ) * w))
          (1 * Complex.exp (-4 * (t : ℂ) * w) +
            (t : ℂ) * ((-4 * w) * Complex.exp (-4 * (t : ℂ) * w))) t :=
        (hasDerivAt_id t).ofReal_comp.mul hexp
      convert hmul using 1
      ring
    · have hlin1 : HasDerivAt (fun x : ℝ ↦ 1 - 4 * (x : ℂ) * w) (-4 * w) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (4 : ℂ)).mul_const w).const_sub 1
      convert hlin1.mul hexp using 1
      dsimp only [p2]
      ring
  have hden_ne : ∀ t ∈ I₂, 1 - Complex.exp (-(t : ℂ) * w) ≠ 0 := by
    intro t ht
    have hnorm : ‖Complex.exp (-(t : ℂ) * w)‖ < 1 := by
      rw [Complex.norm_exp, show (-(t : ℂ) * w).re = -t * w.re by
        rw [show -(t : ℂ) * w = ((-t : ℝ) : ℂ) * w by push_cast; ring]
        simp [Complex.mul_re]]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [ht.out])
    intro h0'
    have h1' : ‖Complex.exp (-(t : ℂ) * w)‖ = 1 := by
      rw [(sub_eq_zero.mp h0').symm, norm_one]
    linarith
  have hh_deriv : ∀ t ∈ I₂, HasDerivAt h0 (h1 t) t ∧ HasDerivAt h1 (h2 t) t := by
    intro t ht
    have hne := hden_ne t ht
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-(x : ℂ) * w))
        ((-w) * Complex.exp (-(t : ℂ) * w)) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) * w) (-w) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.neg.mul_const w
      simpa [mul_comm] using hlin.cexp
    have hden_d : HasDerivAt (fun x : ℝ ↦ 1 - Complex.exp (-(x : ℂ) * w))
        (w * Complex.exp (-(t : ℂ) * w)) t := by
      simpa using hexp.const_sub 1
    refine ⟨?_, ?_⟩
    · convert hden_d.inv hne using 1
      dsimp only [h1]
      ring
    · have hnum_d : HasDerivAt (fun x : ℝ ↦ -w * Complex.exp (-(x : ℂ) * w))
          (w ^ 2 * Complex.exp (-(t : ℂ) * w)) t := by
        convert hexp.const_mul (-w) using 1
        ring
      have hden2_d : HasDerivAt (fun x : ℝ ↦ (1 - Complex.exp (-(x : ℂ) * w)) ^ 2)
          (2 * (1 - Complex.exp (-(t : ℂ) * w)) * (w * Complex.exp (-(t : ℂ) * w))) t := by
        convert hden_d.fun_pow 2 using 1
        simp
      convert hnum_d.div hden2_d (pow_ne_zero 2 hne) using 1
      dsimp only [h2]
      field_simp [hne]
      ring
  have hg_deriv_on_I₂ : ∀ t ∈ I₂,
      HasDerivAt g (p1 t * h0 t + p0 t * h1 t) t ∧
      HasDerivAt (deriv g) (p2 t * h0 t + 2 * (p1 t * h1 t) + p0 t * h2 t) t := by
    intro t ht
    have hprod_eq : Set.EqOn g (fun x : ℝ ↦ p0 x * h0 x) I₂ := by
      intro x hx
      rw [hg_on_I₂ hx]
      dsimp only [p0, h0]
      rw [div_eq_mul_inv]
    have h1_aux : HasDerivAt (fun x : ℝ ↦ p0 x * h0 x) (p1 t * h0 t + p0 t * h1 t) t :=
      (hp_deriv t).1.mul (hh_deriv t ht).1
    have h1' : HasDerivAt g (p1 t * h0 t + p0 t * h1 t) t :=
      h1_aux.congr_of_eventuallyEq (hprod_eq.eventuallyEq_of_mem (hI₂_open.mem_nhds ht))
    have hderiv_eq : deriv g =ᶠ[𝓝 t] fun x : ℝ ↦ p1 x * h0 x + p0 x * h1 x := by
      filter_upwards [hI₂_open.mem_nhds ht] with x hx
      have haux : HasDerivAt (fun y : ℝ ↦ p0 y * h0 y) (p1 x * h0 x + p0 x * h1 x) x :=
        (hp_deriv x).1.mul (hh_deriv x hx).1
      exact (haux.congr_of_eventuallyEq
        (hprod_eq.eventuallyEq_of_mem (hI₂_open.mem_nhds hx))).deriv
    have h2_aux : HasDerivAt (fun x : ℝ ↦ p1 x * h0 x + p0 x * h1 x)
        (p2 t * h0 t + 2 * (p1 t * h1 t) + p0 t * h2 t) t := by
      have ha := (hp_deriv t).2.mul (hh_deriv t ht).1
      have hb := (hp_deriv t).1.mul (hh_deriv t ht).2
      convert ha.add hb using 1
      ring
    exact ⟨h1', h2_aux.congr_of_eventuallyEq hderiv_eq⟩
  have hg1_Ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (deriv g t) t := by
    intro t ht
    rcases lt_or_ge t (1 / (2 * r)) with hlt | hge
    · have ht1 : t ∈ I₁ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht]
        exact hlt.trans (by
          rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) hr_pos]
          linarith)
      rw [(hg_deriv_on_I₁ t ht1).1.deriv]
      exact (hg_deriv_on_I₁ t ht1).1
    · have ht2 : t ∈ I₂ := lt_of_lt_of_le (by positivity) hge
      rw [(hg_deriv_on_I₂ t ht2).1.deriv]
      exact (hg_deriv_on_I₂ t ht2).1
  have hg2_Ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (deriv g) (deriv (deriv g) t) t := by
    intro t ht
    rcases lt_or_ge t (1 / (2 * r)) with hlt | hge
    · have ht1 : t ∈ I₁ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht]
        exact hlt.trans (by
          rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) hr_pos]
          linarith)
      rw [(hg_deriv_on_I₁ t ht1).2.deriv]
      exact (hg_deriv_on_I₁ t ht1).2
    · have ht2 : t ∈ I₂ := lt_of_lt_of_le (by positivity) hge
      rw [(hg_deriv_on_I₂ t ht2).2.deriv]
      exact (hg_deriv_on_I₂ t ht2).2
  have h2_cont_I₁ : ContinuousOn (deriv (deriv g)) I₁ := by
    have hd2 : DifferentiableOn ℂ (deriv (deriv phiKernel)) (Metric.ball 0 1) :=
      hphi_diff1.deriv Metric.isOpen_ball
    have hd_on : DifferentiableOn ℝ (fun y : ℝ ↦ deriv (deriv phiKernel) ((y : ℂ) * w)) I₁ := by
      intro y hy
      have hyw : (y : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (lt_div_iff₀ hr_pos).mp hy
      have h1 := (hd2.differentiableAt (Metric.isOpen_ball.mem_nhds hyw)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℝ ↦ (z : ℂ) * w) w y := by
        simpa using (hasDerivAt_id y).ofReal_comp.mul_const w
      exact (h1.comp y h2).differentiableAt.differentiableWithinAt
    have hc : ContinuousOn (fun x : ℝ ↦ w * deriv (deriv phiKernel) ((x : ℂ) * w)) I₁ :=
      continuousOn_const.mul hd_on.continuousOn
    exact hc.congr fun x hx ↦ (hg_deriv_on_I₁ x hx).2.deriv
  have h2_cont_I₂ : ContinuousOn (deriv (deriv g)) I₂ := by
    have hc : ContinuousOn
        (fun x : ℝ ↦ p2 x * h0 x + 2 * (p1 x * h1 x) + p0 x * h2 x) I₂ := by
      intro x hx
      have hne := hden_ne x hx
      dsimp only [p0, p1, p2, h0, h1, h2]
      have hce4 : ContinuousAt (fun y : ℝ ↦ Complex.exp (-4 * (y : ℂ) * w)) x := by fun_prop
      have hce1 : ContinuousAt (fun y : ℝ ↦ Complex.exp (-(y : ℂ) * w)) x := by fun_prop
      have h1me : ContinuousAt (fun y : ℝ ↦ 1 - Complex.exp (-(y : ℂ) * w)) x :=
        continuousAt_const.fun_sub hce1
      have hp0c : ContinuousAt (fun y : ℝ ↦ (y : ℂ) * Complex.exp (-4 * (y : ℂ) * w)) x :=
        Complex.continuous_ofReal.continuousAt.fun_mul hce4
      have hp1c : ContinuousAt
          (fun y : ℝ ↦ (1 - 4 * (y : ℂ) * w) * Complex.exp (-4 * (y : ℂ) * w)) x := by
        fun_prop
      have hp2c : ContinuousAt
          (fun y : ℝ ↦ (-8 * w + 16 * (y : ℂ) * w ^ 2) * Complex.exp (-4 * (y : ℂ) * w)) x := by
        fun_prop
      have hh0c : ContinuousAt (fun y : ℝ ↦ (1 - Complex.exp (-(y : ℂ) * w))⁻¹) x :=
        h1me.inv₀ hne
      have hh1c : ContinuousAt
          (fun y : ℝ ↦ -w * Complex.exp (-(y : ℂ) * w) / (1 - Complex.exp (-(y : ℂ) * w)) ^ 2)
          x :=
        (continuousAt_const.fun_mul hce1).div (h1me.pow 2) (pow_ne_zero 2 hne)
      have hh2c : ContinuousAt
          (fun y : ℝ ↦ w ^ 2 * Complex.exp (-(y : ℂ) * w) * (1 + Complex.exp (-(y : ℂ) * w)) /
            (1 - Complex.exp (-(y : ℂ) * w)) ^ 3) x :=
        ((continuousAt_const.fun_mul hce1).fun_mul
          (continuousAt_const.fun_add hce1)).div (h1me.pow 3) (pow_ne_zero 3 hne)
      exact (((hp2c.fun_mul hh0c).fun_add
        ((continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (2 : ℂ)) x).fun_mul
          (hp1c.fun_mul hh1c))).fun_add (hp0c.fun_mul hh2c)).continuousWithinAt
    exact hc.congr fun x hx ↦ (hg_deriv_on_I₂ x hx).2.deriv
  have hg2_cont_Ici : ContinuousOn (deriv (deriv g)) (Set.Ici (0 : ℝ)) := by
    intro t ht
    rcases lt_or_ge t (1 / (2 * r)) with hlt | hge
    · have ht1 : t ∈ I₁ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht]
        exact hlt.trans (by
          rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) hr_pos]
          linarith)
      exact (h2_cont_I₁.continuousAt (hI₁_open.mem_nhds ht1)).continuousWithinAt
    · have ht2 : t ∈ I₂ := lt_of_lt_of_le (by positivity) hge
      exact (h2_cont_I₂.continuousAt (hI₂_open.mem_nhds ht2)).continuousWithinAt
  exact ⟨hg1_Ici, hg2_Ici, hg2_cont_Ici,
    fun t ht ↦ (hg_deriv_on_I₁ t ht).2.deriv,
    fun t ht ↦ (hg_deriv_on_I₂ t ht).2.deriv⟩

private lemma lambertKernel_deriv2_tail_bound {w : ℂ} (hw_ne : w ≠ 0)
    (hw_sec : (1 / 4 : ℝ) * ‖w‖ ≤ w.re) {t r δ₀ A₀ B₀ : ℝ}
    (hr_def : r = ‖w‖) (hδ₀_def : δ₀ = 1 - Real.exp (-1 / 8))
    (hA₀_def : A₀ = 8 / δ₀ + 2 / δ₀ ^ 2) (hB₀_def : B₀ = 16 / δ₀ + 8 / δ₀ ^ 2 + 2 / δ₀ ^ 3)
    (ht0 : 0 ≤ t) (htr : 1 / 2 ≤ t * r) :
    let E : ℂ := Complex.exp (-(t : ℂ) * w)
    ‖((-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)) * (1 - E)⁻¹ +
      2 * (((1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)) *
        (-w * E / (1 - E) ^ 2)) +
      ((t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)) *
        (w ^ 2 * E * (1 + E) / (1 - E) ^ 3)‖ ≤
    A₀ * (r * Real.exp (-r * t)) + B₀ * (r ^ 2 * t * Real.exp (-r * t)) := by
  intro E
  have hr_pos : 0 < r := hr_def ▸ norm_pos_iff.mpr hw_ne
  have hδ₀_pos : 0 < δ₀ := hδ₀_def ▸ sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have htw_re : 1 / 8 ≤ t * w.re := by nlinarith
  have hE_norm : ‖E‖ = Real.exp (-t * w.re) := by
    dsimp only [E]
    rw [Complex.norm_exp, show (-(t : ℂ) * w).re = -t * w.re by
      rw [show -(t : ℂ) * w = ((-t : ℝ) : ℂ) * w by push_cast; ring]
      simp [Complex.mul_re]]
  have hE_le1 : ‖E‖ ≤ Real.exp (-1 / 8) := by
    rw [hE_norm]
    exact Real.exp_le_exp.mpr (by linarith)
  have hE_le_one : ‖E‖ ≤ 1 := hE_le1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have h1mE_ge : δ₀ ≤ ‖1 - E‖ := by
    have h1' := norm_sub_norm_le (1 : ℂ) E
    rw [norm_one] at h1'
    linarith
  have h1pE_le : ‖1 + E‖ ≤ 2 := by
    refine (norm_add_le (1 : ℂ) E).trans ?_
    rw [norm_one]
    linarith
  have hE4_le : ‖Complex.exp (-4 * (t : ℂ) * w)‖ ≤ Real.exp (-r * t) := by
    rw [Complex.norm_exp, show (-4 * (t : ℂ) * w).re = -4 * t * w.re by
      rw [show -4 * (t : ℂ) * w = ((-4 * t : ℝ) : ℂ) * w by push_cast; ring]
      simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (by nlinarith [ht0])
  have hp0_le : ‖(t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)‖ ≤ t * Real.exp (-r * t) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hE4_le ht0
  have hp1_le : ‖(1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)‖ ≤
      (1 + 4 * t * r) * Real.exp (-r * t) := by
    rw [norm_mul]
    have htri : ‖1 - 4 * (t : ℂ) * w‖ ≤ 1 + 4 * t * r := by
      refine (norm_sub_le (1 : ℂ) (4 * (t : ℂ) * w)).trans ?_
      rw [norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg ht0, ← hr_def]
    exact mul_le_mul htri hE4_le (norm_nonneg _) (by positivity)
  have hp2_le : ‖(-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)‖ ≤
      (8 * r + 16 * t * r ^ 2) * Real.exp (-r * t) := by
    rw [norm_mul]
    have htri : ‖-8 * w + 16 * (t : ℂ) * w ^ 2‖ ≤ 8 * r + 16 * t * r ^ 2 := by
      refine (norm_add_le (-8 * w) (16 * (t : ℂ) * w ^ 2)).trans ?_
      rw [norm_mul, norm_neg, Complex.norm_ofNat, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg ht0, norm_pow, ← hr_def]
    exact mul_le_mul htri hE4_le (norm_nonneg _) (by positivity)
  have hh0_le : ‖(1 - E)⁻¹‖ ≤ 1 / δ₀ := by
    rw [norm_inv, one_div]
    exact inv_anti₀ hδ₀_pos h1mE_ge
  have hh1_le : ‖-w * E / (1 - E) ^ 2‖ ≤ r / δ₀ ^ 2 := by
    rw [norm_div, norm_mul, norm_neg, norm_pow, ← hr_def]
    have hnum : r * ‖E‖ ≤ r := by
      calc r * ‖E‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hE_le_one hr_pos.le
        _ = r := mul_one r
    exact div_le_div₀ hr_pos.le hnum (sq_pos_of_pos hδ₀_pos)
      (pow_le_pow_left₀ hδ₀_pos.le h1mE_ge 2)
  have hh2_le : ‖w ^ 2 * E * (1 + E) / (1 - E) ^ 3‖ ≤ 2 * r ^ 2 / δ₀ ^ 3 := by
    simp only [norm_div, norm_mul, norm_pow, ← hr_def]
    have hnum : r ^ 2 * ‖E‖ * ‖1 + E‖ ≤ 2 * r ^ 2 := by
      calc r ^ 2 * ‖E‖ * ‖1 + E‖ ≤ r ^ 2 * 1 * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hE_le_one (sq_nonneg r))
              h1pE_le (norm_nonneg _) (by positivity)
        _ = 2 * r ^ 2 := by ring
    exact div_le_div₀ (by positivity) hnum (pow_pos hδ₀_pos 3)
      (pow_le_pow_left₀ hδ₀_pos.le h1mE_ge 3)
  have hterm1 :
      ‖((-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)) * (1 - E)⁻¹‖ ≤
      (8 / δ₀) * (r * Real.exp (-r * t)) + (16 / δ₀) * (r ^ 2 * t * Real.exp (-r * t)) := by
    rw [norm_mul]
    calc ‖(-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)‖ * ‖(1 - E)⁻¹‖
        ≤ ((8 * r + 16 * t * r ^ 2) * Real.exp (-r * t)) * (1 / δ₀) :=
          mul_le_mul hp2_le hh0_le (norm_nonneg _) (by positivity)
      _ = (8 / δ₀) * (r * Real.exp (-r * t)) +
            (16 / δ₀) * (r ^ 2 * t * Real.exp (-r * t)) := by ring
  have hterm2 :
      ‖2 * (((1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)) *
        (-w * E / (1 - E) ^ 2))‖ ≤
      (2 / δ₀ ^ 2) * (r * Real.exp (-r * t)) +
        (8 / δ₀ ^ 2) * (r ^ 2 * t * Real.exp (-r * t)) := by
    rw [norm_mul, Complex.norm_ofNat, norm_mul]
    calc 2 * (‖(1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)‖ *
            ‖-w * E / (1 - E) ^ 2‖)
        ≤ 2 * (((1 + 4 * t * r) * Real.exp (-r * t)) * (r / δ₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp1_le hh1_le (norm_nonneg _) (by positivity)) zero_le_two
      _ = (2 / δ₀ ^ 2) * (r * Real.exp (-r * t)) +
            (8 / δ₀ ^ 2) * (r ^ 2 * t * Real.exp (-r * t)) := by ring
  have hterm3 :
      ‖((t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)) *
        (w ^ 2 * E * (1 + E) / (1 - E) ^ 3)‖ ≤
      (2 / δ₀ ^ 3) * (r ^ 2 * t * Real.exp (-r * t)) := by
    rw [norm_mul]
    calc ‖(t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)‖ *
            ‖w ^ 2 * E * (1 + E) / (1 - E) ^ 3‖
        ≤ (t * Real.exp (-r * t)) * (2 * r ^ 2 / δ₀ ^ 3) :=
          mul_le_mul hp0_le hh2_le (norm_nonneg _) (by positivity)
      _ = (2 / δ₀ ^ 3) * (r ^ 2 * t * Real.exp (-r * t)) := by ring
  have htri_all :
      ‖((-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)) * (1 - E)⁻¹ +
        2 * (((1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)) *
          (-w * E / (1 - E) ^ 2)) +
        ((t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)) *
          (w ^ 2 * E * (1 + E) / (1 - E) ^ 3)‖ ≤
      ‖((-8 * w + 16 * (t : ℂ) * w ^ 2) * Complex.exp (-4 * (t : ℂ) * w)) * (1 - E)⁻¹‖ +
        ‖2 * (((1 - 4 * (t : ℂ) * w) * Complex.exp (-4 * (t : ℂ) * w)) *
          (-w * E / (1 - E) ^ 2))‖ +
        ‖((t : ℂ) * Complex.exp (-4 * (t : ℂ) * w)) *
          (w ^ 2 * E * (1 + E) / (1 - E) ^ 3)‖ := by
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc _ ≤ ((8 / δ₀) * (r * Real.exp (-r * t)) + (16 / δ₀) * (r ^ 2 * t * Real.exp (-r * t))) +
        ((2 / δ₀ ^ 2) * (r * Real.exp (-r * t)) +
          (8 / δ₀ ^ 2) * (r ^ 2 * t * Real.exp (-r * t))) +
        (2 / δ₀ ^ 3) * (r ^ 2 * t * Real.exp (-r * t)) :=
      htri_all.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = A₀ * (r * Real.exp (-r * t)) + B₀ * (r ^ 2 * t * Real.exp (-r * t)) := by
        rw [hA₀_def, hB₀_def]
        ring

private lemma lambertKernel_deriv2_bound {w : ℂ} (hw_ne : w ≠ 0)
    (hw_sec : (1 / 4 : ℝ) * ‖w‖ ≤ w.re) {M₁ : ℝ}
    (hM₁_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖deriv (deriv phiKernel) z‖ ≤ M₁)
    {r δ₀ A₀ B₀ : ℝ} (hr_def : r = ‖w‖) (hδ₀_def : δ₀ = 1 - Real.exp (-1 / 8))
    (hA₀_def : A₀ = 8 / δ₀ + 2 / δ₀ ^ 2) (hB₀_def : B₀ = 16 / δ₀ + 8 / δ₀ ^ 2 + 2 / δ₀ ^ 3) :
    (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (lambertKernel w) (deriv (lambertKernel w) t) t) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (deriv (lambertKernel w)) (deriv (deriv (lambertKernel w)) t) t) ∧
    ContinuousOn (deriv (deriv (lambertKernel w))) (Set.Ici 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), ‖deriv (deriv (lambertKernel w)) t‖ ≤
      (if t ≤ 1 / (2 * r) then r * M₁ else 0) +
        A₀ * (r * Real.exp (-r * t)) +
        B₀ * (r ^ 2 * max t 0 * Real.exp (-r * t))) := by
  have hr_pos : 0 < r := hr_def ▸ norm_pos_iff.mpr hw_ne
  have hw_re_pos : 0 < w.re := by linarith
  have hδ₀_pos : 0 < δ₀ := hδ₀_def ▸ sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA₀_nn : 0 ≤ A₀ := by rw [hA₀_def]; positivity
  have hB₀_nn : 0 ≤ B₀ := by rw [hB₀_def]; positivity
  obtain ⟨hg1_Ici, hg2_Ici, hg2_cont_Ici, hg2_eq_I₁, hg2_eq_I₂⟩ :=
    lambertKernel_deriv2_Icc_Ioi hw_ne hw_re_pos
  refine ⟨hg1_Ici, hg2_Ici, hg2_cont_Ici, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hmax : max t 0 = t := max_eq_left ht0
  rcases le_or_gt t (1 / (2 * r)) with hle | hgt
  · have ht1 : t ∈ Metric.ball (0 : ℝ) (1 / r) := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
      exact hle.trans_lt (by
        rw [div_lt_div_iff_of_pos_left zero_lt_one (by positivity) hr_pos]
        linarith)
    have htw_cball : (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0, ← hr_def]
      exact (le_div_iff₀ hr_pos).mp (hle.trans_eq (by ring))
    rw [← hr_def] at hg2_eq_I₁
    rw [hg2_eq_I₁ t ht1, norm_mul, ← hr_def]
    have h1 : r * ‖deriv (deriv phiKernel) ((t : ℂ) * w)‖ ≤ r * M₁ :=
      mul_le_mul_of_nonneg_left (hM₁_bd _ htw_cball) hr_pos.le
    have h2 : 0 ≤ A₀ * (r * Real.exp (-r * t)) := by positivity
    have h3 : 0 ≤ B₀ * (r ^ 2 * t * Real.exp (-r * t)) := by positivity
    have h_if : (if t ≤ 1 / (2 * r) then r * M₁ else 0) = r * M₁ := by
      split_ifs <;> rfl
    rw [h_if, hmax]
    linarith
  · have ht2 : t ∈ Set.Ioi (0 : ℝ) := lt_trans (by positivity) hgt
    have htr : 1 / 2 ≤ t * r := by
      rw [← div_div] at hgt
      exact (div_le_iff₀ hr_pos).mp hgt.le
    have htail := lambertKernel_deriv2_tail_bound hw_ne hw_sec hr_def hδ₀_def hA₀_def hB₀_def
      ht0 htr
    have h_if : (if t ≤ 1 / (2 * r) then r * M₁ else 0) = 0 := by
      split_ifs <;> linarith
    rw [hg2_eq_I₂ t ht2, h_if, hmax, zero_add]
    exact htail

private lemma majorant_H_integral {M₁ A₀ B₀ r : ℝ} (hr_pos : 0 < r) :
    let H : ℝ → ℝ := fun t ↦
      (if t ≤ 1 / (2 * r) then r * M₁ else 0) +
        A₀ * (r * Real.exp (-r * t)) + B₀ * (r ^ 2 * max t 0 * Real.exp (-r * t))
    IntegrableOn H (Set.Ioi 0) ∧ ∫ t in Set.Ioi (0 : ℝ), H t = M₁ / 2 + A₀ + B₀ := by
  dsimp only
  have hint_exp : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-r * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), r * Real.exp (-r * t) = 1 := by
    have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ -Real.exp (-r * x)) (r * Real.exp (-r * t)) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-r * x)) (-r * Real.exp (-r * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
      convert h1.neg using 1
      ring
    have hlim : Tendsto (fun t : ℝ ↦ -Real.exp (-r * t)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop hr_pos).neg
    have hi : IntegrableOn (fun t : ℝ ↦ r * Real.exp (-r * t)) (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (hd 0).continuousAt.continuousWithinAt
        (fun t _ ↦ hd t) (fun t _ ↦ by positivity) hlim
    refine ⟨hi, ?_⟩
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hi hlim]
    simp
  have hint_ind := integrableOn_ite_le_Ioi (a := 1 / (2 * r)) (c := r * M₁) (by positivity)
  have hint_mul : IntegrableOn (fun t : ℝ ↦ r ^ 2 * max t 0 * Real.exp (-r * t)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), r ^ 2 * max t 0 * Real.exp (-r * t) = 1 := by
    have heq : Set.EqOn (fun t : ℝ ↦ r ^ 2 * max t 0 * Real.exp (-r * t))
        (fun t : ℝ ↦ r ^ 2 * (t * Real.exp (-r * t))) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [max_eq_left (le_of_lt ht)]
      ring
    have hi := (integral_Ioi_mul_exp_neg hr_pos).1.const_mul (r ^ 2)
    refine ⟨IntegrableOn.congr_fun hi heq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      (integral_Ioi_mul_exp_neg hr_pos).2]
    field_simp [hr_pos.ne']
  have h12 : IntegrableOn (fun t : ℝ ↦
      (if t ≤ 1 / (2 * r) then r * M₁ else 0) + A₀ * (r * Real.exp (-r * t))) (Set.Ioi 0) :=
    hint_ind.1.add (hint_exp.1.const_mul A₀)
  refine ⟨h12.add (hint_mul.1.const_mul B₀), ?_⟩
  rw [integral_add h12 (hint_mul.1.const_mul B₀),
    integral_add hint_ind.1 (hint_exp.1.const_mul A₀),
    hint_ind.2, integral_const_mul, hint_exp.2, integral_const_mul, hint_mul.2]
  field_simp [hr_pos.ne']

private lemma lambertKernel_pt_bound {w : ℂ} (hw_ne : w ≠ 0)
    (hw_sec : (1 / 4 : ℝ) * ‖w‖ ≤ w.re) {M₀ : ℝ}
    (hM₀_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖phiKernel z‖ ≤ M₀)
    {t : ℝ} (ht : 0 < t) :
    ‖lambertKernel w t‖ ≤
      (if t ≤ 1 / (2 * ‖w‖) then ‖w‖⁻¹ * M₀ else 0) +
        (1 / (1 - Real.exp (-1 / 8))) * (t * Real.exp (-w.re * t)) := by
  set r : ℝ := ‖w‖
  set δ₀ : ℝ := 1 - Real.exp (-1 / 8)
  have hr_pos : 0 < r := norm_pos_iff.mpr hw_ne
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  by_cases hle : t ≤ 1 / (2 * r)
  · have htw_ne : (t : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') hw_ne
    have htw_cball : (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      rw [← div_div] at hle
      exact (le_div_iff₀ hr_pos).mp hle
    have htw_ball : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball (by norm_num) htw_cball
    have hg_eq : lambertKernel w t = w⁻¹ * phiKernel ((t : ℂ) * w) := by
      dsimp only [lambertKernel]
      rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd ht (not_lt.mpr h_le)),
        phiKernel_eq_of_ne_zero htw_ne htw_ball]
      field_simp [hw_ne]
    rw [hg_eq, norm_mul, norm_inv]
    have h1 : r⁻¹ * ‖phiKernel ((t : ℂ) * w)‖ ≤ r⁻¹ * M₀ :=
      mul_le_mul_of_nonneg_left (hM₀_bd _ htw_cball) (inv_nonneg.mpr hr_pos.le)
    have h2 : 0 ≤ (1 / δ₀) * (t * Real.exp (-w.re * t)) := by positivity
    have h_if : (if t ≤ 1 / (2 * r) then r⁻¹ * M₀ else 0) = r⁻¹ * M₀ :=
      ite_eq_left_iff.mpr fun hne ↦ absurd hle hne
    rw [h_if]
    linarith
  · push Not at hle
    have htr : 1 / 2 < t * r := by
      rw [← div_div] at hle
      exact (div_lt_iff₀ hr_pos).mp hle
    have htw_re : 1 / 8 ≤ t * w.re := by nlinarith
    have hE_le : ‖Complex.exp (-(t : ℂ) * w)‖ ≤ Real.exp (-1 / 8) := by
      rw [Complex.norm_exp, show (-(t : ℂ) * w).re = -t * w.re by
        rw [show -(t : ℂ) * w = ((-t : ℝ) : ℂ) * w by push_cast; ring]
        simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by linarith)
    have hden_ge : δ₀ ≤ ‖1 - Complex.exp (-(t : ℂ) * w)‖ := by
      have h1' := norm_sub_norm_le (1 : ℂ) (Complex.exp (-(t : ℂ) * w))
      rw [norm_one] at h1'
      dsimp only [δ₀]
      linarith
    have hE4_le : ‖Complex.exp (-4 * (t : ℂ) * w)‖ ≤ Real.exp (-w.re * t) := by
      rw [Complex.norm_exp, show (-4 * (t : ℂ) * w).re = -4 * t * w.re by
        rw [show -4 * (t : ℂ) * w = ((-4 * t : ℝ) : ℂ) * w by push_cast; ring]
        simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr (by nlinarith [ht])
    have h_if : (if t ≤ 1 / (2 * r) then r⁻¹ * M₀ else 0) = 0 :=
      ite_eq_right_iff.mpr fun hle' ↦ absurd hle' (not_le.mpr hle)
    have hg_eq : lambertKernel w t =
        (t : ℂ) * Complex.exp (-4 * (t : ℂ) * w) / (1 - Complex.exp (-(t : ℂ) * w)) := by
      dsimp only [lambertKernel]
      rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd ht (not_lt.mpr h_le))]
    rw [hg_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, h_if]
    calc t * ‖Complex.exp (-4 * (t : ℂ) * w)‖ / ‖1 - Complex.exp (-(t : ℂ) * w)‖
        ≤ (t * Real.exp (-w.re * t)) / δ₀ :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hE4_le ht.le) hδ₀_pos hden_ge
      _ = 0 + (1 / δ₀) * (t * Real.exp (-w.re * t)) := by ring

private lemma lambertKernel_ibp_step {w : ℂ} {H : ℝ → ℝ}
    (hg1_Ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (lambertKernel w) (deriv (lambertKernel w) t) t)
    (hg2_Ici : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (deriv (lambertKernel w)) (deriv (deriv (lambertKernel w)) t) t)
    (hg2_cont_Ici : ContinuousOn (deriv (deriv (lambertKernel w))) (Set.Ici 0))
    (hH_int : IntegrableOn H (Set.Ioi 0))
    (hg2_bound : ∀ t ∈ Set.Ici (0 : ℝ), ‖deriv (deriv (lambertKernel w)) t‖ ≤ H t) (k : ℕ) :
    ‖(1 / 2 : ℂ) * (lambertKernel w (k : ℝ) + lambertKernel w ((k + 1 : ℕ) : ℝ)) -
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), lambertKernel w t‖ ≤
      (1 / 8 : ℝ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), H t := by
  have hk_sub : Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ici (0 : ℝ) :=
    fun t ht ↦ le_trans (Nat.cast_nonneg k) ht.1
  have hibp := second_ibp_unit_interval
    (fun t ht ↦ hg1_Ici t (hk_sub ht))
    (fun t ht ↦ hg2_Ici t (hk_sub ht))
    (hg2_cont_Ici.mono hk_sub)
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast, hibp, norm_neg]
  have hle1 : ‖∫ t in (k : ℝ)..((k : ℝ) + 1),
      (((1 / 2 : ℝ) * (t - k) * (t - (k + 1)) : ℝ) : ℂ) * deriv (deriv (lambertKernel w)) t‖ ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1),
        ‖(((1 / 2 : ℝ) * (t - k) * (t - (k + 1)) : ℝ) : ℂ) * deriv (deriv (lambertKernel w)) t‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hker_cont : ContinuousOn (fun t : ℝ ↦
      ‖(((1 / 2 : ℝ) * (t - k) * (t - (k + 1)) : ℝ) : ℂ) *
        deriv (deriv (lambertKernel w)) t‖)
      (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
    have h1 : Continuous (fun t : ℝ ↦ (((1 / 2 : ℝ) * (t - k) * (t - (k + 1)) : ℝ) : ℂ)) := by
      fun_prop
    have h2 : ContinuousOn (deriv (deriv (lambertKernel w)))
        (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
      rw [hcast, Set.uIcc_of_le (by linarith)]
      exact hg2_cont_Ici.mono hk_sub
    have h2' : ContinuousOn (deriv (deriv (lambertKernel w)))
        (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
      simpa [hcast] using h2
    exact (h1.continuousOn.mul h2').norm
  have hH_ii : IntervalIntegrable (fun t : ℝ ↦ (1 / 8 : ℝ) * H t)
      volume (k : ℝ) ((k : ℝ) + 1) := by
    have hi_ioc : IntegrableOn H (Set.Ioc (k : ℝ) ((k : ℝ) + 1)) :=
      hH_int.mono_set (fun t ht ↦ lt_of_le_of_lt (Nat.cast_nonneg k) ht.1)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hi_ioc).const_mul _
  have hle2 : ∫ t in (k : ℝ)..((k : ℝ) + 1),
      ‖(((1 / 2 : ℝ) * (t - k) * (t - (k + 1)) : ℝ) : ℂ) * deriv (deriv (lambertKernel w)) t‖ ≤
      ∫ t in (k : ℝ)..((k : ℝ) + 1), (1 / 8 : ℝ) * H t := by
    refine intervalIntegral.integral_mono_on (by linarith) hker_cont.intervalIntegrable hH_ii
      fun t ht ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (quad_kernel_norm_le ht) (hg2_bound t (hk_sub ht))
      (norm_nonneg _) (by positivity)
  rw [intervalIntegral.integral_const_mul] at hle2
  exact hle1.trans hle2

private lemma lambertKernel_sum_bound {w : ℂ} {H : ℝ → ℝ} {S C : ℝ}
    (hg_cont_Ici : ContinuousOn (lambertKernel w) (Set.Ici 0))
    (hH_int : IntegrableOn H (Set.Ioi 0))
    (hH_nn : ∀ t : ℝ, 0 ≤ H t)
    (hH_val : ∫ t in Set.Ioi (0 : ℝ), H t = S)
    (hC_eq : C = (1 / 8 : ℝ) * S)
    (hstep : ∀ k : ℕ,
      ‖(1 / 2 : ℂ) * (lambertKernel w (k : ℝ) + lambertKernel w ((k + 1 : ℕ) : ℝ)) -
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), lambertKernel w t‖ ≤
        (1 / 8 : ℝ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), H t)
    (N : ℕ) :
    ‖(∑ k ∈ Finset.range (N + 1), lambertKernel w ((k + 1 : ℕ) : ℝ)) -
      ((∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), lambertKernel w t) - 1 / (2 * w))‖ ≤
      (1 / 2 : ℝ) * ‖lambertKernel w ((N + 1 : ℕ) : ℝ)‖ + C := by
  let g := lambertKernel w
  have hg_zero : g 0 = 1 / w := by
    dsimp only [g, lambertKernel]
    simp [phiKernel_zero]
  have htel : ∑ k ∈ Finset.range (N + 1),
      ((1 / 2 : ℂ) * (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ))) =
      (1 / 2 : ℂ) * g 0 + (∑ k ∈ Finset.range (N + 1), g ((k + 1 : ℕ) : ℝ)) -
        (1 / 2 : ℂ) * g ((N + 1 : ℕ) : ℝ) := by
    induction N with
    | zero => simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hsr : ∑ k ∈ Finset.range (m + 1 + 1), g ((k + 1 : ℕ) : ℝ) =
          (∑ k ∈ Finset.range (m + 1), g ((k + 1 : ℕ) : ℝ)) +
            g ((m + 1 + 1 : ℕ) : ℝ) := Finset.sum_range_succ _ (m + 1)
      rw [hsr]
      ring
  have hint_g : ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), g t =
      ∑ k ∈ Finset.range (N + 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
    symm
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (a := fun k : ℕ ↦ (k : ℝ)) (n := N + 1) fun k _ ↦ by
      have hucc : Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Ici (0 : ℝ) := by
        have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        rw [Set.uIcc_of_le hle]
        exact fun t ht ↦ le_trans (Nat.cast_nonneg k) ht.1
      exact (hg_cont_Ici.mono hucc).intervalIntegrable
  have hint_H : ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), H t =
      ∑ k ∈ Finset.range (N + 1), ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), H t := by
    symm
    simpa using intervalIntegral.sum_integral_adjacent_intervals
      (f := H) (a := fun k : ℕ ↦ (k : ℝ)) (n := N + 1) fun k _ ↦ by
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact hH_int.mono_set (fun t ht ↦ lt_of_le_of_lt (Nat.cast_nonneg k) ht.1)
  have hint_H_le : ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), H t ≤ S := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _), ← hH_val]
    exact setIntegral_mono_set hH_int (Eventually.of_forall hH_nn)
      Set.Ioc_subset_Ioi_self.eventuallySubset
  have hdiff_sum : (∑ k ∈ Finset.range (N + 1), g ((k + 1 : ℕ) : ℝ)) -
      ((∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), g t) - 1 / (2 * w)) =
      (∑ k ∈ Finset.range (N + 1),
        ((1 / 2 : ℂ) * (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) -
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t)) +
        (1 / 2 : ℂ) * g ((N + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, htel, ← hint_g, hg_zero]
    ring
  rw [hdiff_sum]
  have htri := norm_add_le
    (∑ k ∈ Finset.range (N + 1),
      ((1 / 2 : ℂ) * (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) -
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t))
    ((1 / 2 : ℂ) * g ((N + 1 : ℕ) : ℝ))
  have hsum1 : ‖∑ k ∈ Finset.range (N + 1),
      ((1 / 2 : ℂ) * (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) -
        ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t)‖ ≤ C := by
    calc ‖∑ k ∈ Finset.range (N + 1),
          ((1 / 2 : ℂ) * (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) -
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t)‖
        ≤ ∑ k ∈ Finset.range (N + 1),
            ‖(1 / 2 : ℂ) * (g (k : ℝ) + g ((k + 1 : ℕ) : ℝ)) -
              ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            (1 / 8 : ℝ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), H t :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (1 / 8 : ℝ) * ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), H t := by
          rw [← Finset.mul_sum, hint_H]
      _ ≤ (1 / 8 : ℝ) * S := mul_le_mul_of_nonneg_left hint_H_le (by positivity)
      _ = C := hC_eq.symm
  have hlast : ‖(1 / 2 : ℂ) * g ((N + 1 : ℕ) : ℝ)‖ =
      (1 / 2 : ℝ) * ‖g ((N + 1 : ℕ) : ℝ)‖ := by
    rw [norm_mul, Complex.norm_div, norm_one, Complex.norm_ofNat]
  linarith

private lemma lambertKernel_summable {w : ℂ} (hw_re_pos : 0 < w.re)
    {M₀ : ℝ}
    (hg_pt_bd : ∀ t : ℝ, 0 < t → ‖lambertKernel w t‖ ≤
      (if t ≤ 1 / (2 * ‖w‖) then ‖w‖⁻¹ * M₀ else 0) +
        (1 / (1 - Real.exp (-1 / 8))) * (t * Real.exp (-w.re * t))) :
    Summable (fun k : ℕ ↦ lambertKernel w ((k + 1 : ℕ) : ℝ)) := by
  set r : ℝ := ‖w‖
  set δ₀ : ℝ := 1 - Real.exp (-1 / 8)
  let K : ℕ := Nat.floor (1 / (2 * r)) + 1
  have hfin : Summable (fun k : ℕ ↦
      if ((k + 1 : ℕ) : ℝ) ≤ 1 / (2 * r) then r⁻¹ * M₀ else 0) := by
    refine summable_of_ne_finset_zero (s := Finset.range K) fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hgt : ¬(((k + 1 : ℕ) : ℝ) ≤ 1 / (2 * r)) := by
      have hlt := Nat.lt_of_floor_lt (by omega : Nat.floor (1 / (2 * r)) < k + 1)
      push_cast at hlt ⊢
      exact not_le.mpr hlt
    split_ifs
    rfl
  have hgeom : Summable (fun k : ℕ ↦
      (1 / δ₀) * (((k + 1 : ℕ) : ℝ) * Real.exp (-w.re) ^ (k + 1))) := by
    have hs := (hasSum_coe_mul_geometric_of_norm_lt_one (r := Real.exp (-w.re))
      (by rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith)).summable
    have hs1 := (summable_nat_add_iff 1).mpr hs
    exact hs1.mul_left (1 / δ₀)
  refine (hfin.add hgeom).of_norm_bounded fun k ↦ ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hbd := hg_pt_bd ((k + 1 : ℕ) : ℝ) hk_pos
  have hexp_pow : Real.exp (-w.re * ((k + 1 : ℕ) : ℝ)) = Real.exp (-w.re) ^ (k + 1) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rwa [hexp_pow] at hbd

private lemma lambertKernel_integral_eq {w : ℂ} (hw_ne : w ≠ 0) (hw_re_pos : 0 < w.re)
    (hg_int : IntegrableOn (lambertKernel w) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0 : ℝ), lambertKernel w t = (c₀_exact : ℂ) / w ^ 2 ∧
    Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), lambertKernel w t)
      atTop (𝓝 ((c₀_exact : ℂ) / w ^ 2)) := by
  have hg_int_val : ∫ t in Set.Ioi (0 : ℝ), lambertKernel w t = (c₀_exact : ℂ) / w ^ 2 := by
    have hcongr : Set.EqOn (lambertKernel w) (fun t : ℝ ↦ w⁻¹ *
        ((t : ℂ) * w * Complex.exp (-4 * (t : ℂ) * w) /
          (1 - Complex.exp (-(t : ℂ) * w)))) (Set.Ioi 0) := by
      intro t ht
      dsimp only [lambertKernel]
      rw [ite_eq_right_iff.mpr (fun h_le ↦ absurd ht (not_lt.mpr h_le))]
      field_simp [hw_ne]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      laplace_lambert_integral hw_re_pos]
    ring
  refine ⟨hg_int_val, ?_⟩
  rw [← hg_int_val]
  have h1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hg_int
    tendsto_natCast_atTop_atTop
  exact h1.comp (tendsto_add_atTop_nat 1)

private lemma trapezoidal_lambert_limit_le {w : ℂ} {C : ℝ}
    (hg_sum : Summable (fun k : ℕ ↦ lambertKernel w ((k + 1 : ℕ) : ℝ)))
    (hg_lim_int : Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), lambertKernel w t)
      atTop (𝓝 ((c₀_exact : ℂ) / w ^ 2)))
    (hsum_bound : ∀ N : ℕ,
      ‖(∑ k ∈ Finset.range (N + 1), lambertKernel w ((k + 1 : ℕ) : ℝ)) -
        ((∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), lambertKernel w t) - 1 / (2 * w))‖ ≤
        (1 / 2 : ℝ) * ‖lambertKernel w ((N + 1 : ℕ) : ℝ)‖ + C) :
    ‖(∑' k : ℕ, ((k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * w) /
      (1 - Complex.exp (-(k + 1 : ℂ) * w)))) -
      ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w))‖ ≤ C := by
  let L : ℕ → ℂ := fun k ↦ lambertKernel w ((k + 1 : ℕ) : ℝ)
  have hg_succ : ∀ k : ℕ, L k =
      (k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * w) /
        (1 - Complex.exp (-(k + 1 : ℂ) * w)) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have heq : L k = ((k + 1 : ℕ) : ℂ) * Complex.exp (-4 * ((k + 1 : ℕ) : ℂ) * w) /
        (1 - Complex.exp (-((k + 1 : ℕ) : ℂ) * w)) := by
      dsimp only [L, lambertKernel]
      exact ite_eq_right_iff.mpr (fun h_le ↦ absurd hk_pos (not_lt.mpr h_le))
    simpa only [Nat.cast_add, Nat.cast_one] using heq
  have hg_tail : Tendsto (fun N : ℕ ↦ L N) atTop (𝓝 0) :=
    hg_sum.tendsto_atTop_zero
  have htend_part : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), L k)
      atTop (𝓝 (∑' k : ℕ, L k)) :=
    hg_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_int : Tendsto
      (fun N : ℕ ↦ (∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), lambertKernel w t) - 1 / (2 * w))
      atTop (𝓝 ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w))) :=
    hg_lim_int.sub_const (1 / (2 * w))
  have htend_lhs : Tendsto (fun N : ℕ ↦
      ‖(∑ k ∈ Finset.range (N + 1), L k) -
        ((∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), lambertKernel w t) - 1 / (2 * w))‖)
      atTop (𝓝 ‖(∑' k : ℕ, L k) - ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w))‖) :=
    (htend_part.sub htend_int).norm
  have htend_rhs : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ‖L N‖ + C) atTop (𝓝 C) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ‖L N‖ + C)
        atTop (𝓝 ((1 / 2 : ℝ) * ‖(0 : ℂ)‖ + C)) :=
      (hg_tail.norm.const_mul (1 / 2 : ℝ)).add_const C
    rwa [norm_zero, mul_zero, zero_add] at h0
  have hle_lim := le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall hsum_bound)
  have htsum_eq : ∑' k : ℕ, L k = ∑' k : ℕ,
      (k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * w) /
        (1 - Complex.exp (-(k + 1 : ℂ) * w)) := tsum_congr hg_succ
  rwa [htsum_eq] at hle_lim

private lemma lambertKernel_integrableOn {w : ℂ} (hw_ne : w ≠ 0) (hw_re_pos : 0 < w.re)
    {M₀ : ℝ} (hg_cont_Ici : ContinuousOn (lambertKernel w) (Set.Ici 0))
    (hg_pt_bd : ∀ t : ℝ, 0 < t → ‖lambertKernel w t‖ ≤
      (if t ≤ 1 / (2 * ‖w‖) then ‖w‖⁻¹ * M₀ else 0) +
        (1 / (1 - Real.exp (-1 / 8))) * (t * Real.exp (-w.re * t))) :
    IntegrableOn (lambertKernel w) (Set.Ioi 0) := by
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hδ₀_pos : 0 < 1 - Real.exp (-1 / 8) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hi_ind := integrableOn_ite_le_Ioi (a := 1 / (2 * ‖w‖)) (c := ‖w‖⁻¹ * M₀) (by positivity)
  have hi_maj : IntegrableOn (fun t : ℝ ↦
      (if t ≤ 1 / (2 * ‖w‖) then ‖w‖⁻¹ * M₀ else 0) +
        (1 / (1 - Real.exp (-1 / 8))) * (t * Real.exp (-w.re * t))) (Set.Ioi 0) :=
    hi_ind.1.add ((integral_Ioi_mul_exp_neg hw_re_pos).1.const_mul (1 / (1 - Real.exp (-1 / 8))))
  refine hi_maj.mono'
    ((hg_cont_Ici.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hg_pt_bd t ht

private lemma exists_phiKernel_bound :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖phiKernel z‖ ≤ M₀ := by
  have hphi_diff : DifferentiableOn ℂ phiKernel (Metric.ball 0 1) :=
    (differentiable_id.const_mul (-4)).cexp.differentiableOn.div
      differentiable_psiSeries.differentiableOn fun z hz ↦ psiSeries_ne_zero_of_mem_ball hz
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (hphi_diff.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  exact ⟨max M₀ 0, le_max_right _ _, fun z hz ↦ (hM₀ z hz).trans (le_max_left _ _)⟩

private lemma trapezoidal_lambert_bound_at
    {M₁ : ℝ} (hM₁_nn : 0 ≤ M₁)
    (hM₁_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖deriv (deriv phiKernel) z‖ ≤ M₁)
    {w : ℂ} (hw_ne : w ≠ 0) (hw_sec : (1 / 4 : ℝ) * ‖w‖ ≤ w.re) :
    ‖(∑' k : ℕ, ((k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * w) /
      (1 - Complex.exp (-(k + 1 : ℂ) * w)))) -
      ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w))‖ ≤
      (1 / 8 : ℝ) * (M₁ / 2 + (8 / (1 - Real.exp (-1 / 8)) + 2 / (1 - Real.exp (-1 / 8)) ^ 2) +
        (16 / (1 - Real.exp (-1 / 8)) + 8 / (1 - Real.exp (-1 / 8)) ^ 2 +
          2 / (1 - Real.exp (-1 / 8)) ^ 3)) := by
  let δ₀ : ℝ := 1 - Real.exp (-1 / 8)
  let A₀ : ℝ := 8 / δ₀ + 2 / δ₀ ^ 2
  let B₀ : ℝ := 16 / δ₀ + 8 / δ₀ ^ 2 + 2 / δ₀ ^ 3
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hw_re_pos : 0 < w.re := by linarith
  have hδ₀_pos : 0 < δ₀ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA₀_nn : 0 ≤ A₀ := by positivity
  have hB₀_nn : 0 ≤ B₀ := by positivity
  obtain ⟨hg1_Ici, hg2_Ici, hg2_cont_Ici, hg2_bound⟩ :=
    lambertKernel_deriv2_bound hw_ne hw_sec hM₁_bd rfl rfl rfl rfl
  let H : ℝ → ℝ := fun t ↦
    (if t ≤ 1 / (2 * ‖w‖) then ‖w‖ * M₁ else 0) +
      A₀ * (‖w‖ * Real.exp (-‖w‖ * t)) + B₀ * (‖w‖ ^ 2 * max t 0 * Real.exp (-‖w‖ * t))
  have hH_nn : ∀ t : ℝ, 0 ≤ H t := by
    intro t
    have h1 : 0 ≤ (if t ≤ 1 / (2 * ‖w‖) then ‖w‖ * M₁ else 0) := by split_ifs <;> positivity
    have h2 : 0 ≤ A₀ * (‖w‖ * Real.exp (-‖w‖ * t)) :=
      mul_nonneg hA₀_nn (mul_nonneg hr_pos.le (Real.exp_pos _).le)
    have h3 : 0 ≤ B₀ * (‖w‖ ^ 2 * max t 0 * Real.exp (-‖w‖ * t)) :=
      mul_nonneg hB₀_nn (mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _))
        (Real.exp_pos _).le)
    exact add_nonneg (add_nonneg h1 h2) h3
  obtain ⟨hH_int, hH_val⟩ := majorant_H_integral (M₁ := M₁) (A₀ := A₀) (B₀ := B₀) hr_pos
  have hg_cont_Ici : ContinuousOn (lambertKernel w) (Set.Ici 0) :=
    fun t ht ↦ (hg1_Ici t ht).continuousAt.continuousWithinAt
  have hstep := lambertKernel_ibp_step hg1_Ici hg2_Ici hg2_cont_Ici hH_int hg2_bound
  have hsum_bound := lambertKernel_sum_bound hg_cont_Ici hH_int hH_nn hH_val rfl hstep
  obtain ⟨M₀, -, hM₀_bd⟩ := exists_phiKernel_bound
  have hg_pt_bd : ∀ t : ℝ, 0 < t → ‖lambertKernel w t‖ ≤
      (if t ≤ 1 / (2 * ‖w‖) then ‖w‖⁻¹ * M₀ else 0) +
        (1 / (1 - Real.exp (-1 / 8))) * (t * Real.exp (-w.re * t)) :=
    fun t ht ↦ lambertKernel_pt_bound hw_ne hw_sec hM₀_bd ht
  have hg_int := lambertKernel_integrableOn hw_ne hw_re_pos hg_cont_Ici hg_pt_bd
  have hg_lim_int := (lambertKernel_integral_eq hw_ne hw_re_pos hg_int).2
  have hg_sum := lambertKernel_summable hw_re_pos hg_pt_bd
  exact trapezoidal_lambert_limit_le hg_sum hg_lim_int hsum_bound

/-- Second-order Euler–Maclaurin / trapezoidal bound on the sector `w.re ≥ (1 / 4) * ‖w‖`:
`‖∑_{k ≥ 1} k e^{-4kw} / (1 - e^{-kw}) - (c₀_exact / w^2 - 1 / (2w))‖ ≤ C`. -/
theorem trapezoidal_lambert_bound :
    ∃ C : ℝ, ∀ {w : ℂ}, w ≠ 0 → (1 / 4 : ℝ) * ‖w‖ ≤ w.re →
      ‖(∑' k : ℕ, ((k + 1 : ℂ) * Complex.exp (-4 * (k + 1 : ℂ) * w) /
        (1 - Complex.exp (-(k + 1 : ℂ) * w)))) -
        ((c₀_exact : ℂ) / w ^ 2 - 1 / (2 * w))‖ ≤ C := by
  obtain ⟨M₁, hM₁_nn, hM₁_bd⟩ := exists_bound_deriv_deriv_phiKernel
  refine ⟨(1 / 8 : ℝ) * (M₁ / 2 + (8 / (1 - Real.exp (-1 / 8)) + 2 / (1 - Real.exp (-1 / 8)) ^ 2) +
      (16 / (1 - Real.exp (-1 / 8)) + 8 / (1 - Real.exp (-1 / 8)) ^ 2 +
        2 / (1 - Real.exp (-1 / 8)) ^ 3)),
    fun {w} hw_ne hw_sec ↦ trapezoidal_lambert_bound_at hM₁_nn hM₁_bd hw_ne hw_sec⟩

end Papers.arxiv_2202_05455
