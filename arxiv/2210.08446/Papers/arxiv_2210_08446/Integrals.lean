module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area and volume of a hyperboloid of one
   sheet via Mellin-Barnes type contour integration", arXiv:2210.08446 (v1),
   https://arxiv.org/abs/2210.08446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Definite Hypergeometric Integrals for the Hyperboloid of One Sheet

This module formalizes the Section 2 definite hypergeometric integral evaluations of Pathan,
Qureshi, and Majid under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Elliptic trigonometric power integrals**:
   - `Papers.arxiv_2210_08446.theorem1_complex` and `Papers.arxiv_2210_08446.theorem1` for
     `0 < lam ≤ sigma`, proved via symmetry reduction to `[0, π / 2]`, negative-binomial power
     series expansion, termwise Wallis integration, and Euler's hypergeometric transformation;
   - `Papers.arxiv_2210_08446.theorem2_complex` and `Papers.arxiv_2210_08446.theorem2` for
     `0 < sigma ≤ lam`, deduced by the quarter-period reflection `θ ↦ π / 2 - θ`.
2. **Radial hypergeometric integrals**:
   - `Papers.arxiv_2210_08446.integral_cpow_div_cpow_sub_one` and its real specialization
     `Papers.arxiv_2210_08446.integral_rpow_div_rpow_sub_one` for `1 ≤ lam` and `s < 1`, proved
     by the substitution `u = 1 - 1 / r ^ 2` and termwise integration of `(1 - u) ^ (-2)`;
   - `Papers.arxiv_2210_08446.theorem3_complex` for `1 ≤ lam`, `s.re < 1`, and `∀ n : ℕ, s ≠ -n`,
     via principal-branch continuation across `1 - r ^ 2 < 0` and the Gamma recurrence.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Polynomial Real
open scoped Asymptotics ENNReal Nat Topology

namespace Papers.arxiv_2210_08446

section Helpers

private lemma eval_ascPochhammer_succ_left_helper {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma integral_cos_pow_two_mul_half_pi (n : ℕ) :
    ∫ theta in (0 : ℝ)..(Real.pi / 2), Real.cos theta ^ (2 * n) =
      (Real.pi / 2) * ((ascPochhammer ℝ n).eval (1 / 2) / (n ! : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (n := 2 * n)
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, hrec, ih]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    have hpow : (0 : ℝ) ^ (2 * n + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [hpow]
    field_simp [hn1, hnf]
    ring

private lemma ofReal_ascPochhammer_eval (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  change Complex.ofRealHom ((ascPochhammer ℝ n).eval r) = _
  rw [← Polynomial.eval_map_apply, ascPochhammer_map]
  rfl

private lemma ofReal_ordinaryHypergeometric (a b c x : ℝ) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul]
  push_cast
  rw [ofReal_ascPochhammer_eval n a, ofReal_ascPochhammer_eval n b, ofReal_ascPochhammer_eval n c]

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (((a / b : ℝ) : ℂ)) ^ z = ((a : ℂ) ^ z) / ((b : ℂ) ^ z) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hab_ne : (((a / b : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'
  rw [Complex.cpow_def_of_ne_zero hab_ne, Complex.cpow_def_of_ne_zero ha_ne,
    Complex.cpow_def_of_ne_zero hb_ne, ← Complex.exp_sub]
  congr 1
  have hlog : Complex.log (((a / b : ℝ) : ℂ)) = Complex.log (a : ℂ) - Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
      ← Complex.ofReal_log (div_pos ha hb).le, Real.log_div ha.ne' hb.ne', Complex.ofReal_sub]
  rw [hlog, sub_mul]

private lemma ofReal_rpow_cpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (z : ℂ) :
    ((x ^ y : ℝ) : ℂ) ^ z = (x : ℂ) ^ ((y : ℂ) * z) :=
  (Complex.cpow_mul_ofReal_nonneg hx y z).symm

private lemma ofReal_cpow_of_neg {x : ℝ} (hx : x < 0) (z : ℂ) :
    ((x : ℝ) : ℂ) ^ z = (((-x : ℝ) : ℂ) ^ z) * Complex.exp ((Real.pi : ℂ) * Complex.I * z) := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
  have hnx_ne : ((-x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_pos.mpr hx).ne'
  rw [Complex.cpow_def_of_ne_zero hx_ne, Complex.cpow_def_of_ne_zero hnx_ne, ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (x : ℂ) = Complex.log ((-x : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    simp only [Complex.log, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hx,
      abs_of_pos (neg_pos.mpr hx), Real.log_neg_eq_log, Complex.arg_ofReal_of_neg hx,
      Complex.arg_ofReal_of_nonneg (neg_pos.mpr hx).le, Complex.ofReal_zero, zero_mul, add_zero]
  rw [hlog, add_mul]

private lemma integral_even_pi_symmetric {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_even : ∀ theta : ℝ, f (-theta) = f theta)
    (hf_symm : ∀ theta : ℝ, f (Real.pi - theta) = f theta) :
    ∫ theta in (-Real.pi)..Real.pi, f theta = 4 * ∫ theta in (0 : ℝ)..(Real.pi / 2), f theta := by
  have h1 : ∫ theta in (-Real.pi)..Real.pi, f theta =
      (∫ theta in (-Real.pi)..0, f theta) + (∫ theta in (0 : ℝ)..Real.pi, f theta) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have h2 : ∫ theta in (-Real.pi)..0, f theta = ∫ theta in (0 : ℝ)..Real.pi, f theta := by
    have hneg := intervalIntegral.integral_comp_neg f (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hneg
    rw [← hneg]
    exact intervalIntegral.integral_congr fun theta _ ↦ (hf_even theta).symm
  have h3 : ∫ theta in (0 : ℝ)..Real.pi, f theta =
      (∫ theta in (0 : ℝ)..(Real.pi / 2), f theta) +
        (∫ theta in (Real.pi / 2)..Real.pi, f theta) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have h4 : ∫ theta in (Real.pi / 2)..Real.pi, f theta =
      ∫ theta in (0 : ℝ)..(Real.pi / 2), f theta := by
    have hsub := intervalIntegral.integral_comp_sub_left f Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    rw [← hsub]
    exact intervalIntegral.integral_congr fun theta _ ↦ (hf_symm theta).symm
  rw [h1, h2, h3, h4]
  ring

private lemma integral_periodic_two_pi_shift {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_per : ∀ theta : ℝ, f (theta + 2 * Real.pi) = f theta) :
    ∫ theta in (-Real.pi)..Real.pi, f theta =
      ∫ theta in (-Real.pi / 2)..(3 * Real.pi / 2), f theta := by
  have h1 : ∫ theta in (-Real.pi)..Real.pi, f theta =
      (∫ theta in (-Real.pi)..(-Real.pi / 2), f theta) +
        (∫ theta in (-Real.pi / 2)..Real.pi, f theta) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have h2 : ∫ theta in (-Real.pi)..(-Real.pi / 2), f theta =
      ∫ theta in Real.pi..(3 * Real.pi / 2), f theta := by
    have hshift := intervalIntegral.integral_comp_add_right f (2 * Real.pi)
      (a := -Real.pi) (b := -Real.pi / 2)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring] at hshift
    rw [← hshift]
    exact intervalIntegral.integral_congr fun theta _ ↦ (hf_per theta).symm
  have h3 : (∫ theta in (-Real.pi / 2)..Real.pi, f theta) +
      (∫ theta in Real.pi..(3 * Real.pi / 2), f theta) =
      ∫ theta in (-Real.pi / 2)..(3 * Real.pi / 2), f theta :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
  rw [h1, h2, add_comm, h3]

private lemma integral_cpow_Ioo {x : ℝ} (hx : 0 < x) {w : ℂ} (hw : -1 < w.re) :
    ∫ u in (0 : ℝ)..x, (u : ℂ) ^ w = (x : ℂ) ^ (w + 1) / (w + 1) := by
  have hw1_re : 0 < (w + 1).re := by simp; linarith
  have hw1_ne : w + 1 ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw1_re; exact lt_irrefl 0 hw1_re
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (w + 1) / (w + 1)
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) x, HasDerivAt F ((u : ℂ) ^ w) u := by
    intro u hu
    have hw1_neg : w ≠ -1 := fun h ↦ hw1_ne (by linear_combination h)
    exact hasDerivAt_ofReal_cpow_const' hu.1.ne' hw1_neg
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ w) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
    have hmeas :
        AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ w) (volume.restrict (Set.Ioo 0 x)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioo
      exact (Complex.continuousAt_ofReal_cpow_const u w
        (Or.inr hu.1.ne')).continuousWithinAt (s := Set.Ioo 0 x)
    have hnorm : IntegrableOn (fun u : ℝ ↦ u ^ w.re) (Set.Ioo (0 : ℝ) x) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le]
      exact intervalIntegral.intervalIntegrable_rpow' hw
    have hfin : HasFiniteIntegral (fun u : ℝ ↦ (u : ℂ) ^ w) (volume.restrict (Set.Ioo 0 x)) := by
      refine hnorm.2.congr' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      simp only [Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
        Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le w.re)]
    exact ⟨hmeas, hfin⟩
  have htend0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun u : ℝ ↦ ‖F u‖) =ᶠ[𝓝[>] (0 : ℝ)] fun u : ℝ ↦ u ^ (w + 1).re / ‖w + 1‖ :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu ↦ by
        simp only [F, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    refine Tendsto.congr' heq.symm ?_
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (w + 1).re / ‖w + 1‖) 0 :=
      (Real.continuous_rpow_const hw1_re.le).continuousAt.div_const _
    have h0 : (0 : ℝ) ^ (w + 1).re / ‖w + 1‖ = 0 := by
      rw [Real.zero_rpow hw1_re.ne', zero_div]
    have hcont' : Tendsto (fun u : ℝ ↦ u ^ (w + 1).re / ‖w + 1‖) (𝓝 0) (𝓝 0) := by
      simpa only [h0] using hcont.tendsto
    exact hcont'.mono_left nhdsWithin_le_nhds
  have htendx : Tendsto F (𝓝[<] x) (𝓝 (F x)) := by
    have hcont : ContinuousAt F x :=
      (Complex.continuousAt_ofReal_cpow_const x (w + 1) (Or.inr hx.ne')).div_const _
    exact hcont.continuousWithinAt
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx hderiv hint htend0 htendx
  simpa only [F, sub_zero] using hftc

private lemma integral_cpow_mul_one_sub_cpow_neg_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {s : ℂ} (hs : s.re < 1) :
    ∫ u in (0 : ℝ)..x, ((u : ℂ) ^ (-s)) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ)) =
      ((x : ℂ) ^ (1 - s) / (1 - s)) *
        ordinaryHypergeometric (2 : ℂ) (1 - s) (2 - s) (x : ℂ) := by
  have h1s_re : 0 < (1 - s).re := by simp; linarith
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h1s_re; exact lt_irrefl 0 h1s_re
  let h : ℕ → ℝ → ℂ := fun n u ↦
    ((ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)) * ((u : ℂ) ^ ((n : ℂ) - s))
  have hh_int : ∀ n : ℕ, Integrable (h n) (volume.restrict (Set.Ioo (0 : ℝ) x)) := by
    intro n
    have hmeas : AEStronglyMeasurable (h n) (volume.restrict (Set.Ioo (0 : ℝ) x)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_Ioo
      have h1 := (Complex.continuousAt_ofReal_cpow_const u ((n : ℂ) - s)
        (Or.inr hu.1.ne')).continuousWithinAt (s := Set.Ioo 0 x)
      exact continuousWithinAt_const.mul h1
    have hnorm_int : IntegrableOn
        (fun u : ℝ ↦ ‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ * u ^ ((n : ℝ) - s.re))
        (Set.Ioo (0 : ℝ) x) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hx0.le]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith [Nat.cast_nonneg (α := ℝ) n] :
        -1 < (n : ℝ) - s.re)).const_mul _
    have hfin : HasFiniteIntegral (h n) (volume.restrict (Set.Ioo (0 : ℝ) x)) := by
      refine hnorm_int.2.congr' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      dsimp only [h]
      have hre : ((n : ℂ) - s).re = (n : ℝ) - s.re := by simp
      simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, hre,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hu.1.le _))]
    exact ⟨hmeas, hfin⟩
  have hh_norm_int : ∀ n : ℕ, ∫ u in Set.Ioo (0 : ℝ) x, ‖h n u‖ =
      ‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ *
        (x ^ ((n : ℝ) + 1 - s.re) / ((n : ℝ) + 1 - s.re)) := by
    intro n
    have hw : -1 < ((n : ℝ) - s.re) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : ∫ u in Set.Ioo (0 : ℝ) x, ‖h n u‖ =
        ‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ *
          ∫ u in (0 : ℝ)..x, u ^ ((n : ℝ) - s.re) := by
      rw [intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hre : ((n : ℂ) - s).re = (n : ℝ) - s.re := by simp
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, hre]
    rw [hcongr, integral_rpow (Or.inl hw), Real.zero_rpow (by linarith), sub_zero,
      show (n : ℝ) - s.re + 1 = (n : ℝ) + 1 - s.re by ring]
  have hh_sum : Summable (fun n : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) x, ‖h n u‖) := by
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (2 : ℂ) (1 : ℂ) (1 : ℂ)
    have hmem : ((x : ℝ) : ℂ) ∈
        Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ (2 : ℂ) (1 : ℂ) (1 : ℂ)).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hx0]
        exact ENNReal.ofReal_lt_one.mpr hx1)
    have hbase : Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ * x ^ n) := by
      refine ((ordinaryHypergeometricSeries ℂ (2 : ℂ) (1 : ℂ) (1 : ℂ)).summable_norm_apply
        hmem).congr fun n ↦ ?_
      simp only [ordinaryHypergeometricSeries_apply_eq, ascPochhammer_eval_one, smul_eq_mul,
        norm_mul, norm_inv, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx0]
      have hnf : ‖(n ! : ℂ)‖ ≠ 0 := by simp [n.factorial_ne_zero]
      field_simp [hnf]
    refine (hbase.mul_left (x ^ (1 - s.re) / (1 - s.re))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hh_norm_int n]
    have hden_ge : 1 - s.re ≤ (n : ℝ) + 1 - s.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden_pos : 0 < 1 - s.re := by linarith
    have hxpow : x ^ ((n : ℝ) + 1 - s.re) = x ^ (1 - s.re) * x ^ n := by
      rw [show (n : ℝ) + 1 - s.re = (1 - s.re) + (n : ℝ) by ring, Real.rpow_add hx0,
        Real.rpow_natCast]
    calc ‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ *
          (x ^ ((n : ℝ) + 1 - s.re) / ((n : ℝ) + 1 - s.re))
        ≤ ‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ *
            (x ^ ((n : ℝ) + 1 - s.re) / (1 - s.re)) := by gcongr
      _ = (x ^ (1 - s.re) / (1 - s.re)) *
            (‖(ascPochhammer ℂ n).eval (2 : ℂ) / (n ! : ℂ)‖ * x ^ n) := by rw [hxpow]; ring
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hh_int hh_sum
  have hg_int_eq : ∫ u in (0 : ℝ)..x, ((u : ℂ) ^ (-s)) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ)) =
      ∑' n : ℕ, ∫ u in Set.Ioo (0 : ℝ) x, h n u := by
    rw [intervalIntegral.integral_of_le hx0.le, integral_Ioc_eq_integral_Ioo]
    trans (∫ u in Set.Ioo (0 : ℝ) x, ∑' n : ℕ, h n u)
    · refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu_norm : ‖(u : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2.trans hx1
      have hbin := Complex.hasSum_one_sub_cpow_neg (2 : ℂ) hu_norm
      have h1u : 1 - (u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
      rw [h1u] at hbin
      rw [← hbin.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp only [h]
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.1.ne'
      have hun : (u : ℂ) ^ n = (u : ℂ) ^ (n : ℂ) := (Complex.cpow_natCast (u : ℂ) n).symm
      rw [hun, ← mul_assoc, mul_comm ((u : ℂ) ^ (-s)), mul_assoc, ← Complex.cpow_add _ _ hu_ne,
        show -s + (n : ℂ) = (n : ℂ) - s by ring]
    · exact htsum.symm
  have hh_eval : ∀ n : ℕ, ∫ u in Set.Ioo (0 : ℝ) x, h n u =
      ((x : ℂ) ^ (1 - s) / (1 - s)) *
        (ordinaryHypergeometricCoefficient (2 : ℂ) (1 - s) (2 - s) n * (x : ℂ) ^ n) := by
    intro n
    have hw : -1 < ((n : ℂ) - s).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [h]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hx0.le, integral_cpow_Ioo hx0 hw]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have hxpow : (x : ℂ) ^ ((n : ℂ) - s + 1) = (x : ℂ) ^ (1 - s) * (x : ℂ) ^ n := by
      rw [show (n : ℂ) - s + 1 = (1 - s) + (n : ℂ) by ring, Complex.cpow_add _ _ hx_ne,
        Complex.cpow_natCast]
    have hpoch_rel : (1 - s) * (ascPochhammer ℂ n).eval (2 - s) =
        (ascPochhammer ℂ n).eval (1 - s) * ((n : ℂ) - s + 1) := by
      have h1 := eval_ascPochhammer_succ_left_helper n (1 - s)
      have h2 := ascPochhammer_succ_eval n (1 - s)
      rw [show (1 - s) + 1 = 2 - s by ring] at h1
      rw [← h1, h2]
      ring
    have hpoch_ne : (ascPochhammer ℂ n).eval (2 - s) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
      have hre : ((k : ℂ)).re = (-(2 - s)).re := congrArg Complex.re hk
      rw [Complex.natCast_re, Complex.neg_re, Complex.sub_re] at hre
      have h2re : (2 : ℂ).re = 2 := rfl
      rw [h2re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden_ne : (n : ℂ) - s + 1 ≠ 0 := by
      intro h0
      have hre : ((n : ℂ) - s + 1).re = (n : ℝ) - s.re + 1 := by
        simp [Complex.add_re, Complex.sub_re]
      rw [h0, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [hxpow]
    simp only [ordinaryHypergeometricCoefficient]
    field_simp [h1s_ne, hpoch_ne, hden_ne, hnf]
    linear_combination ((ascPochhammer ℂ n).eval (2 : ℂ) * (x : ℂ) ^ (1 - s)) * hpoch_rel
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  rw [hg_int_eq]
  simp_rw [hh_eval, tsum_mul_left]
  rw [(hasSum_ordinaryHypergeometric (2 : ℂ) (1 - s) (2 - s) hx_norm).tsum_eq]

private lemma ofReal_one_sub_inv_sq_cpow {lam : ℝ} (hlam_gt : 1 < lam) (s : ℂ) :
    ((1 - 1 / lam ^ 2 : ℝ) : ℂ) ^ (1 - s) =
      (lam : ℂ) ^ (2 * s) * (((lam ^ 2 - 1 : ℝ) : ℂ) ^ (1 - s)) / (lam : ℂ) ^ 2 := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  have hlam21_pos : 0 < lam ^ 2 - 1 := by nlinarith
  have hx_eq : 1 - 1 / lam ^ 2 = (lam ^ 2 - 1) / lam ^ 2 := by field_simp [hlam_pos.ne']
  have hlam2_pow : (((lam ^ 2 : ℝ) : ℂ) ^ (1 - s)) = (lam : ℂ) ^ (2 * (1 - s)) := by
    have h1 : (lam ^ 2 : ℝ) = lam ^ (2 : ℝ) := (Real.rpow_two lam).symm
    rw [h1, ofReal_rpow_cpow hlam_pos.le 2 (1 - s)]
    push_cast; rfl
  have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hlam2_ne : (lam : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hlam_ne
  have hlam_2 : (lam : ℂ) ^ 2 = (lam : ℂ) ^ ((1 - s) * 2) * (lam : ℂ) ^ (s * 2) := by
    rw [← Complex.cpow_add _ _ hlam_ne,
      show (1 - s) * 2 + s * 2 = ((2 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  rw [hx_eq, ofReal_div_cpow hlam21_pos hlam2_pos, hlam2_pow]
  field_simp [hlam2_ne, Complex.cpow_ne_zero_iff.mpr (Or.inl hlam_ne)]
  linear_combination (((lam ^ 2 - 1 : ℝ) : ℂ) ^ (1 - s)) * hlam_2

end Helpers

/-! ### 1. Elliptic Trigonometric Integrals (`Theorem 1` and `Theorem 2`) -/

/-- **Theorem 1 (complex exponent)**: for `0 < lam ≤ sigma` and `s : ℂ`,
`∫ θ in -π..π, (cos^2 θ / σ^2 + sin^2 θ / λ^2)^s` equals
`(2 π λ / σ^{1 + 2s}) * ₂F₁(1/2, 1 + s; 1; 1 - λ^2 / σ^2)`. -/
theorem theorem1_complex {sigma lam : ℝ} (hlam : 0 < lam) (hsig : lam ≤ sigma) (s : ℂ) :
    ∫ theta in (-Real.pi)..Real.pi,
        (((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2 : ℝ) : ℂ) ^ s =
      (2 * (Real.pi : ℂ) * (lam : ℂ) / (sigma : ℂ) ^ (1 + 2 * s)) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 ((1 - lam ^ 2 / sigma ^ 2 : ℝ) : ℂ) := by
  have hsig_pos : 0 < sigma := hlam.trans_le hsig
  let A : ℝ → ℝ := fun theta ↦ (Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2
  have hA_pos : ∀ theta : ℝ, 0 < A theta := by
    intro theta
    have h1 : (Real.cos theta ^ 2 + Real.sin theta ^ 2) / sigma ^ 2 ≤ A theta := by
      dsimp only [A]
      rw [div_pow, div_pow, add_div]
      gcongr
    rw [Real.cos_sq_add_sin_sq] at h1
    exact lt_of_lt_of_le (by positivity) h1
  let f : ℝ → ℂ := fun theta ↦ ((A theta : ℝ) : ℂ) ^ s
  have hf_cont : Continuous f := by
    have hA_cont : Continuous A :=
      ((Real.continuous_cos.div_const sigma).pow 2).add ((Real.continuous_sin.div_const lam).pow 2)
    refine continuous_iff_continuousAt.mpr fun theta ↦ ?_
    exact (Complex.continuousAt_ofReal_cpow_const (A theta) s
      (Or.inr (hA_pos theta).ne')).comp (hA_cont.continuousAt)
  have hf_even : ∀ theta : ℝ, f (-theta) = f theta := fun theta ↦ by
    simp only [f, A, Real.cos_neg, Real.sin_neg, neg_div, neg_sq]
  have hf_symm : ∀ theta : ℝ, f (Real.pi - theta) = f theta := fun theta ↦ by
    simp only [f, A, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, neg_sq]
  have hred : ∫ theta in (-Real.pi)..Real.pi, f theta =
      4 * ∫ theta in (0 : ℝ)..(Real.pi / 2), f theta :=
    integral_even_pi_symmetric hf_cont hf_even hf_symm
  let x : ℝ := 1 - lam ^ 2 / sigma ^ 2
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hsig_pos)]
    exact sq_le_sq.mpr (by rwa [abs_of_pos hlam, abs_of_pos hsig_pos])
  have hx1 : x < 1 := by
    dsimp only [x]
    have : 0 < lam ^ 2 / sigma ^ 2 := by positivity
    linarith
  have hA_fac : ∀ theta : ℝ, A theta = (1 / lam ^ 2) * (1 - x * Real.cos theta ^ 2) := by
    intro theta
    have hsin : Real.sin theta ^ 2 = 1 - Real.cos theta ^ 2 := Real.sin_sq theta
    dsimp only [A, x]
    rw [div_pow, div_pow, hsin]
    field_simp [hlam.ne', hsig_pos.ne']
    ring
  have hf_fac : ∀ theta : ℝ,
      f theta = (lam : ℂ) ^ (-2 * s) * ((1 - (x : ℂ) * (Real.cos theta : ℂ) ^ 2) ^ s) := by
    intro theta
    have h1x_pos : 0 < 1 - x * Real.cos theta ^ 2 := by
      have hcos_le : Real.cos theta ^ 2 ≤ 1 := Real.cos_sq_le_one theta
      nlinarith
    have hlam2_pos : (0 : ℝ) < 1 / lam ^ 2 := by positivity
    have hpow1 : ((1 / lam ^ 2 : ℝ) : ℂ) ^ s = (lam : ℂ) ^ (-2 * s) := by
      have h1 : (1 / lam ^ 2 : ℝ) = lam ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hlam.le, Real.rpow_two, one_div]
      rw [h1, ofReal_rpow_cpow hlam.le (-2) s]
      push_cast; rfl
    dsimp only [f]
    rw [hA_fac theta, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hlam2_pos.le h1x_pos.le, hpow1]
    push_cast
    rfl
  let g : ℕ → ℝ → ℂ := fun n theta ↦
    ((ascPochhammer ℂ n).eval (-s) / (n ! : ℂ) * (x : ℂ) ^ n) * (Real.cos theta : ℂ) ^ (2 * n)
  have hg_int : ∀ n : ℕ, Integrable (g n) (volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))) := by
    intro n
    have hcont : Continuous (g n) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp Real.continuous_cos).pow (2 * n))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hg_norm_le : ∀ n : ℕ, ∀ theta ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ‖g n theta‖ ≤ ‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n := by
    intro n theta _
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0]
    have hcos_le : |Real.cos theta| ^ (2 * n) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one theta)
    calc ‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n * |Real.cos theta| ^ (2 * n)
        ≤ ‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n * 1 := by gcongr
      _ = ‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n := mul_one _
  have hcoeff_sum : Summable (fun n : ℕ ↦ ‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n) := by
    have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℂ (-s) (1 : ℂ) (1 : ℂ)
    have hmem : ((x : ℝ) : ℂ) ∈
        Metric.eball (0 : ℂ) (ordinaryHypergeometricSeries ℂ (-s) (1 : ℂ) (1 : ℂ)).radius :=
      Metric.eball_subset_eball hrad (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hx0]
        exact ENNReal.ofReal_lt_one.mpr hx1)
    refine ((ordinaryHypergeometricSeries ℂ (-s) (1 : ℂ) (1 : ℂ)).summable_norm_apply
      hmem).congr fun n ↦ ?_
    simp only [ordinaryHypergeometricSeries_apply_eq, ascPochhammer_eval_one, smul_eq_mul,
      norm_mul, norm_inv, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx0]
    have hnf : ‖(n ! : ℂ)‖ ≠ 0 := by simp [n.factorial_ne_zero]
    field_simp [hnf]
  have hg_sum : Summable (fun n : ℕ ↦ ∫ theta in Set.Ioo (0 : ℝ) (Real.pi / 2), ‖g n theta‖) := by
    refine (hcoeff_sum.mul_left (Real.pi / 2)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hvol : (volume.real (Set.Ioo (0 : ℝ) (Real.pi / 2))) = Real.pi / 2 := by
      simp [Real.volume_real_Ioo_of_le Real.pi_div_two_pos.le]
    have hle : ∫ theta in Set.Ioo (0 : ℝ) (Real.pi / 2), ‖g n theta‖ ≤
        ∫ _theta in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ‖(ascPochhammer ℂ n).eval (-s) / (n ! : ℂ)‖ * x ^ n :=
      setIntegral_mono_on (hg_int n).norm
        (integrableOn_const (by simp)) measurableSet_Ioo (hg_norm_le n)
    rw [setIntegral_const, smul_eq_mul, hvol] at hle
    linarith
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum
  have hint_expand : ∫ theta in (0 : ℝ)..(Real.pi / 2),
      ((1 - (x : ℂ) * (Real.cos theta : ℂ) ^ 2) ^ s) =
      ∑' n : ℕ, ∫ theta in Set.Ioo (0 : ℝ) (Real.pi / 2), g n theta := by
    rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo]
    trans (∫ theta in Set.Ioo (0 : ℝ) (Real.pi / 2), ∑' n : ℕ, g n theta)
    · refine setIntegral_congr_fun measurableSet_Ioo fun theta _ ↦ ?_
      have hw_norm : ‖(x : ℂ) * (Real.cos theta : ℂ) ^ 2‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hx0]
        have hcos_le : |Real.cos theta| ^ 2 ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one theta)
        nlinarith
      have hbin := Complex.hasSum_one_sub_cpow_neg (-s) hw_norm
      rw [neg_neg] at hbin
      rw [← hbin.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      dsimp only [g]
      rw [mul_pow, ← pow_mul]
      ring
    · exact htsum.symm
  have hg_eval : ∀ n : ℕ, ∫ theta in Set.Ioo (0 : ℝ) (Real.pi / 2), g n theta =
      (Real.pi / 2 : ℂ) *
        (ordinaryHypergeometricCoefficient (1 / 2 : ℂ) (-s) 1 n * (x : ℂ) ^ n) := by
    intro n
    dsimp only [g]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
    have hcast : ∫ theta in (0 : ℝ)..(Real.pi / 2), (Real.cos theta : ℂ) ^ (2 * n) =
        ((∫ theta in (0 : ℝ)..(Real.pi / 2), Real.cos theta ^ (2 * n) : ℝ) : ℂ) := by
      have h1 : (fun theta : ℝ ↦ (Real.cos theta : ℂ) ^ (2 * n)) =
          fun theta : ℝ ↦ ((Real.cos theta ^ (2 * n) : ℝ) : ℂ) := by ext; push_cast; rfl
      rw [h1, intervalIntegral.integral_ofReal]
    rw [hcast, integral_cos_pow_two_mul_half_pi n]
    have hpoch := ofReal_ascPochhammer_eval n (1 / 2)
    push_cast at hpoch
    push_cast
    rw [hpoch]
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    field_simp [hnf]
  have h2F1_mid : ∫ theta in (0 : ℝ)..(Real.pi / 2), f theta =
      ((Real.pi / 2 : ℂ) * (lam : ℂ) ^ (-2 * s)) *
        ordinaryHypergeometric (1 / 2 : ℂ) (-s) 1 (x : ℂ) := by
    have hpull : ∫ theta in (0 : ℝ)..(Real.pi / 2), f theta =
        (lam : ℂ) ^ (-2 * s) *
          ∫ theta in (0 : ℝ)..(Real.pi / 2), ((1 - (x : ℂ) * (Real.cos theta : ℂ) ^ 2) ^ s) := by
      simp_rw [hf_fac]
      exact intervalIntegral.integral_const_mul _ _
    have hx_norm : ‖(x : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
    rw [hpull, hint_expand]
    simp_rw [hg_eval, tsum_mul_left]
    rw [(hasSum_ordinaryHypergeometric (1 / 2 : ℂ) (-s) 1 hx_norm).tsum_eq]
    ring
  have hx_norm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1
  have hc1 : ∀ n : ℕ, (1 : ℂ) + n ≠ 0 := by
    intro n
    have h1 : ((1 + n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h1
    exact h1
  have heul := Complex.ordinaryHypergeometric_euler_transform (1 / 2 : ℂ) (-s) hc1 hx_norm
  have he1 : (1 : ℂ) - 1 / 2 - -s = 1 / 2 + s := by ring
  have he2 : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
  have he3 : (1 : ℂ) - -s = 1 + s := by ring
  rw [he1, he2, he3] at heul
  have h1x_pow : (1 - (x : ℂ)) ^ (1 / 2 + s) =
      (lam : ℂ) ^ (1 + 2 * s) / (sigma : ℂ) ^ (1 + 2 * s) := by
    have hls_pos : 0 < lam / sigma := div_pos hlam hsig_pos
    have h1x_eq : (1 - (x : ℂ)) = (((lam / sigma) ^ (2 : ℝ) : ℝ) : ℂ) := by
      have hr : 1 - x = (lam / sigma) ^ (2 : ℝ) := by
        dsimp only [x]; rw [Real.rpow_two]; ring
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, hr]
    rw [h1x_eq, ofReal_rpow_cpow hls_pos.le 2 (1 / 2 + s),
      show ((2 : ℝ) : ℂ) * (1 / 2 + s) = 1 + 2 * s by push_cast; ring,
      ofReal_div_cpow hlam hsig_pos]
  have hlam_comb : (lam : ℂ) ^ (-2 * s) * (lam : ℂ) ^ (1 + 2 * s) = (lam : ℂ) := by
    have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    rw [← Complex.cpow_add _ _ hlam_ne, show -2 * s + (1 + 2 * s) = 1 by ring, Complex.cpow_one]
  change ∫ theta in (-Real.pi)..Real.pi, f theta = _
  rw [hred, h2F1_mid, heul, h1x_pow]
  calc 4 * ((Real.pi / 2 : ℂ) * (lam : ℂ) ^ (-2 * s) *
          ((lam : ℂ) ^ (1 + 2 * s) / (sigma : ℂ) ^ (1 + 2 * s) *
            ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (x : ℂ)))
      = (2 * (Real.pi : ℂ) * ((lam : ℂ) ^ (-2 * s) * (lam : ℂ) ^ (1 + 2 * s)) /
          (sigma : ℂ) ^ (1 + 2 * s)) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (x : ℂ) := by ring
    _ = (2 * (Real.pi : ℂ) * (lam : ℂ) / (sigma : ℂ) ^ (1 + 2 * s)) *
          ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 (x : ℂ) := by rw [hlam_comb]

/-- **Theorem 1 (real exponent)**: for `0 < lam ≤ sigma` and `s : ℝ`,
`∫ θ in -π..π, (cos^2 θ / σ^2 + sin^2 θ / λ^2)^s` equals
`(2 π λ / σ^{1 + 2s}) * ₂F₁(1/2, 1 + s; 1; 1 - λ^2 / σ^2)`. -/
theorem theorem1 {sigma lam s : ℝ} (hlam : 0 < lam) (hsig : lam ≤ sigma) :
    ∫ theta in (-Real.pi)..Real.pi,
        ((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2) ^ s =
      (2 * Real.pi * lam / sigma ^ (1 + 2 * s)) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - lam ^ 2 / sigma ^ 2) := by
  have hsig_pos : 0 < sigma := hlam.trans_le hsig
  apply Complex.ofReal_injective
  have hlhs : ((∫ theta in (-Real.pi)..Real.pi,
      ((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2) ^ s : ℝ) : ℂ) =
      ∫ theta in (-Real.pi)..Real.pi,
        (((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2 : ℝ) : ℂ) ^ (s : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    have hnonneg : 0 ≤ (Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2 := by positivity
    exact Complex.ofReal_cpow hnonneg s
  rw [hlhs, theorem1_complex hlam hsig (s : ℂ)]
  push_cast
  rw [Complex.ofReal_cpow hsig_pos.le (1 + 2 * s),
    ofReal_ordinaryHypergeometric (1 / 2) (1 + s) 1 (1 - lam ^ 2 / sigma ^ 2)]
  push_cast
  rfl

/-- **Theorem 2 (complex exponent)**: for `0 < sigma ≤ lam` and `s : ℂ`,
`∫ θ in -π..π, (cos^2 θ / σ^2 + sin^2 θ / λ^2)^s` equals
`(2 π σ / λ^{1 + 2s}) * ₂F₁(1/2, 1 + s; 1; 1 - σ^2 / λ^2)`. -/
theorem theorem2_complex {sigma lam : ℝ} (hsig : 0 < sigma) (hlam : sigma ≤ lam) (s : ℂ) :
    ∫ theta in (-Real.pi)..Real.pi,
        (((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2 : ℝ) : ℂ) ^ s =
      (2 * (Real.pi : ℂ) * (sigma : ℂ) / (lam : ℂ) ^ (1 + 2 * s)) *
        ordinaryHypergeometric (1 / 2 : ℂ) (1 + s) 1 ((1 - sigma ^ 2 / lam ^ 2 : ℝ) : ℂ) := by
  have hlam_pos : 0 < lam := hsig.trans_le hlam
  let A : ℝ → ℝ := fun theta ↦ (Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2
  let f : ℝ → ℂ := fun theta ↦ ((A theta : ℝ) : ℂ) ^ s
  have hA_pos : ∀ theta : ℝ, 0 < A theta := by
    intro theta
    have h1 : (Real.cos theta ^ 2 + Real.sin theta ^ 2) / lam ^ 2 ≤ A theta := by
      dsimp only [A]
      rw [div_pow, div_pow, add_div]
      gcongr
    rw [Real.cos_sq_add_sin_sq] at h1
    exact lt_of_lt_of_le (by positivity) h1
  have hf_cont : Continuous f := by
    have hA_cont : Continuous A :=
      ((Real.continuous_cos.div_const sigma).pow 2).add ((Real.continuous_sin.div_const lam).pow 2)
    refine continuous_iff_continuousAt.mpr fun theta ↦ ?_
    exact (Complex.continuousAt_ofReal_cpow_const (A theta) s
      (Or.inr (hA_pos theta).ne')).comp (hA_cont.continuousAt)
  have hf_per : ∀ theta : ℝ, f (theta + 2 * Real.pi) = f theta := fun theta ↦ by
    simp only [f, A, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsub := intervalIntegral.integral_comp_sub_left f (Real.pi / 2)
    (a := -Real.pi) (b := Real.pi)
  rw [show Real.pi / 2 - Real.pi = -Real.pi / 2 by ring,
    show Real.pi / 2 - -Real.pi = 3 * Real.pi / 2 by ring] at hsub
  have hswap : ∫ theta in (-Real.pi)..Real.pi, f (Real.pi / 2 - theta) =
      ∫ theta in (-Real.pi)..Real.pi,
        (((Real.cos theta / lam) ^ 2 + (Real.sin theta / sigma) ^ 2 : ℝ) : ℂ) ^ s := by
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    simp only [f, A, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]
  change ∫ theta in (-Real.pi)..Real.pi, f theta = _
  rw [integral_periodic_two_pi_shift hf_cont hf_per, ← hsub, hswap]
  exact theorem1_complex hsig hlam s

/-- **Theorem 2 (real exponent)**: for `0 < sigma ≤ lam` and `s : ℝ`,
`∫ θ in -π..π, (cos^2 θ / σ^2 + sin^2 θ / λ^2)^s` equals
`(2 π σ / λ^{1 + 2s}) * ₂F₁(1/2, 1 + s; 1; 1 - σ^2 / λ^2)`. -/
theorem theorem2 {sigma lam s : ℝ} (hsig : 0 < sigma) (hlam : sigma ≤ lam) :
    ∫ theta in (-Real.pi)..Real.pi,
        ((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2) ^ s =
      (2 * Real.pi * sigma / lam ^ (1 + 2 * s)) *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 + s) 1 (1 - sigma ^ 2 / lam ^ 2) := by
  have hlam_pos : 0 < lam := hsig.trans_le hlam
  apply Complex.ofReal_injective
  have hlhs : ((∫ theta in (-Real.pi)..Real.pi,
      ((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2) ^ s : ℝ) : ℂ) =
      ∫ theta in (-Real.pi)..Real.pi,
        (((Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2 : ℝ) : ℂ) ^ (s : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun theta _ ↦ ?_
    have hnonneg : 0 ≤ (Real.cos theta / sigma) ^ 2 + (Real.sin theta / lam) ^ 2 := by positivity
    exact Complex.ofReal_cpow hnonneg s
  rw [hlhs, theorem2_complex hsig hlam (s : ℂ)]
  push_cast
  rw [Complex.ofReal_cpow hlam_pos.le (1 + 2 * s),
    ofReal_ordinaryHypergeometric (1 / 2) (1 + s) 1 (1 - sigma ^ 2 / lam ^ 2)]
  push_cast
  rfl

/-! ### 2. Radial Hypergeometric Integrals (`Theorem 3` and Positive-Branch Corollary) -/

/-- **Positive-branch radial hypergeometric integral (complex exponent)**: for `1 ≤ lam` and
`s.re < 1`, `∫ r in 1..lam, r^{2s + 1} / (r^2 - 1)^s` equals
`(lam^{2s} (lam^2 - 1)^{1 - s} / (2 lam^2 (1 - s))) * ₂F₁(2, 1 - s; 2 - s; 1 - 1 / lam^2)`. -/
theorem integral_cpow_div_cpow_sub_one {lam : ℝ} (hlam : 1 ≤ lam) {s : ℂ} (hs : s.re < 1) :
    ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / (((r ^ 2 - 1 : ℝ) : ℂ) ^ s) =
      ((lam : ℂ) ^ (2 * s) * (((lam ^ 2 - 1 : ℝ) : ℂ) ^ (1 - s)) / (2 * (lam : ℂ) ^ 2 * (1 - s))) *
        ordinaryHypergeometric 2 (1 - s) (2 - s) ((1 - 1 / lam ^ 2 : ℝ) : ℂ) := by
  have h1s_re : 0 < (1 - s).re := by simp; linarith
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h1s_re; exact lt_irrefl 0 h1s_re
  rcases hlam.eq_or_lt with rfl | hlam_gt
  · simp [Complex.zero_cpow h1s_ne]
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  let x : ℝ := 1 - 1 / lam ^ 2
  have hx_eq : x = (lam ^ 2 - 1) / lam ^ 2 := by
    dsimp only [x]; field_simp [hlam_pos.ne']
  have hx0 : 0 < x := by
    dsimp only [x]
    rw [sub_pos, div_lt_one (sq_pos_of_pos hlam_pos)]
    nlinarith
  have hx1 : x < 1 := by
    dsimp only [x]
    have : 0 < 1 / lam ^ 2 := by positivity
    linarith
  let phi : ℝ → ℝ := fun r ↦ 1 - 1 / r ^ 2
  let phi' : ℝ → ℝ := fun r ↦ 2 / r ^ 3
  let g : ℝ → ℂ := fun u ↦ (1 / 2 : ℂ) * ((u : ℂ) ^ (-s)) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ))
  have hphi_deriv : ∀ r ∈ Set.uIcc (1 : ℝ) lam, HasDerivAt phi (phi' r) r := by
    intro r hr
    rw [Set.uIcc_of_le hlam_gt.le] at hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
    have hd := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr_pos.ne')).const_sub (1 : ℝ)
    convert hd using 1
    · ext t; simp [phi, one_div]
    · dsimp only [phi']; push_cast; field_simp [hr_pos.ne']
  have hphi_cont : ContinuousOn phi (Set.uIcc (1 : ℝ) lam) :=
    fun r hr ↦ (hphi_deriv r hr).continuousAt.continuousWithinAt
  have hphi'_nonneg : ∀ r ∈ Set.Ioo (min (1 : ℝ) lam) (max (1 : ℝ) lam), 0 ≤ phi' r := by
    intro r hr
    rw [min_eq_left hlam_gt.le] at hr
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    dsimp only [phi']; positivity
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g)
    hphi_cont (fun r hr ↦ hphi_deriv r (Set.Ioo_subset_Icc_self hr)) hphi'_nonneg
  have hphi_1 : phi 1 = 0 := by norm_num [phi]
  have hphi_lam : phi lam = x := rfl
  rw [hphi_1, hphi_lam] at hsub
  have hcongr_r : ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / (((r ^ 2 - 1 : ℝ) : ℂ) ^ s) =
      ∫ r in (1 : ℝ)..lam, phi' r • (g ∘ phi) r := by
    rw [intervalIntegral.integral_of_le hlam_gt.le, intervalIntegral.integral_of_le hlam_gt.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr1 : 1 < r := hr.1
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hr21_pos : 0 < r ^ 2 - 1 := by nlinarith
    have hphi_eq : phi r = (r ^ 2 - 1) / r ^ 2 := by
      dsimp only [phi]; field_simp [hr_pos.ne']
    have h1phi_eq : 1 - phi r = 1 / r ^ 2 := by dsimp only [phi]; ring
    have hterm1 : ((phi r : ℝ) : ℂ) ^ (-s) =
        (((r ^ 2 - 1 : ℝ) : ℂ) ^ (-s)) * (r : ℂ) ^ (2 * s) := by
      have hr2_pow : (((r ^ 2 : ℝ) : ℂ) ^ (-s)) = (r : ℂ) ^ (-(2 * s)) := by
        have h1 : (r ^ 2 : ℝ) = r ^ (2 : ℝ) := (Real.rpow_two r).symm
        rw [h1, ofReal_rpow_cpow hr_pos.le 2 (-s)]
        push_cast; ring_nf
      rw [hphi_eq, ofReal_div_cpow hr21_pos hr2_pos, hr2_pow, div_eq_mul_inv,
        ← Complex.cpow_neg (r : ℂ) (-(2 * s)), neg_neg]
    have hterm2 : (((1 - phi r : ℝ) : ℂ) ^ (-2 : ℂ)) = (r : ℂ) ^ (4 : ℂ) := by
      have h1 : (1 / r ^ 2 : ℝ) = r ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hr_pos.le, Real.rpow_two, one_div]
      rw [h1phi_eq, h1, ofReal_rpow_cpow hr_pos.le (-2) (-2)]
      push_cast; norm_num
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hdenom_ne : (((r ^ 2 - 1 : ℝ) : ℂ) ^ s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hr21_pos.ne'))
    dsimp only [Function.comp_apply, g, phi']
    rw [Complex.real_smul, hterm1, hterm2, Complex.cpow_neg (((r ^ 2 - 1 : ℝ) : ℂ)) s,
      Complex.cpow_add _ _ hr_ne, Complex.cpow_one,
      show (4 : ℂ) = (3 : ℂ) + 1 by norm_num, Complex.cpow_add _ _ hr_ne, Complex.cpow_one,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast
    field_simp [hr_ne, hdenom_ne]
  have hg_pull : ∫ u in (0 : ℝ)..x, g u =
      (1 / 2 : ℂ) * ∫ u in (0 : ℝ)..x, ((u : ℂ) ^ (-s)) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ)) := by
    have h1 : g = fun u : ℝ ↦
        (1 / 2 : ℂ) * (((u : ℂ) ^ (-s)) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ))) := by
      ext u; dsimp only [g]; ring
    rw [h1, intervalIntegral.integral_const_mul]
  rw [hcongr_r, hsub, hg_pull, integral_cpow_mul_one_sub_cpow_neg_two hx0 hx1 hs,
    ofReal_one_sub_inv_sq_cpow hlam_gt s]
  have hlam2_ne : (lam : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  field_simp [h1s_ne, hlam2_ne]
  rw [hx_eq]

/-- **Positive-branch radial hypergeometric integral (real exponent)**: for `1 ≤ lam` and `s < 1`,
`∫ r in 1..lam, r^{2s + 1} / (r^2 - 1)^s` equals
`(lam^{2s} (lam^2 - 1)^{1 - s} / (2 lam^2 (1 - s))) * ₂F₁(2, 1 - s; 2 - s; 1 - 1 / lam^2)`. -/
theorem integral_rpow_div_rpow_sub_one {lam s : ℝ} (hlam : 1 ≤ lam) (hs : s < 1) :
    ∫ r in (1 : ℝ)..lam, r ^ (2 * s + 1) / (r ^ 2 - 1) ^ s =
      (lam ^ (2 * s) * (lam ^ 2 - 1) ^ (1 - s) / (2 * lam ^ 2 * (1 - s))) *
        ordinaryHypergeometric 2 (1 - s) (2 - s) (1 - 1 / lam ^ 2) := by
  rcases hlam.eq_or_lt with rfl | hlam_gt
  · simp [Real.zero_rpow (by linarith : 1 - s ≠ 0)]
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  apply Complex.ofReal_injective
  have hlhs : ((∫ r in (1 : ℝ)..lam, r ^ (2 * s + 1) / (r ^ 2 - 1) ^ s : ℝ) : ℂ) =
      ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * (s : ℂ) + 1) / (((r ^ 2 - 1 : ℝ) : ℂ) ^ (s : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hlam_gt.le,
      intervalIntegral.integral_of_le hlam_gt.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := zero_lt_one.trans hr.1
    have hr21_pos : 0 < r ^ 2 - 1 := by nlinarith [hr.1]
    push_cast
    rw [Complex.ofReal_cpow hr_pos.le (2 * s + 1), Complex.ofReal_cpow hr21_pos.le s]
    push_cast
    rfl
  rw [hlhs, integral_cpow_div_cpow_sub_one hlam (by simpa using hs)]
  push_cast
  rw [Complex.ofReal_cpow hlam_pos.le (2 * s),
    Complex.ofReal_cpow (by nlinarith : 0 ≤ lam ^ 2 - 1) (1 - s),
    ofReal_ordinaryHypergeometric 2 (1 - s) (2 - s) (1 - 1 / lam ^ 2)]
  push_cast
  rfl

/-- **Theorem 3 (complex exponent, principal branch)**: for `1 ≤ lam`, `s.re < 1`, and
`∀ n : ℕ, s ≠ -n`, `∫ r in 1..lam, r^{2s + 1} / (1 - r^2)^s` equals
`(lam^{2s} (1 - lam^2)^{1 - s} Γ(s - 1) / (2 lam^2 Γ(s))) * ₂F₁(2, 1 - s; 2 - s; 1 - 1 / lam^2)`. -/
theorem theorem3_complex {lam : ℝ} (hlam : 1 ≤ lam) {s : ℂ} (hs : s.re < 1)
    (hs0 : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / ((1 - (r : ℂ) ^ 2) ^ s) =
      ((lam : ℂ) ^ (2 * s) * ((1 - (lam : ℂ) ^ 2) ^ (1 - s)) * Complex.Gamma (s - 1) /
        (2 * (lam : ℂ) ^ 2 * Complex.Gamma s)) *
        ordinaryHypergeometric 2 (1 - s) (2 - s) ((1 - 1 / lam ^ 2 : ℝ) : ℂ) := by
  have h1s_re : 0 < (1 - s).re := by simp; linarith
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h1s_re; exact lt_irrefl 0 h1s_re
  rcases hlam.eq_or_lt with rfl | hlam_gt
  · simp [Complex.zero_cpow h1s_ne]
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  have hphase : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 - s)) =
      -Complex.exp (-((Real.pi : ℂ) * Complex.I * s)) := by
    rw [show (Real.pi : ℂ) * Complex.I * (1 - s) =
      (Real.pi : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I * s) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hlhs : ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / ((1 - (r : ℂ) ^ 2) ^ s) =
      Complex.exp (-((Real.pi : ℂ) * Complex.I * s)) *
        ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / (((r ^ 2 - 1 : ℝ) : ℂ) ^ s) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlam_gt.le,
      intervalIntegral.integral_of_le hlam_gt.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr21_neg : 1 - r ^ 2 < 0 := by nlinarith [hr.1]
    have h1r2 : (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hneg_eq : -(1 - r ^ 2) = r ^ 2 - 1 := by ring
    rw [h1r2, ofReal_cpow_of_neg hr21_neg s, hneg_eq, Complex.exp_neg]
    ring
  have hlam21_neg : 1 - lam ^ 2 < 0 := by nlinarith
  have h1lam2 : (1 - (lam : ℂ) ^ 2) = ((1 - lam ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hneg_lam : -(1 - lam ^ 2) = lam ^ 2 - 1 := by ring
  have hs1_ne : s - 1 ≠ 0 := fun h ↦ h1s_ne (by linear_combination -h)
  have hGs : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    have h := Complex.Gamma_add_one (s - 1) hs1_ne
    rwa [sub_add_cancel] at h
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs0
  have hGs1_ne : Complex.Gamma (s - 1) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦ by
    cases n with
    | zero =>
      rw [Nat.cast_zero, neg_zero, sub_eq_zero] at hn
      subst hn
      simp at hs
    | succ m => exact hs0 m (by push_cast at hn ⊢; linear_combination hn)
  have hlam2_ne : (lam : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  rw [hlhs, integral_cpow_div_cpow_sub_one hlam hs, h1lam2, ofReal_cpow_of_neg hlam21_neg (1 - s),
    hneg_lam, hphase, hGs]
  field_simp [h1s_ne, hs1_ne, hGs_ne, hGs1_ne, hlam2_ne]
  ring

/-- **Theorem 3 (analytic continuation across nonpositive integer Gamma poles)**: for all
`1 ≤ lam` and `s.re < 1` (including `s ∈ -ℕ` where `Γ(s - 1) / Γ(s)` has a removable
singularity equal to `(s - 1)⁻¹`),
`∫ r in 1..lam, r^{2s + 1} / (1 - r^2)^s` equals
`(lam^{2s} (1 - lam^2)^{1 - s} / (2 lam^2 (s - 1))) * ₂F₁(2, 1 - s; 2 - s; 1 - 1 / lam^2)`. -/
theorem theorem3_complex_analytic {lam : ℝ} (hlam : 1 ≤ lam) {s : ℂ} (hs : s.re < 1) :
    ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / ((1 - (r : ℂ) ^ 2) ^ s) =
      ((lam : ℂ) ^ (2 * s) * ((1 - (lam : ℂ) ^ 2) ^ (1 - s)) /
        (2 * (lam : ℂ) ^ 2 * (s - 1))) *
        ordinaryHypergeometric 2 (1 - s) (2 - s) ((1 - 1 / lam ^ 2 : ℝ) : ℂ) := by
  have h1s_re : 0 < (1 - s).re := by simp; linarith
  have h1s_ne : 1 - s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at h1s_re; exact lt_irrefl 0 h1s_re
  rcases hlam.eq_or_lt with rfl | hlam_gt
  · simp [Complex.zero_cpow h1s_ne]
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  have hphase : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 - s)) =
      -Complex.exp (-((Real.pi : ℂ) * Complex.I * s)) := by
    rw [show (Real.pi : ℂ) * Complex.I * (1 - s) =
      (Real.pi : ℂ) * Complex.I + -((Real.pi : ℂ) * Complex.I * s) by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hlhs : ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / ((1 - (r : ℂ) ^ 2) ^ s) =
      Complex.exp (-((Real.pi : ℂ) * Complex.I * s)) *
        ∫ r in (1 : ℝ)..lam, (r : ℂ) ^ (2 * s + 1) / (((r ^ 2 - 1 : ℝ) : ℂ) ^ s) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlam_gt.le,
      intervalIntegral.integral_of_le hlam_gt.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr21_neg : 1 - r ^ 2 < 0 := by nlinarith [hr.1]
    have h1r2 : (1 - (r : ℂ) ^ 2) = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hneg_eq : -(1 - r ^ 2) = r ^ 2 - 1 := by ring
    rw [h1r2, ofReal_cpow_of_neg hr21_neg s, hneg_eq, Complex.exp_neg]
    ring
  have hlam21_neg : 1 - lam ^ 2 < 0 := by nlinarith
  have h1lam2 : (1 - (lam : ℂ) ^ 2) = ((1 - lam ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hneg_lam : -(1 - lam ^ 2) = lam ^ 2 - 1 := by ring
  have hs1_ne : s - 1 ≠ 0 := fun h ↦ h1s_ne (by linear_combination -h)
  have hlam2_ne : (lam : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  rw [hlhs, integral_cpow_div_cpow_sub_one hlam hs, h1lam2, ofReal_cpow_of_neg hlam21_neg (1 - s),
    hneg_lam, hphase]
  field_simp [h1s_ne, hs1_ne, hlam2_ne]
  ring

end Papers.arxiv_2210_08446
