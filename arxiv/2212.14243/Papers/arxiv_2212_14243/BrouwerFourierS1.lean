module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Niccolò Pilloni and Claudio Saccon, "On an analytical method for the satellite problem revisited",
arXiv:2212.14243 (v1), https://arxiv.org/abs/2212.14243. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2212_14243.BrouwerSecondOrder
public import Papers.arxiv_2212_14243.KeplerDelaunay
public import Papers.arxiv_2212_14243.SatelliteTorus
public import Papers.arxiv_2212_14243.VonZeipel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier Representation of $S_1$, True-Anomaly Derivation, and Section 3--4 Bridge

This module formalizes (under standard Lean axioms) the remaining Section 4 formulas of
Niccolò Pilloni and Claudio Saccon, *"On an analytical method for the satellite problem revisited"*,
`arXiv:2212.14243v1` (`Satellite_revisited.tex`, lines 829--882),
together with the bridge connecting the $N$-torus Von Zeipel framework of Section 3 to the
Delaunay $J_2$ theory of Section 4.

## Main declarations

* `Papers.arxiv_2212_14243.brouwerS1Fourier`, `Papers.arxiv_2212_14243.brouwerS1Fourier_def`,
  `Papers.arxiv_2212_14243.brouwerS1Fourier_eq_brouwerS1_sub_lAvg`: pointwise convergent Fourier
  series formula for the first-order generating function `S_1` (lines 829--849) and exact identity
  relating it to the mean-zero projection of the closed-form `brouwerS1`.
* `Papers.arxiv_2212_14243.hasDerivAt_brouwerS1Fourier_l`,
  `Papers.arxiv_2212_14243.brouwerS1Fourier_solves_homological`,
  `Papers.arxiv_2212_14243.brouwerS1Fourier_add_two_pi_l`,
  `Papers.arxiv_2212_14243.brouwerS1Fourier_add_two_pi_g`,
  `Papers.arxiv_2212_14243.lAvg_brouwerS1Fourier_eq_zero`: `l`-derivative, first-order
  homological equation `\label{eqn:condition-on-S1-I}`, `(l, g)`-periodicity, and vanishing
  mean-anomaly average of `brouwerS1Fourier`.
* `Papers.arxiv_2212_14243.brouwerS1_sub_zero_eq_nu_integral`: definite-integral derivation of
  `brouwerS1` via the true-anomaly change of variable `dl = (L/G)(r^2/a^2) d\nu` (lines 851--882).
* `Papers.arxiv_2212_14243.secularPart_oblateH1_2d`,
  `Papers.arxiv_2212_14243.secularPart_brouwerHBar_2d`,
  `Papers.arxiv_2212_14243.brouwer_firstOrder_vonZeipel_match`: Section 3 <-> Section 4 bridge
  identifying the 2-torus `secularPart` of `\mathcal{H}_1` and `\bar{\mathcal{H}}` with
  `\mathcal{K}_1` and `\mathcal{K}_2`, and instantiating `vonZeipel_order1_of_homological` for
  `(H_0, H_1, K_1, S_1)`.
* `Papers.arxiv_2212_14243.doubleAvg_oblateH1_dG_mul_shift_eq_zero`: invariance of the
  second-order secular Hamiltonian `\mathcal{K}_2` under `l`-independent `2\pi`-periodic shifts
  `C(g)` of `S_1`, showing that `brouwerS1` and `brouwerS1Fourier` produce the exact same
  `\mathcal{K}_2`.
-/

namespace Papers.arxiv_2212_14243

open Filter MeasureTheory Topology
open scoped Real Interval

public section

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)

/-! ### Part 1: Fourier Series Representation of `S_1` (Lines 829--849) -/

section BrouwerS1Fourier

/-- Fourier series formula for the first-order Brouwer/Von Zeipel generating function
`S_1(L, G, H, l, g)` in terms of the Hansen coefficients `P_n` and `Q_n`
(lines 829--849 of `arXiv:2212.14243v1`). -/
noncomputable def brouwerS1Fourier (μ R L G H l g : ℝ) : ℝ :=
  let e := delaunayEcc L G
  (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
    ((3 * H ^ 2 - G ^ 2) *
        (∑' n : ℕ, (2 * hansenP e (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          Real.sin (((n + 1 : ℕ) : ℝ) * l)) +
      3 * (G ^ 2 - H ^ 2) *
        (∑' n : ℤ, (if n = 0 then (0 : ℝ) else hansenQ e n / (n : ℝ)) *
          Real.sin (2 * g + (n : ℝ) * l)))

/-- Definitional equation for `brouwerS1Fourier`. -/
theorem brouwerS1Fourier_def (μ R L G H l g : ℝ) :
    brouwerS1Fourier μ R L G H l g =
      (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((3 * H ^ 2 - G ^ 2) *
            (∑' n : ℕ, (2 * hansenP (delaunayEcc L G) (n + 1) / ((n + 1 : ℕ) : ℝ)) *
              Real.sin (((n + 1 : ℕ) : ℝ) * l)) +
          3 * (G ^ 2 - H ^ 2) *
            (∑' n : ℤ, (if n = 0 then (0 : ℝ) else hansenQ (delaunayEcc L G) n / (n : ℝ)) *
              Real.sin (2 * g + (n : ℝ) * l))) := (rfl)

private lemma integral_odd_periodic_two_pi' {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hodd : ∀ x, f (-x) = -f x)
    (hcont : Continuous f) : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0 := by
  have hshift := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  rw [hshift, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]
  have hneg := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
  simp only [neg_zero, hodd, intervalIntegral.integral_neg] at hneg
  linarith [intervalIntegral.integral_symm (f := f) (μ := volume) 0 (-Real.pi),
    intervalIntegral.integral_symm (f := f) (μ := volume) 0 Real.pi, hneg]

private lemma exp_ofReal_mul_I_eq' (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma fourierCoeffOn_two_pi_eq_of_hasDerivAt {f f' : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'cont : Continuous f') {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f n =
      (Complex.I * (n : ℂ))⁻¹ *
        fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f' n := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hparts := fourierCoeffOn_of_hasDerivAt h2pi hn (fun x _ ↦ hderiv x)
    (hf'cont.intervalIntegrable _ _)
  have hper0 : f (2 * Real.pi) - f 0 = 0 := by
    rw [sub_eq_zero]; simpa only [zero_add] using hper 0
  rw [hper0, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hparts
  rw [hparts]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  push_cast
  field_simp [hpi, hnC, hI]

private lemma fourierCoeffOn_two_pi_eq_integral (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f n =
      (2 * Real.pi)⁻¹ •
        ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * f t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_eq_mul, fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  congr 2; push_cast; field_simp [hpi]

private lemma hasSum_fourier_of_periodic_hasDerivAt' {f f' : ℝ → ℂ}
    (hper : Function.Periodic f (2 * Real.pi)) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'cont : Continuous f') (l : ℝ) :
    HasSum (fun n : ℤ ↦
        fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f n *
          Complex.exp (Complex.I * (n : ℂ) * (l : ℂ)))
      (f l) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  have hfcont : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hfcont⟩
  have hcoeff_eq : ∀ n : ℤ, fourierCoeff F n = fourierCoeffOn h2pi f n := fun n ↦ by
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add, fourierCoeffOn_eq_integral, sub_zero,
      one_div]
    exact congrArg ((2 * Real.pi)⁻¹ • ·)
      (intervalIntegral.integral_congr fun t _ ↦ by simp [F, Function.Periodic.lift_coe])
  have hf'_memLp : MemLp f' 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf'cont.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
    refine MemLp.of_bound hf'cont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hC t ⟨ht.1.le, ht.2⟩
  have hsq_sum := (hasSum_sq_fourierCoeffOn h2pi hf'_memLp).summable
  have hinv_sum : Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat := Real.summable_one_div_nat_pow.2 one_lt_two; simp only [one_div] at hnat
    exact ⟨hnat, hnat.congr fun n ↦ by simp⟩
  have hdom : Summable (fun n : ℤ ↦ (‖fourierCoeffOn h2pi f' n‖ ^ 2 + ((n : ℝ) ^ 2)⁻¹) / 2 +
      (if n = 0 then ‖fourierCoeff F 0‖ else 0)) :=
    ((hsq_sum.add hinv_sum).div_const 2).add
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp only [Finset.mem_singleton] at hn; simp [hn])
  have hsumm_norm : Summable (fun n : ℤ ↦ ‖fourierCoeff F n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    by_cases hn : n = 0
    · subst hn
      have h0 : 0 ≤ (‖fourierCoeffOn h2pi f' 0‖ ^ 2 + ((0 : ℝ) ^ 2)⁻¹) / 2 := by positivity
      simp only [↓reduceIte, Int.cast_zero]; linarith
    · simp only [hn, ↓reduceIte, add_zero, hcoeff_eq n]
      rw [fourierCoeffOn_two_pi_eq_of_hasDerivAt hper hderiv hf'cont hn, norm_mul, norm_inv,
        norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
      have ham : |(n : ℝ)|⁻¹ * ‖fourierCoeffOn h2pi f' n‖ ≤
          (‖fourierCoeffOn h2pi f' n‖ ^ 2 + (|(n : ℝ)|⁻¹) ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖fourierCoeffOn h2pi f' n‖ - |(n : ℝ)|⁻¹)]
      rwa [inv_pow, sq_abs] at ham
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_norm.of_norm
    (l : AddCircle (2 * Real.pi))
  rw [show F (l : AddCircle (2 * Real.pi)) = f l from hper.lift_coe l] at hpt
  refine hpt.congr_fun fun n ↦ ?_
  rw [hcoeff_eq n, smul_eq_mul, fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
  congr 2; push_cast; field_simp [hpi]

private lemma one_sub_sq_pos' {e : ℝ} (he : |e| < 1) : 0 < 1 - e ^ 2 := by
  have hsq : e ^ 2 < 1 := by nlinarith [abs_lt.1 he]
  linarith

private lemma tsum_hansenP_sin_eq {e : ℝ} (he : |e| < 1) (l : ℝ) :
    (∑' n : ℕ, (2 * hansenP e (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * l)) =
      -(1 / Real.sqrt (1 - e ^ 2) ^ 3) *
        (l - trueAnomaly e l - e * Real.sin (trueAnomaly e l)) := by
  have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos' he
  have hsqrt : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.2 h1e2
  let c : ℝ := 1 / Real.sqrt (1 - e ^ 2) ^ 3
  let u : ℝ → ℝ := fun t ↦ -c * (t - trueAnomaly e t - e * Real.sin (trueAnomaly e t))
  let u' : ℝ → ℝ := fun t ↦ aOverR e t ^ 3 - c
  have hu_per : Function.Periodic u (2 * Real.pi) := fun t ↦ by
    simp only [u, trueAnomaly_add_two_pi he, Real.sin_add_two_pi]; ring
  have hu_odd : ∀ t, u (-t) = -u t := fun t ↦ by
    simp only [u, trueAnomaly_neg he, Real.sin_neg]; ring
  have hu_deriv : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    have hν := hasDerivAt_trueAnomaly_l he t
    have hbase := ((hasDerivAt_id t).sub hν).sub ((hν.sin).const_mul e)
    refine (hbase.const_mul (-c)).congr_deriv ?_
    dsimp only [u', c]
    rw [aOverR_def]
    have hsq : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1e2.le
    have hsq3 : (1 - e ^ 2) ^ 3 = Real.sqrt (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2) ^ 3 := by
      rw [← mul_pow, ← pow_two, hsq]
    rw [div_pow, hsq3]; field_simp [hsqrt.ne', h1e2.ne']; ring
  have hu'_cont : Continuous u' := ((continuous_aOverR he).pow 3).sub continuous_const
  have hu_cont : Continuous u := continuous_iff_continuousAt.2 fun t ↦ (hu_deriv t).continuousAt
  let f : ℝ → ℂ := fun t ↦ (u t : ℂ)
  let f' : ℝ → ℂ := fun t ↦ (u' t : ℂ)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun t ↦ by simp only [f, hu_per t]
  have hf_deriv : ∀ t, HasDerivAt f (f' t) t := fun t ↦ (hu_deriv t).ofReal_comp
  have hf'_cont : Continuous f' := Complex.continuous_ofReal.comp hu'_cont
  have hsumC := hasSum_fourier_of_periodic_hasDerivAt' hf_per hf_deriv hf'_cont l
  have hsumR := Complex.reCLM.hasSum hsumC
  simp only [Complex.reCLM_apply] at hsumR
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hterm0 : (fourierCoeffOn h2pi f 0 * Complex.exp (Complex.I * (0 : ℤ) * (l : ℂ))).re = 0 := by
    rw [fourierCoeffOn_two_pi_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one, f,
      intervalIntegral.integral_ofReal, Complex.real_smul]
    rw [integral_odd_periodic_two_pi' hu_per hu_odd hu_cont, Complex.ofReal_zero, mul_zero,
      Complex.zero_re]
  have hterm_ne : ∀ n : ℤ, n ≠ 0 →
      (fourierCoeffOn h2pi f n * Complex.exp (Complex.I * (n : ℂ) * (l : ℂ))).re =
        (hansenP e n.natAbs / (n : ℝ)) * Real.sin ((n : ℝ) * l) := fun n hn ↦ by
    rw [fourierCoeffOn_two_pi_eq_of_hasDerivAt hf_per hf_deriv hf'_cont hn,
      fourierCoeffOn_two_pi_eq_integral]
    have hcoeff_f' :
        (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * f' t =
          (hansenP e n.natAbs : ℂ) := by
      have hre : ∀ t : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * f' t =
          ((u' t * Real.cos ((n : ℝ) * t) : ℝ) : ℂ) +
            Complex.I * ((-(u' t * Real.sin ((n : ℝ) * t)) : ℝ) : ℂ) := fun t ↦ by
        dsimp only [f']
        have hexp : -Complex.I * (n : ℂ) * (t : ℂ) = (((-(n * t) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hexp, exp_ofReal_mul_I_eq', Real.cos_neg, Real.sin_neg]; push_cast; ring
      simp_rw [hre]
      have hc1 : Continuous (fun t : ℝ ↦ ((u' t * Real.cos ((n : ℝ) * t) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (hu'_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      have hc2 : Continuous (fun t : ℝ ↦
          Complex.I * ((-(u' t * Real.sin ((n : ℝ) * t)) : ℝ) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          ((hu'_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg))
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal]
      have hodd_sin : ∫ t in (0 : ℝ)..(2 * Real.pi), -(u' t * Real.sin ((n : ℝ) * t)) = 0 :=
        integral_odd_periodic_two_pi'
          (fun t ↦ by
            simp only [u', aOverR_add_two_pi he]
            rw [show (n : ℝ) * (t + 2 * Real.pi) = (n : ℝ) * t + (n : ℤ) * (2 * Real.pi) by ring,
              Real.sin_add_int_mul_two_pi])
          (fun t ↦ by
            simp only [u', aOverR_neg he, mul_neg, Real.sin_neg])
          ((hu'_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg)
      rw [hodd_sin, Complex.ofReal_zero, mul_zero, add_zero, Complex.real_smul]
      have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), u' t * Real.cos ((n : ℝ) * t) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), aOverR e t ^ 3 * Real.cos ((n.natAbs : ℝ) * t) := by
        have hcos_abs : ∀ t : ℝ, Real.cos ((n : ℝ) * t) = Real.cos ((n.natAbs : ℝ) * t) :=
          fun t ↦ by
          rcases Int.natAbs_eq n with h | h <;> conv_lhs => rw [h]
          · simp
          · simp [Real.cos_neg]
        simp_rw [hcos_abs, u', sub_mul]
        have ha_int : IntervalIntegrable
            (fun t ↦ aOverR e t ^ 3 * Real.cos ((n.natAbs : ℝ) * t)) volume 0 (2 * Real.pi) :=
          (((continuous_aOverR he).pow 3).mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
        have hc_int : IntervalIntegrable
            (fun t ↦ c * Real.cos ((n.natAbs : ℝ) * t)) volume 0 (2 * Real.pi) :=
          (continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub ha_int hc_int, intervalIntegral.integral_const_mul]
        have hn_pos : (n.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hn)
        have hzero : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n.natAbs : ℝ) * t) = 0 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
              HasDerivAt (fun x ↦ Real.sin ((n.natAbs : ℝ) * x) / (n.natAbs : ℝ))
                (Real.cos ((n.natAbs : ℝ) * t)) t := fun t _ ↦ by
            have h := (((hasDerivAt_id t).const_mul (n.natAbs : ℝ)).sin).div_const (n.natAbs : ℝ)
            refine h.congr_deriv ?_
            simp only [id_eq]
            field_simp [hn_pos]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable
              _ _)]
          rw [show (n.natAbs : ℝ) * (2 * Real.pi) = 0 + (n.natAbs : ℕ) * (2 * Real.pi) by ring,
            Real.sin_add_nat_mul_two_pi]; simp
        rw [hzero, mul_zero, sub_zero]
      rw [hcos_int, hansenP_def]; push_cast; rfl
    rw [hcoeff_f']
    have hexp : Complex.exp (Complex.I * (n : ℂ) * (l : ℂ)) =
        (Real.cos ((n : ℝ) * l) : ℂ) + (Real.sin ((n : ℝ) * l) : ℂ) * Complex.I := by
      rw [show Complex.I * (n : ℂ) * (l : ℂ) = ((((n : ℝ) * l : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, exp_ofReal_mul_I_eq']
    rw [hexp, mul_inv, Complex.inv_I, ← Complex.ofReal_intCast, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im]
    ring
  let gterm : ℤ → ℝ := fun n ↦
    if n = 0 then 0 else (hansenP e n.natAbs / (n : ℝ)) * Real.sin ((n : ℝ) * l)
  have hsumG : HasSum gterm (u l) := hsumR.congr_fun fun n ↦ by
    by_cases hn : n = 0
    · subst hn; exact hterm0.symm
    · simp only [gterm, hn, ↓reduceIte]; exact (hterm_ne n hn).symm
  have heven : Function.Even gterm := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [gterm]
    · have hnn : -n ≠ 0 := neg_ne_zero.2 hn
      simp only [gterm, hn, hnn, ↓reduceIte, Int.natAbs_neg, Int.cast_neg, neg_mul, Real.sin_neg]
      ring
  have htot := hsumG.tsum_eq
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsumG.summable] at htot
  simp only [gterm, ↓reduceIte, zero_add, two_nsmul] at htot
  have hpnat : (∑' n : ℕ+, hansenP e (n : ℕ) / ((n : ℕ) : ℝ) * Real.sin (((n : ℕ) : ℝ) * l)) =
      ∑' n : ℕ, (hansenP e (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * l) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦
        (hansenP e k / (k : ℝ)) * Real.sin ((k : ℝ) * l)))
  have htot' : 2 * ∑' n : ℕ, (hansenP e (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * l) = u l := by
    rw [← hpnat, two_mul]
    refine Eq.trans ?_ htot
    congr 1 <;> refine tsum_congr fun n ↦ ?_ <;>
      simp [PNat.ne_zero n, Int.natAbs_natCast, Int.cast_natCast]
  have hcongr : (∑' n : ℕ, (2 * hansenP e (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      Real.sin (((n + 1 : ℕ) : ℝ) * l)) =
      2 * ∑' n : ℕ, (hansenP e (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        Real.sin (((n + 1 : ℕ) : ℝ) * l) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ by ring
  exact hcongr.trans htot'

private lemma tsum_hansenQ_sin_eq {e : ℝ} (he : |e| < 1) (l g : ℝ) :
    (∑' n : ℤ, (if n = 0 then (0 : ℝ) else hansenQ e n / (n : ℝ)) *
        Real.sin (2 * g + (n : ℝ) * l)) =
      let v : ℝ → ℝ := fun t ↦ (1 / Real.sqrt (1 - e ^ 2) ^ 3) *
        ((1 / 2) * Real.sin (2 * g + 2 * trueAnomaly e t) +
          (e / 2) * Real.sin (2 * g + trueAnomaly e t) +
          (e / 6) * Real.sin (2 * g + 3 * trueAnomaly e t))
      v l - (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), v t := by
  have h1e2 : 0 < 1 - e ^ 2 := one_sub_sq_pos' he
  have hsqrt : 0 < Real.sqrt (1 - e ^ 2) := Real.sqrt_pos.2 h1e2
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let c : ℝ := 1 / Real.sqrt (1 - e ^ 2) ^ 3
  let v : ℝ → ℝ := fun t ↦ c *
    ((1 / 2) * Real.sin (2 * g + 2 * trueAnomaly e t) +
      (e / 2) * Real.sin (2 * g + trueAnomaly e t) +
      (e / 6) * Real.sin (2 * g + 3 * trueAnomaly e t))
  let w : ℝ → ℂ := fun t ↦ (c : ℂ) *
    (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ)) +
      ((e / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((trueAnomaly e t : ℝ) : ℂ)) +
      ((e / 6 : ℝ) : ℂ) * Complex.exp (Complex.I * ((3 * trueAnomaly e t : ℝ) : ℂ)))
  let w' : ℝ → ℂ := fun t ↦
    Complex.I * ((aOverR e t ^ 3 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ))
  have hw_per : Function.Periodic w (2 * Real.pi) := fun t ↦ by
    dsimp only [w]
    have hν := trueAnomaly_add_two_pi he t
    have hexp : ∀ k : ℕ, Complex.exp (Complex.I * ((k * trueAnomaly e (t + 2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((k * trueAnomaly e t : ℝ) : ℂ)) := fun k ↦ by
      rw [hν, show Complex.I * ((k * (trueAnomaly e t + 2 * Real.pi) : ℝ) : ℂ) =
          Complex.I * ((k * trueAnomaly e t : ℝ) : ℂ) + (k : ℕ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have h1 := hexp 1; have h2 := hexp 2; have h3 := hexp 3
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at h1 h2 h3
    rw [h1, h2, h3]
  have hw_deriv : ∀ t, HasDerivAt w (w' t) t := fun t ↦ by
    have hν := (hasDerivAt_trueAnomaly_l he t).ofReal_comp
    have hd1 := HasDerivAt.comp t (Complex.hasDerivAt_exp _) (hν.const_mul Complex.I)
    have hd2 := HasDerivAt.comp t (Complex.hasDerivAt_exp _)
      (((hasDerivAt_trueAnomaly_l he t).const_mul (2 : ℝ)).ofReal_comp.const_mul Complex.I)
    have hd3 := HasDerivAt.comp t (Complex.hasDerivAt_exp _)
      (((hasDerivAt_trueAnomaly_l he t).const_mul (3 : ℝ)).ofReal_comp.const_mul Complex.I)
    have hall := ((hd2.const_mul ((1 / 2 : ℝ) : ℂ)).add
      (hd1.const_mul ((e / 2 : ℝ) : ℂ))).add (hd3.const_mul ((e / 6 : ℝ) : ℂ))
    refine (hall.const_mul (c : ℂ)).congr_deriv ?_
    dsimp only [w', c]
    rw [aOverR_def]
    set ν := trueAnomaly e t
    have hexp_sum : Complex.exp (Complex.I * (ν : ℂ)) +
      Complex.exp (Complex.I * ((3 * ν : ℝ) : ℂ)) =
        (2 * (Real.cos ν : ℂ)) * Complex.exp (Complex.I * ((2 * ν : ℝ) : ℂ)) := by
      have h1 : Complex.exp (Complex.I * (ν : ℂ)) =
          Complex.exp (Complex.I * ((2 * ν : ℝ) : ℂ)) * Complex.exp ((-(ν : ℂ)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h3 : Complex.exp (Complex.I * ((3 * ν : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((2 * ν : ℝ) : ℂ)) * Complex.exp ((ν : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h3, ← mul_add, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_cos]
      ring
    have hsq : Real.sqrt (1 - e ^ 2) ^ 2 = 1 - e ^ 2 := Real.sq_sqrt h1e2.le
    have hsq3 : (1 - e ^ 2) ^ 3 = Real.sqrt (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2) ^ 3 := by
      rw [← mul_pow, ← pow_two, hsq]
    have hdiv3 : ((1 + e * Real.cos ν) / (1 - e ^ 2)) ^ 3 =
        (1 + e * Real.cos ν) ^ 3 / (Real.sqrt (1 - e ^ 2) ^ 3 * Real.sqrt (1 - e ^ 2) ^ 3) := by
      rw [div_pow, hsq3]
    rw [hdiv3]
    have hsqrtC : (Real.sqrt (1 - e ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hsqrt.ne'
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hexp_sum' : Complex.exp (Complex.I * (ν : ℂ)) + Complex.exp (Complex.I * (3 * (ν : ℂ))) =
        2 * (Real.cos ν : ℂ) * Complex.exp (Complex.I * (2 * (ν : ℂ))) := by
      simpa [Complex.ofReal_mul] using hexp_sum
    calc
      (1 / (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3) *
          ((1 / 2 : ℂ) * (Complex.exp (Complex.I * (2 * (ν : ℂ))) *
              (Complex.I * (2 * ((1 + (e : ℂ) * (Real.cos ν : ℂ)) ^ 2 /
                (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3)))) +
            ((e : ℂ) / 2) * (Complex.exp (Complex.I * (ν : ℂ)) *
              (Complex.I * ((1 + (e : ℂ) * (Real.cos ν : ℂ)) ^ 2 /
                (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3))) +
            ((e : ℂ) / 6) * (Complex.exp (Complex.I * (3 * (ν : ℂ))) *
              (Complex.I * (3 * ((1 + (e : ℂ) * (Real.cos ν : ℂ)) ^ 2 /
                (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3)))))
        = (1 / (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3) *
            (Complex.I * ((1 + (e : ℂ) * (Real.cos ν : ℂ)) ^ 2 /
              (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3) *
            (Complex.exp (Complex.I * (2 * (ν : ℂ))) +
              ((e : ℂ) / 2) * (Complex.exp (Complex.I * (ν : ℂ)) +
                Complex.exp (Complex.I * (3 * (ν : ℂ)))))) := by ring
      _ = (1 / (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3) *
            (Complex.I * ((1 + (e : ℂ) * (Real.cos ν : ℂ)) ^ 2 /
              (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3) *
            (Complex.exp (Complex.I * (2 * (ν : ℂ))) +
              ((e : ℂ) / 2) * (2 * (Real.cos ν : ℂ) *
                Complex.exp (Complex.I * (2 * (ν : ℂ)))))) := by rw [hexp_sum']
      _ = Complex.I * ((1 + (e : ℂ) * (Real.cos ν : ℂ)) ^ 3 /
            ((Real.sqrt (1 - e ^ 2) : ℂ) ^ 3 * (Real.sqrt (1 - e ^ 2) : ℂ) ^ 3)) *
            Complex.exp (Complex.I * (2 * (ν : ℂ))) := by
          field_simp [hsqrtC]
  have hw'_cont : Continuous w' :=
    (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_aOverR he).pow 3))).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_trueAnomaly he)))))
  have hw_cont : Continuous w := continuous_iff_continuousAt.2 fun t ↦ (hw_deriv t).continuousAt
  have hsumC := hasSum_fourier_of_periodic_hasDerivAt' hw_per hw_deriv hw'_cont l
  have him_prod : ∀ (r θ : ℝ),
      (Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).im = r * Real.sin (2 * g + θ) :=
    fun r θ ↦ by
      have ha : Complex.I * ((2 * g : ℝ) : ℂ) + Complex.I * (θ : ℂ) =
          (((2 * g + θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have hexp : Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          ((r * Real.cos (2 * g + θ) : ℝ) : ℂ) +
            ((r * Real.sin (2 * g + θ) : ℝ) : ℂ) * Complex.I := by
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, ha,
          exp_ofReal_mul_I_eq']; push_cast; ring
      rw [hexp, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  have him_w : ∀ t : ℝ, (Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) * w t).im = v t := fun t ↦ by
    dsimp only [w, v]
    have hdist : Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
        ((c : ℂ) * (((1 / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ)) +
          ((e / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((trueAnomaly e t : ℝ) : ℂ)) +
          ((e / 6 : ℝ) : ℂ) * Complex.exp (Complex.I * ((3 * trueAnomaly e t : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
          (((c * (1 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ))) +
        Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
          (((c * (e / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((trueAnomaly e t : ℝ) : ℂ))) +
        Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
          (((c * (e / 6) : ℝ) : ℂ) * Complex.exp (Complex.I * ((3 * trueAnomaly e t : ℝ) : ℂ)))
            := by
      push_cast; ring
    rw [hdist, Complex.add_im, Complex.add_im, him_prod, him_prod, him_prod]; ring
  have hsumIm := Complex.imCLM.hasSum
    (hsumC.mul_left (Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ))))
  simp only [Complex.imCLM_apply, him_w] at hsumIm
  have hterm0 : (Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
      (fourierCoeffOn h2pi w 0 * Complex.exp (Complex.I * (0 : ℤ) * (l : ℂ)))).im =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), v t := by
    rw [fourierCoeffOn_two_pi_eq_integral]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, mul_one,
      Complex.real_smul]
    rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← intervalIntegral.integral_const_mul]
    have hint : IntervalIntegrable
        (fun t ↦ Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) * w t) volume 0 (2 * Real.pi) :=
      (continuous_const.mul hw_cont).intervalIntegrable _ _
    have him_int := Complex.imCLM.intervalIntegral_comp_comm hint
    simp only [Complex.imCLM_apply, him_w] at him_int
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him_int]
  have hterm_ne : ∀ n : ℤ, n ≠ 0 →
      (Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
        (fourierCoeffOn h2pi w n * Complex.exp (Complex.I * (n : ℂ) * (l : ℂ)))).im =
        (hansenQ e n / (n : ℝ)) * Real.sin (2 * g + (n : ℝ) * l) := fun n hn ↦ by
    rw [fourierCoeffOn_two_pi_eq_of_hasDerivAt hw_per hw_deriv hw'_cont hn,
      fourierCoeffOn_two_pi_eq_integral]
    have hcoeff_w' : (Complex.I * (n : ℂ))⁻¹ *
        ((2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * w' t) =
          ((hansenQ e n / (n : ℝ) : ℝ) : ℂ) := by
      have hre : ∀ t : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) * w' t =
          Complex.I * (((aOverR e t ^ 3 * Real.cos (2 * trueAnomaly e t - (n : ℝ) * t) : ℝ) : ℂ) +
            Complex.I * ((aOverR e t ^ 3 * Real.sin (2 * trueAnomaly e t -
              (n : ℝ) * t) : ℝ) : ℂ)) :=
        fun t ↦ by
          dsimp only [w']
          have hexp : -Complex.I * (n : ℂ) * (t : ℂ) +
              Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ) =
              (((2 * trueAnomaly e t - (n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [show Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) *
              (Complex.I * ((aOverR e t ^ 3 : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ))) =
              Complex.I * ((aOverR e t ^ 3 : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) *
                  Complex.exp (Complex.I * ((2 * trueAnomaly e t : ℝ) : ℂ))) by ring,
            ← Complex.exp_add, hexp, exp_ofReal_mul_I_eq']
          push_cast; ring
      simp_rw [hre, intervalIntegral.integral_const_mul]
      have harg : Continuous (fun t : ℝ ↦ 2 * trueAnomaly e t - (n : ℝ) * t) :=
        (continuous_const.mul (continuous_trueAnomaly he)).sub
          (continuous_const.mul continuous_id)
      have hc1 : Continuous (fun t : ℝ ↦
          ((aOverR e t ^ 3 * Real.cos (2 * trueAnomaly e t - (n : ℝ) * t) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((continuous_aOverR he).pow 3).mul (Real.continuous_cos.comp harg))
      have hc2 : Continuous (fun t : ℝ ↦ Complex.I *
          ((aOverR e t ^ 3 * Real.sin (2 * trueAnomaly e t - (n : ℝ) * t) : ℝ) : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          (((continuous_aOverR he).pow 3).mul (Real.continuous_sin.comp harg)))
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_ofReal]
      have hodd : ∫ t in (0 : ℝ)..(2 * Real.pi),
          aOverR e t ^ 3 * Real.sin (2 * trueAnomaly e t - (n : ℝ) * t) = 0 :=
        integral_odd_periodic_two_pi'
          (fun t ↦ by
            simp only [aOverR_add_two_pi he, trueAnomaly_add_two_pi he]
            rw [show 2 * (trueAnomaly e t + 2 * Real.pi) - (n : ℝ) * (t + 2 * Real.pi) =
                (2 * trueAnomaly e t - (n : ℝ) * t) + ((2 - n : ℤ) : ℝ) * (2 * Real.pi) by
              push_cast; ring, Real.sin_add_int_mul_two_pi])
          (fun t ↦ by
            simp only [aOverR_neg he, trueAnomaly_neg he]
            rw [show 2 * -trueAnomaly e t - (n : ℝ) * -t = -(2 * trueAnomaly e t - (n : ℝ) * t) by
              ring, Real.sin_neg]; ring)
          (((continuous_aOverR he).pow 3).mul (Real.continuous_sin.comp harg))
      rw [hodd, Complex.ofReal_zero, mul_zero, add_zero, Complex.real_smul, hansenQ_def]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
      push_cast; field_simp [hI, hnC]
    rw [hcoeff_w', show Complex.I * (n : ℂ) * (l : ℂ) = Complex.I * (((n : ℝ) * l : ℝ) : ℂ) by
      push_cast; ring]
    exact him_prod (hansenQ e n / (n : ℝ)) ((n : ℝ) * l)
  let F : ℤ → ℝ := fun n ↦
    (Complex.exp (Complex.I * ((2 * g : ℝ) : ℂ)) *
      (fourierCoeffOn h2pi w n * Complex.exp (Complex.I * (n : ℂ) * (l : ℂ)))).im
  have hsub : HasSum (fun n : ℤ ↦ F n - if n = 0 then F 0 else 0) (v l - F 0) :=
    hsumIm.sub (hasSum_ite_eq (0 : ℤ) (F 0))
  have hcongr : (fun n : ℤ ↦ F n - if n = 0 then F 0 else 0) =
      fun n : ℤ ↦ (if n = 0 then (0 : ℝ) else hansenQ e n / (n : ℝ)) *
        Real.sin (2 * g + (n : ℝ) * l) := by
    funext n; by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, sub_zero, F, hterm_ne n hn]
  rw [hcongr] at hsub
  simpa only [F, hterm0] using hsub.tsum_eq

/-- Exact identity between the Fourier series formula `brouwerS1Fourier` (lines 829--849 of
`arXiv:2212.14243v1`) and the mean-zero projection of the closed-form `brouwerS1` for `0 < G ≤ L`.
-/
theorem brouwerS1Fourier_eq_brouwerS1_sub_lAvg (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) :
    brouwerS1Fourier μ R L G H l g =
      brouwerS1 μ R L G H l g -
        (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), brouwerS1 μ R L G H t g := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  have he : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL
  set e := delaunayEcc L G
  have hsqrt : Real.sqrt (1 - e ^ 2) = G / L := sqrt_one_sub_delaunayEcc_sq hG hGL
  have hP := tsum_hansenP_sin_eq he l
  have hQ := tsum_hansenQ_sin_eq he l g
  dsimp only at hQ
  rw [brouwerS1Fourier_def, hP, hQ]
  let u : ℝ → ℝ := fun t ↦ -(1 / Real.sqrt (1 - e ^ 2) ^ 3) *
    (t - trueAnomaly e t - e * Real.sin (trueAnomaly e t))
  let v : ℝ → ℝ := fun t ↦ (1 / Real.sqrt (1 - e ^ 2) ^ 3) *
    ((1 / 2) * Real.sin (2 * g + 2 * trueAnomaly e t) +
      (e / 2) * Real.sin (2 * g + trueAnomaly e t) +
      (e / 6) * Real.sin (2 * g + 3 * trueAnomaly e t))
  have hS1_eq : ∀ t : ℝ, brouwerS1 μ R L G H t g =
      (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((3 * H ^ 2 - G ^ 2) * u t + 3 * (G ^ 2 - H ^ 2) * v t) := fun t ↦ by
    rw [brouwerS1_def]; dsimp only [u, v]; rw [hsqrt]
    field_simp [hG.ne', hL.ne']; ring
  have hu_cont : Continuous u := by
    dsimp only [u]
    exact continuous_const.mul ((continuous_id.sub (continuous_trueAnomaly he)).sub
      (continuous_const.mul (Real.continuous_sin.comp (continuous_trueAnomaly he))))
  have hv_cont : Continuous v := by
    dsimp only [v]
    have hν := continuous_trueAnomaly he
    exact continuous_const.mul
      (((continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.add (continuous_const.mul hν)))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.add hν)))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.add (continuous_const.mul hν)))))
  have hu_avg : ∫ t in (0 : ℝ)..(2 * Real.pi), u t = 0 :=
    integral_odd_periodic_two_pi'
      (fun t ↦ by simp only [u, trueAnomaly_add_two_pi he, Real.sin_add_two_pi]; ring)
      (fun t ↦ by simp only [u, trueAnomaly_neg he, Real.sin_neg]; ring) hu_cont
  have hint1 : ∫ t in (0 : ℝ)..(2 * Real.pi), (3 * H ^ 2 - G ^ 2) * u t = 0 := by
    rw [intervalIntegral.integral_const_mul, hu_avg, mul_zero]
  have hint2 : ∫ t in (0 : ℝ)..(2 * Real.pi), 3 * (G ^ 2 - H ^ 2) * v t =
      3 * (G ^ 2 - H ^ 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), v t :=
    intervalIntegral.integral_const_mul _ _
  have hint_S1 : ∫ t in (0 : ℝ)..(2 * Real.pi), brouwerS1 μ R L G H t g =
      (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        (3 * (G ^ 2 - H ^ 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), v t) := by
    rw [intervalIntegral.integral_congr fun t _ ↦ hS1_eq t, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        (f := fun t ↦ (3 * H ^ 2 - G ^ 2) * u t)
        (g := fun t ↦ 3 * (G ^ 2 - H ^ 2) * v t)
        ((continuous_const.mul hu_cont).intervalIntegrable _ _)
        ((continuous_const.mul hv_cont).intervalIntegrable _ _),
      hint1, hint2, zero_add]
  rw [hint_S1]
  have hS1_l := hS1_eq l
  dsimp only [u, v] at hS1_l ⊢
  rw [hS1_l]; ring

/-- Exact `l`-derivative of `brouwerS1Fourier` (identical to `hasDerivAt_brouwerS1_l`). -/
theorem hasDerivAt_brouwerS1Fourier_l (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) :
    HasDerivAt (fun l' ↦ brouwerS1Fourier μ R L G H l' g)
      ((μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (radiusRatio L G l ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * radiusRatio L G l ^ 3 *
            Real.cos (2 * g + 2 * trueAnomaly (delaunayEcc L G) l))) l := by
  rw [funext fun l' ↦ brouwerS1Fourier_eq_brouwerS1_sub_lAvg μ R hG hGL H l' g]
  exact (hasDerivAt_brouwerS1_l μ R hG hGL H l g).sub_const _

/-- `brouwerS1Fourier` solves the first-order homological equation
`\label{eqn:condition-on-S1-I}`. -/
theorem brouwerS1Fourier_solves_homological (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) :
    (-μ ^ 2 / L ^ 3) * deriv (fun l' ↦ brouwerS1Fourier μ R L G H l' g) l =
      -(oblateH1 μ R L G H l g - brouwerK1 μ R L G H) := by
  rw [(hasDerivAt_brouwerS1Fourier_l μ R hG hGL H l g).deriv,
    ← (hasDerivAt_brouwerS1_l μ R hG hGL H l g).deriv]
  exact brouwerS1_solves_homological μ R hG hGL H l g

/-- `2\pi`-periodicity of `brouwerS1Fourier` in the mean anomaly `l`. -/
@[simp, grind =] theorem brouwerS1Fourier_add_two_pi_l (μ R L G H l g : ℝ) :
    brouwerS1Fourier μ R L G H (l + 2 * Real.pi) g = brouwerS1Fourier μ R L G H l g := by
  simp only [brouwerS1Fourier_def]
  have h1 : ∀ n : ℕ, Real.sin (((n + 1 : ℕ) : ℝ) * (l + 2 * Real.pi)) =
      Real.sin (((n + 1 : ℕ) : ℝ) * l) := fun n ↦ by
    rw [mul_add, Real.sin_add_nat_mul_two_pi]
  have h2 : ∀ n : ℤ, Real.sin (2 * g + (n : ℝ) * (l + 2 * Real.pi)) =
      Real.sin (2 * g + (n : ℝ) * l) := fun n ↦ by
    rw [show 2 * g + (n : ℝ) * (l + 2 * Real.pi) = (2 * g + (n : ℝ) * l) + (n : ℤ) * (2 * Real.pi)
      by ring, Real.sin_add_int_mul_two_pi]
  simp_rw [h1, h2]

/-- `2\pi`-periodicity of `brouwerS1Fourier` in the argument of pericenter `g`. -/
@[simp, grind =] theorem brouwerS1Fourier_add_two_pi_g (μ R L G H l g : ℝ) :
    brouwerS1Fourier μ R L G H l (g + 2 * Real.pi) = brouwerS1Fourier μ R L G H l g := by
  simp only [brouwerS1Fourier_def]
  have h2 : ∀ n : ℤ, Real.sin (2 * (g + 2 * Real.pi) + (n : ℝ) * l) =
      Real.sin (2 * g + (n : ℝ) * l) := fun n ↦ by
    rw [show 2 * (g + 2 * Real.pi) + (n : ℝ) * l =
        (2 * g + (n : ℝ) * l) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  simp_rw [h2]

/-- The mean-anomaly average of `brouwerS1Fourier` vanishes identically for `0 < G ≤ L`. -/
theorem lAvg_brouwerS1Fourier_eq_zero (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi), brouwerS1Fourier μ R L G H l g = 0 := by
  have hcont : Continuous (fun l ↦ brouwerS1 μ R L G H l g) :=
    continuous_iff_continuousAt.2 fun l ↦ (hasDerivAt_brouwerS1_l μ R hG hGL H l g).continuousAt
  simp_rw [brouwerS1Fourier_eq_brouwerS1_sub_lAvg μ R hG hGL H _ g]
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]; ring

end BrouwerS1Fourier

/-! ### Part 2: Definite-Integral Derivation of `brouwerS1` in True Anomaly (Lines 851--882) -/

section TrueAnomalyIntegral

/-- Definite-integral derivation of `brouwerS1` via the change of variables
`dl = (L / G) (r^2 / a^2) d\nu` (lines 851--882 of `arXiv:2212.14243v1`) for `0 < G ≤ L`. -/
theorem brouwerS1_sub_zero_eq_nu_integral (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H l g : ℝ) :
    let e := delaunayEcc L G
    brouwerS1 μ R L G H l g - brouwerS1 μ R L G H 0 g =
      (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) * (G ^ 2 - 3 * H ^ 2) * l +
        (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
          ∫ ν in (0 : ℝ)..(trueAnomaly e l),
            ((-G ^ 2 + 3 * H ^ 2) * (L / G) * ((1 + e * Real.cos ν) / (1 - e ^ 2)) +
              3 * (G ^ 2 - H ^ 2) * (L / G) * ((1 + e * Real.cos ν) / (1 - e ^ 2)) *
                Real.cos (2 * g + 2 * ν)) := by
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  have he : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL
  have h1e2 : 1 - delaunayEcc L G ^ 2 = (G / L) ^ 2 := one_sub_delaunayEcc_sq hG hGL
  set e := delaunayEcc L G
  let F : ℝ → ℝ := fun ν ↦
    ((L / G) / (1 - e ^ 2)) *
      ((-G ^ 2 + 3 * H ^ 2) * (ν + e * Real.sin ν) +
        (G ^ 2 - H ^ 2) *
          ((3 / 2) * Real.sin (2 * g + 2 * ν) +
            (3 * e / 2) * Real.sin (2 * g + ν) +
            (e / 2) * Real.sin (2 * g + 3 * ν)))
  let f : ℝ → ℝ := fun ν ↦
    (-G ^ 2 + 3 * H ^ 2) * (L / G) * ((1 + e * Real.cos ν) / (1 - e ^ 2)) +
      3 * (G ^ 2 - H ^ 2) * (L / G) * ((1 + e * Real.cos ν) / (1 - e ^ 2)) *
        Real.cos (2 * g + 2 * ν)
  have hF_deriv : ∀ ν ∈ Set.uIcc (0 : ℝ) (trueAnomaly e l), HasDerivAt F (f ν) ν := fun ν _ ↦ by
    have h1 : HasDerivAt (fun x ↦ x + e * Real.sin x) (1 + e * Real.cos ν) ν :=
      (hasDerivAt_id ν).add ((Real.hasDerivAt_sin ν).const_mul e)
    have h2 : HasDerivAt (fun x ↦ (3 / 2) * Real.sin (2 * g + 2 * x) +
        (3 * e / 2) * Real.sin (2 * g + x) + (e / 2) * Real.sin (2 * g + 3 * x)) _ ν :=
      ((((((hasDerivAt_id ν).const_mul (2 : ℝ)).const_add (2 * g)).sin).const_mul (3 / 2)).add
        (((((hasDerivAt_id ν).const_add (2 * g)).sin).const_mul (3 * e / 2)))).add
        (((((hasDerivAt_id ν).const_mul (3 : ℝ)).const_add (2 * g)).sin).const_mul (e / 2))
    refine (((h1.const_mul (-G ^ 2 + 3 * H ^ 2)).add
      (h2.const_mul (G ^ 2 - H ^ 2))).const_mul ((L / G) / (1 - e ^ 2))).congr_deriv ?_
    have htrig : Real.cos (2 * g + ν) =
        2 * Real.cos (2 * g + 2 * ν) * Real.cos ν - Real.cos (2 * g + 3 * ν) := by
      have hc1 := Real.cos_add (2 * g + 2 * ν) ν
      have hc2 := Real.cos_sub (2 * g + 2 * ν) ν
      rw [show (2 * g + 2 * ν) + ν = 2 * g + 3 * ν by ring] at hc1
      rw [show (2 * g + 2 * ν) - ν = 2 * g + ν by ring] at hc2; linarith
    dsimp only [f]
    have h1e2_ne : 1 - e ^ 2 ≠ 0 := (one_sub_sq_pos' he).ne'
    simp only [id_eq]
    rw [htrig]; field_simp [hG.ne', h1e2_ne]; ring
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hint : (∫ ν in (0 : ℝ)..(trueAnomaly e l),
      ((-G ^ 2 + 3 * H ^ 2) * (L / G) * ((1 + e * Real.cos ν) / (1 - e ^ 2)) +
        3 * (G ^ 2 - H ^ 2) * (L / G) * ((1 + e * Real.cos ν) / (1 - e ^ 2)) *
          Real.cos (2 * g + 2 * ν))) = F (trueAnomaly e l) - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hf_cont.intervalIntegrable _ _)
  dsimp only []
  rw [hint]
  simp only [F, brouwerS1_def, e, trueAnomaly_zero he, Real.sin_zero, mul_zero, add_zero, zero_sub]
  rw [one_sub_delaunayEcc_sq hG hGL]; field_simp [hG.ne', hL.ne']; ring

end TrueAnomalyIntegral

/-! ### Part 3: Section 3 <-> Section 4 Bridge (`secularPart` and `vonZeipel_order1_of_homological`)
-/

section Section3To4Bridge

private lemma isTwoPiPeriodic_fin2_of_periodic {f : ℝ → ℝ → ℝ}
    (h1 : ∀ l g, f (l + 2 * Real.pi) g = f l g)
    (h2 : ∀ l g, f l (g + 2 * Real.pi) = f l g) :
    Dynamics.IsTwoPiPeriodic (fun q : Euc 2 ↦ f (q.ofLp 0) (q.ofLp 1)) := by
  rw [Dynamics.isTwoPiPeriodic_iff]
  intro q k
  simp only [PiLp.add_apply, Dynamics.twoPiLatticeVec_ofLp]
  have hp1 : Function.Periodic (fun l ↦ f l (q.ofLp 1 + 2 * Real.pi * (k 1 : ℝ))) (2 * Real.pi) :=
    fun l ↦ h1 l _
  have hp2 : Function.Periodic (fun g ↦ f (q.ofLp 0) g) (2 * Real.pi) := fun g ↦ h2 _ g
  rw [mul_comm (2 * Real.pi) (k 0 : ℝ)]
  have s1 : f (q.ofLp 0 + (k 0 : ℝ) * (2 * Real.pi)) (q.ofLp 1 + 2 * Real.pi * (k 1 : ℝ)) =
      f (q.ofLp 0) (q.ofLp 1 + 2 * Real.pi * (k 1 : ℝ)) := by
    simpa [zsmul_eq_mul] using (hp1.int_mul (k 0)) (q.ofLp 0)
  rw [s1, mul_comm (2 * Real.pi) (k 1 : ℝ)]
  simpa [zsmul_eq_mul] using (hp2.int_mul (k 1)) (q.ofLp 1)

private lemma continuous_oblateH1_prod (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (H : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ oblateH1 μ R L G H p.1 p.2) := by
  have he := abs_delaunayEcc_lt_one hG hGL
  have hfun : (fun p : ℝ × ℝ ↦ oblateH1 μ R L G H p.1 p.2) = fun p ↦
      (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) * radiusRatio L G p.1 ^ 3 *
        ((-G ^ 2 + 3 * H ^ 2) +
          3 * (G ^ 2 - H ^ 2) * Real.cos (2 * p.2 + 2 * trueAnomaly (delaunayEcc L G) p.1)) :=
    funext fun _ ↦ oblateH1_def _ _ _ _ _ _ _
  rw [hfun]
  have hr : Continuous (fun p : ℝ × ℝ ↦ radiusRatio L G p.1) :=
    (continuous_radiusRatio hG hGL).comp continuous_fst
  have hν : Continuous (fun p : ℝ × ℝ ↦ trueAnomaly (delaunayEcc L G) p.1) :=
    (continuous_trueAnomaly he).comp continuous_fst
  fun_prop

private lemma intervalIntegral_swap_continuous_two_pi {f : ℝ → ℝ → ℝ}
    (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    (∫ l in (0 : ℝ)..(2 * Real.pi), ∫ g in (0 : ℝ)..(2 * Real.pi), f l g) =
      ∫ g in (0 : ℝ)..(2 * Real.pi), ∫ l in (0 : ℝ)..(2 * Real.pi), f l g := by
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  have hcompact : IsCompact (Set.uIcc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_uIcc.prod isCompact_uIcc
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The 2-torus `secularPart` (Section 3) of `oblateH1` equals `brouwerK1` (Section 4)
for `0 < G ≤ L`. -/
theorem secularPart_oblateH1_2d (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L) (H : ℝ) :
    secularPart (fun p q : Euc 2 ↦
        oblateH1 μ R (p.ofLp 0) (p.ofLp 1) H (q.ofLp 0) (q.ofLp 1))
      (WithLp.toLp 2 ![L, G]) =
      brouwerK1 μ R L G H := by
  have hcont_prod := continuous_oblateH1_prod μ R hG hGL H
  have hcont : Continuous (fun q : Euc 2 ↦
      oblateH1 μ R L G H (q.ofLp 0) (q.ofLp 1)) :=
    hcont_prod.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hper : Dynamics.IsTwoPiPeriodic (fun q : Euc 2 ↦
      oblateH1 μ R L G H (q.ofLp 0) (q.ofLp 1)) :=
    isTwoPiPeriodic_fin2_of_periodic
      (fun l g ↦ oblateH1_add_two_pi_l μ R hG hGL H l g)
      (fun l g ↦ oblateH1_add_two_pi_g μ R L G H l g)
  rw [secularPart_fin_two_eq_intervalIntegral (by simpa using hcont) (by simpa using hper)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  rw [intervalIntegral_swap_continuous_two_pi hcont_prod, ← intervalIntegral.integral_const_mul]
  simpa [mul_assoc] using doubleAvg_oblateH1_eq_brouwerK1 μ R hG hGL H

private lemma brouwerHBar_closed_form (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L)
    (H l g : ℝ) :
    brouwerHBar μ R L G H l g =
      let e := delaunayEcc L G
      let ν := trueAnomaly e l
      let ar := radiusRatio L G l
      let B := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * ν)
      let dS1l := (μ ^ 2 * R ^ 2 / (4 * L ^ 3 * G ^ 2)) *
        ((-G ^ 2 + 3 * H ^ 2) * (ar ^ 3 - (L / G) ^ 3) +
          3 * (G ^ 2 - H ^ 2) * ar ^ 3 * Real.cos (2 * g + 2 * ν))
      let dH1L := (-6 / L) * oblateH1 μ R L G H l g +
        (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) *
          (3 * ar ^ 2 * B * (ar ^ 2 * Real.cos ν * (G ^ 2 / (e * L ^ 3))) -
            6 * ar ^ 3 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
              ((2 + e * Real.cos ν) * Real.sin ν / (e * L)))
      let dH1G := (3 * μ ^ 4 * R ^ 2 * H ^ 2 / (2 * L ^ 6 * G ^ 3)) * ar ^ 3 *
          (Real.cos (2 * g + 2 * ν) - 1) +
        (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) *
          (3 * ar ^ 2 * B * (ar ^ 2 * Real.cos ν * (-G / (e * L ^ 2))) -
            6 * ar ^ 3 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
              (-((2 + e * Real.cos ν) * Real.sin ν) / (e * G)))
      let dS1g := (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) * (G ^ 2 - H ^ 2) *
        (3 * Real.cos (2 * g + 2 * ν) + 3 * e * Real.cos (2 * g + ν) +
          e * Real.cos (2 * g + 3 * ν))
      (1 / 2) * (3 * μ ^ 2 / L ^ 4) * dS1l ^ 2 + dH1L * dS1l + dH1G * dS1g := by
  have hL : 0 < L := lt_trans hG hGL
  rw [brouwerHBar_def, (hasDerivAt_keplerH0_deriv μ hL.ne').deriv,
    (hasDerivAt_brouwerS1_l μ R hG hGL.le H l g).deriv,
    (hasDerivAt_oblateH1_L μ R hG hGL H l g).deriv,
    (hasDerivAt_oblateH1_G μ R hG hGL H l g).deriv,
    (hasDerivAt_brouwerS1_g μ R L G H l g).deriv]

private lemma continuous_brouwerHBar_prod (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ brouwerHBar μ R L G H p.1 p.2) := by
  have he := abs_delaunayEcc_lt_one hG hGL.le
  simp_rw [brouwerHBar_closed_form μ R hG hGL H]
  have hr : Continuous (fun p : ℝ × ℝ ↦ radiusRatio L G p.1) :=
    (continuous_radiusRatio hG hGL.le).comp continuous_fst
  have hν : Continuous (fun p : ℝ × ℝ ↦ trueAnomaly (delaunayEcc L G) p.1) :=
    (continuous_trueAnomaly he).comp continuous_fst
  have hH1 : Continuous (fun p : ℝ × ℝ ↦ oblateH1 μ R L G H p.1 p.2) :=
    continuous_oblateH1_prod μ R hG hGL.le H
  fun_prop

private lemma brouwerHBar_add_two_pi_l (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L)
    (H l g : ℝ) : brouwerHBar μ R L G H (l + 2 * Real.pi) g = brouwerHBar μ R L G H l g := by
  have he := abs_delaunayEcc_lt_one hG hGL.le
  rw [brouwerHBar_closed_form μ R hG hGL H, brouwerHBar_closed_form μ R hG hGL H]
  simp only [trueAnomaly_add_two_pi he, radiusRatio_add_two_pi hG hGL.le,
    oblateH1_add_two_pi_l μ R hG hGL.le, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hc : ∀ k : ℕ, Real.cos (2 * g + k * (trueAnomaly (delaunayEcc L G) l + 2 * Real.pi)) =
      Real.cos (2 * g + k * trueAnomaly (delaunayEcc L G) l) := fun k ↦ by
    rw [show 2 * g + k * (trueAnomaly (delaunayEcc L G) l + 2 * Real.pi) =
        (2 * g + k * trueAnomaly (delaunayEcc L G) l) + k * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hs2 : Real.sin (2 * g + 2 * (trueAnomaly (delaunayEcc L G) l + 2 * Real.pi)) =
      Real.sin (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) := by
    rw [show 2 * g + 2 * (trueAnomaly (delaunayEcc L G) l + 2 * Real.pi) =
        (2 * g + 2 * trueAnomaly (delaunayEcc L G) l) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hc1 hc2 hc3
  rw [hc1, hc2, hc3, hs2]

private lemma brouwerHBar_add_two_pi_g (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L)
    (H l g : ℝ) : brouwerHBar μ R L G H l (g + 2 * Real.pi) = brouwerHBar μ R L G H l g := by
  rw [brouwerHBar_closed_form μ R hG hGL H, brouwerHBar_closed_form μ R hG hGL H]
  simp only [oblateH1_add_two_pi_g]
  have hc : ∀ x : ℝ, Real.cos (2 * (g + 2 * Real.pi) + x) = Real.cos (2 * g + x) := fun x ↦ by
    rw [show 2 * (g + 2 * Real.pi) + x = (2 * g + x) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  have hs : ∀ x : ℝ, Real.sin (2 * (g + 2 * Real.pi) + x) = Real.sin (2 * g + x) := fun x ↦ by
    rw [show 2 * (g + 2 * Real.pi) + x = (2 * g + x) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  rw [hc, hc, hc, hs]

/-- The 2-torus `secularPart` (Section 3) of `brouwerHBar` equals `brouwerK2` (Section 4)
for `0 < G < L`. -/
theorem secularPart_brouwerHBar_2d (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L) (H : ℝ) :
    secularPart (fun p q : Euc 2 ↦
        brouwerHBar μ R (p.ofLp 0) (p.ofLp 1) H (q.ofLp 0) (q.ofLp 1))
      (WithLp.toLp 2 ![L, G]) =
      brouwerK2 μ R L G H := by
  have hcont_prod := continuous_brouwerHBar_prod μ R hG hGL H
  have hcont : Continuous (fun q : Euc 2 ↦
      brouwerHBar μ R L G H (q.ofLp 0) (q.ofLp 1)) :=
    hcont_prod.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hper : Dynamics.IsTwoPiPeriodic (fun q : Euc 2 ↦
      brouwerHBar μ R L G H (q.ofLp 0) (q.ofLp 1)) :=
    isTwoPiPeriodic_fin2_of_periodic
      (fun l g ↦ brouwerHBar_add_two_pi_l μ R hG hGL H l g)
      (fun l g ↦ brouwerHBar_add_two_pi_g μ R hG hGL H l g)
  rw [secularPart_fin_two_eq_intervalIntegral (by simpa using hcont) (by simpa using hper)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  rw [intervalIntegral_swap_continuous_two_pi hcont_prod, ← intervalIntegral.integral_const_mul]
  simpa [mul_assoc] using doubleAvg_brouwerHBar μ R hG hGL H

/-- Instantiation of the Section 3 first-order Von Zeipel homological theorem
`vonZeipel_order1_of_homological` (`N = 2`, `M = 1`) for the Section 4 Brouwer $J_2$ system
`(H_0, H_1, K_1, S_1)` at momentum `P = (L, G)` (`0 < G ≤ L`). -/
theorem brouwer_firstOrder_vonZeipel_match (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G ≤ L)
    (H : ℝ) :
    let H0 : Euc 2 → ℝ := fun p ↦ keplerH0 μ (p.ofLp 0)
    let H1 : Euc 2 → Euc 2 → Fin 1 → ℝ :=
      fun p q _ ↦ oblateH1 μ R (p.ofLp 0) (p.ofLp 1) H (q.ofLp 0) (q.ofLp 1)
    let K1 : Euc 2 → Fin 1 → ℝ := fun p _ ↦ brouwerK1 μ R (p.ofLp 0) (p.ofLp 1) H
    let S1 : Euc 2 → Euc 2 → Fin 1 → ℝ :=
      fun p q _ ↦ brouwerS1 μ R (p.ofLp 0) (p.ofLp 1) H (q.ofLp 0) (q.ofLp 1)
    let P : Euc 2 := WithLp.toLp 2 ![L, G]
    ∀ q : Euc 2, K1 P 0 =
      (∑ i : Fin 2, partialDerivP H0 P i * partialDerivQ (fun p' q' ↦ S1 p' q' 0) P q i) +
        H1 P q 0 := by
  intro H0 H1 K1 S1 P
  have hL : 0 < L := lt_of_lt_of_le hG hGL
  have he : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL
  have hK1 : K1 P 0 = secularPart (fun p q ↦ H1 p q 0) P := by
    dsimp only [K1, H1, P]
    simpa [WithLp.ofLp_toLp] using (secularPart_oblateH1_2d μ R hG hGL H).symm
  have hH0_fderiv : HasFDerivAt (fun p : Euc 2 ↦ keplerH0 μ (p.ofLp 0))
      ((-μ ^ 2 / L ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) P := by
    have hproj0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := P)
    have hk : HasDerivAt (keplerH0 μ) (-μ ^ 2 / L ^ 3) ((EuclideanSpace.proj (𝕜 :=
      ℝ) (0 : Fin 2)) P) := by
      simpa [P] using hasDerivAt_keplerH0 μ hL.ne'
    exact hk.comp_hasFDerivAt P hproj0
  have hp0 : partialDerivP H0 P 0 = -μ ^ 2 / L ^ 3 := by
    change (fderiv ℝ (fun p : Euc 2 ↦ keplerH0 μ (p.ofLp 0)) P)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = -μ ^ 2 / L ^ 3
    rw [hH0_fderiv.fderiv]; simp
  have hp1 : partialDerivP H0 P 1 = 0 := by
    change (fderiv ℝ (fun p : Euc 2 ↦ keplerH0 μ (p.ofLp 0)) P)
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0
    rw [hH0_fderiv.fderiv]; simp
  refine vonZeipel_order1_of_homological (H0 := H0) (H1 := H1) (S1 := S1) (K1 := K1) (P := P) 0
    hK1 (fun q ↦ ?_)
  have hS1_diff : DifferentiableAt ℝ (fun q' : Euc 2 ↦ S1 P q' 0) q := by
    set e := delaunayEcc L G
    have hfun : (fun q' : Euc 2 ↦ S1 P q' 0) = fun q' ↦
        (μ ^ 2 * R ^ 2 / (4 * G ^ 5)) *
          ((G ^ 2 - 3 * H ^ 2) * (q'.ofLp 0 - trueAnomaly e (q'.ofLp 0) -
              e * Real.sin (trueAnomaly e (q'.ofLp 0))) +
            (G ^ 2 - H ^ 2) *
              ((3 / 2) * Real.sin (2 * q'.ofLp 1 + 2 * trueAnomaly e (q'.ofLp 0)) +
                (3 * e / 2) * Real.sin (2 * q'.ofLp 1 + trueAnomaly e (q'.ofLp 0)) +
                (e / 2) * Real.sin (2 * q'.ofLp 1 + 3 * trueAnomaly e (q'.ofLp 0)))) :=
      funext fun q' ↦ by simp only [S1, P, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, brouwerS1_def, e]
    rw [hfun]
    have hq0 : DifferentiableAt ℝ (fun q' : Euc 2 ↦ q'.ofLp 0) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hq1 : DifferentiableAt ℝ (fun q' : Euc 2 ↦ q'.ofLp 1) q :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hν : DifferentiableAt ℝ (fun q' : Euc 2 ↦ trueAnomaly e (q'.ofLp 0)) q :=
      ((hasDerivAt_trueAnomaly_l he (q.ofLp 0)).differentiableAt).comp q hq0
    fun_prop
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 := by
    have hsm := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa using hsm.const_add q
  have hcomp_deriv : HasDerivAt
      (fun t : ℝ ↦ S1 P (q + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)
      (partialDerivQ (fun p' q' ↦ S1 p' q' 0) P q 0) 0 := by
    have hf0 : HasFDerivAt (fun q' : Euc 2 ↦ S1 P q' 0)
        (fderiv ℝ (fun q' : Euc 2 ↦ S1 P q' 0) q)
        (q + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      simpa using hS1_diff.hasFDerivAt
    have hc := hf0.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def, partialDerivQ_def] using hc
  have hline_eq : (fun t : ℝ ↦ S1 P (q + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
      fun t : ℝ ↦ brouwerS1 μ R L G H (q.ofLp 0 + t) (q.ofLp 1) := by
    funext t
    have h0 : (q + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 0 = q.ofLp 0 + t := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have h1 : (q + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 = q.ofLp 1 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    simp only [S1, P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h0, h1]
  rw [hline_eq] at hcomp_deriv
  have hshift_deriv : HasDerivAt (fun t : ℝ ↦ brouwerS1 μ R L G H (q.ofLp 0 + t) (q.ofLp 1))
      (deriv (fun l' ↦ brouwerS1 μ R L G H l' (q.ofLp 1)) (q.ofLp 0)) 0 := by
    have h0 : HasDerivAt (fun l' ↦ brouwerS1 μ R L G H l' (q.ofLp 1))
        (deriv (fun l' ↦ brouwerS1 μ R L G H l' (q.ofLp 1)) (q.ofLp 0)) (q.ofLp 0 + 0) := by
      have hd := (hasDerivAt_brouwerS1_l μ R hG hGL H (q.ofLp 0) (q.ofLp 1)).differentiableAt
      simpa using hd.hasDerivAt
    have h1 := h0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q.ofLp 0))
    simpa [Function.comp_def] using h1
  have hqS1 : partialDerivQ (fun p' q' ↦ S1 p' q' 0) P q 0 =
      deriv (fun l' ↦ brouwerS1 μ R L G H l' (q.ofLp 1)) (q.ofLp 0) :=
    hcomp_deriv.unique hshift_deriv
  rw [Fin.sum_univ_two, hp0, hp1, zero_mul, add_zero, hqS1, periodicPart_def, ← hK1]
  simpa [H1, K1, P] using brouwerS1_solves_homological μ R hG hGL H (q.ofLp 0) (q.ofLp 1)

end Section3To4Bridge

/-! ### Part 4: Invariance of `\mathcal{K}_2` under `l`-Independent `g`-Periodic Shifts of `S_1` -/

section ShiftInvariance

private lemma avg_cos_add_nat_mul_two_pi (α : ℝ) {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (α + (k : ℝ) * x) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin (α + (k : ℝ) * t) / (k : ℝ))
        (Real.cos (α + (k : ℝ) * x)) x := fun x _ ↦ by
    have h := ((((hasDerivAt_id x).const_mul (k : ℝ)).const_add α).sin).div_const (k : ℝ)
    refine h.congr_deriv ?_; simp only [id_eq]; field_simp [hk']
  have hcont : Continuous (fun x : ℝ ↦ Real.cos (α + (k : ℝ) * x)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [show α + (k : ℝ) * (2 * Real.pi) = α + (k : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]; simp

private lemma integral_cos_k_zero {k : ℕ} (hk : k ≠ 0) :
    ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * ν) = 0 := by
  simpa using avg_cos_add_nat_mul_two_pi 0 hk

private lemma lAvg_deriv_oblateH1_G (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L)
    (H g : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi),
        deriv (fun G' ↦ oblateH1 μ R L G' H l g) G =
      (μ ^ 4 * R ^ 2 / (4 * L ^ 3 * G ^ 6)) * (3 * G ^ 2 - 15 * H ^ 2) := by
  have hL : 0 < L := lt_trans hG hGL
  have he : 0 < delaunayEcc L G := delaunayEcc_pos hG hGL
  have he_lt : |delaunayEcc L G| < 1 := abs_delaunayEcc_lt_one hG hGL.le
  set e := delaunayEcc L G
  let Φ : ℝ → ℝ := fun ν ↦
    let ar := (L / G) ^ 2 * (1 + e * Real.cos ν)
    let B := (-G ^ 2 + 3 * H ^ 2) + 3 * (G ^ 2 - H ^ 2) * Real.cos (2 * g + 2 * ν)
    (3 * μ ^ 4 * R ^ 2 * H ^ 2 / (2 * L ^ 6 * G ^ 3)) * ar ^ 3 * (Real.cos (2 * g + 2 * ν) - 1) +
      (μ ^ 4 * R ^ 2 / (4 * L ^ 6 * G ^ 2)) *
        (3 * ar ^ 2 * B * (ar ^ 2 * Real.cos ν * (-G / (e * L ^ 2))) -
          6 * ar ^ 3 * (G ^ 2 - H ^ 2) * Real.sin (2 * g + 2 * ν) *
            (-((2 + e * Real.cos ν) * Real.sin ν) / (e * G)))
  have hpt : ∀ l : ℝ, deriv (fun G' ↦ oblateH1 μ R L G' H l g) G = Φ (trueAnomaly e l) := fun l ↦ by
    rw [(hasDerivAt_oblateH1_G μ R hG hGL H l g).deriv]
    simp only [Φ, radiusRatio_def, e]
  simp_rw [hpt]
  have hΦ_cont : Continuous Φ := by dsimp only [Φ]; fun_prop
  rw [integral_meanAnomaly_eq_trueAnomaly he_lt hΦ_cont]
  let c0 : ℝ := 3 * R ^ 2 * μ ^ 4 * (G ^ 2 - 5 * H ^ 2) / (4 * G ^ 6 * L ^ 3)
  let c1 : ℝ := 2 * 3 * R ^ 2 * μ ^ 4 *
    (3 * G ^ 2 * e ^ 2 + 4 * G ^ 2 - 17 * H ^ 2 * e ^ 2 - 12 * H ^ 2) / (32 * G ^ 6 * L ^ 3 * e)
  let c2 : ℝ := 2 * 3 * R ^ 2 * μ ^ 4 * (G ^ 2 - 3 * H ^ 2) / (8 * G ^ 6 * L ^ 3)
  let c3 : ℝ := 2 * 3 * R ^ 2 * e * μ ^ 4 * (G ^ 2 - 3 * H ^ 2) / (32 * G ^ 6 * L ^ 3)
  let dm1 : ℝ := 2 * (-3 * R ^ 2 * e * μ ^ 4 * (G - H) * (G + H) / (64 * G ^ 6 * L ^ 3))
  let d1 : ℝ := 2 * (-3 * R ^ 2 * μ ^ 4 *
    (7 * G ^ 2 * e ^ 2 - 4 * G ^ 2 - 15 * H ^ 2 * e ^ 2 + 4 * H ^ 2) / (64 * G ^ 6 * L ^ 3 * e))
  let d2 : ℝ := 2 * (-3 * R ^ 2 * μ ^ 4 * (3 * G ^ 2 - 5 * H ^ 2) / (8 * G ^ 6 * L ^ 3))
  let d3 : ℝ := 2 * (-3 * R ^ 2 * μ ^ 4 *
    (11 * G ^ 2 * e ^ 2 + 28 * G ^ 2 - 19 * H ^ 2 * e ^ 2 - 28 * H ^ 2) / (64 * G ^ 6 * L ^ 3 * e))
  let d4 : ℝ := 2 * (-9 * R ^ 2 * μ ^ 4 * (G - H) * (G + H) / (8 * G ^ 6 * L ^ 3))
  let d5 : ℝ := 2 * (-15 * R ^ 2 * e * μ ^ 4 * (G - H) * (G + H) / (64 * G ^ 6 * L ^ 3))
  let t0 : ℝ → ℝ := fun _ ↦ c0
  let t1 : ℝ → ℝ := fun ν ↦ c1 * Real.cos ν
  let t2 : ℝ → ℝ := fun ν ↦ c2 * Real.cos (2 * ν)
  let t3 : ℝ → ℝ := fun ν ↦ c3 * Real.cos (3 * ν)
  let tm1 : ℝ → ℝ := fun ν ↦ dm1 * Real.cos (2 * g - ν)
  let td1 : ℝ → ℝ := fun ν ↦ d1 * Real.cos (2 * g + ν)
  let td2 : ℝ → ℝ := fun ν ↦ d2 * Real.cos (2 * g + 2 * ν)
  let td3 : ℝ → ℝ := fun ν ↦ d3 * Real.cos (2 * g + 3 * ν)
  let td4 : ℝ → ℝ := fun ν ↦ d4 * Real.cos (2 * g + 4 * ν)
  let td5 : ℝ → ℝ := fun ν ↦ d5 * Real.cos (2 * g + 5 * ν)
  have hrewrite : ∀ ν : ℝ,
      Φ ν * (Real.sqrt (1 - e ^ 2) ^ 3 / (1 + e * Real.cos ν) ^ 2) =
        (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3 + td4 + td5) ν := fun ν ↦ by
    have hq_ne : 1 + e * Real.cos ν ≠ 0 := by
      have habs : |e * Real.cos ν| < 1 := by
        rw [abs_mul]
        calc |e| * |Real.cos ν| ≤ |e| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ < 1 := by simpa using he_lt
      linarith [neg_le_abs (e * Real.cos ν)]
    rw [sqrt_one_sub_delaunayEcc_sq hG hGL.le]
    dsimp only [Φ, t0, t1, t2, t3, tm1, td1, td2, td3, td4, td5,
      c0, c1, c2, c3, dm1, d1, d2, d3, d4, d5]
    have hgm1 : Real.cos (2 * g - ν) =
        Real.cos (2 * g + 2 * ν) * (4 * Real.cos ν ^ 3 - 3 * Real.cos ν) +
          Real.sin (2 * g + 2 * ν) * (3 * Real.sin ν - 4 * Real.sin ν ^ 3) := by
      rw [show 2 * g - ν = (2 * g + 2 * ν) - 3 * ν by ring, Real.cos_sub,
        Real.cos_three_mul ν, Real.sin_three_mul ν]
    have hg1 : Real.cos (2 * g + ν) =
        Real.cos (2 * g + 2 * ν) * Real.cos ν + Real.sin (2 * g + 2 * ν) * Real.sin ν := by
      rw [show 2 * g + ν = (2 * g + 2 * ν) - ν by ring, Real.cos_sub]
    have hg3 : Real.cos (2 * g + 3 * ν) =
        Real.cos (2 * g + 2 * ν) * Real.cos ν - Real.sin (2 * g + 2 * ν) * Real.sin ν := by
      rw [show 2 * g + 3 * ν = (2 * g + 2 * ν) + ν by ring, Real.cos_add]
    have hg4 : Real.cos (2 * g + 4 * ν) =
        Real.cos (2 * g + 2 * ν) * (2 * Real.cos ν ^ 2 - 1) -
          Real.sin (2 * g + 2 * ν) * (2 * Real.sin ν * Real.cos ν) := by
      rw [show 2 * g + 4 * ν = (2 * g + 2 * ν) + 2 * ν by ring, Real.cos_add,
        Real.cos_two_mul ν, Real.sin_two_mul ν]
    have hg5 : Real.cos (2 * g + 5 * ν) =
        Real.cos (2 * g + 2 * ν) * (4 * Real.cos ν ^ 3 - 3 * Real.cos ν) -
          Real.sin (2 * g + 2 * ν) * (3 * Real.sin ν - 4 * Real.sin ν ^ 3) := by
      rw [show 2 * g + 5 * ν = (2 * g + 2 * ν) + 3 * ν by ring, Real.cos_add,
        Real.cos_three_mul ν, Real.sin_three_mul ν]
    have hcos2 : Real.cos (2 * ν) = 2 * Real.cos ν ^ 2 - 1 := Real.cos_two_mul ν
    have hcos3 : Real.cos (3 * ν) = 4 * Real.cos ν ^ 3 - 3 * Real.cos ν := Real.cos_three_mul ν
    have hsin_sq : Real.sin ν ^ 2 = 1 - Real.cos ν ^ 2 := by linarith [Real.sin_sq_add_cos_sq ν]
    simp only [Pi.add_apply]
    rw [hgm1, hg1, hg3, hg4, hg5, hcos2, hcos3,
      show Real.sin ν ^ 3 = Real.sin ν * Real.sin ν ^ 2 by ring, hsin_sq]
    field_simp [hG.ne', hL.ne', he.ne', hq_ne]; ring
  rw [intervalIntegral.integral_congr fun ν _ ↦ hrewrite ν]
  have hi_c0 : ∫ ν in (0 : ℝ)..(2 * Real.pi), t0 ν = 2 * Real.pi * c0 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hi_c1 : ∫ ν in (0 : ℝ)..(2 * Real.pi), t1 ν = 0 := by
    dsimp only [t1]; rw [intervalIntegral.integral_const_mul]
    have h := integral_cos_k_zero one_ne_zero; simp only [Nat.cast_one, one_mul] at h
    rw [h, mul_zero]
  have hi_c2 : ∫ ν in (0 : ℝ)..(2 * Real.pi), t2 ν = 0 := by
    dsimp only [t2]; rw [intervalIntegral.integral_const_mul]
    have h := integral_cos_k_zero (by norm_num : (2 : ℕ) ≠ 0); simp only [Nat.cast_ofNat] at h
    rw [h, mul_zero]
  have hi_c3 : ∫ ν in (0 : ℝ)..(2 * Real.pi), t3 ν = 0 := by
    dsimp only [t3]; rw [intervalIntegral.integral_const_mul]
    have h := integral_cos_k_zero (by norm_num : (3 : ℕ) ≠ 0); simp only [Nat.cast_ofNat] at h
    rw [h, mul_zero]
  have hi_dm1 : ∫ ν in (0 : ℝ)..(2 * Real.pi), tm1 ν = 0 := by
    dsimp only [tm1]; rw [intervalIntegral.integral_const_mul]
    have h : ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * g - ν) = 0 := by
      have hcongr : ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * g - ν) =
          ∫ ν in (0 : ℝ)..(2 * Real.pi), Real.cos (-2 * g + (1 : ℕ) * ν) :=
        intervalIntegral.integral_congr fun ν _ ↦ by
          rw [show 2 * g - ν = -(-2 * g + (1 : ℕ) * ν) by push_cast; ring, Real.cos_neg]
      rw [hcongr, avg_cos_add_nat_mul_two_pi (-2 * g) one_ne_zero]
    rw [h, mul_zero]
  have hi_d1 : ∫ ν in (0 : ℝ)..(2 * Real.pi), td1 ν = 0 := by
    dsimp only [td1]; rw [intervalIntegral.integral_const_mul]
    have h := avg_cos_add_nat_mul_two_pi (2 * g) one_ne_zero
    simp only [Nat.cast_one, one_mul] at h; rw [h, mul_zero]
  have hi_d2 : ∫ ν in (0 : ℝ)..(2 * Real.pi), td2 ν = 0 := by
    dsimp only [td2]; rw [intervalIntegral.integral_const_mul]
    have h := avg_cos_add_nat_mul_two_pi (2 * g) (by norm_num : (2 : ℕ) ≠ 0)
    simp only [Nat.cast_ofNat] at h; rw [h, mul_zero]
  have hi_d3 : ∫ ν in (0 : ℝ)..(2 * Real.pi), td3 ν = 0 := by
    dsimp only [td3]; rw [intervalIntegral.integral_const_mul]
    have h := avg_cos_add_nat_mul_two_pi (2 * g) (by norm_num : (3 : ℕ) ≠ 0)
    simp only [Nat.cast_ofNat] at h; rw [h, mul_zero]
  have hi_d4 : ∫ ν in (0 : ℝ)..(2 * Real.pi), td4 ν = 0 := by
    dsimp only [td4]; rw [intervalIntegral.integral_const_mul]
    have h := avg_cos_add_nat_mul_two_pi (2 * g) (by norm_num : (4 : ℕ) ≠ 0)
    simp only [Nat.cast_ofNat] at h; rw [h, mul_zero]
  have hi_d5 : ∫ ν in (0 : ℝ)..(2 * Real.pi), td5 ν = 0 := by
    dsimp only [td5]; rw [intervalIntegral.integral_const_mul]
    have h := avg_cos_add_nat_mul_two_pi (2 * g) (by norm_num : (5 : ℕ) ≠ 0)
    simp only [Nat.cast_ofNat] at h; rw [h, mul_zero]
  have ht0 : IntervalIntegrable t0 volume 0 (2 * Real.pi) := intervalIntegrable_const
  have ht1 : IntervalIntegrable t1 volume 0 (2 * Real.pi) :=
    (by dsimp only [t1]; fun_prop : Continuous t1).intervalIntegrable _ _
  have ht2 : IntervalIntegrable t2 volume 0 (2 * Real.pi) :=
    (by dsimp only [t2]; fun_prop : Continuous t2).intervalIntegrable _ _
  have ht3 : IntervalIntegrable t3 volume 0 (2 * Real.pi) :=
    (by dsimp only [t3]; fun_prop : Continuous t3).intervalIntegrable _ _
  have htm1 : IntervalIntegrable tm1 volume 0 (2 * Real.pi) :=
    (by dsimp only [tm1]; fun_prop : Continuous tm1).intervalIntegrable _ _
  have htd1 : IntervalIntegrable td1 volume 0 (2 * Real.pi) :=
    (by dsimp only [td1]; fun_prop : Continuous td1).intervalIntegrable _ _
  have htd2 : IntervalIntegrable td2 volume 0 (2 * Real.pi) :=
    (by dsimp only [td2]; fun_prop : Continuous td2).intervalIntegrable _ _
  have htd3 : IntervalIntegrable td3 volume 0 (2 * Real.pi) :=
    (by dsimp only [td3]; fun_prop : Continuous td3).intervalIntegrable _ _
  have htd4 : IntervalIntegrable td4 volume 0 (2 * Real.pi) :=
    (by dsimp only [td4]; fun_prop : Continuous td4).intervalIntegrable _ _
  have htd5 : IntervalIntegrable td5 volume 0 (2 * Real.pi) :=
    (by dsimp only [td5]; fun_prop : Continuous td5).intervalIntegrable _ _
  have hsum_int :
      (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3 + td4 + td5) ν) = 2 * Real.pi * c0 := by
    have i1 := ht0.add ht1
    have i2 := i1.add ht2
    have i3 := i2.add ht3
    have i4 := i3.add htm1
    have i5 := i4.add htd1
    have i6 := i5.add htd2
    have i7 := i6.add htd3
    have i8 := i7.add htd4
    have s9 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3 + td4 + td5) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3 + td4) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), td5 ν :=
      intervalIntegral.integral_add i8 htd5
    have s8 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3 + td4) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), td4 ν :=
      intervalIntegral.integral_add i7 htd4
    have s7 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1 + td1 + td2 + td3) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2 + t3 + tm1 + td1 + td2) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), td3 ν :=
      intervalIntegral.integral_add i6 htd3
    have s6 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1 + td1 + td2) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2 + t3 + tm1 + td1) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), td2 ν :=
      intervalIntegral.integral_add i5 htd2
    have s5 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1 + td1) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2 + t3 + tm1) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), td1 ν :=
      intervalIntegral.integral_add i4 htd1
    have s4 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3 + tm1) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2 + t3) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), tm1 ν :=
      intervalIntegral.integral_add i3 htm1
    have s3 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2 + t3) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1 + t2) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), t3 ν :=
      intervalIntegral.integral_add i2 ht3
    have s2 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1 + t2) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi),
          (t0 + t1) ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), t2 ν :=
      intervalIntegral.integral_add i1 ht2
    have s1 : (∫ ν in (0 : ℝ)..(2 * Real.pi),
        (t0 + t1) ν) =
        (∫ ν in (0 : ℝ)..(2 * Real.pi), t0 ν) +
        ∫ ν in (0 : ℝ)..(2 * Real.pi), t1 ν :=
      intervalIntegral.integral_add ht0 ht1
    rw [s9, hi_d5, add_zero, s8, hi_d4, add_zero, s7, hi_d3, add_zero,
      s6, hi_d2, add_zero, s5, hi_d1, add_zero, s4, hi_dm1, add_zero,
      s3, hi_c3, add_zero, s2, hi_c2, add_zero, s1, hi_c1, add_zero]
    exact hi_c0
  rw [hsum_int]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  dsimp only [c0]; field_simp [hpi]; ring

/-- Invariance of the second-order secular Hamiltonian `\mathcal{K}_2` under adding any `C^1`
`2\pi`-periodic `l`-independent function `C(g)` to `S_1`: the extra contribution
`(∂H_1/∂G) · C'(g)` has vanishing `(l, g)`-average for `0 < G < L`. In particular, `brouwerS1`
and `brouwerS1Fourier` produce the exact same second-order secular Hamiltonian `brouwerK2`. -/
theorem doubleAvg_oblateH1_dG_mul_shift_eq_zero (μ R : ℝ) {L G : ℝ} (hG : 0 < G) (hGL : G < L)
    (H : ℝ) {C C' : ℝ → ℝ} (hCper : Function.Periodic C (2 * Real.pi))
    (hCderiv : ∀ g, HasDerivAt C (C' g) g) (hC'cont : Continuous C') :
    (2 * Real.pi)⁻¹ * ∫ g in (0 : ℝ)..(2 * Real.pi),
      (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi),
        deriv (fun G' ↦ oblateH1 μ R L G' H l g) G * deriv C g = 0 := by
  have hinner : ∀ g : ℝ,
      (2 * Real.pi)⁻¹ * ∫ l in (0 : ℝ)..(2 * Real.pi),
          deriv (fun G' ↦ oblateH1 μ R L G' H l g) G * deriv C g =
        ((μ ^ 4 * R ^ 2 / (4 * L ^ 3 * G ^ 6)) * (3 * G ^ 2 - 15 * H ^ 2)) * C' g := fun g ↦ by
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, lAvg_deriv_oblateH1_G μ R hG hGL H g,
      (hCderiv g).deriv]
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun g _ ↦ hCderiv g)
      (hC'cont.intervalIntegrable _ _)]
  have hper0 : C (2 * Real.pi) - C 0 = 0 := by
    rw [sub_eq_zero]; simpa only [zero_add] using hCper 0
  rw [hper0, mul_zero, mul_zero]

end ShiftInvariance

end

end Papers.arxiv_2212_14243
