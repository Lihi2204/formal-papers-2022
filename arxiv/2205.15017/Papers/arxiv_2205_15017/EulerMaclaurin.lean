module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camosso Simone, "The half-form
   $\sqrt{dx}$", arXiv:2205.15017 (v1), https://arxiv.org/abs/2205.15017. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Dirichlet Eta Analytic Continuation and Euler–Maclaurin Infrastructure

Provides the special-value identity $\zeta(-1/2) = -\frac{\zeta(3/2)}{4\pi}$, the
second-differenced Dirichlet eta analytic continuation on $\{s \in \mathbb{C} \mid
\mathrm{Re}(s) > -1\}$ identifying its values at $s = 1/2$ and $s = -1/2$ with
$(1 - 2^{1 - s})\zeta(s)$, and the $3$-step and $5$-step unit-interval Euler–Maclaurin
integration-by-parts identities and $p$-series tail estimates used to prove Ramanujan's
square-root asymptotic expansions in `Papers.«arxiv-2205.15017».RamanujanSums`
(Section II of S. Camosso, *The half-form $\sqrt{dx}$*, `arXiv:2205.15017v1`).

## Main declarations

- `Papers.«arxiv-2205.15017».riemannZeta_neg_one_half`,
  `Papers.«arxiv-2205.15017».riemannZeta_neg_one_half_re`: functional-equation evaluation
  $\zeta(-1/2) = -\frac{\zeta(3/2)}{4\pi}$.
- `Papers.«arxiv-2205.15017».eta2`, `Papers.«arxiv-2205.15017».eta2_eq_etaZeta_of_half`:
  analytic continuation of the second-differenced Dirichlet eta series to $\mathrm{Re}(s) > -1$
  and its evaluation at $s = \pm 1/2$.
- `Papers.«arxiv-2205.15017».em_unit_step_three`,
  `Papers.«arxiv-2205.15017».em_unit_step_five`: $3$-step and $5$-step Euler–Maclaurin
  integration-by-parts identities on $[0, 1]$.

## Source correspondence

* `main.tex` (`arXiv:2205.15017v1`):
  - Eqs. (4)–(5) (`\label{Ramanujan1}`, `\label{Ramanujan2}`, lines 104–118): analytic continuation
    of $\zeta(1/2)$ and $\zeta(-1/2) = -\zeta(3/2)/(4\pi)$ and Euler–Maclaurin remainder machinery.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2205_15017

/-! ### Value $\zeta(-1/2) = -\zeta(3/2) / (4\pi)$ -/

/-- Functional-equation evaluation $\zeta(-1/2) = -\frac{\zeta(3/2)}{4\pi}$. -/
theorem riemannZeta_neg_one_half :
    riemannZeta (-(1 / 2 : ℂ)) = -riemannZeta (3 / 2 : ℂ) / (4 * (π : ℂ)) := by
  have hs_neg : ∀ n : ℕ, (3 / 2 : ℂ) ≠ -n := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [div_ofNat_re, re_ofNat, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_ne1 : (3 / 2 : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have hfe := riemannZeta_one_sub hs_neg hs_ne1
  have hsub : (1 : ℂ) - (3 / 2 : ℂ) = -(1 / 2 : ℂ) := by ring
  rw [hsub] at hfe
  have hgam : Complex.Gamma (3 / 2 : ℂ) = ((Real.sqrt π / 2 : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by ring, Complex.Gamma_add_one (1 / 2 : ℂ)
      (by norm_num), Complex.Gamma_one_half_eq]
    rw [show (π : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]]
    push_cast
    ring
  have hcos : Complex.cos ((π : ℂ) * (3 / 2 : ℂ) / 2) = ((-Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    have hreal : Complex.cos ((π : ℂ) * (3 / 2 : ℂ) / 2) =
        ((Real.cos (3 * π / 4) : ℝ) : ℂ) := by
      rw [show (π : ℂ) * (3 / 2 : ℂ) / 2 = ((3 * π / 4 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos]
    have hval : Real.cos (3 * π / 4) = -Real.sqrt 2 / 2 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      ring
    rw [hreal, hval]
  have hpow : ((2 : ℂ) * (π : ℂ)) ^ (-(3 / 2 : ℂ)) =
      (((2 * π) * Real.sqrt (2 * π) : ℝ)⁻¹ : ℂ) := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 : ℂ) * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      show -(3 / 2 : ℂ) = ((-3 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow h2pi_pos.le, ← Complex.ofReal_inv]
    congr 1
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg h2pi_pos.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h2pi_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hfe, hgam, hcos, hpow]
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_pi : (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) = (π : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hsqrt_2pi : (Real.sqrt (2 * π) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul (by norm_num)]
  have hsqrt_2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hsqrt_2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsqrt_pi_ne : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  rw [hsqrt_2pi]
  field_simp [hpi_ne, hsqrt_2_ne, hsqrt_pi_ne]
  ring

/-- Real-part identity `(riemannZeta (-(1 / 2 : ℂ))).re = -(riemannZeta (3 / 2)).re / (4 * π)`. -/
theorem riemannZeta_neg_one_half_re :
    (riemannZeta (-(1 / 2 : ℂ))).re = -(riemannZeta (3 / 2 : ℂ)).re / (4 * π) := by
  rw [riemannZeta_neg_one_half]
  have hden : (4 * (π : ℂ)) = ((4 * π : ℝ) : ℂ) := by push_cast; ring
  rw [hden, Complex.div_ofReal_re, Complex.neg_re]

/-! ### Analytic Continuation of the Second-Differenced Dirichlet Eta Series -/

/-- General $m$-th second-difference term $(2m + 1)^{-s} - 2(2m + 2)^{-s} + (2m + 3)^{-s}$ of the
Dirichlet eta series. -/
noncomputable def eta2Term (m : ℕ) (s : ℂ) : ℂ :=
  ((2 * m + 1 : ℝ) : ℂ) ^ (-s) - 2 * ((2 * m + 2 : ℝ) : ℂ) ^ (-s) +
    ((2 * m + 3 : ℝ) : ℂ) ^ (-s)

/-- Second-differenced Dirichlet eta series $\frac{1}{2}(1 + \sum_{m=0}^\infty \Delta^2_m(s))$,
convergent and analytic on $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > -1\}$. -/
noncomputable def eta2 (s : ℂ) : ℂ :=
  (1 + ∑' m : ℕ, eta2Term m s) / 2

/-- Definitional unfolding of `eta2`. -/
lemma eta2_def (s : ℂ) :
    eta2 s = (1 + ∑' m : ℕ, eta2Term m s) / 2 := (rfl)

private lemma hasDerivAt_shift_cpow (b : ℝ) {x : ℝ} (hbx : 0 < b + x) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ ((b + t : ℝ) : ℂ) ^ (-s))
      (-s * ((b + x : ℝ) : ℂ) ^ (-s - 1)) x := by
  have hlog : (fun t : ℝ ↦ ((b + t : ℝ) : ℂ) ^ (-s)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ Complex.exp (-s * (Real.log (b + t) : ℂ)) := by
    have hopen : IsOpen {t : ℝ | 0 < b + t} :=
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    filter_upwards [hopen.mem_nhds hbx] with t ht
    have htpos : 0 < b + t := ht
    have ht0 : ((b + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
    rw [Complex.cpow_def_of_ne_zero ht0, ← Complex.ofReal_log htpos.le, mul_comm]
  have hder : HasDerivAt (fun t : ℝ ↦ Complex.exp (-s * (Real.log (b + t) : ℂ)))
      (Complex.exp (-s * (Real.log (b + x) : ℂ)) * (-s * (((b + x)⁻¹ : ℝ) : ℂ))) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ b + t) 1 x := by
      simpa using (hasDerivAt_id x).const_add b
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.log (b + t) : ℂ)) (((b + x)⁻¹ : ℝ) : ℂ) x := by
      simpa using (hlin.log hbx.ne').ofReal_comp
    exact (h1.const_mul (-s)).cexp
  refine (hder.congr_of_eventuallyEq hlog).congr_deriv ?_
  have ha0 : ((b + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbx.ne'
  conv_rhs => rw [Complex.cpow_sub _ _ ha0, Complex.cpow_one, Complex.cpow_def_of_ne_zero ha0,
    ← Complex.ofReal_log hbx.le]
  push_cast
  field_simp [ha0]

private lemma hasDerivAt_shift_cpow_two (b : ℝ) {x : ℝ} (hbx : 0 < b + x) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ -s * ((b + t : ℝ) : ℂ) ^ (-s - 1))
      (s * (s + 1) * ((b + x : ℝ) : ℂ) ^ (-s - 2)) x := by
  have h1 := (hasDerivAt_shift_cpow b hbx (s + 1)).const_mul (-s)
  have heq : -(s + 1) = -s - 1 := by ring
  have heq2 : (-s - 1) - 1 = -s - 2 := by ring
  rw [heq, heq2] at h1
  exact h1.congr_deriv (by ring)

private lemma eta2Term_eq_double_integral (m : ℕ) (s : ℂ) :
    eta2Term m s =
      s * (s + 1) * ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
        ((2 * m + 1 + t + u : ℝ) : ℂ) ^ (-s - 2) := by
  let a : ℝ := 2 * (m : ℝ) + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 :
      (((a + 2 : ℝ) : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)) -
          (((a + 1 : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s)) =
        ∫ t in (0 : ℝ)..1,
          (-s * ((a + 1 + t : ℝ) : ℂ) ^ (-s - 1) - -s * ((a + t : ℝ) : ℂ) ^ (-s - 1)) := by
    have hf1 : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ ((a + 1 + t : ℝ) : ℂ) ^ (-s) - ((a + t : ℝ) : ℂ) ^ (-s))
          (-s * ((a + 1 + x : ℝ) : ℂ) ^ (-s - 1) - -s * ((a + x : ℝ) : ℂ) ^ (-s - 1)) x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (hasDerivAt_shift_cpow (a + 1) (by linarith [hx.1]) s).sub
        (hasDerivAt_shift_cpow a (by linarith [hx.1]) s)
    have hc1 : ContinuousOn
        (fun x : ℝ ↦ -s * ((a + 1 + x : ℝ) : ℂ) ^ (-s - 1) -
          -s * ((a + x : ℝ) : ℂ) ^ (-s - 1))
        (uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine (continuousOn_const.mul (ContinuousOn.cpow_const ?_ ?_)).sub
        (continuousOn_const.mul (ContinuousOn.cpow_const ?_ ?_))
      · exact (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
      · intro x hx; exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hx.1])
      · exact (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
      · intro x hx; exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hx.1])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hf1 hc1.intervalIntegrable
    simpa [add_assoc, show a + 1 + 1 = a + 2 by ring] using hint.symm
  have h3 : ∀ t ∈ uIcc (0 : ℝ) 1,
      -s * ((a + 1 + t : ℝ) : ℂ) ^ (-s - 1) - -s * ((a + t : ℝ) : ℂ) ^ (-s - 1) =
        s * (s + 1) * ∫ u in (0 : ℝ)..1, ((a + t + u : ℝ) : ℂ) ^ (-s - 2) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hder : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ -s * ((a + t + u : ℝ) : ℂ) ^ (-s - 1))
          (s * (s + 1) * ((a + t + u : ℝ) : ℂ) ^ (-s - 2)) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      exact hasDerivAt_shift_cpow_two (a + t) (by linarith [ht.1, hu.1]) s
    have hcont : ContinuousOn (fun u : ℝ ↦ s * (s + 1) * ((a + t + u : ℝ) : ℂ) ^ (-s - 2))
        (uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (ContinuousOn.cpow_const ?_ ?_)
      · exact (continuous_ofReal.comp (continuous_const.add continuous_id)).continuousOn
      · intro u hu; exact Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1, hu.1])
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    simpa [show a + t + 1 = a + 1 + t by ring, add_zero] using hint.symm
  have hlhs : eta2Term m s =
      (((a + 2 : ℝ) : ℂ) ^ (-s) - ((a + 1 : ℝ) : ℂ) ^ (-s)) -
        (((a + 1 : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s)) := by
    dsimp [eta2Term, a]
    norm_num
    ring_nf
  rw [hlhs, h2]
  have hcongr :
      (∫ t in (0 : ℝ)..1,
          (-s * ((a + 1 + t : ℝ) : ℂ) ^ (-s - 1) - -s * ((a + t : ℝ) : ℂ) ^ (-s - 1))) =
        ∫ t in (0 : ℝ)..1,
          s * (s + 1) * ∫ u in (0 : ℝ)..1, ((2 * (m : ℝ) + 1 + t + u : ℝ) : ℂ) ^ (-s - 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    simpa [a] using h3 t ht
  rw [hcongr, intervalIntegral.integral_const_mul]

private lemma norm_eta2Term_le (m : ℕ) {s : ℂ} {σ R : ℝ}
    (hσ2 : -2 ≤ σ) (hσ : σ ≤ s.re) (hR : ‖s‖ ≤ R) :
    ‖eta2Term m s‖ ≤ R * (R + 1) * ((2 * (m : ℝ) + 1) ^ (-σ - 2)) := by
  have hR0 : 0 ≤ R := (norm_nonneg s).trans hR
  rw [eta2Term_eq_double_integral m s, norm_mul]
  have h1 : ‖s * (s + 1)‖ ≤ R * (R + 1) := by
    rw [norm_mul]
    exact mul_le_mul hR ((norm_add_le s 1).trans (by simpa using add_le_add_right hR 1))
      (norm_nonneg _) hR0
  have ha_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have ha_ge1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 :
      ‖∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1,
          ((2 * (m : ℝ) + 1 + t + u : ℝ) : ℂ) ^ (-s - 2)‖ ≤
        (2 * (m : ℝ) + 1) ^ (-σ - 2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 * (m : ℝ) + 1) ^ (-σ - 2)) (fun t ht ↦ ?_)).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 * (m : ℝ) + 1) ^ (-σ - 2)) (fun u hu ↦ ?_)).trans (by simp)
    rw [uIoc_of_le zero_le_one] at hu
    have hpos : 0 < (2 * (m : ℝ) + 1 + t + u) := by linarith [ht.1, hu.1]
    have hge : 2 * (m : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 + t + u := by linarith [ht.1, hu.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp only [sub_re, neg_re, re_ofNat]
    calc
      (2 * (m : ℝ) + 1 + t + u) ^ (-s.re - 2)
          ≤ (2 * (m : ℝ) + 1) ^ (-s.re - 2) :=
            Real.rpow_le_rpow_of_nonpos ha_pos hge (by linarith)
      _ ≤ (2 * (m : ℝ) + 1) ^ (-σ - 2) :=
          Real.rpow_le_rpow_of_exponent_le ha_ge1 (by linarith)
  exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hR0 (by linarith))

private lemma summable_eta2_bound {σ R : ℝ} (hσ : -1 < σ) (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ R * (R + 1) * ((2 * (m : ℝ) + 1) ^ (-σ - 2))) := by
  have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℝ) ^ (σ + 2))⁻¹) := by
    have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (σ + 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ ↦
      ((n : ℝ) ^ (σ + 2))⁻¹) 1).mpr hs
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) (hbase.mul_left
    (R * (R + 1)))
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (m : ℝ) + 1 ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrpow : (2 * (m : ℝ) + 1) ^ (-σ - 2) ≤ ((m + 1 : ℝ) ^ (σ + 2))⁻¹ := by
    rw [← Real.rpow_neg hm1.le, show -(σ + 2) = -σ - 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hm1 hle (by linarith)
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Summability of `eta2Term m s` for all `s` with `-1 < s.re`. -/
theorem summable_eta2Term {s : ℂ} (hs : -1 < s.re) :
    Summable (fun m : ℕ ↦ eta2Term m s) := by
  refine (summable_eta2_bound hs (norm_nonneg s)).of_norm_bounded fun m ↦ ?_
  exact norm_eta2Term_le m (by linarith) le_rfl le_rfl

private lemma differentiable_const_ofReal_neg_cpow {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (fun s : ℂ ↦ ((a : ℝ) : ℂ) ^ (-s)) :=
  (differentiable_id.neg).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))

private lemma analyticOnNhd_eta2 :
    AnalyticOnNhd ℂ eta2 {s : ℂ | -1 < s.re} := by
  have hdiff : DifferentiableOn ℂ eta2 {s : ℂ | -1 < s.re} := by
    intro s₀ hs₀
    let σ : ℝ := (-1 + s₀.re) / 2
    let r : ℝ := s₀.re - σ
    have hσ : -1 < σ := by dsimp [σ]; linarith [Set.mem_ofPred_eq.mp hs₀]
    have hr : 0 < r := by dsimp [r, σ]; linarith [Set.mem_ofPred_eq.mp hs₀]
    let R : ℝ := ‖s₀‖ + r
    have hball : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, eta2Term m s) (Metric.ball s₀ r) := by
      refine Complex.differentiableOn_tsum_of_summable_norm (F := eta2Term)
        (summable_eta2_bound hσ (add_nonneg (norm_nonneg s₀) hr.le)) (fun m ↦ ?_)
        Metric.isOpen_ball (fun m w hw ↦ ?_)
      · refine (((differentiable_const_ofReal_neg_cpow (by positivity : (0 : ℝ) < 2 * m + 1)).sub
          ((differentiable_const_ofReal_neg_cpow
            (by positivity : (0 : ℝ) < 2 * m + 2)).const_mul 2)).add
          (differentiable_const_ofReal_neg_cpow
            (by positivity : (0 : ℝ) < 2 * m + 3))).differentiableOn
      · rw [Metric.mem_ball, dist_eq_norm_sub'] at hw
        have hre_diff : s₀.re - w.re ≤ ‖s₀ - w‖ := by
          have := Complex.abs_re_le_norm (s₀ - w)
          rw [Complex.sub_re] at this
          linarith [le_abs_self (s₀.re - w.re)]
        have hw_re : σ ≤ w.re := by dsimp [r] at hw; linarith
        have hw_norm : ‖w‖ ≤ R := by
          have := norm_sub_norm_le w s₀
          rw [norm_sub_rev] at this
          dsimp [R]
          linarith
        exact norm_eta2Term_le m (by linarith) hw_re hw_norm
    have h_at : DifferentiableAt ℂ eta2 s₀ := by
      have hsum_at : DifferentiableAt ℂ (fun s : ℂ ↦ ∑' m : ℕ, eta2Term m s) s₀ :=
        hball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      change DifferentiableAt ℂ (fun s : ℂ ↦ (1 + ∑' m : ℕ, eta2Term m s) / 2) s₀
      exact ((differentiableAt_const (1 : ℂ)).add hsum_at).div_const 2
    exact h_at.differentiableWithinAt
  exact hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)

/-- Finite telescoping identity relating partial sums of `eta2Term` to partial sums of $k^{-s}$. -/
theorem eta2Term_finite_sum_eq (M : ℕ) (s : ℂ) :
    1 + ∑ m ∈ Finset.range M, eta2Term m s =
      2 * (∑ k ∈ Finset.Icc 1 (2 * M), ((k : ℝ) : ℂ) ^ (-s) -
        (2 : ℂ) ^ (1 - s) * ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) : ℂ) ^ (-s)) +
        ((2 * M + 1 : ℝ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp [Complex.one_cpow]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have h2M : 2 * (M + 1) = 2 * M + 2 := by ring
    have h_icc_even :
        ∑ k ∈ Finset.Icc 1 (2 * (M + 1)), ((k : ℝ) : ℂ) ^ (-s) =
          ∑ k ∈ Finset.Icc 1 (2 * M), ((k : ℝ) : ℂ) ^ (-s) +
            ((2 * M + 1 : ℝ) : ℂ) ^ (-s) + ((2 * M + 2 : ℝ) : ℂ) ^ (-s) := by
      rw [h2M, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      push_cast
      ring_nf
    have h_icc_M :
        ∑ k ∈ Finset.Icc 1 (M + 1), ((k : ℝ) : ℂ) ^ (-s) =
          ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) : ℂ) ^ (-s) + ((M + 1 : ℝ) : ℂ) ^ (-s) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 M)]
      push_cast
      rfl
    have h_pow2 :
        (2 : ℂ) ^ (1 - s) * ((M + 1 : ℝ) : ℂ) ^ (-s) = 2 * ((2 * M + 2 : ℝ) : ℂ) ^ (-s) := by
      have h1 : (2 : ℂ) ^ (1 - s) = (2 : ℂ) * (2 : ℂ) ^ (-s) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
      have h2 : (2 : ℂ) ^ (-s) * ((M + 1 : ℝ) : ℂ) ^ (-s) =
          ((2 * (M : ℝ) + 2 : ℝ) : ℂ) ^ (-s) := by
        have hm : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast,
          ← Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm (-s)]
        push_cast
        ring_nf
      rw [h1, mul_assoc, h2]
    rw [h_icc_even, h_icc_M]
    dsimp [eta2Term]
    push_cast at h_pow2 ⊢
    have h_end : (2 * ((M : ℂ) + 1) + 1) ^ (-s) = (2 * (M : ℂ) + 3) ^ (-s) := by
      congr 1; ring
    rw [h_end]
    linear_combination 2 * h_pow2

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ k ∈ Finset.range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_range_succ, ih]

private lemma eta2_eq_etaZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    eta2 s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hsum_z : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) : ℂ) ^ (-s)) := by
    have h0 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℂ) ^ s)) := by
      have hs' := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s) 1).mpr
        (Complex.summable_one_div_nat_cpow.mpr hs)
      simpa [Nat.cast_add, Nat.cast_one] using hs'
    refine h0.congr fun k ↦ ?_
    rw [Complex.cpow_neg, one_div]
    push_cast
    rfl
  have hzeta : riemannZeta s = ∑' k : ℕ, ((k + 1 : ℝ) : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    congr 1 with k
    rw [Complex.cpow_neg, one_div]
    push_cast
    rfl
  have hhas_z : HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) : ℂ) ^ (-s)) (riemannZeta s) := by
    rw [hzeta]
    exact hsum_z.hasSum
  have hsum_e : Summable (fun m : ℕ ↦ eta2Term m s) := summable_eta2Term (by linarith)
  have htend_e : Tendsto (fun M : ℕ ↦ (1 + ∑ m ∈ Finset.range M, eta2Term m s) / 2) atTop
      (𝓝 (eta2 s)) :=
    ((tendsto_const_nhds.add hsum_e.hasSum.tendsto_sum_nat).div_const 2)
  have htwo : Tendsto (fun M : ℕ ↦ 2 * M) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htend_z1 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 (2 * M), ((k : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    simp_rw [sum_Icc_one_eq_sum_range]
    exact (hhas_z.tendsto_sum_nat.comp htwo).congr (fun M ↦ by simp)
  have htend_z2 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    simp_rw [sum_Icc_one_eq_sum_range]
    exact hhas_z.tendsto_sum_nat.congr (fun M ↦ by simp)
  have htend_tail : Tendsto (fun M : ℕ ↦ ((2 * M + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun M : ℕ ↦ ‖((2 * M + 1 : ℝ) : ℂ) ^ (-s)‖) =
        fun M : ℕ ↦ ((2 * (M : ℝ) + 1 : ℝ) ^ (-s.re)) := by
      ext M
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [hnorm]
    have hneg : 0 < s.re := by linarith
    have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)).atTop_add
        tendsto_const_nhds
    exact (tendsto_rpow_neg_atTop hneg).comp hlin
  have htend_rhs :
      Tendsto (fun M : ℕ ↦ (1 + ∑ m ∈ Finset.range M, eta2Term m s) / 2) atTop
        (𝓝 ((1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s)) := by
    have h_eq : (fun M : ℕ ↦ (1 + ∑ m ∈ Finset.range M, eta2Term m s) / 2) =
        fun M : ℕ ↦ (∑ k ∈ Finset.Icc 1 (2 * M), ((k : ℝ) : ℂ) ^ (-s) -
          (2 : ℂ) ^ (1 - s) * ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) : ℂ) ^ (-s)) +
          (((2 * M + 1 : ℝ) : ℂ) ^ (-s)) / 2 := by
      ext M
      rw [eta2Term_finite_sum_eq]
      ring
    rw [h_eq]
    simpa [sub_mul, one_mul, add_zero, zero_div] using
      (htend_z1.sub (tendsto_const_nhds.mul htend_z2)).add (htend_tail.div_const 2)
  exact tendsto_nhds_unique htend_e htend_rhs

/-- Analytic-continuation evaluation of `eta2` at $s = 1/2$ and $s = -1/2$. -/
theorem eta2_eq_etaZeta_of_half :
    eta2 (1 / 2 : ℂ) = (1 - (2 : ℂ) ^ (1 - (1 / 2 : ℂ))) * riemannZeta (1 / 2 : ℂ) ∧
      eta2 (-(1 / 2 : ℂ)) = (1 - (2 : ℂ) ^ (1 - (-(1 / 2 : ℂ)))) * riemannZeta (-(1 / 2 : ℂ)) := by
  let reL : ℂ →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap
  let imL : ℂ →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap
  let V₁ : Set ℂ := reL ⁻¹' Ioi 1
  let V₂ : Set ℂ := reL ⁻¹' Ioi (-1) ∩ imL ⁻¹' Ioi 0
  let V₃ : Set ℂ := reL ⁻¹' Ioo (-1) 1
  let W : Set ℂ := V₁ ∪ V₂ ∪ V₃
  have hV₁_open : IsOpen V₁ := isOpen_lt continuous_const Complex.continuous_re
  have hV₂_open : IsOpen V₂ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hV₃_open : IsOpen V₃ :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hW_open : IsOpen W := (hV₁_open.union hV₂_open).union hV₃_open
  have hV₁_conv : Convex ℝ V₁ := (convex_Ioi 1).linear_preimage reL
  have hV₂_conv : Convex ℝ V₂ :=
    ((convex_Ioi (-1)).linear_preimage reL).inter ((convex_Ioi 0).linear_preimage imL)
  have hV₃_conv : Convex ℝ V₃ := (convex_Ioo (-1) 1).linear_preimage reL
  have hW_conn : IsPreconnected W := by
    have h12 : IsPreconnected (V₁ ∪ V₂) :=
      hV₁_conv.isPreconnected.union' ⟨(2 : ℂ) + I, by simp [V₁, reL],
        by simp [V₂, reL, imL]; norm_num⟩ hV₂_conv.isPreconnected
    exact h12.union' ⟨I, Or.inr (by simp [V₂, reL, imL]),
      by simp [V₃, reL]⟩ hV₃_conv.isPreconnected
  have hW_sub_re : W ⊆ {s : ℂ | -1 < s.re} := by
    rintro s ((hs | hs) | hs)
    · have hre : 1 < s.re := hs
      change -1 < s.re
      linarith
    · exact hs.1
    · exact hs.1
  have hW_ne1 : W ⊆ ({1} : Set ℂ)ᶜ := by
    intro s hs h1
    rw [Set.mem_singleton_iff] at h1
    subst h1
    rcases hs with (hs | hs) | hs
    · simp [V₁, reL] at hs
    · simp [V₂, reL, imL] at hs
    · simp [V₃, reL] at hs
  have h_an1 : AnalyticOnNhd ℂ eta2 W := analyticOnNhd_eta2.mono hW_sub_re
  have h_an2 : AnalyticOnNhd ℂ (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) W := by
    have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) W := by
      have hpow : Differentiable ℂ (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (1 - s)) :=
        (differentiable_const 1).sub ((differentiable_const 1).sub differentiable_id |>.const_cpow
          (Or.inl (by norm_num)))
      exact hpow.differentiableOn.mul (differentiableOn_riemannZeta.mono hW_ne1)
    exact hdiff.analyticOnNhd hW_open
  have h2_mem : (2 : ℂ) ∈ W := Or.inl (Or.inl (by simp [V₁, reL]))
  have h_ev : (eta2 =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) := by
    filter_upwards [hV₁_open.mem_nhds (by simp [V₁, reL] : (2 : ℂ) ∈ V₁)] with s hs
    exact eta2_eq_etaZeta_of_one_lt_re hs
  have h_eq : EqOn eta2 (fun s : ℂ ↦ (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) W :=
    h_an1.eqOn_of_preconnected_of_eventuallyEq h_an2 hW_conn h2_mem h_ev
  have h12_mem : (1 / 2 : ℂ) ∈ W := Or.inr (by simp [V₃, reL]; norm_num)
  have hm12_mem : (-(1 / 2 : ℂ)) ∈ W := Or.inr (by simp [V₃, reL]; norm_num)
  exact ⟨h_eq h12_mem, h_eq hm12_mem⟩

/-! ### Bernoulli Kernels and One-Step Euler–Maclaurin Integration by Parts -/

private noncomputable def q1 (t : ℝ) : ℝ := t - 1 / 2
private noncomputable def q2 (t : ℝ) : ℝ := t ^ 2 / 2 - t / 2 + 1 / 12

/-- Scaled degree-$3$ Bernoulli polynomial $\frac{B_3(t)}{3!} = \frac{t^3}{6} - \frac{t^2}{4} +
\frac{t}{12}$ appearing in the $3$-step Euler–Maclaurin remainder. -/
noncomputable def bernoulliKernel3 (t : ℝ) : ℝ :=
  t ^ 3 / 6 - t ^ 2 / 4 + t / 12

private noncomputable def q4 (t : ℝ) : ℝ := t ^ 4 / 24 - t ^ 3 / 12 + t ^ 2 / 24 - 1 / 720

/-- Scaled degree-$5$ Bernoulli polynomial $\frac{B_5(t)}{5!} = \frac{t^5}{120} - \frac{t^4}{48} +
\frac{t^3}{72} - \frac{t}{720}$ appearing in the $5$-step Euler–Maclaurin remainder. -/
noncomputable def bernoulliKernel5 (t : ℝ) : ℝ :=
  t ^ 5 / 120 - t ^ 4 / 48 + t ^ 3 / 72 - t / 720

private lemma hasDerivAt_q1 (t : ℝ) : HasDerivAt q1 1 t := by
  change HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 t
  exact (hasDerivAt_id t).sub_const (1 / 2 : ℝ)

private lemma hasDerivAt_q2 (t : ℝ) : HasDerivAt q2 (q1 t) t := by
  have h := (((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).div_const 2)).add_const
    (1 / 12 : ℝ)
  refine h.congr_deriv ?_
  dsimp [q1]
  ring

private lemma hasDerivAt_bernoulliKernel3 (t : ℝ) : HasDerivAt bernoulliKernel3 (q2 t) t := by
  have h := (((hasDerivAt_pow 3 t).div_const 6).sub ((hasDerivAt_pow 2 t).div_const 4)).add
    ((hasDerivAt_id t).div_const 12)
  refine h.congr_deriv ?_
  dsimp [q2]
  ring

private lemma hasDerivAt_q4 (t : ℝ) : HasDerivAt q4 (bernoulliKernel3 t) t := by
  have h := ((((hasDerivAt_pow 4 t).div_const 24).sub ((hasDerivAt_pow 3 t).div_const 12)).add
    ((hasDerivAt_pow 2 t).div_const 24)).sub_const (1 / 720 : ℝ)
  refine h.congr_deriv ?_
  dsimp [bernoulliKernel3]
  ring

private lemma hasDerivAt_bernoulliKernel5 (t : ℝ) : HasDerivAt bernoulliKernel5 (q4 t) t := by
  have h := ((((hasDerivAt_pow 5 t).div_const 120).sub ((hasDerivAt_pow 4 t).div_const 48)).add
    ((hasDerivAt_pow 3 t).div_const 72)).sub ((hasDerivAt_id t).div_const 720)
  refine h.congr_deriv ?_
  dsimp [q4]
  ring

/-- Uniform bound `|bernoulliKernel3 t| ≤ 1 / 2` on `[0, 1]`. -/
theorem abs_bernoulliKernel3_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |bernoulliKernel3 t| ≤ 1 / 2 := by
  have h0 : 0 ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith
  dsimp [bernoulliKernel3]
  rw [abs_le]
  constructor <;> nlinarith

/-- Uniform bound `|bernoulliKernel5 t| ≤ 1 / 12` on `[0, 1]`. -/
theorem abs_bernoulliKernel5_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |bernoulliKernel5 t| ≤ 1 / 12 := by
  have h0 : 0 ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 := by nlinarith
  have ht4 : t ^ 4 ≤ 1 := by nlinarith
  have ht5 : t ^ 5 ≤ 1 := by nlinarith
  dsimp [bernoulliKernel5]
  rw [abs_le]
  constructor <;> nlinarith

private lemma continuousOn_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) :
    ContinuousOn f (Icc (0 : ℝ) 1) :=
  fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt

/-- Three-step unit-interval Euler–Maclaurin formula on `[0, 1]`. -/
theorem em_unit_step_three {ϕ₀ ϕ₁ ϕ₂ ϕ₃ : ℝ → ℝ}
    (h01 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₀ (ϕ₁ t) t)
    (h12 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₁ (ϕ₂ t) t)
    (h23 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₂ (ϕ₃ t) t)
    (hc3 : ContinuousOn ϕ₃ (Icc (0 : ℝ) 1)) :
    (ϕ₀ 0 + ϕ₀ 1) / 2 - ∫ t in (0 : ℝ)..1, ϕ₀ t =
      (ϕ₁ 1 - ϕ₁ 0) / 12 + ∫ t in (0 : ℝ)..1, bernoulliKernel3 t * ϕ₃ t := by
  have hc0 : ContinuousOn ϕ₀ (Icc (0 : ℝ) 1) := continuousOn_of_hasDerivAt h01
  have hc1 : ContinuousOn ϕ₁ (Icc (0 : ℝ) 1) := continuousOn_of_hasDerivAt h12
  have hc2 : ContinuousOn ϕ₂ (Icc (0 : ℝ) 1) := continuousOn_of_hasDerivAt h23
  have hi1 : IntervalIntegrable ϕ₁ volume 0 1 := hc1.intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable ϕ₂ volume 0 1 := hc2.intervalIntegrable_of_Icc zero_le_one
  have hi3 : IntervalIntegrable ϕ₃ volume 0 1 := hc3.intervalIntegrable_of_Icc zero_le_one
  have hq1_c : ContinuousOn q1 (uIcc 0 1) :=
    (continuous_id.sub continuous_const).continuousOn
  have hq2_c : ContinuousOn q2 (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_hasDerivAt fun t _ ↦ hasDerivAt_q2 t
  have hq3_c : ContinuousOn bernoulliKernel3 (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_hasDerivAt fun t _ ↦ hasDerivAt_bernoulliKernel3 t
  have hq1_i : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
  have hq1_int : IntervalIntegrable q1 volume 0 1 := hq1_c.intervalIntegrable
  have hq2_int : IntervalIntegrable q2 volume 0 1 := hq2_c.intervalIntegrable
  have hstep1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := q1) (u' := fun _ ↦ (1 : ℝ)) (v := ϕ₀) (v' := ϕ₁)
    hq1_c (by rwa [Set.uIcc_of_le zero_le_one])
    (fun t _ ↦ hasDerivAt_q1 t)
    (fun t ht ↦ h01 t (Ioo_subset_Icc_self (by simpa using ht)))
    hq1_i hi1
  have hstep2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := q2) (u' := q1) (v := ϕ₁) (v' := ϕ₂)
    hq2_c (by rwa [Set.uIcc_of_le zero_le_one])
    (fun t _ ↦ hasDerivAt_q2 t)
    (fun t ht ↦ h12 t (Ioo_subset_Icc_self (by simpa using ht)))
    hq1_int hi2
  have hstep3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := bernoulliKernel3) (u' := q2) (v := ϕ₂) (v' := ϕ₃)
    hq3_c (by rwa [Set.uIcc_of_le zero_le_one])
    (fun t _ ↦ hasDerivAt_bernoulliKernel3 t)
    (fun t ht ↦ h23 t (Ioo_subset_Icc_self (by simpa using ht)))
    hq2_int hi3
  have hq1_0 : q1 0 = -(1 / 2 : ℝ) := by norm_num [q1]
  have hq1_1 : q1 1 = (1 / 2 : ℝ) := by norm_num [q1]
  have hq2_0 : q2 0 = (1 / 12 : ℝ) := by norm_num [q2]
  have hq2_1 : q2 1 = (1 / 12 : ℝ) := by norm_num [q2]
  have hq3_0 : bernoulliKernel3 0 = 0 := by norm_num [bernoulliKernel3]
  have hq3_1 : bernoulliKernel3 1 = 0 := by norm_num [bernoulliKernel3]
  simp only [one_mul, hq1_0, hq1_1, hq2_0, hq2_1, hq3_0, hq3_1, zero_mul, sub_zero]
    at hstep1 hstep2 hstep3
  linarith

/-- Five-step unit-interval Euler–Maclaurin formula on `[0, 1]`. -/
theorem em_unit_step_five {ϕ₀ ϕ₁ ϕ₂ ϕ₃ ϕ₄ ϕ₅ : ℝ → ℝ}
    (h01 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₀ (ϕ₁ t) t)
    (h12 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₁ (ϕ₂ t) t)
    (h23 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₂ (ϕ₃ t) t)
    (h34 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₃ (ϕ₄ t) t)
    (h45 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ϕ₄ (ϕ₅ t) t)
    (hc5 : ContinuousOn ϕ₅ (Icc (0 : ℝ) 1)) :
    (ϕ₀ 0 + ϕ₀ 1) / 2 - ∫ t in (0 : ℝ)..1, ϕ₀ t =
      (ϕ₁ 1 - ϕ₁ 0) / 12 - (ϕ₃ 1 - ϕ₃ 0) / 720 +
        ∫ t in (0 : ℝ)..1, bernoulliKernel5 t * ϕ₅ t := by
  have hc3 : ContinuousOn ϕ₃ (Icc (0 : ℝ) 1) := continuousOn_of_hasDerivAt h34
  have hc4 : ContinuousOn ϕ₄ (Icc (0 : ℝ) 1) := continuousOn_of_hasDerivAt h45
  have hthree := em_unit_step_three h01 h12 h23 hc3
  have hi4 : IntervalIntegrable ϕ₄ volume 0 1 := hc4.intervalIntegrable_of_Icc zero_le_one
  have hi5 : IntervalIntegrable ϕ₅ volume 0 1 := hc5.intervalIntegrable_of_Icc zero_le_one
  have hq3_c : ContinuousOn bernoulliKernel3 (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_hasDerivAt fun t _ ↦ hasDerivAt_bernoulliKernel3 t
  have hq4_c : ContinuousOn q4 (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_hasDerivAt fun t _ ↦ hasDerivAt_q4 t
  have hq5_c : ContinuousOn bernoulliKernel5 (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_of_hasDerivAt fun t _ ↦ hasDerivAt_bernoulliKernel5 t
  have hstep4 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := q4) (u' := bernoulliKernel3) (v := ϕ₃) (v' := ϕ₄)
    hq4_c (by rwa [Set.uIcc_of_le zero_le_one])
    (fun t _ ↦ hasDerivAt_q4 t)
    (fun t ht ↦ h34 t (Ioo_subset_Icc_self (by simpa using ht)))
    hq3_c.intervalIntegrable hi4
  have hstep5 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := bernoulliKernel5) (u' := q4) (v := ϕ₄) (v' := ϕ₅)
    hq5_c (by rwa [Set.uIcc_of_le zero_le_one])
    (fun t _ ↦ hasDerivAt_bernoulliKernel5 t)
    (fun t ht ↦ h45 t (Ioo_subset_Icc_self (by simpa using ht)))
    hq4_c.intervalIntegrable hi5
  have hq4_0 : q4 0 = -(1 / 720 : ℝ) := by norm_num [q4]
  have hq4_1 : q4 1 = -(1 / 720 : ℝ) := by norm_num [q4]
  have hq5_0 : bernoulliKernel5 0 = 0 := by norm_num [bernoulliKernel5]
  have hq5_1 : bernoulliKernel5 1 = 0 := by norm_num [bernoulliKernel5]
  simp only [hq4_0, hq4_1, hq5_0, hq5_1, zero_mul, sub_zero] at hstep4 hstep5
  linarith

/-! ### Shifted Real-Power Derivatives and $p$-Series Tail Bounds -/

/-- Shifted real-power profile $t \mapsto c (k + t)^p$ on $[0, 1]$. -/
noncomputable def rpowDerivFun (c p : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  c * ((k : ℝ) + t) ^ p

/-- Definitional unfolding of `rpowDerivFun`. -/
lemma rpowDerivFun_def (c p : ℝ) (k : ℕ) :
    rpowDerivFun c p k = fun t : ℝ ↦ c * ((k : ℝ) + t) ^ p := (rfl)

/-- Pointwise evaluation of `rpowDerivFun`. -/
@[simp]
theorem rpowDerivFun_apply (c p : ℝ) (k : ℕ) (t : ℝ) :
    rpowDerivFun c p k t = c * ((k : ℝ) + t) ^ p := (rfl)

/-- Derivative of `rpowDerivFun c p k` on `[0, 1]` for `1 ≤ k`. -/
theorem hasDerivAt_rpowDerivFun (c p : ℝ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (rpowDerivFun c p k) (rpowDerivFun (c * p) (p - 1) k t) t := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hpos : (k : ℝ) + t ≠ 0 := by linarith [ht.1]
  have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos)).comp t
    ((hasDerivAt_id t).const_add (k : ℝ))
  have hd' := hd.const_mul c
  refine hd'.congr_deriv ?_
  dsimp [rpowDerivFun]
  ring

/-- Continuity of `rpowDerivFun c p k` on `[0, 1]` for `1 ≤ k`. -/
theorem continuousOn_rpowDerivFun (c p : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (rpowDerivFun c p k) (Icc (0 : ℝ) 1) := by
  intro t ht
  exact (hasDerivAt_rpowDerivFun c p hk ht).continuousAt.continuousWithinAt

private lemma rpow_tail_partial_le {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((n + m : ℕ) : ℝ) ^ (-q) ≤
      (1 + 1 / (q - 1)) * (n : ℝ) ^ (1 - q) := by
  cases M with
  | zero =>
    simp only [Finset.range_zero, sum_empty]
    positivity
  | succ M' =>
    have h_step : ∀ k : ℕ, 2 ≤ k →
        (k : ℝ) ^ (-q) ≤ (((k : ℝ) - 1) ^ (1 - q) - (k : ℝ) ^ (1 - q)) / (q - 1) := by
      intro k hk
      have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - q))
        (fun x : ℝ ↦ (1 - q) * x ^ (-q)) (by linarith : (k : ℝ) - 1 < k)
        (fun x hx ↦
          by
            have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hk1 hx.1)
            exact (Real.hasDerivAt_rpow_const (p := 1 - q)
              (Or.inl hx0)).continuousAt.continuousWithinAt)
        (fun x hx ↦ by
          have hx0 : x ≠ 0 := ne_of_gt (lt_trans hk1 hx.1)
          simpa [show (1 - q) - 1 = -q by ring] using
            Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hx0))
      rcases hmvt with ⟨c, hc, hslope⟩
      have hden : (k : ℝ) - ((k : ℝ) - 1) = 1 := by ring
      rw [hden, div_one] at hslope
      have hc_pos : 0 < c := lt_trans hk1 hc.1
      have hmono : (k : ℝ) ^ (-q) ≤ c ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
      have hq1 : 0 < q - 1 := by linarith
      have hslope' : c ^ (-q) = (((k : ℝ) - 1) ^ (1 - q) - (k : ℝ) ^ (1 - q)) / (q - 1) := by
        rw [eq_div_iff hq1.ne']
        linarith
      linarith
    have h_sum_tail :
        ∀ K : ℕ, ∑ m ∈ Finset.Icc 1 K, ((n + m : ℕ) : ℝ) ^ (-q) ≤
          ((n : ℝ) ^ (1 - q) - ((n + K : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 K)]
        have hstep := h_step (n + (K + 1)) (by omega)
        have hcast : ((n + (K + 1) : ℕ) : ℝ) - 1 = ((n + K : ℕ) : ℝ) := by push_cast; ring
        rw [hcast] at hstep
        calc
          ∑ k ∈ Finset.Icc 1 K, ((n + k : ℕ) : ℝ) ^ (-q) + ((n + (K + 1) : ℕ) : ℝ) ^ (-q)
              ≤ ((n : ℝ) ^ (1 - q) - ((n + K : ℕ) : ℝ) ^ (1 - q)) / (q - 1) +
                  (((n + K : ℕ) : ℝ) ^ (1 - q) - ((n + (K + 1) : ℕ) : ℝ) ^ (1 - q)) / (q - 1) :=
                add_le_add ih hstep
          _ = ((n : ℝ) ^ (1 - q) - ((n + (K + 1) : ℕ) : ℝ) ^ (1 - q)) / (q - 1) := by ring
    rw [Finset.sum_range_succ']
    have h0 : ((n + 0 : ℕ) : ℝ) ^ (-q) ≤ (n : ℝ) ^ (1 - q) := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -q ≤ 1 - q)
    have htail_Icc :
        ∑ m ∈ Finset.range M', ((n + (m + 1) : ℕ) : ℝ) ^ (-q) =
          ∑ m ∈ Finset.Icc 1 M', ((n + m : ℕ) : ℝ) ^ (-q) := by
      rw [sum_Icc_one_eq_sum_range]
    have hbound := h_sum_tail M'
    have h_pos_rem : 0 ≤ ((n + M' : ℕ) : ℝ) ^ (1 - q) := by positivity
    have hq1 : 0 < q - 1 := by linarith
    have hbound' : ((n : ℝ) ^ (1 - q) - ((n + M' : ℕ) : ℝ) ^ (1 - q)) / (q - 1) ≤
        (n : ℝ) ^ (1 - q) / (q - 1) :=
      div_le_div_of_nonneg_right (by linarith) hq1.le
    rw [htail_Icc]
    calc
      ∑ m ∈ Finset.Icc 1 M', ((n + m : ℕ) : ℝ) ^ (-q) + ((n + 0 : ℕ) : ℝ) ^ (-q)
          ≤ (n : ℝ) ^ (1 - q) / (q - 1) + (n : ℝ) ^ (1 - q) := by linarith
      _ = (1 + 1 / (q - 1)) * (n : ℝ) ^ (1 - q) := by ring

/-- Summability of any sequence dominated by $C k^{-q}$ with $q > 1$. -/
theorem summable_tail_of_le {g : ℕ → ℝ} {C q : ℝ} (hq : 1 < q)
    (hg : ∀ k : ℕ, 1 ≤ k → |g k| ≤ C * (k : ℝ) ^ (-q)) :
    Summable g := by
  have hp : Summable (fun k : ℕ ↦ C * (((k + 1 : ℕ) : ℝ) ^ q)⁻¹) := by
    have h0 := (Real.summable_nat_rpow_inv.mpr hq).mul_left C
    exact (summable_nat_add_iff (f := fun k : ℕ ↦ C * ((k : ℝ) ^ q)⁻¹) 1).mpr h0
  rw [← summable_nat_add_iff 1]
  refine hp.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, ← Real.rpow_neg (Nat.cast_nonneg (k + 1))]
  exact hg (k + 1) (Nat.le_add_left 1 k)

/-- $O(n^{1 - q})$ bound on the tail $\sum_{m=0}^\infty g(n + m)$ when $|g(k)| \le C k^{-q}$
($q > 1$). -/
theorem isBigO_tail_of_le {g : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq : 1 < q)
    (hg : ∀ k : ℕ, 1 ≤ k → |g k| ≤ C * (k : ℝ) ^ (-q)) :
    (fun n : ℕ ↦ ∑' m : ℕ, g (n + m)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 - q) := by
  have hsum_g : Summable g := summable_tail_of_le hq hg
  refine IsBigO.of_bound (C * (1 + 1 / (q - 1))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsum_shift : Summable (fun m : ℕ ↦ ‖g (n + m)‖) := by
    have := ((summable_nat_add_iff (f := fun k ↦ ‖g k‖) n).mpr hsum_g.norm)
    simpa [add_comm] using this
  have htsum_le : ‖∑' m : ℕ, g (n + m)‖ ≤ ∑' m : ℕ, ‖g (n + m)‖ :=
    norm_tsum_le_tsum_norm hsum_shift
  have hpartial : ∀ M : ℕ, ∑ m ∈ Finset.range M, ‖g (n + m)‖ ≤
      C * (1 + 1 / (q - 1)) * (n : ℝ) ^ (1 - q) := by
    intro M
    calc
      ∑ m ∈ Finset.range M, ‖g (n + m)‖
          ≤ ∑ m ∈ Finset.range M, C * ((n + m : ℕ) : ℝ) ^ (-q) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact hg (n + m) (by omega)
      _ = C * ∑ m ∈ Finset.range M, ((n + m : ℕ) : ℝ) ^ (-q) := by rw [← Finset.mul_sum]
      _ ≤ C * ((1 + 1 / (q - 1)) * (n : ℝ) ^ (1 - q)) :=
            mul_le_mul_of_nonneg_left (rpow_tail_partial_le hq hn M) hC
      _ = C * (1 + 1 / (q - 1)) * (n : ℝ) ^ (1 - q) := by ring
  have htsum_bound : ∑' m : ℕ, ‖g (n + m)‖ ≤ C * (1 + 1 / (q - 1)) * (n : ℝ) ^ (1 - q) :=
    hsum_shift.tsum_le_of_sum_range_le hpartial
  have hrhs : 0 ≤ (n : ℝ) ^ (1 - q) := by positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg hrhs] using htsum_le.trans htsum_bound

/-- Splitting $\sum_{k=1}^{n - 1} g(k) = \sum_{m=0}^\infty g(m + 1) - \sum_{m=0}^\infty g(n + m)$
for summable $g$ and $n \ge 1$. -/
theorem tsum_shift_eq_sub {g : ℕ → ℝ} (hg : Summable g) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), g k = (∑' m : ℕ, g (m + 1)) - ∑' m : ℕ, g (n + m) := by
  have h1 : Summable (fun m : ℕ ↦ g (m + 1)) := (summable_nat_add_iff (f := g) 1).mpr hg
  have hsplit := h1.sum_add_tsum_nat_add (n - 1)
  have h_icc : ∑ m ∈ Finset.range (n - 1), g (m + 1) = ∑ k ∈ Finset.Icc 1 (n - 1), g k :=
    (sum_Icc_one_eq_sum_range g (n - 1)).symm
  have h_shift : (fun m : ℕ ↦ g (m + (n - 1) + 1)) = fun m : ℕ ↦ g (n + m) := by
    ext m
    congr 1
    omega
  rw [h_icc, h_shift] at hsplit
  linarith

/-- Adding $c n^{-p}$ to an $O(n^{-q})$ error ($p \le q$) remains $O(n^{-p})$. -/
theorem isBigO_add_const_mul_of_le {r : ℕ → ℝ} {c p q : ℝ} (hpq : p ≤ q)
    (hr : r =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-q)) :
    (fun n : ℕ ↦ c * (n : ℝ) ^ (-p) + r n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p) := by
  have h1 : (fun n : ℕ ↦ c * (n : ℝ) ^ (-p)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p) :=
    (isBigO_refl _ _).const_mul_left c
  have h2 : r =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p) := by
    rcases hr.bound with ⟨C, hC⟩
    refine IsBigO.of_bound (max C 0) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with n hCn hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hle : (n : ℝ) ^ (-q) ≤ (n : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hnorm : ‖(n : ℝ) ^ (-q)‖ ≤ ‖(n : ℝ) ^ (-p)‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-q)),
        abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (-p))] using hle
    exact hCn.trans (mul_le_mul (le_max_left C 0) hnorm (norm_nonneg _) (le_max_right C 0))
  exact h1.add h2

/-- A nonzero leading term $c n^{-p}$ ($c \ne 0$) plus an $O(n^{-q})$ remainder ($p < q$) is not
$o(n^{-p})$. -/
theorem not_isLittleO_add_const_mul_of_lt {r : ℕ → ℝ} {c p q : ℝ} (hc : c ≠ 0)
    (hpq : p < q) (hr : r =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-q)) :
    ¬ ((fun n : ℕ ↦ c * (n : ℝ) ^ (-p) + r n) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p)) := by
  have hr_o : r =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p) := by
    rw [isLittleO_iff]
    intro ε hε
    rcases hr.bound with ⟨C, hC⟩
    have hlim : Tendsto (fun n : ℕ ↦ max C 1 * (n : ℝ) ^ (p - q)) atTop (𝓝 0) := by
      have hpos : 0 < q - p := by linarith
      have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(q - p))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
      have h_eq : (fun n : ℕ ↦ max C 1 * (n : ℝ) ^ (p - q)) =
          fun n : ℕ ↦ max C 1 * (n : ℝ) ^ (-(q - p)) := by
        ext n; ring_nf
      rw [h_eq]
      simpa using (tendsto_const_nhds (x := max C 1)).mul ht
    have hev : ∀ᶠ n : ℕ in atTop, max C 1 * (n : ℝ) ^ (p - q) < ε :=
      hlim.eventually (gt_mem_nhds hε)
    filter_upwards [hC, hev, eventually_ge_atTop 1] with n hCn hεn hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsplit : (n : ℝ) ^ (-q) = (n : ℝ) ^ (p - q) * (n : ℝ) ^ (-p) := by
      rw [← Real.rpow_add hn_pos]
      ring_nf
    calc
      ‖r n‖ ≤ C * ‖(n : ℝ) ^ (-q)‖ := hCn
      _ ≤ max C 1 * ((n : ℝ) ^ (p - q) * (n : ℝ) ^ (-p)) := by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsplit]
            exact mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
      _ = (max C 1 * (n : ℝ) ^ (p - q)) * ‖(n : ℝ) ^ (-p)‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
      _ ≤ ε * ‖(n : ℝ) ^ (-p)‖ :=
            mul_le_mul_of_nonneg_right hεn.le (norm_nonneg _)
  intro hsum
  have hmain : (fun n : ℕ ↦ c * (n : ℝ) ^ (-p)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p) := by
    simpa using hsum.sub hr_o
  rw [isLittleO_iff] at hmain
  have hc_pos : 0 < ‖c‖ / 2 := half_pos (norm_pos_iff.mpr hc)
  have hev := (hmain hc_pos).and (eventually_ge_atTop 1)
  obtain ⟨n, hbound, hn⟩ := hev.exists
  have hnpos : (0 : ℝ) < ‖(n : ℝ) ^ (-p)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  rw [norm_mul, mul_le_mul_iff_left₀ hnpos] at hbound
  linarith

end Papers.arxiv_2205_15017
