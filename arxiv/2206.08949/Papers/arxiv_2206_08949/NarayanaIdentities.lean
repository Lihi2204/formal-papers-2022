module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Tien Dung, "Some identities for the
   Narayana polynomial and its derivatives", arXiv:2206.08949 (v1),
   https://arxiv.org/abs/2206.08949v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_08949.SemicircularExpectation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Order.Interval.Set.Infinite

/-!
# Three-Term Recurrence and Derivative Identities for Narayana Polynomials

Formalizes the auxiliary semicircular expectation identities and the main theorem (three-term
recurrence, first-order differential identity, and second-order differential identity for
Narayana polynomials) from Section 1 and Section 2 of Nguyen Tien Dung's preprint
(arXiv:2206.08949v1).

## Main declarations

* `Papers.arxiv_2206_08949.narayanaPoly_sub_one_add_mul_eq_expectation`,
  `Papers.arxiv_2206_08949.z_mul_expectation_sq_eq`,
  `Papers.arxiv_2206_08949.hasDerivAt_narayanaPoly_eval_integral`,
  `Papers.arxiv_2206_08949.derivative_narayanaPoly_eval_eq_integral`,
  `Papers.arxiv_2206_08949.derivative_narayanaPoly_sub_eq_expectation`: auxiliary semicircular
  expectation identities and first-order differentiation under the semicircular integral.
* `Papers.arxiv_2206_08949.narayanaPoly_three_term_recurrence`,
  `Papers.arxiv_2206_08949.narayanaPoly_eval_three_term_recurrence`,
  `Papers.arxiv_2206_08949.narayanaPoly_aeval_complex_three_term_recurrence`: three-term
  recurrence for Narayana polynomials in `Polynomial ℝ` and over `ℝ` and `ℂ`.
* `Papers.arxiv_2206_08949.two_mul_X_mul_derivative_narayanaPoly`,
  `Papers.arxiv_2206_08949.derivative_narayanaPoly_eval_eq`,
  `Papers.arxiv_2206_08949.deriv_narayanaPoly_eq`,
  `Papers.arxiv_2206_08949.deriv_complex_narayanaPoly_eq`: first-order derivative identity for
  Narayana polynomials in `Polynomial ℝ` and over `ℝ` and `ℂ`.
* `Papers.arxiv_2206_08949.second_derivative_narayanaPoly_eval_integral`,
  `Papers.arxiv_2206_08949.X_sq_mul_second_derivative_narayanaPoly`,
  `Papers.arxiv_2206_08949.second_derivative_narayanaPoly_eval_eq`,
  `Papers.arxiv_2206_08949.iteratedDeriv_two_narayanaPoly_eq`,
  `Papers.arxiv_2206_08949.iteratedDeriv_two_complex_narayanaPoly_eq`: second-order derivative
  identity for Narayana polynomials via second differentiation under the semicircular integral.

## Source correspondence

* `main.tex` (`arXiv:2206.08949v1`, Section 1 & Section 2):
  - Eq.: `narayanaPoly_sub_one_add_mul_eq_expectation`.
  - Eq.: `z_mul_expectation_sq_eq`.
  - Parametric differentiation & Eq.: `hasDerivAt_narayanaPoly_eval_integral`,
    `derivative_narayanaPoly_eval_eq_integral`, `derivative_narayanaPoly_sub_eq_expectation`.
  - Theorem 1, Eq.: `narayanaPoly_three_term_recurrence`,
    `narayanaPoly_eval_three_term_recurrence`,
    `narayanaPoly_aeval_complex_three_term_recurrence`.
  - Theorem 1, Eq.: `two_mul_X_mul_derivative_narayanaPoly`,
    `derivative_narayanaPoly_eval_eq`, `deriv_narayanaPoly_eq`, `deriv_complex_narayanaPoly_eq`.
  - Theorem 1, Eq.:
    `second_derivative_narayanaPoly_eval_integral`, `X_sq_mul_second_derivative_narayanaPoly`,
    `second_derivative_narayanaPoly_eval_eq`, `iteratedDeriv_two_narayanaPoly_eq`,
    `iteratedDeriv_two_complex_narayanaPoly_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_08949

open MeasureTheory ProbabilityTheory Real
open scoped Interval

section Helpers

private lemma integrable_semicircleMeasure_of_continuous (f : ℝ → ℝ) (hf : Continuous f) :
    MeasureTheory.Integrable f TauCeti.Probability.semicircleMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_semicircleMeasure] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

private lemma integrable_comp_semicircle_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    (f : ℝ → ℝ) (hf : Continuous f) :
    MeasureTheory.Integrable (fun ω ↦ f (X ω)) P :=
  hX.integrable_fun_comp (integrable_semicircleMeasure_of_continuous f hf)

private lemma abs_sqrt_one_sub_sq_le_one (x : ℝ) : |√(1 - x ^ 2)| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases le_or_gt (1 - x ^ 2) 0 with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx]
    norm_num
  · calc
      √(1 - x ^ 2) ≤ √1 := Real.sqrt_le_sqrt (by linarith [sq_nonneg x])
      _ = 1 := Real.sqrt_one

private lemma hasDerivAt_linear_sqrt (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ 1 + u + 2 * √u * x) (1 + x / √t) t := by
  have hsqrt : HasDerivAt (fun u : ℝ ↦ 2 * √u * x) (2 * (1 / (2 * √t)) * x) t := by
    simpa [mul_assoc] using ((Real.hasDerivAt_sqrt ht.ne').const_mul 2).mul_const x
  have hlin : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  convert hlin.add hsqrt using 1
  have hsne : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp

private lemma eq_of_Ioi_eval_eq (p q : Polynomial ℝ)
    (h : ∀ z : ℝ, 0 < z → p.eval z = q.eval z) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q ((Set.Ioi_infinite (0 : ℝ)).mono fun z hz ↦ ?_)
  rw [Set.mem_Ioi] at hz
  rw [Set.mem_ofPred_eq]
  exact h z hz

private lemma abs_one_add_two_mul_sqrt_le {z t x : ℝ} (hz : 0 < z)
    (ht : t ∈ Metric.ball z (z / 2)) (hx : |x| ≤ 1) :
    |1 + t + 2 * √t * x| ≤ 1 + 3 * z / 2 + 2 * √(3 * z / 2) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hthi : t ≤ 3 * z / 2 := by linarith [ht.2]
  have hsthi : √t ≤ √(3 * z / 2) := Real.sqrt_le_sqrt hthi
  calc
    |1 + t + 2 * √t * x|
      ≤ |1 + t| + |2 * √t * x| := abs_add_le _ _
    _ = (1 + t) + 2 * √t * |x| := by
        rw [abs_of_nonneg (by linarith), abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg t)]
    _ ≤ (1 + 3 * z / 2) + 2 * √(3 * z / 2) * 1 := by gcongr
    _ = 1 + 3 * z / 2 + 2 * √(3 * z / 2) := by ring

private lemma abs_one_add_div_sqrt_le {z t x : ℝ} (hz : 0 < z)
    (ht : t ∈ Metric.ball z (z / 2)) (hx : |x| ≤ 1) :
    |1 + x / √t| ≤ 1 + 1 / √(z / 2) := by
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
  have hspos : 0 < √(z / 2) := Real.sqrt_pos.mpr (by linarith)
  have hstlo : √(z / 2) ≤ √t := Real.sqrt_le_sqrt (by linarith [ht.1])
  calc
    |1 + x / √t|
      ≤ |1| + |x / √t| := abs_add_le _ _
    _ = 1 + |x| / √t := by
        rw [abs_one, abs_div, abs_of_nonneg (Real.sqrt_nonneg t)]
    _ ≤ 1 + 1 / √(z / 2) := by gcongr

end Helpers

section AuxiliaryIdentities

/-- Semicircular first-moment difference identity
`\mathcal{N}_r(z) - (1 + z)\mathcal{N}_{r-1}(z)` in terms of
`\mathbb{E}[(1 + z + 2\sqrt{z} X)^{r-2} X]` for `2 ≤ r` and `0 ≤ z`. -/
theorem narayanaPoly_sub_one_add_mul_eq_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {r : ℕ} (hr : 2 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    (narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z =
      2 * √z * ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 2) * X ω ∂P := by
  rw [narayanaPoly_eval_eq_expectation hX (by omega : 1 ≤ r) hz,
    narayanaPoly_eval_eq_expectation hX (by omega : 1 ≤ r - 1) hz,
    show r - 1 - 1 = r - 2 by omega]
  have hpow : (fun ω ↦ (1 + z + 2 * √z * X ω) ^ (r - 1)) =
      fun ω ↦ (1 + z) * (1 + z + 2 * √z * X ω) ^ (r - 2) +
        2 * √z * ((1 + z + 2 * √z * X ω) ^ (r - 2) * X ω) := by
    ext ω
    rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]
    ring
  have hi1 : MeasureTheory.Integrable
      (fun ω ↦ (1 + z) * (1 + z + 2 * √z * X ω) ^ (r - 2)) P :=
    integrable_comp_semicircle_of_continuous hX
      (fun x ↦ (1 + z) * (1 + z + 2 * √z * x) ^ (r - 2)) (by fun_prop)
  have hi2 : MeasureTheory.Integrable
      (fun ω ↦ 2 * √z * ((1 + z + 2 * √z * X ω) ^ (r - 2) * X ω)) P :=
    integrable_comp_semicircle_of_continuous hX
      (fun x ↦ 2 * √z * ((1 + z + 2 * √z * x) ^ (r - 2) * x)) (by fun_prop)
  rw [hpow, MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  ring

/-- Semicircular second-moment identity expressing
`z \mathbb{E}[(1 + z + 2\sqrt{z} X)^{r-3} X^2]` in terms of Narayana polynomials for `3 ≤ r` and
`0 ≤ z`. -/
theorem z_mul_expectation_sq_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : 0 ≤ z) :
    z * ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 3) * X ω ^ 2 ∂P =
      -(3 / (4 * ((r : ℝ) - 2))) *
          ((narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z) +
        z * (narayanaPoly (r - 2)).eval z := by
  let h : ℝ → ℝ := fun x ↦ (1 + z + 2 * √z * x) ^ (r - 2)
  let h' : ℝ → ℝ := fun x ↦ ((r : ℝ) - 2) * (2 * √z) * (1 + z + 2 * √z * x) ^ (r - 3)
  have hh : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + z + 2 * √z * t) (2 * √z) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * √z)).const_add (1 + z)
    have hp : HasDerivAt (fun t : ℝ ↦ (1 + z + 2 * √z * t) ^ (r - 2))
        (((r - 2 : ℕ) : ℝ) * (1 + z + 2 * √z * x) ^ (r - 3) * (2 * √z)) x := by
      have hp0 := hlin.pow ((r - 3) + 1)
      rw [show (r - 3) + 1 = r - 2 by omega] at hp0
      exact hp0
    convert hp using 1
    simp only [h']
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hcast]
    ring
  have hibp := expectation_mul_eq_third_expectation_deriv_of_hasDerivAt hX hh
    (by fun_prop : Continuous h').continuousOn
  have hsplit : (fun ω ↦ h' (X ω) * (1 - X ω ^ 2)) =
      fun ω ↦ ((r : ℝ) - 2) * (2 * √z) * (1 + z + 2 * √z * X ω) ^ (r - 3) -
        ((r : ℝ) - 2) * (2 * √z) * ((1 + z + 2 * √z * X ω) ^ (r - 3) * X ω ^ 2) := by
    ext ω
    simp only [h']
    ring
  have hi1 : MeasureTheory.Integrable
      (fun ω ↦ ((r : ℝ) - 2) * (2 * √z) * (1 + z + 2 * √z * X ω) ^ (r - 3)) P :=
    integrable_comp_semicircle_of_continuous hX
      (fun x ↦ ((r : ℝ) - 2) * (2 * √z) * (1 + z + 2 * √z * x) ^ (r - 3)) (by fun_prop)
  have hi2 : MeasureTheory.Integrable
      (fun ω ↦ ((r : ℝ) - 2) * (2 * √z) * ((1 + z + 2 * √z * X ω) ^ (r - 3) * X ω ^ 2)) P :=
    integrable_comp_semicircle_of_continuous hX
      (fun x ↦ ((r : ℝ) - 2) * (2 * √z) * ((1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2)) (by fun_prop)
  rw [hsplit, MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hibp
  have hnr2 : ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 3) ∂P = (narayanaPoly (r - 2)).eval z := by
    simpa [show (r - 2) - 1 = r - 3 by omega] using
      (narayanaPoly_eval_eq_expectation hX (by omega : 1 ≤ r - 2) hz).symm
  rw [hnr2] at hibp
  set I := ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 3) * X ω ^ 2 ∂P
  have hdiff := narayanaPoly_sub_one_add_mul_eq_expectation hX (by omega : 2 ≤ r) hz
  have hmul : 3 * ((narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z) =
      4 * ((r : ℝ) - 2) * z * ((narayanaPoly (r - 2)).eval z - I) := by
    calc
      3 * ((narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z)
        = 3 * (2 * √z * ∫ ω, h (X ω) * X ω ∂P) := by rw [hdiff]
      _ = 3 * (2 * √z * ((1 / 3 : ℝ) * (((r : ℝ) - 2) * (2 * √z) * (narayanaPoly (r - 2)).eval z -
            ((r : ℝ) - 2) * (2 * √z) * I))) := by
          rw [hibp]
      _ = 4 * ((r : ℝ) - 2) * (√z) ^ 2 * ((narayanaPoly (r - 2)).eval z - I) := by
          ring
      _ = 4 * ((r : ℝ) - 2) * z * ((narayanaPoly (r - 2)).eval z - I) := by
          rw [Real.sq_sqrt hz]
  have hr2 : (r : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  field_simp
  linear_combination hmul

/-- First-order differentiation of `t ↦ (narayanaPoly r).eval t` under the semicircular integral
for `2 ≤ r` and `0 < z`. -/
theorem hasDerivAt_narayanaPoly_eval_integral {r : ℕ} (hr : 2 ≤ r) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ (narayanaPoly r).eval t)
      (((r : ℝ) - 1) *
        ∫ x, (1 + z + 2 * √z * x) ^ (r - 2) * (1 + x / √z)
          ∂TauCeti.Probability.semicircleMeasure) z := by
  let F : ℝ → ℝ → ℝ := fun t x ↦ √(1 - x ^ 2) * (1 + t + 2 * √t * x) ^ (r - 1)
  let F' : ℝ → ℝ → ℝ := fun t x ↦
    √(1 - x ^ 2) * (((r : ℝ) - 1) * (1 + t + 2 * √t * x) ^ (r - 2) * (1 + x / √t))
  let C : ℝ :=
    ((r : ℝ) - 1) * (1 + 3 * z / 2 + 2 * √(3 * z / 2)) ^ (r - 2) * (1 + 1 / √(z / 2))
  have h_bound : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Ι (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z (z / 2), ‖F' t x‖ ≤ C := by
    refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbase := abs_one_add_two_mul_sqrt_le hz ht hxabs
    have hdiv := abs_one_add_div_sqrt_le hz ht hxabs
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    simp only [F', Real.norm_eq_abs, abs_mul, abs_of_nonneg hr1, abs_pow]
    calc
      |√(1 - x ^ 2)| * (((r : ℝ) - 1) * |1 + t + 2 * √t * x| ^ (r - 2) * |1 + x / √t|)
        ≤ 1 * (((r : ℝ) - 1) * (1 + 3 * z / 2 + 2 * √(3 * z / 2)) ^ (r - 2) *
            (1 + 1 / √(z / 2))) := by
          gcongr
          exact abs_sqrt_one_sub_sq_le_one x
      _ = C := by ring
  have h_diff : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Ι (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z (z / 2), HasDerivAt (fun u ↦ F u x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x _ t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have htpos : 0 < t := by linarith [ht.1]
    have hpow := (hasDerivAt_linear_sqrt x htpos).pow ((r - 2) + 1)
    rw [show (r - 2) + 1 = r - 1 by omega] at hpow
    have hF_eq : (fun u ↦ F u x) =
        fun u ↦ √(1 - x ^ 2) * (1 + u + 2 * √u * x) ^ (r - 1) := rfl
    rw [hF_eq]
    convert hpow.const_mul √(1 - x ^ 2) using 1
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    simp only [F', hcast, show r - 1 - 1 = r - 2 by omega]
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (half_pos hz))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (F t)).aestronglyMeasurable)
    ((by fun_prop : Continuous (F z)).intervalIntegrable (-1) 1)
    (by fun_prop : Continuous (F' z)).aestronglyMeasurable
    h_bound (continuous_const.intervalIntegrable (-1) 1) h_diff).2.const_mul (2 / Real.pi)
  have hev : (fun t : ℝ ↦ (narayanaPoly r).eval t) =ᶠ[nhds z]
      fun t : ℝ ↦ (2 / Real.pi) * ∫ x in -1..1, F t x := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hz)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [narayanaPoly_eval_eq_integral_semicircleMeasure (by omega : 1 ≤ r) ht0,
      TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral]
    simp only [F, smul_eq_mul]
  have hrhs : (2 / Real.pi) * ∫ x in -1..1, F' z x =
      ((r : ℝ) - 1) *
        ∫ x, (1 + z + 2 * √z * x) ^ (r - 2) * (1 + x / √z)
          ∂TauCeti.Probability.semicircleMeasure := by
    have hrew : (fun x : ℝ ↦ F' z x) =
        fun x : ℝ ↦ ((r : ℝ) - 1) *
          (√(1 - x ^ 2) * ((1 + z + 2 * √z * x) ^ (r - 2) * (1 + x / √z))) := by
      ext x
      simp only [F']
      ring
    rw [hrew, intervalIntegral.integral_const_mul,
      TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral]
    simp only [smul_eq_mul]
    ring
  rw [← hrhs]
  exact hint.congr_of_eventuallyEq hev

/-- Semicircular integral formula for `(Polynomial.derivative (narayanaPoly r)).eval z`
for `2 ≤ r` and `0 < z`. -/
theorem derivative_narayanaPoly_eval_eq_integral {r : ℕ} (hr : 2 ≤ r) {z : ℝ} (hz : 0 < z) :
    (Polynomial.derivative (narayanaPoly r)).eval z =
      ((r : ℝ) - 1) *
        ∫ x, (1 + z + 2 * √z * x) ^ (r - 2) * (1 + x / √z)
          ∂TauCeti.Probability.semicircleMeasure :=
  ((narayanaPoly r).hasDerivAt z).unique (hasDerivAt_narayanaPoly_eval_integral hr hz)

/-- Semicircular expectation identity for the first derivative
`\mathcal{N}'_r(z) - (r - 1)\mathcal{N}_{r-1}(z)` in terms of
`\mathbb{E}[(1 + z + 2\sqrt{z} X)^{r-2} X]` for `2 ≤ r` and `0 < z`. -/
theorem derivative_narayanaPoly_sub_eq_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {r : ℕ} (hr : 2 ≤ r) {z : ℝ} (hz : 0 < z) :
    (Polynomial.derivative (narayanaPoly r)).eval z -
        ((r : ℝ) - 1) * (narayanaPoly (r - 1)).eval z =
      ((r : ℝ) - 1) / √z * ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 2) * X ω ∂P := by
  rw [derivative_narayanaPoly_eval_eq_integral hr hz,
    narayanaPoly_eval_eq_expectation hX (by omega : 1 ≤ r - 1) hz.le]
  have hcomp : ∫ x, (1 + z + 2 * √z * x) ^ (r - 2) * (1 + x / √z)
        ∂TauCeti.Probability.semicircleMeasure =
      ∫ ω, (1 + z + 2 * √z * X ω) ^ (r - 2) * (1 + X ω / √z) ∂P :=
    (hX.integral_comp (by fun_prop : Continuous fun x : ℝ ↦
      (1 + z + 2 * √z * x) ^ (r - 2) * (1 + x / √z)).aestronglyMeasurable).symm
  have hsplit : (fun ω ↦ (1 + z + 2 * √z * X ω) ^ (r - 2) * (1 + X ω / √z)) =
      fun ω ↦ (1 + z + 2 * √z * X ω) ^ (r - 2) +
        (1 / √z) * ((1 + z + 2 * √z * X ω) ^ (r - 2) * X ω) := by
    ext ω
    ring
  have hi1 : MeasureTheory.Integrable (fun ω ↦ (1 + z + 2 * √z * X ω) ^ (r - 2)) P :=
    integrable_comp_semicircle_of_continuous hX
      (fun x ↦ (1 + z + 2 * √z * x) ^ (r - 2)) (by fun_prop)
  have hi2 : MeasureTheory.Integrable
      (fun ω ↦ (1 / √z) * ((1 + z + 2 * √z * X ω) ^ (r - 2) * X ω)) P :=
    integrable_comp_semicircle_of_continuous hX
      (fun x ↦ (1 / √z) * ((1 + z + 2 * √z * x) ^ (r - 2) * x)) (by fun_prop)
  rw [hcomp, hsplit, MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul,
    show r - 1 - 1 = r - 2 by omega]
  ring

end AuxiliaryIdentities

section MainTheorem

/-- Three-term recurrence for the Narayana polynomials in `Polynomial ℝ` for `3 ≤ r`. -/
theorem narayanaPoly_three_term_recurrence {r : ℕ} (hr : 3 ≤ r) :
    narayanaPoly r =
      Polynomial.C ((2 * (r : ℝ) - 1) / ((r : ℝ) + 1)) * (1 + Polynomial.X) *
          narayanaPoly (r - 1) -
        Polynomial.C (((r : ℝ) - 2) / ((r : ℝ) + 1)) * (1 - Polynomial.X) ^ 2 *
          narayanaPoly (r - 2) := by
  let rhs : Polynomial ℝ :=
    Polynomial.C ((2 * (r : ℝ) - 1) / ((r : ℝ) + 1)) * (1 + Polynomial.X) *
        narayanaPoly (r - 1) -
      Polynomial.C (((r : ℝ) - 2) / ((r : ℝ) + 1)) * (1 - Polynomial.X) ^ 2 *
        narayanaPoly (r - 2)
  refine eq_of_Ioi_eval_eq (narayanaPoly r) rhs fun z hz ↦ ?_
  have hX : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      TauCeti.Probability.semicircleMeasure TauCeti.Probability.semicircleMeasure :=
    ProbabilityTheory.HasLaw.id
  have hexp : (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 1)) =
      fun x : ℝ ↦ (1 + z) ^ 2 * (1 + z + 2 * √z * x) ^ (r - 3) +
        4 * (1 + z) * √z * ((1 + z + 2 * √z * x) ^ (r - 3) * x) +
        4 * z * ((1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2) := by
    ext x
    rw [show r - 1 = (r - 3) + 2 by omega, pow_add, add_pow_two, mul_pow, mul_pow,
      Real.sq_sqrt hz.le]
    ring
  have hi1 : MeasureTheory.Integrable
      (fun x : ℝ ↦ (1 + z) ^ 2 * (1 + z + 2 * √z * x) ^ (r - 3))
      TauCeti.Probability.semicircleMeasure :=
    integrable_semicircleMeasure_of_continuous _ (by fun_prop)
  have hi2 : MeasureTheory.Integrable
      (fun x : ℝ ↦ 4 * (1 + z) * √z * ((1 + z + 2 * √z * x) ^ (r - 3) * x))
      TauCeti.Probability.semicircleMeasure :=
    integrable_semicircleMeasure_of_continuous _ (by fun_prop)
  have hi3 : MeasureTheory.Integrable
      (fun x : ℝ ↦ 4 * z * ((1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2))
      TauCeti.Probability.semicircleMeasure :=
    integrable_semicircleMeasure_of_continuous _ (by fun_prop)
  have hi12 : MeasureTheory.Integrable
      (fun x : ℝ ↦ (1 + z) ^ 2 * (1 + z + 2 * √z * x) ^ (r - 3) +
        4 * (1 + z) * √z * ((1 + z + 2 * √z * x) ^ (r - 3) * x))
      TauCeti.Probability.semicircleMeasure := hi1.add hi2
  have hr2 : (r : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  have hnr : ((r : ℝ) - 2) * (narayanaPoly r).eval z =
      ((r : ℝ) - 2) * (1 + z) ^ 2 * (narayanaPoly (r - 2)).eval z +
        2 * ((r : ℝ) - 2) * (1 + z) *
          ((narayanaPoly (r - 1)).eval z - (1 + z) * (narayanaPoly (r - 2)).eval z) -
        3 * ((narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z) +
        4 * ((r : ℝ) - 2) * z * (narayanaPoly (r - 2)).eval z := by
    have hnr0 : (narayanaPoly r).eval z =
        (1 + z) ^ 2 * (narayanaPoly (r - 2)).eval z +
          4 * (1 + z) * √z *
            ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) * x ∂TauCeti.Probability.semicircleMeasure +
          4 * z *
            ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2
              ∂TauCeti.Probability.semicircleMeasure := by
      rw [narayanaPoly_eval_eq_integral_semicircleMeasure (by omega : 1 ≤ r) hz.le,
        hexp, MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
      have hm0 : ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3)
            ∂TauCeti.Probability.semicircleMeasure =
          (narayanaPoly (r - 2)).eval z := by
        simpa [show (r - 2) - 1 = r - 3 by omega] using
          (narayanaPoly_eval_eq_integral_semicircleMeasure (by omega : 1 ≤ r - 2) hz.le).symm
      rw [hm0]
    have hm1 := narayanaPoly_sub_one_add_mul_eq_expectation hX (by omega : 2 ≤ r - 1) hz.le
    rw [show (r - 1) - 2 = r - 3 by omega, show (r - 1) - 1 = r - 2 by omega] at hm1
    have hm2 := z_mul_expectation_sq_eq hX hr hz.le
    simp only [id_eq] at hm1 hm2
    set I1 :=
      ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) * x ∂TauCeti.Probability.semicircleMeasure
    set I2 :=
      ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2 ∂TauCeti.Probability.semicircleMeasure
    field_simp at hm2
    linear_combination ((r : ℝ) - 2) * hnr0 - 2 * ((r : ℝ) - 2) * (1 + z) * hm1 + hm2
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  simp only [rhs, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
  field_simp
  linear_combination hnr

/-- Pointwise real evaluation of the three-term recurrence for Narayana polynomials (`3 ≤ r`). -/
theorem narayanaPoly_eval_three_term_recurrence {r : ℕ} (hr : 3 ≤ r) (z : ℝ) :
    (narayanaPoly r).eval z =
      (2 * (r : ℝ) - 1) / ((r : ℝ) + 1) * (1 + z) * (narayanaPoly (r - 1)).eval z -
        ((r : ℝ) - 2) / ((r : ℝ) + 1) * (1 - z) ^ 2 * (narayanaPoly (r - 2)).eval z := by
  have h := congrArg (Polynomial.eval z) (narayanaPoly_three_term_recurrence hr)
  simpa [mul_assoc] using h

/-- Pointwise complex evaluation of the three-term recurrence for Narayana polynomials (`3 ≤ r`). -/
theorem narayanaPoly_aeval_complex_three_term_recurrence {r : ℕ} (hr : 3 ≤ r) (z : ℂ) :
    Polynomial.aeval z (narayanaPoly r) =
      ((2 * (r : ℂ) - 1) / ((r : ℂ) + 1)) * (1 + z) *
          Polynomial.aeval z (narayanaPoly (r - 1)) -
        (((r : ℂ) - 2) / ((r : ℂ) + 1)) * (1 - z) ^ 2 *
          Polynomial.aeval z (narayanaPoly (r - 2)) := by
  have h := congrArg (Polynomial.aeval z) (narayanaPoly_three_term_recurrence hr)
  simpa [mul_assoc] using h

/-- First-order differential identity for Narayana polynomials in `Polynomial ℝ` (`3 ≤ r`). -/
theorem two_mul_X_mul_derivative_narayanaPoly {r : ℕ} (hr : 3 ≤ r) :
    2 * Polynomial.X * Polynomial.derivative (narayanaPoly r) =
      Polynomial.C ((r : ℝ) - 1) * narayanaPoly r +
        Polynomial.C ((r : ℝ) - 1) * (Polynomial.X - 1) * narayanaPoly (r - 1) := by
  let lhs : Polynomial ℝ := 2 * Polynomial.X * Polynomial.derivative (narayanaPoly r)
  let rhs : Polynomial ℝ :=
    Polynomial.C ((r : ℝ) - 1) * narayanaPoly r +
      Polynomial.C ((r : ℝ) - 1) * (Polynomial.X - 1) * narayanaPoly (r - 1)
  refine eq_of_Ioi_eval_eq lhs rhs fun z hz ↦ ?_
  have hX : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      TauCeti.Probability.semicircleMeasure TauCeti.Probability.semicircleMeasure :=
    ProbabilityTheory.HasLaw.id
  have h1 := derivative_narayanaPoly_sub_eq_expectation hX (by omega : 2 ≤ r) hz
  have h2 := narayanaPoly_sub_one_add_mul_eq_expectation hX (by omega : 2 ≤ r) hz.le
  simp only [id_eq] at h1 h2
  set I := ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 2) * x ∂TauCeti.Probability.semicircleMeasure
  have hsne : √z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have h1' : √z * ((Polynomial.derivative (narayanaPoly r)).eval z -
      ((r : ℝ) - 1) * (narayanaPoly (r - 1)).eval z) = ((r : ℝ) - 1) * I := by
    rw [h1]
    field_simp
  have hmul : 2 * z * ((Polynomial.derivative (narayanaPoly r)).eval z -
      ((r : ℝ) - 1) * (narayanaPoly (r - 1)).eval z) =
      ((r : ℝ) - 1) * ((narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z) := by
    calc
      2 * z * ((Polynomial.derivative (narayanaPoly r)).eval z -
          ((r : ℝ) - 1) * (narayanaPoly (r - 1)).eval z)
        = 2 * (√z * √z) * ((Polynomial.derivative (narayanaPoly r)).eval z -
            ((r : ℝ) - 1) * (narayanaPoly (r - 1)).eval z) := by
          rw [Real.mul_self_sqrt hz.le]
      _ = 2 * √z * (√z * ((Polynomial.derivative (narayanaPoly r)).eval z -
            ((r : ℝ) - 1) * (narayanaPoly (r - 1)).eval z)) := by ring
      _ = 2 * √z * (((r : ℝ) - 1) * I) := by rw [h1']
      _ = ((r : ℝ) - 1) * (2 * √z * I) := by ring
      _ = ((r : ℝ) - 1) *
            ((narayanaPoly r).eval z - (1 + z) * (narayanaPoly (r - 1)).eval z) := by
          rw [h2]
  simp only [lhs, rhs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one]
  linear_combination hmul

/-- First-order derivative identity for Narayana polynomials evaluated at `z ≠ 0` over `ℝ`. -/
theorem derivative_narayanaPoly_eval_eq {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : z ≠ 0) :
    (Polynomial.derivative (narayanaPoly r)).eval z =
      ((r : ℝ) - 1) / (2 * z) * (narayanaPoly r).eval z +
        ((r : ℝ) - 1) * (z - 1) / (2 * z) * (narayanaPoly (r - 1)).eval z := by
  have h := congrArg (Polynomial.eval z) (two_mul_X_mul_derivative_narayanaPoly hr)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one] at h
  have hz2 : 2 * z ≠ 0 := mul_ne_zero two_ne_zero hz
  field_simp
  linear_combination h

/-- First-order analytic derivative identity for `t ↦ (narayanaPoly r).eval t` at `z ≠ 0` over
`ℝ`. -/
theorem deriv_narayanaPoly_eq {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : z ≠ 0) :
    deriv (fun t : ℝ ↦ (narayanaPoly r).eval t) z =
      ((r : ℝ) - 1) / (2 * z) * (narayanaPoly r).eval z +
        ((r : ℝ) - 1) * (z - 1) / (2 * z) * (narayanaPoly (r - 1)).eval z := by
  rw [Polynomial.deriv]
  exact derivative_narayanaPoly_eval_eq hr hz

/-- First-order analytic derivative identity for `t ↦ Polynomial.aeval t (narayanaPoly r)` at
`z ≠ 0` over `ℂ`. -/
theorem deriv_complex_narayanaPoly_eq {r : ℕ} (hr : 3 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun t : ℂ ↦ Polynomial.aeval t (narayanaPoly r)) z =
      ((r : ℂ) - 1) / (2 * z) * Polynomial.aeval z (narayanaPoly r) +
        ((r : ℂ) - 1) * (z - 1) / (2 * z) * Polynomial.aeval z (narayanaPoly (r - 1)) := by
  rw [Polynomial.deriv_aeval]
  have h := congrArg (Polynomial.aeval z) (two_mul_X_mul_derivative_narayanaPoly hr)
  simp only [map_add, map_mul, map_ofNat, Polynomial.aeval_X,
    map_sub, map_one, map_natCast] at h
  have hz2 : (2 : ℂ) * z ≠ 0 := mul_ne_zero two_ne_zero hz
  field_simp
  linear_combination h

/-- Semicircular integral formula for the second derivative
`(Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z` for `3 ≤ r` and
`0 < z`. -/
theorem second_derivative_narayanaPoly_eval_integral {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : 0 < z) :
    (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z =
      ((r : ℝ) - 1) * ((r : ℝ) - 2) *
          ∫ x, (1 + z + 2 * √z * x) ^ (r - 3) * (1 + x / √z) ^ 2
            ∂TauCeti.Probability.semicircleMeasure -
        ((r : ℝ) - 1) / 2 *
          ∫ x, (1 + z + 2 * √z * x) ^ (r - 2) * (x / (z * √z))
            ∂TauCeti.Probability.semicircleMeasure := by
  let G : ℝ → ℝ → ℝ := fun t x ↦
    √(1 - x ^ 2) * (((r : ℝ) - 1) * (1 + t + 2 * √t * x) ^ (r - 2) * (1 + x / √t))
  let G' : ℝ → ℝ → ℝ := fun t x ↦
    √(1 - x ^ 2) *
      (((r : ℝ) - 1) * ((r : ℝ) - 2) * (1 + t + 2 * √t * x) ^ (r - 3) * (1 + x / √t) ^ 2 -
        ((r : ℝ) - 1) / 2 * ((1 + t + 2 * √t * x) ^ (r - 2) * (x / (t * √t))))
  let M : ℝ := 1 + 3 * z / 2 + 2 * √(3 * z / 2)
  let D : ℝ := 1 + 1 / √(z / 2)
  let E : ℝ := 1 / ((z / 2) * √(z / 2))
  let C : ℝ :=
    ((r : ℝ) - 1) * ((r : ℝ) - 2) * M ^ (r - 3) * D ^ 2 +
      ((r : ℝ) - 1) / 2 * (M ^ (r - 2) * E)
  have h_bound : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Ι (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z (z / 2), ‖G' t x‖ ≤ C := by
    refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have hxabs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htlo : z / 2 < t := by linarith [ht.1]
    have ht0 : 0 ≤ t := by linarith
    have hthi : t < 3 * z / 2 := by linarith [ht.2]
    have hspos : 0 < √(z / 2) := Real.sqrt_pos.mpr (by linarith)
    have hstlo : √(z / 2) ≤ √t := Real.sqrt_le_sqrt htlo.le
    have hsthi : √t ≤ √(3 * z / 2) := Real.sqrt_le_sqrt hthi.le
    have hbase : |1 + t + 2 * √t * x| ≤ M := by
      calc
        |1 + t + 2 * √t * x|
          ≤ |1 + t| + |2 * √t * x| := abs_add_le _ _
        _ = (1 + t) + 2 * √t * |x| := by
            rw [abs_of_nonneg (by linarith), abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.sqrt_nonneg t)]
        _ ≤ (1 + 3 * z / 2) + 2 * √(3 * z / 2) * 1 := by gcongr
        _ = M := by simp only [M]; ring
    have hdiv : |1 + x / √t| ≤ D := by
      calc
        |1 + x / √t|
          ≤ |1| + |x / √t| := abs_add_le _ _
        _ = 1 + |x| / √t := by
            rw [abs_one, abs_div, abs_of_nonneg (Real.sqrt_nonneg t)]
        _ ≤ D := by simp only [D]; gcongr
    have hinv : |x / (t * √t)| ≤ E := by
      calc
        |x / (t * √t)|
          = |x| / (t * √t) := by
              rw [abs_div, abs_of_nonneg (mul_nonneg ht0 (Real.sqrt_nonneg t))]
        _ ≤ E := by simp only [E]; gcongr
    have hr1 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    have hr2 : (0 : ℝ) ≤ (r : ℝ) - 2 := by
      have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
      linarith
    have hdiff_le :
        |((r : ℝ) - 1) * ((r : ℝ) - 2) * (1 + t + 2 * √t * x) ^ (r - 3) * (1 + x / √t) ^ 2 -
            ((r : ℝ) - 1) / 2 * ((1 + t + 2 * √t * x) ^ (r - 2) * (x / (t * √t)))| ≤ C := by
      calc
        |((r : ℝ) - 1) * ((r : ℝ) - 2) * (1 + t + 2 * √t * x) ^ (r - 3) * (1 + x / √t) ^ 2 -
            ((r : ℝ) - 1) / 2 * ((1 + t + 2 * √t * x) ^ (r - 2) * (x / (t * √t)))|
          ≤ |((r : ℝ) - 1) * ((r : ℝ) - 2) * (1 + t + 2 * √t * x) ^ (r - 3) *
                (1 + x / √t) ^ 2| +
              |((r : ℝ) - 1) / 2 * ((1 + t + 2 * √t * x) ^ (r - 2) * (x / (t * √t)))| :=
            abs_sub _ _
        _ = ((r : ℝ) - 1) * ((r : ℝ) - 2) * |1 + t + 2 * √t * x| ^ (r - 3) *
              |1 + x / √t| ^ 2 +
            ((r : ℝ) - 1) / 2 * (|1 + t + 2 * √t * x| ^ (r - 2) * |x / (t * √t)|) := by
            simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg hr1, abs_of_nonneg hr2,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ C := by
            simp only [C]
            gcongr
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |√(1 - x ^ 2)| *
          |((r : ℝ) - 1) * ((r : ℝ) - 2) * (1 + t + 2 * √t * x) ^ (r - 3) * (1 + x / √t) ^ 2 -
            ((r : ℝ) - 1) / 2 * ((1 + t + 2 * √t * x) ^ (r - 2) * (x / (t * √t)))|
        ≤ 1 * C := by
          gcongr
          exact abs_sqrt_one_sub_sq_le_one x
      _ = C := one_mul C
  have h_diff : ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ Ι (-1 : ℝ) 1 → ∀ t ∈ Metric.ball z (z / 2), HasDerivAt (fun u ↦ G u x) (G' t x) t := by
    refine Filter.Eventually.of_forall fun x _ t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have htpos : 0 < t := by linarith [ht.1]
    have hsne : √t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    have hpow : HasDerivAt (fun u : ℝ ↦ (1 + u + 2 * √u * x) ^ (r - 2))
        (((r - 2 : ℕ) : ℝ) * (1 + t + 2 * √t * x) ^ (r - 3) * (1 + x / √t)) t := by
      have hp := (hasDerivAt_linear_sqrt x htpos).pow ((r - 3) + 1)
      rw [show (r - 3) + 1 = r - 2 by omega] at hp
      exact hp
    have hinv : HasDerivAt (fun u : ℝ ↦ 1 + x / √u) (-x / (2 * t * √t)) t := by
      have h1 := ((Real.hasDerivAt_sqrt htpos.ne').inv hsne).const_mul x
      have h2 := h1.const_add 1
      have hdiv_eq : (fun u : ℝ ↦ 1 + x / √u) = fun u : ℝ ↦ 1 + x * (√u)⁻¹ := by
        ext u
        rw [div_eq_mul_inv]
      rw [hdiv_eq]
      convert h2 using 1
      field_simp
      rw [Real.sq_sqrt htpos.le]
    have hG_eq : (fun u : ℝ ↦ G u x) =
        fun u : ℝ ↦ √(1 - x ^ 2) * ((r : ℝ) - 1) *
          ((1 + u + 2 * √u * x) ^ (r - 2) * (1 + x / √u)) := by
      ext u
      simp only [G]
      ring
    rw [hG_eq]
    convert (hpow.mul hinv).const_mul (√(1 - x ^ 2) * ((r : ℝ) - 1)) using 1
    have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hcast]
    simp only [G']
    ring
  have hint := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z (half_pos hz))
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous (G t)).aestronglyMeasurable)
    ((by fun_prop : Continuous (G z)).intervalIntegrable (-1) 1)
    (by fun_prop : Continuous (G' z)).aestronglyMeasurable
    h_bound (continuous_const.intervalIntegrable (-1) 1) h_diff).2.const_mul (2 / Real.pi)
  have hev : (fun t : ℝ ↦ (Polynomial.derivative (narayanaPoly r)).eval t) =ᶠ[nhds z]
      fun t : ℝ ↦ (2 / Real.pi) * ∫ x in -1..1, G t x := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hz)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at ht
    have htpos : 0 < t := by linarith [ht.1]
    calc
      (Polynomial.derivative (narayanaPoly r)).eval t
        = ((r : ℝ) - 1) * ((2 / Real.pi) *
            ∫ x in -1..1, √(1 - x ^ 2) * ((1 + t + 2 * √t * x) ^ (r - 2) * (1 + x / √t))) := by
            rw [derivative_narayanaPoly_eval_eq_integral (by omega : 2 ≤ r) htpos,
              TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral]
            simp only [smul_eq_mul]
      _ = (2 / Real.pi) * ∫ x in -1..1, G t x := by
            rw [mul_left_comm ((r : ℝ) - 1) (2 / Real.pi), ← intervalIntegral.integral_const_mul]
            refine congrArg (fun I : ℝ ↦ (2 / Real.pi) * I)
              (intervalIntegral.integral_congr fun x _ ↦ ?_)
            simp only [G]
            ring
  have hderiv :
      (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z =
        (2 / Real.pi) * ∫ x in -1..1, G' z x :=
    ((Polynomial.derivative (narayanaPoly r)).hasDerivAt z).unique
      (hint.congr_of_eventuallyEq hev)
  have hsplit : (fun x : ℝ ↦ G' z x) =
      fun x : ℝ ↦
        ((r : ℝ) - 1) * ((r : ℝ) - 2) *
            (√(1 - x ^ 2) * ((1 + z + 2 * √z * x) ^ (r - 3) * (1 + x / √z) ^ 2)) -
          ((r : ℝ) - 1) / 2 *
            (√(1 - x ^ 2) * ((1 + z + 2 * √z * x) ^ (r - 2) * (x / (z * √z)))) := by
    ext x
    simp only [G']
    ring
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ ((r : ℝ) - 1) * ((r : ℝ) - 2) *
        (√(1 - x ^ 2) * ((1 + z + 2 * √z * x) ^ (r - 3) * (1 + x / √z) ^ 2)))
      MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ ((r : ℝ) - 1) / 2 *
        (√(1 - x ^ 2) * ((1 + z + 2 * √z * x) ^ (r - 2) * (x / (z * √z)))))
      MeasureTheory.volume (-1) 1 :=
    (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  rw [hderiv, hsplit, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral
      (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 3) * (1 + x / √z) ^ 2),
    TauCeti.Probability.integral_semicircleMeasure_eq_intervalIntegral
      (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 2) * (x / (z * √z)))]
  simp only [smul_eq_mul]
  ring

/-- Second-order differential identity for Narayana polynomials in `Polynomial ℝ` (`3 ≤ r`). -/
theorem X_sq_mul_second_derivative_narayanaPoly {r : ℕ} (hr : 3 ≤ r) :
    Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative (narayanaPoly r)) =
      -Polynomial.C ((r : ℝ) - 1) * narayanaPoly r +
        (Polynomial.C (((r : ℝ) - 1) ^ 2) * Polynomial.X + Polynomial.C ((r : ℝ) - 1)) *
          narayanaPoly (r - 1) := by
  let lhs : Polynomial ℝ :=
    Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative (narayanaPoly r))
  let rhs : Polynomial ℝ :=
    -Polynomial.C ((r : ℝ) - 1) * narayanaPoly r +
      (Polynomial.C (((r : ℝ) - 1) ^ 2) * Polynomial.X + Polynomial.C ((r : ℝ) - 1)) *
        narayanaPoly (r - 1)
  refine Polynomial.eq_of_infinite_eval_eq lhs rhs ((Set.Ioi_infinite (0 : ℝ)).mono fun z hz ↦ ?_)
  rw [Set.mem_Ioi] at hz
  rw [Set.mem_ofPred_eq]
  have hX : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      TauCeti.Probability.semicircleMeasure TauCeti.Probability.semicircleMeasure :=
    ProbabilityTheory.HasLaw.id
  have h2 := second_derivative_narayanaPoly_eval_integral hr hz
  have hsne : √z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hzne : z ≠ 0 := hz.ne'
  have hexp1 : (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 3) * (1 + x / √z) ^ 2) =
      fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 3) +
        (2 / √z) * ((1 + z + 2 * √z * x) ^ (r - 3) * x) +
        (1 / z) * ((1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2) := by
    ext x
    rw [add_pow_two, div_pow, Real.sq_sqrt hz.le]
    ring
  have hi1 : MeasureTheory.Integrable (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 3))
      TauCeti.Probability.semicircleMeasure :=
    integrable_semicircleMeasure_of_continuous _ (by fun_prop)
  have hi2 : MeasureTheory.Integrable
      (fun x : ℝ ↦ (2 / √z) * ((1 + z + 2 * √z * x) ^ (r - 3) * x))
      TauCeti.Probability.semicircleMeasure :=
    integrable_semicircleMeasure_of_continuous _ (by fun_prop)
  have hi3 : MeasureTheory.Integrable
      (fun x : ℝ ↦ (1 / z) * ((1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2))
      TauCeti.Probability.semicircleMeasure :=
    integrable_semicircleMeasure_of_continuous _ (by fun_prop)
  have hi12 : MeasureTheory.Integrable
      (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 3) +
        (2 / √z) * ((1 + z + 2 * √z * x) ^ (r - 3) * x))
      TauCeti.Probability.semicircleMeasure := hi1.add hi2
  rw [hexp1, MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h2
  have hrew2 : (fun x : ℝ ↦ (1 + z + 2 * √z * x) ^ (r - 2) * (x / (z * √z))) =
      fun x : ℝ ↦ (1 / (z * √z)) * ((1 + z + 2 * √z * x) ^ (r - 2) * x) := by
    ext x
    ring
  rw [hrew2, MeasureTheory.integral_const_mul] at h2
  have hm0 : ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) ∂TauCeti.Probability.semicircleMeasure =
      (narayanaPoly (r - 2)).eval z := by
    simpa [show (r - 2) - 1 = r - 3 by omega] using
      (narayanaPoly_eval_eq_integral_semicircleMeasure (by omega : 1 ≤ r - 2) hz.le).symm
  have hm1 := narayanaPoly_sub_one_add_mul_eq_expectation hX (by omega : 2 ≤ r - 1) hz.le
  rw [show (r - 1) - 2 = r - 3 by omega, show (r - 1) - 1 = r - 2 by omega] at hm1
  have hm2 := z_mul_expectation_sq_eq hX hr hz.le
  have hm3 := narayanaPoly_sub_one_add_mul_eq_expectation hX (by omega : 2 ≤ r) hz.le
  simp only [id_eq] at hm1 hm2 hm3
  set I1 := ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) * x ∂TauCeti.Probability.semicircleMeasure
  set I2 :=
    ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 3) * x ^ 2 ∂TauCeti.Probability.semicircleMeasure
  set I3 := ∫ x : ℝ, (1 + z + 2 * √z * x) ^ (r - 2) * x ∂TauCeti.Probability.semicircleMeasure
  have hzI1 : z ^ 2 * (2 / √z * I1) = z * (2 * √z * I1) := by
    field_simp
    rw [Real.sq_sqrt hz.le]
  have hzI2 : z ^ 2 * (1 / z * I2) = z * I2 := by field_simp
  have hzI3 : z ^ 2 * (((r : ℝ) - 1) / 2 * (1 / (z * √z) * I3)) =
      ((r : ℝ) - 1) / 4 * (2 * √z * I3) := by
    field_simp
    rw [Real.sq_sqrt hz.le]
    ring
  have hz2N : z ^ 2 * (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z =
      ((r : ℝ) - 1) * ((r : ℝ) - 2) *
          (z ^ 2 * (narayanaPoly (r - 2)).eval z + z * (2 * √z * I1) + z * I2) -
        ((r : ℝ) - 1) / 4 * (2 * √z * I3) := by
    calc
      z ^ 2 * (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z
        = ((r : ℝ) - 1) * ((r : ℝ) - 2) *
            (z ^ 2 * (narayanaPoly (r - 2)).eval z + z ^ 2 * (2 / √z * I1) +
              z ^ 2 * (1 / z * I2)) -
            z ^ 2 * (((r : ℝ) - 1) / 2 * (1 / (z * √z) * I3)) := by
          rw [h2, hm0]
          ring
      _ = _ := by rw [hzI1, hzI2, hzI3]
  rw [← hm1, hm2, ← hm3] at hz2N
  have hr2 : (r : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  field_simp at hz2N
  simp only [lhs, rhs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_C]
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  linear_combination hz2N

/-- Second-order derivative identity for Narayana polynomials evaluated at `z ≠ 0` over `ℝ`. -/
theorem second_derivative_narayanaPoly_eval_eq {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : z ≠ 0) :
    (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z =
      -(((r : ℝ) - 1) / z ^ 2) * (narayanaPoly r).eval z +
        (((r : ℝ) - 1) ^ 2 / z + ((r : ℝ) - 1) / z ^ 2) * (narayanaPoly (r - 1)).eval z := by
  have h := congrArg (Polynomial.eval z) (X_sq_mul_second_derivative_narayanaPoly hr)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_C] at h
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp
  linear_combination h

/-- Second-order iterated analytic derivative identity for `t ↦ (narayanaPoly r).eval t` at
`z ≠ 0` over `ℝ`. -/
theorem iteratedDeriv_two_narayanaPoly_eq {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : z ≠ 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ (narayanaPoly r).eval t) z =
      -(((r : ℝ) - 1) / z ^ 2) * (narayanaPoly r).eval z +
        (((r : ℝ) - 1) ^ 2 / z + ((r : ℝ) - 1) / z ^ 2) * (narayanaPoly (r - 1)).eval z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun t : ℝ ↦ (narayanaPoly r).eval t) =
      fun t : ℝ ↦ (Polynomial.derivative (narayanaPoly r)).eval t := by
    ext t
    exact (narayanaPoly r).deriv
  rw [hfn, Polynomial.deriv]
  exact second_derivative_narayanaPoly_eval_eq hr hz

/-- Second-order iterated analytic derivative identity for
`t ↦ Polynomial.aeval t (narayanaPoly r)` at `z ≠ 0` over `ℂ`. -/
theorem iteratedDeriv_two_complex_narayanaPoly_eq {r : ℕ} (hr : 3 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv 2 (fun t : ℂ ↦ Polynomial.aeval t (narayanaPoly r)) z =
      -(((r : ℂ) - 1) / z ^ 2) * Polynomial.aeval z (narayanaPoly r) +
        (((r : ℂ) - 1) ^ 2 / z + ((r : ℂ) - 1) / z ^ 2) *
          Polynomial.aeval z (narayanaPoly (r - 1)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun t : ℂ ↦ Polynomial.aeval t (narayanaPoly r)) =
      fun t : ℂ ↦ Polynomial.aeval t (Polynomial.derivative (narayanaPoly r)) := by
    ext t
    exact (narayanaPoly r).deriv_aeval
  rw [hfn, Polynomial.deriv_aeval]
  have h := congrArg (Polynomial.aeval z) (X_sq_mul_second_derivative_narayanaPoly hr)
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, map_neg,
    map_sub, map_one, map_natCast] at h
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp
  linear_combination h

end MainTheorem

end Papers.arxiv_2206_08949
