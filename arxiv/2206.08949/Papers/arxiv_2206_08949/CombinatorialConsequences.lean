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

public import Papers.arxiv_2206_08949.NarayanaIdentities
public import Mathlib.Combinatorics.Enumerative.Schroder

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Derivative Recurrences, Catalan and Schröder Specializations, and Semicircular Witnesses

Formalizes the first- and second-order derivative recurrences (Remark 1.2), the Catalan (`z = 1`)
and large/small Schröder (`z = 2`) specializations together with the factor-of-two erratum
counterexamples and repaired identities (Remark 1.3), and explicit semicircular integrability and
non-vacuity witnesses for Nguyen Tien Dung's preprint (arXiv:2206.08949v1).

## Main declarations

* `Papers.arxiv_2206_08949.two_mul_add_two_mul_X_mul_derivative_narayanaPoly`,
  `Papers.arxiv_2206_08949.derivative_narayanaPoly_eval_eq_of_three_le`,
  `Papers.arxiv_2206_08949.deriv_narayanaPoly_eq_of_three_le`,
  `Papers.arxiv_2206_08949.deriv_complex_narayanaPoly_eq_of_three_le`,
  `Papers.arxiv_2206_08949.add_one_mul_X_sq_mul_second_derivative_narayanaPoly`,
  `Papers.arxiv_2206_08949.second_derivative_narayanaPoly_eval_eq_of_three_le`,
  `Papers.arxiv_2206_08949.iteratedDeriv_two_narayanaPoly_eq_of_three_le`,
  `Papers.arxiv_2206_08949.iteratedDeriv_two_complex_narayanaPoly_eq_of_three_le`: first- and
  second-order derivative recurrences expressing `\mathcal{N}'_r` and `\mathcal{N}''_r` in terms
  of `\mathcal{N}_{r-1}` and `\mathcal{N}_{r-2}`.
* `Papers.arxiv_2206_08949.catalan_cast_recurrence`,
  `Papers.arxiv_2206_08949.narayanaPoly_eval_one_eq_catalan`,
  `Papers.arxiv_2206_08949.sum_narayanaNumber_eq_catalan`,
  `Papers.arxiv_2206_08949.sum_sub_one_mul_narayanaNumber`,
  `Papers.arxiv_2206_08949.two_mul_sum_sub_one_mul_narayanaNumber`,
  `Papers.arxiv_2206_08949.sum_sub_one_mul_sub_two_mul_narayanaNumber`: Catalan specializations
  at `z = 1`.
* `Papers.arxiv_2206_08949.largeSchroder_three_term_recurrence`,
  `Papers.arxiv_2206_08949.two_mul_narayanaPoly_eval_two_eq_largeSchroder`,
  `Papers.arxiv_2206_08949.narayanaPoly_eval_two_eq_smallSchroder_succ`,
  `Papers.arxiv_2206_08949.odd_sum_narayanaNumber_mul_two_pow`,
  `Papers.arxiv_2206_08949.erratum_half_narayanaPoly_eval_two_ne_int`,
  `Papers.arxiv_2206_08949.erratum_half_narayanaPoly_eval_two_ne_largeSchroder`,
  `Papers.arxiv_2206_08949.sum_sub_one_mul_narayanaNumber_mul_two_pow`,
  `Papers.arxiv_2206_08949.sum_Icc_two_sub_one_mul_narayanaNumber_mul_two_pow`,
  `Papers.arxiv_2206_08949.sum_sub_one_mul_narayanaNumber_mul_two_zpow`,
  `Papers.arxiv_2206_08949.sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow`,
  `Papers.arxiv_2206_08949.sum_Icc_three_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow`,
  `Papers.arxiv_2206_08949.sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_zpow`: Schröder
  specializations at `z = 2`, factor-of-two erratum counterexamples, and repaired derivative
  identities.
* `Papers.arxiv_2206_08949.integrable_mul_of_contDiff_semicircle`,
  `Papers.arxiv_2206_08949.integrable_deriv_mul_one_sub_sq_of_contDiff_semicircle`,
  `Papers.arxiv_2206_08949.semicircleMeasure_isProbabilityMeasure`,
  `Papers.arxiv_2206_08949.narayanaPoly_three_eval_two_witness`,
  `Papers.arxiv_2206_08949.expectation_sq_mul_id_semicircleMeasure_witness`,
  `Papers.arxiv_2206_08949.narayanaPoly_sub_one_add_mul_witness`,
  `Papers.arxiv_2206_08949.narayanaPoly_main_identities_witness`: explicit integrability guards
  and concrete non-degenerate semicircular and polynomial witnesses.

## Source correspondence

* `main.tex` (`arXiv:2206.08949v1`, Section 1 & Section 2):
  - Remark 1.2: `two_mul_add_two_mul_X_mul_derivative_narayanaPoly` through
    `iteratedDeriv_two_complex_narayanaPoly_eq_of_three_le`.
  - Remark 1.3 (`z = 1`): `catalan_cast_recurrence` through
    `sum_sub_one_mul_sub_two_mul_narayanaNumber`.
  - Remark 1.3 (`z = 2`): `largeSchroder_three_term_recurrence` through
    `sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_zpow`.
  - Lemma 2.1 integrability & Theorem 1.1 witnesses:
    `integrable_mul_of_contDiff_semicircle` through `narayanaPoly_main_identities_witness`.

## Formalization Notes

* In `main.tex` (`arXiv:2206.08949v1`, Section 1, Remark 1.3), the
  preprint defines the large Schröder numbers by `S_r := \frac{1}{2}\mathcal{N}_r(2)` for
  `r \ge 1`. In standard combinatorial conventions (OEIS A006318, `Nat.largeSchroder`), the
  large Schröder numbers satisfy `L_r = 2 \mathcal{N}_r(2)` (for example, `L_1 = 2, L_2 = 6,
  L_3 = 22` while `\mathcal{N}_1(2) = 1, \mathcal{N}_2(2) = 3, \mathcal{N}_3(2) = 11`, which
  are the small Schröder numbers `S_{r+1}`). In fact, `\mathcal{N}_r(2)` is always an odd
  integer for `r \ge 1`, so `\frac{1}{2}\mathcal{N}_r(2)` is never an integer
  (`erratum_half_narayanaPoly_eval_two_ne_int`,
  `erratum_half_narayanaPoly_eval_two_ne_largeSchroder`). The repaired identities for
  `Nat.largeSchroder` are proved in `two_mul_narayanaPoly_eval_two_eq_largeSchroder`,
  `sum_sub_one_mul_narayanaNumber_mul_two_pow`,
  `sum_Icc_two_sub_one_mul_narayanaNumber_mul_two_pow`,
  `sum_sub_one_mul_narayanaNumber_mul_two_zpow`,
  `sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow`,
  `sum_Icc_three_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow`, and
  `sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_zpow`.
-/

@[expose] public section

namespace Papers.arxiv_2206_08949

open MeasureTheory ProbabilityTheory Real PaperLib

section DerivativeRecurrences

private lemma add_one_mul_narayanaPoly {r : ℕ} (hr : 3 ≤ r) :
    Polynomial.C ((r : ℝ) + 1) * narayanaPoly r =
      Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) * narayanaPoly (r - 1) -
        Polynomial.C ((r : ℝ) - 2) * (1 - Polynomial.X) ^ 2 * narayanaPoly (r - 2) := by
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have h := congrArg (fun p : Polynomial ℝ ↦ Polynomial.C ((r : ℝ) + 1) * p)
    (narayanaPoly_three_term_recurrence hr)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
    mul_div_cancel₀ _ hr1, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul,
    mul_div_cancel₀ _ hr1] at h
  exact h

/-- First-order derivative recurrence expressing `\mathcal{N}'_r` in terms of `\mathcal{N}_{r-1}`
and `\mathcal{N}_{r-2}` in `Polynomial ℝ` for `3 ≤ r`. -/
theorem two_mul_add_two_mul_X_mul_derivative_narayanaPoly {r : ℕ} (hr : 3 ≤ r) :
    Polynomial.C (2 * (r : ℝ) + 2) * Polynomial.X * Polynomial.derivative (narayanaPoly r) =
      Polynomial.C ((r : ℝ) - 1) *
          (Polynomial.C ((r : ℝ) - 2) + Polynomial.C (3 * (r : ℝ)) * Polynomial.X) *
          narayanaPoly (r - 1) -
        Polynomial.C (((r : ℝ) - 1) * ((r : ℝ) - 2)) * (1 - Polynomial.X) ^ 2 *
          narayanaPoly (r - 2) := by
  have hrec := add_one_mul_narayanaPoly hr
  have hd := congrArg (fun p : Polynomial ℝ ↦ Polynomial.C ((r : ℝ) + 1) * p)
    (two_mul_X_mul_derivative_narayanaPoly hr)
  have h1 : Polynomial.C ((r : ℝ) + 1) *
      (2 * Polynomial.X * Polynomial.derivative (narayanaPoly r)) =
      Polynomial.C (2 * (r : ℝ) + 2) * Polynomial.X * Polynomial.derivative (narayanaPoly r) := by
    rw [(map_ofNat Polynomial.C 2).symm, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul]
    congr 1
    congr 1
    congr 1
    ring
  have hlin : Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) +
      Polynomial.C ((r : ℝ) + 1) * (Polynomial.X - 1) =
      Polynomial.C ((r : ℝ) - 2) + Polynomial.C (3 * (r : ℝ)) * Polynomial.X := by
    have hc0 : Polynomial.C (2 * (r : ℝ) - 1) - Polynomial.C ((r : ℝ) + 1) =
        Polynomial.C ((r : ℝ) - 2) := by
      rw [← Polynomial.C_sub]
      congr 1
      ring
    have hc1 : Polynomial.C (2 * (r : ℝ) - 1) + Polynomial.C ((r : ℝ) + 1) =
        Polynomial.C (3 * (r : ℝ)) := by
      rw [← Polynomial.C_add]
      congr 1
      ring
    calc
      Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) +
          Polynomial.C ((r : ℝ) + 1) * (Polynomial.X - 1)
        = (Polynomial.C (2 * (r : ℝ) - 1) - Polynomial.C ((r : ℝ) + 1)) +
            (Polynomial.C (2 * (r : ℝ) - 1) + Polynomial.C ((r : ℝ) + 1)) *
              Polynomial.X := by ring
      _ = _ := by rw [hc0, hc1]
  rw [h1, mul_add] at hd
  calc
    Polynomial.C (2 * (r : ℝ) + 2) * Polynomial.X * Polynomial.derivative (narayanaPoly r)
      = Polynomial.C ((r : ℝ) - 1) * (Polynomial.C ((r : ℝ) + 1) * narayanaPoly r) +
          Polynomial.C ((r : ℝ) + 1) *
            (Polynomial.C ((r : ℝ) - 1) * (Polynomial.X - 1) * narayanaPoly (r - 1)) := by
          rw [hd]; ring
    _ = Polynomial.C ((r : ℝ) - 1) *
            (Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) +
              Polynomial.C ((r : ℝ) + 1) * (Polynomial.X - 1)) *
            narayanaPoly (r - 1) -
          (Polynomial.C ((r : ℝ) - 1) * Polynomial.C ((r : ℝ) - 2)) *
            (1 - Polynomial.X) ^ 2 * narayanaPoly (r - 2) := by
          rw [hrec]; ring
    _ = _ := by rw [hlin, ← Polynomial.C_mul]

/-- First-order derivative recurrence for `\mathcal{N}'_r(z)` in terms of `\mathcal{N}_{r-1}(z)`
and `\mathcal{N}_{r-2}(z)` at `z ≠ 0` over `ℝ` (`3 ≤ r`). -/
theorem derivative_narayanaPoly_eval_eq_of_three_le {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : z ≠ 0) :
    (Polynomial.derivative (narayanaPoly r)).eval z =
      ((r : ℝ) - 1) / (2 * (r : ℝ) + 2) * (((r : ℝ) - 2 + 3 * (r : ℝ) * z) / z) *
          (narayanaPoly (r - 1)).eval z -
        ((r : ℝ) - 1) * ((r : ℝ) - 2) / (2 * (r : ℝ) + 2) * ((1 - z) ^ 2 / z) *
          (narayanaPoly (r - 2)).eval z := by
  have h := congrArg (Polynomial.eval z) (two_mul_add_two_mul_X_mul_derivative_narayanaPoly hr)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] at h
  have hr2 : 2 * (r : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  linear_combination h

/-- First-order analytic derivative recurrence for `t ↦ (narayanaPoly r).eval t` at `z ≠ 0`
over `ℝ` (`3 ≤ r`). -/
theorem deriv_narayanaPoly_eq_of_three_le {r : ℕ} (hr : 3 ≤ r) {z : ℝ} (hz : z ≠ 0) :
    deriv (fun t : ℝ ↦ (narayanaPoly r).eval t) z =
      ((r : ℝ) - 1) / (2 * (r : ℝ) + 2) * (((r : ℝ) - 2 + 3 * (r : ℝ) * z) / z) *
          (narayanaPoly (r - 1)).eval z -
        ((r : ℝ) - 1) * ((r : ℝ) - 2) / (2 * (r : ℝ) + 2) * ((1 - z) ^ 2 / z) *
          (narayanaPoly (r - 2)).eval z := by
  rw [Polynomial.deriv]
  exact derivative_narayanaPoly_eval_eq_of_three_le hr hz

/-- First-order analytic derivative recurrence for `t ↦ Polynomial.aeval t (narayanaPoly r)` at
`z ≠ 0` over `ℂ` (`3 ≤ r`). -/
theorem deriv_complex_narayanaPoly_eq_of_three_le {r : ℕ} (hr : 3 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    deriv (fun t : ℂ ↦ Polynomial.aeval t (narayanaPoly r)) z =
      ((r : ℂ) - 1) / (2 * (r : ℂ) + 2) * (((r : ℂ) - 2 + 3 * (r : ℂ) * z) / z) *
          Polynomial.aeval z (narayanaPoly (r - 1)) -
        ((r : ℂ) - 1) * ((r : ℂ) - 2) / (2 * (r : ℂ) + 2) * ((1 - z) ^ 2 / z) *
          Polynomial.aeval z (narayanaPoly (r - 2)) := by
  rw [Polynomial.deriv_aeval]
  have h := congrArg (Polynomial.aeval z) (two_mul_add_two_mul_X_mul_derivative_narayanaPoly hr)
  simp only [map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X,
    Polynomial.aeval_C] at h
  have hr2 : (2 : ℂ) * (r : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * (r : ℝ) + 2).ne'
  push_cast at h
  field_simp
  linear_combination h

/-- Second-order derivative recurrence expressing `\mathcal{N}''_r` in terms of
`\mathcal{N}_{r-1}` and `\mathcal{N}_{r-2}` in `Polynomial ℝ` for `3 ≤ r`. -/
theorem add_one_mul_X_sq_mul_second_derivative_narayanaPoly {r : ℕ} (hr : 3 ≤ r) :
    Polynomial.C ((r : ℝ) + 1) * Polynomial.X ^ 2 *
        Polynomial.derivative (Polynomial.derivative (narayanaPoly r)) =
      Polynomial.C (((r : ℝ) - 1) * ((r : ℝ) - 2)) *
          (Polynomial.C (r : ℝ) * Polynomial.X - 1) * narayanaPoly (r - 1) +
        Polynomial.C (((r : ℝ) - 1) * ((r : ℝ) - 2)) * (1 - Polynomial.X) ^ 2 *
          narayanaPoly (r - 2) := by
  have hrec := add_one_mul_narayanaPoly hr
  have hd := congrArg (fun p : Polynomial ℝ ↦ Polynomial.C ((r : ℝ) + 1) * p)
    (X_sq_mul_second_derivative_narayanaPoly hr)
  have hlin : -Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) +
      Polynomial.C ((r : ℝ) + 1) * (Polynomial.C ((r : ℝ) - 1) * Polynomial.X + 1) =
      Polynomial.C ((r : ℝ) - 2) * (Polynomial.C (r : ℝ) * Polynomial.X - 1) := by
    have hc1 : Polynomial.C ((r : ℝ) + 1) * Polynomial.C ((r : ℝ) - 1) -
        Polynomial.C (2 * (r : ℝ) - 1) =
        Polynomial.C ((r : ℝ) - 2) * Polynomial.C (r : ℝ) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_sub]
      congr 1
      ring
    have hc0 : Polynomial.C ((r : ℝ) + 1) - Polynomial.C (2 * (r : ℝ) - 1) =
        -Polynomial.C ((r : ℝ) - 2) := by
      rw [← Polynomial.C_sub, ← Polynomial.C_neg]
      congr 1
      ring
    calc
      -Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) +
          Polynomial.C ((r : ℝ) + 1) * (Polynomial.C ((r : ℝ) - 1) * Polynomial.X + 1)
        = (Polynomial.C ((r : ℝ) + 1) * Polynomial.C ((r : ℝ) - 1) -
            Polynomial.C (2 * (r : ℝ) - 1)) * Polynomial.X +
            (Polynomial.C ((r : ℝ) + 1) - Polynomial.C (2 * (r : ℝ) - 1)) := by ring
      _ = _ := by rw [hc1, hc0]; ring
  rw [← mul_assoc] at hd
  calc
    Polynomial.C ((r : ℝ) + 1) * Polynomial.X ^ 2 *
        Polynomial.derivative (Polynomial.derivative (narayanaPoly r))
      = -Polynomial.C ((r : ℝ) - 1) * (Polynomial.C ((r : ℝ) + 1) * narayanaPoly r) +
          Polynomial.C ((r : ℝ) + 1) *
            (Polynomial.C (((r : ℝ) - 1) * ((r : ℝ) - 1)) * Polynomial.X +
              Polynomial.C ((r : ℝ) - 1)) * narayanaPoly (r - 1) := by
          rw [hd, show ((r : ℝ) - 1) ^ 2 = ((r : ℝ) - 1) * ((r : ℝ) - 1) by ring]
          ring
    _ = Polynomial.C ((r : ℝ) - 1) *
            (-Polynomial.C (2 * (r : ℝ) - 1) * (1 + Polynomial.X) +
              Polynomial.C ((r : ℝ) + 1) * (Polynomial.C ((r : ℝ) - 1) * Polynomial.X + 1)) *
            narayanaPoly (r - 1) +
          (Polynomial.C ((r : ℝ) - 1) * Polynomial.C ((r : ℝ) - 2)) *
            (1 - Polynomial.X) ^ 2 * narayanaPoly (r - 2) := by
          rw [hrec, Polynomial.C_mul]
          ring
    _ = _ := by rw [hlin, ← mul_assoc, ← Polynomial.C_mul]

/-- Second-order derivative recurrence for `\mathcal{N}''_r(z)` in terms of `\mathcal{N}_{r-1}(z)`
and `\mathcal{N}_{r-2}(z)` at `z ≠ 0` over `ℝ` (`3 ≤ r`). -/
theorem second_derivative_narayanaPoly_eval_eq_of_three_le {r : ℕ} (hr : 3 ≤ r) {z : ℝ}
    (hz : z ≠ 0) :
    (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z =
      ((r : ℝ) - 1) * ((r : ℝ) - 2) / ((r : ℝ) + 1) * (((r : ℝ) * z - 1) / z ^ 2) *
          (narayanaPoly (r - 1)).eval z +
        ((r : ℝ) - 1) * ((r : ℝ) - 2) / ((r : ℝ) + 1) * ((1 - z) ^ 2 / z ^ 2) *
          (narayanaPoly (r - 2)).eval z := by
  have h := congrArg (Polynomial.eval z) (add_one_mul_X_sq_mul_second_derivative_narayanaPoly hr)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C] at h
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  field_simp
  linear_combination h

/-- Second-order iterated analytic derivative recurrence for `t ↦ (narayanaPoly r).eval t` at
`z ≠ 0` over `ℝ` (`3 ≤ r`). -/
theorem iteratedDeriv_two_narayanaPoly_eq_of_three_le {r : ℕ} (hr : 3 ≤ r) {z : ℝ}
    (hz : z ≠ 0) :
    iteratedDeriv 2 (fun t : ℝ ↦ (narayanaPoly r).eval t) z =
      ((r : ℝ) - 1) * ((r : ℝ) - 2) / ((r : ℝ) + 1) * (((r : ℝ) * z - 1) / z ^ 2) *
          (narayanaPoly (r - 1)).eval z +
        ((r : ℝ) - 1) * ((r : ℝ) - 2) / ((r : ℝ) + 1) * ((1 - z) ^ 2 / z ^ 2) *
          (narayanaPoly (r - 2)).eval z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun t : ℝ ↦ (narayanaPoly r).eval t) =
      fun t : ℝ ↦ (Polynomial.derivative (narayanaPoly r)).eval t := by
    ext t
    exact (narayanaPoly r).deriv
  rw [hfn, Polynomial.deriv]
  exact second_derivative_narayanaPoly_eval_eq_of_three_le hr hz

/-- Second-order iterated analytic derivative recurrence for
`t ↦ Polynomial.aeval t (narayanaPoly r)` at `z ≠ 0` over `ℂ` (`3 ≤ r`). -/
theorem iteratedDeriv_two_complex_narayanaPoly_eq_of_three_le {r : ℕ} (hr : 3 ≤ r) {z : ℂ}
    (hz : z ≠ 0) :
    iteratedDeriv 2 (fun t : ℂ ↦ Polynomial.aeval t (narayanaPoly r)) z =
      ((r : ℂ) - 1) * ((r : ℂ) - 2) / ((r : ℂ) + 1) * (((r : ℂ) * z - 1) / z ^ 2) *
          Polynomial.aeval z (narayanaPoly (r - 1)) +
        ((r : ℂ) - 1) * ((r : ℂ) - 2) / ((r : ℂ) + 1) * ((1 - z) ^ 2 / z ^ 2) *
          Polynomial.aeval z (narayanaPoly (r - 2)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfn : deriv (fun t : ℂ ↦ Polynomial.aeval t (narayanaPoly r)) =
      fun t : ℂ ↦ Polynomial.aeval t (Polynomial.derivative (narayanaPoly r)) := by
    ext t
    exact (narayanaPoly r).deriv_aeval
  rw [hfn, Polynomial.deriv_aeval]
  have h := congrArg (Polynomial.aeval z) (add_one_mul_X_sq_mul_second_derivative_narayanaPoly hr)
  simp only [map_add, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X,
    Polynomial.aeval_C] at h
  have hr1 : (r : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (r : ℝ) + 1).ne'
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  push_cast at h
  field_simp
  linear_combination h

end DerivativeRecurrences

section CatalanSpecializations

private lemma eval_derivative_narayanaPoly (r : ℕ) (z : ℝ) :
    (Polynomial.derivative (narayanaPoly r)).eval z =
      ∑ k ∈ Finset.Icc 1 r,
        ((k : ℝ) - 1) * (Nat.narayanaNumber r k : ℝ) * z ^ (k - 2) := by
  rw [narayanaPoly_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Nat.cast_sub hk1, Nat.cast_one, show k - 1 - 1 = k - 2 by omega]
  ring

private lemma eval_second_derivative_narayanaPoly (r : ℕ) (z : ℝ) :
    (Polynomial.derivative (Polynomial.derivative (narayanaPoly r))).eval z =
      ∑ k ∈ Finset.Icc 1 r,
        ((k : ℝ) - 1) * ((k : ℝ) - 2) * (Nat.narayanaNumber r k : ℝ) * z ^ (k - 3) := by
  rw [narayanaPoly_def, map_sum, map_sum, ← Polynomial.coe_evalRingHom, map_sum,
    Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rcases eq_or_ne k 1 with rfl | hk2
  · simp
  · have hk2' : 2 ≤ k := by omega
    rw [show k - 1 - 1 = k - 2 by omega, show k - 2 - 1 = k - 3 by omega,
      Nat.cast_sub hk1, Nat.cast_sub hk2']
    norm_num
    ring

/-- Real-cast Catalan ratio recurrence `C_r = \frac{4r - 2}{r + 1} C_{r - 1}` for `1 ≤ r`. -/
theorem catalan_cast_recurrence {r : ℕ} (hr : 1 ≤ r) :
    (catalan r : ℝ) = (4 * (r : ℝ) - 2) / ((r : ℝ) + 1) * (catalan (r - 1) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel]
  have hcat : ((m + 2 : ℕ) : ℝ) * (catalan (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (catalan m : ℝ) := by
    exact_mod_cast Nat.add_two_mul_catalan_succ m
  have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
  push_cast at hcat ⊢
  field_simp
  linear_combination hcat

/-- Specialization of the `r`-th Narayana polynomial at `z = 1`: `\mathcal{N}_r(1) = C_r`
for `1 ≤ r`. -/
theorem narayanaPoly_eval_one_eq_catalan {r : ℕ} (hr : 1 ≤ r) :
    (narayanaPoly r).eval 1 = (catalan r : ℝ) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 1 with rfl | hr1
    · simp
    rcases eq_or_ne r 2 with rfl | hr2
    · simp [catalan_two]
      norm_num
    · have hr3 : 3 ≤ r := by omega
      have hrec := narayanaPoly_eval_three_term_recurrence hr3 1
      rw [ih (r - 1) (by omega) (by omega), ih (r - 2) (by omega) (by omega)] at hrec
      rw [catalan_cast_recurrence hr]
      linear_combination hrec

/-- Row sum of Narayana numbers: `\sum_{k=1}^r N(r, k) = C_r` for `1 ≤ r`. -/
theorem sum_narayanaNumber_eq_catalan {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r, Nat.narayanaNumber r k = catalan r := by
  apply Nat.cast_injective (R := ℝ)
  have h := eval_narayanaPoly r 1
  simp only [one_pow, mul_one, ← Nat.cast_sum] at h
  rw [← h, narayanaPoly_eval_one_eq_catalan hr]

/-- First-moment Narayana sum at `z = 1`:
`\sum_{k=1}^r (k - 1) N(r, k) = \frac{r - 1}{2} C_r` for `1 ≤ r`. -/
theorem sum_sub_one_mul_narayanaNumber {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (Nat.narayanaNumber r k : ℝ) =
      ((r : ℝ) - 1) / 2 * (catalan r : ℝ) := by
  have heval := eval_derivative_narayanaPoly r 1
  simp only [one_pow, mul_one] at heval
  rw [← heval]
  rcases eq_or_ne r 1 with rfl | hr1
  · simp
  rcases eq_or_ne r 2 with rfl | hr2
  · simp [catalan_two]
    norm_num
  · have hr3 : 3 ≤ r := by omega
    rw [derivative_narayanaPoly_eval_eq hr3 (by norm_num : (1 : ℝ) ≠ 0),
      narayanaPoly_eval_one_eq_catalan hr]
    ring

/-- Natural-number form of the first-moment Narayana sum at `z = 1`:
`2 \sum_{k=1}^r (k - 1) N(r, k) = (r - 1) C_r` for `1 ≤ r`. -/
theorem two_mul_sum_sub_one_mul_narayanaNumber {r : ℕ} (hr : 1 ≤ r) :
    2 * ∑ k ∈ Finset.Icc 1 r, (k - 1) * Nat.narayanaNumber r k = (r - 1) * catalan r := by
  apply Nat.cast_injective (R := ℝ)
  have h := sum_sub_one_mul_narayanaNumber hr
  have hcast : (∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (Nat.narayanaNumber r k : ℝ)) =
      ((∑ k ∈ Finset.Icc 1 r, (k - 1) * Nat.narayanaNumber r k : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]
  rw [Nat.cast_mul, Nat.cast_ofNat, ← hcast, h, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one]
  ring

/-- Second factorial moment Narayana sum at `z = 1`:
`\sum_{k=1}^r (k - 1)(k - 2) N(r, k) = -(r - 1) C_r + r(r - 1) C_{r - 1}` for `1 ≤ r`. -/
theorem sum_sub_one_mul_sub_two_mul_narayanaNumber {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * ((k : ℝ) - 2) * (Nat.narayanaNumber r k : ℝ) =
      -((r : ℝ) - 1) * (catalan r : ℝ) +
        (r : ℝ) * ((r : ℝ) - 1) * (catalan (r - 1) : ℝ) := by
  have heval := eval_second_derivative_narayanaPoly r 1
  simp only [one_pow, mul_one] at heval
  rw [← heval]
  rcases eq_or_ne r 1 with rfl | hr1
  · simp
  rcases eq_or_ne r 2 with rfl | hr2
  · simp [catalan_two]
    norm_num
  · have hr3 : 3 ≤ r := by omega
    rw [second_derivative_narayanaPoly_eval_eq hr3 (by norm_num : (1 : ℝ) ≠ 0),
      narayanaPoly_eval_one_eq_catalan hr,
      narayanaPoly_eval_one_eq_catalan (by omega : 1 ≤ r - 1)]
    ring

end CatalanSpecializations

section SchroderSpecializations

private lemma powerSeries_derivative_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.derivative (f * g) =
      f * PowerSeries.derivative g + PowerSeries.derivative f * g := by
  refine PowerSeries.ext fun n ↦ ?_
  simp only [map_add, PowerSeries.coeff_derivative]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b g), Finset.sum_mul]
  have hsplit : (∑ k ∈ Finset.range (n + 1).succ,
      PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g * ((n : R) + 1)) =
      (∑ k ∈ Finset.range (n + 1).succ,
        PowerSeries.coeff k f *
          (PowerSeries.coeff (n + 1 - k) g * (((n + 1 - k : ℕ) : R)))) +
      (∑ k ∈ Finset.range (n + 1).succ,
        (PowerSeries.coeff k f * ((k : ℕ) : R)) * PowerSeries.coeff (n + 1 - k) g) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n : R) + 1) = ((k : ℕ) : R) + ((n + 1 - k : ℕ) : R) := by
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_sub_cancel' hk']
    rw [hcast]
    ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ _ (n + 1), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a f * PowerSeries.coeff b (PowerSeries.derivative g))]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, PowerSeries.coeff_derivative]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, Nat.cast_add, Nat.cast_one]
  · rw [Finset.sum_range_succ' _ (n + 1), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (PowerSeries.derivative f) * PowerSeries.coeff b g)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, PowerSeries.coeff_derivative]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - (k + 1) = n - k by omega, Nat.cast_add, Nat.cast_one]

private noncomputable def largeSchroderSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (Nat.largeSchroder n : ℝ)

private lemma coeff_largeSchroderSeries (n : ℕ) :
    PowerSeries.coeff n largeSchroderSeries = (Nat.largeSchroder n : ℝ) :=
  PowerSeries.coeff_mk n _

private lemma largeSchroderSeries_eq :
    largeSchroderSeries =
      1 + PowerSeries.X * largeSchroderSeries + PowerSeries.X * largeSchroderSeries ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    simp [coeff_largeSchroderSeries]
  | succ m =>
    rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right m.succ_ne_zero, zero_add,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, coeff_largeSchroderSeries,
      coeff_largeSchroderSeries, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a largeSchroderSeries *
          PowerSeries.coeff b largeSchroderSeries),
      Nat.largeSchroder_succ]
    simp only [coeff_largeSchroderSeries, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
    congr 1
    rw [← Finset.Iio_add_one_eq_Iic, Nat.Iio_eq_range]
    rfl

private noncomputable def schroderM : PowerSeries ℝ :=
  2 * PowerSeries.X * largeSchroderSeries + PowerSeries.X - 1

private lemma coeff_schroderM_one : PowerSeries.coeff 1 schroderM = 3 := by
  rw [schroderM, map_sub, map_add, mul_assoc, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_succ_X_mul, coeff_largeSchroderSeries, Nat.largeSchroder_zero,
    PowerSeries.coeff_one_X, PowerSeries.coeff_one, ite_eq_right one_ne_zero]
  norm_num

private lemma coeff_schroderM_add_two (k : ℕ) :
    PowerSeries.coeff (k + 2) schroderM = 2 * (Nat.largeSchroder (k + 1) : ℝ) := by
  rw [schroderM, map_sub, map_add, mul_assoc, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_succ_X_mul, coeff_largeSchroderSeries, PowerSeries.coeff_X,
    ite_eq_right (by omega : k + 2 ≠ 1), PowerSeries.coeff_one,
    ite_eq_right (by omega : k + 2 ≠ 0)]
  ring

private lemma schroderM_sq :
    schroderM ^ 2 = PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1 := by
  have hL := largeSchroderSeries_eq
  have hdiff : schroderM ^ 2 - (PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1) =
      4 * PowerSeries.X *
        (PowerSeries.X * largeSchroderSeries ^ 2 + PowerSeries.X * largeSchroderSeries + 1 -
          largeSchroderSeries) := by
    rw [schroderM]
    ring
  have hzero : PowerSeries.X * largeSchroderSeries ^ 2 + PowerSeries.X * largeSchroderSeries + 1 -
      largeSchroderSeries = 0 := by
    linear_combination -hL
  rw [hzero, mul_zero, sub_eq_zero] at hdiff
  exact hdiff

private lemma derivative_schroder_quad :
    PowerSeries.derivative (PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1 : PowerSeries ℝ) =
      2 * (PowerSeries.X - 3) := by
  rw [map_add, map_sub, PowerSeries.derivative_one, add_zero, sq, powerSeries_derivative_mul,
    PowerSeries.derivative_X, one_mul, mul_one,
    show (6 : PowerSeries ℝ) = PowerSeries.C 6 from rfl,
    powerSeries_derivative_mul, PowerSeries.derivative_C, zero_mul, add_zero,
    PowerSeries.derivative_X, mul_one]
  change PowerSeries.X + PowerSeries.X - PowerSeries.C 6 =
    PowerSeries.C 2 * (PowerSeries.X - PowerSeries.C 3)
  simp only [map_ofNat]
  ring

private lemma schroder_first_ode :
    (PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1) * PowerSeries.derivative schroderM =
      (PowerSeries.X - 3) * schroderM := by
  have hderiv : PowerSeries.derivative (schroderM ^ 2) =
      PowerSeries.derivative (PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1) := by
    rw [schroderM_sq]
  rw [sq, powerSeries_derivative_mul, derivative_schroder_quad] at hderiv
  have hmul : 2 * (PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1) * PowerSeries.derivative schroderM =
      2 * ((PowerSeries.X - 3) * schroderM) := by
    rw [← schroderM_sq]
    calc
      2 * schroderM ^ 2 * PowerSeries.derivative schroderM
        = schroderM * (schroderM * PowerSeries.derivative schroderM +
            PowerSeries.derivative schroderM * schroderM) := by ring
      _ = schroderM * (2 * (PowerSeries.X - 3)) := by rw [hderiv]
      _ = 2 * ((PowerSeries.X - 3) * schroderM) := by ring
  refine PowerSeries.ext fun n ↦ ?_
  have h := congrArg (PowerSeries.coeff n) hmul
  rw [mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

private lemma schroder_second_ode :
    (PowerSeries.X ^ 2 - 6 * PowerSeries.X + 1) *
        PowerSeries.derivative (PowerSeries.derivative schroderM) +
      (PowerSeries.X - 3) * PowerSeries.derivative schroderM - schroderM = 0 := by
  have hderiv := congrArg PowerSeries.derivative schroder_first_ode
  rw [powerSeries_derivative_mul, powerSeries_derivative_mul, derivative_schroder_quad] at hderiv
  have hL : PowerSeries.derivative (PowerSeries.X - 3 : PowerSeries ℝ) = 1 := by
    rw [map_sub, PowerSeries.derivative_X, show (3 : PowerSeries ℝ) = PowerSeries.C 3 from rfl,
      PowerSeries.derivative_C, sub_zero]
  rw [hL, one_mul] at hderiv
  linear_combination hderiv

/-- Three-term recurrence for the large Schröder numbers `Nat.largeSchroder r` (`2 ≤ r`):
`L_r = \frac{3(2r - 1)}{r + 1} L_{r - 1} - \frac{r - 2}{r + 1} L_{r - 2}`. -/
theorem largeSchroder_three_term_recurrence {r : ℕ} (hr : 2 ≤ r) :
    (Nat.largeSchroder r : ℝ) =
      3 * (2 * (r : ℝ) - 1) / ((r : ℝ) + 1) * (Nat.largeSchroder (r - 1) : ℝ) -
        ((r : ℝ) - 2) / ((r : ℝ) + 1) * (Nat.largeSchroder (r - 2) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  set d1 := PowerSeries.derivative schroderM
  set d2 := PowerSeries.derivative d1
  have hode : PowerSeries.X ^ 2 * d2 - 6 * (PowerSeries.X * d2) + d2 +
      (PowerSeries.X * d1 - schroderM) - 3 * d1 = 0 := by
    linear_combination schroder_second_ode
  have hc := congrArg (PowerSeries.coeff (m + 1)) hode
  simp only [map_sub, map_add, map_zero] at hc
  have hd2_m1 : PowerSeries.coeff (m + 1) d2 =
      2 * ((m : ℝ) + 2) * ((m : ℝ) + 3) * (Nat.largeSchroder (m + 2) : ℝ) := by
    rw [show d2 = PowerSeries.derivative d1 by rfl, PowerSeries.coeff_derivative,
      show d1 = PowerSeries.derivative schroderM by rfl, PowerSeries.coeff_derivative,
      coeff_schroderM_add_two (m + 1)]
    push_cast
    ring
  have h6x_d2 : PowerSeries.coeff (m + 1) (6 * (PowerSeries.X * d2)) =
      12 * ((m : ℝ) + 1) * ((m : ℝ) + 2) * (Nat.largeSchroder (m + 1) : ℝ) := by
    rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
      show d2 = PowerSeries.derivative d1 by rfl, PowerSeries.coeff_derivative,
      show d1 = PowerSeries.derivative schroderM by rfl, PowerSeries.coeff_derivative,
      coeff_schroderM_add_two m]
    push_cast
    ring
  have h3_d1 : PowerSeries.coeff (m + 1) (3 * d1) =
      6 * ((m : ℝ) + 2) * (Nat.largeSchroder (m + 1) : ℝ) := by
    rw [PowerSeries.coeff_ofNat_mul, show d1 = PowerSeries.derivative schroderM by rfl,
      PowerSeries.coeff_derivative, coeff_schroderM_add_two m]
    push_cast
    ring
  have hx2_d2 : PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * d2) =
      2 * (m : ℝ) * ((m : ℝ) + 1) * (Nat.largeSchroder m : ℝ) := by
    rw [PowerSeries.coeff_X_pow_mul']
    cases m with
    | zero => simp
    | succ k =>
      simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
        show k + 1 + 1 - 2 = k by omega]
      rw [show d2 = PowerSeries.derivative d1 by rfl, PowerSeries.coeff_derivative,
        show d1 = PowerSeries.derivative schroderM by rfl, PowerSeries.coeff_derivative,
        coeff_schroderM_add_two k]
      push_cast
      ring
  have hxd1_sub : PowerSeries.coeff (m + 1) (PowerSeries.X * d1) -
      PowerSeries.coeff (m + 1) schroderM =
      2 * (m : ℝ) * (Nat.largeSchroder m : ℝ) := by
    rw [PowerSeries.coeff_succ_X_mul,
      show d1 = PowerSeries.derivative schroderM by rfl, PowerSeries.coeff_derivative]
    cases m with
    | zero =>
      simp only [zero_add, mul_one, Nat.cast_zero, mul_zero, zero_mul]
      rw [coeff_schroderM_one, sub_self]
    | succ k =>
      rw [show k + 1 + 1 = k + 2 by omega, coeff_schroderM_add_two k]
      push_cast
      ring
  rw [hx2_d2, h6x_d2, hd2_m1, hxd1_sub, h3_d1] at hc
  have hfac : 2 * ((m : ℝ) + 2) *
      (((m : ℝ) + 3) * (Nat.largeSchroder (m + 2) : ℝ) -
        3 * (2 * (m : ℝ) + 3) * (Nat.largeSchroder (m + 1) : ℝ) +
        (m : ℝ) * (Nat.largeSchroder m : ℝ)) = 0 := by
    linear_combination hc
  have hnz : 2 * ((m : ℝ) + 2) ≠ 0 := by positivity
  have hlin : ((m : ℝ) + 3) * (Nat.largeSchroder (m + 2) : ℝ) -
      3 * (2 * (m : ℝ) + 3) * (Nat.largeSchroder (m + 1) : ℝ) +
      (m : ℝ) * (Nat.largeSchroder m : ℝ) = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hnz
  have hm2 : ((m + 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination hlin

/-- Specialization of `narayanaPoly r` at `z = 2` in terms of large Schröder numbers:
`2 \mathcal{N}_r(2) = L_r` for `1 ≤ r`. -/
theorem two_mul_narayanaPoly_eval_two_eq_largeSchroder {r : ℕ} (hr : 1 ≤ r) :
    2 * (narayanaPoly r).eval 2 = (Nat.largeSchroder r : ℝ) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_ne r 1 with rfl | hr1
    · simp
    rcases eq_or_ne r 2 with rfl | hr2
    · simp
      norm_num
    · have hr3 : 3 ≤ r := by omega
      have hrec := narayanaPoly_eval_three_term_recurrence hr3 2
      have hsch := largeSchroder_three_term_recurrence (by omega : 2 ≤ r)
      have ih1 := ih (r - 1) (by omega) (by omega)
      have ih2 := ih (r - 2) (by omega) (by omega)
      linear_combination 2 * hrec + (2 * (r : ℝ) - 1) / ((r : ℝ) + 1) * 3 * ih1 -
        ((r : ℝ) - 2) / ((r : ℝ) + 1) * ih2 - hsch

/-- Specialization of `narayanaPoly r` at `z = 2` in terms of small Schröder numbers:
`\mathcal{N}_r(2) = S_{r + 1}` for `1 ≤ r`. -/
theorem narayanaPoly_eval_two_eq_smallSchroder_succ {r : ℕ} (hr : 1 ≤ r) :
    (narayanaPoly r).eval 2 = (Nat.smallSchroder (r + 1) : ℝ) := by
  have hsm : (2 : ℝ) * (Nat.smallSchroder (r + 1) : ℝ) = (Nat.largeSchroder r : ℝ) := by
    exact_mod_cast Nat.two_mul_smallSchroder_succ (by omega : r ≠ 0)
  linarith [two_mul_narayanaPoly_eval_two_eq_largeSchroder hr]

/-- For every `r ≥ 1`, `\mathcal{N}_r(2) = \sum_{k=1}^r N(r, k) 2^{k - 1}` is an odd natural
number. -/
theorem odd_sum_narayanaNumber_mul_two_pow {r : ℕ} (hr : 1 ≤ r) :
    Odd (∑ k ∈ Finset.Icc 1 r, Nat.narayanaNumber r k * 2 ^ (k - 1)) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1)]
  simp only [Nat.narayanaNumber_one hr, Nat.sub_self, pow_zero, mul_one]
  have heven : Even (∑ k ∈ Finset.Ico 2 (r + 1), Nat.narayanaNumber r k * 2 ^ (k - 1)) := by
    refine Finset.even_sum _ fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hdvd : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
    exact Even.mul_left (even_iff_two_dvd.mpr hdvd) _
  exact Odd.add_even odd_one heven

/-- Erratum counterexample: for every `r ≥ 1`, `(1 / 2) * \mathcal{N}_r(2)` is never an integer. -/
theorem erratum_half_narayanaPoly_eval_two_ne_int {r : ℕ} (hr : 1 ≤ r) (m : ℤ) :
    (1 / 2 : ℝ) * (narayanaPoly r).eval 2 ≠ (m : ℝ) := by
  intro hm
  set S : ℕ := ∑ k ∈ Finset.Icc 1 r, Nat.narayanaNumber r k * 2 ^ (k - 1)
  have hS : (narayanaPoly r).eval 2 = (S : ℝ) := by
    rw [eval_narayanaPoly]
    simp [S]
  have h2m : (S : ℝ) = 2 * (m : ℝ) := by
    linarith
  have h2mz : (S : ℤ) = 2 * m := by
    exact_mod_cast h2m
  have hevS : Even S := (Int.even_natCast (n := S)).mp ⟨m, by omega⟩
  exact Nat.not_even_iff_odd.mpr (odd_sum_narayanaNumber_mul_two_pow hr) hevS

/-- Erratum counterexample: for every `r ≥ 1` and `k : ℕ`, `(1 / 2) * \mathcal{N}_r(2)` never
equals the large Schröder number `Nat.largeSchroder k`. -/
theorem erratum_half_narayanaPoly_eval_two_ne_largeSchroder {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (1 / 2 : ℝ) * (narayanaPoly r).eval 2 ≠ (Nat.largeSchroder k : ℝ) :=
  erratum_half_narayanaPoly_eval_two_ne_int hr (Nat.largeSchroder k : ℤ)

/-- Repaired first-derivative identity at `z = 2` for large Schröder numbers (`2 ≤ r`):
`\sum_{k=1}^r (k - 1) N(r, k) 2^{k - 2} = \frac{r - 1}{8} (L_r + L_{r - 1})`. -/
theorem sum_sub_one_mul_narayanaNumber_mul_two_pow {r : ℕ} (hr : 2 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r, ((k : ℝ) - 1) * (Nat.narayanaNumber r k : ℝ) * 2 ^ (k - 2) =
      ((r : ℝ) - 1) / 8 * ((Nat.largeSchroder r : ℝ) + (Nat.largeSchroder (r - 1) : ℝ)) := by
  rw [← eval_derivative_narayanaPoly r 2]
  rcases eq_or_ne r 2 with rfl | hr2
  · simp
    norm_num
  · have hr3 : 3 ≤ r := by omega
    rw [derivative_narayanaPoly_eval_eq hr3 (by norm_num : (2 : ℝ) ≠ 0)]
    have hL1 := two_mul_narayanaPoly_eval_two_eq_largeSchroder (by omega : 1 ≤ r)
    have hL2 := two_mul_narayanaPoly_eval_two_eq_largeSchroder (by omega : 1 ≤ r - 1)
    linear_combination ((r : ℝ) - 1) / 8 * hL1 + ((r : ℝ) - 1) / 8 * hL2

/-- Non-truncated `k ≥ 2` form of the repaired first-derivative identity at `z = 2` for large
Schröder numbers (`2 ≤ r`). -/
theorem sum_Icc_two_sub_one_mul_narayanaNumber_mul_two_pow {r : ℕ} (hr : 2 ≤ r) :
    ∑ k ∈ Finset.Icc 2 r, ((k : ℝ) - 1) * (Nat.narayanaNumber r k : ℝ) * 2 ^ (k - 2) =
      ((r : ℝ) - 1) / 8 * ((Nat.largeSchroder r : ℝ) + (Nat.largeSchroder (r - 1) : ℝ)) := by
  rw [← sum_sub_one_mul_narayanaNumber_mul_two_pow hr,
    ← Finset.Ico_succ_right_eq_Icc 1 r, ← Finset.Ico_succ_right_eq_Icc 2 r,
    Order.succ_eq_add_one, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1)]
  simp

/-- Integer-exponent (`zpow`) form of the repaired first-derivative identity at `z = 2` for large
Schröder numbers (`2 ≤ r`). -/
theorem sum_sub_one_mul_narayanaNumber_mul_two_zpow {r : ℕ} (hr : 2 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r,
        ((k : ℝ) - 1) * (Nat.narayanaNumber r k : ℝ) * (2 : ℝ) ^ ((k : ℤ) - 2) =
      ((r : ℝ) - 1) / 8 * ((Nat.largeSchroder r : ℝ) + (Nat.largeSchroder (r - 1) : ℝ)) := by
  rw [← sum_sub_one_mul_narayanaNumber_mul_two_pow hr]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rcases eq_or_ne k 1 with rfl | hk2
  · simp
  · have hk2' : 2 ≤ k := by omega
    have hexp : (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]

/-- Repaired second-derivative identity at `z = 2` for large Schröder numbers (`3 ≤ r`):
`\sum_{k=1}^r (k - 1)(k - 2) N(r, k) 2^{k - 3} =
-\frac{r - 1}{8} L_r + \frac{(r - 1)(2r - 1)}{8} L_{r - 1}`. -/
theorem sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow {r : ℕ} (hr : 3 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r,
        ((k : ℝ) - 1) * ((k : ℝ) - 2) * (Nat.narayanaNumber r k : ℝ) * 2 ^ (k - 3) =
      -(((r : ℝ) - 1) / 8) * (Nat.largeSchroder r : ℝ) +
        ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / 8 * (Nat.largeSchroder (r - 1) : ℝ) := by
  rw [← eval_second_derivative_narayanaPoly r 2,
    second_derivative_narayanaPoly_eval_eq hr (by norm_num : (2 : ℝ) ≠ 0)]
  have hL1 := two_mul_narayanaPoly_eval_two_eq_largeSchroder (by omega : 1 ≤ r)
  have hL2 := two_mul_narayanaPoly_eval_two_eq_largeSchroder (by omega : 1 ≤ r - 1)
  linear_combination -(((r : ℝ) - 1) / 8) * hL1 +
    ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / 8 * hL2

/-- Non-truncated `k ≥ 3` form of the repaired second-derivative identity at `z = 2` for large
Schröder numbers (`3 ≤ r`). -/
theorem sum_Icc_three_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow {r : ℕ} (hr : 3 ≤ r) :
    ∑ k ∈ Finset.Icc 3 r,
        ((k : ℝ) - 1) * ((k : ℝ) - 2) * (Nat.narayanaNumber r k : ℝ) * 2 ^ (k - 3) =
      -(((r : ℝ) - 1) / 8) * (Nat.largeSchroder r : ℝ) +
        ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / 8 * (Nat.largeSchroder (r - 1) : ℝ) := by
  rw [← sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow hr,
    ← Finset.Ico_succ_right_eq_Icc 1 r, ← Finset.Ico_succ_right_eq_Icc 3 r,
    Order.succ_eq_add_one, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1),
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < r + 1)]
  norm_num

/-- Integer-exponent (`zpow`) form of the repaired second-derivative identity at `z = 2` for large
Schröder numbers (`3 ≤ r`). -/
theorem sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_zpow {r : ℕ} (hr : 3 ≤ r) :
    ∑ k ∈ Finset.Icc 1 r,
        ((k : ℝ) - 1) * ((k : ℝ) - 2) * (Nat.narayanaNumber r k : ℝ) *
          (2 : ℝ) ^ ((k : ℤ) - 3) =
      -(((r : ℝ) - 1) / 8) * (Nat.largeSchroder r : ℝ) +
        ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) / 8 * (Nat.largeSchroder (r - 1) : ℝ) := by
  rw [← sum_sub_one_mul_sub_two_mul_narayanaNumber_mul_two_pow hr]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rcases eq_or_ne k 1 with rfl | hk2
  · simp
  rcases eq_or_ne k 2 with rfl | hk3
  · norm_num
  · have hk3' : 3 ≤ k := by omega
    have hexp : (k : ℤ) - 3 = ((k - 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]

end SchroderSpecializations

section Witnesses

private lemma integrable_semicircleMeasure_of_continuous' (f : ℝ → ℝ) (hf : Continuous f) :
    MeasureTheory.Integrable f TauCeti.Probability.semicircleMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_semicircleMeasure] with x hx
  exact hC x (Set.Ioo_subset_Icc_self hx)

/-- Explicit integrability of `ω ↦ h (X ω) * X ω` for any real random variable `X` with the
semicircle law and any `C^1` function `h : ℝ → ℝ`. -/
theorem integrable_mul_of_contDiff_semicircle
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    MeasureTheory.Integrable (fun ω ↦ h (X ω) * X ω) P :=
  hX.integrable_fun_comp
    (integrable_semicircleMeasure_of_continuous' (fun x ↦ h x * x)
      (hh.continuous.mul continuous_id))

/-- Explicit integrability of `ω ↦ deriv h (X ω) * (1 - X ω ^ 2)` for any real random variable
`X` with the semicircle law and any `C^1` function `h : ℝ → ℝ`. -/
theorem integrable_deriv_mul_one_sub_sq_of_contDiff_semicircle
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X TauCeti.Probability.semicircleMeasure P)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) :
    MeasureTheory.Integrable (fun ω ↦ deriv h (X ω) * (1 - X ω ^ 2)) P :=
  hX.integrable_fun_comp
    (integrable_semicircleMeasure_of_continuous' (fun x ↦ deriv h x * (1 - x ^ 2))
      ((hh.continuous_deriv le_rfl).mul (continuous_const.sub (continuous_id.pow 2))))

/-- Concrete witness that `TauCeti.Probability.semicircleMeasure` is a probability measure. -/
theorem semicircleMeasure_isProbabilityMeasure :
    MeasureTheory.IsProbabilityMeasure TauCeti.Probability.semicircleMeasure :=
  inferInstance

/-- Concrete witness instantiating the semicircular expectation representation at `r = 3`,
`z = 2`, giving `\mathcal{N}_3(2) = 11`. -/
theorem narayanaPoly_three_eval_two_witness :
    (narayanaPoly 3).eval 2 =
        ∫ x : ℝ, (1 + 2 + 2 * √2 * x) ^ (3 - 1) ∂TauCeti.Probability.semicircleMeasure ∧
      (narayanaPoly 3).eval 2 = 11 := by
  refine ⟨narayanaPoly_eval_eq_integral_semicircleMeasure (by omega : 1 ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 2), ?_⟩
  rw [narayanaPoly_three]
  simp
  norm_num

/-- Concrete witness instantiating the semicircular integration-by-parts identity
`\mathbb{E}[h(X) X] = \frac{1}{3} \mathbb{E}[h'(X)(1 - X^2)]` for `h(x) = x^2` on
`(ℝ, inferInstance, TauCeti.Probability.semicircleMeasure)`. -/
theorem expectation_sq_mul_id_semicircleMeasure_witness :
    ∫ x : ℝ, x ^ 2 * x ∂TauCeti.Probability.semicircleMeasure =
        (1 / 3 : ℝ) *
          ∫ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x * (1 - x ^ 2)
            ∂TauCeti.Probability.semicircleMeasure ∧
      ∫ x : ℝ, x ^ 2 * x ∂TauCeti.Probability.semicircleMeasure = 0 := by
  have hX : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      TauCeti.Probability.semicircleMeasure TauCeti.Probability.semicircleMeasure :=
    ProbabilityTheory.HasLaw.id
  refine ⟨?_, ?_⟩
  · simpa using expectation_mul_eq_third_expectation_deriv hX
      (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ x ^ 2)
  · simpa [show (fun x : ℝ ↦ x ^ 2 * x) = fun x : ℝ ↦ x ^ (2 * 1 + 1) by ext x; ring] using
      TauCeti.Probability.integral_pow_two_mul_add_one_semicircleMeasure 1

/-- Concrete witness instantiating `narayanaPoly_sub_one_add_mul_eq_expectation` on
`(ℝ, inferInstance, TauCeti.Probability.semicircleMeasure)` at `r = 3`, `z = 2`. -/
theorem narayanaPoly_sub_one_add_mul_witness :
    (narayanaPoly 3).eval 2 - (1 + 2) * (narayanaPoly 2).eval 2 =
        2 * √2 * ∫ x : ℝ, (1 + 2 + 2 * √2 * x) ^ (3 - 2) * x
          ∂TauCeti.Probability.semicircleMeasure ∧
      2 * √2 * ∫ x : ℝ, (1 + 2 + 2 * √2 * x) ^ (3 - 2) * x
          ∂TauCeti.Probability.semicircleMeasure = 2 := by
  have hX : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      TauCeti.Probability.semicircleMeasure TauCeti.Probability.semicircleMeasure :=
    ProbabilityTheory.HasLaw.id
  have h := narayanaPoly_sub_one_add_mul_eq_expectation hX (by omega : 2 ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 2)
  simp only [id_eq] at h
  refine ⟨h, ?_⟩
  rw [← h, narayanaPoly_three, narayanaPoly_two]
  simp
  norm_num

/-- Joint concrete witness instantiating all three main identities for `narayanaPoly 3` at `z = 2`
(`\mathcal{N}_3(2) = 11`, `\mathcal{N}'_3(2) = 7`, `\mathcal{N}''_3(2) = 2`). -/
theorem narayanaPoly_main_identities_witness :
    (narayanaPoly 3).eval 2 = 11 ∧
      deriv (fun t : ℝ ↦ (narayanaPoly 3).eval t) 2 = 7 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ (narayanaPoly 3).eval t) 2 = 2 := by
  have hr3 : 3 ≤ 3 := le_rfl
  have hz2 : (2 : ℝ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [narayanaPoly_eval_three_term_recurrence hr3 2]
    simp
    norm_num
  · rw [deriv_narayanaPoly_eq hr3 hz2]
    simp
    norm_num
  · rw [iteratedDeriv_two_narayanaPoly_eq hr3 hz2]
    simp
    norm_num

end Witnesses

end Papers.arxiv_2206_08949
