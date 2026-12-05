module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Odd Chi-Squared Mixture Distributions and Moment Estimation

Lean 4 formalization of the odd-degree central chi-squared mixture model, the nonparametric mean
functional, the unbiasedness and central limit theorem for the sample moment estimator `(X̄ - 1)/2`,
and the Poisson / one-degree noncentral chi-squared specialization from Subsection 5.4
(`\label{subsec:aseff}`) and Subsection 5.2 (Eq. `(19)`, `\label{eq:classical}`) of Ludwig
Baringhaus and Rudolf Grübel, *Discrete mixture representations of parametric distribution
families: geometry and statistics* (`arXiv:2206.11094v1`).

## Main declarations

- **Mixture weights**: `IsPositiveFiniteVarMixWeights`, `isPositiveFiniteVarMixWeights_def`,
  `IsPositiveFiniteVarMixWeights.summable_sq_mul`, `abs_bound_of_nonneg_hasSum`,
  `IsFiniteSupportMixWeights`, `isFiniteSupportMixWeights_def`,
  `isFiniteSupportMixWeights_single`.
- **Odd chi-squared mixture model & moment estimator CLT**:
  `oddChiSqMixtureMeasure`, `oddChiSqMixtureMeasure_def`,
  `isProbabilityMeasure_oddChiSqMixtureMeasure`, `ae_pos_oddChiSqMixtureMeasure`,
  `oddChiSqMixturePDFReal`, `oddChiSqMixturePDFReal_def`, `oddChiSqMixturePDFReal_of_nonpos`,
  `chiSquaredPDFReal_odd_pos`, `chiSquaredPDFReal_odd_eq_doubleFactorial`,
  `chiSquaredPDFReal_odd_recurrence`, `summable_mul_chiSquaredPDFReal`,
  `oddChiSqMixturePDFReal_nonneg`, `oddChiSqMixturePDFReal_pos`,
  `measurable_oddChiSqMixturePDFReal`, `oddChiSqMixtureMeasure_eq_withDensity`,
  `integrable_oddChiSqMixturePDFReal`, `integral_oddChiSqMixturePDFReal`, `oddChiSqModel`,
  `oddChiSqModel_def`, `oddChiSqMeanFunctional`, `oddChiSqMeanFunctional_def`,
  `memLp_id_oddChiSqMixtureMeasure_of_summable`, `oddChiSqMeanFunctional_eq_tsum_of_summable`,
  `oddChiSqMeanFunctional_eq_tsum`, `integral_half_sub_one_eq_meanFunctional`,
  `variance_momentEstimator_oddChiSq`, `tendstoInDistribution_momentEstimator_oddChiSq`.
- **Poisson & noncentral chi-squared specialization**:
  `oddChiSqMixtureMeasure_poisson`, `poisson_isPositiveFiniteVarMixWeights`,
  `oddChiSqMeanFunctional_noncentralChiSquared`, `variance_momentEstimator_noncentralChiSquared`.

## Source correspondence

Source: `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):

- Subsection 5.2, Eq. `(19)` (`\label{eq:classical}`): `oddChiSqMixtureMeasure_poisson`,
  `poisson_isPositiveFiniteVarMixWeights`.
- Subsection 5.4 (`\label{subsec:aseff}`), Eq. `(26)` (`\label{eq:unbiasedreg}`), and Theorem 14
  (`\label{thm:aseff}`): `IsPositiveFiniteVarMixWeights`, `IsFiniteSupportMixWeights`,
  `oddChiSqMixtureMeasure`, `oddChiSqMixturePDFReal`, `oddChiSqModel`, `oddChiSqMeanFunctional`,
  `oddChiSqMeanFunctional_eq_tsum`, `variance_momentEstimator_oddChiSq`,
  `tendstoInDistribution_momentEstimator_oddChiSq`, `poisson_isPositiveFiniteVarMixWeights`,
  `oddChiSqMeanFunctional_noncentralChiSquared`, `variance_momentEstimator_noncentralChiSquared`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_11094

open MeasureTheory ProbabilityTheory Filter Real TauCeti.Probability
open scoped ENNReal NNReal Topology Nat ProbabilityTheory

section MixtureWeights

/-- Positive mixing weights on `ℕ` summing to `1` with finite second moment (`∑ k^2 p_k < ∞`). -/
def IsPositiveFiniteVarMixWeights (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 < p k) ∧ HasSum p 1 ∧ Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k)

/-- Definitional equality for `IsPositiveFiniteVarMixWeights`. -/
lemma isPositiveFiniteVarMixWeights_def (p : ℕ → ℝ) :
    IsPositiveFiniteVarMixWeights p =
      ((∀ k, 0 < p k) ∧ HasSum p 1 ∧ Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k)) := rfl

@[simp, grind =]
theorem isPositiveFiniteVarMixWeights_iff {p : ℕ → ℝ} :
    IsPositiveFiniteVarMixWeights p ↔
      (∀ k, 0 < p k) ∧ HasSum p 1 ∧ Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k) := Iff.rfl

/-- Strict positivity of coordinates of `IsPositiveFiniteVarMixWeights p`. -/
theorem IsPositiveFiniteVarMixWeights.pos {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    (k : ℕ) : 0 < p k := hp.1 k
/-- Nonnegativity of coordinates of `IsPositiveFiniteVarMixWeights p`. -/
theorem IsPositiveFiniteVarMixWeights.nonneg {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    (k : ℕ) : 0 ≤ p k := (hp.1 k).le
/-- Positive finite-variance mixing weights sum to `1`. -/
theorem IsPositiveFiniteVarMixWeights.hasSum {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    HasSum p 1 := hp.2.1
/-- Positive finite-variance mixing weights are summable. -/
theorem IsPositiveFiniteVarMixWeights.summable {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    Summable p := hp.2.1.summable
/-- The sum of positive finite-variance mixing weights equals `1`. -/
theorem IsPositiveFiniteVarMixWeights.tsum_eq_one {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) : ∑' k : ℕ, p k = 1 := hp.2.1.tsum_eq

/-- Positive finite-variance mixing weights have a finite second moment. -/
theorem IsPositiveFiniteVarMixWeights.summable_sq_mul {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k) :=
  hp.2.2

/-- Positive finite-variance mixing weights have a finite first moment. -/
theorem IsPositiveFiniteVarMixWeights.summable_mul {p : ℕ → ℝ}
    (hp : IsPositiveFiniteVarMixWeights p) : Summable (fun k : ℕ ↦ (k : ℝ) * p k) := by
  refine hp.summable_sq_mul.of_nonneg_of_le
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp.nonneg k)) fun k ↦
    mul_le_mul_of_nonneg_right ?_ (hp.nonneg k)
  cases k with
  | zero => simp
  | succ n =>
      have hk1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
      nlinarith

/-- Any nonnegative sequence summing to `1` is uniformly bounded above in absolute value by `1`. -/
lemma abs_bound_of_nonneg_hasSum {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1) :
    ∃ C : ℝ, ∀ k, |p k| ≤ C :=
  ⟨1, fun k ↦ (abs_of_nonneg (hp0 k)).symm ▸
    (hp1.summable.le_tsum k fun j _ ↦ hp0 j).trans_eq hp1.tsum_eq⟩

/-- Nonnegative mixing weights on `ℕ` summing to `1` with finite support (`Θ_d`). -/
def IsFiniteSupportMixWeights (q : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ q k) ∧ HasSum q 1 ∧ (Function.support q).Finite

/-- Definitional equality for `IsFiniteSupportMixWeights`. -/
lemma isFiniteSupportMixWeights_def (q : ℕ → ℝ) :
    IsFiniteSupportMixWeights q =
      ((∀ k, 0 ≤ q k) ∧ HasSum q 1 ∧ (Function.support q).Finite) := rfl

@[simp, grind =]
theorem isFiniteSupportMixWeights_iff {q : ℕ → ℝ} :
    IsFiniteSupportMixWeights q ↔
      (∀ k, 0 ≤ q k) ∧ HasSum q 1 ∧ (Function.support q).Finite := Iff.rfl

/-- Nonnegativity of coordinates of `IsFiniteSupportMixWeights q`. -/
theorem IsFiniteSupportMixWeights.nonneg {q : ℕ → ℝ} (hq : IsFiniteSupportMixWeights q)
    (k : ℕ) : 0 ≤ q k := hq.1 k
/-- Finite-support mixing weights sum to `1`. -/
theorem IsFiniteSupportMixWeights.hasSum {q : ℕ → ℝ} (hq : IsFiniteSupportMixWeights q) :
    HasSum q 1 := hq.2.1
/-- Finite-support mixing weights are summable. -/
theorem IsFiniteSupportMixWeights.summable {q : ℕ → ℝ} (hq : IsFiniteSupportMixWeights q) :
    Summable q := hq.2.1.summable
/-- Finite-support mixing weights have finite support. -/
theorem IsFiniteSupportMixWeights.finite_support {q : ℕ → ℝ} (hq : IsFiniteSupportMixWeights q) :
    (Function.support q).Finite := hq.2.2

/-- Any sequence weighted by finite-support mixing weights is summable. -/
theorem IsFiniteSupportMixWeights.summable_mul {q : ℕ → ℝ} (hq : IsFiniteSupportMixWeights q)
    (f : ℕ → ℝ) : Summable (fun k : ℕ ↦ f k * q k) := by
  refine summable_of_ne_finset_zero (s := hq.finite_support.toFinset) fun k hk ↦ ?_
  have hq0 : q k = 0 := by by_contra hne; exact hk (hq.finite_support.mem_toFinset.mpr hne)
  simp [hq0]

/-- The Dirac unit mass `Pi.single r 1` belongs to `IsFiniteSupportMixWeights`. -/
theorem isFiniteSupportMixWeights_single (r : ℕ) :
    IsFiniteSupportMixWeights (Pi.single r (1 : ℝ)) := by
  refine ⟨fun k ↦ by by_cases hk : k = r <;> simp [hk], ?_, ?_⟩
  · simpa using hasSum_single (f := Pi.single r (1 : ℝ)) r fun b hb ↦ by
      rw [Pi.single_apply, ite_eq_right hb]
  · exact (Set.finite_singleton r).subset fun k hk ↦ by by_contra hne; simp [hne] at hk

end MixtureWeights

section OddChiSqMixture

/-- Mixture of odd-degree central chi-squared distributions `∑' k, p_k χ²_{2k+1}`. -/
noncomputable def oddChiSqMixtureMeasure (p : ℕ → ℝ) : Measure ℝ :=
  Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (p k) • chiSquaredMeasure (2 * k + 1))

/-- Definitional equality for `oddChiSqMixtureMeasure`. -/
lemma oddChiSqMixtureMeasure_def (p : ℕ → ℝ) :
    oddChiSqMixtureMeasure p =
      Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (p k) • chiSquaredMeasure (2 * k + 1)) := rfl

/-- Nonnegative weights summing to `1` yield a probability measure under
`oddChiSqMixtureMeasure`. -/
theorem isProbabilityMeasure_oddChiSqMixtureMeasure {p : ℕ → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1) :
    IsProbabilityMeasure (oddChiSqMixtureMeasure p) := by
  refine ⟨?_⟩
  rw [oddChiSqMixtureMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ, (ENNReal.ofReal (p k) • chiSquaredMeasure (2 * (k : ℝ) + 1)) Set.univ =
      ENNReal.ofReal (p k) := fun k ↦ by
    let _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : (0 : ℝ) ≤ 2 * k + 1)
    simp [smul_apply]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg hp_nonneg hp_sum.summable, hp_sum.tsum_eq, ENNReal.ofReal_one]

/-- Every odd chi-squared mixture measure is carried almost surely by `(0, ∞)`. -/
theorem ae_pos_oddChiSqMixtureMeasure (p : ℕ → ℝ) :
    ∀ᵐ x ∂oddChiSqMixtureMeasure p, 0 < x :=
  (oddChiSqMixtureMeasure_def p ▸ Measure.ae_sum_iff).mpr fun _ ↦
    Measure.ae_smul_measure (ae_pos_chiSquaredMeasure (by positivity)) _

/-- Candidate Lebesgue density `∑' k, p_k f_{2k+1}(x)` of `oddChiSqMixtureMeasure p`. -/
noncomputable def oddChiSqMixturePDFReal (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, p k * chiSquaredPDFReal (2 * k + 1) x

/-- Definitional equality for `oddChiSqMixturePDFReal`. -/
lemma oddChiSqMixturePDFReal_def (p : ℕ → ℝ) (x : ℝ) :
    oddChiSqMixturePDFReal p x = ∑' k : ℕ, p k * chiSquaredPDFReal (2 * k + 1) x := rfl

private lemma chiSquaredPDFReal_odd_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    chiSquaredPDFReal (2 * (k : ℝ) + 1) x = 0 := by
  rcases hx.eq_or_lt with rfl | hx_lt
  · rw [chiSquaredPDFReal_of_nonneg le_rfl]
    have hexp : (2 * (k : ℝ) + 1) / 2 - 1 ≠ 0 := fun h ↦ by
      have h2 : (2 * k + 1 : ℕ) = 2 := by exact_mod_cast (by linarith : (2 * (k : ℝ) + 1) = 2)
      omega
    rw [Real.zero_rpow hexp, zero_mul, zero_div]
  · exact chiSquaredPDFReal_of_neg hx_lt

/-- Below or at `0`, `oddChiSqMixturePDFReal p x` vanishes identically. -/
@[simp]
theorem oddChiSqMixturePDFReal_of_nonpos (p : ℕ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    oddChiSqMixturePDFReal p x = 0 := by
  rw [oddChiSqMixturePDFReal_def]
  simp_rw [chiSquaredPDFReal_odd_of_nonpos _ hx, mul_zero, tsum_zero]

/-- Strict positivity of the odd-degree central chi-squared density `chiSquaredPDFReal (2 * k + 1)`
on `(0, ∞)`. -/
theorem chiSquaredPDFReal_odd_pos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < chiSquaredPDFReal (2 * k + 1) x := by
  rw [chiSquaredPDFReal_eq_gammaPDFReal]
  exact gammaPDFReal_pos (by positivity) one_half_pos hx

private lemma doubleFactorial_two_mul_sub_one_eq (k : ℕ) :
    (if k = 0 then (1 : ℝ) else ((2 * k - 1)‼ : ℝ)) = ((2 * k - 1)‼ : ℝ) := by
  cases k <;> simp [Nat.doubleFactorial]

private lemma doubleFactorial_two_mul_succ_sub_one (k : ℕ) :
    (2 * (k + 1) - 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
  cases k with
  | zero => simp [Nat.doubleFactorial]
  | succ n =>
      rw [show 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 2 by omega,
        show 2 * (n + 1) + 1 = (2 * (n + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]

/-- Exact expression for the odd chi-squared density in terms of `chiSquaredPDFReal 1 x` and
the double factorial `(2 * k - 1)‼` on `(0, ∞)`. -/
theorem chiSquaredPDFReal_odd_eq_doubleFactorial {x : ℝ} (hx : 0 < x) (k : ℕ) :
    chiSquaredPDFReal (2 * k + 1) x =
      (1 / (if k = 0 then (1 : ℝ) else ((2 * k - 1)‼ : ℝ))) * x ^ k * chiSquaredPDFReal 1 x := by
  rw [doubleFactorial_two_mul_sub_one_eq, chiSquaredPDFReal_of_nonneg hx.le,
    chiSquaredPDFReal_of_nonneg hx.le,
    show (2 * (k : ℝ) + 1) / 2 - 1 = (k : ℝ) + ((1 : ℝ) / 2 - 1) by ring,
    show (2 * (k : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by ring, Real.rpow_add hx, Real.rpow_natCast,
    Real.rpow_add two_pos, Real.rpow_natCast, Real.Gamma_nat_add_half k, Real.Gamma_one_half_eq]
  have : ((2 * k - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  have : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have : (2 : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have : √π ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- Three-term recurrence `(2 * k + 1) * f_{2(k+1)+1}(x) = x * f_{2k+1}(x)`. -/
theorem chiSquaredPDFReal_odd_recurrence (k : ℕ) (x : ℝ) :
    (2 * (k : ℝ) + 1) * chiSquaredPDFReal (2 * (k + 1) + 1) x =
      x * chiSquaredPDFReal (2 * k + 1) x := by
  rcases le_or_gt x 0 with hx | hx
  · have h1 : chiSquaredPDFReal (2 * ((k : ℝ) + 1) + 1) x = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using chiSquaredPDFReal_odd_of_nonpos (k + 1) hx
    rw [h1, chiSquaredPDFReal_odd_of_nonpos k hx, mul_zero, mul_zero]
  · have hsucc := chiSquaredPDFReal_odd_eq_doubleFactorial hx (k + 1)
    have hcur := chiSquaredPDFReal_odd_eq_doubleFactorial hx k
    rw [doubleFactorial_two_mul_sub_one_eq] at hsucc hcur
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring] at hsucc
    rw [hsucc, hcur, doubleFactorial_two_mul_succ_sub_one k]; push_cast
    have : ((2 * k - 1)‼ : ℝ) ≠ 0 := by exact_mod_cast (Nat.doubleFactorial_pos _).ne'
    have : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ']; field_simp

private lemma factorial_le_doubleFactorial_two_mul_sub_one : ∀ k : ℕ, k ! ≤ (2 * k - 1)‼
  | 0 => by simp [Nat.doubleFactorial]
  | k + 1 => by
      rw [doubleFactorial_two_mul_succ_sub_one k, Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) (factorial_le_doubleFactorial_two_mul_sub_one k)

/-- For any bounded sequence `p`, `k ↦ p k * chiSquaredPDFReal (2 * k + 1) x` is summable at
every `x : ℝ`. -/
theorem summable_mul_chiSquaredPDFReal {p : ℕ → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C) (x : ℝ) :
    Summable (fun k : ℕ ↦ p k * chiSquaredPDFReal (2 * k + 1) x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact summable_of_ne_finset_zero (s := ∅) fun k _ ↦ by
      rw [chiSquaredPDFReal_odd_of_nonpos k hx, mul_zero]
  · obtain ⟨C, hC⟩ := hp
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine ((Real.summable_pow_div_factorial x).mul_left
        (C * chiSquaredPDFReal 1 x)).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (chiSquaredPDFReal_nonneg (by positivity) x)]
    have hpdf := chiSquaredPDFReal_odd_eq_doubleFactorial hx k
    rw [doubleFactorial_two_mul_sub_one_eq] at hpdf; rw [hpdf]
    have hfac : (k ! : ℝ) ≤ ((2 * k - 1)‼ : ℝ) := by
      exact_mod_cast factorial_le_doubleFactorial_two_mul_sub_one k
    have hinv : (1 / ((2 * k - 1)‼ : ℝ)) * x ^ k ≤ x ^ k / (k ! : ℝ) := by
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (pow_nonneg hx.le k) (by positivity) hfac
    have h1_nn := chiSquaredPDFReal_nonneg zero_le_one x
    have hprod_nn : 0 ≤ (1 / ((2 * k - 1)‼ : ℝ)) * x ^ k * chiSquaredPDFReal 1 x :=
      mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (pow_nonneg hx.le k)) h1_nn
    exact (mul_le_mul (hC k) (mul_le_mul_of_nonneg_right hinv h1_nn)
      hprod_nn hC0).trans_eq (by ring)

/-- Nonnegativity of `oddChiSqMixturePDFReal p x` when all weights `p k` are nonnegative. -/
theorem oddChiSqMixturePDFReal_nonneg {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (x : ℝ) :
    0 ≤ oddChiSqMixturePDFReal p x :=
  tsum_nonneg fun k ↦ mul_nonneg (hp k) (chiSquaredPDFReal_nonneg (by positivity) x)

/-- Strict positivity of `oddChiSqMixturePDFReal p x` on `(0, ∞)` when
`IsPositiveFiniteVarMixWeights p`. -/
theorem oddChiSqMixturePDFReal_pos {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    {x : ℝ} (hx : 0 < x) : 0 < oddChiSqMixturePDFReal p x := by
  have hsum := summable_mul_chiSquaredPDFReal (abs_bound_of_nonneg_hasSum hp.nonneg hp.hasSum) x
  refine hsum.tsum_pos
    (fun k ↦ mul_nonneg (hp.nonneg k) (chiSquaredPDFReal_nonneg (by positivity) x)) 0 ?_
  exact mul_pos (hp.pos 0) (chiSquaredPDFReal_odd_pos 0 hx)

/-- Measurability of `oddChiSqMixturePDFReal p` for any bounded sequence `p`. -/
@[fun_prop]
theorem measurable_oddChiSqMixturePDFReal {p : ℕ → ℝ} (hp : ∃ C : ℝ, ∀ k, |p k| ≤ C) :
    Measurable (oddChiSqMixturePDFReal p) :=
  measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ k ∈ Finset.range N, p k * chiSquaredPDFReal (2 * k + 1) x)
    (fun _ ↦ Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (measurable_chiSquaredPDFReal _))
    (tendsto_pi_nhds.mpr fun x ↦ (summable_mul_chiSquaredPDFReal hp x).hasSum.tendsto_sum_nat)

/-- Presentation of `oddChiSqMixtureMeasure p` as a Lebesgue density measure. -/
theorem oddChiSqMixtureMeasure_eq_withDensity {p : ℕ → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : Summable p) :
    oddChiSqMixtureMeasure p =
      volume.withDensity (fun x ↦ ENNReal.ofReal (oddChiSqMixturePDFReal p x)) := by
  have hb : ∃ C : ℝ, ∀ k, |p k| ≤ C := ⟨∑' k, p k, fun k ↦
    (abs_of_nonneg (hp_nonneg k)).symm ▸ hp_sum.le_tsum k fun j _ ↦ hp_nonneg j⟩
  have hfun : (fun x ↦ ENNReal.ofReal (oddChiSqMixturePDFReal p x)) =
      ∑' k : ℕ, ENNReal.ofReal (p k) • chiSquaredPDF (2 * k + 1) := by
    ext x; rw [Pi.tsum_apply (Pi.summable.2 fun _ ↦ CompleteLattice.summable)]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [oddChiSqMixturePDFReal_def, ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (hp_nonneg k) (chiSquaredPDFReal_nonneg (by positivity) x))
        (summable_mul_chiSquaredPDFReal hb x)]
    exact tsum_congr fun k ↦ by rw [ENNReal.ofReal_mul (hp_nonneg k), chiSquaredPDF_eq_ofReal]
  rw [oddChiSqMixtureMeasure_def, hfun,
    withDensity_tsum fun k : ℕ ↦ (measurable_chiSquaredPDF _).const_smul _]
  exact congrArg Measure.sum (funext fun k ↦ by
    rw [withDensity_smul _ (measurable_chiSquaredPDF _),
      ← chiSquaredMeasure_eq_withDensity (by positivity)])

/-- Lebesgue integrability of the mixture density `oddChiSqMixturePDFReal p` for nonnegative weights
summing to `1`. -/
lemma integrable_oddChiSqMixturePDFReal {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) : Integrable (oddChiSqMixturePDFReal p) := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp0 hp1
  exact integrable_of_eq_withDensity (oddChiSqMixtureMeasure_eq_withDensity hp0 hp1.summable)
    (measurable_oddChiSqMixturePDFReal (abs_bound_of_nonneg_hasSum hp0 hp1)).aemeasurable
    (ae_of_all _ (oddChiSqMixturePDFReal_nonneg hp0))

/-- Normalization of the mixture density `oddChiSqMixturePDFReal p`: its Lebesgue integral equals
`1`. -/
lemma integral_oddChiSqMixturePDFReal {p : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : HasSum p 1) : ∫ x, oddChiSqMixturePDFReal p x = 1 := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp0 hp1
  have h := integral_withDensity_ofReal (μ := (volume : Measure ℝ))
    (measurable_oddChiSqMixturePDFReal (abs_bound_of_nonneg_hasSum hp0 hp1)).aemeasurable
    (ae_of_all _ (oddChiSqMixturePDFReal_nonneg hp0)) (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h
  rw [← oddChiSqMixtureMeasure_eq_withDensity hp0 hp1.summable] at h
  simpa [probReal_univ] using h.symm

/-- The nonparametric regular model $\mathcal{P}_0$ of odd chi-squared mixtures with strictly
positive weights of finite variance. -/
def oddChiSqModel : Set (Measure ℝ) :=
  {P | ∃ p, IsPositiveFiniteVarMixWeights p ∧ P = oddChiSqMixtureMeasure p}

/-- Definitional equality for `oddChiSqModel`. -/
lemma oddChiSqModel_def :
    oddChiSqModel =
      {P | ∃ p, IsPositiveFiniteVarMixWeights p ∧ P = oddChiSqMixtureMeasure p} := rfl

@[simp, grind =]
theorem mem_oddChiSqModel_iff {P : Measure ℝ} :
    P ∈ oddChiSqModel ↔ ∃ p, IsPositiveFiniteVarMixWeights p ∧ P = oddChiSqMixtureMeasure p :=
  Iff.rfl

/-- The mean functional $\kappa(P) = (\int x\,\mathrm{d}P - 1) / 2$ on probability measures on
`ℝ`. -/
noncomputable def oddChiSqMeanFunctional (P : Measure ℝ) : ℝ := (∫ x, x ∂P - 1) / 2

/-- Definitional equality for `oddChiSqMeanFunctional`. -/
lemma oddChiSqMeanFunctional_def (P : Measure ℝ) :
    oddChiSqMeanFunctional P = (∫ x, x ∂P - 1) / 2 := rfl

private lemma integral_sq_chiSquaredMeasure_odd (k : ℕ) :
    ∫ x : ℝ, x ^ 2 ∂chiSquaredMeasure (2 * (k : ℝ) + 1) = 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 3 := by
  rw [chiSquaredMeasure_eq_gammaMeasure (by positivity),
    integral_sq_gammaMeasure (by positivity) one_half_pos]; ring

/-- Square-integrability of the coordinate map under `oddChiSqMixtureMeasure p` when the mixing
weights have a finite second moment. -/
lemma memLp_id_oddChiSqMixtureMeasure_of_summable {p : ℕ → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hp2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k)) :
    MemLp (fun x : ℝ ↦ x) 2 (oddChiSqMixtureMeasure p) := by
  have hp1 : Summable (fun k : ℕ ↦ (k : ℝ) * p k) := by
    refine hp2.of_nonneg_of_le (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp_nonneg k)) fun k ↦
      mul_le_mul_of_nonneg_right ?_ (hp_nonneg k)
    cases k with
    | zero => simp
    | succ n =>
        have hk1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith [show ((n + 1 : ℕ) : ℝ) ^ 2 - ((n + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) from by ring]
  refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
  rw [oddChiSqMixtureMeasure_def, integrable_sum_measure_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · let _ := isProbabilityMeasure_gammaMeasure (a := (2 * (k : ℝ) + 1) / 2) (r := 1 / 2)
      (by positivity) one_half_pos
    have hmem := (memLp_id_gammaMeasure (a := (2 * (k : ℝ) + 1) / 2) (r := 1 / 2)
      (by positivity) one_half_pos).integrable_sq
    rw [← chiSquaredMeasure_eq_gammaMeasure (by positivity)] at hmem
    exact hmem.smul_measure ENNReal.ofReal_ne_top
  · have hterm : (fun k : ℕ ↦ ∫ x : ℝ, ‖x ^ 2‖ ∂(ENNReal.ofReal (p k) •
        chiSquaredMeasure (2 * (k : ℝ) + 1))) =
        fun k : ℕ ↦ 4 * ((k : ℝ) ^ 2 * p k) + 8 * ((k : ℝ) * p k) + 3 * p k := funext fun k ↦ by
      have hnorm : (fun x : ℝ ↦ ‖x ^ 2‖) = fun x : ℝ ↦ x ^ 2 := funext fun x ↦
        Real.norm_of_nonneg (sq_nonneg x)
      rw [hnorm, integral_smul_measure, ENNReal.toReal_ofReal (hp_nonneg k), smul_eq_mul,
        integral_sq_chiSquaredMeasure_odd k]; ring
    change Summable (fun k : ℕ ↦ ∫ x : ℝ, ‖x ^ 2‖ ∂(ENNReal.ofReal (p k) •
      chiSquaredMeasure (2 * (k : ℝ) + 1)))
    rw [hterm]; exact ((hp2.mul_left 4).add (hp1.mul_left 8)).add (hp_sum.summable.mul_left 3)

/-- Series representation of `oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)` for nonnegative
weights summing to `1` with finite first and second moments. -/
lemma oddChiSqMeanFunctional_eq_tsum_of_summable {p : ℕ → ℝ}
    (hp_nonneg : ∀ k, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hp1 : Summable (fun k : ℕ ↦ (k : ℝ) * p k))
    (hp2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * p k)) :
    oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) = ∑' k : ℕ, (k : ℝ) * p k := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp_nonneg hp_sum
  have hint := (memLp_id_oddChiSqMixtureMeasure_of_summable hp_nonneg hp_sum hp2).integrable
    one_le_two
  rw [oddChiSqMeanFunctional_def, oddChiSqMixtureMeasure_def, integral_sum_measure hint]
  have hterm : (fun k : ℕ ↦ ∫ x : ℝ, x ∂(ENNReal.ofReal (p k) •
      chiSquaredMeasure (2 * (k : ℝ) + 1))) =
      fun k : ℕ ↦ 2 * ((k : ℝ) * p k) + p k := funext fun k ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp_nonneg k), smul_eq_mul,
      integral_id_chiSquaredMeasure (by positivity)]; ring
  simp_rw [hterm]
  rw [Summable.tsum_add (hp1.mul_left 2) hp_sum.summable, tsum_mul_left, hp_sum.tsum_eq]; ring

/-- For `IsPositiveFiniteVarMixWeights p`, the mean functional $\kappa(P_p)$ equals the first
moment $\sum_{k=0}^\infty k p_k$ of the mixing distribution. -/
theorem oddChiSqMeanFunctional_eq_tsum {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) = ∑' k : ℕ, (k : ℝ) * p k :=
  oddChiSqMeanFunctional_eq_tsum_of_summable hp.nonneg hp.hasSum hp.summable_mul hp.summable_sq_mul

/-- Expectation of `(x - 1) / 2` under a probability measure `P` with finite first moment equals
`oddChiSqMeanFunctional P`. -/
lemma integral_half_sub_one_eq_meanFunctional {P : Measure ℝ} [IsProbabilityMeasure P]
    (hid : Integrable (fun x : ℝ ↦ x) P) :
    ∫ x : ℝ, (x - 1) / 2 ∂P = oddChiSqMeanFunctional P := by
  have hsplit : (fun x : ℝ ↦ (x - 1) / 2) = fun x : ℝ ↦ (1 / 2 : ℝ) * x - 1 / 2 := by ext x; ring
  rw [hsplit, integral_sub (hid.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul, oddChiSqMeanFunctional_def]; ring

/-- Variance of the moment estimator `(X - 1) / 2` under `oddChiSqMixtureMeasure p` when
`IsPositiveFiniteVarMixWeights p`. -/
theorem variance_momentEstimator_oddChiSq {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p) :
    variance (fun x : ℝ ↦ (x - 1) / 2) (oddChiSqMixtureMeasure p) =
      (∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
        (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2 := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  let κ : ℝ := ∑' j : ℕ, (j : ℝ) * p j
  have hid_memLp := memLp_id_oddChiSqMixtureMeasure_of_summable hp.nonneg hp.hasSum
    hp.summable_sq_mul
  have hT_memLp : MemLp (fun x : ℝ ↦ (x - 1) / 2) 2 (oddChiSqMixtureMeasure p) := by
    simpa [div_eq_mul_inv] using (hid_memLp.sub (memLp_const 1)).mul_const (2 : ℝ)⁻¹
  have hT_mean : ∫ x : ℝ, (x - 1) / 2 ∂oddChiSqMixtureMeasure p = κ := by
    rw [integral_half_sub_one_eq_meanFunctional (hid_memLp.integrable one_le_two),
      oddChiSqMeanFunctional_eq_tsum hp]
  rw [variance_eq_integral hT_memLp.aestronglyMeasurable.aemeasurable, hT_mean]
  change ∫ x : ℝ, ((x - 1) / 2 - κ) ^ 2 ∂oddChiSqMixtureMeasure p = _
  have hint_sq : Integrable (fun x : ℝ ↦ ((x - 1) / 2 - κ) ^ 2) (oddChiSqMixtureMeasure p) :=
    (hT_memLp.sub (memLp_const κ)).integrable_sq
  rw [oddChiSqMixtureMeasure_def] at hint_sq ⊢
  rw [integral_sum_measure hint_sq]
  have hterm : ∀ k : ℕ, ∫ x : ℝ, ((x - 1) / 2 - κ) ^ 2 ∂(ENNReal.ofReal (p k) •
      chiSquaredMeasure (2 * (k : ℝ) + 1)) =
      ((k : ℝ) - κ) ^ 2 * p k + (k : ℝ) * p k + (1 / 2 : ℝ) * p k := fun k ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp.nonneg k), smul_eq_mul]
    let _ := isProbabilityMeasure_chiSquaredMeasure (by positivity : (0 : ℝ) ≤ 2 * k + 1)
    let _ := isProbabilityMeasure_gammaMeasure (a := (2 * (k : ℝ) + 1) / 2) (r := 1 / 2)
      (by positivity) one_half_pos
    have hmem_k : MemLp (fun x : ℝ ↦ x) 2 (chiSquaredMeasure (2 * (k : ℝ) + 1)) := by
      rw [chiSquaredMeasure_eq_gammaMeasure (by positivity)]
      exact memLp_id_gammaMeasure (by positivity) one_half_pos
    have h12 : Integrable (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2 - (κ + 1 / 2) * x)
        (chiSquaredMeasure (2 * (k : ℝ) + 1)) :=
      ((hmem_k.integrable_sq).const_mul (1 / 4 : ℝ)).sub
        ((hmem_k.integrable one_le_two).const_mul (κ + 1 / 2))
    rw [show (fun x : ℝ ↦ ((x - 1) / 2 - κ) ^ 2) = fun x : ℝ ↦
        ((1 / 4 : ℝ) * x ^ 2 - (κ + 1 / 2) * x) + (κ + 1 / 2) ^ 2 from by ext x; ring,
      integral_add h12 (integrable_const ((κ + 1 / 2) ^ 2)),
      integral_sub ((hmem_k.integrable_sq).const_mul (1 / 4 : ℝ))
        ((hmem_k.integrable one_le_two).const_mul (κ + 1 / 2)),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_sq_chiSquaredMeasure_odd k, integral_id_chiSquaredMeasure (by positivity)]; ring
  simp_rw [hterm]
  have hsum_dev : Summable (fun k : ℕ ↦ ((k : ℝ) - κ) ^ 2 * p k) :=
    ((hp.summable_sq_mul.mul_left 2).add (hp.summable.mul_left (2 * κ ^ 2))).of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (hp.nonneg k)) fun k ↦ by
        nlinarith [sq_nonneg ((k : ℝ) + κ), hp.nonneg k]
  rw [Summable.tsum_add (hsum_dev.add hp.summable_mul) (hp.summable.mul_left (1 / 2)),
    Summable.tsum_add hsum_dev hp.summable_mul, tsum_mul_left, hp.tsum_eq_one, mul_one]

/-- Central Limit Theorem for `T_n = (X̄_n - 1) / 2` under i.i.d. sampling from
`oddChiSqMixtureMeasure p`: `T_{n+1}` is unbiased for `κ(P_p)` and `√n (T_n - κ(P_p))` converges
in distribution to `N(0, v(P_p) + κ(P_p) + 1/2)`. -/
theorem tendstoInDistribution_momentEstimator_oddChiSq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {p : ℕ → ℝ} (hp : IsPositiveFiniteVarMixWeights p)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P₀)
    (hlaw : ∀ i, HasLaw (X i) (oddChiSqMixtureMeasure p) P₀)
    {Y : Ω' → ℝ}
    (hY : HasLaw Y
      (gaussianReal 0 ⟨(∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
          (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2,
        add_nonneg (add_nonneg
          (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (hp.nonneg k))
          (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp.nonneg k)))
          (by positivity)⟩) P') :
    (∀ n : ℕ,
      ∫ ω, (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), X i ω) - 1) / 2 ∂P₀ =
        oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        ((((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, X i ω) - 1) / 2) -
          oddChiSqMeanFunctional (oddChiSqMixtureMeasure p)))
      atTop Y (fun _ ↦ P₀) P' := by
  let _ := isProbabilityMeasure_oddChiSqMixtureMeasure hp.nonneg hp.hasSum
  have hid_memLp : MemLp (id : ℝ → ℝ) 2 (oddChiSqMixtureMeasure p) :=
    memLp_id_oddChiSqMixtureMeasure_of_summable hp.nonneg hp.hasSum hp.summable_sq_mul
  have hX_int : ∀ i, Integrable (X i) P₀ := fun i ↦ ((hlaw i).memLp hid_memLp).integrable one_le_two
  refine ⟨fun n ↦ ?_, ?_⟩
  · have hsum_int := integrable_finsetSum (Finset.range (n + 1)) fun i _ ↦ hX_int i
    have hsplit : (fun ω ↦ (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i ∈ Finset.range (n + 1), X i ω) - 1) / 2) =
        fun ω ↦ (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i ∈ Finset.range (n + 1), X i ω) - 1 / 2 := by ext ω; ring
    rw [hsplit, integral_sub ((hsum_int.const_mul _).const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ ↦ hX_int i,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [fun i ↦ (hlaw i).integral_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [oddChiSqMeanFunctional_def]
    field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  · let g : ℝ → ℝ := fun x ↦ (x - 1) / 2
    have hg_meas : Measurable g := (measurable_id.sub measurable_const).div_const 2
    let Z : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
    have hZ_law : ∀ i, HasLaw (Z i) ((oddChiSqMixtureMeasure p).map g) P₀ :=
      fun i ↦ (hasLaw_map hg_meas.aemeasurable).comp (hlaw i)
    have hZ0_mean : P₀[Z 0] = oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) := by
      change P₀[g ∘ X 0] = _
      rw [(hlaw 0).integral_comp hg_meas.aestronglyMeasurable]
      exact integral_half_sub_one_eq_meanFunctional (hid_memLp.integrable one_le_two)
    have hZ0_var : Var[Z 0; P₀] =
        (∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
          (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2 := by
      rw [(hZ_law 0).variance_eq, variance_map aemeasurable_id hg_meas.aemeasurable,
        Function.id_comp]
      exact variance_momentEstimator_oddChiSq hp
    have hvar_nn : Var[Z 0; P₀].toNNReal =
        ⟨(∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) +
            (∑' k : ℕ, (k : ℝ) * p k) + 1 / 2,
          add_nonneg (add_nonneg (tsum_nonneg fun k ↦ mul_nonneg (sq_nonneg _) (hp.nonneg k))
            (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp.nonneg k)))
            (by positivity)⟩ := by
      ext; rw [Real.coe_toNNReal _ (variance_nonneg _ _), hZ0_var]; rfl
    have hY' : HasLaw Y (gaussianReal 0 Var[Z 0; P₀].toNNReal) P' := by rwa [hvar_nn]
    have hZ0_memLp : MemLp (Z 0) 2 P₀ :=
      (hlaw 0).memLp_fun_comp (by simpa [g, div_eq_mul_inv] using
        (hid_memLp.sub (memLp_const 1)).mul_const (2 : ℝ)⁻¹)
    have hZ_indep : iIndepFun Z P₀ := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := Z) hY' hZ0_memLp hZ_indep
      fun i ↦ (hZ_law i).identDistrib (hZ_law 0)
    refine hclt.congr' (fun n ↦ (((((Finset.aemeasurable_fun_sum _ fun i _ ↦
        (hlaw i).aemeasurable).const_mul _).sub_const _).div_const _).sub_const _).const_mul _)
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ae_of_all P₀ fun ω ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hZ_sum : ∑ k ∈ Finset.range n, Z k ω = (∑ i ∈ Finset.range n, X i ω - n) / 2 := by
      simp only [Z, g, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    have hinv_sqrt : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
      calc (√(n : ℝ))⁻¹ = √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
        _ = √(n : ℝ) * (n : ℝ)⁻¹ := by rw [Real.mul_self_sqrt hn_pos.le, div_eq_mul_inv]
    dsimp only; rw [hinv_sqrt, hZ_sum, hZ0_mean]; field_simp [hn_pos.ne']

end OddChiSqMixture

section PoissonSpecialization

private lemma descFactorial_two_real (k : ℕ) : (k.descFactorial 2 : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
  cases k with
  | zero => simp
  | succ n =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.add_sub_cancel]; push_cast; ring

private lemma hasSum_mul_poissonMeasure (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (poissonMeasure r).real {k}) (r : ℝ) := by
  have h := hasSum_descFactorial_poissonMeasure r 1
  simp only [pow_one, Nat.descFactorial_one] at h
  exact h.congr_fun fun k ↦ by rw [poissonMeasure_real_singleton]; ring

private lemma hasSum_sq_mul_poissonMeasure (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * (poissonMeasure r).real {k}) ((r : ℝ) ^ 2 + (r : ℝ)) := by
  have h2 := hasSum_descFactorial_poissonMeasure r 2
  have h1 := hasSum_mul_poissonMeasure r
  simp only [descFactorial_two_real, poissonMeasure_real_singleton] at h2 h1 ⊢
  exact (h2.add h1).congr_fun fun k ↦ by ring

/-- For $\theta \ge 0$, $\chi^2_1(2\theta)$ equals the odd chi-squared mixture with
Poisson($\theta$) weights. -/
theorem oddChiSqMixtureMeasure_poisson {θ : ℝ} (hθ : 0 ≤ θ) :
    oddChiSqMixtureMeasure (fun k : ℕ ↦ (poissonMeasure (⟨θ, hθ⟩ : ℝ≥0)).real {k}) =
      noncentralChiSquaredMeasure 1 (⟨2 * θ, by positivity⟩ : ℝ≥0) := by
  let r : ℝ≥0 := ⟨θ, hθ⟩; let l : ℝ≥0 := ⟨2 * θ, by positivity⟩
  change oddChiSqMixtureMeasure (fun k : ℕ ↦ (poissonMeasure r).real {k}) =
    noncentralChiSquaredMeasure 1 l
  rw [oddChiSqMixtureMeasure_def, noncentralChiSquaredMeasure_eq_sum zero_le_one l]
  refine congrArg Measure.sum (funext fun k ↦ ?_)
  have hr_eq : l / 2 = r := Subtype.ext (by change (2 * θ) / 2 = θ; ring)
  rw [hr_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]; congr 1; ring_nf

/-- For $\theta > 0$, the Poisson weights $p_k = \mathrm{Po}(\theta)(\{k\})$ satisfy
`IsPositiveFiniteVarMixWeights`, represent `noncentralChiSquaredMeasure 1 (2 * θ)` as an odd
chi-squared mixture, and yield mean $\kappa = \theta$, mixing variance $v = \theta$, and asymptotic
variance $2\theta + 1/2$. -/
theorem poisson_isPositiveFiniteVarMixWeights {θ : ℝ} (hθ : 0 < θ) :
    let r : ℝ≥0 := ⟨θ, hθ.le⟩
    let p : ℕ → ℝ := fun k ↦ (poissonMeasure r).real {k}
    IsPositiveFiniteVarMixWeights p ∧
      oddChiSqMixtureMeasure p = noncentralChiSquaredMeasure 1 ⟨2 * θ, by positivity⟩ ∧
      oddChiSqMeanFunctional (oddChiSqMixtureMeasure p) = θ ∧
      (∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k) = θ ∧
      variance (fun x : ℝ ↦ (x - 1) / 2) (oddChiSqMixtureMeasure p) = 2 * θ + 1 / 2 := by
  intro r p
  have hp_sum : HasSum p 1 := by
    simpa only [p, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have hp_sq := (hasSum_sq_mul_poissonMeasure r).summable
  have hp : IsPositiveFiniteVarMixWeights p :=
    ⟨fun k ↦ poissonMeasure_real_singleton_pos k hθ, hp_sum, hp_sq⟩
  have hr_coe : (r : ℝ) = θ := rfl
  have hκ1 := (hasSum_mul_poissonMeasure r).tsum_eq
  have hκ2 := (hasSum_sq_mul_poissonMeasure r).tsum_eq
  rw [hr_coe] at hκ1 hκ2
  have hv_eq : ∑' k : ℕ, ((k : ℝ) - ∑' j : ℕ, (j : ℝ) * p j) ^ 2 * p k = θ := by
    rw [hκ1, show (fun k : ℕ ↦ ((k : ℝ) - θ) ^ 2 * p k) =
        fun k : ℕ ↦ (k : ℝ) ^ 2 * p k - 2 * θ * ((k : ℝ) * p k) + θ ^ 2 * p k by ext k; ring,
      Summable.tsum_add (hp_sq.sub (hp.summable_mul.mul_left (2 * θ)))
        (hp_sum.summable.mul_left (θ ^ 2)),
      Summable.tsum_sub hp_sq (hp.summable_mul.mul_left (2 * θ)),
      tsum_mul_left, tsum_mul_left, hκ2, hκ1, hp_sum.tsum_eq]; ring
  exact ⟨hp, oddChiSqMixtureMeasure_poisson hθ.le,
    by rw [oddChiSqMeanFunctional_eq_tsum hp, hκ1], hv_eq,
    by rw [variance_momentEstimator_oddChiSq hp, hv_eq, hκ1]; ring⟩

/-- For $\theta \ge 0$, `oddChiSqMeanFunctional (noncentralChiSquaredMeasure 1 (2 * θ)) = θ`. -/
theorem oddChiSqMeanFunctional_noncentralChiSquared {θ : ℝ} (hθ : 0 ≤ θ) :
    oddChiSqMeanFunctional (noncentralChiSquaredMeasure 1 ⟨2 * θ, by positivity⟩) = θ := by
  let l : ℝ≥0 := ⟨2 * θ, by positivity⟩
  change oddChiSqMeanFunctional (noncentralChiSquaredMeasure 1 l) = θ
  rw [oddChiSqMeanFunctional_def, integral_id_noncentralChiSquaredMeasure zero_le_one l]
  change (1 + 2 * θ - 1) / 2 = θ; ring

/-- For $\theta \ge 0$, the variance of `(x - 1) / 2` under `noncentralChiSquaredMeasure 1 (2 * θ)`
equals `2 * θ + 1 / 2`. -/
theorem variance_momentEstimator_noncentralChiSquared {θ : ℝ} (hθ : 0 ≤ θ) :
    variance (fun x : ℝ ↦ (x - 1) / 2) (noncentralChiSquaredMeasure 1 ⟨2 * θ, by positivity⟩) =
      2 * θ + 1 / 2 := by
  let l : ℝ≥0 := ⟨2 * θ, by positivity⟩
  let _ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one l
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x) (noncentralChiSquaredMeasure 1 l) :=
    measurable_id.aestronglyMeasurable
  change variance (fun x : ℝ ↦ (x - 1) / 2) (noncentralChiSquaredMeasure 1 l) = 2 * θ + 1 / 2
  rw [show (fun x : ℝ ↦ (x - 1) / 2) = fun x : ℝ ↦ (2 : ℝ)⁻¹ * (x + (-1)) by ext x; ring,
    variance_const_mul, variance_add_const hmeas (-1 : ℝ)]
  change 2⁻¹ ^ 2 * Var[id; noncentralChiSquaredMeasure 1 l] = 2 * θ + 1 / 2
  rw [variance_id_noncentralChiSquaredMeasure zero_le_one]
  change 2⁻¹ ^ 2 * (2 * (1 + 2 * (2 * θ))) = 2 * θ + 1 / 2; ring

end PoissonSpecialization

end Papers.arxiv_2206_11094
