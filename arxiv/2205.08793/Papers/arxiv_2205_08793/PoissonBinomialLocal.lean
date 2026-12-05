module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "No Feedback? No Worries! The art of guessing the right card",
   arXiv:2205.08793, https://arxiv.org/abs/2205.08793. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Authors: Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- Title: "No Feedback? No Worries! The art of guessing the right card"
- Source: arXiv:2205.08793 (arXiv:2205.08793v1), https://arxiv.org/abs/2205.08793
- Copyright: Copyright (c) 2022 Tipaluck Krityakierne, Thotsaporn Aek Thanatipanonda
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing in this formalization constitutes or implies endorsement by
  the original authors or licensors.
-/

public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.PoissonBinomial.Transforms

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Bernstein

/-!
# Quantitative Poisson–Binomial Tail and Local-Limit Bounds, and Near-Mode Binomial Local Bound

This module provides the non-asymptotic Poisson–binomial concentration and local-limit estimates
and the sharp near-mode binomial local approximation supporting the peak-height and asymptotic
expectation analysis of Krityakierne and Thanatipanonda (arXiv:2205.08793v1), Section 3:

1. **Two-sided Bernstein inequality for `TauCeti.Probability.poissonBinomialMeasure`**:
   exponential tail bound on `{k | δ ≤ |k - ∑ i, p i|}`.
2. **Quantitative Gaussian local approximation for `TauCeti.Probability.poissonBinomialMeasure`**:
   explicit $200 / v$ Fourier-analytic local limit bound and $(2\pi v)^{-1/2} + 200 / v$ upper
   bound on every point mass.
3. **Sharp near-mode local approximation for `ProbabilityTheory.binomial`**:
   Stirling–Kullback–Leibler expansion showing
   $|\mathrm{Bin}(m, q)(\{k\}) - (2\pi v)^{-1/2}| \le 1000 / (v \sqrt{v})$ whenever
   $|k - m q| \le 1$.

## Main declarations

- `Papers.arxiv_2205_08793.poissonBinomialMeasure_abs_sub_ge_le_bernstein`:
  two-sided Bernstein tail inequality for `TauCeti.Probability.poissonBinomialMeasure`.
- `Papers.arxiv_2205_08793.abs_poissonBinomialMeasure_real_singleton_sub_gaussian_le`:
  explicit $200 / v$ quantitative Gaussian local approximation for Poisson–binomial point masses.
- `Papers.arxiv_2205_08793.poissonBinomialMeasure_real_singleton_le_inv_sqrt`:
  quantitative $(2\pi v)^{-1/2} + 200 / v$ point-mass upper bound for Poisson–binomial laws.
- `Papers.arxiv_2205_08793.abs_binomial_real_singleton_sub_inv_sqrt_le_of_abs_sub_le_one`:
  sharp $1000 / (v \sqrt{v})$ approximation of $\mathrm{Bin}(m, q)(\{k\})$ by $(2\pi v)^{-1/2}$
  for $|k - m q| \le 1$.

## Source correspondence

- `card2.tex` (arXiv:2205.08793v1), Section 3, lines 708–805 (quantitative local-limit and tail
  infrastructure supporting the boundary peak-height and asymptotic expectation bounds):
  - `poissonBinomialMeasure_abs_sub_ge_le_bernstein`,
  - `abs_poissonBinomialMeasure_real_singleton_sub_gaussian_le`,
  - `poissonBinomialMeasure_real_singleton_le_inv_sqrt`,
  - `abs_binomial_real_singleton_sub_inv_sqrt_le_of_abs_sub_le_one`.

## Formalization Notes

None (supporting quantitative infrastructure for `Papers.arxiv_2205_08793`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2205_08793

/-! ### Quantitative Poisson–Binomial and Binomial Local Infrastructure -/

section PoissonBinomialQuantitative

/-- Two-sided Bernstein concentration inequality for `TauCeti.Probability.poissonBinomialMeasure`:
for any finite family `p : ι → unitInterval` and `δ ≥ 0`,
`(poissonBinomialMeasure p).real {k | δ ≤ |(k : ℝ) - ∑ i, p i|} ≤
  2 * exp (-δ ^ 2 / (2 * (∑ i, p i * (1 - p i) + δ / 3)))`. -/
theorem poissonBinomialMeasure_abs_sub_ge_le_bernstein
    {ι : Type*} [Fintype ι] (p : ι → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real
        {k : ℕ | δ ≤ |(k : ℝ) - ∑ i, (p i : ℝ)|} ≤
      2 * Real.exp (-δ ^ 2 / (2 * ((∑ i, (p i : ℝ) * (1 - (p i : ℝ))) + δ / 3))) := by
  let μ : Measure (ι → ℕ) := Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)
  let X : ι → (ι → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) - (p i : ℝ)
  have hindep : iIndepFun X μ := by
    simpa [X, Function.comp_def] using (iIndepFun_pi (fun _ : ι ↦ aemeasurable_id)).comp
      (fun i (k : ℕ) ↦ (k : ℝ) - (p i : ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hlaw_nat : ∀ i : ι, HasLaw (fun ω : ι → ℕ ↦ ω i) Ber((1 : ℕ), 0, p i) μ := fun i ↦
    (measurePreserving_eval (fun j : ι ↦ Ber((1 : ℕ), 0, p j)) i).hasLaw
  have hlaw_coord : ∀ i : ι, HasLaw (fun ω : ι → ℕ ↦ (ω i : ℝ)) Ber((1 : ℝ), 0, p i) μ :=
    fun i ↦ TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure p i
  have hX_meas : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (X i) μ := fun i _ ↦
    (hlaw_coord i).aemeasurable.sub aemeasurable_const
  have hb_coord (i : ι) : ∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [show (∀ᵐ ω ∂μ, (ω i : ℝ) ∈ Set.Icc (0 : ℝ) 1) ↔
        ∀ᵐ ω ∂μ, (fun ω ↦ ω i) ω ∈ {k : ℕ | (k : ℝ) ∈ Set.Icc (0 : ℝ) 1} from Iff.rfl,
      (hlaw_nat i).ae_iff Measurable.of_discrete, ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (p i) MeasurableSet.of_discrete
      (by simp) (by simp)
  have hmean : ∀ i ∈ (Finset.univ : Finset ι), μ[X i] = 0 := fun i _ ↦ by
    have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_coord i)
    have hinti : Integrable (fun ω : ι → ℕ ↦ (ω i : ℝ)) μ :=
      Integrable.of_mem_Icc 0 1 (hlaw_coord i).aemeasurable (hb_coord i)
    change ∫ ω, ((ω i : ℝ) - (p i : ℝ)) ∂μ = 0
    rw [integral_sub hinti (integrable_const _), hint, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  have hb : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ ω ∂μ, |X i ω| ≤ (1 : ℝ) := fun i _ ↦ by
    filter_upwards [hb_coord i] with ω hω
    change |(ω i : ℝ) - (p i : ℝ)| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hω.1, hω.2, unitInterval.nonneg (p i), unitInterval.le_one (p i)]
  have hvar_coord : ∀ i : ι, ∫ ω, X i ω ^ 2 ∂μ = (p i : ℝ) * (1 - (p i : ℝ)) := fun i ↦ by
    have hvar := TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hlaw_coord i)
    have hmean_i := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hlaw_coord i)
    have hvar_eq : Var[fun ω : ι → ℕ ↦ (ω i : ℝ); μ] = ∫ ω, X i ω ^ 2 ∂μ := by
      rw [variance_eq_integral (hlaw_coord i).aemeasurable]
      simp [X, hmean_i]
    linarith
  have hvar_sum : ∑ i ∈ (Finset.univ : Finset ι), ∫ ω, X i ω ^ 2 ∂μ =
      ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) :=
    Finset.sum_congr rfl fun i _ ↦ hvar_coord i
  have hsum_law : HasLaw (fun ω : ι → ℕ ↦ ∑ i : ι, ω i)
      (TauCeti.Probability.poissonBinomialMeasure p) μ :=
    iIndepFun.hasLaw_sum_poissonBinomialMeasure (iIndepFun_pi fun _ ↦ aemeasurable_id) hlaw_nat
  have hevent : (TauCeti.Probability.poissonBinomialMeasure p).real
        {k : ℕ | δ ≤ |(k : ℝ) - ∑ i, (p i : ℝ)|} =
      μ.real {ω | δ ≤ |∑ i ∈ (Finset.univ : Finset ι), X i ω|} := by
    rw [← hsum_law.measureReal_eq (p := fun k : ℕ ↦ δ ≤ |(k : ℝ) - ∑ i, (p i : ℝ)|)
      MeasurableSet.of_discrete]
    congr 1; ext ω
    simp [Set.mem_ofPred_eq, X, Finset.sum_sub_distrib]
  rw [hevent]
  have hbern := hindep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := 1) (ε := δ)
    hX_meas hmean hb hδ
  simpa [hvar_sum, one_mul] using hbern

private lemma norm_charFun_bernoulli_sq (q : unitInterval) (θ : ℝ) :
    ‖1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 =
      1 - 4 * (q : ℝ) * (1 - (q : ℝ)) * Real.sin (θ / 2) ^ 2 := by
  have hz : 1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (((1 - (q : ℝ) + (q : ℝ) * Real.cos θ : ℝ) : ℂ)) +
        (((q : ℝ) * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hz, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
    linarith
  have hsin2 : Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 * (1 - Real.sin (θ / 2) ^ 2) := by
    have hdbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      simpa [show 2 * (θ / 2) = θ by ring] using Real.sin_two_mul (θ / 2)
    rw [hdbl, mul_pow, mul_pow, Real.cos_sq']
    ring
  rw [hcos] at *
  linear_combination (q : ℝ) ^ 2 * hsin2

private lemma norm_charFun_bernoulli_le_exp (q : unitInterval) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤
      Real.exp (-((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5) := by
  have hsin_lower : (2 / Real.pi) * (|θ| / 2) ≤ |Real.sin (θ / 2)| := by
    simpa [abs_div, abs_two] using
      Real.mul_abs_le_abs_sin (x := θ / 2) (by rw [abs_div, abs_two]; linarith)
  have hpi_lt : (Real.pi : ℝ) < 3.15 := Real.pi_lt_d2
  have hsin_sq : θ ^ 2 / 10 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
      have hid : (2 / Real.pi) * (|θ| / 2) = |θ| / Real.pi := by
        field_simp [Real.pi_ne_zero]
      linarith
    have h2 : |θ| ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      rw [← div_pow, ← sq_abs (Real.sin (θ / 2))]
      exact pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs] at h2
    have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos]
    have hinv : (10 : ℝ)⁻¹ ≤ (Real.pi ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos Real.pi_pos) hpi_sq
    calc θ ^ 2 / 10 = θ ^ 2 * 10⁻¹ := div_eq_mul_inv _ _
      _ ≤ θ ^ 2 * (Real.pi ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      _ = θ ^ 2 / Real.pi ^ 2 := (div_eq_mul_inv _ _).symm
      _ ≤ Real.sin (θ / 2) ^ 2 := h2
  have hq_nn : 0 ≤ (q : ℝ) * (1 - (q : ℝ)) :=
    mul_nonneg (unitInterval.nonneg q) (sub_nonneg.mpr (unitInterval.le_one q))
  have hsq_le :
      ‖1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 ≤
        Real.exp (-2 * ((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5) := by
    rw [norm_charFun_bernoulli_sq]
    have h4 : 4 * (q : ℝ) * (1 - (q : ℝ)) * (θ ^ 2 / 10) ≤
        4 * (q : ℝ) * (1 - (q : ℝ)) * Real.sin (θ / 2) ^ 2 := by
      have hcoef : 0 ≤ 4 * (q : ℝ) * (1 - (q : ℝ)) := by
        rw [mul_assoc]; exact mul_nonneg (by norm_num) hq_nn
      exact mul_le_mul_of_nonneg_left hsin_sq hcoef
    have hexp : 1 - 2 * ((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5 ≤
        Real.exp (-2 * ((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5) := by
      have h := Real.add_one_le_exp (-2 * ((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5)
      linarith
    linarith
  have hrhs_sq :
      (Real.exp (-((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5)) ^ 2 =
        Real.exp (-2 * ((q : ℝ) * (1 - (q : ℝ))) * θ ^ 2 / 5) := by
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [← hrhs_sq] at hsq_le
  exact le_of_sq_le_sq hsq_le (Real.exp_pos _).le

private lemma norm_charFun_centered_bernoulli_sub_exp_le (q : unitInterval) {θ : ℝ}
    (hθ : |θ| ≤ 1) :
    ‖Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
          (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
        Complex.exp (-(((q : ℝ) * (1 - (q : ℝ)) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (1 / 4 : ℝ) * ((q : ℝ) * (1 - (q : ℝ))) * |θ| ^ 3 := by
  let σSq : ℝ := (q : ℝ) * (1 - (q : ℝ))
  have hσSq_nn : 0 ≤ σSq :=
    mul_nonneg (unitInterval.nonneg q) (sub_nonneg.mpr (unitInterval.le_one q))
  have hσSq_le : σSq ≤ 1 / 4 := by
    dsimp only [σSq]
    nlinarith [sq_nonneg ((q : ℝ) - 1 / 2)]
  have hquad_rewrite :
      Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
          (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        (1 - (q : ℂ)) * Complex.exp ((-(q : ℝ) * θ : ℝ) * Complex.I) +
          (q : ℂ) * Complex.exp (((1 - (q : ℝ)) * θ : ℝ) * Complex.I) := by
    calc Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
            (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        = (1 - (q : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) +
            (q : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = (1 - (q : ℂ)) * Complex.exp ((-(q : ℝ) * θ : ℝ) * Complex.I) +
            (q : ℂ) * Complex.exp (((1 - (q : ℝ)) * θ : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            · congr 1; push_cast; ring
            · congr 2; push_cast; ring
  let r₀ : ℂ := Complex.exp ((-(q : ℝ) * θ : ℝ) * Complex.I) -
      (1 + ((-(q : ℝ) * θ : ℝ) : ℂ) * Complex.I - ((-(q : ℝ) * θ : ℝ) : ℂ) ^ 2 / 2)
  let r₁ : ℂ := Complex.exp (((1 - (q : ℝ)) * θ : ℝ) * Complex.I) -
      (1 + (((1 - (q : ℝ)) * θ : ℝ) : ℂ) * Complex.I - (((1 - (q : ℝ)) * θ : ℝ) : ℂ) ^ 2 / 2)
  have hpoly_id :
      (1 - (q : ℂ)) *
          (1 + ((-(q : ℝ) * θ : ℝ) : ℂ) * Complex.I - ((-(q : ℝ) * θ : ℝ) : ℂ) ^ 2 / 2) +
        (q : ℂ) *
          (1 + (((1 - (q : ℝ)) * θ : ℝ) : ℂ) * Complex.I - (((1 - (q : ℝ)) * θ : ℝ) : ℂ) ^ 2 / 2) =
        1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp only [σSq]; push_cast; ring
  have hr₀ : ‖r₀‖ ≤ |-(q : ℝ) * θ| ^ 3 / 6 := norm_exp_mul_I_sub_quadratic_le_cube (-(q : ℝ) * θ)
  have hr₁ : ‖r₁‖ ≤ |(1 - (q : ℝ)) * θ| ^ 3 / 6 :=
    norm_exp_mul_I_sub_quadratic_le_cube ((1 - (q : ℝ)) * θ)
  have hfirst :
      ‖Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
            (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          (1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        σSq * |θ| ^ 3 / 6 := by
    have hsplit :
        Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
            (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          (1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ)) =
          (1 - (q : ℂ)) * r₀ + (q : ℂ) * r₁ := by
      rw [hquad_rewrite, ← hpoly_id]; dsimp only [r₀, r₁]; ring
    rw [hsplit]
    have h1q_norm : ‖(1 - (q : ℂ))‖ = 1 - (q : ℝ) := by
      rw [show (1 - (q : ℂ)) = (((1 - (q : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (unitInterval.le_one q))]
    have hq_norm : ‖(q : ℂ)‖ = (q : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (unitInterval.nonneg q)]
    have hcub : (1 - (q : ℝ)) * (|-(q : ℝ) * θ| ^ 3 / 6) + (q : ℝ) * (|(1 - (q : ℝ)) * θ| ^ 3 / 6) ≤
        σSq * |θ| ^ 3 / 6 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (unitInterval.nonneg q), mul_pow,
        abs_mul, abs_of_nonneg (sub_nonneg.mpr (unitInterval.le_one q)), mul_pow]
      have hid : (1 - (q : ℝ)) * ((q : ℝ) ^ 3 * |θ| ^ 3 / 6) +
          (q : ℝ) * ((1 - (q : ℝ)) ^ 3 * |θ| ^ 3 / 6) =
            (σSq * |θ| ^ 3 / 6) * ((q : ℝ) ^ 2 + (1 - (q : ℝ)) ^ 2) := by
        dsimp only [σSq]; ring
      rw [hid]
      refine mul_le_of_le_one_right (by positivity) ?_
      nlinarith [unitInterval.nonneg q, unitInterval.le_one q]
    calc ‖(1 - (q : ℂ)) * r₀ + (q : ℂ) * r₁‖
        ≤ ‖(1 - (q : ℂ)) * r₀‖ + ‖(q : ℂ) * r₁‖ := norm_add_le _ _
      _ = (1 - (q : ℝ)) * ‖r₀‖ + (q : ℝ) * ‖r₁‖ := by rw [norm_mul, norm_mul, h1q_norm, hq_norm]
      _ ≤ (1 - (q : ℝ)) * (|-(q : ℝ) * θ| ^ 3 / 6) +
            (q : ℝ) * (|(1 - (q : ℝ)) * θ| ^ 3 / 6) := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left hr₀ (sub_nonneg.mpr (unitInterval.le_one q)))
            (mul_le_mul_of_nonneg_left hr₁ (unitInterval.nonneg q))
      _ ≤ σSq * |θ| ^ 3 / 6 := hcub
  have hsecond :
      ‖(1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ)) - Complex.exp (-((σSq * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
        σSq * |θ| ^ 3 / 12 := by
    have hcast :
        (1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ)) - Complex.exp (-((σSq * θ ^ 2 / 2 : ℝ) : ℂ)) =
          (((1 - σSq * θ ^ 2 / 2 - Real.exp (-(σSq * θ ^ 2 / 2)) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hrem := abs_one_sub_sub_exp_neg_le (w := σSq * θ ^ 2 / 2) (by positivity)
    have hbound : (σSq * θ ^ 2 / 2) ^ 2 / 2 ≤ σSq * |θ| ^ 3 / 12 := by
      have hθ_sq : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
      have hθ3 : |θ| ^ 4 ≤ |θ| ^ 3 := by
        have h1 : |θ| ^ 3 * |θ| ≤ |θ| ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left hθ (pow_nonneg (abs_nonneg θ) 3)
        simpa [pow_succ] using h1
      calc (σSq * θ ^ 2 / 2) ^ 2 / 2 = (σSq ^ 2 / 8) * |θ| ^ 4 := by rw [hθ_sq]; ring
        _ ≤ (σSq * (1 / 4) / 8) * |θ| ^ 3 := by
            refine mul_le_mul ?_ hθ3 (pow_nonneg (abs_nonneg _) 4) (by positivity)
            nlinarith [sq_nonneg σSq]
        _ ≤ σSq * |θ| ^ 3 / 12 := by nlinarith [pow_nonneg (abs_nonneg θ) 3]
    exact hrem.trans hbound
  calc ‖Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
            (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          Complex.exp (-((σSq * θ ^ 2 / 2 : ℝ) : ℂ))‖
      ≤ ‖Complex.exp (-Complex.I * (θ : ℂ) * (q : ℂ)) *
            (1 - (q : ℂ) + (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          (1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ))‖ +
        ‖(1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ)) - Complex.exp (-((σSq * θ ^ 2 / 2 : ℝ) : ℂ))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ (1 - ((σSq * θ ^ 2 / 2 : ℝ) : ℂ)) _
    _ ≤ σSq * |θ| ^ 3 / 6 + σSq * |θ| ^ 3 / 12 := add_le_add hfirst hsecond
    _ = (1 / 4 : ℝ) * σSq * |θ| ^ 3 := by ring

private lemma integral_Ioo_zero_one_cubed_exp_neg_le (A : ℝ) (hA : 0 < A) :
    ∫ θ in Set.Ioo (0 : ℝ) 1, θ ^ 3 * Real.exp (-A * θ ^ 2) ≤ 1 / (2 * A ^ 2) := by
  let F : ℝ → ℝ := fun θ ↦ -((A * θ ^ 2 + 1) / (2 * A ^ 2)) * Real.exp (-A * θ ^ 2)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (θ ^ 3 * Real.exp (-A * θ ^ 2)) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -((A * x ^ 2 + 1) / (2 * A ^ 2))) (-θ / A) θ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ A * x ^ 2 + 1) (A * (2 * θ)) θ := by
        simpa using ((hasDerivAt_pow 2 θ).const_mul A).add_const 1
      have h2 := (h1.div_const (2 * A ^ 2)).neg
      refine h2.congr_deriv ?_
      field_simp [hA.ne']
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-A * x ^ 2))
        ((-2 * A * θ) * Real.exp (-A * θ ^ 2)) θ := by
      have harg : HasDerivAt (fun x : ℝ ↦ -A * x ^ 2) (-2 * A * θ) θ := by
        simpa using ((hasDerivAt_pow 2 θ).const_mul (-A)).congr_deriv (by ring)
      simpa [mul_comm] using harg.exp
    refine (hlin.mul hexp).congr_deriv ?_
    field_simp [hA.ne']; ring
  have hint : IntervalIntegrable (fun θ : ℝ ↦ θ ^ 3 * Real.exp (-A * θ ^ 2)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  dsimp only [F]
  have hF1 : -((A * 1 ^ 2 + 1) / (2 * A ^ 2)) * Real.exp (-A * 1 ^ 2) ≤ 0 := by
    have hnum : 0 ≤ (A * 1 ^ 2 + 1) / (2 * A ^ 2) := by positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) (Real.exp_pos _).le
  have hF0 : -(-((A * 0 ^ 2 + 1) / (2 * A ^ 2)) * Real.exp (-A * 0 ^ 2)) = 1 / (2 * A ^ 2) := by
    simp
  linarith

private lemma integral_Ioi_one_exp_neg_le (v : ℝ) (hv : 0 < v) :
    ∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) ≤ (1 / v) * Real.exp (-v / 2) := by
  have hint_pos : IntegrableOn (fun θ : ℝ ↦ θ * Real.exp (-(v * θ ^ 2 / 2))) (Set.Ioi 1) := by
    have hcomp : Integrable (fun θ : ℝ ↦ θ * Real.exp (-(v / 2) * θ ^ 2)) := by
      simpa only [show ∀ θ : ℝ, θ ^ (2 : ℝ) = θ ^ 2 from fun θ ↦ Real.rpow_two θ] using
        integrable_mul_exp_neg_mul_sq (half_pos hv)
    refine hcomp.integrableOn.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hint_exp : IntegrableOn (fun θ : ℝ ↦ Real.exp (-(v * θ ^ 2 / 2))) (Set.Ioi 1) := by
    have hcomp : Integrable (fun θ : ℝ ↦ Real.exp (-(v / 2) * θ ^ 2)) :=
      integrable_exp_neg_mul_sq (half_pos hv)
    refine hcomp.integrableOn.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hmono : ∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) ≤
      ∫ θ in Set.Ioi (1 : ℝ), θ * Real.exp (-(v * θ ^ 2 / 2)) := by
    refine setIntegral_mono_on hint_exp hint_pos measurableSet_Ioi fun θ hθ ↦ ?_
    have h1 : (1 : ℝ) ≤ θ := le_of_lt hθ
    exact le_mul_of_one_le_left (Real.exp_pos _).le h1
  let G : ℝ → ℝ := fun θ ↦ -(1 / v) * Real.exp (-(v * θ ^ 2 / 2))
  have hderiv : ∀ θ ∈ Set.Ioi (1 : ℝ),
      HasDerivAt G (θ * Real.exp (-(v * θ ^ 2 / 2))) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(v * x ^ 2 / 2)) (-v * θ) θ := by
      have h0 : HasDerivAt (fun x : ℝ ↦ v * x ^ 2 / 2) (v * θ) θ := by
        simpa using (((hasDerivAt_pow 2 θ).const_mul v).div_const 2).congr_deriv (by ring)
      exact h0.neg.congr_deriv (by ring)
    have hexp := h1.exp.const_mul (-(1 / v))
    refine hexp.congr_deriv ?_
    field_simp [hv.ne']
  have hcont : ContinuousWithinAt G (Set.Ici 1) 1 := (by fun_prop : Continuous G).continuousWithinAt
  have htend : Tendsto G atTop (𝓝 0) := by
    have harg_bot : Tendsto (fun θ : ℝ ↦ -(v * θ ^ 2 / 2)) atTop atBot := by
      have hsq : Tendsto (fun θ : ℝ ↦ θ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hmul := Tendsto.const_mul_atTop (half_pos hv) hsq
      exact tendsto_neg_atTop_atBot.comp (hmul.congr fun θ ↦ by ring)
    have hexp0 : Tendsto (fun θ : ℝ ↦ Real.exp (-(v * θ ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp harg_bot
    simpa [G] using hexp0.const_mul (-(1 / v))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_pos htend
  have hG1 : 0 - G 1 = (1 / v) * Real.exp (-v / 2) := by dsimp only [G]; ring_nf
  linarith

private lemma integral_Iio_neg_one_exp_neg_le (v : ℝ) (hv : 0 < v) :
    ∫ θ in Set.Iio (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) ≤ (1 / v) * Real.exp (-v / 2) := by
  have hcomp : ∫ θ in Set.Iic (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) =
      ∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) := by
    have h := integral_comp_neg_Ioi (c := (1 : ℝ)) (f := fun θ : ℝ ↦ Real.exp (-(v * θ ^ 2 / 2)))
    simpa [neg_sq] using h.symm
  have hle_iic : ∫ θ in Set.Iio (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) =
      ∫ θ in Set.Iic (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) :=
    setIntegral_congr_set Iio_ae_eq_Iic
  rw [hle_iic, hcomp]
  exact integral_Ioi_one_exp_neg_le v hv

private lemma poissonBinomial_small_var_bound {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (k : ℕ) (hv_pos : 0 < ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)))
    (hv4 : ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) ≤ 4) :
    |(TauCeti.Probability.poissonBinomialMeasure p).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)))) *
          Real.exp (-((k : ℝ) - ∑ i : ι, (p i : ℝ)) ^ 2 /
            (2 * ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))))| ≤
      200 / ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) := by
  set μ : ℝ := ∑ i : ι, (p i : ℝ)
  set v : ℝ := ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((k : ℝ) - μ) ^ 2 / (2 * v))
  have hP_nn : 0 ≤ (TauCeti.Probability.poissonBinomialMeasure p).real {k} := measureReal_nonneg
  have hG_nn : 0 ≤ G := by positivity
  have hP_le : (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤ 4 / v :=
    measureReal_le_one.trans ((one_le_div hv_pos).mpr hv4)
  have hG_le : G ≤ 4 / v := by
    have hexp1 : Real.exp (-((k : ℝ) - μ) ^ 2 / (2 * v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by positivity))
    have hsqrt_ge : Real.sqrt v ≤ Real.sqrt (2 * Real.pi * v) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left hv_pos.le (by linarith [Real.two_le_pi]))
    have h1 : 1 / Real.sqrt (2 * Real.pi * v) ≤ 1 / Real.sqrt v :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hv_pos) hsqrt_ge
    have h2 : 1 / Real.sqrt v ≤ 2 / v := by
      have hsd2 : Real.sqrt v ≤ 2 := by
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact (Real.sqrt_le_sqrt hv4).trans_eq h4
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hv_pos) hv_pos, one_mul]
      calc v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv_pos.le).symm
        _ ≤ Real.sqrt v * 2 := mul_le_mul_of_nonneg_left hsd2 (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt v := mul_comm _ _
    calc G ≤ (1 / Real.sqrt (2 * Real.pi * v)) * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = 1 / Real.sqrt (2 * Real.pi * v) := mul_one _
      _ ≤ 2 / v := h1.trans h2
      _ ≤ 4 / v := div_le_div_of_nonneg_right (by norm_num) hv_pos.le
  have htri : |(TauCeti.Probability.poissonBinomialMeasure p).real {k} - G| ≤ 4 / v + 4 / v := by
    rw [abs_le]; constructor <;> linarith
  calc |(TauCeti.Probability.poissonBinomialMeasure p).real {k} - G|
      ≤ 4 / v + 4 / v := htri
    _ = 8 / v := by ring
    _ ≤ 200 / v := div_le_div_of_nonneg_right (by norm_num) hv_pos.le

private lemma poissonBinomial_inner_diff_bound {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    let v : ℝ := ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))
    ‖(∏ i : ι,
          (Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
            (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) -
        ∏ i : ι, Complex.exp (-(((p i : ℝ) * (1 - (p i : ℝ)) * θ ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) := by
  classical
  let v : ℝ := ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))
  let a : ι → ℂ := fun i ↦
    Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
      (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  let b : ι → ℂ := fun i ↦
    Complex.exp (-(((p i : ℝ) * (1 - (p i : ℝ)) * θ ^ 2 / 2 : ℝ) : ℂ))
  let eFac : ι → ℝ := fun i ↦ Real.exp (-((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5)
  have ha_norm : ∀ i : ι, ‖a i‖ ≤ eFac i := fun i ↦ by
    dsimp only [a, eFac]
    rw [norm_mul,
      show -Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ) =
        ((-(θ * (p i : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_charFun_bernoulli_le_exp (p i)
      ((abs_le.mpr hθ).trans (by linarith [Real.two_le_pi]))
  have hb_norm : ∀ i : ι, ‖b i‖ ≤ eFac i := fun i ↦ by
    dsimp only [b, eFac]
    rw [show -(((p i : ℝ) * (1 - (p i : ℝ)) * θ ^ 2 / 2 : ℝ) : ℂ) =
        ((-((p i : ℝ) * (1 - (p i : ℝ)) * θ ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_exp_ofReal]
    apply Real.exp_le_exp.mpr
    have hq : 0 ≤ (p i : ℝ) * (1 - (p i : ℝ)) :=
      mul_nonneg (unitInterval.nonneg _) (sub_nonneg.mpr (unitInterval.le_one _))
    nlinarith [sq_nonneg θ]
  have heFac_inv : ∀ i : ι, 1 / eFac i ≤ 2 := fun i ↦ by
    dsimp only [eFac]
    have harg_le : ((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5 ≤ 1 / 20 := by
      have hq_le : (p i : ℝ) * (1 - (p i : ℝ)) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((p i : ℝ) - 1 / 2)]
      have hθ_sq : θ ^ 2 ≤ 1 := by
        rw [← sq_abs]
        have := abs_le.mpr hθ
        nlinarith [abs_nonneg θ]
      nlinarith [unitInterval.nonneg (p i), sub_nonneg.mpr (unitInterval.le_one (p i))]
    have h1w : (1 / 2 : ℝ) ≤ Real.exp (-(((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5)) := by
      have hsub := Real.add_one_le_exp (-(((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5))
      linarith
    have hneg_eq : -((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5 =
        -(((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5) := by ring
    rw [hneg_eq, one_div, inv_le_comm₀ (Real.exp_pos _) zero_lt_two]
    linarith [h1w]
  have heq_s : ∀ s : Finset ι,
      ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤
        (∑ i ∈ s, 2 * ‖a i - b i‖) * ∏ i ∈ s, eFac i := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
        Finset.prod_insert hj]
      have hsplit : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
          a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
      rw [hsplit]
      have hpb : ‖∏ i ∈ s, b i‖ ≤ ∏ i ∈ s, eFac i :=
        (TauCeti.norm_prod_le_prod_norm s b).trans
          (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hb_norm i)
      have h1 : ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ ≤
          eFac j * ((∑ i ∈ s, 2 * ‖a i - b i‖) * ∏ i ∈ s, eFac i) :=
        (norm_mul_le _ _).trans (mul_le_mul (ha_norm j) ih (norm_nonneg _) (Real.exp_pos _).le)
      have hej_pos : 0 < eFac j := Real.exp_pos _
      have h2_fac : ‖a j - b j‖ ≤ (2 * ‖a j - b j‖) * eFac j := by
        have h1e : 1 ≤ 2 * eFac j := by
          have hinv := heFac_inv j
          rw [one_div] at hinv
          calc (1 : ℝ) = (eFac j)⁻¹ * eFac j := (inv_mul_cancel₀ hej_pos.ne').symm
            _ ≤ 2 * eFac j := mul_le_mul_of_nonneg_right hinv hej_pos.le
        calc ‖a j - b j‖ = ‖a j - b j‖ * 1 := (mul_one _).symm
          _ ≤ ‖a j - b j‖ * (2 * eFac j) := mul_le_mul_of_nonneg_left h1e (norm_nonneg _)
          _ = (2 * ‖a j - b j‖) * eFac j := by ring
      have h2 : ‖(a j - b j) * ∏ i ∈ s, b i‖ ≤
          (2 * ‖a j - b j‖) * (eFac j * ∏ i ∈ s, eFac i) := by
        calc ‖(a j - b j) * ∏ i ∈ s, b i‖
            ≤ ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := norm_mul_le _ _
          _ ≤ ((2 * ‖a j - b j‖) * eFac j) * ∏ i ∈ s, eFac i :=
              mul_le_mul h2_fac hpb (norm_nonneg _) (by positivity)
          _ = (2 * ‖a j - b j‖) * (eFac j * ∏ i ∈ s, eFac i) := by ring
      calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
          ≤ ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ + ‖(a j - b j) * ∏ i ∈ s, b i‖ :=
            norm_add_le _ _
        _ ≤ eFac j * ((∑ i ∈ s, 2 * ‖a i - b i‖) * ∏ i ∈ s, eFac i) +
              (2 * ‖a j - b j‖) * (eFac j * ∏ i ∈ s, eFac i) := add_le_add h1 h2
        _ = (2 * ‖a j - b j‖ + ∑ i ∈ s, 2 * ‖a i - b i‖) * (eFac j * ∏ i ∈ s, eFac i) := by ring
  have hprod_eFac : ∏ i : ι, eFac i = Real.exp (-v * θ ^ 2 / 5) := by
    dsimp only [eFac, v]
    rw [← Real.exp_sum]
    congr 1
    calc ∑ i : ι, -((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5
        = ∑ i : ι, ((p i : ℝ) * (1 - (p i : ℝ))) * (-(θ ^ 2 / 5)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) * (-(θ ^ 2 / 5)) := (Finset.sum_mul _ _ _).symm
      _ = -(∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5 := by ring
  have hsum_diff : ∑ i : ι, 2 * ‖a i - b i‖ ≤ (1 / 2 : ℝ) * v * |θ| ^ 3 := by
    calc ∑ i : ι, 2 * ‖a i - b i‖
        ≤ ∑ i : ι, 2 * ((1 / 4 : ℝ) * ((p i : ℝ) * (1 - (p i : ℝ))) * |θ| ^ 3) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_charFun_centered_bernoulli_sub_exp_le (p i)
              (abs_le.mpr hθ)) zero_le_two
      _ = ∑ i : ι, ((p i : ℝ) * (1 - (p i : ℝ))) * ((1 / 2 : ℝ) * |θ| ^ 3) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = v * ((1 / 2 : ℝ) * |θ| ^ 3) := (Finset.sum_mul _ _ _).symm
      _ = (1 / 2 : ℝ) * v * |θ| ^ 3 := by ring
  calc ‖∏ i : ι, a i - ∏ i : ι, b i‖
      ≤ (∑ i : ι, 2 * ‖a i - b i‖) * ∏ i : ι, eFac i := heq_s Finset.univ
    _ = (∑ i : ι, 2 * ‖a i - b i‖) * Real.exp (-v * θ ^ 2 / 5) := by rw [hprod_eFac]
    _ ≤ ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) :=
        mul_le_mul_of_nonneg_right hsum_diff (Real.exp_pos _).le

/-- **Quantitative Gaussian local approximation for Poisson–binomial point masses**: for any finite
family `p : ι → unitInterval` with total variance `v = ∑ i, p i * (1 - p i) > 0` and any `k : ℕ`,
`|(poissonBinomialMeasure p).real {k} -
  (1 / √(2 * π * v)) * exp (-(k - ∑ i, p i)² / (2 * v))| ≤ 200 / v`. -/
theorem abs_poissonBinomialMeasure_real_singleton_sub_gaussian_le
    {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (hv : 0 < ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) (k : ℕ) :
    |(TauCeti.Probability.poissonBinomialMeasure p).real {k} -
        (1 / Real.sqrt (2 * Real.pi * ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)))) *
          Real.exp (-((k : ℝ) - ∑ i : ι, (p i : ℝ)) ^ 2 /
            (2 * ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))))| ≤
      200 / ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) := by
  by_cases hv4 : ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) ≤ 4
  · exact poissonBinomial_small_var_bound p k hv hv4
  · push Not at hv4
    set μ : ℝ := ∑ i : ι, (p i : ℝ)
    set v : ℝ := ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))
    set G : ℝ := (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((k : ℝ) - μ) ^ 2 / (2 * v))
    have hv_pos : 0 < v := hv
    let ν : Measure ℕ := TauCeti.Probability.poissonBinomialMeasure p
    have hLHS_repr :
        ((ν.real {k} : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ in Set.Icc (-Real.pi) Real.pi,
              Complex.exp (-Complex.I * (θ : ℂ) * ((k : ℤ) : ℂ)) *
                charFun (ν.map (fun m : ℕ ↦ ((m : ℤ) : ℝ))) θ := by
      have h := ofReal_measureReal_eq_inv_two_pi_mul_setIntegral_Icc_charFun ν
        (Y := fun m : ℕ ↦ (m : ℤ)) Measurable.of_discrete (k : ℤ)
      have hset : {m : ℕ | (m : ℤ) = (k : ℤ)} = {k} := by ext m; simp
      rwa [hset] at h
    have hRHS_repr :
        (G : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ∫ θ : ℝ,
              Complex.exp (-Complex.I * (θ : ℂ) * (((k : ℝ) - μ : ℝ) : ℂ)) *
                Complex.exp (-((v * θ ^ 2 / 2 : ℝ) : ℂ)) :=
      ofReal_gaussianDensity_eq_inv_two_pi_mul_integral_cexp hv_pos ((k : ℝ) - μ)
    let φ : ℝ → ℂ := fun θ ↦
      Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ)) * charFun (ν.map (Nat.cast : ℕ → ℝ)) θ
    let g : ℝ → ℂ := fun θ ↦ Complex.exp (-((v * θ ^ 2 / 2 : ℝ) : ℂ))
    let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (θ : ℂ) * (((k : ℝ) - μ : ℝ) : ℂ))
    have he_norm : ∀ θ : ℝ, ‖e θ‖ = 1 := fun θ ↦ by
      dsimp only [e]
      rw [show -Complex.I * (θ : ℂ) * (((k : ℝ) - μ : ℝ) : ℂ) =
          ((-(θ * ((k : ℝ) - μ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hg_norm : ∀ θ : ℝ, ‖g θ‖ = Real.exp (-(v * θ ^ 2 / 2)) := fun θ ↦ by
      dsimp only [g]
      rw [show -((v * θ ^ 2 / 2 : ℝ) : ℂ) = ((-(v * θ ^ 2 / 2) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp_ofReal]
    have hφ_prod : ∀ θ : ℝ, φ θ =
        ∏ i : ι,
          (Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
            (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := fun θ ↦ by
      dsimp only [φ, μ]
      rw [TauCeti.Probability.charFun_map_cast_poissonBinomialMeasure]
      have hexp_sum : Complex.exp (-Complex.I * (θ : ℂ) * ((∑ i : ι, (p i : ℝ) : ℝ) : ℂ)) =
          ∏ i : ι, Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) := by
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.mul_sum]
      rw [hexp_sum, ← Finset.prod_mul_distrib]
    have hg_prod : ∀ θ : ℝ, g θ =
        ∏ i : ι, Complex.exp (-(((p i : ℝ) * (1 - (p i : ℝ)) * θ ^ 2 / 2 : ℝ) : ℂ)) := fun θ ↦ by
      dsimp only [g, v]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      calc -((∑ i : ι, (p i : ℂ) * (1 - (p i : ℂ))) * (θ : ℂ) ^ 2 / 2)
          = (∑ i : ι, (p i : ℂ) * (1 - (p i : ℂ))) * (-(θ : ℂ) ^ 2 / 2) := by ring
        _ = ∑ i : ι, ((p i : ℂ) * (1 - (p i : ℂ))) * (-(θ : ℂ) ^ 2 / 2) := Finset.sum_mul _ _ _
        _ = ∑ i : ι, -((p i : ℂ) * (1 - (p i : ℂ)) * (θ : ℂ) ^ 2 / 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hLHS_eφ :
        ((ν.real {k} : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in Set.Icc (-Real.pi) Real.pi, e θ * φ θ := by
      rw [hLHS_repr]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
      dsimp only [e, φ]
      have hcast_eq : (ν.map (fun m : ℕ ↦ ((m : ℤ) : ℝ))) = ν.map (Nat.cast : ℕ → ℝ) := rfl
      rw [hcast_eq, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    have hg_int : Integrable (fun θ : ℝ ↦ Real.exp (-(v * θ ^ 2 / 2))) := by
      simpa [show -(v / 2) = -v / 2 by ring] using
        (integrable_exp_neg_mul_sq (half_pos hv_pos)).congr (.of_forall fun θ ↦ by
          dsimp only; congr 1; ring_nf)
    have heg_int : Integrable (fun θ : ℝ ↦ e θ * g θ) :=
      hg_int.mono' (by fun_prop) (ae_of_all _ fun θ ↦ by rw [norm_mul, he_norm, one_mul, hg_norm])
    have hsplit : ∫ θ : ℝ, e θ * g θ =
        (∫ θ in Set.Icc (-Real.pi) Real.pi, e θ * g θ) +
          ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, e θ * g θ :=
      (MeasureTheory.integral_add_compl measurableSet_Icc heg_int).symm
    have hcont_φ : Continuous φ :=
      ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (-Complex.I * (θ : ℂ) * (μ : ℂ))).mul continuous_charFun)
    have heφ_intOn : IntegrableOn (fun θ : ℝ ↦ e θ * φ θ) (Set.Icc (-Real.pi) Real.pi) :=
      ((by fun_prop : Continuous e).mul hcont_φ).continuousOn.integrableOn_Icc
    have hdiff_repr :
        ((ν.real {k} - G : ℝ) : ℂ) =
          (2 * (Real.pi : ℂ))⁻¹ *
            ((∫ θ in Set.Icc (-Real.pi) Real.pi, e θ * (φ θ - g θ)) -
              ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, e θ * g θ) := by
      rw [Complex.ofReal_sub, hLHS_eφ, hRHS_repr, hsplit, ← mul_sub]
      congr 1
      rw [sub_add_eq_sub_sub, ← integral_sub heφ_intOn heg_int.integrableOn]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
      ring
    have hnorm_diff :
        |ν.real {k} - G| ≤
          (2 * Real.pi)⁻¹ *
            ((∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖) +
              ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2))) := by
      have h1 : ‖∫ θ in Set.Icc (-Real.pi) Real.pi, e θ * (φ θ - g θ)‖ ≤
          ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖ := by
        calc ‖∫ θ in Set.Icc (-Real.pi) Real.pi, e θ * (φ θ - g θ)‖
            ≤ ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖e θ * (φ θ - g θ)‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖ :=
              setIntegral_congr_fun measurableSet_Icc fun θ _ ↦ by
                rw [norm_mul, he_norm, one_mul]
      have h2 : ‖∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, e θ * g θ‖ ≤
          ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2)) := by
        calc ‖∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, e θ * g θ‖
            ≤ ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, ‖e θ * g θ‖ :=
              norm_integral_le_integral_norm _
          _ = ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2)) :=
              setIntegral_congr_fun measurableSet_Icc.compl fun θ _ ↦ by
                rw [norm_mul, he_norm, one_mul, hg_norm]
      have hpref : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
        simp [abs_of_pos Real.pi_pos]
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_repr, norm_mul, hpref]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by positivity)
    have hφ_norm : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        ‖φ θ‖ ≤ Real.exp (-v * θ ^ 2 / 5) := fun θ hθ ↦ by
      rw [hφ_prod]
      have hle1 := TauCeti.norm_prod_le_prod_norm (Finset.univ : Finset ι) fun i ↦
        Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
          (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      have hterm : ∀ i : ι,
          ‖Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
              (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
            Real.exp (-((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5) := fun i ↦ by
        rw [norm_mul,
          show -Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ) =
            ((-(θ * (p i : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact norm_charFun_bernoulli_le_exp (p i) (abs_le.mpr hθ)
      have hprod_exp :
          ∏ i : ι, Real.exp (-((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5) =
            Real.exp (-v * θ ^ 2 / 5) := by
        rw [← Real.exp_sum]
        congr 1
        dsimp only [v]
        calc ∑ i : ι, -((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5
            = ∑ i : ι, ((p i : ℝ) * (1 - (p i : ℝ))) * (-(θ ^ 2 / 5)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ = (∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) * (-(θ ^ 2 / 5)) :=
              (Finset.sum_mul _ _ _).symm
          _ = -(∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5 := by ring
      calc ‖∏ i : ι,
              (Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
                (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))‖
          ≤ ∏ i : ι,
              ‖Complex.exp (-Complex.I * (θ : ℂ) * ((p i : ℝ) : ℂ)) *
                (1 - (p i : ℂ) + (p i : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := hle1
        _ ≤ ∏ i : ι, Real.exp (-((p i : ℝ) * (1 - (p i : ℝ))) * θ ^ 2 / 5) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hterm i
        _ = Real.exp (-v * θ ^ 2 / 5) := hprod_exp
    have hdiff_inner : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
        ‖φ θ - g θ‖ ≤ ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) := fun θ hθ ↦ by
      rw [hφ_prod, hg_prod]
      exact poissonBinomial_inner_diff_bound p hθ
    have hcont_diff : Continuous (fun θ : ℝ ↦ ‖φ θ - g θ‖) :=
      (hcont_φ.sub (by fun_prop)).norm
    have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hIcc_split :
        ∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖ =
          (∫ θ in Set.Icc (-Real.pi) (-1), ‖φ θ - g θ‖) +
            (∫ θ in Set.Icc (-1 : ℝ) 1, ‖φ θ - g θ‖) +
            (∫ θ in Set.Icc (1 : ℝ) Real.pi, ‖φ θ - g θ‖) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have h12 :
          ∫ θ in (-Real.pi)..Real.pi, ‖φ θ - g θ‖ =
            (∫ θ in (-Real.pi)..(-1), ‖φ θ - g θ‖) + ∫ θ in (-1 : ℝ)..Real.pi, ‖φ θ - g θ‖ :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_diff.intervalIntegrable _ _) (hcont_diff.intervalIntegrable _ _)).symm
      have h23 :
          ∫ θ in (-1 : ℝ)..Real.pi, ‖φ θ - g θ‖ =
            (∫ θ in (-1 : ℝ)..1, ‖φ θ - g θ‖) + ∫ θ in (1 : ℝ)..Real.pi, ‖φ θ - g θ‖ :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont_diff.intervalIntegrable _ _) (hcont_diff.intervalIntegrable _ _)).symm
      rw [h12, h23, ← add_assoc,
        intervalIntegral.integral_of_le (by linarith [Real.pi_gt_three] : (-Real.pi : ℝ) ≤ -1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le hpi_ge,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hint_inner_bound :
        ∫ θ in Set.Icc (-1 : ℝ) 1, ‖φ θ - g θ‖ ≤ 25 / v := by
      have hIcc_sym :
          ∫ θ in Set.Icc (-1 : ℝ) 1, ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) =
            2 * ∫ θ in Set.Ioo (0 : ℝ) 1,
              ((1 / 2 : ℝ) * v * θ ^ 3) * Real.exp (-(v / 5) * θ ^ 2) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have heven : Function.Even
            (fun θ : ℝ ↦ ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5)) := fun θ ↦ by
          simp [abs_neg]
        have h01 := intervalIntegral.integral_comp_neg
          (f := fun θ : ℝ ↦ ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5))
          (a := (-1 : ℝ)) (b := (0 : ℝ))
        have hadd := (intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun θ : ℝ ↦
              ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5)).intervalIntegrable
            (-1) 0 (μ := volume))
          ((by fun_prop : Continuous fun θ : ℝ ↦
              ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5)).intervalIntegrable
            0 1 (μ := volume))).symm
        rw [hadd]
        have hflip : ∫ θ in (-1 : ℝ)..0, ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) =
            ∫ θ in (0 : ℝ)..1, ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) := by
          have h01' : ∫ x in (-1 : ℝ)..0,
                ((1 / 2 : ℝ) * v * |-x| ^ 3) * Real.exp (-v * (-x) ^ 2 / 5) =
              ∫ x in (0 : ℝ)..1,
                ((1 / 2 : ℝ) * v * |x| ^ 3) * Real.exp (-v * x ^ 2 / 5) := by
            simpa only [neg_zero, neg_neg] using h01
          rw [← h01']
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp [abs_neg]
        rw [hflip, ← two_mul, intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo (μ := volume)]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
        rw [abs_of_pos hθ.1]; ring_nf
      have hint_dom : IntegrableOn
          (fun θ : ℝ ↦ ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5))
          (Set.Icc (-1 : ℝ) 1) :=
        (by fun_prop : Continuous fun θ : ℝ ↦
          ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5)).continuousOn.integrableOn_Icc
      have hmono : ∫ θ in Set.Icc (-1 : ℝ) 1, ‖φ θ - g θ‖ ≤
          ∫ θ in Set.Icc (-1 : ℝ) 1, ((1 / 2 : ℝ) * v * |θ| ^ 3) * Real.exp (-v * θ ^ 2 / 5) :=
        setIntegral_mono_on hcont_diff.continuousOn.integrableOn_Icc hint_dom
          measurableSet_Icc hdiff_inner
      have hIoo_le : ∫ θ in Set.Ioo (0 : ℝ) 1, θ ^ 3 * Real.exp (-(v / 5) * θ ^ 2) ≤
          25 / (2 * v ^ 2) := by
        have h1 := integral_Ioo_zero_one_cubed_exp_neg_le (v / 5) (by positivity)
        have hid : 1 / (2 * (v / 5) ^ 2) = 25 / (2 * v ^ 2) := by
          field_simp [hv_pos.ne']; ring
        linarith
      have hpull :
          ∫ θ in Set.Ioo (0 : ℝ) 1, ((1 / 2 : ℝ) * v * θ ^ 3) * Real.exp (-(v / 5) * θ ^ 2) =
            ((1 / 2 : ℝ) * v) *
              ∫ θ in Set.Ioo (0 : ℝ) 1, θ ^ 3 * Real.exp (-(v / 5) * θ ^ 2) := by
        rw [← integral_const_mul]
        congr 1; ext θ; ring
      rw [hIcc_sym, hpull] at hmono
      calc ∫ θ in Set.Icc (-1 : ℝ) 1, ‖φ θ - g θ‖
          ≤ 2 * (((1 / 2 : ℝ) * v) *
              ∫ θ in Set.Ioo (0 : ℝ) 1, θ ^ 3 * Real.exp (-(v / 5) * θ ^ 2)) := hmono
        _ ≤ 2 * (((1 / 2 : ℝ) * v) * (25 / (2 * v ^ 2))) := by gcongr
        _ = 25 / (2 * v) := by field_simp [hv_pos.ne']
        _ ≤ 25 / v := div_le_div_of_nonneg_left (by norm_num) hv_pos (by linarith)
    have houter_pt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 1 ≤ |θ| →
        ‖φ θ - g θ‖ ≤ 2 * Real.exp (-v / 5) := fun θ hθ habs ↦ by
      have hθ_sq : 1 ≤ θ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ]
      have hφ_le : ‖φ θ‖ ≤ Real.exp (-v / 5) :=
        (hφ_norm θ hθ).trans (Real.exp_le_exp.mpr (by nlinarith))
      have hg_le : ‖g θ‖ ≤ Real.exp (-v / 5) := by
        rw [hg_norm]; exact Real.exp_le_exp.mpr (by nlinarith)
      linarith [norm_sub_le (φ θ) (g θ)]
    have hexp_neg_v5 : Real.exp (-v / 5) ≤ 50 / v ^ 2 := by
      have h2 := Real.pow_div_factorial_le_exp (v / 5) (by positivity) 2
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-v / 5)).le
      rw [← Real.exp_add, show v / 5 + -v / 5 = 0 by ring, Real.exp_zero] at hmul
      have hfac : ((v / 5) ^ 2 / (Nat.factorial 2 : ℝ)) = v ^ 2 / 50 := by
        norm_num [Nat.factorial]; ring
      rw [hfac] at hmul
      have hpos50 : (0 : ℝ) < v ^ 2 / 50 := by positivity
      calc Real.exp (-v / 5) = (Real.exp (-v / 5) * (v ^ 2 / 50)) / (v ^ 2 / 50) := by
            field_simp [hv_pos.ne']
        _ ≤ 1 / (v ^ 2 / 50) := by
            rw [mul_comm]; exact div_le_div_of_nonneg_right hmul hpos50.le
        _ = 50 / v ^ 2 := by field_simp [hv_pos.ne']
    have hint_right : ∫ θ in Set.Icc (1 : ℝ) Real.pi, ‖φ θ - g θ‖ ≤ 100 / v := by
      have hconst : ∫ θ in Set.Icc (1 : ℝ) Real.pi, ‖φ θ - g θ‖ ≤
          ∫ _ in Set.Icc (1 : ℝ) Real.pi, (2 * Real.exp (-v / 5)) :=
        setIntegral_mono_on hcont_diff.continuousOn.integrableOn_Icc
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun θ hθ ↦
          houter_pt θ ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ (hθ.1.trans (le_abs_self θ))
      rw [setIntegral_const, Real.volume_real_Icc_of_le hpi_ge, smul_eq_mul] at hconst
      have hpi1 : Real.pi - 1 ≤ 4 := by linarith [Real.pi_lt_four]
      calc ∫ θ in Set.Icc (1 : ℝ) Real.pi, ‖φ θ - g θ‖
          ≤ 4 * (2 * (50 / v ^ 2)) :=
            hconst.trans (mul_le_mul hpi1 (mul_le_mul_of_nonneg_left hexp_neg_v5 zero_le_two)
              (by positivity) (by norm_num))
        _ = 400 / v ^ 2 := by ring
        _ ≤ 100 / v := by
            rw [div_le_div_iff₀ (pow_pos hv_pos 2) hv_pos]; nlinarith
    have hint_left : ∫ θ in Set.Icc (-Real.pi) (-1), ‖φ θ - g θ‖ ≤ 100 / v := by
      have hconst : ∫ θ in Set.Icc (-Real.pi) (-1), ‖φ θ - g θ‖ ≤
          ∫ _ in Set.Icc (-Real.pi) (-1), (2 * Real.exp (-v / 5)) :=
        setIntegral_mono_on hcont_diff.continuousOn.integrableOn_Icc
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun θ hθ ↦
          houter_pt θ ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩
            (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith [Real.pi_gt_three]),
        smul_eq_mul] at hconst
      have hpi1 : -1 - -Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      calc ∫ θ in Set.Icc (-Real.pi) (-1), ‖φ θ - g θ‖
          ≤ 4 * (2 * (50 / v ^ 2)) :=
            hconst.trans (mul_le_mul hpi1 (mul_le_mul_of_nonneg_left hexp_neg_v5 zero_le_two)
              (by positivity) (by norm_num))
        _ = 400 / v ^ 2 := by ring
        _ ≤ 100 / v := by
            rw [div_le_div_iff₀ (pow_pos hv_pos 2) hv_pos]; nlinarith
    have hint_tail :
        ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2)) ≤ 2 / v := by
      have hsub : (Set.Icc (-Real.pi) Real.pi)ᶜ ⊆ Set.Ioi 1 ∪ Set.Iio (-1) := by
        intro θ hθ
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hθ
        rcases hθ with hlt | hgt
        · exact Or.inr (lt_of_lt_of_le hlt (by linarith [Real.pi_gt_three]))
        · exact Or.inl (lt_of_le_of_lt hpi_ge hgt)
      have hmono_set := setIntegral_mono_set hg_int.integrableOn
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (Eventually.of_forall hsub)
      have hunion :
          ∫ θ in Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) =
            (∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(v * θ ^ 2 / 2))) +
              ∫ θ in Set.Iio (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) :=
        setIntegral_union (Set.disjoint_left.mpr fun θ (h1 : 1 < θ) (h2 : θ < -1) ↦ by linarith)
          measurableSet_Iio hg_int.integrableOn hg_int.integrableOn
      have hexp_le1 : Real.exp (-v / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hIoi' : ∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) ≤ 1 / v :=
        (integral_Ioi_one_exp_neg_le v hv_pos).trans
          (mul_le_of_le_one_right (by positivity) hexp_le1)
      have hIio' : ∫ θ in Set.Iio (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) ≤ 1 / v :=
        (integral_Iio_neg_one_exp_neg_le v hv_pos).trans
          (mul_le_of_le_one_right (by positivity) hexp_le1)
      calc ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2))
          ≤ ∫ θ in Set.Ioi (1 : ℝ) ∪ Set.Iio (-1 : ℝ),
              Real.exp (-(v * θ ^ 2 / 2)) := hmono_set
        _ = (∫ θ in Set.Ioi (1 : ℝ), Real.exp (-(v * θ ^ 2 / 2))) +
              ∫ θ in Set.Iio (-1 : ℝ), Real.exp (-(v * θ ^ 2 / 2)) := hunion
        _ ≤ 1 / v + 1 / v := add_le_add hIoi' hIio'
        _ = 2 / v := by ring
    have htotal :
        (∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖) +
          ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2)) ≤ 227 / v := by
      calc (∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖) +
              ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2))
          = (∫ θ in Set.Icc (-Real.pi) (-1), ‖φ θ - g θ‖) +
              (∫ θ in Set.Icc (-1 : ℝ) 1, ‖φ θ - g θ‖) +
              (∫ θ in Set.Icc (1 : ℝ) Real.pi, ‖φ θ - g θ‖) +
              ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2)) := by
            rw [hIcc_split]
        _ ≤ 100 / v + 25 / v + 100 / v + 2 / v := by gcongr
        _ = 227 / v := by ring
    have hinv_pi : (2 * Real.pi)⁻¹ ≤ 1 / 6 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    calc |ν.real {k} - G|
        ≤ (2 * Real.pi)⁻¹ *
            ((∫ θ in Set.Icc (-Real.pi) Real.pi, ‖φ θ - g θ‖) +
              ∫ θ in (Set.Icc (-Real.pi) Real.pi)ᶜ, Real.exp (-(v * θ ^ 2 / 2))) := hnorm_diff
      _ ≤ (1 / 6 : ℝ) * (227 / v) := mul_le_mul hinv_pi htotal (by positivity) (by norm_num)
      _ = 227 / (6 * v) := by ring
      _ ≤ 200 / v := by rw [div_le_div_iff₀ (by positivity) hv_pos]; nlinarith

/-- Quantitative upper bound on any point mass of `TauCeti.Probability.poissonBinomialMeasure`:
if `v = ∑ i, p i * (1 - p i) > 0`, then
`(poissonBinomialMeasure p).real {k} ≤ 1 / √(2 * π * v) + 200 / v`. -/
theorem poissonBinomialMeasure_real_singleton_le_inv_sqrt
    {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (hv : 0 < ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) (k : ℕ) :
    (TauCeti.Probability.poissonBinomialMeasure p).real {k} ≤
      1 / Real.sqrt (2 * Real.pi * ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))) +
        200 / ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ)) := by
  set μ : ℝ := ∑ i : ι, (p i : ℝ)
  set v : ℝ := ∑ i : ι, (p i : ℝ) * (1 - (p i : ℝ))
  have hloc := abs_poissonBinomialMeasure_real_singleton_sub_gaussian_le p hv k
  have hexp1 : Real.exp (-((k : ℝ) - μ) ^ 2 / (2 * v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hG_le :
      (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((k : ℝ) - μ) ^ 2 / (2 * v)) ≤
        1 / Real.sqrt (2 * Real.pi * v) :=
    mul_le_of_le_one_right (by positivity) hexp1
  linarith [(abs_le.mp hloc).2]

private lemma exp_sub_one_abs_le_two_mul_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hb := Real.abs_exp_sub_one_sub_id_le hx
  have hsq : x ^ 2 ≤ |x| := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have htri := abs_add_le (Real.exp x - 1 - x) x
  rw [show Real.exp x - 1 - x + x = Real.exp x - 1 by ring] at htri
  linarith [abs_nonneg x]

private lemma abs_log_one_add_le_two_mul {y : ℝ} (hy : -(1 / 2 : ℝ) ≤ y) :
    |Real.log (1 + y)| ≤ 2 * |y| := by
  have h1y : 0 < 1 + y := by linarith
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hy0]
    linarith [Real.log_le_sub_one_of_pos h1y]
  · have hinv : Real.log (1 / (1 + y)) ≤ 1 / (1 + y) - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr h1y)
    rw [Real.log_div one_ne_zero h1y.ne', Real.log_one, zero_sub] at hinv
    have hdiv : 1 / (1 + y) - 1 ≤ -2 * y := by
      rw [sub_le_iff_le_add, div_le_iff₀ h1y]; nlinarith
    rw [abs_of_nonpos (Real.log_nonpos h1y.le (by linarith)), abs_of_nonpos hy0]
    linarith

private lemma abs_binomial_near_mode_log_ratio_eq {m k r : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (hmr : k + r = m) {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {Δ u w : ℝ} (hu_ge : -(1 / 2 : ℝ) ≤ u) (hw_ge : -(1 / 2 : ℝ) ≤ w)
    (hk_eq : (k : ℝ) = (m : ℝ) * (q : ℝ) * (1 + u))
    (hr_eq : (r : ℝ) = (m : ℝ) * (1 - (q : ℝ)) * (1 + w))
    (hu_def : u = Δ / ((m : ℝ) * (q : ℝ))) (hw_def : w = -Δ / ((m : ℝ) * (1 - (q : ℝ)))) :
    let v : ℝ := (m : ℝ) * (q : ℝ) * (1 - (q : ℝ))
    let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
    let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
    Real.log ((binomial m q).real {k}) -
        Real.log ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-Δ ^ 2 / (2 * v))) =
      (S m - S k - S r) - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w)) -
        ((m : ℝ) * (q : ℝ) * klFun u + (m : ℝ) * (1 - (q : ℝ)) * klFun w) := by
  set v : ℝ := (m : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
  let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hmq_pos : 0 < (m : ℝ) * (q : ℝ) := mul_pos hm_pos hq0
  have hmq'_pos : 0 < (m : ℝ) * (1 - (q : ℝ)) := mul_pos hm_pos (sub_pos.mpr hq1)
  have hv_pos : 0 < v := mul_pos hmq_pos (sub_pos.mpr hq1)
  have hfac_log : ∀ {a : ℕ}, 1 ≤ a →
      Real.log (Nat.factorial a : ℝ) =
        S a + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (a : ℝ)) + (a : ℝ) * Real.log (a : ℝ) -
          (a : ℝ) := fun {a} ha ↦ by
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hst_pos : 0 < Stirling.stirlingSeq a := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ha; exact Stirling.stirlingSeq'_pos j
    have hlog_div : S a = Real.log (Stirling.stirlingSeq a) - Real.log √Real.pi :=
      Real.log_div hst_pos.ne' (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hlog_div, Stirling.log_stirlingSeq_formula a, Real.log_sqrt Real.pi_pos.le,
      Real.log_mul (by norm_num) ha_pos.ne', Real.log_mul (by positivity) ha_pos.ne',
      Real.log_mul (by norm_num) Real.pi_pos.ne',
      Real.log_div ha_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hchoose_real : (m.choose k : ℝ) =
      (Nat.factorial m : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial r : ℝ)) := by
    have hnat : m.choose k * (Nat.factorial k * Nat.factorial r) = Nat.factorial m := by
      simpa [show m - k = r by omega, mul_assoc] using
        Nat.choose_mul_factorial_mul_factorial (show k ≤ m by omega)
    rw [eq_div_iff (by positivity)]; exact_mod_cast hnat
  have hlogP : Real.log ((binomial m q).real {k}) =
      (S m - S k - S r)
      + (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (m : ℝ))
          - Real.log (2 * Real.pi * (k : ℝ)) - Real.log (2 * Real.pi * (r : ℝ)))
      + ((m : ℝ) * Real.log (m : ℝ) - (k : ℝ) * Real.log (k : ℝ)
          - (r : ℝ) * Real.log (r : ℝ) - ((m : ℝ) - (k : ℝ) - (r : ℝ)))
      + ((k : ℝ) * Real.log (q : ℝ) + (r : ℝ) * Real.log (1 - (q : ℝ))) := by
    rw [binomial_real_singleton, show m - k = r by omega, hchoose_real,
      Real.log_mul (by positivity) (pow_pos (sub_pos.mpr hq1) r).ne',
      Real.log_mul (by positivity) (pow_pos hq0 k).ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, hfac_log hm, hfac_log hk, hfac_log hr]
    ring
  have hlog_sqrt :
      (1 / 2 : ℝ) * (Real.log (2 * Real.pi * (m : ℝ))
          - Real.log (2 * Real.pi * (k : ℝ)) - Real.log (2 * Real.pi * (r : ℝ))) =
        -(1 / 2 : ℝ) * Real.log (2 * Real.pi * v)
          - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w)) := by
    rw [Real.log_mul (by positivity) hm_pos.ne', Real.log_mul (by positivity) hk_pos.ne',
      Real.log_mul (by positivity) hr_pos.ne', Real.log_mul (by positivity) hv_pos.ne',
      hk_eq, hr_eq, Real.log_mul hmq_pos.ne' (by linarith),
      Real.log_mul hmq'_pos.ne' (by linarith),
      Real.log_mul hm_pos.ne' hq0.ne', Real.log_mul hm_pos.ne' (sub_pos.mpr hq1).ne',
      show v = (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) from rfl,
      Real.log_mul (mul_pos hm_pos hq0).ne' (sub_pos.mpr hq1).ne',
      Real.log_mul hm_pos.ne' hq0.ne']
    ring
  have hlog_kl :
      ((m : ℝ) * Real.log (m : ℝ) - (k : ℝ) * Real.log (k : ℝ)
          - (r : ℝ) * Real.log (r : ℝ) - ((m : ℝ) - (k : ℝ) - (r : ℝ)))
        + ((k : ℝ) * Real.log (q : ℝ) + (r : ℝ) * Real.log (1 - (q : ℝ))) =
      -((k : ℝ) * Real.log (1 + u) + (r : ℝ) * Real.log (1 + w)) := by
    have hmr_r : (m : ℝ) = (k : ℝ) + (r : ℝ) := by exact_mod_cast hmr.symm
    have hlog_k : Real.log (k : ℝ) = Real.log (m : ℝ) + Real.log (q : ℝ) + Real.log (1 + u) := by
      rw [hk_eq, Real.log_mul hmq_pos.ne' (by linarith), Real.log_mul hm_pos.ne' hq0.ne']
    have hlog_r :
        Real.log (r : ℝ) = Real.log (m : ℝ) + Real.log (1 - (q : ℝ)) + Real.log (1 + w) := by
      rw [hr_eq, Real.log_mul hmq'_pos.ne' (by linarith),
        Real.log_mul hm_pos.ne' (sub_pos.mpr hq1).ne']
    rw [hlog_k, hlog_r, hmr_r]; ring
  have hlogG : Real.log ((1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-Δ ^ 2 / (2 * v))) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * v) - Δ ^ 2 / (2 * v) := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', one_div, Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]; ring
  have hkl_expand :
      (k : ℝ) * Real.log (1 + u) + (r : ℝ) * Real.log (1 + w) - Δ ^ 2 / (2 * v) =
        (m : ℝ) * (q : ℝ) * klFun u + (m : ℝ) * (1 - (q : ℝ)) * klFun w := by
    dsimp only [klFun]; rw [hk_eq, hr_eq]
    have hlin : (m : ℝ) * (q : ℝ) * u + (m : ℝ) * (1 - (q : ℝ)) * w = 0 := by
      rw [hu_def, hw_def]; field_simp [hmq_pos.ne', hmq'_pos.ne']; ring
    have hquad : (m : ℝ) * (q : ℝ) * (u ^ 2 / 2) + (m : ℝ) * (1 - (q : ℝ)) * (w ^ 2 / 2) =
        Δ ^ 2 / (2 * v) := by
      rw [hu_def, hw_def]; dsimp only [v]; field_simp [hmq_pos.ne', hmq'_pos.ne']; ring
    linarith
  dsimp only [S, klFun] at hlogP hlog_kl hkl_expand ⊢
  linarith [hlogP, hlog_sqrt, hlog_kl, hlogG, hkl_expand]

private lemma abs_binomial_near_mode_from_log_bound {P G v Δ : ℝ} (hv_pos : 0 < v)
    (hP_pos : 0 < P) (hG_pos : 0 < G) (hΔ : |Δ| ≤ 1)
    (hG_def : G = (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-Δ ^ 2 / (2 * v)))
    (hE_bound : |Real.log P - Real.log G| ≤ 2 / v) (hv64 : 64 < v) :
    |P - 1 / Real.sqrt (2 * Real.pi * v)| ≤ 1000 / (v * Real.sqrt v) := by
  set sd : ℝ := Real.sqrt v
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos
  have hE_le_one : |Real.log P - Real.log G| ≤ 1 :=
    hE_bound.trans ((div_le_one hv_pos).mpr (by linarith))
  have hPG : |P - G| = G * |Real.exp (Real.log P - Real.log G) - 1| := by
    have hmul : P = G * Real.exp (Real.log P - Real.log G) := by
      rw [Real.exp_sub, Real.exp_log hP_pos, Real.exp_log hG_pos]
      field_simp [hG_pos.ne']
    conv_lhs => rw [hmul]
    rw [show G * Real.exp (Real.log P - Real.log G) - G =
        G * (Real.exp (Real.log P - Real.log G) - 1) by ring, abs_mul, abs_of_pos hG_pos]
  have hsqrt_le : sd ≤ Real.sqrt (2 * Real.pi * v) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hv_pos.le (by linarith [Real.two_le_pi]))
  have hG0_le : 1 / Real.sqrt (2 * Real.pi * v) ≤ 1 / sd :=
    one_div_le_one_div_of_le hsd_pos hsqrt_le
  have hneg_div : -Δ ^ 2 / (2 * v) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg Δ)) (by positivity)
  have hexp_le : Real.exp (-Δ ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.mpr hneg_div
  have hG_le_G0 : G ≤ 1 / Real.sqrt (2 * Real.pi * v) := by
    rw [hG_def]
    exact mul_le_of_le_one_right (by positivity) hexp_le
  have hPG_bound : |P - G| ≤ 4 / (v * sd) := by
    rw [hPG]
    have h2v : (1 / sd) * (2 * (2 / v)) = 4 / (v * sd) := by
      field_simp [hv_pos.ne', hsd_pos.ne']; ring
    calc G * |Real.exp (Real.log P - Real.log G) - 1|
        ≤ (1 / sd) * (2 * |Real.log P - Real.log G|) :=
          mul_le_mul (hG_le_G0.trans hG0_le)
            (exp_sub_one_abs_le_two_mul_of_abs_le_one hE_le_one) (abs_nonneg _) (by positivity)
      _ ≤ (1 / sd) * (2 * (2 / v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_bound zero_le_two) (by positivity)
      _ = 4 / (v * sd) := h2v
  have hG_diff : |G - 1 / Real.sqrt (2 * Real.pi * v)| ≤ 1 / (2 * v * sd) := by
    have hexp_ge : 1 - Δ ^ 2 / (2 * v) ≤ Real.exp (-Δ ^ 2 / (2 * v)) := by
      have h := Real.add_one_le_exp (-Δ ^ 2 / (2 * v))
      have h1 : 1 - Δ ^ 2 / (2 * v) = -Δ ^ 2 / (2 * v) + 1 := by ring
      exact h1 ▸ h
    have hΔ2 : Δ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg Δ]
    have h1exp : 1 - Real.exp (-Δ ^ 2 / (2 * v)) ≤ 1 / (2 * v) := by
      have hsub1 : 1 - Real.exp (-Δ ^ 2 / (2 * v)) ≤ Δ ^ 2 / (2 * v) :=
        sub_le_iff_le_add.mpr (by linarith)
      exact hsub1.trans (div_le_div_of_nonneg_right hΔ2 (by positivity))
    set g0 : ℝ := 1 / Real.sqrt (2 * Real.pi * v)
    have hG_sub_nn : 0 ≤ g0 - G := sub_nonneg.mpr hG_le_G0
    have hG_sub : g0 - G = g0 * (1 - Real.exp (-Δ ^ 2 / (2 * v))) := by
      rw [hG_def]; dsimp only [g0]; ring
    have hmul : g0 * (1 - Real.exp (-Δ ^ 2 / (2 * v))) ≤ (1 / sd) * (1 / (2 * v)) :=
      mul_le_mul hG0_le h1exp (sub_nonneg.mpr hexp_le) (by positivity)
    have h12 : (1 / sd) * (1 / (2 * v)) = 1 / (2 * v * sd) := by ring
    rw [← abs_neg, neg_sub, abs_of_nonneg hG_sub_nn, hG_sub]
    exact hmul.trans_eq h12
  have htot : |P - 1 / Real.sqrt (2 * Real.pi * v)| ≤ 4 / (v * sd) + 1 / (2 * v * sd) :=
    (abs_sub_le _ G _).trans (add_le_add hPG_bound hG_diff)
  have h1000 : 4 / (v * sd) + 1 / (2 * v * sd) ≤ 1000 / (v * sd) := by
    calc 4 / (v * sd) + 1 / (2 * v * sd) = (9 / 2 : ℝ) / (v * sd) := by
          field_simp [hv_pos.ne', hsd_pos.ne']; ring
      _ ≤ 1000 / (v * sd) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact htot.trans h1000

private lemma abs_binomial_near_mode_large_var {m k : ℕ} (hm : 1 ≤ m)
    {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hk : |(k : ℝ) - (m : ℝ) * (q : ℝ)| ≤ 1)
    (hv64 : 64 < (m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) :
    |(binomial m q).real {k} -
        1 / Real.sqrt (2 * Real.pi * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))))| ≤
      1000 / ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) *
        Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by
  set v : ℝ := (m : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  have hv_pos : 0 < v := by linarith
  have hv_le_mq : v ≤ (m : ℝ) * (q : ℝ) :=
    mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg m) hq0.le) (by linarith)
  have hv_le_mq' : v ≤ (m : ℝ) * (1 - (q : ℝ)) := by
    have hrew : v = ((m : ℝ) * (1 - (q : ℝ))) * (q : ℝ) := by dsimp only [v]; ring
    rw [hrew]; exact mul_le_of_le_one_right (by positivity) hq1.le
  set Δ : ℝ := (k : ℝ) - (m : ℝ) * (q : ℝ)
  have hΔ_abs_lt : |Δ| < (1 / 8 : ℝ) * v := by linarith
  have hk_gt : (7 / 8 : ℝ) * ((m : ℝ) * (q : ℝ)) < (k : ℝ) := by
    have h1 := (abs_lt.mp (hΔ_abs_lt.trans_le (by gcongr))).1
    dsimp only [Δ] at h1; linarith
  have hk_lt : (k : ℝ) < (m : ℝ) - (7 / 8 : ℝ) * ((m : ℝ) * (1 - (q : ℝ))) := by
    have h1 : Δ < (1 / 8 : ℝ) * ((m : ℝ) * (1 - (q : ℝ))) :=
      (le_abs_self Δ).trans_lt (hΔ_abs_lt.trans_le (by gcongr))
    dsimp only [Δ] at h1; linarith
  have hk_ge1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) < (k : ℝ) by nlinarith).le
  have hk_lt_m : k < m := by
    have h1 : (k : ℝ) < (m : ℝ) - 1 := by nlinarith
    exact_mod_cast (show (k : ℝ) < (m : ℝ) by linarith)
  set r : ℕ := m - k
  have hr_ge1 : 1 ≤ r := by omega
  have hmr : k + r = m := Nat.add_sub_of_le hk_lt_m.le
  have hr_r : (r : ℝ) = (m : ℝ) - (k : ℝ) := by rw [← hmr, Nat.cast_add]; ring
  have hmq_pos : 0 < (m : ℝ) * (q : ℝ) := by linarith
  have hmq'_pos : 0 < (m : ℝ) * (1 - (q : ℝ)) := by linarith
  set u : ℝ := Δ / ((m : ℝ) * (q : ℝ))
  set w : ℝ := -Δ / ((m : ℝ) * (1 - (q : ℝ)))
  have hu_ge : -(1 / 2 : ℝ) ≤ u := by
    have hu_abs : |u| < 1 / 8 := by
      rw [abs_div, abs_of_pos hmq_pos, div_lt_iff₀ hmq_pos]
      exact hΔ_abs_lt.trans_le (by gcongr)
    linarith [(abs_lt.mp hu_abs).1]
  have hw_ge : -(1 / 2 : ℝ) ≤ w := by
    have hw_abs : |w| < 1 / 8 := by
      rw [abs_div, abs_neg, abs_of_pos hmq'_pos, div_lt_iff₀ hmq'_pos]
      exact hΔ_abs_lt.trans_le (by gcongr)
    linarith [(abs_lt.mp hw_abs).1]
  have hk_eq_u : (k : ℝ) = (m : ℝ) * (q : ℝ) * (1 + u) := by
    dsimp only [u, Δ]; field_simp [hmq_pos.ne']; ring
  have hr_eq_w : (r : ℝ) = (m : ℝ) * (1 - (q : ℝ)) * (1 + w) := by
    rw [hr_r]; dsimp only [w, Δ]; field_simp [hmq'_pos.ne']; ring
  have hP_pos : 0 < (binomial m q).real {k} := by
    rw [binomial_real_singleton]; have := Nat.choose_pos hk_lt_m.le; positivity
  set G : ℝ := (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-Δ ^ 2 / (2 * v))
  have hG_pos : 0 < G := by positivity
  let S : ℕ → ℝ := fun a ↦ Real.log (Stirling.stirlingSeq a / √Real.pi)
  let klFun : ℝ → ℝ := fun y ↦ (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
  set E : ℝ := Real.log ((binomial m q).real {k}) - Real.log G
  have hE_eq : E =
      (S m - S k - S r) - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w)) -
        ((m : ℝ) * (q : ℝ) * klFun u + (m : ℝ) * (1 - (q : ℝ)) * klFun w) :=
    abs_binomial_near_mode_log_ratio_eq hm hk_ge1 hr_ge1 hmr hq0 hq1 hu_ge hw_ge
      hk_eq_u hr_eq_w rfl rfl
  have hv_le_m : v ≤ (m : ℝ) :=
    (mul_le_of_le_one_right hmq_pos.le (by linarith)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg m) hq1.le)
  have hS_bound : |S m - S k - S r| ≤ 1 / (3 * v) := by
    have hk_gt_var : (7 / 8 : ℝ) * v < (k : ℝ) :=
      (mul_le_mul_of_nonneg_left hv_le_mq (by norm_num)).trans_lt hk_gt
    have hr_gt_var : (7 / 8 : ℝ) * v < (r : ℝ) := by
      rw [hr_r]; linarith [mul_le_mul_of_nonneg_left hv_le_mq' (show (0 : ℝ) ≤ 7 / 8 by norm_num)]
    have hSm0 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hm
    have hSk0 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hk_ge1
    have hSr0 := Stirling.log_stirlingSeq_div_sqrt_pi_nonneg hr_ge1
    have hSm1 : S m ≤ 1 / (12 * v) := (Stirling.log_stirlingSeq_div_sqrt_pi_le hm).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hSk1 : S k ≤ 1 / (12 * ((7 / 8 : ℝ) * v)) :=
      (Stirling.log_stirlingSeq_div_sqrt_pi_le hk_ge1).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hSr1 : S r ≤ 1 / (12 * ((7 / 8 : ℝ) * v)) :=
      (Stirling.log_stirlingSeq_div_sqrt_pi_le hr_ge1).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
    have h12 : 1 / (12 * v) ≤ 1 / (3 * v) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h21 : 1 / (12 * ((7 / 8 : ℝ) * v)) + 1 / (12 * ((7 / 8 : ℝ) * v)) ≤ 1 / (3 * v) := by
      have hid21 : 1 / (12 * ((7 / 8 : ℝ) * v)) + 1 / (12 * ((7 / 8 : ℝ) * v)) =
          1 / ((21 / 4 : ℝ) * v) := by field_simp [hv_pos.ne']; norm_num
      rw [hid21]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hsqrt_bound : |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w))| ≤ 1 / v := by
    have huv_sum : |u| + |w| = |Δ| / v := by
      dsimp only [u, w]
      rw [abs_div, abs_div, abs_neg, abs_of_pos hmq_pos, abs_of_pos hmq'_pos]
      dsimp only [v]; field_simp [hmq_pos.ne', hmq'_pos.ne']; ring
    calc |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w))|
        = (1 / 2 : ℝ) * |Real.log (1 + u) + Real.log (1 + w)| := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (|Real.log (1 + u)| + |Real.log (1 + w)|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (2 * |u| + 2 * |w|) := by
          gcongr; exacts [abs_log_one_add_le_two_mul hu_ge, abs_log_one_add_le_two_mul hw_ge]
      _ = |Δ| / v := by linarith
      _ ≤ 1 / v := div_le_div_of_nonneg_right hk hv_pos.le
  have hkl_bound : |(m : ℝ) * (q : ℝ) * klFun u + (m : ℝ) * (1 - (q : ℝ)) * klFun w| ≤
      1 / (3 * v ^ 2) := by
    have hq_sq : (q : ℝ) ^ 2 + (1 - (q : ℝ)) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 2 * (q : ℝ) * (1 - (q : ℝ)) :=
        mul_nonneg (mul_nonneg zero_le_two hq0.le) (sub_nonneg.mpr hq1.le)
      linarith [show ((q : ℝ) + (1 - (q : ℝ))) ^ 2 = 1 by ring]
    have huv_cub :
        (m : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) + (m : ℝ) * (1 - (q : ℝ)) * (|w| ^ 3 / 3) ≤
          1 / (3 * v ^ 2) := by
      have hid :
          (m : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) + (m : ℝ) * (1 - (q : ℝ)) * (|w| ^ 3 / 3) =
            (|Δ| ^ 3 / (3 * v ^ 2)) * ((1 - (q : ℝ)) ^ 2 + (q : ℝ) ^ 2) := by
        dsimp only [u, w]
        rw [abs_div, abs_div, abs_neg, abs_of_pos hmq_pos, abs_of_pos hmq'_pos]
        dsimp only [v]; field_simp [hmq_pos.ne', hmq'_pos.ne']
      have hΔ3 : |Δ| ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg Δ) hk 3
      calc (m : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) + (m : ℝ) * (1 - (q : ℝ)) * (|w| ^ 3 / 3)
          = (|Δ| ^ 3 / (3 * v ^ 2)) * ((1 - (q : ℝ)) ^ 2 + (q : ℝ) ^ 2) := hid
        _ ≤ |Δ| ^ 3 / (3 * v ^ 2) := mul_le_of_le_one_right (by positivity) (by linarith)
        _ ≤ 1 / (3 * v ^ 2) := div_le_div_of_nonneg_right hΔ3 (by positivity)
    calc |(m : ℝ) * (q : ℝ) * klFun u + (m : ℝ) * (1 - (q : ℝ)) * klFun w|
        ≤ |(m : ℝ) * (q : ℝ) * klFun u| + |(m : ℝ) * (1 - (q : ℝ)) * klFun w| := abs_add_le _ _
      _ = (m : ℝ) * (q : ℝ) * |klFun u| + (m : ℝ) * (1 - (q : ℝ)) * |klFun w| := by
          rw [abs_mul, abs_of_pos hmq_pos, abs_mul, abs_of_pos hmq'_pos]
      _ ≤ (m : ℝ) * (q : ℝ) * (|u| ^ 3 / 3) + (m : ℝ) * (1 - (q : ℝ)) * (|w| ^ 3 / 3) := by
          gcongr; exacts [kl_remainder_abs_le hu_ge, kl_remainder_abs_le hw_ge]
      _ ≤ 1 / (3 * v ^ 2) := huv_cub
  have hE_bound : |E| ≤ 2 / v := by
    have hkl_v : 1 / (3 * v ^ 2) ≤ 1 / (3 * v) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h12 : |S m - S k - S r - (1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w))| ≤
        |S m - S k - S r| + |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w))| :=
      abs_sub _ _
    have h123 : |E| ≤ |S m - S k - S r| +
        |(1 / 2 : ℝ) * (Real.log (1 + u) + Real.log (1 + w))| +
        |(m : ℝ) * (q : ℝ) * klFun u + (m : ℝ) * (1 - (q : ℝ)) * klFun w| := by
      rw [hE_eq]
      exact (abs_sub _ _).trans (add_le_add h12 le_rfl)
    have hsum_div : 1 / (3 * v) + 1 / v + 1 / (3 * v) = (5 / 3 : ℝ) / v := by
      field_simp [hv_pos.ne']; ring
    have hle53 : (5 / 3 : ℝ) / v ≤ 2 / v :=
      div_le_div_of_nonneg_right (by norm_num) hv_pos.le
    linarith
  exact abs_binomial_near_mode_from_log_bound hv_pos hP_pos hG_pos hk rfl hE_bound hv64

/-- Sharp near-mode local approximation for `ProbabilityTheory.binomial`: for `1 ≤ m`,
`0 < q < 1`, and `k : ℕ` with `|k - m * q| ≤ 1`, letting `v = m * q * (1 - q)`,
`|Bin(m, q).real {k} - 1 / √(2 * π * v)| ≤ 1000 / (v * √v)`. -/
theorem abs_binomial_real_singleton_sub_inv_sqrt_le_of_abs_sub_le_one
    {m : ℕ} (hm : 1 ≤ m) {q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {k : ℕ} (hk : |(k : ℝ) - (m : ℝ) * (q : ℝ)| ≤ 1) :
    |(binomial m q).real {k} -
        1 / Real.sqrt (2 * Real.pi * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))))| ≤
      1000 / ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) *
        Real.sqrt ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ)))) := by
  set v : ℝ := (m : ℝ) * (q : ℝ) * (1 - (q : ℝ))
  set sd : ℝ := Real.sqrt v
  have hv_pos : 0 < v := mul_pos (mul_pos (Nat.cast_pos.mpr hm) hq0) (sub_pos.mpr hq1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hv_pos
  have hsqrt_le : sd ≤ Real.sqrt (2 * Real.pi * v) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hv_pos.le (by linarith [Real.two_le_pi]))
  by_cases hv64 : v ≤ 64
  · have hsd8 : sd ≤ 8 := by
      have hsq : sd ^ 2 ≤ 8 ^ 2 := by rw [Real.sq_sqrt hv_pos.le]; linarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hvsd_le : v * sd ≤ 512 := by nlinarith
    have hP_le : (binomial m q).real {k} ≤ 512 / (v * sd) :=
      measureReal_le_one.trans ((one_le_div (mul_pos hv_pos hsd_pos)).mpr hvsd_le)
    have hG0_le : 1 / Real.sqrt (2 * Real.pi * v) ≤ 64 / (v * sd) := by
      calc 1 / Real.sqrt (2 * Real.pi * v)
          ≤ 1 / sd := one_div_le_one_div_of_le hsd_pos hsqrt_le
        _ = v / (v * sd) := by field_simp [hv_pos.ne', hsd_pos.ne']
        _ ≤ 64 / (v * sd) := div_le_div_of_nonneg_right hv64 (by positivity)
    have hP_nn : 0 ≤ (binomial m q).real {k} := measureReal_nonneg
    have hG0_nn : 0 ≤ 1 / Real.sqrt (2 * Real.pi * v) := by positivity
    have htri : |(binomial m q).real {k} - 1 / Real.sqrt (2 * Real.pi * v)| ≤
        512 / (v * sd) + 64 / (v * sd) := by
      rw [abs_le]; constructor <;> linarith
    calc |(binomial m q).real {k} - 1 / Real.sqrt (2 * Real.pi * v)|
        ≤ 512 / (v * sd) + 64 / (v * sd) := htri
      _ = 576 / (v * sd) := by ring
      _ ≤ 1000 / (v * sd) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · push Not at hv64
    exact abs_binomial_near_mode_large_var hm hq0 hq1 hk hv64

end PoissonBinomialQuantitative

end Papers.arxiv_2205_08793
