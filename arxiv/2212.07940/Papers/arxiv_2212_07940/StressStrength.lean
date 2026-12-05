module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, V. M. Chacko, "A
   Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution",
   arXiv:2212.07940 (v1), https://arxiv.org/abs/2212.07940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07940.Distribution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Stress-Strength Reliability Model for $EGD(3, \lambda)$

This file formalizes the single-component stress-strength reliability $R = P(Y < X)$ for
independent strength $X \sim EGD(3, \lambda_1)$ and stress $Y \sim EGD(3, \lambda_2)$ from
Section 2 of Thomas and Chacko (2022), establishes the closed-form rational expression for $R$,
proves its symmetry, range $(0, 1)$, continuity, exact partial derivatives, and Fréchet gradient,
verifies the Section 4 simulation parameter values, and formalizes counterexamples documenting
two errata in the compiled preprint (`arXiv:2212.07940v1`).

## Main declarations

- `Papers.«arxiv-2212.07940».stressStrengthFormula`,
  `Papers.«arxiv-2212.07940».stressStrengthMidTerms`: closed-form rational reliability formula and
  its five-term intermediate decomposition.
- `Papers.«arxiv-2212.07940».prob_gt_eq_integral_pdf_mul_cdf`,
  `Papers.«arxiv-2212.07940».integral_pdf_mul_cdf_eq_formula`,
  `Papers.«arxiv-2212.07940».prob_gt_egd_eq_stressStrengthFormula`: exact integral and closed-form
  identities for $P(Y < X)$.
- `Papers.«arxiv-2212.07940».stressStrengthFormula_add_swap`,
  `Papers.«arxiv-2212.07940».stressStrengthFormula_pos`,
  `Papers.«arxiv-2212.07940».stressStrengthFormula_lt_one`,
  `Papers.«arxiv-2212.07940».stressStrengthFormula_self`,
  `Papers.«arxiv-2212.07940».continuousOn_stressStrengthFormula`: algebraic and analytic
  properties of $R(\lambda_1, \lambda_2)$.
- `Papers.«arxiv-2212.07940».stressStrengthPartial1`,
  `Papers.«arxiv-2212.07940».stressStrengthPartial2`,
  `Papers.«arxiv-2212.07940».stressStrengthGrad`,
  `Papers.«arxiv-2212.07940».hasFDerivAt_stressStrengthFormula`: exact partial derivatives and
  Fréchet derivative on $(0, \infty)^2$.
- `Papers.«arxiv-2212.07940».stressStrengthFormula_sim_values`,
  `Papers.«arxiv-2212.07940».errata_line65_counterexample`,
  `Papers.«arxiv-2212.07940».errata_partialDeriv_counterexample`: numerical verification and
  errata counterexamples.

## Source correspondence

- `main.tex` (`arXiv:2212.07940v1`):
  - Section 1 (line 65): `errata_line65_counterexample`.
  - Section 2 (lines 74–102, `\eqref{egdssvalue}`): `stressStrengthMidTerms`,
    `stressStrengthFormula`, `prob_gt_eq_integral_pdf_mul_cdf`,
    `integral_pdf_mul_cdf_eq_formula`, `prob_gt_egd_eq_stressStrengthFormula`.
  - Section 3 (lines 151–163): `stressStrengthPartial1`, `stressStrengthPartial2`,
    `stressStrengthGrad`, `hasFDerivAt_stressStrengthFormula`, `errata_partialDeriv_counterexample`.
  - Section 4 (line 180): `stressStrengthFormula_sim_values`.
-/

namespace Papers.arxiv_2212_07940

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

public section

/-- Closed-form stress-strength reliability $R = P(Y < X)$ for $X \sim EGD(3, \lambda_1)$ and
$Y \sim EGD(3, \lambda_2)$. -/
noncomputable def stressStrengthFormula (l1 l2 : ℝ) : ℝ :=
  (l2 * (10 * l1 ^ 2 * l2 ^ 2 + 5 * l1 * l2 ^ 3 + l2 ^ 4 + 12 * l1 ^ 2 * l2 ^ 3 +
      6 * l1 * l2 ^ 4 + 3 * l1 ^ 4 * l2 + 10 * l1 ^ 3 * l2 ^ 2 + l2 ^ 5 + l1 ^ 5 * l2 +
      4 * l1 ^ 4 * l2 ^ 2 + 6 * l1 ^ 3 * l2 ^ 3 + 4 * l1 ^ 2 * l2 ^ 4 + l1 * l2 ^ 5)) /
    ((1 + l1) * (1 + l2) * (l1 + l2) ^ 5)

lemma stressStrengthFormula_def (l1 l2 : ℝ) :
    stressStrengthFormula l1 l2 =
      (l2 * (10 * l1 ^ 2 * l2 ^ 2 + 5 * l1 * l2 ^ 3 + l2 ^ 4 + 12 * l1 ^ 2 * l2 ^ 3 +
          6 * l1 * l2 ^ 4 + 3 * l1 ^ 4 * l2 + 10 * l1 ^ 3 * l2 ^ 2 + l2 ^ 5 + l1 ^ 5 * l2 +
          4 * l1 ^ 4 * l2 ^ 2 + 6 * l1 ^ 3 * l2 ^ 3 + 4 * l1 ^ 2 * l2 ^ 4 + l1 * l2 ^ 5)) /
        ((1 + l1) * (1 + l2) * (l1 + l2) ^ 5) := by
  rfl

/-- Five-term intermediate decomposition of the stress-strength reliability integral. -/
noncomputable def stressStrengthMidTerms (l1 l2 : ℝ) : ℝ :=
  1 - (l1 ^ 2 * (l2 ^ 2 + l1 * l2 + l1) / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 3) +
    l1 ^ 2 * l2 / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 2) +
    l1 ^ 2 / ((1 + l1) * (l1 + l2)) +
    6 * l1 ^ 3 * l2 ^ 2 / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 5) +
    3 * l1 ^ 3 * l2 / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 4))

lemma stressStrengthMidTerms_def (l1 l2 : ℝ) :
    stressStrengthMidTerms l1 l2 =
      1 - (l1 ^ 2 * (l2 ^ 2 + l1 * l2 + l1) / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 3) +
        l1 ^ 2 * l2 / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 2) +
        l1 ^ 2 / ((1 + l1) * (l1 + l2)) +
        6 * l1 ^ 3 * l2 ^ 2 / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 5) +
        3 * l1 ^ 3 * l2 / ((1 + l1) * (1 + l2) * (l1 + l2) ^ 4)) := by
  rfl

/-- Equivalence of the five-term intermediate decomposition and the closed-form rational formula
for $\lambda_1, \lambda_2 > 0$. -/
theorem stressStrengthMidTerms_eq_formula {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    stressStrengthMidTerms l1 l2 = stressStrengthFormula l1 l2 := by
  rw [stressStrengthMidTerms_def, stressStrengthFormula_def]
  have h1 : 1 + l1 ≠ 0 := by linarith
  have h2 : 1 + l2 ≠ 0 := by linarith
  have h12 : l1 + l2 ≠ 0 := by linarith
  field_simp [h1, h2, h12]
  ring

private lemma measurable_cdf_egdMeasure (r : ℝ) : Measurable (cdf (egdMeasure r)) :=
  (monotone_cdf (egdMeasure r)).measurable

private lemma integrable_cdf_egdMeasure {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    Integrable (cdf (egdMeasure l2)) (egdMeasure l1) := by
  have : IsProbabilityMeasure (egdMeasure l1) := isProbabilityMeasure_egdMeasure hl1
  have : IsProbabilityMeasure (egdMeasure l2) := isProbabilityMeasure_egdMeasure hl2
  refine Integrable.of_bound (measurable_cdf_egdMeasure l2).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

/-- For independent $X \sim EGD(3, \lambda_1)$ and $Y \sim EGD(3, \lambda_2)$, the stress-strength
reliability $P(Y < X)$ equals $\int_{\mathbb{R}} f_X(x) F_Y(x) \, dx$. -/
theorem prob_gt_eq_integral_pdf_mul_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hX : HasLaw X (egdMeasure l1) P) (hY : HasLaw Y (egdMeasure l2) P) :
    P.real {ω | Y ω < X ω} = ∫ x, egdPDFReal l1 x * cdf (egdMeasure l2) x := by
  have : IsProbabilityMeasure (egdMeasure l1) := isProbabilityMeasure_egdMeasure hl1
  have : IsProbabilityMeasure (egdMeasure l2) := isProbabilityMeasure_egdMeasure hl2
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hnull : NullSingletonClass (egdMeasure l2) := nullSingletonClass_egdMeasure l2
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((egdMeasure l1).prod (egdMeasure l2)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hS : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  rw [hprod.measureReal_eq hS, measureReal_def, Measure.prod_apply hS]
  have h_inner : ∀ x : ℝ, egdMeasure l2 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 < p.1}) =
      ENNReal.ofReal (cdf (egdMeasure l2) x) := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 < p.1} = Set.Iio x := rfl
    have hIic : egdMeasure l2 (Set.Iic x) = egdMeasure l2 (Set.Iio x) := by
      rw [← Set.Iio_union_right,
        measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl x))
          (measurableSet_singleton x),
        measure_singleton, add_zero]
    rw [hpre, ← hIic, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [h_inner]
  have hint := integrable_cdf_egdMeasure hl1 hl2
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ cdf_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ cdf_nonneg _ _),
    integral_egdMeasure_eq hl1 (cdf (egdMeasure l2))]
  rfl

/-- Closed-form evaluation of
$\int_{\mathbb{R}} f_{EGD(3,\lambda_1)}(x) F_{EGD(3,\lambda_2)}(x) \, dx$
for $\lambda_1, \lambda_2 > 0$. -/
theorem integral_pdf_mul_cdf_eq_formula {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    ∫ x, egdPDFReal l1 x * cdf (egdMeasure l2) x = stressStrengthFormula l1 l2 := by
  have h_eq : ∀ x : ℝ, egdPDFReal l1 x * cdf (egdMeasure l2) x =
      egdPDFReal l1 x *
        (1 - (l2 ^ 2 * x ^ 2 + 2 * l2 * x + 2 * l2 + 2) *
          Real.exp (-(l2 * x)) / (2 * (1 + l2))) := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [cdf_egdMeasure_eq hl2, egdCDFFormula_of_nonneg hx]
      congr 2
      ring
    · rw [egdPDFReal_of_neg (not_le.mp hx), zero_mul, zero_mul]
  have h1 : 1 + l1 ≠ 0 := by linarith
  have h2 : 1 + l2 ≠ 0 := by linarith
  have h12 : l1 + l2 ≠ 0 := by linarith
  have htau : -l1 < l2 := by linarith
  have hi0 : Integrable (fun x : ℝ ↦ x ^ 0 * Real.exp (-(l2 * x))) (egdMeasure l1) :=
    integrable_pow_mul_exp_neg_mul_egdMeasure hl1 htau 0
  have hi1 : Integrable (fun x : ℝ ↦ x ^ 1 * Real.exp (-(l2 * x))) (egdMeasure l1) :=
    integrable_pow_mul_exp_neg_mul_egdMeasure hl1 htau 1
  have hi2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(l2 * x))) (egdMeasure l1) :=
    integrable_pow_mul_exp_neg_mul_egdMeasure hl1 htau 2
  let g : ℝ → ℝ := fun x ↦
    (l2 ^ 2 * x ^ 2 + 2 * l2 * x + 2 * l2 + 2) * Real.exp (-(l2 * x)) / (2 * (1 + l2))
  let g0 : ℝ → ℝ := fun x ↦ ((2 * l2 + 2) / (2 * (1 + l2))) * (x ^ 0 * Real.exp (-(l2 * x)))
  let g1 : ℝ → ℝ := fun x ↦ ((2 * l2) / (2 * (1 + l2))) * (x ^ 1 * Real.exp (-(l2 * x)))
  let g2 : ℝ → ℝ := fun x ↦ (l2 ^ 2 / (2 * (1 + l2))) * (x ^ 2 * Real.exp (-(l2 * x)))
  have hg_eq : g = (g2 + g1) + g0 := by
    ext x
    dsimp [g, g0, g1, g2]
    ring
  have hg0 : Integrable g0 (egdMeasure l1) := hi0.const_mul _
  have hg1 : Integrable g1 (egdMeasure l1) := hi1.const_mul _
  have hg2 : Integrable g2 (egdMeasure l1) := hi2.const_mul _
  have hg_int : Integrable g (egdMeasure l1) := by
    rw [hg_eq]
    exact (hg2.add hg1).add hg0
  have : IsProbabilityMeasure (egdMeasure l1) := isProbabilityMeasure_egdMeasure hl1
  have h_int_g : ∫ x, g x ∂egdMeasure l1 =
      (l2 ^ 2 / (2 * (1 + l2))) * (∫ x, x ^ 2 * Real.exp (-(l2 * x)) ∂egdMeasure l1) +
        ((2 * l2) / (2 * (1 + l2))) * (∫ x, x ^ 1 * Real.exp (-(l2 * x)) ∂egdMeasure l1) +
        ((2 * l2 + 2) / (2 * (1 + l2))) * (∫ x, x ^ 0 * Real.exp (-(l2 * x)) ∂egdMeasure l1) := by
    have h12_add : ∫ x, (g2 x + g1 x) ∂egdMeasure l1 =
        (∫ x, g2 x ∂egdMeasure l1) + ∫ x, g1 x ∂egdMeasure l1 := integral_add hg2 hg1
    have h_all : ∫ x, ((g2 x + g1 x) + g0 x) ∂egdMeasure l1 =
        (∫ x, (g2 x + g1 x) ∂egdMeasure l1) + ∫ x, g0 x ∂egdMeasure l1 :=
      integral_add (hg2.add hg1) hg0
    rw [hg_eq]
    change ∫ x, ((g2 x + g1 x) + g0 x) ∂egdMeasure l1 = _
    rw [h_all, h12_add]
    simp only [g0, g1, g2, integral_const_mul]
  calc
    ∫ x, egdPDFReal l1 x * cdf (egdMeasure l2) x
      = ∫ x, egdPDFReal l1 x * (1 - g x) := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ h_eq x)
    _ = ∫ x, (1 - g x) ∂egdMeasure l1 := by
          rw [integral_egdMeasure_eq hl1 (fun x ↦ 1 - g x)]
          simp [smul_eq_mul]
    _ = (∫ _ : ℝ, (1 : ℝ) ∂egdMeasure l1) - ∫ x, g x ∂egdMeasure l1 :=
          integral_sub (integrable_const (1 : ℝ)) hg_int
    _ = 1 - ∫ x, g x ∂egdMeasure l1 := by simp
    _ = stressStrengthFormula l1 l2 := by
          rw [h_int_g,
            integral_pow_mul_exp_neg_mul_egdMeasure hl1 htau 2,
            integral_pow_mul_exp_neg_mul_egdMeasure hl1 htau 1,
            integral_pow_mul_exp_neg_mul_egdMeasure hl1 htau 0,
            stressStrengthFormula_def]
          norm_num
          field_simp [h1, h2, h12]
          ring

/-- Closed-form stress-strength reliability $P(Y < X) = R(\lambda_1, \lambda_2)$ for independent
$X \sim EGD(3, \lambda_1)$ and $Y \sim EGD(3, \lambda_2)$. -/
theorem prob_gt_egd_eq_stressStrengthFormula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hX : HasLaw X (egdMeasure l1) P) (hY : HasLaw Y (egdMeasure l2) P) :
    P.real {ω | Y ω < X ω} = stressStrengthFormula l1 l2 := by
  rw [prob_gt_eq_integral_pdf_mul_cdf hXY hl1 hl2 hX hY,
    integral_pdf_mul_cdf_eq_formula hl1 hl2]

/-- Independent $EGD(3, \lambda)$ random variables collide with probability zero:
$P(X = Y) = 0$. -/
theorem prob_eq_zero_of_indepFun_egdMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hX : HasLaw X (egdMeasure l1) P) (hY : HasLaw Y (egdMeasure l2) P) :
    P.real {ω | X ω = Y ω} = 0 := by
  have : IsProbabilityMeasure (egdMeasure l1) := isProbabilityMeasure_egdMeasure hl1
  have : IsProbabilityMeasure (egdMeasure l2) := isProbabilityMeasure_egdMeasure hl2
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hnull : NullSingletonClass (egdMeasure l2) := nullSingletonClass_egdMeasure l2
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((egdMeasure l1).prod (egdMeasure l2)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [hprod.measureReal_eq hdiag, measureReal_def, Measure.prod_apply hdiag]
  have h_zero : ∀ x : ℝ, egdMeasure l2 (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [hpre, measure_singleton]
  simp_rw [h_zero]
  simp

/-- Complementary stress-strength probability $P(X < Y) = 1 - R(\lambda_1, \lambda_2)$ for
independent $X \sim EGD(3, \lambda_1)$ and $Y \sim EGD(3, \lambda_2)$. -/
theorem prob_lt_egd_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2)
    (hX : HasLaw X (egdMeasure l1) P) (hY : HasLaw Y (egdMeasure l2) P) :
    P.real {ω | X ω < Y ω} = 1 - stressStrengthFormula l1 l2 := by
  rw [prob_gt_egd_eq_stressStrengthFormula hXY.symm hl2 hl1 hY hX]
  have h1 : 1 + l1 ≠ 0 := by linarith
  have h2 : 1 + l2 ≠ 0 := by linarith
  have h12 : l1 + l2 ≠ 0 := by linarith
  rw [stressStrengthFormula_def, stressStrengthFormula_def]
  field_simp [h1, h2, h12]
  ring

/-- Complementarity under parameter swap: $R(\lambda_1, \lambda_2) + R(\lambda_2, \lambda_1) = 1$
for $\lambda_1, \lambda_2 > 0$. -/
theorem stressStrengthFormula_add_swap {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    stressStrengthFormula l1 l2 + stressStrengthFormula l2 l1 = 1 := by
  rw [stressStrengthFormula_def, stressStrengthFormula_def]
  have h1 : 1 + l1 ≠ 0 := by linarith
  have h2 : 1 + l2 ≠ 0 := by linarith
  have h12 : l1 + l2 ≠ 0 := by linarith
  field_simp [h1, h2, h12]
  ring

/-- Strict positivity $0 < R(\lambda_1, \lambda_2)$ for $\lambda_1, \lambda_2 > 0$. -/
theorem stressStrengthFormula_pos {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    0 < stressStrengthFormula l1 l2 := by
  rw [stressStrengthFormula_def]
  positivity

/-- Strict upper bound $R(\lambda_1, \lambda_2) < 1$ for $\lambda_1, \lambda_2 > 0$. -/
theorem stressStrengthFormula_lt_one {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    stressStrengthFormula l1 l2 < 1 := by
  have hsum := stressStrengthFormula_add_swap hl1 hl2
  have hpos := stressStrengthFormula_pos hl2 hl1
  linarith

/-- Equal-parameter reliability $R(r, r) = 1 / 2$ for $r > 0$. -/
theorem stressStrengthFormula_self {r : ℝ} (hr : 0 < r) :
    stressStrengthFormula r r = 1 / 2 := by
  have h := stressStrengthFormula_add_swap hr hr
  linarith

/-- Continuity of $(\lambda_1, \lambda_2) \mapsto R(\lambda_1, \lambda_2)$ on $(0, \infty)^2$. -/
theorem continuousOn_stressStrengthFormula :
    ContinuousOn
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ stressStrengthFormula (θ 0) (θ 1))
      {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := by
  have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  simp_rw [stressStrengthFormula_def]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
  rcases hθ with ⟨h0, h1⟩
  positivity

/-- Exact first partial derivative $\partial R / \partial \lambda_1$. -/
noncomputable def stressStrengthPartial1 (l1 l2 : ℝ) : ℝ :=
  -l1 * l2 ^ 2 *
      (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
        (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
        (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
        2 * l2 ^ 4 + 6 * l2 ^ 3) /
    ((1 + l1) ^ 2 * (1 + l2) * (l1 + l2) ^ 6)

lemma stressStrengthPartial1_def (l1 l2 : ℝ) :
    stressStrengthPartial1 l1 l2 =
      -l1 * l2 ^ 2 *
          (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
            (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
            (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
            2 * l2 ^ 4 + 6 * l2 ^ 3) /
        ((1 + l1) ^ 2 * (1 + l2) * (l1 + l2) ^ 6) := by
  rfl

/-- Exact second partial derivative $\partial R / \partial \lambda_2$. -/
noncomputable def stressStrengthPartial2 (l1 l2 : ℝ) : ℝ :=
  (l1 ^ 2 * l2 *
      (l2 ^ 5 + 2 * (2 * l1 + 3) * l2 ^ 4 + (6 * l1 ^ 2 + 20 * l1 + 3) * l2 ^ 3 +
        4 * l1 * (l1 ^ 2 + 6 * l1 + 12) * l2 ^ 2 +
        l1 * (l1 ^ 3 + 12 * l1 ^ 2 + 21 * l1 + 30) * l2 +
        2 * l1 ^ 4 + 6 * l1 ^ 3)) /
    ((1 + l1) * (1 + l2) ^ 2 * (l1 + l2) ^ 6)

lemma stressStrengthPartial2_def (l1 l2 : ℝ) :
    stressStrengthPartial2 l1 l2 =
      (l1 ^ 2 * l2 *
          (l2 ^ 5 + 2 * (2 * l1 + 3) * l2 ^ 4 + (6 * l1 ^ 2 + 20 * l1 + 3) * l2 ^ 3 +
            4 * l1 * (l1 ^ 2 + 6 * l1 + 12) * l2 ^ 2 +
            l1 * (l1 ^ 3 + 12 * l1 ^ 2 + 21 * l1 + 30) * l2 +
            2 * l1 ^ 4 + 6 * l1 ^ 3)) /
        ((1 + l1) * (1 + l2) ^ 2 * (l1 + l2) ^ 6) := by
  rfl

/-- Antisymmetry of partial derivatives under parameter exchange:
$\partial_{\lambda_2} R(\lambda_1, \lambda_2) = -\partial_{\lambda_1} R(\lambda_2, \lambda_1)$. -/
theorem stressStrengthPartial2_eq_neg_swap (l1 l2 : ℝ) :
    stressStrengthPartial2 l1 l2 = -stressStrengthPartial1 l2 l1 := by
  rw [stressStrengthPartial2_def, stressStrengthPartial1_def]
  ring

/-- Strict negativity of $\partial R / \partial \lambda_1$ on $(0, \infty)^2$. -/
theorem stressStrengthPartial1_neg {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    stressStrengthPartial1 l1 l2 < 0 := by
  rw [stressStrengthPartial1_def]
  have hnum : 0 < l1 * l2 ^ 2 *
      (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
        (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
        (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
        2 * l2 ^ 4 + 6 * l2 ^ 3) := by
    positivity
  have hden : 0 < (1 + l1) ^ 2 * (1 + l2) * (l1 + l2) ^ 6 := by positivity
  have hrew : -l1 * l2 ^ 2 *
      (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
        (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
        (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
        2 * l2 ^ 4 + 6 * l2 ^ 3) =
      -(l1 * l2 ^ 2 *
        (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (6 * l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
          (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
          (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
          2 * l2 ^ 4 + 6 * l2 ^ 3)) := by ring
  rw [hrew, neg_div]
  exact neg_lt_zero.mpr (div_pos hnum hden)

/-- Strict positivity of $\partial R / \partial \lambda_2$ on $(0, \infty)^2$. -/
theorem stressStrengthPartial2_pos {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    0 < stressStrengthPartial2 l1 l2 := by
  rw [stressStrengthPartial2_eq_neg_swap]
  exact neg_pos.mpr (stressStrengthPartial1_neg hl2 hl1)

/-- Gradient vector $\nabla R(\lambda_1, \lambda_2) \in \mathbb{R}^2$. -/
noncomputable def stressStrengthGrad (l1 l2 : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![stressStrengthPartial1 l1 l2, stressStrengthPartial2 l1 l2]

lemma stressStrengthGrad_def (l1 l2 : ℝ) :
    stressStrengthGrad l1 l2 =
      WithLp.toLp 2 ![stressStrengthPartial1 l1 l2, stressStrengthPartial2 l1 l2] := by
  rfl

private noncomputable def ssNum (l1 l2 : ℝ) : ℝ :=
  l2 * (10 * l1 ^ 2 * l2 ^ 2 + 5 * l1 * l2 ^ 3 + l2 ^ 4 + 12 * l1 ^ 2 * l2 ^ 3 +
    6 * l1 * l2 ^ 4 + 3 * l1 ^ 4 * l2 + 10 * l1 ^ 3 * l2 ^ 2 + l2 ^ 5 + l1 ^ 5 * l2 +
    4 * l1 ^ 4 * l2 ^ 2 + 6 * l1 ^ 3 * l2 ^ 3 + 4 * l1 ^ 2 * l2 ^ 4 + l1 * l2 ^ 5)

private noncomputable def ssDen (l1 l2 : ℝ) : ℝ :=
  (1 + l1) * (1 + l2) * (l1 + l2) ^ 5

private noncomputable def ssNumD1 (l1 l2 : ℝ) : ℝ :=
  l2 ^ 2 * (20 * l1 * l2 + 5 * l2 ^ 2 + 24 * l1 * l2 ^ 2 + 6 * l2 ^ 3 +
    12 * l1 ^ 3 + 30 * l1 ^ 2 * l2 + 5 * l1 ^ 4 + 16 * l1 ^ 3 * l2 +
    18 * l1 ^ 2 * l2 ^ 2 + 8 * l1 * l2 ^ 3 + l2 ^ 4)

private noncomputable def ssNumD2 (l1 l2 : ℝ) : ℝ :=
  30 * l1 ^ 2 * l2 ^ 2 + 20 * l1 * l2 ^ 3 + 5 * l2 ^ 4 + 48 * l1 ^ 2 * l2 ^ 3 +
    30 * l1 * l2 ^ 4 + 6 * l1 ^ 4 * l2 + 30 * l1 ^ 3 * l2 ^ 2 + 6 * l2 ^ 5 +
    2 * l1 ^ 5 * l2 + 12 * l1 ^ 4 * l2 ^ 2 + 24 * l1 ^ 3 * l2 ^ 3 +
    20 * l1 ^ 2 * l2 ^ 4 + 6 * l1 * l2 ^ 5

private noncomputable def ssDenD1 (l1 l2 : ℝ) : ℝ :=
  (1 + l2) * (l1 + l2) ^ 4 * (6 * l1 + l2 + 5)

private noncomputable def ssDenD2 (l1 l2 : ℝ) : ℝ :=
  (1 + l1) * (l1 + l2) ^ 4 * (l1 + 6 * l2 + 5)

private lemma hasFDerivAt_proj0 (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) θ₀ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_proj1 (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) θ₀ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_ssNum (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ssNum (θ 0) (θ 1))
      (ssNumD1 (θ₀ 0) (θ₀ 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        ssNumD2 (θ₀ 0) (θ₀ 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) θ₀ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) p0 θ₀ := hasFDerivAt_proj0 θ₀
  have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) p1 θ₀ := hasFDerivAt_proj1 θ₀
  let a : ℝ := θ₀ 0
  let b : ℝ := θ₀ 1
  have h_raw := h1.mul (((((((((((((((h0.pow 2).const_mul 10).mul (h1.pow 2)).add
    ((h0.const_mul 5).mul (h1.pow 3))).add (h1.pow 4)).add
    (((h0.pow 2).const_mul 12).mul (h1.pow 3))).add
    ((h0.const_mul 6).mul (h1.pow 4))).add
    (((h0.pow 4).const_mul 3).mul h1)).add
    (((h0.pow 3).const_mul 10).mul (h1.pow 2))).add (h1.pow 5)).add
    ((h0.pow 5).mul h1)).add
    (((h0.pow 4).const_mul 4).mul (h1.pow 2))).add
    (((h0.pow 3).const_mul 6).mul (h1.pow 3))).add
    (((h0.pow 2).const_mul 4).mul (h1.pow 4))).add
    (h0.mul (h1.pow 5)))
  refine h_raw.congr_fderiv ?_
  ext v
  have hv0 : p0 v = v 0 := rfl
  have hv1 : p1 v = v 1 := rfl
  have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v = v 0 := rfl
  have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v = v 1 := rfl
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply,
    hv0, hv1, hp0, hp1, ssNumD1, ssNumD2]
  ring

private lemma hasFDerivAt_ssDen (θ₀ : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ssDen (θ 0) (θ 1))
      (ssDenD1 (θ₀ 0) (θ₀ 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        ssDenD2 (θ₀ 0) (θ₀ 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) θ₀ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) p0 θ₀ := hasFDerivAt_proj0 θ₀
  have h1 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) p1 θ₀ := hasFDerivAt_proj1 θ₀
  have h_raw := (((hasFDerivAt_const (1 : ℝ) θ₀).add h0).mul
    ((hasFDerivAt_const (1 : ℝ) θ₀).add h1)).mul ((h0.add h1).pow 5)
  refine h_raw.congr_fderiv ?_
  ext v
  have hv0 : p0 v = v 0 := rfl
  have hv1 : p1 v = v 1 := rfl
  have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v = v 0 := rfl
  have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v = v 1 := rfl
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul,
    Pi.add_apply, Pi.mul_apply, hv0, hv1, hp0, hp1, ssDenD1, ssDenD2]
  ring

/-- Fréchet differentiability of $(\lambda_1, \lambda_2) \mapsto R(\lambda_1, \lambda_2)$ on
$(0, \infty)^2$ with gradient `stressStrengthGrad l1 l2`. -/
theorem hasFDerivAt_stressStrengthFormula {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    HasFDerivAt
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ stressStrengthFormula (θ 0) (θ 1))
      (innerSL ℝ (stressStrengthGrad l1 l2))
      (WithLp.toLp 2 ![l1, l2]) := by
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![l1, l2]
  have hθ0 : θ₀ 0 = l1 := rfl
  have hθ1 : θ₀ 1 = l2 := rfl
  have hden_ne : ssDen (θ₀ 0) (θ₀ 1) ≠ 0 := by
    rw [hθ0, hθ1]
    dsimp [ssDen]
    positivity
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ssNum (θ 0) (θ 1)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ssDen (θ 0) (θ 1)
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ssNumD1 l1 l2 • p0 + ssNumD2 l1 l2 • p1
  let g' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := ssDenD1 l1 l2 • p0 + ssDenD2 l1 l2 • p1
  have hf : HasFDerivAt f f' θ₀ := by
    simpa only [hθ0, hθ1] using hasFDerivAt_ssNum θ₀
  have hg : HasFDerivAt g g' θ₀ := by
    simpa only [hθ0, hθ1] using hasFDerivAt_ssDen θ₀
  have hinv : HasFDerivAt (fun θ ↦ (g θ)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((g θ₀) ^ 2)⁻¹)).comp g') θ₀ :=
    (hasFDerivAt_inv hden_ne).comp θ₀ hg
  have hmul : HasFDerivAt (fun θ ↦ f θ * (g θ)⁻¹)
      (f θ₀ • ((ContinuousLinearMap.toSpanSingleton ℝ (-((g θ₀) ^ 2)⁻¹)).comp g') +
        (g θ₀)⁻¹ • f') θ₀ :=
    hf.mul hinv
  have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ stressStrengthFormula (θ 0) (θ 1)) =
      fun θ ↦ f θ * (g θ)⁻¹ := by
    ext θ
    rw [stressStrengthFormula_def]
    simp only [f, g, div_eq_mul_inv]
    rfl
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v
  have hv0 : p0 v = v 0 := rfl
  have hv1 : p1 v = v 1 := rfl
  have hf0 : f θ₀ = ssNum l1 l2 := by simp [f, hθ0, hθ1]
  have hg0 : g θ₀ = ssDen l1 l2 := by simp [g, hθ0, hθ1]
  have hlhs : (f θ₀ • ((ContinuousLinearMap.toSpanSingleton ℝ (-((g θ₀) ^ 2)⁻¹)).comp g') +
        (g θ₀)⁻¹ • f') v =
      ssNum l1 l2 * (-(ssDen l1 l2 ^ 2)⁻¹ * (ssDenD1 l1 l2 * v 0 + ssDenD2 l1 l2 * v 1)) +
        (ssDen l1 l2)⁻¹ * (ssNumD1 l1 l2 * v 0 + ssNumD2 l1 l2 * v 1) := by
    rw [add_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, add_apply, add_apply,
      smul_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hv0, hv1, hf0, hg0]
    ring
  have hrhs : (innerSL ℝ (stressStrengthGrad l1 l2)) v =
      stressStrengthPartial1 l1 l2 * v 0 + stressStrengthPartial2 l1 l2 * v 1 := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, stressStrengthGrad_def]
    simp [mul_comm]
  rw [hlhs, hrhs, stressStrengthPartial1_def, stressStrengthPartial2_def]
  dsimp [ssNum, ssDen, ssNumD1, ssNumD2, ssDenD1, ssDenD2]
  have h1 : 1 + l1 ≠ 0 := by linarith
  have h2 : 1 + l2 ≠ 0 := by linarith
  have h12 : l1 + l2 ≠ 0 := by linarith
  field_simp [h1, h2, h12]
  ring

/-- First partial derivative along the first coordinate
$\lambda_1 \mapsto R(\lambda_1, \lambda_2)$. -/
theorem hasDerivAt_stressStrengthFormula_fst {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    HasDerivAt (fun x : ℝ ↦ stressStrengthFormula x l2) (stressStrengthPartial1 l1 l2) l1 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ WithLp.toLp 2 ![x, l2]
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun x : ℝ ↦ ![x, l2]) ![(1 : ℝ), 0] l1 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun x : ℝ ↦ x) 1 l1
      exact hasDerivAt_id l1
    · change HasDerivAt (fun _ : ℝ ↦ l2) 0 l1
      exact hasDerivAt_const l1 l2
  have hγ : HasDerivAt γ (WithLp.toLp 2 ![(1 : ℝ), 0]) l1 := by
    have h1 := e.hasFDerivAt.comp_hasDerivAt l1 hpi
    refine h1.congr_deriv ?_
    ext i
    fin_cases i <;> rfl
  have hcomp := (hasFDerivAt_stressStrengthFormula hl1 hl2).comp_hasDerivAt l1 hγ
  refine hcomp.congr_deriv ?_
  simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, stressStrengthGrad_def]

/-- Second partial derivative along the second coordinate
$\lambda_2 \mapsto R(\lambda_1, \lambda_2)$. -/
theorem hasDerivAt_stressStrengthFormula_snd {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    HasDerivAt (fun y : ℝ ↦ stressStrengthFormula l1 y) (stressStrengthPartial2 l1 l2) l2 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![l1, y]
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hpi : HasDerivAt (fun y : ℝ ↦ ![l1, y]) ![(0 : ℝ), 1] l2 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun _ : ℝ ↦ l1) 0 l2
      exact hasDerivAt_const l2 l1
    · change HasDerivAt (fun y : ℝ ↦ y) 1 l2
      exact hasDerivAt_id l2
  have hγ : HasDerivAt γ (WithLp.toLp 2 ![(0 : ℝ), 1]) l2 := by
    have h1 := e.hasFDerivAt.comp_hasDerivAt l2 hpi
    refine h1.congr_deriv ?_
    ext i
    fin_cases i <;> rfl
  have hcomp := (hasFDerivAt_stressStrengthFormula hl1 hl2).comp_hasDerivAt l2 hγ
  refine hcomp.congr_deriv ?_
  simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, stressStrengthGrad_def]

/-- Continuity of $\partial R / \partial \lambda_1$ on $(0, \infty)^2$. -/
theorem continuousOn_stressStrengthPartial1 :
    ContinuousOn
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ stressStrengthPartial1 (θ 0) (θ 1))
      {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := by
  have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  simp_rw [stressStrengthPartial1_def]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
  rcases hθ with ⟨h0, h1⟩
  positivity

/-- Continuity of $\partial R / \partial \lambda_2$ on $(0, \infty)^2$. -/
theorem continuousOn_stressStrengthPartial2 :
    ContinuousOn
      (fun θ : EuclideanSpace ℝ (Fin 2) ↦ stressStrengthPartial2 (θ 0) (θ 1))
      {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} := by
  have hc0 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  simp_rw [stressStrengthPartial2_def]
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ ↦ ?_
  rcases hθ with ⟨h0, h1⟩
  positivity

/-- Exact rational values (and 4-decimal agreement with Section 4) of $R(\lambda_1, \lambda_2)$
at the three simulation parameter pairs $(0.5, 1.5)$, $(1, 1.5)$, and $(1, 0.5)$. -/
theorem stressStrengthFormula_sim_values :
    stressStrengthFormula (1 / 2) (3 / 2) = 537 / 640 ∧
      stressStrengthFormula 1 (3 / 2) = 80064 / 125000 ∧
      stressStrengthFormula 1 (1 / 2) = 62 / 243 ∧
      |stressStrengthFormula (1 / 2) (3 / 2) - 8391 / 10000| < 1 / 10000 ∧
      |stressStrengthFormula 1 (3 / 2) - 6405 / 10000| < 1 / 10000 ∧
      |stressStrengthFormula 1 (1 / 2) - 2551 / 10000| < 1 / 10000 := by
  rw [stressStrengthFormula_def, stressStrengthFormula_def, stressStrengthFormula_def]
  norm_num

/-- Counterexample to line 65 of `main.tex`: for independent $X \sim EGD(3, 1/2)$ and
$Y \sim EGD(3, 3/2)$, $P(X < Y) = 103 / 640 \neq 537 / 640 = P(Y < X)$, refuting the
identification of $R = P(Y < X)$ with $P(X < Y)$ when $\lambda_1 \neq \lambda_2$. -/
theorem errata_line65_counterexample :
    let P : Measure (ℝ × ℝ) := (egdMeasure (1 / 2)).prod (egdMeasure (3 / 2))
    let X : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    X ⟂ᵢ[P] Y ∧
      HasLaw X (egdMeasure (1 / 2)) P ∧
      HasLaw Y (egdMeasure (3 / 2)) P ∧
      P.real {ω | X ω < Y ω} = 103 / 640 ∧
      P.real {ω | Y ω < X ω} = 537 / 640 ∧
      P.real {ω | X ω < Y ω} ≠ P.real {ω | Y ω < X ω} := by
  dsimp only
  have hl1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hl2 : (0 : ℝ) < 3 / 2 := by norm_num
  have : IsProbabilityMeasure (egdMeasure (1 / 2)) := isProbabilityMeasure_egdMeasure hl1
  have : IsProbabilityMeasure (egdMeasure (3 / 2)) := isProbabilityMeasure_egdMeasure hl2
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (egdMeasure (1 / 2))
      ((egdMeasure (1 / 2)).prod (egdMeasure (3 / 2))) :=
    { map_eq := by rw [Measure.map_fst_prod, measure_univ, one_smul] }
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (egdMeasure (3 / 2))
      ((egdMeasure (1 / 2)).prod (egdMeasure (3 / 2))) :=
    { map_eq := by rw [Measure.map_snd_prod, measure_univ, one_smul] }
  have hXY : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[(egdMeasure (1 / 2)).prod (egdMeasure (3 / 2))]
      (Prod.snd : ℝ × ℝ → ℝ) :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mpr HasLaw.id
  have hgt : ((egdMeasure (1 / 2)).prod (egdMeasure (3 / 2))).real {ω : ℝ × ℝ | ω.2 < ω.1} =
      537 / 640 := by
    rw [prob_gt_egd_eq_stressStrengthFormula hXY hl1 hl2 hX hY,
      stressStrengthFormula_sim_values.1]
  have hlt : ((egdMeasure (1 / 2)).prod (egdMeasure (3 / 2))).real {ω : ℝ × ℝ | ω.1 < ω.2} =
      103 / 640 := by
    rw [prob_lt_egd_eq_one_sub hXY hl1 hl2 hX hY, stressStrengthFormula_sim_values.1]
    norm_num
  refine ⟨hXY, hX, hY, hlt, hgt, ?_⟩
  rw [hlt, hgt]
  norm_num

/-- Counterexample to the printed partial derivative displays in Section 3 (lines 157 and 162 of
`main.tex`): at $(\lambda_1, \lambda_2) = (1, 1)$, the printed formulas evaluate to
$-183 / 512$ and $185 / 512$, whereas the true partial derivatives of $R$ are
$-47 / 128$ and $47 / 128$. -/
theorem errata_partialDeriv_counterexample :
    let printedPartial1 (l1 l2 : ℝ) : ℝ :=
      -l1 * l2 ^ 2 *
          (l1 ^ 5 + (4 * l2 + 6) * l1 ^ 4 + (l2 ^ 2 + 20 * l2 + 3) * l1 ^ 3 +
            (4 * l2 ^ 3 + 24 * l2 ^ 2 + 48 * l2) * l1 ^ 2 +
            (l2 ^ 4 + 12 * l2 ^ 3 + 21 * l2 ^ 2 + 30 * l2) * l1 +
            2 * l2 ^ 4 + 6 * l2 ^ 3) /
        ((1 + l1) ^ 2 * (1 + l2) * (l1 + l2) ^ 6)
    let printedPartial2 (l1 l2 : ℝ) : ℝ :=
      (l1 ^ 2 * l2 *
          (l2 ^ 5 + 2 * (2 * l1 + 3) * l2 ^ 4 + (6 * l1 ^ 2 + 20 * l1) * l2 ^ 3 +
            4 * l1 * (l1 ^ 2 + 6 * l1 + 12) * l2 ^ 2 +
            l1 * (l1 ^ 3 + 12 * l1 ^ 2 + 21 * l1 + 30) * l2 +
            2 * l1 ^ 4 + 6 * l1 ^ 3)) /
        ((1 + l1) ^ 2 * (1 + l2) * (l1 + l2) ^ 6)
    HasDerivAt (fun x : ℝ ↦ stressStrengthFormula x 1) (stressStrengthPartial1 1 1) 1 ∧
      HasDerivAt (fun y : ℝ ↦ stressStrengthFormula 1 y) (stressStrengthPartial2 1 1) 1 ∧
      stressStrengthPartial1 1 1 = -47 / 128 ∧
      stressStrengthPartial2 1 1 = 47 / 128 ∧
      printedPartial1 1 1 ≠ stressStrengthPartial1 1 1 ∧
      printedPartial2 1 1 ≠ stressStrengthPartial2 1 1 := by
  dsimp only
  refine ⟨hasDerivAt_stressStrengthFormula_fst zero_lt_one zero_lt_one,
    hasDerivAt_stressStrengthFormula_snd zero_lt_one zero_lt_one, ?_, ?_, ?_, ?_⟩
  · rw [stressStrengthPartial1_def]; norm_num
  · rw [stressStrengthPartial2_def]; norm_num
  · rw [stressStrengthPartial1_def]; norm_num
  · rw [stressStrengthPartial2_def]; norm_num

end

end Papers.arxiv_2212_07940
