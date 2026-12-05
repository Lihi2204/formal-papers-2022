module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.AsymptoticMoments

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Rademacher-Quadratic Counterexample Base

This module constructs the explicit two-dimensional convex quadratic objective `ceF` and
isotropic Rademacher product probability measure `ceLaw`, establishes their regularity, positivity,
and all-orders finite-moment properties, computes the exact population mean, contracted scalars
$\sigma_1, \sigma_2, \sigma_3, \sigma_4, \sigma'_3, \sigma_{12}$, and centered third-moment
integral, and derives pointwise Taylor remainder bounds on balls of radius $2$, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.ceF`, `Papers.arxiv_2208_07996.ceLaw`:
  two-dimensional convex quadratic objective and isotropic Rademacher product law.
- `Papers.arxiv_2208_07996.isConvexWithBoundedFourthDeriv_ceF`,
  `Papers.arxiv_2208_07996.hasPositiveLowerBound_ceF`,
  `Papers.arxiv_2208_07996.hasFiniteMomentsAllOrders_ceLaw`:
  verification of all standing regularity, positivity, and moment assumptions.
- `Papers.arxiv_2208_07996.ceF_xStar_ceLaw`, `Papers.arxiv_2208_07996.sigma1_ceF_ceLaw`,
  `Papers.arxiv_2208_07996.sigma2_ceF_ceLaw`, `Papers.arxiv_2208_07996.sigma12_ceF_ceLaw`,
  `Papers.arxiv_2208_07996.sigma3_ceF_ceLaw`, `Papers.arxiv_2208_07996.sigma4_ceF`,
  `Papers.arxiv_2208_07996.sigma3Prime_ceF_ceLaw`:
  exact values of $F(\mathbf{x}^*)$ and the contracted asymptotic scalars.
- `Papers.arxiv_2208_07996.ae_sampleLaw_ceLaw_norm_le`,
  `Papers.arxiv_2208_07996.integrable_of_continuous_sampleLaw_ceLaw`,
  `Papers.arxiv_2208_07996.ceF_pointwise_bounds`:
  bounded-support, sample-law integrability, and pointwise Taylor bounds for `ceF` and `ceLaw`.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{thm:main_scaling}`, `\label{eqn:thm_cond_scaling}` (§3): `ceF`, `ceLaw`,
  `isConvexWithBoundedFourthDeriv_ceF`, `hasPositiveLowerBound_ceF`,
  `hasFiniteMomentsAllOrders_ceLaw`, `ceF_xStar_ceLaw`, `sigma1_ceF_ceLaw`, `sigma2_ceF_ceLaw`,
  `sigma12_ceF_ceLaw`, `sigma3_ceF_ceLaw`, `sigma4_ceF`, `sigma3Prime_ceF_ceLaw`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Section 1: Two-Dimensional Convex Quadratic Objective -/

/-- Two-dimensional convex quadratic objective
$F(x_0, x_1) = \frac{1}{4} + (x_0 - \frac{3}{2})^2 + 3 x_1^2$. -/
noncomputable def ceF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 4 + (x 0 - 3 / 2) ^ 2 + 3 * (x 1) ^ 2

/-- Defining formula for `ceF`. -/
lemma ceF_def :
    ceF = fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 / 4 + (x 0 - 3 / 2) ^ 2 + 3 * (x 1) ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `ceF`. -/
lemma ceF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    ceF x = 1 / 4 + (x 0 - 3 / 2) ^ 2 + 3 * (x 1) ^ 2 := by
  rfl

/-- Value of `ceF` at the origin. -/
lemma ceF_zero : ceF 0 = 5 / 2 := by
  rw [ceF_apply]
  simp only [PiLp.zero_apply]
  norm_num

private lemma sq_convex_comb {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (a + b) * u ^ 2 + b * (a + b) * v ^ 2 - (a * u + b * v) ^ 2 := by rw [hab]; ring
      _ = a * b * (u - v) ^ 2 := by ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private lemma convexOn_ceF : ConvexOn ℝ Set.univ ceF := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h0 : (a • x + b • y) 0 - 3 / 2 = a * (x 0 - 3 / 2) + b * (y 0 - 3 / 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x 0 + b * y 0 - 3 / 2
        = a * x 0 + b * y 0 - (a + b) * (3 / 2) := by rw [hab, one_mul]
      _ = a * (x 0 - 3 / 2) + b * (y 0 - 3 / 2) := by ring
  have h1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs0 := sq_convex_comb (u := x 0 - 3 / 2) (v := y 0 - 3 / 2) ha hb hab
  have hs1 := sq_convex_comb (u := x 1) (v := y 1) ha hb hab
  dsimp only [ceF, smul_eq_mul]
  rw [h0, h1]
  have hc : (1 / 4 : ℝ) = a * (1 / 4) + b * (1 / 4) := by
    calc (1 / 4 : ℝ) = (a + b) * (1 / 4) := by rw [hab, one_mul]
      _ = a * (1 / 4) + b * (1 / 4) := by ring
  linarith

/-- Fourth-order continuous differentiability of `ceF`. -/
lemma contDiff_ceF : ContDiff ℝ 4 ceF := by
  have hfun : ceF = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 / 4 + (EuclideanSpace.proj (0 : Fin 2) x - 3 / 2) ^ 2 +
        3 * (EuclideanSpace.proj (1 : Fin 2) x) ^ 2 := rfl
  rw [hfun]
  fun_prop

private lemma hasFDerivAt_ceF (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ceF
      (((2 • (x 0 - 3 / 2) ^ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (3 : ℝ) • ((2 • (x 1) ^ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  let l₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let l₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 / 4 + (l₀ y - 3 / 2) ^ 2)
      ((2 • (l₀ x - 3 / 2) ^ 1) • l₀) x :=
    ((l₀.hasFDerivAt.sub_const (3 / 2 : ℝ)).pow 2).const_add (1 / 4 : ℝ)
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 3 * (l₁ y) ^ 2)
      ((3 : ℝ) • ((2 • (l₁ x) ^ 1) • l₁)) x :=
    (l₁.hasFDerivAt.pow 2).const_mul (3 : ℝ)
  exact h0.add h1

private lemma fderiv_ceF_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ceF x v = 2 * (x 0 - 3 / 2) * v 0 + 6 * x 1 * v 1 := by
  rw [(hasFDerivAt_ceF x).fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, pow_one, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma iteratedFDeriv_two_ceF_apply (x : EuclideanSpace ℝ (Fin 2))
    (m : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 ceF x m = 2 * m 0 0 * m 1 0 + 6 * m 0 1 * m 1 1 := by
  have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 ceF) x :=
    contDiff_ceF.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  rw [hdiff1.iteratedFDeriv_succ_apply_left']
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ 1 ceF y (Fin.tail m)) =
      fun y ↦ (2 * m 1 0) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y - 3 / 2) +
        (6 * m 1 1) * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y := by
    ext y
    rw [iteratedFDeriv_one_apply]
    change fderiv ℝ ceF y (m 1) = _
    rw [fderiv_ceF_apply]
    change 2 * (y 0 - 3 / 2) * m 1 0 + 6 * y 1 * m 1 1 =
      2 * m 1 0 * (y 0 - 3 / 2) + 6 * m 1 1 * y 1
    ring
  rw [hfun]
  let l₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let l₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 * m 1 0) * (l₀ y - 3 / 2) + (6 * m 1 1) * l₁ y)
      ((2 * m 1 0) • l₀ + (6 * m 1 1) • l₁) x :=
    ((l₀.hasFDerivAt.sub_const (3 / 2 : ℝ)).const_mul (2 * m 1 0)).add
      (l₁.hasFDerivAt.const_mul (6 * m 1 1))
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, l₀, l₁, EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma iteratedFDeriv_three_ceF (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 ceF x = 0 := by
  have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 ceF) x :=
    contDiff_ceF.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  ext m
  change iteratedFDeriv ℝ 3 ceF x m = 0
  rw [hdiff2.iteratedFDeriv_succ_apply_left']
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ 2 ceF y (Fin.tail m)) =
      fun _ ↦ 2 * Fin.tail m 0 0 * Fin.tail m 1 0 + 6 * Fin.tail m 0 1 * Fin.tail m 1 1 :=
    funext fun y ↦ iteratedFDeriv_two_ceF_apply y (Fin.tail m)
  rw [hconst, fderiv_const_apply, zero_apply]

private lemma iteratedFDeriv_four_ceF (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 4 ceF x = 0 := by
  have hdiff3 : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 ceF) x :=
    contDiff_ceF.contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  ext m
  change iteratedFDeriv ℝ 4 ceF x m = 0
  rw [hdiff3.iteratedFDeriv_succ_apply_left']
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ 3 ceF y (Fin.tail m)) =
      fun _ ↦ (0 : ℝ) := by
    ext y
    rw [iteratedFDeriv_three_ceF]; rfl
  rw [hconst, fderiv_const_apply, zero_apply]

/-- Convexity and bounded fourth derivative of `ceF`. -/
lemma isConvexWithBoundedFourthDeriv_ceF : IsConvexWithBoundedFourthDeriv ceF := by
  rw [isConvexWithBoundedFourthDeriv_iff]
  refine ⟨convexOn_ceF, contDiff_ceF, 0, le_rfl, fun x ↦ ?_⟩
  rw [iteratedFDeriv_four_ceF, norm_zero]

/-- Uniform positive lower bound $1/4$ for `ceF`. -/
lemma hasPositiveLowerBound_ceF : HasPositiveLowerBound ceF := by
  rw [hasPositiveLowerBound_iff]
  refine ⟨1 / 4, by norm_num, fun x ↦ ?_⟩
  dsimp only [ceF]
  nlinarith [sq_nonneg (x 0 - 3 / 2), sq_nonneg (x 1)]

/-- Zeroth coordinate of `gradVec ceF x`. -/
lemma gradVec_ceF_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradVec ceF x 0 = 2 * (x 0 - 3 / 2) := by
  rw [gradVec_apply, fderiv_ceF_apply]; simp [stdBasis_apply]

/-- First coordinate of `gradVec ceF x`. -/
lemma gradVec_ceF_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradVec ceF x 1 = 6 * x 1 := by
  rw [gradVec_apply, fderiv_ceF_apply]; simp [stdBasis_apply]

private lemma hessianMatrix_ceF_00 (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix ceF x 0 0 = 2 := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_ceF_apply]; simp [stdBasis_apply]

private lemma hessianMatrix_ceF_01 (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix ceF x 0 1 = 0 := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_ceF_apply]; simp [stdBasis_apply]

private lemma hessianMatrix_ceF_10 (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix ceF x 1 0 = 0 := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_ceF_apply]; simp [stdBasis_apply]

private lemma hessianMatrix_ceF_11 (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix ceF x 1 1 = 6 := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_ceF_apply]; simp [stdBasis_apply]

private lemma gradVec_ceF_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradVec ceF x i = if i = 0 then 2 * (x 0 - 3 / 2) else 6 * x 1 := by
  fin_cases i
  · exact gradVec_ceF_zero x
  · exact gradVec_ceF_one x

private lemma hessianMatrix_ceF_apply (x : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    hessianMatrix ceF x a b =
      if a = 0 ∧ b = 0 then 2 else if a = 1 ∧ b = 1 then 6 else 0 := by
  fin_cases a <;> fin_cases b
  · exact hessianMatrix_ceF_00 x
  · exact hessianMatrix_ceF_01 x
  · exact hessianMatrix_ceF_10 x
  · exact hessianMatrix_ceF_11 x

/-- Vanishing of `sigma4 ceF μ` for any measure `μ`. -/
lemma sigma4_ceF (μ : Measure (EuclideanSpace ℝ (Fin 2))) : sigma4 ceF μ = 0 := by
  have h3 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (a b c : Fin 2),
      thirdDerivTensor ceF x a b c = 0 := fun x a b c ↦ by
    rw [thirdDerivTensor_apply, iteratedFDeriv_three_ceF]; rfl
  simp only [sigma4_def, h3, mul_zero, zero_mul, Finset.sum_const_zero]

/-! ### Section 2: Two-Dimensional Rademacher Product Measure and Exact Constants -/

private noncomputable def rademacher1 : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

private lemma isProbabilityMeasure_rademacher1 : IsProbabilityMeasure rademacher1 := by
  refine ⟨?_⟩
  simp only [rademacher1, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact ENNReal.add_halves 1

private lemma integrable_rademacher1 (f : ℝ → ℝ) : Integrable f rademacher1 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  exact h1.add_measure h2

private lemma integral_rademacher1 (f : ℝ → ℝ) :
    ∫ t, f t ∂rademacher1 = (1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [rademacher1, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

private lemma ae_rademacher1_abs_eq_one : ∀ᵐ t ∂rademacher1, |t| = 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {t : ℝ | ¬ |t| = 1} :=
    (measurableSet_eq_fun continuous_abs.measurable measurable_const).compl
  simp only [rademacher1, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm, Set.indicator_apply, Set.mem_ofPred_eq]
  norm_num

private noncomputable def ceEquiv2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma ceEquiv2_apply_zero (p : ℝ × ℝ) : ceEquiv2 p 0 = p.1 := by
  change (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p 0 = p.1
  exact congrArg Prod.fst ((MeasurableEquiv.finTwoArrow (α := ℝ)).apply_symm_apply p)

private lemma ceEquiv2_apply_one (p : ℝ × ℝ) : ceEquiv2 p 1 = p.2 := by
  change (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p 1 = p.2
  exact congrArg Prod.snd ((MeasurableEquiv.finTwoArrow (α := ℝ)).apply_symm_apply p)

private lemma ceEquiv2_apply (p : ℝ × ℝ) (i : Fin 2) :
    ceEquiv2 p i = if i = 0 then p.1 else p.2 := by
  fin_cases i
  · exact ceEquiv2_apply_zero p
  · exact ceEquiv2_apply_one p

/-- Two-dimensional isotropic Rademacher product probability measure on $\mathbb{R}^2$. -/
noncomputable def ceLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (rademacher1.prod rademacher1).map ceEquiv2

/-- The product Rademacher law `ceLaw` is a probability measure. -/
lemma isProbabilityMeasure_ceLaw : IsProbabilityMeasure ceLaw := by
  have : IsProbabilityMeasure rademacher1 := isProbabilityMeasure_rademacher1
  refine ⟨?_⟩
  rw [ceLaw, Measure.map_apply ceEquiv2.measurable MeasurableSet.univ, Set.preimage_univ]
  exact measure_univ

private lemma ae_prod_rademacher1_abs_eq_one :
    ∀ᵐ p : ℝ × ℝ ∂(rademacher1.prod rademacher1), |p.1| = 1 ∧ |p.2| = 1 := by
  have : IsProbabilityMeasure rademacher1 := isProbabilityMeasure_rademacher1
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(rademacher1.prod rademacher1), |p.1| = 1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_rademacher1_abs_eq_one
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(rademacher1.prod rademacher1), |p.2| = 1 :=
    Measure.quasiMeasurePreserving_snd.ae ae_rademacher1_abs_eq_one
  filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩

private lemma ae_ceLaw_norm_le : ∀ᵐ z ∂ceLaw, ‖z‖ ≤ 2 := by
  have hae : ∀ᵐ z ∂ceLaw, |z 0| = 1 ∧ |z 1| = 1 := by
    rw [ceLaw, ae_map_iff ceEquiv2.measurable.aemeasurable]
    · filter_upwards [ae_prod_rademacher1_abs_eq_one] with p hp
      rwa [ceEquiv2_apply_zero, ceEquiv2_apply_one]
    · have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0|) :=
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).measurable
      have hm1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) :=
        (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).measurable
      exact (measurableSet_eq_fun hm0 measurable_const).inter
        (measurableSet_eq_fun hm1 measurable_const)
  filter_upwards [hae] with z ⟨h0, h1⟩
  have hsq : ‖z‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, h0, h1]
    norm_num
  nlinarith [norm_nonneg z]

/-- The product Rademacher law `ceLaw` has finite moments of all orders. -/
lemma hasFiniteMomentsAllOrders_ceLaw : HasFiniteMomentsAllOrders ceLaw := by
  have : IsProbabilityMeasure ceLaw := isProbabilityMeasure_ceLaw
  rw [hasFiniteMomentsAllOrders_iff]
  intro k
  refine (integrable_const ((2 : ℝ) ^ k)).mono' (continuous_norm.pow k).aestronglyMeasurable ?_
  filter_upwards [ae_ceLaw_norm_le] with z hz
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg z) hz k

private lemma integral_ceLaw_of_continuous {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂ceLaw =
      (1 / 4 : ℝ) * (f (ceEquiv2 (-1, -1)) + f (ceEquiv2 (-1, 1)) +
        f (ceEquiv2 (1, -1)) + f (ceEquiv2 (1, 1))) := by
  have : IsProbabilityMeasure rademacher1 := isProbabilityMeasure_rademacher1
  have hmp : MeasurePreserving ceEquiv2 (rademacher1.prod rademacher1) ceLaw :=
    ⟨ceEquiv2.measurable, rfl⟩
  rw [← hmp.integral_comp' f]
  let M : ℝ := |f (ceEquiv2 (-1, -1))| + |f (ceEquiv2 (-1, 1))| +
    |f (ceEquiv2 (1, -1))| + |f (ceEquiv2 (1, 1))|
  have hint : Integrable (fun p : ℝ × ℝ ↦ f (ceEquiv2 p)) (rademacher1.prod rademacher1) := by
    refine (integrable_const M).mono'
      (hf.aestronglyMeasurable.comp_measurable ceEquiv2.measurable) ?_
    filter_upwards [ae_prod_rademacher1_abs_eq_one] with p ⟨h1, h2⟩
    rw [Real.norm_eq_abs]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with h1e | h1e <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h2 with h2e | h2e <;>
      · have hp : p = (p.1, p.2) := rfl
        rw [hp, h1e, h2e]
        dsimp [M]
        linarith [abs_nonneg (f (ceEquiv2 (-1, -1))), abs_nonneg (f (ceEquiv2 (-1, 1))),
          abs_nonneg (f (ceEquiv2 (1, -1))), abs_nonneg (f (ceEquiv2 (1, 1)))]
  rw [integral_prod _ hint]
  simp_rw [integral_rademacher1]
  ring

/-- The population mean of `ceLaw` is zero. -/
lemma xStar_ceLaw : xStar ceLaw = 0 := by
  have hid : Integrable (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ceLaw := by
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) ceLaw := by
      simpa using (hasFiniteMomentsAllOrders_iff ceLaw).mp hasFiniteMomentsAllOrders_ceLaw 1
    exact (integrable_norm_iff measurable_id.aestronglyMeasurable).mp h1
  ext a
  rw [xStar_apply ceLaw hid a, PiLp.zero_apply]
  change ∫ z : EuclideanSpace ℝ (Fin 2), EuclideanSpace.proj (𝕜 := ℝ) a z ∂ceLaw = 0
  rw [integral_ceLaw_of_continuous (EuclideanSpace.proj (𝕜 := ℝ) a).continuous]
  fin_cases a <;>
    · simp only [EuclideanSpace.coe_proj, ceEquiv2_apply]
      norm_num

/-- Exact value `ceF (xStar ceLaw) = 5 / 2`. -/
lemma ceF_xStar_ceLaw : ceF (xStar ceLaw) = 5 / 2 := by
  rw [xStar_ceLaw, ceF_zero]

private lemma moment2Matrix_ceLaw (a b : Fin 2) :
    moment2Matrix ceLaw a b = if a = b then 1 else 0 := by
  rw [moment2Matrix_apply, xStar_ceLaw]
  simp only [PiLp.zero_apply, sub_zero]
  change ∫ z : EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.proj (𝕜 := ℝ) a z * EuclideanSpace.proj (𝕜 := ℝ) b z ∂ceLaw =
    if a = b then 1 else 0
  rw [integral_ceLaw_of_continuous (by fun_prop)]
  fin_cases a <;> fin_cases b <;>
    · simp only [EuclideanSpace.coe_proj, ceEquiv2_apply]
      norm_num

private lemma moment4Tensor_ceLaw_diag (a c : Fin 2) :
    moment4Tensor ceLaw a a c c = 1 := by
  rw [moment4Tensor_apply, xStar_ceLaw]
  simp only [PiLp.zero_apply, sub_zero]
  change ∫ z : EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.proj (𝕜 := ℝ) a z * EuclideanSpace.proj (𝕜 := ℝ) a z *
        EuclideanSpace.proj (𝕜 := ℝ) c z * EuclideanSpace.proj (𝕜 := ℝ) c z ∂ceLaw = 1
  rw [integral_ceLaw_of_continuous (by fun_prop)]
  fin_cases a <;> fin_cases c <;>
    · simp only [EuclideanSpace.coe_proj, ceEquiv2_apply]
      norm_num

private lemma scalingMatrixA_ceF_zero (a b : Fin 2) :
    scalingMatrixA ceF 0 a b =
      if a = 0 ∧ b = 0 then 46 / 5 else if a = 1 ∧ b = 1 then 6 else 0 := by
  have hF0 : ceF 0 = 5 / 2 := ceF_zero
  rw [scalingMatrixA_apply, hF0]
  fin_cases a <;> fin_cases b <;>
    · simp only [hessianMatrix_ceF_apply, gradVec_ceF_apply, PiLp.zero_apply]
      norm_num

/-- Exact value `sigma1 ceF ceLaw = 9`. -/
lemma sigma1_ceF_ceLaw : sigma1 ceF ceLaw = 9 := by
  rw [sigma1_def, xStar_ceLaw, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, gradVec_ceF_zero, gradVec_ceF_one, moment2Matrix_ceLaw,
    PiLp.zero_apply]
  norm_num

/-- Exact value `sigma2 ceF ceLaw = 8`. -/
lemma sigma2_ceF_ceLaw : sigma2 ceF ceLaw = 8 := by
  rw [sigma2_def, xStar_ceLaw, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, hessianMatrix_ceF_00, hessianMatrix_ceF_01, hessianMatrix_ceF_10,
    hessianMatrix_ceF_11, moment2Matrix_ceLaw]
  norm_num

/-- Exact value `sigma12 ceF ceLaw = 18`. -/
lemma sigma12_ceF_ceLaw : sigma12 ceF ceLaw = 18 := by
  rw [sigma12_def, xStar_ceLaw, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, gradVec_ceF_zero, gradVec_ceF_one, hessianMatrix_ceF_00,
    hessianMatrix_ceF_01, hessianMatrix_ceF_10, hessianMatrix_ceF_11, moment2Matrix_ceLaw,
    PiLp.zero_apply]
  norm_num

private lemma moment3Tensor_ceLaw (a b c : Fin 2) :
    moment3Tensor ceLaw a b c = 0 := by
  rw [moment3Tensor_apply, xStar_ceLaw]
  simp only [PiLp.zero_apply, sub_zero]
  change ∫ z : EuclideanSpace ℝ (Fin 2),
      EuclideanSpace.proj (𝕜 := ℝ) a z * EuclideanSpace.proj (𝕜 := ℝ) b z *
        EuclideanSpace.proj (𝕜 := ℝ) c z ∂ceLaw = 0
  rw [integral_ceLaw_of_continuous (by fun_prop)]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    · simp only [EuclideanSpace.coe_proj, ceEquiv2_apply]
      norm_num

/-- Exact value `sigma3 ceF ceLaw = 0`. -/
lemma sigma3_ceF_ceLaw : sigma3 ceF ceLaw = 0 := by
  simp only [sigma3_def, moment3Tensor_ceLaw, mul_zero, Finset.sum_const_zero]

/-- Exact value `sigma3Prime ceF ceLaw = 0`. -/
lemma sigma3Prime_ceF_ceLaw : sigma3Prime ceF ceLaw = 0 := by
  simp only [sigma3Prime_def, moment3Tensor_ceLaw, mul_zero, Finset.sum_const_zero]

/-- Vanishing of the centered inner quadratic-form integral for `ceF` and `ceLaw`. -/
lemma centeredInnerQuadFormIntegral_ceLaw :
    centeredInnerQuadFormIntegral ceLaw (gradVec ceF 0) (scalingMatrixA ceF 0) = 0 := by
  rw [centeredInnerQuadFormIntegral_def, xStar_ceLaw]
  simp only [sub_zero]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ⟪gradVec ceF 0, z⟫_ℝ * quadForm (scalingMatrixA ceF 0) z) :=
    (continuous_const.inner continuous_id).mul (continuous_quadForm _)
  rw [integral_ceLaw_of_continuous hcont]
  simp only [PiLp.inner_apply, quadForm_def, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    gradVec_ceF_zero, gradVec_ceF_one, scalingMatrixA_ceF_zero, PiLp.zero_apply,
    ceEquiv2_apply_zero, ceEquiv2_apply_one]
  norm_num

/-! ### Section 3: Bounded Support, Sample-Law Integrability, and Pointwise Bounds -/

/-- Almost every sample drawn from `sampleLaw ceLaw n` has coordinatewise norm at most $2$. -/
lemma ae_sampleLaw_ceLaw_norm_le (n : ℕ) :
    ∀ᵐ x ∂sampleLaw ceLaw n, ∀ i : Fin n, ‖x i‖ ≤ 2 := by
  have : IsProbabilityMeasure ceLaw := isProbabilityMeasure_ceLaw
  rw [sampleLaw_def, ae_all_iff]
  intro i
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ ceLaw) i).quasiMeasurePreserving.ae
    ae_ceLaw_norm_le

/-- Every continuous real-valued function on $(\mathbb{R}^2)^n$ is `sampleLaw ceLaw n`-integrable.
-/
lemma integrable_of_continuous_sampleLaw_ceLaw {n : ℕ}
    {f : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ} (hf : Continuous f) :
    Integrable f (sampleLaw ceLaw n) := by
  have : IsProbabilityMeasure ceLaw := isProbabilityMeasure_ceLaw
  have hcomp : IsCompact {x : Fin n → EuclideanSpace ℝ (Fin 2) | ∀ i : Fin n, ‖x i‖ ≤ 2} := by
    have heq : {x : Fin n → EuclideanSpace ℝ (Fin 2) | ∀ i : Fin n, ‖x i‖ ≤ 2} =
        Set.pi Set.univ fun _ : Fin n ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 2
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    ((ae_sampleLaw_ceLaw_norm_le n).mono fun x hx ↦ hC x hx)

/-- Pointwise value, Lipschitz, first-order Taylor, and gradient-difference bounds for `ceF` on
the ball $\|x\| \le 2$. -/
lemma ceF_pointwise_bounds {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) :
    |ceF a| ≤ 25 ∧
    |ceF b - ceF a| ≤ 19 * ‖b - a‖ ∧
    |ceF b - ceF a - ⟪gradVec ceF a, b - a⟫_ℝ| ≤ 3 * ‖b - a‖ ^ 2 ∧
    |⟪gradVec ceF a - gradVec ceF 0, b - a⟫_ℝ| ≤ 6 * ‖a‖ * ‖b - a‖ := by
  have ha0 : |a 0| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a 1
  have hb0 : |b 0| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b 0
  have hb1 : |b 1| ≤ ‖b‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b 1
  have hd0 : |b 0 - a 0| ≤ ‖b - a‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (b - a) 0
  have hd1 : |b 1 - a 1| ≤ ‖b - a‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (b - a) 1
  have hF_le : |ceF a| ≤ 25 := by
    have hnn : 0 ≤ ceF a := by dsimp [ceF]; positivity
    rw [abs_of_nonneg hnn]
    have h0 : |a 0| ≤ 2 := ha0.trans ha
    have h1 : |a 1| ≤ 2 := ha1.trans ha
    have h0' : (a 0 - 3 / 2) ^ 2 ≤ (7 / 2) ^ 2 := by
      nlinarith [abs_le.mp h0]
    have h1' : (a 1) ^ 2 ≤ 4 := by nlinarith [abs_le.mp h1]
    dsimp [ceF]; linarith
  have hsub : |ceF b - ceF a| ≤ 19 * ‖b - a‖ := by
    have heq : ceF b - ceF a =
        (b 0 - a 0) * (b 0 + a 0 - 3) + 3 * (b 1 - a 1) * (b 1 + a 1) := by dsimp [ceF]; ring
    rw [heq]
    have hsum0 : |b 0 + a 0 - 3| ≤ 7 := by
      have htri : |b 0 + a 0 - 3| ≤ |b 0| + |a 0| + 3 := by
        rw [sub_eq_add_neg]
        have h1 := (abs_add_le (b 0 + a 0) (-3)).trans (add_le_add (abs_add_le (b 0) (a 0)) le_rfl)
        norm_num at h1
        exact h1
      linarith [hb0.trans hb, ha0.trans ha]
    have hsum1 : |b 1 + a 1| ≤ 4 := by
      linarith [abs_add_le (b 1) (a 1), hb1.trans hb, ha1.trans ha]
    calc |(b 0 - a 0) * (b 0 + a 0 - 3) + 3 * (b 1 - a 1) * (b 1 + a 1)|
        ≤ |(b 0 - a 0) * (b 0 + a 0 - 3)| + |3 * (b 1 - a 1) * (b 1 + a 1)| := abs_add_le _ _
      _ = |b 0 - a 0| * |b 0 + a 0 - 3| + 3 * |b 1 - a 1| * |b 1 + a 1| := by
          simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ ‖b - a‖ * 7 + 3 * ‖b - a‖ * 4 := by
          nlinarith [hd0, hd1, hsum0, hsum1, abs_nonneg (b 0 - a 0), abs_nonneg (b 1 - a 1),
            abs_nonneg (b 0 + a 0 - 3), abs_nonneg (b 1 + a 1)]
      _ = 19 * ‖b - a‖ := by ring
  have htay : |ceF b - ceF a - ⟪gradVec ceF a, b - a⟫_ℝ| ≤ 3 * ‖b - a‖ ^ 2 := by
    have hin : ⟪gradVec ceF a, b - a⟫_ℝ =
        2 * (a 0 - 3 / 2) * (b 0 - a 0) + 6 * a 1 * (b 1 - a 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, gradVec_ceF_zero,
        gradVec_ceF_one]
      ring
    have heq : ceF b - ceF a - ⟪gradVec ceF a, b - a⟫_ℝ =
        (b 0 - a 0) ^ 2 + 3 * (b 1 - a 1) ^ 2 := by rw [hin]; dsimp [ceF]; ring
    rw [heq, abs_of_nonneg (by positivity)]
    have hnsq : ‖b - a‖ ^ 2 = (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (b 0 - a 0)]
  have hgd : |⟪gradVec ceF a - gradVec ceF 0, b - a⟫_ℝ| ≤ 6 * ‖a‖ * ‖b - a‖ := by
    have hgn : ‖gradVec ceF a - gradVec ceF 0‖ ≤ 6 * ‖a‖ := by
      have hsq : ‖gradVec ceF a - gradVec ceF 0‖ ^ 2 ≤ (6 * ‖a‖) ^ 2 := by
        rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, gradVec_ceF_zero, gradVec_ceF_one, PiLp.zero_apply,
          Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (a 0)]
      nlinarith [norm_nonneg (gradVec ceF a - gradVec ceF 0), norm_nonneg a]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))
  exact ⟨hF_le, hsub, htay, hgd⟩

end Papers.arxiv_2208_07996
