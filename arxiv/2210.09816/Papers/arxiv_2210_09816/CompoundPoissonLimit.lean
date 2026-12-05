module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fausto Colantoni,
"Variance Gamma (non-local) equations", arXiv:2210.09816 (v1),
https://arxiv.org/abs/2210.09816. Original paper copyright (c) 2022 Fausto Colantoni,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.Probability.LevyProcess.CompoundPoissonLevy
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2210_09816.VarianceGammaProcess
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Papers.arxiv_2210_09816.SubordinatorKernel
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Compound Poisson Approximation of the Variance Gamma Process

This module formalizes Section 3.3 ("Compound Poisson process convergence", lines 365–404,
`\label{lawY*}`, `\label{convergence}`, and Corollary 3.3) of Fausto Colantoni,
*Variance Gamma (non-local) equations* (`arXiv:2210.09816v1`), proved under standard Lean axioms:

- **Truncated exponential jump law**: the probability density
  $$\nu_Y(y) = \frac{e^{-\sqrt{b}\,y}}{y}\,\frac{1}{E_1(\sqrt{b}\,\gamma)}\,
  \mathbf{1}_{y \ge \gamma}$$
  for $b > 0$ and $\gamma > 0$, its total integral $1$ via the change of variables
  $u = \sqrt{b}\,y$ into $E_1(\sqrt{b}\,\gamma)$, and the induced probability measure on
  $\mathbb{R}$.
- **Symmetrized Rademacher-jump law**: the symmetric density
  $$\nu_Y^*(y) = \frac{1}{2}\nu_Y(-y) + \frac{1}{2}\nu_Y(y),$$
  the canonical product law `symmTruncExpProductLaw`, the pushforward identity
  $\mathbb{P} \circ (\varepsilon Y)^{-1} = \nu_Y^*(y)\,dy$ for an independent Rademacher sign
  $\varepsilon$ and jump $Y \sim \nu_Y$, and the characteristic function formula
  $\varphi_{Y^*}(\xi) = \frac{1}{2}\varphi_Y(\xi) + \frac{1}{2}\varphi_Y(-\xi)$.
- **Compound Poisson random sum and Lévy process**: the compound Poisson law
  at rate $t a E_1(\sqrt{b}\,\gamma)$ with jump distribution $\nu_Y^*$, its explicit realization as
  the random sum $\sum_{j < N(t a E_1(\sqrt{b}\,\gamma))} Y_j^*$ (0-indexed `Finset.range N` so
  there are $N$ summands, matching the characteristic function in line 392 of `main.tex`), its
  bridge to `ProbabilityTheory.compoundPoissonLevyProcess` and `ProbabilityTheory.IsLevyProcess`,
  abstract-space `HasLaw` and characteristic function formulas for arbitrary independent Poisson
  counts and i.i.d. Rademacher-jump sequences, and its exact characteristic function.
- **Convergence in distribution as $\gamma \to 0^+$**: pointwise convergence of characteristic
  functions to $(1 + \xi^2 / b)^{-a(t/2)}$ as $\gamma \to 0^+$ via the complex Frullani limit and
  principal-branch logarithm factorization, together with weak convergence in
  `ProbabilityMeasure ℝ` and convergence in distribution (`TendstoInDistribution`) on both the
  canonical and abstract probability spaces via Lévy's continuity theorem, plus a concrete joint
  non-vacuity witness.

## Main declarations

- `truncExpJumpDensity`, `integral_truncExpJumpDensity`, `truncExpJumpMeasure`,
  `isProbabilityMeasure_truncExpJumpMeasure`, `charFun_truncExpJumpMeasure`.
- `symmTruncExpJumpDensity`, `integral_symmTruncExpJumpDensity`, `symmTruncExpJumpMeasure`,
  `isProbabilityMeasure_symmTruncExpJumpMeasure`, `symmTruncExpProductLaw`,
  `isProbabilityMeasure_symmTruncExpProductLaw`, `map_fst_symmTruncExpProductLaw`,
  `map_snd_symmTruncExpProductLaw`, `indepFun_fst_snd_symmTruncExpProductLaw`,
  `map_mul_symmTruncExpProductLaw`, `map_mul_eq_symmTruncExpJumpMeasure`,
  `charFun_symmTruncExpJumpMeasure`.
- `vgCompoundPoissonLaw`, `vgCompoundPoissonSum`,
  `vgCompoundPoissonSum_eq_compoundPoissonLevyProcess`, `isLevyProcess_vgCompoundPoissonSum`,
  `map_vgCompoundPoissonSum`, `hasLaw_vgCompoundPoissonSum`,
  `hasLaw_sum_range_eq_vgCompoundPoissonLaw`, `hasLaw_sum_range_mul_eq_vgCompoundPoissonLaw`,
  `charFun_vgCompoundPoissonLaw`, `charFun_sum_range_eq_vgCompoundPoissonLaw`.
- `tendsto_charFun_vgCompoundPoissonLaw`,
  `tendsto_probabilityMeasure_vgCompoundPoissonLaw`,
  `tendstoInDistribution_vgCompoundPoissonSum`,
  `tendstoInDistribution_vgCompoundPoissonSum_of_hasLaw`,
  `tendstoInDistribution_vgCompoundPoissonSum_vgLaw`,
  `tendstoInDistribution_of_hasLaw_vgCompoundPoissonLaw`,
  `tendstoInDistribution_sum_range_vgLaw`, `tendstoInDistribution_sum_range_mul_vgLaw`,
  `witness_compoundPoissonLimit`.

## Source correspondence

- `main.tex` (`arXiv:2210.09816v1`):
  - Section 3.3, lines 368–371: `truncExpJumpDensity`, `integral_truncExpJumpDensity`,
    `truncExpJumpMeasure`, `isProbabilityMeasure_truncExpJumpMeasure`.
  - Section 3.3, lines 372–380 (`\label{lawY*}`): `symmTruncExpJumpDensity`,
    `symmTruncExpJumpMeasure`, `isProbabilityMeasure_symmTruncExpJumpMeasure`,
    `symmTruncExpProductLaw`, `map_mul_symmTruncExpProductLaw`,
    `map_mul_eq_symmTruncExpJumpMeasure`, `charFun_symmTruncExpJumpMeasure`.
  - Section 3.3, lines 382–397 (Corollary 3.3 setup, Lévy process, and characteristic function):
    `vgCompoundPoissonLaw`, `vgCompoundPoissonSum`,
    `vgCompoundPoissonSum_eq_compoundPoissonLevyProcess`, `isLevyProcess_vgCompoundPoissonSum`,
    `map_vgCompoundPoissonSum`, `hasLaw_sum_range_eq_vgCompoundPoissonLaw`,
    `hasLaw_sum_range_mul_eq_vgCompoundPoissonLaw`, `charFun_vgCompoundPoissonLaw`,
    `charFun_sum_range_eq_vgCompoundPoissonLaw`.
  - Section 3.3, lines 384–404 (`\label{convergence}`, Corollary 3.3):
    `tendsto_charFun_vgCompoundPoissonLaw`,
    `tendsto_probabilityMeasure_vgCompoundPoissonLaw`,
    `tendstoInDistribution_vgCompoundPoissonSum`,
    `tendstoInDistribution_vgCompoundPoissonSum_vgLaw`,
    `tendstoInDistribution_of_hasLaw_vgCompoundPoissonLaw`,
    `tendstoInDistribution_sum_range_vgLaw`, `tendstoInDistribution_sum_range_mul_vgLaw`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2210_09816

/-! ### 1. Truncated Exponential Jump Density and Measure -/

section TruncExpJump

/-- Truncated exponential jump probability density
$\nu_Y(y) = \frac{e^{-\sqrt{b}\,y}}{y}\,\frac{1}{E_1(\sqrt{b}\,\gamma)}\,\mathbf{1}_{y \ge \gamma}$
for $b > 0$ and $\gamma > 0$, extended by $0$ outside the valid parameter domain. -/
def truncExpJumpDensity (b γ y : ℝ) : ℝ :=
  if 0 < b ∧ 0 < γ ∧ γ ≤ y then
    (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)
  else 0

theorem truncExpJumpDensity_def (b γ y : ℝ) :
    truncExpJumpDensity b γ y =
      if 0 < b ∧ 0 < γ ∧ γ ≤ y then
        (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)
      else 0 := rfl

@[simp, grind =] theorem truncExpJumpDensity_apply (b γ y : ℝ) :
    truncExpJumpDensity b γ y =
      if 0 < b ∧ 0 < γ ∧ γ ≤ y then
        (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)
      else 0 := rfl

/-- Formula for `truncExpJumpDensity b γ y` on its support `γ ≤ y` when `0 < b` and `0 < γ`. -/
theorem truncExpJumpDensity_of_mem {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (y : ℝ) (hy : γ ≤ y) :
    truncExpJumpDensity b γ y =
      (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ) := by
  simp [hb, hγ, hy]

/-- Vanishing of `truncExpJumpDensity b γ y` for `y < γ`. -/
theorem truncExpJumpDensity_of_lt {b γ : ℝ} (y : ℝ) (hy : y < γ) :
    truncExpJumpDensity b γ y = 0 := by
  simp [not_le.mpr hy]

/-- Pointwise nonnegativity of `truncExpJumpDensity b γ y` for all parameters `b, γ, y : ℝ`. -/
theorem truncExpJumpDensity_nonneg (b γ y : ℝ) : 0 ≤ truncExpJumpDensity b γ y := by
  rw [truncExpJumpDensity_apply]
  split_ifs with h
  · rcases h with ⟨hb, hγ, hy⟩
    have hE := Real.expIntegralE1_pos (mul_pos (Real.sqrt_pos.mpr hb) hγ)
    exact div_nonneg (div_nonneg (Real.exp_nonneg _) (hγ.trans_le hy).le) hE.le
  · exact le_rfl

/-- Borel measurability of `y ↦ truncExpJumpDensity b γ y`. -/
@[fun_prop] theorem measurable_truncExpJumpDensity (b γ : ℝ) :
    Measurable (truncExpJumpDensity b γ) := by
  by_cases h : 0 < b ∧ 0 < γ
  · have heq : truncExpJumpDensity b γ =
        (Ici γ).indicator
          (fun y : ℝ ↦
            (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)) := by
      ext y
      by_cases hy : γ ≤ y <;> simp [h.1, h.2, hy]
    rw [heq]
    exact (by fun_prop : Measurable fun y : ℝ ↦
      (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)).indicator
        measurableSet_Ici
  · have heq : truncExpJumpDensity b γ = fun _ ↦ 0 := by
      ext y
      have hnot : ¬(0 < b ∧ 0 < γ ∧ γ ≤ y) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
      simp [hnot]
    rw [heq]
    exact measurable_const

private lemma integrableOn_exp_neg_sqrt_mul_div_Ioi {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-Real.sqrt b * y) / y) (Ioi γ) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hdom : IntegrableOn (fun y : ℝ ↦ Real.exp (-Real.sqrt b * y) / γ) (Ioi γ) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsb) γ).div_const γ
  refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : γ < y)
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (hγ.trans hy).le)]
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _) hγ hy.le

private lemma integral_exp_neg_sqrt_mul_div_Ioi {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∫ y in Ioi γ, Real.exp (-Real.sqrt b * y) / y = Real.expIntegralE1 (Real.sqrt b * γ) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hcongr : ∫ y in Ioi γ, Real.exp (-Real.sqrt b * y) / y =
      Real.sqrt b * ∫ y in Ioi γ, Real.exp (-(Real.sqrt b * y)) / (Real.sqrt b * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : γ < y) ↦ ?_
    have hy0 : y ≠ 0 := (hγ.trans hy).ne'
    have hsb0 : Real.sqrt b ≠ 0 := hsb.ne'
    have hneg : -(Real.sqrt b * y) = -Real.sqrt b * y := by ring
    rw [hneg]
    field_simp [hy0, hsb0]
  rw [hcongr, integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) / u) γ hsb, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hsb.ne', one_mul, Real.expIntegralE1_apply]

/-- Lebesgue integrability of `truncExpJumpDensity b γ` on `ℝ` for `0 < b` and `0 < γ`. -/
theorem integrable_truncExpJumpDensity {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    Integrable (truncExpJumpDensity b γ) := by
  have heq : truncExpJumpDensity b γ =
      (Ici γ).indicator
        (fun y : ℝ ↦ (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)) := by
    ext y
    by_cases hy : γ ≤ y <;> simp [hb, hγ, hy]
  rw [heq, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_neg_sqrt_mul_div_Ioi hb hγ).div_const _

/-- Total probability mass `∫ y, truncExpJumpDensity b γ y = 1` for `0 < b` and `0 < γ`. -/
theorem integral_truncExpJumpDensity {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∫ y : ℝ, truncExpJumpDensity b γ y = 1 := by
  have heq : truncExpJumpDensity b γ =
      (Ici γ).indicator
        (fun y : ℝ ↦ (Real.exp (-Real.sqrt b * y) / y) / Real.expIntegralE1 (Real.sqrt b * γ)) := by
    ext y
    by_cases hy : γ ≤ y <;> simp [hb, hγ, hy]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_div, integral_exp_neg_sqrt_mul_div_Ioi hb hγ]
  have hE : Real.expIntegralE1 (Real.sqrt b * γ) ≠ 0 :=
    (Real.expIntegralE1_pos (mul_pos (Real.sqrt_pos.mpr hb) hγ)).ne'
  exact div_self hE

/-- The truncated exponential jump distribution on `ℝ` with density `truncExpJumpDensity b γ`. -/
def truncExpJumpMeasure (b γ : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (truncExpJumpDensity b γ y))

theorem truncExpJumpMeasure_def (b γ : ℝ) :
    truncExpJumpMeasure b γ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (truncExpJumpDensity b γ y)) := rfl

@[simp, grind =] theorem truncExpJumpMeasure_apply (b γ : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    truncExpJumpMeasure b γ s =
      ∫⁻ y in s, ENNReal.ofReal (truncExpJumpDensity b γ y) :=
  withDensity_apply _ hs

/-- For `0 < b` and `0 < γ`, `truncExpJumpMeasure b γ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_truncExpJumpMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IsProbabilityMeasure (truncExpJumpMeasure b γ) := by
  rw [isProbabilityMeasure_iff, truncExpJumpMeasure_apply b γ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_truncExpJumpDensity hb hγ)
      (ae_of_all _ (truncExpJumpDensity_nonneg b γ)),
    integral_truncExpJumpDensity hb hγ, ENNReal.ofReal_one]

/-- Characteristic function of `truncExpJumpMeasure b γ` for `0 < b` and `0 < γ`. -/
theorem charFun_truncExpJumpMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (ξ : ℝ) :
    MeasureTheory.charFun (truncExpJumpMeasure b γ) ξ =
      (1 / (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ)) *
        ∫ y in Ioi γ,
          Complex.exp (Complex.I * ξ * y) * ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ) := by
  rw [charFun_apply, truncExpJumpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq :
      (fun y : ℝ ↦
        (ENNReal.ofReal (truncExpJumpDensity b γ y)).toReal •
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) =
      (Ici γ).indicator fun y : ℝ ↦
        (1 / (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ)) *
          (Complex.exp (Complex.I * ξ * y) * ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) := by
    ext y
    rw [ENNReal.toReal_ofReal (truncExpJumpDensity_nonneg b γ y)]
    by_cases hy : γ ≤ y
    · simp only [mem_Ici, hy, indicator_of_mem, truncExpJumpDensity_of_mem hb hγ y hy,
        Complex.real_smul, RCLike.inner_apply, conj_trivial]
      push_cast
      rw [show (ξ : ℂ) * y * Complex.I = Complex.I * ξ * y by ring]
      ring
    · simp [hy]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]

end TruncExpJump

/-! ### 2. Symmetrized Rademacher-Jump Density and Measure (`\label{lawY*}`) -/

section SymmTruncExpJump

/-- Symmetrized Rademacher-jump probability density (`\label{lawY*}`)
$\nu_Y^*(y) = \frac{1}{2}\nu_Y(-y) + \frac{1}{2}\nu_Y(y)$. -/
def symmTruncExpJumpDensity (b γ y : ℝ) : ℝ :=
  (1 / 2) * truncExpJumpDensity b γ (-y) + (1 / 2) * truncExpJumpDensity b γ y

theorem symmTruncExpJumpDensity_def (b γ y : ℝ) :
    symmTruncExpJumpDensity b γ y =
      (1 / 2) * truncExpJumpDensity b γ (-y) + (1 / 2) * truncExpJumpDensity b γ y := rfl

@[simp, grind =] theorem symmTruncExpJumpDensity_apply (b γ y : ℝ) :
    symmTruncExpJumpDensity b γ y =
      (1 / 2) * truncExpJumpDensity b γ (-y) + (1 / 2) * truncExpJumpDensity b γ y := rfl

/-- Evenness of `symmTruncExpJumpDensity b γ`. -/
theorem symmTruncExpJumpDensity_neg (b γ y : ℝ) :
    symmTruncExpJumpDensity b γ (-y) = symmTruncExpJumpDensity b γ y := by
  simp only [symmTruncExpJumpDensity_apply, neg_neg, add_comm]

/-- Pointwise nonnegativity of `symmTruncExpJumpDensity b γ y`. -/
theorem symmTruncExpJumpDensity_nonneg (b γ y : ℝ) : 0 ≤ symmTruncExpJumpDensity b γ y :=
  add_nonneg (mul_nonneg (by positivity) (truncExpJumpDensity_nonneg b γ (-y)))
    (mul_nonneg (by positivity) (truncExpJumpDensity_nonneg b γ y))

/-- Borel measurability of `y ↦ symmTruncExpJumpDensity b γ y`. -/
@[fun_prop] theorem measurable_symmTruncExpJumpDensity (b γ : ℝ) :
    Measurable (symmTruncExpJumpDensity b γ) := by
  unfold symmTruncExpJumpDensity
  fun_prop

/-- Lebesgue integrability of `symmTruncExpJumpDensity b γ` on `ℝ` for `0 < b` and `0 < γ`. -/
theorem integrable_symmTruncExpJumpDensity {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    Integrable (symmTruncExpJumpDensity b γ) :=
  ((integrable_truncExpJumpDensity hb hγ).comp_neg.const_mul (1 / 2)).add
    ((integrable_truncExpJumpDensity hb hγ).const_mul (1 / 2))

/-- Total probability mass `∫ y, symmTruncExpJumpDensity b γ y = 1` for `0 < b` and `0 < γ`. -/
theorem integral_symmTruncExpJumpDensity {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    ∫ y : ℝ, symmTruncExpJumpDensity b γ y = 1 := by
  have h1 : Integrable (fun y : ℝ ↦ (1 / 2) * truncExpJumpDensity b γ (-y)) :=
    (integrable_truncExpJumpDensity hb hγ).comp_neg.const_mul (1 / 2)
  have h2 : Integrable (fun y : ℝ ↦ (1 / 2) * truncExpJumpDensity b γ y) :=
    (integrable_truncExpJumpDensity hb hγ).const_mul (1 / 2)
  simp_rw [symmTruncExpJumpDensity_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_neg_eq_self, integral_truncExpJumpDensity hb hγ]
  norm_num

/-- The symmetrized Rademacher-jump distribution on `ℝ` with density
`symmTruncExpJumpDensity b γ`. -/
def symmTruncExpJumpMeasure (b γ : ℝ) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (symmTruncExpJumpDensity b γ y))

theorem symmTruncExpJumpMeasure_def (b γ : ℝ) :
    symmTruncExpJumpMeasure b γ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (symmTruncExpJumpDensity b γ y)) := rfl

@[simp, grind =] theorem symmTruncExpJumpMeasure_apply (b γ : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    symmTruncExpJumpMeasure b γ s =
      ∫⁻ y in s, ENNReal.ofReal (symmTruncExpJumpDensity b γ y) :=
  withDensity_apply _ hs

/-- For `0 < b` and `0 < γ`, `symmTruncExpJumpMeasure b γ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symmTruncExpJumpMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IsProbabilityMeasure (symmTruncExpJumpMeasure b γ) := by
  rw [isProbabilityMeasure_iff, symmTruncExpJumpMeasure_apply b γ MeasurableSet.univ,
    setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_symmTruncExpJumpDensity hb hγ)
      (ae_of_all _ (symmTruncExpJumpDensity_nonneg b γ)),
    integral_symmTruncExpJumpDensity hb hγ, ENNReal.ofReal_one]

private lemma map_neg_truncExpJumpMeasure (b γ : ℝ) :
    (truncExpJumpMeasure b γ).map (fun y : ℝ ↦ -y) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (truncExpJumpDensity b γ (-y))) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, truncExpJumpMeasure_apply b γ (measurable_neg hs),
    withDensity_apply _ hs,
    ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding _ s]
  simp only [neg_neg]

/-- **Rademacher-jump product law (`\label{lawY*}`)**: if `ε` has the centered Rademacher law
and `Y` is independent of `ε` with law `truncExpJumpMeasure b γ`, then `Y* = ε * Y` has law
`symmTruncExpJumpMeasure b γ`. -/
theorem map_mul_eq_symmTruncExpJumpMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) {ε Y : Ω → ℝ}
    (hε : P.map ε = TauCeti.Probability.rademacherMeasure)
    (hY : P.map Y = truncExpJumpMeasure b γ)
    (hindep : IndepFun ε Y P) :
    P.map (fun ω ↦ ε ω * Y ω) = symmTruncExpJumpMeasure b γ := by
  have : IsProbabilityMeasure (truncExpJumpMeasure b γ) :=
    isProbabilityMeasure_truncExpJumpMeasure hb hγ
  have hε_meas : AEMeasurable ε P :=
    TauCeti.Probability.aemeasurable_of_map_eq_rademacherMeasure hε
  have hP_ne : P ≠ 0 := by
    intro hP0
    rw [hP0, Measure.map_zero] at hε
    exact IsProbabilityMeasure.ne_zero _ hε.symm
  have hY_meas : AEMeasurable Y P := by
    by_contra hnot
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hP_ne] at hY
    have hsing : truncExpJumpMeasure b γ {Classical.ofNonempty} = 0 := by
      rw [truncExpJumpMeasure_apply b γ (measurableSet_singleton _)]
      exact setLIntegral_measure_zero {Classical.ofNonempty} _
        (MeasureTheory.measure_singleton Classical.ofNonempty)
    rw [← hY, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hsing
    exact one_ne_zero hsing
  have : IsProbabilityMeasure P := ⟨by
    have huniv := Measure.map_apply_of_aemeasurable hε_meas MeasurableSet.univ
    rw [hε, measure_univ, Set.preimage_univ] at huniv
    exact huniv.symm⟩
  have hprod : P.map (fun ω ↦ (ε ω, Y ω)) =
      TauCeti.Probability.rademacherMeasure.prod (truncExpJumpMeasure b γ) := by
    rw [hindep.map_prod_eq_prod_map_map hε_meas hY_meas, hε, hY]
  have hcomp : P.map (fun ω ↦ ε ω * Y ω) =
      (TauCeti.Probability.rademacherMeasure.prod (truncExpJumpMeasure b γ)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable
      (hε_meas.prodMk hY_meas)]
    rfl
  rw [hcomp, TauCeti.Probability.rademacherMeasure_eq, Measure.add_prod,
    Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.map_add _ _ measurable_mul,
    Measure.map_smul _ measurable_mul.aemeasurable,
    Measure.map_smul _ measurable_mul.aemeasurable]
  have hneg_term :
      ((Measure.dirac (-1 : ℝ)).prod (truncExpJumpMeasure b γ)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        (truncExpJumpMeasure b γ).map (fun y : ℝ ↦ -y) := by
    ext s hs
    rw [Measure.map_apply measurable_mul hs, Measure.map_apply measurable_neg hs,
      Measure.prod_apply (measurable_mul hs), lintegral_dirac]
    congr 1 with y
    simp
  have hpos_term :
      ((Measure.dirac (1 : ℝ)).prod (truncExpJumpMeasure b γ)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
        truncExpJumpMeasure b γ := by
    ext s hs
    rw [Measure.map_apply measurable_mul hs, Measure.prod_apply (measurable_mul hs),
      lintegral_dirac]
    congr 1 with y
    simp
  rw [hneg_term, hpos_term, map_neg_truncExpJumpMeasure]
  ext s hs
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ENNReal.smul_def, smul_eq_mul, withDensity_apply _ hs, truncExpJumpMeasure_apply b γ hs,
    symmTruncExpJumpMeasure_apply b γ hs]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
    simp
  rw [hhalf, ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [symmTruncExpJumpDensity_apply,
    ENNReal.ofReal_add (mul_nonneg (by positivity) (truncExpJumpDensity_nonneg b γ (-y)))
      (mul_nonneg (by positivity) (truncExpJumpDensity_nonneg b γ y)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]

private lemma integrable_ofReal_mul_cexp_inner (f : ℝ → ℝ) (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun y : ℝ ↦ (f y : ℂ) * Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) volume := by
  simp only [RCLike.inner_apply, conj_trivial]
  have hm : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (((ξ : ℂ) * y) * Complex.I)) volume :=
    (by fun_prop : Measurable fun y : ℝ ↦ Complex.exp (((ξ : ℂ) * y) * Complex.I))
      |>.aestronglyMeasurable
  refine (hf.ofReal.bdd_mul (c := (1 : ℝ)) hm (ae_of_all _ fun y ↦ ?_)).congr
    (ae_of_all _ fun y ↦ by push_cast; exact mul_comm _ _)
  have hre : (((ξ : ℂ) * y) * Complex.I).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Characteristic function identity for the symmetrized Rademacher-jump law:
$\varphi_{Y^*}(\xi) = \frac{1}{2}\varphi_Y(\xi) + \frac{1}{2}\varphi_Y(-\xi)$. -/
theorem charFun_symmTruncExpJumpMeasure {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) (ξ : ℝ) :
    MeasureTheory.charFun (symmTruncExpJumpMeasure b γ) ξ =
      (1 / 2 : ℂ) * MeasureTheory.charFun (truncExpJumpMeasure b γ) ξ +
        (1 / 2 : ℂ) * MeasureTheory.charFun (truncExpJumpMeasure b γ) (-ξ) := by
  rw [charFun_apply, symmTruncExpJumpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint1 : Integrable
      (fun y : ℝ ↦
        (((1 / 2) * truncExpJumpDensity b γ (-y) : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) volume :=
    integrable_ofReal_mul_cexp_inner _
      ((integrable_truncExpJumpDensity hb hγ).comp_neg.const_mul (1 / 2)) ξ
  have hint2 : Integrable
      (fun y : ℝ ↦
        (((1 / 2) * truncExpJumpDensity b γ y : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) volume :=
    integrable_ofReal_mul_cexp_inner _
      ((integrable_truncExpJumpDensity hb hγ).const_mul (1 / 2)) ξ
  have hsplit :
      (fun y : ℝ ↦
        (ENNReal.ofReal (symmTruncExpJumpDensity b γ y)).toReal •
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) =
      fun y : ℝ ↦
        (((1 / 2) * truncExpJumpDensity b γ (-y) : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I) +
        (((1 / 2) * truncExpJumpDensity b γ y : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I) := by
    ext y
    rw [ENNReal.toReal_ofReal (symmTruncExpJumpDensity_nonneg b γ y),
      symmTruncExpJumpDensity_apply, Complex.real_smul, Complex.ofReal_add, add_mul]
  rw [hsplit, integral_add hint1 hint2]
  have hterm1 :
      ∫ y : ℝ,
        (((1 / 2) * truncExpJumpDensity b γ (-y) : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * MeasureTheory.charFun (truncExpJumpMeasure b γ) (-ξ) := by
    have hneg_int :
        (∫ y : ℝ,
          (((1 / 2) * truncExpJumpDensity b γ (-y) : ℝ) : ℂ) *
            Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) =
        ∫ y : ℝ,
          (((1 / 2) * truncExpJumpDensity b γ y : ℝ) : ℂ) *
            Complex.exp ((inner ℝ (-y) ξ : ℂ) * Complex.I) := by
      have h := integral_neg_eq_self (fun y : ℝ ↦
        (((1 / 2) * truncExpJumpDensity b γ (-y) : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I)) volume
      simpa only [neg_neg] using h.symm
    rw [hneg_int, charFun_apply, truncExpJumpMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (truncExpJumpDensity_nonneg b γ y), Complex.real_smul]
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    rw [show (ξ : ℂ) * -(y : ℂ) * Complex.I = -(ξ : ℂ) * y * Complex.I by ring]
    ring
  have hterm2 :
      ∫ y : ℝ,
        (((1 / 2) * truncExpJumpDensity b γ y : ℝ) : ℂ) *
          Complex.exp ((inner ℝ y ξ : ℂ) * Complex.I) =
      (1 / 2 : ℂ) * MeasureTheory.charFun (truncExpJumpMeasure b γ) ξ := by
    rw [charFun_apply, truncExpJumpMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (truncExpJumpDensity_nonneg b γ y), Complex.real_smul]
    push_cast
    ring
  rw [hterm1, hterm2, add_comm]

/-- Canonical product probability measure `rademacherMeasure.prod (truncExpJumpMeasure b γ)` on
`ℝ × ℝ` realizing independent `(ε, Y)` with `Y* = ε * Y`. -/
def symmTruncExpProductLaw (b γ : ℝ) : Measure (ℝ × ℝ) :=
  TauCeti.Probability.rademacherMeasure.prod (truncExpJumpMeasure b γ)

theorem symmTruncExpProductLaw_def (b γ : ℝ) :
    symmTruncExpProductLaw b γ =
      TauCeti.Probability.rademacherMeasure.prod (truncExpJumpMeasure b γ) := rfl

/-- For `0 < b` and `0 < γ`, `symmTruncExpProductLaw b γ` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_symmTruncExpProductLaw {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IsProbabilityMeasure (symmTruncExpProductLaw b γ) := by
  have : IsProbabilityMeasure (truncExpJumpMeasure b γ) :=
    isProbabilityMeasure_truncExpJumpMeasure hb hγ
  rw [symmTruncExpProductLaw_def]
  infer_instance

/-- First marginal of `symmTruncExpProductLaw b γ` (`0 < b`, `0 < γ`) is `rademacherMeasure`. -/
theorem map_fst_symmTruncExpProductLaw {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    (symmTruncExpProductLaw b γ).map Prod.fst = TauCeti.Probability.rademacherMeasure := by
  have : IsProbabilityMeasure (truncExpJumpMeasure b γ) :=
    isProbabilityMeasure_truncExpJumpMeasure hb hγ
  rw [symmTruncExpProductLaw_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Second marginal of `symmTruncExpProductLaw b γ` is `truncExpJumpMeasure b γ`. -/
theorem map_snd_symmTruncExpProductLaw (b γ : ℝ) :
    (symmTruncExpProductLaw b γ).map Prod.snd = truncExpJumpMeasure b γ := by
  have hsf : SFinite (truncExpJumpMeasure b γ) := by
    by_cases h : 0 < b ∧ 0 < γ
    · have : IsProbabilityMeasure (truncExpJumpMeasure b γ) :=
        isProbabilityMeasure_truncExpJumpMeasure h.1 h.2
      infer_instance
    · have h0 : truncExpJumpMeasure b γ = 0 := by
        rw [truncExpJumpMeasure_def]
        have hd : (fun y ↦ ENNReal.ofReal (truncExpJumpDensity b γ y)) = 0 := by
          ext y
          have hnot : ¬(0 < b ∧ 0 < γ ∧ γ ≤ y) := fun h' ↦ h ⟨h'.1, h'.2.1⟩
          simp [hnot]
        rw [hd, withDensity_zero]
      rw [h0]
      infer_instance
  rw [symmTruncExpProductLaw_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `symmTruncExpProductLaw b γ` (`0 < b`, `0 < γ`), the coordinates `Prod.fst` and
`Prod.snd` are independent. -/
theorem indepFun_fst_snd_symmTruncExpProductLaw {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    IndepFun Prod.fst Prod.snd (symmTruncExpProductLaw b γ) := by
  have : IsProbabilityMeasure (truncExpJumpMeasure b γ) :=
    isProbabilityMeasure_truncExpJumpMeasure hb hγ
  rw [symmTruncExpProductLaw_def]
  exact indepFun_prod measurable_id measurable_id

/-- Under `symmTruncExpProductLaw b γ` (`0 < b`, `0 < γ`), the product `(ε, Y) ↦ ε * Y` has law
`symmTruncExpJumpMeasure b γ` (`\label{lawY*}`). -/
theorem map_mul_symmTruncExpProductLaw {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ) :
    (symmTruncExpProductLaw b γ).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      symmTruncExpJumpMeasure b γ :=
  map_mul_eq_symmTruncExpJumpMeasure hb hγ
    (map_fst_symmTruncExpProductLaw hb hγ) (map_snd_symmTruncExpProductLaw b γ)
    (indepFun_fst_snd_symmTruncExpProductLaw hb hγ)

end SymmTruncExpJump

/-! ### 3. Compound Poisson Process `S_γ(t)` and Characteristic Function -/

section CompoundPoissonProcess

/-- Compound Poisson law at time `t` with jump intensity `a * E_1(√b * γ)` and symmetrized
Rademacher-jump distribution `symmTruncExpJumpMeasure b γ`. -/
def vgCompoundPoissonLaw (a b t γ : ℝ) : Measure ℝ :=
  TauCeti.Probability.compoundPoissonMeasure
    (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal
    (symmTruncExpJumpMeasure b γ)

theorem vgCompoundPoissonLaw_def (a b t γ : ℝ) :
    vgCompoundPoissonLaw a b t γ =
      TauCeti.Probability.compoundPoissonMeasure
        (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal
        (symmTruncExpJumpMeasure b γ) := rfl

@[simp, grind =] theorem vgCompoundPoissonLaw_apply (a b t γ : ℝ) (s : Set ℝ) :
    vgCompoundPoissonLaw a b t γ s =
      TauCeti.Probability.compoundPoissonMeasure
        (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal
        (symmTruncExpJumpMeasure b γ) s := rfl

/-- For `0 < b` and `0 < γ`, `vgCompoundPoissonLaw a b t γ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_vgCompoundPoissonLaw {b γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (a t : ℝ) :
    IsProbabilityMeasure (vgCompoundPoissonLaw a b t γ) := by
  have : IsProbabilityMeasure (symmTruncExpJumpMeasure b γ) :=
    isProbabilityMeasure_symmTruncExpJumpMeasure hb hγ
  rw [vgCompoundPoissonLaw_def]
  infer_instance

/-- At `t = 0`, `vgCompoundPoissonLaw a b 0 γ` is the Dirac mass at `0`. -/
@[simp] theorem vgCompoundPoissonLaw_zero_time (a b γ : ℝ) :
    vgCompoundPoissonLaw a b 0 γ = Measure.dirac 0 := by
  simp [vgCompoundPoissonLaw_def]

/-- Explicit compound Poisson random sum
$S_\gamma(t) = \sum_{j=0}^{N(t a E_1(\sqrt{b}\,\gamma)) - 1} Y_j^*$
realized on the product of a unit-rate Poisson counting process and an i.i.d. jump sequence
(using 0-indexed `Finset.range N` so there are $N$ summands, matching the characteristic function
$\exp(t a E_1(\sqrt{b}\,\gamma)(\mathbb{E}[e^{i\xi Y^*}] - 1))$ in line 392 of `main.tex`). -/
def vgCompoundPoissonSum (a b t γ : ℝ) (ω : (ℕ → ℝ≥0) × (ℕ → ℝ)) : ℝ :=
  ∑ j ∈ Finset.range
    (ProbabilityTheory.poissonCountingProcess 1
      (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal ω.1), ω.2 j

theorem vgCompoundPoissonSum_def (a b t γ : ℝ) :
    vgCompoundPoissonSum a b t γ = fun ω : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦
      ∑ j ∈ Finset.range
        (ProbabilityTheory.poissonCountingProcess 1
          (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal ω.1), ω.2 j := rfl

@[simp, grind =] theorem vgCompoundPoissonSum_apply (a b t γ : ℝ)
    (ω : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    vgCompoundPoissonSum a b t γ ω =
      ∑ j ∈ Finset.range
        (ProbabilityTheory.poissonCountingProcess 1
          (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal ω.1), ω.2 j := rfl

/-- At `t = 0`, `vgCompoundPoissonSum a b 0 γ` vanishes identically. -/
theorem vgCompoundPoissonSum_zero_time (a b γ : ℝ) (ω : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    vgCompoundPoissonSum a b 0 γ ω = 0 := by
  simp [vgCompoundPoissonSum_apply]

/-- Borel measurability of the explicit compound Poisson random sum `vgCompoundPoissonSum a b t γ`.
-/
@[fun_prop] theorem measurable_vgCompoundPoissonSum (a b t γ : ℝ) :
    Measurable (vgCompoundPoissonSum a b t γ) := by
  let r : ℝ≥0 := (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal
  have hN : Measurable (fun ω : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦
      ProbabilityTheory.poissonCountingProcess 1 r ω.1) :=
    (ProbabilityTheory.measurable_poissonCountingProcess 1 r).comp measurable_fst
  refine Measurable.comp (g := fun p : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range p.1, p.2 j)
    (measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j)
    (hN.prodMk measurable_snd)

private lemma infinitePi_map_finset_sum_range (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j) =
      μ.convolutionPower n := by
  induction n with
  | zero =>
    have h0 : (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range 0, x j) = fun _ ↦ (0 : ℝ) := by
      ext; simp
    rw [h0, Measure.map_const, measure_univ, one_smul, Measure.convolutionPower_zero]
  | succ n ih =>
    have hsum :
        (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range (n + 1), x j) =
          (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j) + fun x : ℕ → ℝ ↦ x n := by
      ext x
      simp [Finset.sum_range_succ]
    have hdisj : Disjoint {j : ℕ | j < n} ({n} : Set ℕ) :=
      Set.disjoint_left.mpr fun _ hj hn ↦ Nat.ne_of_lt hj hn
    have hφ : Measurable
        (fun y : ↥({j : ℕ | j < n}) → ℝ ↦
          ∑ j ∈ (Finset.range n).attach, y ⟨j.1, Finset.mem_range.mp j.2⟩) :=
      Finset.measurable_sum (Finset.range n).attach fun j _ ↦ measurable_pi_apply _
    have hψ : Measurable (fun y : ↥({n} : Set ℕ) → ℝ ↦ y ⟨n, rfl⟩) :=
      measurable_pi_apply _
    have hind_raw :=
      (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hdisj).comp hφ hψ
    have hind :
        IndepFun (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j) (fun x : ℕ → ℝ ↦ x n)
          (Measure.infinitePi fun _ : ℕ ↦ μ) := by
      convert hind_raw using 1
      · ext x
        simp [Finset.sum_attach]
      · ext x
        rfl
    have hm1 : Measurable (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j) :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j
    have hm2 : Measurable (fun x : ℕ → ℝ ↦ x n) := measurable_pi_apply n
    have hprod_eq :
        (Measure.map (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j)
            (Measure.infinitePi fun _ : ℕ ↦ μ)).prod μ =
          (Measure.infinitePi fun _ : ℕ ↦ μ).map
            (fun x : ℕ → ℝ ↦ (∑ j ∈ Finset.range n, x j, x n)) := by
      calc (Measure.map (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j)
              (Measure.infinitePi fun _ : ℕ ↦ μ)).prod μ
          = (Measure.map (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range n, x j)
              (Measure.infinitePi fun _ : ℕ ↦ μ)).prod
                ((Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x : ℕ → ℝ ↦ x n)) := by
            congr 1
            exact (Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) n).symm
        _ = (Measure.infinitePi fun _ : ℕ ↦ μ).map
              (fun x : ℕ → ℝ ↦ (∑ j ∈ Finset.range n, x j, x n)) :=
            (hind.map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).symm
    rw [hsum, Measure.convolutionPower_succ, ← ih, Measure.conv, hprod_eq,
      Measure.map_map measurable_add (hm1.prodMk hm2)]
    rfl

private lemma map_randomSum_prod_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → ℕ} {r : ℝ≥0}
    (hNm : Measurable N) (hN : P.map N = ProbabilityTheory.poissonMeasure r)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (P.prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map
        (fun ω : Ω × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range (N ω.1), ω.2 j) =
      TauCeti.Probability.compoundPoissonMeasure r μ := by
  let f : Ω × (ℕ → ℝ) → ℝ := fun ω ↦ ∑ j ∈ Finset.range (N ω.1), ω.2 j
  have hf : Measurable f :=
    Measurable.comp (g := fun p : ℕ × (ℕ → ℝ) ↦ ∑ j ∈ Finset.range p.1, p.2 j)
      (measurable_from_prod_countable_right fun n ↦
        Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_pi_apply j)
      ((hNm.comp measurable_fst).prodMk measurable_snd)
  ext s hs
  rw [Measure.map_apply hf hs, Measure.prod_apply (hf hs),
    TauCeti.Probability.compoundPoissonMeasure_apply, ← hN,
    lintegral_map (measurable_of_countable fun n : ℕ ↦ μ.convolutionPower n s) hNm]
  refine lintegral_congr fun ω₁ ↦ ?_
  have hfiber : Prod.mk ω₁ ⁻¹' f ⁻¹' s =
      (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range (N ω₁), x j) ⁻¹' s := rfl
  have hm_fib : Measurable (fun x : ℕ → ℝ ↦ ∑ j ∈ Finset.range (N ω₁), x j) :=
    Finset.measurable_sum (Finset.range (N ω₁)) fun j _ ↦ measurable_pi_apply j
  rw [hfiber, ← Measure.map_apply hm_fib hs, infinitePi_map_finset_sum_range]

/-- The pushforward law of the explicit compound Poisson random sum `vgCompoundPoissonSum a b t γ`
on the canonical product space equals `vgCompoundPoissonLaw a b t γ`. -/
theorem map_vgCompoundPoissonSum (a b t γ : ℝ) {hb : 0 < b} {hγ : 0 < γ} :
    (ProbabilityTheory.unitExpSeqLaw.prod
      (Measure.infinitePi fun _ : ℕ ↦ symmTruncExpJumpMeasure b γ)).map
        (vgCompoundPoissonSum a b t γ) =
      vgCompoundPoissonLaw a b t γ := by
  have : IsProbabilityMeasure (symmTruncExpJumpMeasure b γ) :=
    isProbabilityMeasure_symmTruncExpJumpMeasure hb hγ
  let r : ℝ≥0 := (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal
  have hN_law : ProbabilityTheory.unitExpSeqLaw.map (ProbabilityTheory.poissonCountingProcess 1 r) =
      ProbabilityTheory.poissonMeasure r := by
    simpa [one_mul] using (ProbabilityTheory.hasLaw_poissonCountingProcess 1 r).map_eq
  rw [vgCompoundPoissonLaw_def]
  exact map_randomSum_prod_infinitePi (ProbabilityTheory.measurable_poissonCountingProcess 1 r)
    hN_law (symmTruncExpJumpMeasure b γ)

/-- `HasLaw` statement for `vgCompoundPoissonSum a b t γ` on the canonical product space. -/
theorem hasLaw_vgCompoundPoissonSum (a b t γ : ℝ) {hb : 0 < b} {hγ : 0 < γ} :
    HasLaw (vgCompoundPoissonSum a b t γ) (vgCompoundPoissonLaw a b t γ)
      (ProbabilityTheory.unitExpSeqLaw.prod
        (Measure.infinitePi fun _ : ℕ ↦ symmTruncExpJumpMeasure b γ)) :=
  ⟨(measurable_vgCompoundPoissonSum a b t γ).aemeasurable,
    map_vgCompoundPoissonSum a b t γ (hb := hb) (hγ := hγ)⟩

/-- For `a ≥ 0`, `b > 0`, and `γ > 0`, the time-changed random sum `vgCompoundPoissonSum a b t γ`
agrees everywhere with `ProbabilityTheory.compoundPoissonLevyProcess` at jump rate
`a * E_1(√b * γ)`. -/
theorem vgCompoundPoissonSum_eq_compoundPoissonLevyProcess {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hγ : 0 < γ) (t : ℝ) (ω : (ℕ → ℝ≥0) × (ℕ → ℝ)) :
    vgCompoundPoissonSum a b t γ ω =
      ProbabilityTheory.compoundPoissonLevyProcess
        (a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal t ω := by
  have hE_pos : 0 < Real.expIntegralE1 (Real.sqrt b * γ) :=
    Real.expIntegralE1_pos (mul_pos (Real.sqrt_pos.mpr hb) hγ)
  have hr_eq : (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal =
      (a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal * t.toNNReal := by
    by_cases ht : 0 ≤ t
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg (mul_nonneg ht ha) hE_pos.le),
        Real.coe_toNNReal _ (mul_nonneg ha hE_pos.le), Real.coe_toNNReal _ ht]
      ring
    · have ht_lt : t ≤ 0 := (lt_of_not_ge ht).le
      have hprod_le : t * a * Real.expIntegralE1 (Real.sqrt b * γ) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg ht_lt (mul_nonneg ha hE_pos.le)
      rw [Real.toNNReal_of_nonpos hprod_le, Real.toNNReal_of_nonpos ht_lt, mul_zero]
  rw [vgCompoundPoissonSum_apply, ProbabilityTheory.compoundPoissonLevyProcess_def, hr_eq]
  congr 1
  simp only [ProbabilityTheory.poissonCountingProcess_def, one_mul]

/-- For `a ≥ 0`, `b > 0`, and `γ > 0`, `t ↦ vgCompoundPoissonSum a b t γ` is a càdlàg Lévy
process (`ProbabilityTheory.IsLevyProcess`) with jump law `symmTruncExpJumpMeasure b γ`. -/
theorem isLevyProcess_vgCompoundPoissonSum {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hγ : 0 < γ) :
    ProbabilityTheory.IsLevyProcess
      (ProbabilityTheory.unitExpSeqLaw.prod
        (Measure.infinitePi fun _ : ℕ ↦ symmTruncExpJumpMeasure b γ))
      (fun t ω ↦ vgCompoundPoissonSum a b t γ ω) := by
  have : IsProbabilityMeasure (symmTruncExpJumpMeasure b γ) :=
    isProbabilityMeasure_symmTruncExpJumpMeasure hb hγ
  have heq : (fun t ω ↦ vgCompoundPoissonSum a b t γ ω) =
      ProbabilityTheory.compoundPoissonLevyProcess
        (a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal := by
    ext t ω
    exact vgCompoundPoissonSum_eq_compoundPoissonLevyProcess ha hb hγ t ω
  rw [heq]
  exact ProbabilityTheory.compoundPoissonLevyProcess_isLevy (symmTruncExpJumpMeasure b γ) _

/-- **Abstract compound Poisson random sum law**: on any probability space `(Ω, P)`, if `N` has
law `poissonMeasure (t * a * E_1(√b * γ)).toNNReal` and is independent of an i.i.d. sequence
`Ystar j ~ symmTruncExpJumpMeasure b γ`, then `∑ j < N, Ystar j` has law
`vgCompoundPoissonLaw a b t γ`. -/
theorem hasLaw_sum_range_eq_vgCompoundPoissonLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b t γ : ℝ} {N : Ω → ℕ} {Ystar : ℕ → Ω → ℝ}
    (hN : HasLaw N (ProbabilityTheory.poissonMeasure
      (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal) P)
    (hY_indep : ProbabilityTheory.iIndepFun Ystar P)
    (hY_law : ∀ j : ℕ, HasLaw (Ystar j) (symmTruncExpJumpMeasure b γ) P)
    (hNY : ProbabilityTheory.IndepFun N (fun ω j ↦ Ystar j ω) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range (N ω), Ystar j ω)
      (vgCompoundPoissonLaw a b t γ) P := by
  rw [vgCompoundPoissonLaw_def, TauCeti.Probability.compoundPoissonMeasure_def]
  exact hY_indep.hasLaw_sum_range_bind hY_law hN hNY

private lemma iIndepFun_prod_of_indepFun_measurable {Ω₀ ι Ξ X' : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] [MeasurableSpace X']
    {P : Measure Ω₀} {ξSeq : ι → Ω₀ → Ξ} {ωSeq : ι → Ω₀ → X'}
    (hξ_m : ∀ i, Measurable (ξSeq i)) (hω_m : ∀ i, Measurable (ωSeq i))
    (hξ : iIndepFun ξSeq P) (hω : iIndepFun ωSeq P)
    (hind : IndepFun (fun ω₀ i ↦ ξSeq i ω₀) (fun ω₀ i ↦ ωSeq i ω₀) P) :
    iIndepFun (fun i ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)) P := by
  classical
  let Z : ι → Ω₀ → Ξ × X' := fun i ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)
  let piSys : ι → Set (Set Ω₀) := fun i ↦
    {s : Set Ω₀ | ∃ (A : Set Ξ) (B : Set X'),
      MeasurableSet A ∧ MeasurableSet B ∧ Z i ⁻¹' (A ×ˢ B) = s}
  have h_le : ∀ i, (inferInstance : MeasurableSpace (Ξ × X')).comap (Z i) ≤
      (inferInstance : MeasurableSpace Ω₀) :=
    fun i ↦ ((hξ_m i).prodMk (hω_m i)).comap_le
  have h_pi : ∀ i, IsPiSystem (piSys i) := by
    intro i s₁ hs₁ s₂ hs₂ _
    obtain ⟨A₁, B₁, hA₁, hB₁, rfl⟩ := hs₁
    obtain ⟨A₂, B₂, hA₂, hB₂, rfl⟩ := hs₂
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    rw [← Set.preimage_inter, Set.prod_inter_prod]
  have h_gen : ∀ i, (inferInstance : MeasurableSpace (Ξ × X')).comap (Z i) =
      MeasurableSpace.generateFrom (piSys i) := by
    intro i
    rw [generateFrom_prod.symm, MeasurableSpace.comap_generateFrom]
    refine congrArg MeasurableSpace.generateFrom ?_
    ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, piSys]
    constructor
    · rintro ⟨t, ⟨A, hA, B, hB, rfl⟩, rfl⟩
      exact ⟨A, B, hA, hB, rfl⟩
    · rintro ⟨A, B, hA, hB, rfl⟩
      exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
  have h_ind : iIndepSets piSys P := by
    rw [iIndepSets_iff]
    intro S f hf
    choose! A B hA_m hB_m hf_eq using fun i (hi : i ∈ S) ↦ hf i hi
    let A' : ι → Set Ξ := fun i ↦ if hi : i ∈ S then A i else Set.univ
    let B' : ι → Set X' := fun i ↦ if hi : i ∈ S then B i else Set.univ
    have hA'_m : ∀ i, MeasurableSet (A' i) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [A', hi, hA_m]
    have hB'_m : ∀ i, MeasurableSet (B' i) := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [B', hi, hB_m]
    have hf_eq' : ∀ i ∈ S, f i = ξSeq i ⁻¹' A' i ∩ ωSeq i ⁻¹' B' i := by
      intro i hi
      have hA' : A' i = A i := by simp [A', hi]
      have hB' : B' i = B i := by simp [B', hi]
      rw [hA', hB', ← hf_eq i hi]
      rfl
    have hU_eq : (fun ω₀ i ↦ ξSeq i ω₀) ⁻¹' Set.pi (S : Set ι) A' =
        ⋂ i ∈ S, ξSeq i ⁻¹' A' i := by
      ext ω₀; simp
    have hV_eq : (fun ω₀ i ↦ ωSeq i ω₀) ⁻¹' Set.pi (S : Set ι) B' =
        ⋂ i ∈ S, ωSeq i ⁻¹' B' i := by
      ext ω₀; simp
    have hinter_eq : (⋂ i ∈ S, f i) =
        ((fun ω₀ i ↦ ξSeq i ω₀) ⁻¹' Set.pi (S : Set ι) A') ∩
          ((fun ω₀ i ↦ ωSeq i ω₀) ⁻¹' Set.pi (S : Set ι) B') := by
      rw [hU_eq, hV_eq]
      ext ω₀
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨fun i hi ↦ ((hf_eq' i hi).subset (h i hi)).1,
          fun i hi ↦ ((hf_eq' i hi).subset (h i hi)).2⟩
      · rintro ⟨h1, h2⟩ i hi
        rw [hf_eq' i hi]
        exact ⟨h1 i hi, h2 i hi⟩
    have hSU : MeasurableSet (Set.pi (S : Set ι) A') :=
      MeasurableSet.pi S.countable_toSet fun i _ ↦ hA'_m i
    have hSV : MeasurableSet (Set.pi (S : Set ι) B') :=
      MeasurableSet.pi S.countable_toSet fun i _ ↦ hB'_m i
    rw [hinter_eq, hind.measure_inter_preimage_eq_mul _ _ hSU hSV, hU_eq, hV_eq,
      hξ.measure_inter_preimage_eq_mul S (fun i _ ↦ hA'_m i),
      hω.measure_inter_preimage_eq_mul S (fun i _ ↦ hB'_m i),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hind_i : (ξSeq i) ⟂ᵢ[P] (ωSeq i) :=
      hind.comp (measurable_pi_apply i) (measurable_pi_apply i)
    rw [← hind_i.measure_inter_preimage_eq_mul _ _ (hA'_m i) (hB'_m i), hf_eq' i hi]
  rw [iIndepFun_iff_iIndep]
  exact iIndepSets.iIndep h_le piSys h_pi h_gen h_ind

private lemma iIndepFun_prod_of_indepFun_ae {Ω₀ ι Ξ X' : Type*} [Countable ι]
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] [MeasurableSpace X']
    {P : Measure Ω₀} {ξSeq : ι → Ω₀ → Ξ} {ωSeq : ι → Ω₀ → X'}
    (hξ_ae : ∀ i, AEMeasurable (ξSeq i) P) (hω_ae : ∀ i, AEMeasurable (ωSeq i) P)
    (hξ : iIndepFun ξSeq P) (hω : iIndepFun ωSeq P)
    (hind : IndepFun (fun ω₀ i ↦ ξSeq i ω₀) (fun ω₀ i ↦ ωSeq i ω₀) P) :
    iIndepFun (fun i ω₀ ↦ (ξSeq i ω₀, ωSeq i ω₀)) P := by
  let ξ' : ι → Ω₀ → Ξ := fun i ↦ (hξ_ae i).mk (ξSeq i)
  let ω' : ι → Ω₀ → X' := fun i ↦ (hω_ae i).mk (ωSeq i)
  have hξ_eq : ∀ i, ξSeq i =ᵐ[P] ξ' i := fun i ↦ (hξ_ae i).ae_eq_mk
  have hω_eq : ∀ i, ωSeq i =ᵐ[P] ω' i := fun i ↦ (hω_ae i).ae_eq_mk
  have hξ_path : (fun ω₀ i ↦ ξSeq i ω₀) =ᵐ[P] (fun ω₀ i ↦ ξ' i ω₀) := by
    filter_upwards [ae_all_iff.mpr hξ_eq] with ω₀ hω₀
    exact funext hω₀
  have hω_path : (fun ω₀ i ↦ ωSeq i ω₀) =ᵐ[P] (fun ω₀ i ↦ ω' i ω₀) := by
    filter_upwards [ae_all_iff.mpr hω_eq] with ω₀ hω₀
    exact funext hω₀
  have hZ' : iIndepFun (fun i ω₀ ↦ (ξ' i ω₀, ω' i ω₀)) P :=
    iIndepFun_prod_of_indepFun_measurable
      (fun i ↦ (hξ_ae i).measurable_mk) (fun i ↦ (hω_ae i).measurable_mk)
      (hξ.congr hξ_eq) (hω.congr hω_eq) (hind.congr hξ_path hω_path)
  refine hZ'.congr fun i ↦ ?_
  filter_upwards [hξ_eq i, hω_eq i] with ω₀ h1 h2
  exact Prod.ext h1.symm h2.symm

/-- **Abstract compound Poisson random sum law from Rademacher signs and truncated exponential
jumps** (lines 368–392): given i.i.d. Rademacher signs `ε_j`, independent i.i.d. jumps
`Y_j ~ truncExpJumpMeasure b γ`, and a Poisson count `N` independent of `(ε, Y)`, the random
sum `∑ j < N, ε_j * Y_j` has law `vgCompoundPoissonLaw a b t γ`. -/
theorem hasLaw_sum_range_mul_eq_vgCompoundPoissonLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b t γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    {N : Ω → ℕ} {ε Y : ℕ → Ω → ℝ}
    (hN : HasLaw N (ProbabilityTheory.poissonMeasure
      (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal) P)
    (hε_indep : ProbabilityTheory.iIndepFun ε P)
    (hε_law : ∀ j : ℕ, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P)
    (hY_indep : ProbabilityTheory.iIndepFun Y P)
    (hY_law : ∀ j : ℕ, HasLaw (Y j) (truncExpJumpMeasure b γ) P)
    (hεY : ProbabilityTheory.IndepFun (fun ω j ↦ ε j ω) (fun ω j ↦ Y j ω) P)
    (hN_indep : ProbabilityTheory.IndepFun N (fun ω j ↦ (ε j ω, Y j ω)) P) :
    HasLaw (fun ω ↦ ∑ j ∈ Finset.range (N ω), ε j ω * Y j ω)
      (vgCompoundPoissonLaw a b t γ) P := by
  have hε_seq : AEMeasurable (fun ω j ↦ ε j ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hε_law j).aemeasurable
  have hY_seq : AEMeasurable (fun ω j ↦ Y j ω) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hY_law j).aemeasurable
  have hmul_law : ∀ j : ℕ,
      HasLaw (fun ω ↦ ε j ω * Y j ω) (symmTruncExpJumpMeasure b γ) P := fun j ↦ by
    have hind_j : IndepFun (ε j) (Y j) P :=
      hεY.comp₀ hε_seq hY_seq (measurable_pi_apply j).aemeasurable
        (measurable_pi_apply j).aemeasurable
    exact ⟨(hε_law j).aemeasurable.mul (hY_law j).aemeasurable,
      map_mul_eq_symmTruncExpJumpMeasure hb hγ (hε_law j).map_eq (hY_law j).map_eq hind_j⟩
  have hpair_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ (ε j ω, Y j ω)) P :=
    iIndepFun_prod_of_indepFun_ae
      (fun j ↦ (hε_law j).aemeasurable) (fun j ↦ (hY_law j).aemeasurable)
      hε_indep hY_indep hεY
  have hprod_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ ε j ω * Y j ω) P :=
    ProbabilityTheory.Kernel.iIndepFun.comp hpair_indep (fun _ (p : ℝ × ℝ) ↦ p.1 * p.2)
      (fun _ ↦ measurable_mul)
  have hpair_ae : AEMeasurable (fun ω j ↦ (ε j ω, Y j ω)) P :=
    aemeasurable_pi_iff.2 fun j ↦ (hε_law j).aemeasurable.prodMk (hY_law j).aemeasurable
  have hmul_seq : Measurable (fun (f : ℕ → ℝ × ℝ) (j : ℕ) ↦ (f j).1 * (f j).2) :=
    Measurable.of_eval fun j ↦ (measurable_fst.mul measurable_snd).comp (measurable_pi_apply j)
  have hN_mul : ProbabilityTheory.IndepFun N (fun ω j ↦ ε j ω * Y j ω) P :=
    hN_indep.comp₀ hN.aemeasurable hpair_ae aemeasurable_id hmul_seq.aemeasurable
  exact hasLaw_sum_range_eq_vgCompoundPoissonLaw hN hprod_indep hmul_law hN_mul

private lemma integrableOn_cexp_mul_exp_neg_sqrt_mul_div_Ioi {b γ : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (ξ : ℝ) :
    IntegrableOn
      (fun y : ℝ ↦
        Complex.exp (Complex.I * ξ * y) * ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ))
      (Ioi γ) := by
  refine (integrableOn_exp_neg_sqrt_mul_div_Ioi hb hγ).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : γ < y)
  have hre : (Complex.I * (ξ : ℂ) * (y : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (hγ.trans hy).le)]

private lemma charFun_truncExpJumpMeasure_sub_one {b γ : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (ξ : ℝ) :
    MeasureTheory.charFun (truncExpJumpMeasure b γ) ξ - 1 =
      (1 / (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ)) *
        ∫ y in Ioi γ,
          (Complex.exp (Complex.I * ξ * y) - 1) *
            ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ) := by
  have hE_pos : 0 < Real.expIntegralE1 (Real.sqrt b * γ) :=
    Real.expIntegralE1_pos (mul_pos (Real.sqrt_pos.mpr hb) hγ)
  have hE0 : (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hE_pos.ne'
  have h1 :
      (1 : ℂ) =
        (1 / (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ)) *
          ∫ y in Ioi γ, ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_exp_neg_sqrt_mul_div_Ioi hb hγ, one_div_mul_cancel hE0]
  have hint1 : IntegrableOn
      (fun y : ℝ ↦
        Complex.exp (Complex.I * ξ * y) * ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ))
      (Ioi γ) :=
    integrableOn_cexp_mul_exp_neg_sqrt_mul_div_Ioi hb hγ ξ
  have hint2 : IntegrableOn
      (fun y : ℝ ↦ ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) (Ioi γ) :=
    (integrableOn_exp_neg_sqrt_mul_div_Ioi hb hγ).ofReal
  conv_lhs =>
    rw [charFun_truncExpJumpMeasure hb hγ ξ]
    rhs
    rw [h1]
  rw [← mul_sub, ← integral_sub hint1 hint2]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  ring

/-- **Characteristic function of the compound Poisson process $S_\gamma(t)$** (lines 392–397):
for $a > 0$, $b > 0$, $t \ge 0$, $\gamma > 0$, and $\xi \in \mathbb{R}$,
$$\mathbb{E}\!\left[e^{i \xi S_\gamma(t)}\right] =
\exp\!\left(t\left(\frac{a}{2}\int_\gamma^\infty (e^{i\xi y} - 1)\frac{e^{-\sqrt{b}\,y}}{y}\,dy
+ \frac{a}{2}\int_\gamma^\infty (e^{-i\xi y} - 1)\frac{e^{-\sqrt{b}\,y}}{y}\,dy\right)\right).$$ -/
theorem charFun_vgCompoundPoissonLaw {a b t γ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hγ : 0 < γ) (ξ : ℝ) :
    MeasureTheory.charFun (vgCompoundPoissonLaw a b t γ) ξ =
      Complex.exp ((t : ℂ) *
        ((a / 2 : ℂ) *
            (∫ y in Ioi γ,
              (Complex.exp (Complex.I * ξ * y) - 1) *
                ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) +
          (a / 2 : ℂ) *
            ∫ y in Ioi γ,
              (Complex.exp (-Complex.I * ξ * y) - 1) *
                ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ))) := by
  have : IsProbabilityMeasure (symmTruncExpJumpMeasure b γ) :=
    isProbabilityMeasure_symmTruncExpJumpMeasure hb hγ
  have hE_pos : 0 < Real.expIntegralE1 (Real.sqrt b * γ) :=
    Real.expIntegralE1_pos (mul_pos (Real.sqrt_pos.mpr hb) hγ)
  have hE0 : (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hE_pos.ne'
  let r : ℝ≥0 := (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal
  have hr : (r : ℂ) = (t : ℂ) * (a : ℂ) * (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ) := by
    have hr_real : (r : ℝ) = t * a * Real.expIntegralE1 (Real.sqrt b * γ) :=
      Real.coe_toNNReal _ (by positivity)
    exact_mod_cast hr_real
  rw [vgCompoundPoissonLaw_def, TauCeti.Probability.charFun_compoundPoissonMeasure r _ ξ, hr,
    charFun_symmTruncExpJumpMeasure hb hγ ξ]
  have hhalf_sub :
      ((1 / 2 : ℂ) * MeasureTheory.charFun (truncExpJumpMeasure b γ) ξ +
          (1 / 2 : ℂ) * MeasureTheory.charFun (truncExpJumpMeasure b γ) (-ξ)) - 1 =
        (1 / 2 : ℂ) * (MeasureTheory.charFun (truncExpJumpMeasure b γ) ξ - 1) +
          (1 / 2 : ℂ) * (MeasureTheory.charFun (truncExpJumpMeasure b γ) (-ξ) - 1) := by
    ring
  rw [hhalf_sub, charFun_truncExpJumpMeasure_sub_one hb hγ ξ,
    charFun_truncExpJumpMeasure_sub_one hb hγ (-ξ)]
  have hneg_int :
      (∫ y in Ioi γ,
        (Complex.exp (Complex.I * ((-ξ : ℝ) : ℂ) * y) - 1) *
          ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) =
      ∫ y in Ioi γ,
        (Complex.exp (-Complex.I * ξ * y) - 1) *
          ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    push_cast
    have harg : Complex.I * (-(ξ : ℂ)) * y = -Complex.I * ξ * y := by ring
    rw [harg]
  rw [hneg_int]
  congr 1
  generalize
    (∫ y in Ioi γ,
      (Complex.exp (Complex.I * ξ * y) - 1) *
        ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) = I₁
  generalize
    (∫ y in Ioi γ,
      (Complex.exp (-Complex.I * ξ * y) - 1) *
        ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) = I₂
  generalize (Real.expIntegralE1 (Real.sqrt b * γ) : ℂ) = E at hE0 ⊢
  calc (t : ℂ) * a * E * ((1 / 2 : ℂ) * ((1 / E) * I₁) + (1 / 2 : ℂ) * ((1 / E) * I₂))
      = (E * (1 / E)) * ((t : ℂ) * ((a / 2 : ℂ) * I₁ + (a / 2 : ℂ) * I₂)) := by ring
    _ = (t : ℂ) * ((a / 2 : ℂ) * I₁ + (a / 2 : ℂ) * I₂) := by
        rw [mul_one_div_cancel hE0, one_mul]

/-- **Characteristic function of an abstract compound Poisson random sum** (lines 392–397):
for any Poisson count `N` of rate `t a E_1(√b γ)` independent of an i.i.d. sequence
`Ystar j ~ symmTruncExpJumpMeasure b γ`, the random sum $\sum_{j=0}^{N-1} Y_j^*$ has the exact
characteristic function of `vgCompoundPoissonLaw a b t γ`. -/
theorem charFun_sum_range_eq_vgCompoundPoissonLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a b t γ : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (hγ : 0 < γ)
    {N : Ω → ℕ} {Ystar : ℕ → Ω → ℝ}
    (hN : HasLaw N (ProbabilityTheory.poissonMeasure
      (t * a * Real.expIntegralE1 (Real.sqrt b * γ)).toNNReal) P)
    (hY_indep : ProbabilityTheory.iIndepFun Ystar P)
    (hY_law : ∀ j : ℕ, HasLaw (Ystar j) (symmTruncExpJumpMeasure b γ) P)
    (hNY : ProbabilityTheory.IndepFun N (fun ω j ↦ Ystar j ω) P) (ξ : ℝ) :
    MeasureTheory.charFun (P.map (fun ω ↦ ∑ j ∈ Finset.range (N ω), Ystar j ω)) ξ =
      Complex.exp ((t : ℂ) *
        ((a / 2 : ℂ) *
            (∫ y in Ioi γ,
              (Complex.exp (Complex.I * ξ * y) - 1) *
                ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ)) +
          (a / 2 : ℂ) *
            ∫ y in Ioi γ,
              (Complex.exp (-Complex.I * ξ * y) - 1) *
                ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ))) := by
  rw [(hasLaw_sum_range_eq_vgCompoundPoissonLaw hN hY_indep hY_law hNY).map_eq,
    charFun_vgCompoundPoissonLaw ha hb ht hγ ξ]

end CompoundPoissonProcess

/-! ### 4. Convergence in Distribution as `γ → 0⁺` (`\label{convergence}`, Corollary 3.3) -/

section ConvergenceLimit

/-- **Pointwise characteristic function convergence as $\gamma \to 0^+$** (lines 398–402):
for $a > 0$, $b > 0$, $t \ge 0$, and $\xi \in \mathbb{R}$,
$$\lim_{\gamma \to 0^+} \mathbb{E}\!\left[e^{i \xi S_\gamma(t)}\right] =
\left(1 + \frac{\xi^2}{b}\right)^{-a(t/2)}.$$ -/
theorem tendsto_charFun_vgCompoundPoissonLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ξ : ℝ) :
    Tendsto (fun γ : ℝ ↦ MeasureTheory.charFun (vgCompoundPoissonLaw a b t γ) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * (t / 2) : ℂ)))) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hpos_int := tendsto_setIntegral_Ioi_cexp_sub_one_gammaKernel hsb ξ
  have hneg_int_raw := tendsto_setIntegral_Ioi_cexp_sub_one_gammaKernel hsb (-ξ)
  have hneg_int :
      Tendsto
        (fun γ : ℝ ↦
          ∫ y in Ioi γ,
            (Complex.exp (-Complex.I * ξ * y) - 1) *
              ((Real.exp (-Real.sqrt b * y) / y : ℝ) : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.log (1 + Complex.I * ξ / Real.sqrt b))) := by
    have hsimp : (1 : ℂ) - Complex.I * ((-ξ : ℝ) : ℂ) / Real.sqrt b =
        1 + Complex.I * ξ / Real.sqrt b := by
      push_cast; ring
    rw [hsimp] at hneg_int_raw
    refine hneg_int_raw.congr fun γ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    push_cast
    have harg : Complex.I * (-(ξ : ℂ)) * y = -Complex.I * ξ * y := by ring
    rw [harg]
  have hexp_lim :=
    ((hpos_int.const_mul (a / 2 : ℂ)).add (hneg_int.const_mul (a / 2 : ℂ))).const_mul (t : ℂ)
  have hlim_eq :
      Complex.exp
          ((t : ℂ) *
            ((a / 2 : ℂ) * (-Complex.log (1 - Complex.I * ξ / Real.sqrt b)) +
              (a / 2 : ℂ) * (-Complex.log (1 + Complex.I * ξ / Real.sqrt b)))) =
        (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * (t / 2) : ℂ)) := by
    have hfac :
        (t : ℂ) *
            ((a / 2 : ℂ) * (-Complex.log (1 - Complex.I * ξ / Real.sqrt b)) +
              (a / 2 : ℂ) * (-Complex.log (1 + Complex.I * ξ / Real.sqrt b))) =
          -(a * (t / 2) : ℂ) *
            (Complex.log (1 - Complex.I * ξ / Real.sqrt b) +
              Complex.log (1 + Complex.I * ξ / Real.sqrt b)) := by
      ring
    rw [hfac, clog_one_sub_div_sqrt_add_clog_one_add_div_sqrt hb ξ]
    have hcpow := cexp_neg_mul_log_one_add_sq_div_eq_cpow hb a (t / 2) ξ
    push_cast at hcpow ⊢
    exact hcpow
  have hcexp := Complex.continuous_exp.continuousAt.tendsto.comp hexp_lim
  rw [hlim_eq] at hcexp
  refine hcexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  dsimp only [Function.comp_apply]
  rw [charFun_vgCompoundPoissonLaw ha hb ht hγ ξ]

/-- **Sequential weak convergence in `ProbabilityMeasure ℝ`** (Corollary 3.3 via Lévy's
continuity theorem): along any sequence $\gamma_n \to 0^+$, the compound Poisson laws
`vgCompoundPoissonLaw a b t (γ n)` converge weakly to any probability measure $\mu_0$ on
$\mathbb{R}$ with Variance Gamma characteristic function $(1 + \xi^2 / b)^{-a(t/2)}$. -/
theorem tendsto_probabilityMeasure_vgCompoundPoissonLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {μ₀ : ProbabilityMeasure ℝ}
    (hμ₀ : ∀ ξ : ℝ, MeasureTheory.charFun (μ₀ : Measure ℝ) ξ =
      (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * (t / 2) : ℂ))) :
    Tendsto
      (fun n : ℕ ↦
        have : IsProbabilityMeasure (vgCompoundPoissonLaw a b t (γ n)) :=
          isProbabilityMeasure_vgCompoundPoissonLaw hb (hγ_pos n) a t
        (vgCompoundPoissonLaw a b t (γ n)).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
  refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ ↦ ?_
  have h := (tendsto_charFun_vgCompoundPoissonLaw ha hb ht ξ).comp hγ
  rw [← hμ₀ ξ] at h
  exact h

/-- Auxiliary abbreviation for the distributional convergence statement of Corollary 3.3
(`\label{convergence}`), unifying the three `TendstoInDistribution` formulations below. -/
abbrev TendstoInDistributionVGCompoundPoisson
    (a b t : ℝ) (hb : 0 < b) {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n)
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : Ω' → ℝ) : Prop :=
  let : ∀ n : ℕ, IsProbabilityMeasure (symmTruncExpJumpMeasure b (γ n)) :=
    fun n ↦ isProbabilityMeasure_symmTruncExpJumpMeasure hb (hγ_pos n)
  MeasureTheory.TendstoInDistribution
    (fun n : ℕ ↦ vgCompoundPoissonSum a b t (γ n))
    atTop Z
    (fun n : ℕ ↦
      ProbabilityTheory.unitExpSeqLaw.prod
        (Measure.infinitePi fun _ : ℕ ↦ symmTruncExpJumpMeasure b (γ n)))
    P'

/-- **Corollary 3.3 (`\label{convergence}`)**: along any sequence $\gamma_n \to 0^+$, the
compound Poisson random sums $S_{\gamma_n}(t)$ converge in distribution (`TendstoInDistribution`)
to any real random variable $Z$ having the Variance Gamma law at time $t/2$ with characteristic
function $(1 + \xi^2 / b)^{-a(t/2)}$. -/
theorem tendstoInDistribution_vgCompoundPoissonSum {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ_charFun : ∀ ξ : ℝ, MeasureTheory.charFun (P'.map Z) ξ =
      (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * (t / 2) : ℂ))) :
    TendstoInDistributionVGCompoundPoisson a b t hb hγ_pos P' Z := by
  let : ∀ n : ℕ, IsProbabilityMeasure (symmTruncExpJumpMeasure b (γ n)) :=
    fun n ↦ isProbabilityMeasure_symmTruncExpJumpMeasure hb (hγ_pos n)
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_vgCompoundPoissonSum a b t (γ n)).aemeasurable) hZ_meas fun ξ ↦ ?_
  have h := (tendsto_charFun_vgCompoundPoissonLaw ha hb ht ξ).comp hγ
  rw [← hZ_charFun ξ] at h
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [map_vgCompoundPoissonSum a b t (γ n) (hb := hb) (hγ := hγ_pos n)]

/-- Corollary 3.3 (`\label{convergence}`) formulated directly in terms of `HasLaw Z μ₀ P'` for a
limit law `μ₀` with Variance Gamma characteristic function `(1 + ξ ^ 2 / b) ^ (-(a * (t / 2)))`.
-/
theorem tendstoInDistribution_vgCompoundPoissonSum_of_hasLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {μ₀ : Measure ℝ} (hZ : HasLaw Z μ₀ P')
    (hμ₀ : ∀ ξ : ℝ, MeasureTheory.charFun μ₀ ξ =
      (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * (t / 2) : ℂ))) :
    TendstoInDistributionVGCompoundPoisson a b t hb hγ_pos P' Z :=
  tendstoInDistribution_vgCompoundPoissonSum ha hb ht hγ_pos hγ hZ.aemeasurable
    fun ξ ↦ by rw [hZ.map_eq, hμ₀ ξ]

/-- **Corollary 3.3 (`\label{convergence}`) for the Variance Gamma law `vgLaw a b (t / 2)`**:
for $a > 0$, $b > 0$, $t > 0$, and any sequence $\gamma_n \to 0^+$, the compound Poisson random
sums $S_{\gamma_n}(t)$ converge in distribution (`TendstoInDistribution`) to any real random
variable $Z$ having law `vgLaw a b (t / 2)`. -/
theorem tendstoInDistribution_vgCompoundPoissonSum_vgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (vgLaw a b (t / 2)) P') :
    TendstoInDistributionVGCompoundPoisson a b t hb hγ_pos P' Z :=
  tendstoInDistribution_vgCompoundPoissonSum_of_hasLaw ha hb ht.le hγ_pos hγ hZ fun ξ ↦ by
    rw [charFun_vgLaw ha hb (half_pos ht) ξ]
    push_cast
    rfl

/-- **Corollary 3.3 (`\label{convergence}`) on arbitrary probability spaces**: any sequence of
random variables `S n` having law `vgCompoundPoissonLaw a b t (γ n)` (in particular, any
abstract realization of $\sum_{j=0}^{N(t a E_1(\sqrt{b}\,\gamma_n))-1} Y_j^*$) converges in
distribution as $\gamma_n \to 0^+$ to any real random variable `Z` with law `vgLaw a b (t / 2)`.
-/
theorem tendstoInDistribution_of_hasLaw_vgCompoundPoissonLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    {Pₙ : (n : ℕ) → Measure (Ωₙ n)} [∀ n, IsProbabilityMeasure (Pₙ n)]
    {S : (n : ℕ) → Ωₙ n → ℝ}
    (hS : ∀ n : ℕ, HasLaw (S n) (vgCompoundPoissonLaw a b t (γ n)) (Pₙ n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (vgLaw a b (t / 2)) P') :
    MeasureTheory.TendstoInDistribution S atTop Z Pₙ P' := by
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (hS n).aemeasurable) hZ.aemeasurable fun ξ ↦ ?_
  have h := (tendsto_charFun_vgCompoundPoissonLaw ha hb ht.le ξ).comp hγ
  have hcf : MeasureTheory.charFun (P'.map Z) ξ =
      (1 + (ξ : ℂ) ^ 2 / b) ^ (-(a * (t / 2) : ℂ)) := by
    rw [hZ.map_eq, charFun_vgLaw ha hb (half_pos ht) ξ]
    push_cast
    rfl
  rw [← hcf] at h
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [(hS n).map_eq]

/-- **Corollary 3.3 (`\label{convergence}`) for arbitrary Poisson counts and i.i.d. jumps**:
on any sequence of probability spaces `(Ωₙ n, Pₙ n)` supporting a Poisson count `N n` with rate
`t a E_1(√b γ_n)` independent of i.i.d. symmetrized jumps `Ystar n j ~ symmTruncExpJumpMeasure`,
the random sums converge in distribution to `vgLaw a b (t / 2)` as `γ n → 0⁺`. -/
theorem tendstoInDistribution_sum_range_vgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    {Pₙ : (n : ℕ) → Measure (Ωₙ n)} [∀ n, IsProbabilityMeasure (Pₙ n)]
    {N : (n : ℕ) → Ωₙ n → ℕ} {Ystar : (n : ℕ) → ℕ → Ωₙ n → ℝ}
    (hN : ∀ n : ℕ, HasLaw (N n) (ProbabilityTheory.poissonMeasure
      (t * a * Real.expIntegralE1 (Real.sqrt b * γ n)).toNNReal) (Pₙ n))
    (hY_indep : ∀ n : ℕ, ProbabilityTheory.iIndepFun (Ystar n) (Pₙ n))
    (hY_law : ∀ n j : ℕ, HasLaw (Ystar n j) (symmTruncExpJumpMeasure b (γ n)) (Pₙ n))
    (hNY : ∀ n : ℕ, ProbabilityTheory.IndepFun (N n) (fun ω j ↦ Ystar n j ω) (Pₙ n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (vgLaw a b (t / 2)) P') :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ ∑ j ∈ Finset.range (N n ω), Ystar n j ω) atTop Z Pₙ P' :=
  tendstoInDistribution_of_hasLaw_vgCompoundPoissonLaw ha hb ht hγ
    (fun n ↦ hasLaw_sum_range_eq_vgCompoundPoissonLaw (hN n) (hY_indep n) (hY_law n) (hNY n)) hZ

/-- **Corollary 3.3 (`\label{convergence}`) from independent Rademacher signs and truncated
exponential jumps**: on any sequence of probability spaces supporting i.i.d. Rademacher signs `ε`,
i.i.d. jumps `Y ~ truncExpJumpMeasure`, and an independent Poisson count `N` of rate
`t a E_1(√b γ_n)`, the random sums $\sum_{j < N} \varepsilon_j Y_j$ converge in distribution to
`vgLaw a b (t / 2)` as `γ n → 0⁺`. -/
theorem tendstoInDistribution_sum_range_mul_vgLaw {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n : ℕ, 0 < γ n) (hγ : Tendsto γ atTop (𝓝[>] (0 : ℝ)))
    {Ωₙ : ℕ → Type*} [∀ n, MeasurableSpace (Ωₙ n)]
    {Pₙ : (n : ℕ) → Measure (Ωₙ n)} [∀ n, IsProbabilityMeasure (Pₙ n)]
    {N : (n : ℕ) → Ωₙ n → ℕ} {ε Y : (n : ℕ) → ℕ → Ωₙ n → ℝ}
    (hN : ∀ n : ℕ, HasLaw (N n) (ProbabilityTheory.poissonMeasure
      (t * a * Real.expIntegralE1 (Real.sqrt b * γ n)).toNNReal) (Pₙ n))
    (hε_indep : ∀ n : ℕ, ProbabilityTheory.iIndepFun (ε n) (Pₙ n))
    (hε_law : ∀ n j : ℕ, HasLaw (ε n j) TauCeti.Probability.rademacherMeasure (Pₙ n))
    (hY_indep : ∀ n : ℕ, ProbabilityTheory.iIndepFun (Y n) (Pₙ n))
    (hY_law : ∀ n j : ℕ, HasLaw (Y n j) (truncExpJumpMeasure b (γ n)) (Pₙ n))
    (hεY : ∀ n : ℕ,
      ProbabilityTheory.IndepFun (fun ω j ↦ ε n j ω) (fun ω j ↦ Y n j ω) (Pₙ n))
    (hN_indep : ∀ n : ℕ,
      ProbabilityTheory.IndepFun (N n) (fun ω j ↦ (ε n j ω, Y n j ω)) (Pₙ n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (vgLaw a b (t / 2)) P') :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ ∑ j ∈ Finset.range (N n ω), ε n j ω * Y n j ω) atTop Z Pₙ P' :=
  tendstoInDistribution_of_hasLaw_vgCompoundPoissonLaw ha hb ht hγ
    (fun n ↦ hasLaw_sum_range_mul_eq_vgCompoundPoissonLaw hb (hγ_pos n) (hN n)
      (hε_indep n) (hε_law n) (hY_indep n) (hY_law n) (hεY n) (hN_indep n))
    hZ

/-- Concrete joint non-vacuity witness for Section 3.3 (`(a = 2, b = 1, t = 2, γ_n = 1/(n+1))`):
verifying `IsProbabilityMeasure` for `truncExpJumpMeasure`, `symmTruncExpJumpMeasure`, and
`vgCompoundPoissonLaw`, the Lévy process property of `vgCompoundPoissonSum`, and
`TendstoInDistribution` to `vgLaw 2 1 1`. -/
theorem witness_compoundPoissonLimit :
    let γ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let hγ : ∀ n : ℕ, 0 < γ n := fun n ↦ Nat.one_div_pos_of_nat (n := n)
    (∀ n : ℕ, IsProbabilityMeasure (truncExpJumpMeasure 1 (γ n))) ∧
    (∀ n : ℕ, IsProbabilityMeasure (symmTruncExpJumpMeasure 1 (γ n))) ∧
    (∀ n : ℕ, IsProbabilityMeasure (vgCompoundPoissonLaw 2 1 2 (γ n))) ∧
    (∀ n : ℕ,
      let _ : IsProbabilityMeasure (symmTruncExpJumpMeasure 1 (γ n)) :=
        isProbabilityMeasure_symmTruncExpJumpMeasure zero_lt_one (hγ n)
      ProbabilityTheory.IsLevyProcess
        (ProbabilityTheory.unitExpSeqLaw.prod
          (Measure.infinitePi fun _ : ℕ ↦ symmTruncExpJumpMeasure 1 (γ n)))
        (fun s ω ↦ vgCompoundPoissonSum 2 1 s (γ n) ω)) ∧
    (let _ : IsProbabilityMeasure (vgLaw 2 1 (2 / 2)) :=
      isProbabilityMeasure_vgLaw zero_lt_two zero_lt_one (half_pos zero_lt_two)
    TendstoInDistributionVGCompoundPoisson 2 1 2 zero_lt_one
      (γ := γ) hγ (vgLaw 2 1 (2 / 2)) id) := by
  intro γ hγ_pos
  have hγ_tend : Tendsto γ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hγ_pos⟩
  have hvg_prob : IsProbabilityMeasure (vgLaw 2 1 (2 / 2)) :=
    isProbabilityMeasure_vgLaw zero_lt_two zero_lt_one (half_pos zero_lt_two)
  have hZ : HasLaw (id : ℝ → ℝ) (vgLaw 2 1 (2 / 2)) (vgLaw 2 1 (2 / 2)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  refine ⟨fun n ↦ isProbabilityMeasure_truncExpJumpMeasure zero_lt_one (hγ_pos n),
    fun n ↦ isProbabilityMeasure_symmTruncExpJumpMeasure zero_lt_one (hγ_pos n),
    fun n ↦ isProbabilityMeasure_vgCompoundPoissonLaw zero_lt_one (hγ_pos n) 2 2,
    fun n ↦ isLevyProcess_vgCompoundPoissonSum (by norm_num) zero_lt_one (hγ_pos n), ?_⟩
  exact tendstoInDistribution_vgCompoundPoissonSum_vgLaw zero_lt_two zero_lt_one zero_lt_two
    hγ_pos hγ_tend hZ

end ConvergenceLimit

end Papers.arxiv_2210_09816
