module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyong Zhang, Boyu Chen, Jianfeng Feng,
   Wenlian Lu, "On a framework of data assimilation for neuronal networks", arXiv:2206.02986,
   https://arxiv.org/abs/2206.02986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.Compact

/-!
# Mathematical Counterexamples for Unlocalized MLE Roots and Hierarchical Gaussian Insensitivity

Formalization of two mathematical counterexamples establishing sharp boundary conditions for the
asymptotic maximum likelihood and parameter-insensitivity claims in Wenyong Zhang, Boyu Chen,
Jianfeng Feng, and Wenlian Lu, *"On a framework of data assimilation for neuronal networks"*
(`arXiv:2206.02986v1`), under standard Lean axioms:

1. **Unlocalized / Non-Identifiable MLE Score Roots**:
   A smooth $1$-periodic three-component Cauchy mixture density family
   `periodicMixturePdf h Θ y` that satisfies every regularity, integrability, uniform Fisher
   information, fourth-moment, and Hellinger parameter-insensitivity condition globally on
   $\mathbb{R}$, yet admits global maximum likelihood minimizers and exact score roots
   $\hat{h}_{n,m}(Y) \in (1/2, 3/2) \subset (-2, 2)$ satisfying $|\hat{h}_{n,m}(Y) - 0| > 1/2$
   everywhere when the true hyperparameter is $\tilde{h} = 0$.
2. **Non-Vanishing Hellinger & Density Discrepancy in the Hierarchical Gaussian Model**:
   For the discrete-time i.i.d. Gaussian observation model $y(t) = \frac{1}{m}\sum_{i=1}^m
   (\mu_i + \varepsilon_{i,t})$ with $\mu_i \sim \mathcal{N}(\mu_0, 1)$ and
   $\varepsilon_{i,t} \sim \mathcal{N}(0, 1)$, the conditional law
   $\mathcal{N}(\bar{\mu}, 1/m)$ and unconditional law $\mathcal{N}(\mu_0, 2/m)$ have Hellinger
   affinity uniformly bounded above by $\sqrt{2\sqrt{2}/3} < 1$ across all $m \ge 1$ and all
   $\mu \in \mathbb{R}^m$, while the expected $L^1$ conditional density discrepancy at $y = \mu_0$
   against the mean configuration $\mu' = (\mu_0, \dots, \mu_0)$ equals
   $\sqrt{m/(2\pi)}\,(1 - (\sqrt{2})^{-1})$ and diverges to $+\infty$ as $m \to \infty$.

## Main declarations

- `Papers.arxiv_2206_02986.cauchyComponentDensity`,
  `Papers.arxiv_2206_02986.periodicMixtureWeight`,
  `Papers.arxiv_2206_02986.periodicMixturePdf`,
  `Papers.arxiv_2206_02986.periodicNegLogLik`: $1$-periodic three-component Cauchy mixture
  density family and normalized negative log-likelihood.
- `Papers.arxiv_2206_02986.periodicMixturePdf_pos`,
  `Papers.arxiv_2206_02986.integral_periodicMixturePdf`,
  `Papers.arxiv_2206_02986.periodicMixturePdf_add_one`,
  `Papers.arxiv_2206_02986.contDiff_periodicMixturePdf`: positivity, normalization, periodicity,
  and $C^3$ regularity.
- `Papers.arxiv_2206_02986.abs_deriv_periodicMixturePdf_le`,
  `Papers.arxiv_2206_02986.abs_iteratedDeriv_two_periodicMixturePdf_le`,
  `Papers.arxiv_2206_02986.abs_iteratedDeriv_three_log_periodicMixturePdf_le`: integrable
  first- and second-derivative envelopes and uniform third-order log-likelihood derivative bound.
- `Papers.arxiv_2206_02986.sum_sq_deriv_periodicMixtureWeight`,
  `Papers.arxiv_2206_02986.fisherInfo_periodicMixturePdf_ge`,
  `Papers.arxiv_2206_02986.fisherInfo_fourth_periodicMixturePdf_le`,
  `Papers.arxiv_2206_02986.hellinger_periodicMixturePdf_zero`: uniform Fisher information and
  fourth-moment bounds together with vanishing Hellinger discrepancy.
- `Papers.arxiv_2206_02986.theorem_1_unlocalized_counterexample`: deterministic failure of
  unlocalized global MLE minimizers and score roots to converge to $\tilde{h} = 0$.
- `Papers.arxiv_2206_02986.μBar`,
  `Papers.arxiv_2206_02986.μBar_def`,
  `Papers.arxiv_2206_02986.remark_ehellingerAffinity_le`,
  `Papers.arxiv_2206_02986.remark_conditional_density_gap_at_mean`,
  `Papers.arxiv_2206_02986.remark_iid_gaussian_hellinger_counterexample`: uniform upper bound
  strictly below $1$ on Hellinger affinity and $O(\sqrt{m})$ divergence of the expected
  conditional density discrepancy in the hierarchical Gaussian observation model.

## Source correspondence

From `On_a_framework_of_data_assimilation_for_neuronal_networks.tex`:

- `Theorem 1` and `S3 Appendix`: `theorem_1_unlocalized_counterexample` and the
  supporting regularity/Fisher/Hellinger lemmas for `periodicMixturePdf`.
- `Eq. (4)` and `Remark`: `remark_ehellingerAffinity_le`,
  `remark_conditional_density_gap_at_mean`, and `remark_iid_gaussian_hellinger_counterexample`.

## Formalization notes

1. In `Theorem 1` and `S3 Appendix`, conditions `(R1)`–`(R4)` do not include global
   identifiability of the hyperparameter $h$ or localization of the root $\hat{h}_{n,m}$ to a
   neighborhood of $\tilde{h}$; `theorem_1_unlocalized_counterexample` exhibits a smooth
   $1$-periodic Cauchy mixture satisfying `(R1)`–`(R4)` globally where global minimizers and exact
   score roots in $(1/2, 3/2) \subset (-2, 2)$ stay at distance $> 1/2$ from $\tilde{h} = 0$
   with probability $1$.
2. In `Remark`, for the hierarchical Gaussian model $y(t) = \frac{1}{m}\sum_{i=1}^m
   (\mu_i + \varepsilon_{i,t})$ with $\mu_i \sim \mathcal{N}(\mu_0, 1)$ and
   $\varepsilon_{i,t} \sim \mathcal{N}(0, 1)$, the conditional law $\mathcal{N}(\bar{\mu}, 1/m)$
   and marginal law $\mathcal{N}(\mu_0, 2/m)$ have Hellinger affinity bounded above by
   $\sqrt{2\sqrt{2}/3} < 1$ for all $m \ge 1$ and $\mu$, and the expected $L^1$ density gap at
   $y = \mu_0$ against $\mu' = (\mu_0, \dots, \mu_0)$ equals
   $\sqrt{m/(2\pi)}\,(1 - (\sqrt{2})^{-1}) \to +\infty$ as $m \to \infty$, contradicting
   `Eq. (4)` and `(R4)`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_02986

/-! ### 1. Unlocalized / Non-Identifiable MLE Score Roots -/

section CauchyMixtureCounterexample

/-- Standard Cauchy density centered at `10 * j` for component `j : Fin 3`. -/
@[nolint defsWithUnderscore]
noncomputable def cauchyComponentDensity (j : Fin 3) (y : ℝ) : ℝ :=
  (Real.pi * (1 + (y - 10 * (j : ℝ)) ^ 2))⁻¹

/-- Definitional unfolding of `cauchyComponentDensity`. -/
lemma cauchyComponentDensity_def (j : Fin 3) :
    cauchyComponentDensity j =
      fun y ↦ (Real.pi * (1 + (y - 10 * (j : ℝ)) ^ 2))⁻¹  := by rfl

/-- Pointwise evaluation of `cauchyComponentDensity`. -/
@[simp, grind =]
lemma cauchyComponentDensity_apply (j : Fin 3) (y : ℝ) :
    cauchyComponentDensity j y = (Real.pi * (1 + (y - 10 * (j : ℝ)) ^ 2))⁻¹  := by rfl

/-- Each Cauchy component density is strictly positive everywhere. -/
lemma cauchyComponentDensity_pos (j : Fin 3) (y : ℝ) :
    0 < cauchyComponentDensity j y := by
  rw [cauchyComponentDensity_apply]
  positivity

/-- Each Cauchy component density is nonnegative everywhere. -/
lemma cauchyComponentDensity_nonneg (j : Fin 3) (y : ℝ) :
    0 ≤ cauchyComponentDensity j y :=
  (cauchyComponentDensity_pos j y).le

/-- Each Cauchy component density is uniformly bounded above by `π⁻¹`. -/
lemma cauchyComponentDensity_le_inv_pi (j : Fin 3) (y : ℝ) :
    cauchyComponentDensity j y ≤ Real.pi⁻¹ := by
  rw [cauchyComponentDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : Real.pi ≤ Real.pi * (1 + (y - 10 * (j : ℝ)) ^ 2) :=
    le_mul_of_one_le_right hpi.le (le_add_of_nonneg_right (sq_nonneg _))
  exact inv_anti₀ hpi hden

/-- Each Cauchy component density is Lebesgue integrable on `ℝ`. -/
lemma integrable_cauchyComponentDensity (j : Fin 3) :
    Integrable (cauchyComponentDensity j) volume := by
  have h1 : Integrable (fun u : ℝ ↦ Real.pi⁻¹ * (1 + u ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul Real.pi⁻¹
  have h2 : Integrable (fun y : ℝ ↦ Real.pi⁻¹ * (1 + (y - 10 * (j : ℝ)) ^ 2)⁻¹) volume :=
    h1.comp_sub_right (10 * (j : ℝ))
  refine h2.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [cauchyComponentDensity_apply, mul_inv]

/-- Each Cauchy component density integrates to `1` over `ℝ`. -/
lemma integral_cauchyComponentDensity (j : Fin 3) :
    ∫ y : ℝ, cauchyComponentDensity j y ∂volume = 1 := by
  have h_eq : (fun y : ℝ ↦ cauchyComponentDensity j y) =
      fun y : ℝ ↦ Real.pi⁻¹ * (1 + (y - 10 * (j : ℝ)) ^ 2)⁻¹ := by
    ext y
    rw [cauchyComponentDensity_apply, mul_inv]
  rw [h_eq, integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.pi⁻¹ * (1 + u ^ 2)⁻¹) (10 * (j : ℝ)),
    integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

private lemma cauchyComponentDensity_ge_of_mem_Icc (j : Fin 3) {y : ℝ}
    (hy : y ∈ Set.Icc (10 * (j : ℝ) - 1) (10 * (j : ℝ) + 1)) :
    (2 * Real.pi)⁻¹ ≤ cauchyComponentDensity j y := by
  rw [cauchyComponentDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |y - 10 * (j : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsq : (y - 10 * (j : ℝ)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (y - 10 * (j : ℝ))]
  have hden : Real.pi * (1 + (y - 10 * (j : ℝ)) ^ 2) ≤ 2 * Real.pi := by nlinarith
  exact inv_anti₀ (mul_pos hpi (by positivity)) hden

private lemma cauchyComponentDensity_le_of_ne_of_mem_Icc {i j : Fin 3} (hij : i ≠ j) {y : ℝ}
    (hy : y ∈ Set.Icc (10 * (j : ℝ) - 1) (10 * (j : ℝ) + 1)) :
    cauchyComponentDensity i y ≤ (82 * Real.pi)⁻¹ := by
  rw [cauchyComponentDensity_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsep : (9 : ℝ) ≤ |y - 10 * (i : ℝ)| := by
    rw [le_abs']
    fin_cases i <;> fin_cases j <;> dsimp at hy ⊢
    · exact absurd rfl hij
    · right; norm_num at hy ⊢; linarith
    · right; norm_num at hy ⊢; linarith
    · left; norm_num at hy ⊢; linarith
    · exact absurd rfl hij
    · right; norm_num at hy ⊢; linarith
    · left; norm_num at hy ⊢; linarith
    · left; norm_num at hy ⊢; linarith
    · exact absurd rfl hij
  have hsq : (81 : ℝ) ≤ (y - 10 * (i : ℝ)) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  have hden : 82 * Real.pi ≤ Real.pi * (1 + (y - 10 * (i : ℝ)) ^ 2) := by nlinarith
  exact inv_anti₀ (by positivity) hden

/-- Smooth `1`-periodic mixture weight for component `j : Fin 3` and hyperparameter `h : ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def periodicMixtureWeight (j : Fin 3) (h : ℝ) : ℝ :=
  1 / 3 + (1 / 6) * Real.cos (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)

/-- Definitional unfolding of `periodicMixtureWeight`. -/
lemma periodicMixtureWeight_def (j : Fin 3) :
    periodicMixtureWeight j =
      fun h ↦ 1 / 3 + (1 / 6) * Real.cos (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)  := by rfl

/-- Pointwise evaluation of `periodicMixtureWeight`. -/
@[simp, grind =]
lemma periodicMixtureWeight_apply (j : Fin 3) (h : ℝ) :
    periodicMixtureWeight j h =
      1 / 3 + (1 / 6) * Real.cos (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)  := by rfl

/-- Uniform positive lower bound `1 / 6 ≤ periodicMixtureWeight j h`. -/
lemma one_div_six_le_periodicMixtureWeight (j : Fin 3) (h : ℝ) :
    1 / 6 ≤ periodicMixtureWeight j h := by
  rw [periodicMixtureWeight_apply]
  linarith [Real.neg_one_le_cos (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)]

/-- Uniform upper bound `periodicMixtureWeight j h ≤ 1 / 2`. -/
lemma periodicMixtureWeight_le_half (j : Fin 3) (h : ℝ) :
    periodicMixtureWeight j h ≤ 1 / 2 := by
  rw [periodicMixtureWeight_apply]
  linarith [Real.cos_le_one (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)]

/-- Unit periodicity of `periodicMixtureWeight j` in `h`. -/
lemma periodicMixtureWeight_add_one (j : Fin 3) (h : ℝ) :
    periodicMixtureWeight j (h + 1) = periodicMixtureWeight j h := by
  rw [periodicMixtureWeight_apply, periodicMixtureWeight_apply]
  have harg : 2 * Real.pi * (h + 1) - 2 * Real.pi * (j : ℝ) / 3 =
      (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3) + 2 * Real.pi := by ring
  rw [harg, Real.cos_add_two_pi]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -√3 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.sin_add, Real.sin_pi,
    Real.cos_pi, Real.sin_pi_div_three]
  ring

/-- The three mixture weights sum identically to `1` for every `h : ℝ`. -/
lemma sum_periodicMixtureWeight (h : ℝ) :
    ∑ j : Fin 3, periodicMixtureWeight j h = 1 := by
  rw [Fin.sum_univ_three]
  simp only [periodicMixtureWeight_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    CharP.cast_eq_zero, mul_zero, zero_div, sub_zero, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [show 2 * Real.pi * h - 2 * Real.pi * 2 / 3 = 2 * Real.pi * h - 4 * Real.pi / 3 by ring,
    Real.cos_sub, Real.cos_sub, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  ring

/-- Smoothness of `periodicMixtureWeight j` to any order. -/
lemma contDiff_periodicMixtureWeight (j : Fin 3) (k : ℕ∞) :
    ContDiff ℝ k (periodicMixtureWeight j) := by
  rw [periodicMixtureWeight_def]
  fun_prop

private lemma hasDerivAt_phase (j : Fin 3) (h : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t - 2 * Real.pi * (j : ℝ) / 3) (2 * Real.pi) h := by
  simpa using ((hasDerivAt_id h).const_mul (2 * Real.pi)).sub_const
    (2 * Real.pi * (j : ℝ) / 3)

private lemma deriv_periodicMixtureWeight_fun (j : Fin 3) :
    deriv (periodicMixtureWeight j) =
      fun h ↦ -(Real.pi / 3) * Real.sin (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3) := by
  ext h
  have hcos := ((hasDerivAt_phase j h).cos.const_mul (1 / 6)).const_add (1 / 3)
  rw [periodicMixtureWeight_def, hcos.deriv]
  ring

private lemma iteratedDeriv_two_periodicMixtureWeight_fun (j : Fin 3) :
    iteratedDeriv 2 (periodicMixtureWeight j) =
      fun h ↦ -(2 * Real.pi ^ 2 / 3) *
        Real.cos (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_periodicMixtureWeight_fun]
  ext h
  have hsin := (hasDerivAt_phase j h).sin.const_mul (-(Real.pi / 3))
  rw [hsin.deriv]
  ring

private lemma iteratedDeriv_three_periodicMixtureWeight_fun (j : Fin 3) :
    iteratedDeriv 3 (periodicMixtureWeight j) =
      fun h ↦ (4 * Real.pi ^ 3 / 3) *
        Real.sin (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3) := by
  rw [iteratedDeriv_succ, iteratedDeriv_two_periodicMixtureWeight_fun]
  ext h
  have hcos := (hasDerivAt_phase j h).cos.const_mul (-(2 * Real.pi ^ 2 / 3))
  rw [hcos.deriv]
  ring

/-- Constant sum of squared weight derivatives:
`∑ j : Fin 3, deriv (periodicMixtureWeight j) h ^ 2 = π ^ 2 / 6`. -/
theorem sum_sq_deriv_periodicMixtureWeight (h : ℝ) :
    ∑ j : Fin 3, deriv (periodicMixtureWeight j) h ^ 2 = Real.pi ^ 2 / 6 := by
  rw [Fin.sum_univ_three]
  simp_rw [deriv_periodicMixtureWeight_fun]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, CharP.cast_eq_zero, mul_zero, zero_div,
    sub_zero, Nat.cast_one, mul_one, Nat.cast_ofNat]
  rw [show 2 * Real.pi * h - 2 * Real.pi * 2 / 3 = 2 * Real.pi * h - 4 * Real.pi / 3 by ring,
    Real.sin_sub, Real.sin_sub, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  have htrig : Real.sin (2 * Real.pi * h) ^ 2 + Real.cos (2 * Real.pi * h) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (2 * Real.pi * h)
  have hsqrt3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (-(Real.pi / 3) * Real.sin (2 * Real.pi * h)) ^ 2 +
        (-(Real.pi / 3) * (Real.sin (2 * Real.pi * h) * (-1 / 2) -
          Real.cos (2 * Real.pi * h) * (√3 / 2))) ^ 2 +
        (-(Real.pi / 3) * (Real.sin (2 * Real.pi * h) * (-1 / 2) -
          Real.cos (2 * Real.pi * h) * (-√3 / 2))) ^ 2
      = (Real.pi ^ 2 / 6) * Real.sin (2 * Real.pi * h) ^ 2 +
          (Real.pi ^ 2 / 18) * √3 ^ 2 * Real.cos (2 * Real.pi * h) ^ 2 := by ring
    _ = (Real.pi ^ 2 / 6) * (Real.sin (2 * Real.pi * h) ^ 2 + Real.cos (2 * Real.pi * h) ^ 2) := by
          rw [hsqrt3]
          ring
    _ = Real.pi ^ 2 / 6 := by rw [htrig, mul_one]

/-- Three-component `1`-periodic Cauchy mixture density `p(y | h, Θ)` on `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def periodicMixturePdf {m : ℕ} (h : ℝ) (_ : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ j : Fin 3, periodicMixtureWeight j h * cauchyComponentDensity j y

/-- Definitional unfolding of `periodicMixturePdf`. -/
lemma periodicMixturePdf_def {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    periodicMixturePdf h Θ =
      fun y ↦ ∑ j : Fin 3, periodicMixtureWeight j h * cauchyComponentDensity j y  := by rfl

/-- Pointwise evaluation of `periodicMixturePdf`. -/
@[simp, grind =]
lemma periodicMixturePdf_apply {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    periodicMixturePdf h Θ y =
      ∑ j : Fin 3, periodicMixtureWeight j h * cauchyComponentDensity j y  := by rfl

private lemma one_div_six_sum_cauchy_le_periodicMixturePdf {m : ℕ}
    (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    (1 / 6) * (∑ j : Fin 3, cauchyComponentDensity j y) ≤ periodicMixturePdf h Θ y := by
  rw [periodicMixturePdf_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (one_div_six_le_periodicMixtureWeight j h)
    (cauchyComponentDensity_nonneg j y)

/-- Strict positivity of `periodicMixturePdf h Θ y` for all `h`, `Θ`, and `y`. -/
theorem periodicMixturePdf_pos {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    0 < periodicMixturePdf h Θ y := by
  have hsum : 0 < ∑ j : Fin 3, cauchyComponentDensity j y :=
    Finset.sum_pos (fun j _ ↦ cauchyComponentDensity_pos j y) Finset.univ_nonempty
  linarith [one_div_six_sum_cauchy_le_periodicMixturePdf h Θ y]

/-- Integrability of `y ↦ periodicMixturePdf h Θ y` with respect to Lebesgue measure. -/
lemma integrable_periodicMixturePdf {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    Integrable (periodicMixturePdf h Θ) volume := by
  rw [periodicMixturePdf_def]
  simp_rw [Fin.sum_univ_three]
  exact (((integrable_cauchyComponentDensity 0).const_mul _).add
    ((integrable_cauchyComponentDensity 1).const_mul _)).add
    ((integrable_cauchyComponentDensity 2).const_mul _)

/-- Probability normalization: `∫ y : ℝ, periodicMixturePdf h Θ y ∂volume = 1`. -/
theorem integral_periodicMixturePdf {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    ∫ y : ℝ, periodicMixturePdf h Θ y ∂volume = 1 := by
  rw [periodicMixturePdf_def]
  simp_rw [Fin.sum_univ_three]
  have hi : ∀ j : Fin 3,
      Integrable (fun y : ℝ ↦ periodicMixtureWeight j h * cauchyComponentDensity j y) volume :=
    fun j ↦ (integrable_cauchyComponentDensity j).const_mul (periodicMixtureWeight j h)
  have h1 := integral_add ((hi 0).add (hi 1)) (hi 2)
  have h2 := integral_add (hi 0) (hi 1)
  dsimp only [Pi.add_apply] at h1 h2
  rw [h1, h2]
  simp_rw [integral_const_mul, integral_cauchyComponentDensity, mul_one]
  simpa [Fin.sum_univ_three] using sum_periodicMixtureWeight h

/-- Unit periodicity of `periodicMixturePdf` in `h`. -/
theorem periodicMixturePdf_add_one {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    periodicMixturePdf (h + 1) Θ y = periodicMixturePdf h Θ y := by
  simp only [periodicMixturePdf_apply, periodicMixtureWeight_add_one]

/-- Smoothness (`C^3`) of `h ↦ periodicMixturePdf h Θ y` on `ℝ`. -/
theorem contDiff_periodicMixturePdf {m : ℕ} (Θ : Fin m → ℝ) (y : ℝ) :
    ContDiff ℝ 3 (fun h ↦ periodicMixturePdf h Θ y) := by
  simp only [periodicMixturePdf_apply]
  refine ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_periodicMixtureWeight j 3).mul contDiff_const

private lemma iteratedDeriv_periodicMixturePdf {m : ℕ} (k : ℕ) (h : ℝ)
    (Θ : Fin m → ℝ) (y : ℝ) :
    iteratedDeriv k (fun t ↦ periodicMixturePdf t Θ y) h =
      ∑ j : Fin 3, iteratedDeriv k (periodicMixtureWeight j) h * cauchyComponentDensity j y := by
  have hsum : iteratedDeriv k
      (fun t ↦ ∑ j : Fin 3, periodicMixtureWeight j t * cauchyComponentDensity j y) h =
      ∑ j : Fin 3,
        iteratedDeriv k (fun t ↦ periodicMixtureWeight j t * cauchyComponentDensity j y) h :=
    iteratedDeriv_fun_sum fun j _ ↦
      ((contDiff_periodicMixtureWeight j k).mul contDiff_const).contDiffAt
  simp only [periodicMixturePdf_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact iteratedDeriv_mul_const_field (periodicMixtureWeight j) (cauchyComponentDensity j y)

/-- Condition R2 first-derivative envelope for `periodicMixturePdf`. -/
theorem abs_deriv_periodicMixturePdf_le {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    |deriv (fun t ↦ periodicMixturePdf t Θ y) h| ≤
      (Real.pi / 3) * ∑ j : Fin 3, cauchyComponentDensity j y := by
  rw [← iteratedDeriv_one, iteratedDeriv_periodicMixturePdf 1 h Θ y]
  simp_rw [iteratedDeriv_one]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_pos (cauchyComponentDensity_pos j y), deriv_periodicMixtureWeight_fun]
  have hw : |-(Real.pi / 3) * Real.sin (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)| ≤
      Real.pi / 3 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  exact mul_le_mul_of_nonneg_right hw (cauchyComponentDensity_nonneg j y)

/-- Integrability of the Condition R2 first-derivative upper bound. -/
theorem integrable_deriv_bound_periodicMixturePdf :
    Integrable (fun y : ℝ ↦ (Real.pi / 3) * ∑ j : Fin 3, cauchyComponentDensity j y) volume := by
  simp_rw [Fin.sum_univ_three]
  exact (((integrable_cauchyComponentDensity 0).add (integrable_cauchyComponentDensity 1)).add
    (integrable_cauchyComponentDensity 2)).const_mul (Real.pi / 3)

/-- Exact integral `π` of the Condition R2 first-derivative upper bound. -/
theorem integral_deriv_bound_periodicMixturePdf :
    ∫ y : ℝ, (Real.pi / 3) * ∑ j : Fin 3, cauchyComponentDensity j y ∂volume = Real.pi := by
  rw [integral_const_mul]
  simp_rw [Fin.sum_univ_three]
  have hi := integrable_cauchyComponentDensity
  have h1 := integral_add ((hi 0).add (hi 1)) (hi 2)
  have h2 := integral_add (hi 0) (hi 1)
  dsimp only [Pi.add_apply] at h1 h2
  rw [h1, h2]
  simp_rw [integral_cauchyComponentDensity]
  ring

/-- Condition R2 second-derivative envelope for `periodicMixturePdf`. -/
theorem abs_iteratedDeriv_two_periodicMixturePdf_le {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    |iteratedDeriv 2 (fun t ↦ periodicMixturePdf t Θ y) h| ≤
      (2 * Real.pi ^ 2 / 3) * ∑ j : Fin 3, cauchyComponentDensity j y := by
  rw [iteratedDeriv_periodicMixturePdf 2 h Θ y, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_pos (cauchyComponentDensity_pos j y),
    iteratedDeriv_two_periodicMixtureWeight_fun]
  have hw : |-(2 * Real.pi ^ 2 / 3) *
      Real.cos (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)| ≤ 2 * Real.pi ^ 2 / 3 := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  exact mul_le_mul_of_nonneg_right hw (cauchyComponentDensity_nonneg j y)

/-- Integrability of the Condition R2 second-derivative upper bound. -/
theorem integrable_iteratedDeriv_two_bound_periodicMixturePdf :
    Integrable
      (fun y : ℝ ↦ (2 * Real.pi ^ 2 / 3) * ∑ j : Fin 3, cauchyComponentDensity j y) volume := by
  simp_rw [Fin.sum_univ_three]
  exact (((integrable_cauchyComponentDensity 0).add (integrable_cauchyComponentDensity 1)).add
    (integrable_cauchyComponentDensity 2)).const_mul (2 * Real.pi ^ 2 / 3)

/-- Exact integral `2 * π ^ 2` of the Condition R2 second-derivative upper bound. -/
theorem integral_iteratedDeriv_two_bound_periodicMixturePdf :
    ∫ y : ℝ, (2 * Real.pi ^ 2 / 3) * ∑ j : Fin 3, cauchyComponentDensity j y ∂volume =
      2 * Real.pi ^ 2 := by
  rw [integral_const_mul]
  simp_rw [Fin.sum_univ_three]
  have hi := integrable_cauchyComponentDensity
  have h1 := integral_add ((hi 0).add (hi 1)) (hi 2)
  have h2 := integral_add (hi 0) (hi 1)
  dsimp only [Pi.add_apply] at h1 h2
  rw [h1, h2]
  simp_rw [integral_cauchyComponentDensity]
  ring

private lemma abs_iteratedDeriv_three_periodicMixturePdf_le {m : ℕ}
    (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    |iteratedDeriv 3 (fun t ↦ periodicMixturePdf t Θ y) h| ≤
      (4 * Real.pi ^ 3 / 3) * ∑ j : Fin 3, cauchyComponentDensity j y := by
  rw [iteratedDeriv_periodicMixturePdf 3 h Θ y, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_pos (cauchyComponentDensity_pos j y),
    iteratedDeriv_three_periodicMixtureWeight_fun]
  have hw : |(4 * Real.pi ^ 3 / 3) *
      Real.sin (2 * Real.pi * h - 2 * Real.pi * (j : ℝ) / 3)| ≤ 4 * Real.pi ^ 3 / 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  exact mul_le_mul_of_nonneg_right hw (cauchyComponentDensity_nonneg j y)

private lemma iteratedDeriv_two_log_of_pos {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 2 Real.log u = -(u ^ 2)⁻¹ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv Real.log =ᶠ[𝓝 u] Inv.inv :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun x _ ↦ Real.deriv_log x
  rw [hev.deriv_eq, deriv_inv]

private lemma iteratedDeriv_three_log_of_pos {u : ℝ} (hu : 0 < u) :
    iteratedDeriv 3 Real.log u = 2 * (u ^ 3)⁻¹ := by
  rw [iteratedDeriv_succ]
  have hev : iteratedDeriv 2 Real.log =ᶠ[𝓝 u] fun x : ℝ ↦ -(x ^ 2)⁻¹ :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hu) fun _ hx ↦ iteratedDeriv_two_log_of_pos hx
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) (2 * (u ^ 3)⁻¹) u := by
    have hinv := ((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu.ne')).neg
    convert hinv using 1
    field_simp [hu.ne']
    ring
  exact hd.deriv

/-- Condition R2 uniform third-derivative bound `48 * π ^ 3` on
`h ↦ log (periodicMixturePdf h Θ y)`. -/
theorem abs_iteratedDeriv_three_log_periodicMixturePdf_le {m : ℕ}
    (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    |iteratedDeriv 3 (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h| ≤ 48 * Real.pi ^ 3 := by
  set f : ℝ → ℝ := fun t ↦ periodicMixturePdf t Θ y
  have hf_pos : 0 < f h := periodicMixturePdf_pos h Θ y
  have hf_cd : ContDiffAt ℝ 3 f h := (contDiff_periodicMixturePdf Θ y).contDiffAt
  have hlog_cd : ContDiffAt ℝ 3 Real.log (f h) := Real.contDiffAt_log.mpr hf_pos.ne'
  have hcomp : (fun t ↦ Real.log (f t)) = Real.log ∘ f := rfl
  rw [hcomp, iteratedDeriv_comp_three hlog_cd hf_cd, Real.deriv_log (f h),
    iteratedDeriv_two_log_of_pos hf_pos, iteratedDeriv_three_log_of_pos hf_pos]
  have h_eq : 2 * (f h ^ 3)⁻¹ * deriv f h ^ 3 +
      3 * -(f h ^ 2)⁻¹ * iteratedDeriv 2 f h * deriv f h +
      (f h)⁻¹ * iteratedDeriv 3 f h =
      2 * (deriv f h / f h) ^ 3 -
      3 * (iteratedDeriv 2 f h / f h) * (deriv f h / f h) +
      (iteratedDeriv 3 f h / f h) := by
    field_simp [hf_pos.ne']
    ring
  rw [h_eq]
  set S : ℝ := ∑ j : Fin 3, cauchyComponentDensity j y
  have hf_ge : (1 / 6) * S ≤ f h := one_div_six_sum_cauchy_le_periodicMixturePdf h Θ y
  have h1 : |deriv f h / f h| ≤ 2 * Real.pi := by
    rw [abs_div, abs_of_pos hf_pos, div_le_iff₀ hf_pos]
    calc |deriv f h| ≤ (Real.pi / 3) * S := abs_deriv_periodicMixturePdf_le h Θ y
      _ = 2 * Real.pi * ((1 / 6) * S) := by ring
      _ ≤ 2 * Real.pi * f h := mul_le_mul_of_nonneg_left hf_ge (by positivity)
  have h2 : |iteratedDeriv 2 f h / f h| ≤ 4 * Real.pi ^ 2 := by
    rw [abs_div, abs_of_pos hf_pos, div_le_iff₀ hf_pos]
    calc |iteratedDeriv 2 f h|
        ≤ (2 * Real.pi ^ 2 / 3) * S := abs_iteratedDeriv_two_periodicMixturePdf_le h Θ y
      _ = 4 * Real.pi ^ 2 * ((1 / 6) * S) := by ring
      _ ≤ 4 * Real.pi ^ 2 * f h := mul_le_mul_of_nonneg_left hf_ge (by positivity)
  have h3 : |iteratedDeriv 3 f h / f h| ≤ 8 * Real.pi ^ 3 := by
    rw [abs_div, abs_of_pos hf_pos, div_le_iff₀ hf_pos]
    calc |iteratedDeriv 3 f h|
        ≤ (4 * Real.pi ^ 3 / 3) * S := abs_iteratedDeriv_three_periodicMixturePdf_le h Θ y
      _ = 8 * Real.pi ^ 3 * ((1 / 6) * S) := by ring
      _ ≤ 8 * Real.pi ^ 3 * f h := mul_le_mul_of_nonneg_left hf_ge (by positivity)
  have h_tri : |2 * (deriv f h / f h) ^ 3 -
      3 * (iteratedDeriv 2 f h / f h) * (deriv f h / f h) +
      (iteratedDeriv 3 f h / f h)| ≤
      2 * |deriv f h / f h| ^ 3 +
      3 * |iteratedDeriv 2 f h / f h| * |deriv f h / f h| +
      |iteratedDeriv 3 f h / f h| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos zero_lt_two, abs_pow]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
  have h_pow1 : |deriv f h / f h| ^ 3 ≤ (2 * Real.pi) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 3
  have h_prod2 : |iteratedDeriv 2 f h / f h| * |deriv f h / f h| ≤
      (4 * Real.pi ^ 2) * (2 * Real.pi) :=
    mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  calc |2 * (deriv f h / f h) ^ 3 -
        3 * (iteratedDeriv 2 f h / f h) * (deriv f h / f h) +
        (iteratedDeriv 3 f h / f h)|
      ≤ 2 * |deriv f h / f h| ^ 3 +
          3 * |iteratedDeriv 2 f h / f h| * |deriv f h / f h| +
          |iteratedDeriv 3 f h / f h| := h_tri
    _ ≤ 2 * (2 * Real.pi) ^ 3 + 3 * ((4 * Real.pi ^ 2) * (2 * Real.pi)) + 8 * Real.pi ^ 3 := by
        linarith
    _ = 48 * Real.pi ^ 3 := by ring

private lemma deriv_log_periodicMixturePdf_eq {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h =
      deriv (fun t ↦ periodicMixturePdf t Θ y) h / periodicMixturePdf h Θ y := by
  have hdiff : DifferentiableAt ℝ (fun t ↦ periodicMixturePdf t Θ y) h :=
    (contDiff_periodicMixturePdf Θ y).differentiable (by norm_num) h
  exact deriv.log hdiff (periodicMixturePdf_pos h Θ y).ne'

private lemma abs_deriv_log_periodicMixturePdf_le {m : ℕ}
    (h : ℝ) (Θ : Fin m → ℝ) (y : ℝ) :
    |deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h| ≤ 2 * Real.pi := by
  rw [deriv_log_periodicMixturePdf_eq, abs_div, abs_of_pos (periodicMixturePdf_pos h Θ y),
    div_le_iff₀ (periodicMixturePdf_pos h Θ y)]
  calc |deriv (fun t ↦ periodicMixturePdf t Θ y) h|
      ≤ (Real.pi / 3) * ∑ j : Fin 3, cauchyComponentDensity j y :=
        abs_deriv_periodicMixturePdf_le h Θ y
    _ = 2 * Real.pi * ((1 / 6) * ∑ j : Fin 3, cauchyComponentDensity j y) := by ring
    _ ≤ 2 * Real.pi * periodicMixturePdf h Θ y :=
        mul_le_mul_of_nonneg_left (one_div_six_sum_cauchy_le_periodicMixturePdf h Θ y)
          (by positivity)

private lemma continuous_cauchyComponentDensity (j : Fin 3) :
    Continuous (cauchyComponentDensity j) := by
  rw [cauchyComponentDensity_def]
  exact Continuous.inv₀ (by fun_prop) fun y ↦ by positivity

private lemma continuous_deriv_periodicMixturePdf {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    Continuous (fun y : ℝ ↦ deriv (fun t ↦ periodicMixturePdf t Θ y) h) := by
  have h_eq : (fun y : ℝ ↦ deriv (fun t ↦ periodicMixturePdf t Θ y) h) =
      fun y : ℝ ↦ ∑ j : Fin 3,
        deriv (periodicMixtureWeight j) h * cauchyComponentDensity j y := by
    ext y
    rw [← iteratedDeriv_one, iteratedDeriv_periodicMixturePdf 1 h Θ y]
    simp_rw [iteratedDeriv_one]
  rw [h_eq]
  simp_rw [Fin.sum_univ_three]
  exact ((continuous_const.mul (continuous_cauchyComponentDensity 0)).add
    (continuous_const.mul (continuous_cauchyComponentDensity 1))).add
    (continuous_const.mul (continuous_cauchyComponentDensity 2))

private lemma continuous_periodicMixturePdf_space {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    Continuous (periodicMixturePdf h Θ) := by
  rw [periodicMixturePdf_def]
  simp_rw [Fin.sum_univ_three]
  exact ((continuous_const.mul (continuous_cauchyComponentDensity 0)).add
    (continuous_const.mul (continuous_cauchyComponentDensity 1))).add
    (continuous_const.mul (continuous_cauchyComponentDensity 2))

private lemma continuous_deriv_log_periodicMixturePdf {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    Continuous (fun y : ℝ ↦ deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) := by
  simp_rw [deriv_log_periodicMixturePdf_eq]
  exact (continuous_deriv_periodicMixturePdf h Θ).div
    (continuous_periodicMixturePdf_space h Θ) fun y ↦ (periodicMixturePdf_pos h Θ y).ne'

/-- Condition R3 uniform lower bound `π / 50` on the Fisher information integral across all `h`,
`Θ`, and `Φ`. -/
theorem fisherInfo_periodicMixturePdf_ge {m : ℕ} (h : ℝ) (Θ Φ : Fin m → ℝ) :
    Real.pi / 50 ≤
      ∫ y : ℝ, (deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) ^ 2 *
        periodicMixturePdf h Φ y ∂volume := by
  let F : ℝ → ℝ := fun y ↦
    (deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) ^ 2 * periodicMixturePdf h Φ y
  have hF_cont : Continuous F :=
    ((continuous_deriv_log_periodicMixturePdf h Θ).pow 2).mul
      (continuous_periodicMixturePdf_space h Φ)
  have hF_int : Integrable F volume := by
    refine ((integrable_periodicMixturePdf h Φ).const_mul ((2 * Real.pi) ^ 2)).mono'
      hF_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hF_nn : 0 ≤ F y := mul_nonneg (sq_nonneg _) (periodicMixturePdf_pos h Φ y).le
    rw [Real.norm_of_nonneg hF_nn]
    refine mul_le_mul_of_nonneg_right ?_ (periodicMixturePdf_pos h Φ y).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_log_periodicMixturePdf_le h Θ y) 2
  have hF_nonneg : ∀ y : ℝ, 0 ≤ F y := fun y ↦
    mul_nonneg (sq_nonneg _) (periodicMixturePdf_pos h Φ y).le
  have hex : ∃ j : Fin 3, Real.pi ^ 2 / 18 ≤ deriv (periodicMixtureWeight j) h ^ 2 := by
    by_contra hnot
    push Not at hnot
    have hsum_lt : ∑ j : Fin 3, deriv (periodicMixtureWeight j) h ^ 2 < Real.pi ^ 2 / 6 := by
      rw [Fin.sum_univ_three]
      linarith [hnot 0, hnot 1, hnot 2]
    linarith [sum_sq_deriv_periodicMixtureWeight h]
  obtain ⟨j, hj⟩ := hex
  let I : Set ℝ := Set.Icc (10 * (j : ℝ) - 1) (10 * (j : ℝ) + 1)
  have hI_le : (10 * (j : ℝ) - 1) ≤ (10 * (j : ℝ) + 1) := by linarith
  have h_const_int : IntegrableOn (fun _ : ℝ ↦ Real.pi / 100) I volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h_pt : ∀ y ∈ I, Real.pi / 100 ≤ F y := by
    intro y hy
    have hΦΘ : periodicMixturePdf h Φ y = periodicMixturePdf h Θ y := rfl
    have hF_eq : F y =
        (deriv (fun t ↦ periodicMixturePdf t Θ y) h) ^ 2 / periodicMixturePdf h Θ y := by
      dsimp only [F]
      rw [deriv_log_periodicMixturePdf_eq, hΦΘ]
      field_simp [(periodicMixturePdf_pos h Θ y).ne']
    rw [hF_eq]
    have h_abs_wj : 2 * Real.pi / 9 ≤ |deriv (periodicMixtureWeight j) h| := by
      have hsq_le : (2 * Real.pi / 9) ^ 2 ≤ deriv (periodicMixtureWeight j) h ^ 2 := by
        have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
        calc (2 * Real.pi / 9) ^ 2 = (4 / 81 : ℝ) * Real.pi ^ 2 := by ring
          _ ≤ (1 / 18 : ℝ) * Real.pi ^ 2 := by nlinarith
          _ = Real.pi ^ 2 / 18 := by ring
          _ ≤ deriv (periodicMixtureWeight j) h ^ 2 := hj
      rw [← sq_abs (deriv (periodicMixtureWeight j) h)] at hsq_le
      exact (abs_le_of_sq_le_sq' hsq_le (abs_nonneg _)).2
    have h_term_j : (1 / 9 : ℝ) ≤
        |deriv (periodicMixtureWeight j) h * cauchyComponentDensity j y| := by
      rw [abs_mul, abs_of_pos (cauchyComponentDensity_pos j y)]
      calc (1 / 9 : ℝ) = (2 * Real.pi / 9) * (2 * Real.pi)⁻¹ := by
            field_simp [Real.pi_ne_zero]
        _ ≤ |deriv (periodicMixtureWeight j) h| * cauchyComponentDensity j y :=
            mul_le_mul h_abs_wj (cauchyComponentDensity_ge_of_mem_Icc j hy)
              (by positivity) (by positivity)
    have h_other : ∑ i ∈ Finset.univ.erase j,
        |deriv (periodicMixtureWeight i) h * cauchyComponentDensity i y| ≤ 1 / 123 := by
      have h_each : ∀ i ∈ Finset.univ.erase j,
          |deriv (periodicMixtureWeight i) h * cauchyComponentDensity i y| ≤ (1 / 246 : ℝ) := by
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        rw [abs_mul, abs_of_pos (cauchyComponentDensity_pos i y), deriv_periodicMixtureWeight_fun]
        have hwi : |-(Real.pi / 3) * Real.sin (2 * Real.pi * h - 2 * Real.pi * (i : ℝ) / 3)| ≤
            Real.pi / 3 := by
          rw [abs_mul, abs_neg, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        calc |-(Real.pi / 3) * Real.sin (2 * Real.pi * h - 2 * Real.pi * (i : ℝ) / 3)| *
              cauchyComponentDensity i y
            ≤ (Real.pi / 3) * (82 * Real.pi)⁻¹ :=
              mul_le_mul hwi (cauchyComponentDensity_le_of_ne_of_mem_Icc hij hy)
                (cauchyComponentDensity_nonneg i y) (by positivity)
          _ = 1 / 246 := by
              field_simp [Real.pi_ne_zero]
              ring
      have hcard : (Finset.univ.erase j).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      calc ∑ i ∈ Finset.univ.erase j,
            |deriv (periodicMixtureWeight i) h * cauchyComponentDensity i y|
          ≤ ∑ _i ∈ Finset.univ.erase j, (1 / 246 : ℝ) := Finset.sum_le_sum h_each
        _ = 2 * (1 / 246 : ℝ) := by simp [hcard]
        _ = 1 / 123 := by ring
    have h_deriv_eq : deriv (fun t ↦ periodicMixturePdf t Θ y) h =
        deriv (periodicMixtureWeight j) h * cauchyComponentDensity j y +
          ∑ i ∈ Finset.univ.erase j,
            deriv (periodicMixtureWeight i) h * cauchyComponentDensity i y := by
      rw [← iteratedDeriv_one, iteratedDeriv_periodicMixturePdf 1 h Θ y]
      simp_rw [iteratedDeriv_one]
      exact (Finset.add_sum_erase Finset.univ
        (fun i ↦ deriv (periodicMixtureWeight i) h * cauchyComponentDensity i y)
        (Finset.mem_univ j)).symm
    have h_abs_deriv : (1 / 10 : ℝ) ≤ |deriv (fun t ↦ periodicMixturePdf t Θ y) h| := by
      rw [h_deriv_eq]
      set a := deriv (periodicMixtureWeight j) h * cauchyComponentDensity j y
      set b := ∑ i ∈ Finset.univ.erase j,
        deriv (periodicMixtureWeight i) h * cauchyComponentDensity i y
      have hb_abs : |b| ≤ 1 / 123 := (Finset.abs_sum_le_sum_abs _ _).trans h_other
      have htri : |a| - |b| ≤ |a + b| := by
        have h1 : |a| = |(a + b) - b| := by ring_nf
        have h2 : |(a + b) - b| ≤ |a + b| + |b| := abs_sub (a + b) b
        linarith
      linarith
    have h_num : (1 / 100 : ℝ) ≤ (deriv (fun t ↦ periodicMixturePdf t Θ y) h) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have h_den : periodicMixturePdf h Θ y ≤ Real.pi⁻¹ := by
      rw [periodicMixturePdf_apply, ← Finset.add_sum_erase Finset.univ
        (fun i ↦ periodicMixtureWeight i h * cauchyComponentDensity i y) (Finset.mem_univ j)]
      have h_dj : periodicMixtureWeight j h * cauchyComponentDensity j y ≤
          (1 / 2) * Real.pi⁻¹ :=
        mul_le_mul (periodicMixtureWeight_le_half j h)
          (cauchyComponentDensity_le_inv_pi j y) (cauchyComponentDensity_nonneg j y) (by norm_num)
      have h_di : ∑ i ∈ Finset.univ.erase j,
          periodicMixtureWeight i h * cauchyComponentDensity i y ≤
          2 * ((1 / 2) * (82 * Real.pi)⁻¹) := by
        have h_each : ∀ i ∈ Finset.univ.erase j,
            periodicMixtureWeight i h * cauchyComponentDensity i y ≤
              (1 / 2) * (82 * Real.pi)⁻¹ := fun i hi ↦
          mul_le_mul (periodicMixtureWeight_le_half i h)
            (cauchyComponentDensity_le_of_ne_of_mem_Icc (Finset.ne_of_mem_erase hi) hy)
            (cauchyComponentDensity_nonneg i y) (by norm_num)
        have hcard : (Finset.univ.erase j).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
        calc ∑ i ∈ Finset.univ.erase j,
              periodicMixtureWeight i h * cauchyComponentDensity i y
            ≤ ∑ _i ∈ Finset.univ.erase j, ((1 / 2) * (82 * Real.pi)⁻¹) :=
              Finset.sum_le_sum h_each
          _ = 2 * ((1 / 2) * (82 * Real.pi)⁻¹) := by simp [hcard]
      have h_pi_inv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
      calc periodicMixtureWeight j h * cauchyComponentDensity j y +
            ∑ i ∈ Finset.univ.erase j,
              periodicMixtureWeight i h * cauchyComponentDensity i y
          ≤ (1 / 2) * Real.pi⁻¹ + 2 * ((1 / 2) * (82 * Real.pi)⁻¹) := add_le_add h_dj h_di
        _ = (42 / 82 : ℝ) * Real.pi⁻¹ := by
            field_simp [Real.pi_ne_zero]
            ring
        _ ≤ 1 * Real.pi⁻¹ := by nlinarith
        _ = Real.pi⁻¹ := one_mul _
    calc Real.pi / 100 = (1 / 100 : ℝ) / Real.pi⁻¹ := by
          field_simp [Real.pi_ne_zero]
      _ ≤ (deriv (fun t ↦ periodicMixturePdf t Θ y) h) ^ 2 / Real.pi⁻¹ :=
          div_le_div_of_nonneg_right h_num (by positivity)
      _ ≤ (deriv (fun t ↦ periodicMixturePdf t Θ y) h) ^ 2 / periodicMixturePdf h Θ y :=
          div_le_div_of_nonneg_left (sq_nonneg _) (periodicMixturePdf_pos h Θ y) h_den
  calc Real.pi / 50
      = ((10 * (j : ℝ) + 1) - (10 * (j : ℝ) - 1)) * (Real.pi / 100) := by ring
    _ = ∫ _y in I, (Real.pi / 100) ∂volume := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hI_le, smul_eq_mul]
    _ ≤ ∫ y in I, F y ∂volume :=
        setIntegral_mono_on h_const_int hF_int.integrableOn measurableSet_Icc h_pt
    _ ≤ ∫ y : ℝ, F y ∂volume :=
        setIntegral_le_integral hF_int (ae_of_all _ hF_nonneg)

/-- Condition R3 uniform upper bound `16 * π ^ 4` on the fourth-moment score integral across all
`h`, `Θ`, and `Φ`. -/
theorem fisherInfo_fourth_periodicMixturePdf_le {m : ℕ} (h : ℝ) (Θ Φ : Fin m → ℝ) :
    ∫ y : ℝ, (deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) ^ 4 *
      periodicMixturePdf h Φ y ∂volume ≤ 16 * Real.pi ^ 4 := by
  let G : ℝ → ℝ := fun y ↦
    (deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) ^ 4 * periodicMixturePdf h Φ y
  have hG_cont : Continuous G :=
    ((continuous_deriv_log_periodicMixturePdf h Θ).pow 4).mul
      (continuous_periodicMixturePdf_space h Φ)
  have hG_le : ∀ y : ℝ, G y ≤ 16 * Real.pi ^ 4 * periodicMixturePdf h Φ y := fun y ↦ by
    have h4 : (deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) ^ 4 ≤ 16 * Real.pi ^ 4 := by
      have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_log_periodicMixturePdf_le h Θ y) 4
      calc (deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h) ^ 4
          = |deriv (fun t ↦ Real.log (periodicMixturePdf t Θ y)) h| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ (2 * Real.pi) ^ 4 := habs
        _ = 16 * Real.pi ^ 4 := by ring
    exact mul_le_mul_of_nonneg_right h4 (periodicMixturePdf_pos h Φ y).le
  have hG_int : Integrable G volume := by
    refine ((integrable_periodicMixturePdf h Φ).const_mul (16 * Real.pi ^ 4)).mono'
      hG_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    have hG_nn : 0 ≤ G y := mul_nonneg (by positivity) (periodicMixturePdf_pos h Φ y).le
    rw [Real.norm_of_nonneg hG_nn]
    exact hG_le y
  calc ∫ y : ℝ, G y ∂volume
      ≤ ∫ y : ℝ, 16 * Real.pi ^ 4 * periodicMixturePdf h Φ y ∂volume :=
        integral_mono hG_int ((integrable_periodicMixturePdf h Φ).const_mul (16 * Real.pi ^ 4))
          hG_le
    _ = 16 * Real.pi ^ 4 * ∫ y : ℝ, periodicMixturePdf h Φ y ∂volume :=
        integral_const_mul (16 * Real.pi ^ 4) _
    _ = 16 * Real.pi ^ 4 := by rw [integral_periodicMixturePdf, mul_one]

/-- Condition R4 parameter-insensitivity: `periodicMixturePdf h Θ` is independent of `Θ` and
therefore agrees identically with `periodicMixturePdf h (fun _ : Fin m ↦ 0)`. -/
theorem hellinger_periodicMixturePdf_zero {m : ℕ} (h : ℝ) (Θ : Fin m → ℝ) :
    periodicMixturePdf h Θ = periodicMixturePdf h (fun _ : Fin m ↦ 0)  := by rfl

/-- Exact vanishing of the Hellinger distance between `periodicMixturePdf h Θ` and
`periodicMixturePdf h Φ` for arbitrary parameter realizations `Θ, Φ : Fin m → ℝ`. -/
theorem hellingerDist_periodicMixturePdf_eq_zero {m : ℕ} (h : ℝ) (Θ Φ : Fin m → ℝ) :
    InformationTheory.hellingerDist
      (volume.withDensity fun y ↦ ENNReal.ofReal (periodicMixturePdf h Θ y))
      (volume.withDensity fun y ↦ ENNReal.ofReal (periodicMixturePdf h Φ y)) = 0 := by
  have heq : periodicMixturePdf h Θ = periodicMixturePdf h Φ := rfl
  rw [heq, InformationTheory.hellingerDist_self]

/-- Normalized negative log-likelihood for `n` observations `Y : Fin n → ℝ` and parameter vectors
`Θ : Fin n → Fin m → ℝ` under `periodicMixturePdf`. -/
@[nolint defsWithUnderscore]
noncomputable def periodicNegLogLik (n m : ℕ) (Y : Fin n → ℝ)
    (Θ : Fin n → Fin m → ℝ) (h : ℝ) : ℝ :=
  -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (periodicMixturePdf h (Θ i) (Y i))

/-- Definitional unfolding of `periodicNegLogLik`. -/
lemma periodicNegLogLik_def (n m : ℕ) (Y : Fin n → ℝ) (Θ : Fin n → Fin m → ℝ) :
    periodicNegLogLik n m Y Θ =
      fun h ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (periodicMixturePdf h (Θ i) (Y i))  := by rfl

/-- Pointwise evaluation of `periodicNegLogLik`. -/
@[simp, grind =]
lemma periodicNegLogLik_apply (n m : ℕ) (Y : Fin n → ℝ) (Θ : Fin n → Fin m → ℝ) (h : ℝ) :
    periodicNegLogLik n m Y Θ h =
      -(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (periodicMixturePdf h (Θ i) (Y i))  := by rfl

/-- Unit periodicity of `periodicNegLogLik n m Y Θ` in `h`. -/
theorem periodicNegLogLik_add_one (n m : ℕ) (Y : Fin n → ℝ)
    (Θ : Fin n → Fin m → ℝ) (h : ℝ) :
    periodicNegLogLik n m Y Θ (h + 1) = periodicNegLogLik n m Y Θ h := by
  simp only [periodicNegLogLik_apply, periodicMixturePdf_add_one]

/-- Integer-shift invariance of `periodicNegLogLik n m Y Θ`. -/
theorem periodicNegLogLik_add_int (n m : ℕ) (Y : Fin n → ℝ)
    (Θ : Fin n → Fin m → ℝ) (h : ℝ) (k : ℤ) :
    periodicNegLogLik n m Y Θ (h + (k : ℝ)) = periodicNegLogLik n m Y Θ h := by
  refine Int.induction_on k (by simp) (fun k ih ↦ ?_) (fun k ih ↦ ?_)
  · rw [Int.cast_add, Int.cast_one, ← add_assoc, periodicNegLogLik_add_one, ih]
  · rw [Int.cast_neg] at ih
    rw [Int.cast_sub, Int.cast_one, Int.cast_neg, ← ih]
    have hsub : h + (-((k : ℤ) : ℝ) - 1) + 1 = h + -((k : ℤ) : ℝ) := by ring
    rw [← hsub, periodicNegLogLik_add_one]

/-- Smoothness (`C^3`) and continuity of `periodicNegLogLik n m Y Θ`. -/
theorem contDiff_periodicNegLogLik (n m : ℕ) (Y : Fin n → ℝ)
    (Θ : Fin n → Fin m → ℝ) :
    ContDiff ℝ 3 (periodicNegLogLik n m Y Θ) := by
  rw [periodicNegLogLik_def]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact (contDiff_periodicMixturePdf (Θ i) (Y i)).log fun h ↦
    (periodicMixturePdf_pos h (Θ i) (Y i)).ne'

/-- Non-constancy of `periodicNegLogLik` for `1 ≤ n`: at the zero sample `Y = 0`, the negative
log-likelihood is strictly smaller at `h = 0` than at `h = 1 / 2`. -/
theorem periodicNegLogLik_zero_lt_half {n m : ℕ} (hn : 1 ≤ n) (Θ : Fin n → Fin m → ℝ) :
    periodicNegLogLik n m (fun _ ↦ 0) Θ 0 <
      periodicNegLogLik n m (fun _ ↦ 0) Θ (1 / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpdf0 : ∀ i : Fin n, periodicMixturePdf 0 (Θ i) 0 =
      (1 / 2) * Real.pi⁻¹ + (1 / 4) * (101 * Real.pi)⁻¹ + (1 / 4) * (401 * Real.pi)⁻¹ := by
    intro i
    rw [periodicMixturePdf_apply, Fin.sum_univ_three]
    simp only [periodicMixtureWeight_apply, cauchyComponentDensity_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, CharP.cast_eq_zero, mul_zero, zero_sub, zero_div, Real.cos_zero,
      mul_one, Nat.cast_one, Real.cos_neg, Nat.cast_ofNat]
    rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, cos_two_pi_div_three,
      cos_four_pi_div_three]
    ring
  have hpdf_half : ∀ i : Fin n, periodicMixturePdf (1 / 2) (Θ i) 0 =
      (1 / 6) * Real.pi⁻¹ + (5 / 12) * (101 * Real.pi)⁻¹ + (5 / 12) * (401 * Real.pi)⁻¹ := by
    intro i
    rw [periodicMixturePdf_apply, Fin.sum_univ_three]
    simp only [periodicMixtureWeight_apply, cauchyComponentDensity_apply, Fin.val_zero,
      Fin.val_one, Fin.val_two, CharP.cast_eq_zero, mul_zero, zero_div, sub_zero, zero_sub,
      Nat.cast_one, mul_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring,
      show Real.pi - 2 * Real.pi / 3 = Real.pi / 3 by ring,
      show Real.pi - 2 * Real.pi * 2 / 3 = -(Real.pi / 3) by ring,
      Real.cos_pi, Real.cos_neg, Real.cos_pi_div_three]
    ring
  have h_lt_pdf : periodicMixturePdf (1 / 2) (Θ ⟨0, hn⟩) 0 <
      periodicMixturePdf 0 (Θ ⟨0, hn⟩) 0 := by
    rw [hpdf_half ⟨0, hn⟩, hpdf0 ⟨0, hn⟩]
    have hpi_inv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    have h1 : (101 * Real.pi)⁻¹ = (1 / 101) * Real.pi⁻¹ := by
      field_simp [Real.pi_ne_zero]
    have h2 : (401 * Real.pi)⁻¹ = (1 / 401) * Real.pi⁻¹ := by
      field_simp [Real.pi_ne_zero]
    rw [h1, h2]
    nlinarith
  have h_lt_log : Real.log (periodicMixturePdf (1 / 2) (Θ ⟨0, hn⟩) 0) <
      Real.log (periodicMixturePdf 0 (Θ ⟨0, hn⟩) 0) :=
    Real.log_lt_log (periodicMixturePdf_pos _ _ _) h_lt_pdf
  simp only [periodicNegLogLik_apply]
  have hsum0 : ∑ i : Fin n, Real.log (periodicMixturePdf 0 (Θ i) 0) =
      (n : ℝ) * Real.log (periodicMixturePdf 0 (Θ ⟨0, hn⟩) 0) := by
    have hcongr : ∑ i : Fin n, Real.log (periodicMixturePdf 0 (Θ i) 0) =
        ∑ _i : Fin n, Real.log (periodicMixturePdf 0 (Θ ⟨0, hn⟩) 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hpdf0 i, hpdf0 ⟨0, hn⟩]
    rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum_half : ∑ i : Fin n, Real.log (periodicMixturePdf (1 / 2) (Θ i) 0) =
      (n : ℝ) * Real.log (periodicMixturePdf (1 / 2) (Θ ⟨0, hn⟩) 0) := by
    have hcongr : ∑ i : Fin n, Real.log (periodicMixturePdf (1 / 2) (Θ i) 0) =
        ∑ _i : Fin n, Real.log (periodicMixturePdf (1 / 2) (Θ ⟨0, hn⟩) 0) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hpdf_half i, hpdf_half ⟨0, hn⟩]
    rw [hcongr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum0, hsum_half, neg_mul, neg_mul, inv_mul_cancel_left₀ hn_pos.ne',
    inv_mul_cancel_left₀ hn_pos.ne']
  exact neg_lt_neg h_lt_log

/-- **Counterexample to unlocalized / non-identifiable MLE consistency**: for true hyperparameter
`hTrue = 0`, any `1 ≤ n`, `1 ≤ m`, and any parameter realization `Θ : Fin n → Fin m → ℝ`, there
exists a global MLE estimator `hHat : (Fin n → ℝ) → ℝ` such that for every sample vector `Y`:
1. `hHat Y ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2)` (and `hHat Y ∈ Set.Ioo (-2 : ℝ) 2`),
2. `IsMinOn (periodicNegLogLik n m Y Θ) Set.univ (hHat Y)`,
3. `deriv (periodicNegLogLik n m Y Θ) (hHat Y) = 0`, and
4. `(1 / 2 : ℝ) < |hHat Y - 0|` everywhere, so `P.real {Y | 1 / 2 ≤ |hHat Y - 0|} = 1` for
   every probability measure `P` on `Fin n → ℝ`, while `periodicNegLogLik` is non-constant and
   `Fin m` is nonempty. -/
theorem theorem_1_unlocalized_counterexample {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (Θ : Fin n → Fin m → ℝ) :
    ∃ hHat : (Fin n → ℝ) → ℝ,
      (∀ Y : Fin n → ℝ,
        hHat Y ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
        hHat Y ∈ Set.Ioo (-2 : ℝ) 2 ∧
        IsMinOn (periodicNegLogLik n m Y Θ) Set.univ (hHat Y) ∧
        deriv (periodicNegLogLik n m Y Θ) (hHat Y) = 0 ∧
        (1 / 2 : ℝ) < |hHat Y - 0|) ∧
      (∀ (P : Measure (Fin n → ℝ)) [IsProbabilityMeasure P],
        P.real {Y : Fin n → ℝ | (1 / 2 : ℝ) ≤ |hHat Y - 0|} = 1) ∧
      periodicNegLogLik n m (fun _ ↦ 0) Θ 0 <
        periodicNegLogLik n m (fun _ ↦ 0) Θ (1 / 2) ∧
      Nonempty (Fin m) := by
  have hex_min : ∀ Y : Fin n → ℝ,
      ∃ h₀ ∈ Set.Icc (0 : ℝ) 1, IsMinOn (periodicNegLogLik n m Y Θ) (Set.Icc 0 1) h₀ := by
    intro Y
    have hcont : Continuous (periodicNegLogLik n m Y Θ) :=
      (contDiff_periodicNegLogLik n m Y Θ).continuous
    exact isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hcont.continuousOn
  choose h₀ hh₀_mem hh₀_min using hex_min
  let hHat : (Fin n → ℝ) → ℝ := fun Y ↦ if h₀ Y ≤ 1 / 2 then h₀ Y + 1 else h₀ Y
  have hHat_prop : ∀ Y : Fin n → ℝ,
      hHat Y ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) ∧
      hHat Y ∈ Set.Ioo (-2 : ℝ) 2 ∧
      IsMinOn (periodicNegLogLik n m Y Θ) Set.univ (hHat Y) ∧
      deriv (periodicNegLogLik n m Y Θ) (hHat Y) = 0 ∧
      (1 / 2 : ℝ) < |hHat Y - 0| := by
    intro Y
    have h0_ge : 0 ≤ h₀ Y := (hh₀_mem Y).1
    have h0_le : h₀ Y ≤ 1 := (hh₀_mem Y).2
    have hIoc : hHat Y ∈ Set.Ioc (1 / 2 : ℝ) (3 / 2) := by
      dsimp only [hHat]
      split_ifs with hle
      · exact ⟨by linarith, by linarith⟩
      · have hgt : 1 / 2 < h₀ Y := lt_of_not_ge hle
        exact ⟨hgt, by linarith⟩
    have hIoo : hHat Y ∈ Set.Ioo (-2 : ℝ) 2 :=
      ⟨by linarith [hIoc.1], by linarith [hIoc.2]⟩
    have hmin_univ : IsMinOn (periodicNegLogLik n m Y Θ) Set.univ (hHat Y) := by
      intro h _
      have h_eq : periodicNegLogLik n m Y Θ (hHat Y) = periodicNegLogLik n m Y Θ (h₀ Y) := by
        dsimp only [hHat]
        split_ifs with hle
        · exact periodicNegLogLik_add_one n m Y Θ (h₀ Y)
        · rfl
      rw [h_eq]
      let k : ℤ := ⌊h⌋
      have hfract_mem : h - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg h, (Int.fract_lt_one h).le⟩
      have hper : periodicNegLogLik n m Y Θ (h - (k : ℝ)) = periodicNegLogLik n m Y Θ h := by
        have hsum : (h - (k : ℝ)) + (k : ℝ) = h := sub_add_cancel h (k : ℝ)
        conv_rhs => rw [← hsum]
        exact (periodicNegLogLik_add_int n m Y Θ (h - (k : ℝ)) k).symm
      calc periodicNegLogLik n m Y Θ (h₀ Y)
          ≤ periodicNegLogLik n m Y Θ (h - (k : ℝ)) := hh₀_min Y hfract_mem
        _ = periodicNegLogLik n m Y Θ h := hper
    have hderiv : deriv (periodicNegLogLik n m Y Θ) (hHat Y) = 0 :=
      (hmin_univ.isLocalMin Filter.univ_mem).deriv_eq_zero
    have habs : (1 / 2 : ℝ) < |hHat Y - 0| := by
      rw [sub_zero, abs_of_pos (by linarith [hIoc.1])]
      exact hIoc.1
    exact ⟨hIoc, hIoo, hmin_univ, hderiv, habs⟩
  refine ⟨hHat, hHat_prop, fun P _ ↦ ?_, periodicNegLogLik_zero_lt_half hn Θ, ⟨⟨0, hm⟩⟩⟩
  have huniv : {Y : Fin n → ℝ | (1 / 2 : ℝ) ≤ |hHat Y - 0|} = Set.univ :=
    Set.eq_univ_of_forall fun Y ↦ (hHat_prop Y).2.2.2.2.le
  rw [huniv, probReal_univ]

end CauchyMixtureCounterexample

/-! ### 2. Non-Vanishing Hellinger & Density Discrepancy in the Hierarchical Gaussian Model -/

section HierarchicalGaussianCounterexample

/-- Empirical mean `(1 / m) ∑ i, μ i` of parameter vector `μ : Fin m → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def μBar {m : ℕ} (μ : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, μ i) / (m : ℝ)

/-- Definitional unfolding of `μBar`. -/
lemma μBar_def {m : ℕ} :
    (μBar : (Fin m → ℝ) → ℝ) = fun μ ↦ (∑ i : Fin m, μ i) / (m : ℝ)  := by rfl

/-- Pointwise evaluation of `μBar`. -/
@[simp, grind =]
lemma μBar_apply {m : ℕ} (μ : Fin m → ℝ) :
    μBar μ = (∑ i : Fin m, μ i) / (m : ℝ)  := by rfl

/-- Empirical mean of a constant vector `fun _ : Fin m ↦ c` equals `c` when `1 ≤ m`. -/
lemma μBar_const {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    μBar (fun _ : Fin m ↦ c) = c := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [μBar_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ c hm_pos.ne']

/-- Exact closed-form Hellinger affinity between the conditional observation distribution
`gaussianReal (μBar μ) (1 / (m : ℝ≥0))` and the marginal observation distribution
`gaussianReal μ₀ (2 / (m : ℝ≥0))`. -/
theorem remark_ehellingerAffinity_eq {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) (μ : Fin m → ℝ) :
    InformationTheory.ehellingerAffinity
      (gaussianReal (μBar μ) (1 / (m : ℝ≥0)))
      (gaussianReal μ₀ (2 / (m : ℝ≥0))) =
      ENNReal.ofReal (√(2 * √2 / 3) * Real.exp (-(m : ℝ) * (μBar μ - μ₀) ^ 2 / 12)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set v₁ : ℝ≥0 := 1 / (m : ℝ≥0)
  set v₂ : ℝ≥0 := 2 / (m : ℝ≥0)
  have hv₁_coe : (v₁ : ℝ) = 1 / (m : ℝ) := by simp [v₁]
  have hv₂_coe : (v₂ : ℝ) = 2 / (m : ℝ) := by simp [v₂]
  have hv₁_ne : v₁ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv₁_coe]
    positivity
  have hv₂_ne : v₂ ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv₂_coe]
    positivity
  have hσ : 0 < (1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ) := by
    rw [hv₁_coe, hv₂_coe]
    positivity
  rw [InformationTheory.ehellingerAffinity_def,
    InformationTheory.hellingerIntegral_gaussianReal_of_pos (μBar μ) μ₀ hv₁_ne hv₂_ne
      (by norm_num) hσ]
  congr 1
  have hs_eq : (1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ) = 3 / (2 * (m : ℝ)) := by
    rw [hv₁_coe, hv₂_coe]
    ring
  have hexp_arg : (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * (μBar μ - μ₀) ^ 2 /
      (2 * ((1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ))) =
      -(m : ℝ) * (μBar μ - μ₀) ^ 2 / 12 := by
    rw [hs_eq]
    field_simp [hm_pos.ne']
    ring
  have hpre : (v₁ : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2) * (v₂ : ℝ) ^ ((1 / 2 : ℝ) / 2) /
      Real.sqrt ((1 - (1 / 2 : ℝ)) * (v₁ : ℝ) + (1 / 2 : ℝ) * (v₂ : ℝ)) =
      √(2 * √2 / 3) := by
    rw [hs_eq, hv₁_coe, hv₂_coe]
    have hp1 : (1 - (1 / 2 : ℝ)) / 2 = (1 / 4 : ℝ) := by ring
    have hp2 : (1 / 2 : ℝ) / 2 = (1 / 4 : ℝ) := by ring
    rw [hp1, hp2]
    have h4 : (((1 / (m : ℝ)) ^ (1 / 4 : ℝ) * (2 / (m : ℝ)) ^ (1 / 4 : ℝ) /
        √(3 / (2 * (m : ℝ)))) ^ 2) ^ 2 = (√(2 * √2 / 3) ^ 2) ^ 2 := by
      have h1_nn : 0 ≤ (1 / (m : ℝ)) := by positivity
      have h2_nn : 0 ≤ (2 / (m : ℝ)) := by positivity
      have h3_nn : 0 ≤ (3 / (2 * (m : ℝ))) := by positivity
      have hpow_mul : ((1 / (m : ℝ)) ^ (1 / 4 : ℝ) * (2 / (m : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 =
          ((1 / (m : ℝ)) * (2 / (m : ℝ))) ^ (1 / 2 : ℝ) := by
        rw [← Real.mul_rpow h1_nn h2_nn, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [div_pow, hpow_mul, ← Real.sqrt_eq_rpow, Real.sq_sqrt h3_nn, div_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      calc (1 / (m : ℝ) * (2 / (m : ℝ))) / (3 / (2 * (m : ℝ))) ^ 2
          = 8 / 9 := by
              field_simp [hm_pos.ne']
              ring
        _ = (2 * √2 / 3) ^ 2 := by
              rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
              ring
    have h_lhs_nn : 0 ≤ (1 / (m : ℝ)) ^ (1 / 4 : ℝ) * (2 / (m : ℝ)) ^ (1 / 4 : ℝ) /
        √(3 / (2 * (m : ℝ))) := by positivity
    have h_rhs_nn : 0 ≤ √(2 * √2 / 3) := Real.sqrt_nonneg _
    have hsq2 : ((1 / (m : ℝ)) ^ (1 / 4 : ℝ) * (2 / (m : ℝ)) ^ (1 / 4 : ℝ) /
        √(3 / (2 * (m : ℝ)))) ^ 2 = √(2 * √2 / 3) ^ 2 := by
      nlinarith [sq_nonneg (((1 / (m : ℝ)) ^ (1 / 4 : ℝ) * (2 / (m : ℝ)) ^ (1 / 4 : ℝ) /
        √(3 / (2 * (m : ℝ)))) ^ 2 - √(2 * √2 / 3) ^ 2)]
    nlinarith
  rw [hpre, hexp_arg]

/-- Strict upper bound `√(2 * √2 / 3) < 1` on the uniform Hellinger affinity constant. -/
theorem remark_ehellingerAffinity_bound_lt_one : √(2 * √2 / 3) < 1 := by
  have h2sqrt2 : 2 * √2 < 3 := by
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  rw [Real.sqrt_lt' zero_lt_one]
  linarith

/-- **Uniform Hellinger affinity upper bound in the hierarchical Gaussian model**: for all
`m ≥ 1`, all `μ₀ : ℝ`, and all `μ : Fin m → ℝ`,
`ehellingerAffinity (gaussianReal (μBar μ) (1 / m)) (gaussianReal μ₀ (2 / m)) ≤ ofReal √(2√2/3)`.
-/
theorem remark_ehellingerAffinity_le {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) (μ : Fin m → ℝ) :
    InformationTheory.ehellingerAffinity
      (gaussianReal (μBar μ) (1 / (m : ℝ≥0)))
      (gaussianReal μ₀ (2 / (m : ℝ≥0))) ≤
      ENNReal.ofReal (√(2 * √2 / 3)) := by
  rw [remark_ehellingerAffinity_eq hm μ₀ μ]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp : Real.exp (-(m : ℝ) * (μBar μ - μ₀) ^ 2 / 12) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq : 0 ≤ (μBar μ - μ₀) ^ 2 := sq_nonneg _
    nlinarith
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp

/-- **Uniform positive lower bound on the Hellinger distance** between
`gaussianReal (μBar μ) (1 / m)` and `gaussianReal μ₀ (2 / m)` across all `m ≥ 1` and `μ`. -/
theorem remark_hellingerDist_ge {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) (μ : Fin m → ℝ) :
    √(2 * (1 - √(2 * √2 / 3))) ≤
      InformationTheory.hellingerDist
        (gaussianReal (μBar μ) (1 / (m : ℝ≥0)))
        (gaussianReal μ₀ (2 / (m : ℝ≥0))) := by
  set P : Measure ℝ := gaussianReal (μBar μ) (1 / (m : ℝ≥0))
  set Q : Measure ℝ := gaussianReal μ₀ (2 / (m : ℝ≥0))
  have haff : InformationTheory.ehellingerAffinity P Q ≤ ENNReal.ofReal (√(2 * √2 / 3)) :=
    remark_ehellingerAffinity_le hm μ₀ μ
  have hsum : InformationTheory.ehellingerSq P Q + InformationTheory.ehellingerAffinity P Q = 1 :=
    InformationTheory.ehellingerSq_add_ehellingerAffinity
  have hlt1 : √(2 * √2 / 3) < 1 := remark_ehellingerAffinity_bound_lt_one
  have hsub_le : ENNReal.ofReal (1 - √(2 * √2 / 3)) ≤ InformationTheory.ehellingerSq P Q := by
    have h1_eq : (1 : ℝ≥0∞) =
        ENNReal.ofReal (1 - √(2 * √2 / 3)) + ENNReal.ofReal (√(2 * √2 / 3)) := by
      rw [← ENNReal.ofReal_add (by linarith) (Real.sqrt_nonneg _), sub_add_cancel,
        ENNReal.ofReal_one]
    have h_add_le : ENNReal.ofReal (1 - √(2 * √2 / 3)) + InformationTheory.ehellingerAffinity P Q ≤
        InformationTheory.ehellingerSq P Q + InformationTheory.ehellingerAffinity P Q := by
      rw [hsum, h1_eq]
      exact add_le_add le_rfl haff
    have haff_ne_top : InformationTheory.ehellingerAffinity P Q ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt haff ENNReal.ofReal_lt_top)
    exact (ENNReal.add_le_add_iff_right haff_ne_top).mp h_add_le
  have h2_le : ENNReal.ofReal (2 * (1 - √(2 * √2 / 3))) ≤
      ENNReal.ofReal (InformationTheory.hellingerSq P Q) := by
    rw [← InformationTheory.two_mul_ehellingerSq_eq_ofReal_hellingerSq,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    exact mul_le_mul_of_nonneg_left hsub_le zero_le_two
  have hsq_ge : 2 * (1 - √(2 * √2 / 3)) ≤ InformationTheory.hellingerSq P Q :=
    (ENNReal.ofReal_le_ofReal_iff (InformationTheory.hellingerSq_nonneg P Q)).mp h2_le
  rw [← InformationTheory.sq_hellingerDist P Q] at hsq_ge
  calc √(2 * (1 - √(2 * √2 / 3)))
      ≤ √(InformationTheory.hellingerDist P Q ^ 2) := Real.sqrt_le_sqrt hsq_ge
    _ = InformationTheory.hellingerDist P Q :=
        Real.sqrt_sq (InformationTheory.hellingerDist_nonneg P Q)

private lemma pi_gaussianReal_map_sum (n : ℕ) (μ₀ : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal μ₀ v).map
      (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) =
      gaussianReal ((n : ℝ) * μ₀) ((n : ℝ≥0) * v) := by
  induction n with
  | zero =>
      have h_eq : (fun x : Fin 0 → ℝ ↦ ∑ i : Fin 0, x i) = fun _ ↦ (0 : ℝ) := by
        ext x
        simp
      rw [h_eq, Measure.map_const, measure_univ, one_smul]
      simp
  | succ n ih =>
      let P : ℕ → Measure (Fin n → ℝ) := fun _ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal μ₀ v
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have mp : MeasurePreserving e
          (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal μ₀ v)
          ((gaussianReal μ₀ v).prod (P n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal μ₀ v) 0
      have h_sum_eq : (fun x : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), x i) =
          (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘
            (Prod.map id (fun y : Fin n → ℝ ↦ ∑ i : Fin n, y i)) ∘ e := by
        ext x
        simp only [Function.comp_apply]
        rw [Fin.sum_univ_succ]
        rfl
      rw [h_sum_eq, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) e.measurable, mp.map_eq,
        ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id, ih,
        ← Measure.conv, gaussianReal_conv_gaussianReal]
      congr 1
      · push_cast
        ring
      · push_cast
        ring

private lemma pi_gaussianReal_map_mean {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) (v : ℝ≥0) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ v).map
      (fun x : Fin m → ℝ ↦ (∑ i : Fin m, x i) / (m : ℝ)) =
      gaussianReal μ₀ (v / (m : ℝ≥0)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h_comp : (fun x : Fin m → ℝ ↦ (∑ i : Fin m, x i) / (m : ℝ)) =
      (fun s : ℝ ↦ s / (m : ℝ)) ∘ (fun x : Fin m → ℝ ↦ ∑ i : Fin m, x i) := rfl
  rw [h_comp, ← Measure.map_map (by fun_prop) (by fun_prop), pi_gaussianReal_map_sum m μ₀ v,
    gaussianReal_map_div_const]
  congr 1
  · exact mul_div_cancel_left₀ μ₀ hm_pos.ne'
  · ext
    push_cast
    field_simp [hm_pos.ne']

/-- **Expected conditional density discrepancy at the mean in the hierarchical Gaussian model**:
for `m ≥ 1`, `μ₀ : ℝ`, and `μ' = fun _ ↦ μ₀`, the `L¹` integral of
`|gaussianPDFReal (μBar μ) (1 / m) μ₀ - gaussianPDFReal μ₀ (1 / m) μ₀|` under
`μ ~ Measure.pi (fun _ : Fin m ↦ gaussianReal μ₀ 1)` equals
`√(m / (2 * π)) * (1 - (√2)⁻¹)`. -/
theorem remark_conditional_density_gap_at_mean {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) :
    ∫ μ : Fin m → ℝ,
      |gaussianPDFReal (μBar μ) (1 / (m : ℝ≥0)) μ₀ -
        gaussianPDFReal μ₀ (1 / (m : ℝ≥0)) μ₀|
      ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1) =
      √((m : ℝ) / (2 * Real.pi)) * (1 - (√2)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set v : ℝ≥0 := 1 / (m : ℝ≥0)
  have hv_coe : (v : ℝ) = 1 / (m : ℝ) := by simp [v]
  have hv_ne : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv_coe]
    positivity
  set vHalf : ℝ≥0 := v / 2
  have hvHalf_coe : (vHalf : ℝ) = (v : ℝ) / 2 := by simp [vHalf]
  have hvHalf_ne : vHalf ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hvHalf_coe, hv_coe]
    positivity
  have hlaw : (Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1).map μBar = gaussianReal μ₀ v := by
    simpa [μBar_def, v] using pi_gaussianReal_map_mean hm μ₀ 1
  let f : ℝ → ℝ := fun x ↦ |gaussianPDFReal x v μ₀ - gaussianPDFReal μ₀ v μ₀|
  have hf_meas :
      AEStronglyMeasurable f ((Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1).map μBar) :=
    (Continuous.aestronglyMeasurable (by unfold f gaussianPDFReal; fun_prop))
  have h_map : ∫ μ : Fin m → ℝ, f (μBar μ)
      ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1) =
      ∫ x : ℝ, f x ∂(gaussianReal μ₀ v) := by
    rw [← hlaw, integral_map (by unfold μBar; fun_prop) hf_meas]
  change ∫ μ : Fin m → ℝ, f (μBar μ) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1) = _
  rw [h_map, integral_gaussianReal_eq_integral_smul hv_ne]
  have hf_eq : ∀ x : ℝ, f x = gaussianPDFReal μ₀ v μ₀ - gaussianPDFReal x v μ₀ := fun x ↦ by
    dsimp only [f]
    have hle : gaussianPDFReal x v μ₀ ≤ gaussianPDFReal μ₀ v μ₀ := by
      simp only [gaussianPDFReal, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_div, neg_zero, Real.exp_zero, mul_one]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [Real.exp_le_one_iff]
      have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_ne)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h_prod : ∀ x : ℝ, gaussianPDFReal μ₀ v x * gaussianPDFReal x v μ₀ =
      gaussianPDFReal μ₀ v μ₀ * (√2)⁻¹ * gaussianPDFReal μ₀ vHalf x := fun x ↦ by
    simp only [gaussianPDFReal, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, neg_zero, Real.exp_zero, mul_one, hvHalf_coe]
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv_ne)
    have h_sqrt : (√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹ =
        (√(2 * Real.pi * (v : ℝ)))⁻¹ * (√2)⁻¹ * (√(2 * Real.pi * ((v : ℝ) / 2)))⁻¹ := by
      have h_mul : √(2 * Real.pi * (v : ℝ)) = √2 * √(2 * Real.pi * ((v : ℝ) / 2)) := by
        rw [← Real.sqrt_mul zero_le_two]
        congr 1
        ring
      rw [h_mul, mul_inv]
      ring
    have h_exp : Real.exp (-(x - μ₀) ^ 2 / (2 * (v : ℝ))) *
        Real.exp (-(μ₀ - x) ^ 2 / (2 * (v : ℝ))) =
        Real.exp (-(x - μ₀) ^ 2 / (2 * ((v : ℝ) / 2))) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hv_pos.ne']
      ring
    calc (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * (v : ℝ))) *
          ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(μ₀ - x) ^ 2 / (2 * (v : ℝ))))
        = ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (√(2 * Real.pi * (v : ℝ)))⁻¹) *
            (Real.exp (-(x - μ₀) ^ 2 / (2 * (v : ℝ))) *
              Real.exp (-(μ₀ - x) ^ 2 / (2 * (v : ℝ)))) := by ring
      _ = ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (√2)⁻¹ * (√(2 * Real.pi * ((v : ℝ) / 2)))⁻¹) *
            Real.exp (-(x - μ₀) ^ 2 / (2 * ((v : ℝ) / 2))) := by rw [h_sqrt, h_exp]
      _ = _ := by ring
  have h_integrand : (fun x : ℝ ↦ gaussianPDFReal μ₀ v x • f x) =
      fun x : ℝ ↦ gaussianPDFReal μ₀ v μ₀ * gaussianPDFReal μ₀ v x -
        gaussianPDFReal μ₀ v μ₀ * (√2)⁻¹ * gaussianPDFReal μ₀ vHalf x := by
    ext x
    rw [smul_eq_mul, hf_eq x, mul_sub, mul_comm (gaussianPDFReal μ₀ v x) (gaussianPDFReal μ₀ v μ₀),
      h_prod x]
  rw [h_integrand, integral_sub
      ((integrable_gaussianPDFReal μ₀ v).const_mul (gaussianPDFReal μ₀ v μ₀))
      ((integrable_gaussianPDFReal μ₀ vHalf).const_mul (gaussianPDFReal μ₀ v μ₀ * (√2)⁻¹)),
    integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one μ₀ hv_ne,
    integral_gaussianPDFReal_eq_one μ₀ hvHalf_ne]
  have h_peak : gaussianPDFReal μ₀ v μ₀ = √((m : ℝ) / (2 * Real.pi)) := by
    simp only [gaussianPDFReal, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, neg_zero, Real.exp_zero, mul_one, hv_coe]
    rw [← Real.sqrt_inv]
    congr 1
    field_simp [hm_pos.ne', Real.pi_ne_zero]
  rw [h_peak]
  ring

/-- Lower-bound formulation of `remark_conditional_density_gap_at_mean`. -/
theorem remark_conditional_density_gap_at_mean_ge {m : ℕ} (hm : 1 ≤ m) (μ₀ : ℝ) :
    √((m : ℝ) / (2 * Real.pi)) * (1 - (√2)⁻¹) ≤
      ∫ μ : Fin m → ℝ,
        |gaussianPDFReal (μBar μ) (1 / (m : ℝ≥0)) μ₀ -
          gaussianPDFReal μ₀ (1 / (m : ℝ≥0)) μ₀|
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1) :=
  (remark_conditional_density_gap_at_mean hm μ₀).ge

/-- Divergence of the expected conditional density gap at `y = μ₀` to `+∞` as `m → ∞`. -/
theorem tendsto_remark_conditional_density_gap_atTop (μ₀ : ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦ ∫ μ : Fin m → ℝ,
        |gaussianPDFReal (μBar μ) (1 / (m : ℝ≥0)) μ₀ -
          gaussianPDFReal μ₀ (1 / (m : ℝ≥0)) μ₀|
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1))
      Filter.atTop Filter.atTop := by
  have h_ev : (fun m : ℕ ↦ √((m : ℝ) / (2 * Real.pi)) * (1 - (√2)⁻¹)) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ ∫ μ : Fin m → ℝ,
        |gaussianPDFReal (μBar μ) (1 / (m : ℝ≥0)) μ₀ -
          gaussianPDFReal μ₀ (1 / (m : ℝ≥0)) μ₀|
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (remark_conditional_density_gap_at_mean hm μ₀).symm
  refine Filter.Tendsto.congr' h_ev ?_
  have h_pos_factor : 0 < 1 - (√2)⁻¹ := by
    have h_gt_one : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h_inv_lt : (√2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h_gt_one
    linarith
  have h_div : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / (2 * Real.pi)) Filter.atTop Filter.atTop := by
    simp_rw [div_eq_inv_mul]
    exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (by positivity))
      tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp h_div).atTop_mul_const h_pos_factor

/-- **Combined counterexample to the Remark's hierarchical Gaussian parameter-insensitivity
claim**:
1. The Hellinger affinity between `gaussianReal (μBar μ) (1 / m)` and `gaussianReal μ₀ (2 / m)`
   is bounded above by `√(2 * √2 / 3) < 1` uniformly across all `m ≥ 1` and all `μ : Fin m → ℝ`,
   so the Hellinger distance stays bounded below by `√(2 * (1 - √(2 * √2 / 3))) > 0`.
2. At `y = μ₀` and `μ' = fun _ ↦ μ₀`, the expected `L¹` density discrepancy under
   `μ ~ Measure.pi (fun _ : Fin m ↦ gaussianReal μ₀ 1)` equals
   `√(m / (2 * π)) * (1 - (√2)⁻¹)` for all `m ≥ 1` and diverges to `+∞` as `m → ∞`. -/
theorem remark_iid_gaussian_hellinger_counterexample (μ₀ : ℝ) :
    (√(2 * √2 / 3) < 1 ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ (μ : Fin m → ℝ),
        InformationTheory.ehellingerAffinity
          (gaussianReal (μBar μ) (1 / (m : ℝ≥0)))
          (gaussianReal μ₀ (2 / (m : ℝ≥0))) ≤
          ENNReal.ofReal (√(2 * √2 / 3)) ∧
        √(2 * (1 - √(2 * √2 / 3))) ≤
          InformationTheory.hellingerDist
            (gaussianReal (μBar μ) (1 / (m : ℝ≥0)))
            (gaussianReal μ₀ (2 / (m : ℝ≥0)))) ∧
    ((∀ {m : ℕ}, 1 ≤ m →
        ∫ μ : Fin m → ℝ,
          |gaussianPDFReal (μBar μ) (1 / (m : ℝ≥0)) μ₀ -
            gaussianPDFReal μ₀ (1 / (m : ℝ≥0)) μ₀|
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1) =
          √((m : ℝ) / (2 * Real.pi)) * (1 - (√2)⁻¹)) ∧
      Filter.Tendsto
        (fun m : ℕ ↦ ∫ μ : Fin m → ℝ,
          |gaussianPDFReal (μBar μ) (1 / (m : ℝ≥0)) μ₀ -
            gaussianPDFReal μ₀ (1 / (m : ℝ≥0)) μ₀|
          ∂(Measure.pi fun _ : Fin m ↦ gaussianReal μ₀ 1))
        Filter.atTop Filter.atTop) :=
  ⟨⟨remark_ehellingerAffinity_bound_lt_one,
    fun hm μ ↦ ⟨remark_ehellingerAffinity_le hm μ₀ μ, remark_hellingerDist_ge hm μ₀ μ⟩⟩,
   ⟨fun hm ↦ remark_conditional_density_gap_at_mean hm μ₀,
    tendsto_remark_conditional_density_gap_atTop μ₀⟩⟩

end HierarchicalGaussianCounterexample

end Papers.arxiv_2206_02986
