module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.Gronwall

/-!
# Section 2: Model Definitions, Coefficient Conditions, Itô Energy Identities, and Grönwall's Lemma

This module formalizes Section 2 ("The model", lines 106–144) of Luca Di Persio, Yuri Kondratiev,
and Viktorya Vardanyan, *Diffusion Approximation for Transport Equations with Dissipative Drifts
for Time Dependent Coefficients* (`arXiv:2211.03839v1`), together with the standing coefficient
conditions from Sections 3 and 4 and the expectation Itô energy identities for the perturbed
stochastic differential equation and unperturbed dynamical system.

## Main declarations

* `Papers.arxiv_2211_03839.diffusionNormSq`, `Papers.arxiv_2211_03839.diffusionDistSq`:
  Frobenius norm squared $|\sigma(t, x)|^2 = \sum_{k \in \iota} \|\sigma_k(t, x)\|^2$ and
  difference Frobenius norm squared $|\sigma_1(t, x) - \sigma_2(t, y)|^2$.
* `Papers.arxiv_2211_03839.IsPerturbedSDESolution`: strong $L^2$ solution of the perturbed
  stochastic differential equation
  $dX^\varepsilon(t) = b(t, X^\varepsilon(t))\,dt + \varepsilon \sigma(t, X^\varepsilon(t))\,dW_t$,
  $X^\varepsilon(0) = x_0$ (Equation (2), lines 115–126).
* `Papers.arxiv_2211_03839.IsODESolution`: strong $L^2$ solution of the unperturbed differential
  equation $\frac{d}{dt} x(t) = b(t, x(t))$, $x(0) = x_0$ (Equation (1),
  lines 110–113), together with `IsODESolution.isPerturbedSDESolution_zero` and
  `IsPerturbedSDESolution.sub_ode_isVectorMultiItoProcess`.
* `Papers.arxiv_2211_03839.HasLinearGrowthCoeff`,
  `Papers.arxiv_2211_03839.HasUniformLipschitzCoeff`,
  `Papers.arxiv_2211_03839.HasSumLipschitzCoeff`,
  `Papers.arxiv_2211_03839.HasDissipativeCoeff`,
  `Papers.arxiv_2211_03839.HasDifferenceDissipativeDrift`,
  `Papers.arxiv_2211_03839.HasLocalLipschitzCoeff`: coefficient regularity and dissipativity
  conditions from Equations (4)–(5), (10)–(12), and (14)–(16).
* `Papers.arxiv_2211_03839.gronwall_lemma`, `Papers.arxiv_2211_03839.gronwall_lemma_Ioc`,
  `Papers.arxiv_2211_03839.gronwall_lemma_eq_zero_of_le_mul_integral`:
  Lemma 2.1 (`\label{Gronwall-Lemma}`, lines 133–141) and its `nnvolume` and homogeneous ($C = 0$)
  forms.
* `Papers.arxiv_2211_03839.IsPerturbedSDESolution.integral_norm_sq_sub_eq`,
  `Papers.arxiv_2211_03839.IsPerturbedSDESolution.integral_norm_sq_sub_ode_eq`:
  Itô expectation formulas for $E|X^\varepsilon(t)|^2$ and $E|X^\varepsilon(t) - x(t)|^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Diffusion Frobenius Norm and Coefficient Conditions -/

section Coefficients

variable {n ι : Type*} [Fintype n] [Fintype ι]

/-- Squared Frobenius norm $|\sigma(t, x)|^2 = \sum_{k \in \iota} \|\sigma_k(t, x)\|^2$ of an
$\mathbb{R}^{r \times l}$-valued diffusion coefficient represented by its columns
$\sigma_k(t, x) \in \mathbb{R}^r$. -/
def diffusionNormSq (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) : ℝ :=
  ∑ k : ι, ‖σ k t x‖ ^ 2

/-- Definitional unfolding of `diffusionNormSq`. -/
theorem diffusionNormSq_def (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    diffusionNormSq σ = fun t x ↦ ∑ k : ι, ‖σ k t x‖ ^ 2 := by rfl

/-- Pointwise evaluation of `diffusionNormSq`. -/
@[simp, grind =]
theorem diffusionNormSq_apply (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    diffusionNormSq σ t x = ∑ k : ι, ‖σ k t x‖ ^ 2 := by rfl

/-- Nonnegativity of `diffusionNormSq`. -/
theorem diffusionNormSq_nonneg (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    0 ≤ diffusionNormSq σ t x := by
  rw [diffusionNormSq_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius distance $|\sigma_1(t, x) - \sigma_2(t, y)|^2 =
\sum_{k \in \iota} \|\sigma_{1,k}(t, x) - \sigma_{2,k}(t, y)\|^2$. -/
def diffusionDistSq (σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x y : EuclideanSpace ℝ n) : ℝ :=
  ∑ k : ι, ‖σ₁ k t x - σ₂ k t y‖ ^ 2

/-- Definitional unfolding of `diffusionDistSq`. -/
theorem diffusionDistSq_def (σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) :
    diffusionDistSq σ₁ σ₂ = fun t x y ↦ ∑ k : ι, ‖σ₁ k t x - σ₂ k t y‖ ^ 2 := by rfl

/-- Pointwise evaluation of `diffusionDistSq`. -/
@[simp, grind =]
theorem diffusionDistSq_apply (σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x y : EuclideanSpace ℝ n) :
    diffusionDistSq σ₁ σ₂ t x y = ∑ k : ι, ‖σ₁ k t x - σ₂ k t y‖ ^ 2 := by rfl

/-- Nonnegativity of `diffusionDistSq`. -/
theorem diffusionDistSq_nonneg (σ₁ σ₂ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x y : EuclideanSpace ℝ n) :
    0 ≤ diffusionDistSq σ₁ σ₂ t x y := by
  rw [diffusionDistSq_apply]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Self-distance vanishes: `diffusionDistSq σ σ t x x = 0`. -/
theorem diffusionDistSq_self (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    diffusionDistSq σ σ t x x = 0 := by
  simp [diffusionDistSq_apply]

/-- Linear growth condition (Equation (4), line 154, and line 280):
$|b(t, x)|^2 + |\sigma(t, x)|^2 \le K_T^2 (1 + |x|^2)$ for all $t \in [0, T]$ and
$x \in \mathbb{R}^r$. -/
def HasLinearGrowthCoeff (T : ℝ≥0) (K_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
    ‖b t x‖ ^ 2 + diffusionNormSq σ t x ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2)

/-- Definitional `↔` characterization of `HasLinearGrowthCoeff`. -/
@[simp, grind =]
theorem hasLinearGrowthCoeff_iff {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasLinearGrowthCoeff T K_T b σ ↔
      0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
        ‖b t x‖ ^ 2 + diffusionNormSq σ t x ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) := by rfl

/-- Under `HasLinearGrowthCoeff`, $\|b(t, x)\|^2 \le K_T^2 (1 + \|x\|^2)$ for $t \le T$. -/
theorem HasLinearGrowthCoeff.norm_drift_sq_le {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLinearGrowthCoeff T K_T b σ) {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    ‖b t x‖ ^ 2 ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) :=
  le_trans (le_add_of_nonneg_right (diffusionNormSq_nonneg σ t x)) (h.2 t ht x)

/-- Under `HasLinearGrowthCoeff`, $|\sigma(t, x)|^2 \le K_T^2 (1 + \|x\|^2)$ for $t \le T$. -/
theorem HasLinearGrowthCoeff.diffusionNormSq_le {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLinearGrowthCoeff T K_T b σ) {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    diffusionNormSq σ t x ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) :=
  le_trans (le_add_of_nonneg_left (sq_nonneg ‖b t x‖)) (h.2 t ht x)

/-- Under `HasLinearGrowthCoeff`, Cauchy–Schwarz yields
$\langle x, b(t, x) \rangle \le K_T (1 + \|x\|^2)$ (lines 175–179). -/
theorem HasLinearGrowthCoeff.inner_drift_le {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLinearGrowthCoeff T K_T b σ) {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    ⟪x, b t x⟫_ℝ ≤ K_T * (1 + ‖x‖ ^ 2) := by
  have h1 : ⟪x, b t x⟫_ℝ ≤ ‖x‖ * ‖b t x‖ := real_inner_le_norm x (b t x)
  have h2 : ‖x‖ ^ 2 * ‖b t x‖ ^ 2 ≤ ‖x‖ ^ 2 * (K_T ^ 2 * (1 + ‖x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (h.norm_drift_sq_le ht x) (sq_nonneg ‖x‖)
  have h3 : ‖x‖ ^ 2 * (K_T ^ 2 * (1 + ‖x‖ ^ 2)) ≤ (K_T * (1 + ‖x‖ ^ 2)) ^ 2 := by
    have hle : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith
    calc ‖x‖ ^ 2 * (K_T ^ 2 * (1 + ‖x‖ ^ 2))
        = K_T ^ 2 * (‖x‖ ^ 2 * (1 + ‖x‖ ^ 2)) := by ring
      _ ≤ K_T ^ 2 * ((1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hle (by positivity)) (sq_nonneg K_T)
      _ = (K_T * (1 + ‖x‖ ^ 2)) ^ 2 := by ring
  have h4 : ‖x‖ * ‖b t x‖ ≤ K_T * (1 + ‖x‖ ^ 2) := by
    have hK_nn : 0 ≤ K_T * (1 + ‖x‖ ^ 2) := mul_nonneg h.1 (by positivity)
    rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg x) (norm_nonneg (b t x))),
      ← Real.sqrt_sq hK_nn]
    refine Real.sqrt_le_sqrt ?_
    calc (‖x‖ * ‖b t x‖) ^ 2 = ‖x‖ ^ 2 * ‖b t x‖ ^ 2 := by ring
      _ ≤ (K_T * (1 + ‖x‖ ^ 2)) ^ 2 := h2.trans h3
  exact h1.trans h4

/-- Uniform quadratic Lipschitz condition (Equation (5), line 158):
$|b(t, x) - b(t, y)|^2 + |\sigma(t, x) - \sigma(t, y)|^2 \le L_T^2 |x - y|^2$ for all
$t \in [0, T]$ and $x, y \in \mathbb{R}^r$. -/
def HasUniformLipschitzCoeff (T : ℝ≥0) (L_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ L_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
    ‖b t x - b t y‖ ^ 2 + diffusionDistSq σ σ t x y ≤ L_T ^ 2 * ‖x - y‖ ^ 2

/-- Definitional `↔` characterization of `HasUniformLipschitzCoeff`. -/
@[simp, grind =]
theorem hasUniformLipschitzCoeff_iff {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasUniformLipschitzCoeff T L_T b σ ↔
      0 ≤ L_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
        ‖b t x - b t y‖ ^ 2 + diffusionDistSq σ σ t x y ≤ L_T ^ 2 * ‖x - y‖ ^ 2 := by rfl

/-- Under `HasUniformLipschitzCoeff`, $\|b(t, x) - b(t, y)\|^2 \le L_T^2 \|x - y\|^2$. -/
theorem HasUniformLipschitzCoeff.norm_drift_sub_sq_le {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasUniformLipschitzCoeff T L_T b σ) {t : ℝ≥0} (ht : t ≤ T)
    (x y : EuclideanSpace ℝ n) :
    ‖b t x - b t y‖ ^ 2 ≤ L_T ^ 2 * ‖x - y‖ ^ 2 :=
  le_trans (le_add_of_nonneg_right (diffusionDistSq_nonneg σ σ t x y)) (h.2 t ht x y)

/-- Under `HasUniformLipschitzCoeff`, $\|b(t, x) - b(t, y)\| \le L_T \|x - y\|$. -/
theorem HasUniformLipschitzCoeff.norm_drift_sub_le {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasUniformLipschitzCoeff T L_T b σ) {t : ℝ≥0} (ht : t ≤ T)
    (x y : EuclideanSpace ℝ n) :
    ‖b t x - b t y‖ ≤ L_T * ‖x - y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg h.1 (norm_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  calc ‖b t x - b t y‖ ^ 2 ≤ L_T ^ 2 * ‖x - y‖ ^ 2 := h.norm_drift_sub_sq_le ht x y
    _ = (L_T * ‖x - y‖) ^ 2 := by ring

/-- Under `HasUniformLipschitzCoeff`,
$\langle x - y, b(t, x) - b(t, y) \rangle \le L_T \|x - y\|^2$ (lines 193–199). -/
theorem HasUniformLipschitzCoeff.inner_drift_sub_le {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasUniformLipschitzCoeff T L_T b σ) {t : ℝ≥0} (ht : t ≤ T)
    (x y : EuclideanSpace ℝ n) :
    ⟪x - y, b t x - b t y⟫_ℝ ≤ L_T * ‖x - y‖ ^ 2 := by
  calc ⟪x - y, b t x - b t y⟫_ℝ
      ≤ ‖x - y‖ * ‖b t x - b t y‖ := real_inner_le_norm (x - y) (b t x - b t y)
    _ ≤ ‖x - y‖ * (L_T * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (h.norm_drift_sub_le ht x y) (norm_nonneg _)
    _ = L_T * ‖x - y‖ ^ 2 := by ring

/-- Uniform sum-norm Lipschitz condition (Theorem 4.1, line 277):
$|b(t, x) - b(t, y)| + |\sigma(t, x) - \sigma(t, y)| \le L_T |x - y|$ for all $t \in [0, T]$ and
$x, y \in \mathbb{R}^r$. -/
def HasSumLipschitzCoeff (T : ℝ≥0) (L_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ L_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
    ‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y) ≤ L_T * ‖x - y‖

/-- Definitional `↔` characterization of `HasSumLipschitzCoeff`. -/
@[simp, grind =]
theorem hasSumLipschitzCoeff_iff {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasSumLipschitzCoeff T L_T b σ ↔
      0 ≤ L_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
        ‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y) ≤ L_T * ‖x - y‖ := by rfl

/-- Every `HasSumLipschitzCoeff` coefficient pair satisfies `HasUniformLipschitzCoeff`. -/
theorem HasSumLipschitzCoeff.hasUniformLipschitzCoeff {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasSumLipschitzCoeff T L_T b σ) :
    HasUniformLipschitzCoeff T L_T b σ := by
  refine ⟨h.1, fun t ht x y ↦ ?_⟩
  have hsum := h.2 t ht x y
  have h1 : 0 ≤ ‖b t x - b t y‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (diffusionDistSq σ σ t x y) := Real.sqrt_nonneg _
  have hsq : (‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y)) ^ 2 ≤
      (L_T * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg h1 h2) hsum 2
  have hd : (Real.sqrt (diffusionDistSq σ σ t x y)) ^ 2 = diffusionDistSq σ σ t x y :=
    Real.sq_sqrt (diffusionDistSq_nonneg σ σ t x y)
  nlinarith [mul_nonneg h1 h2]

/-- Dissipativity condition (Equation (11), line 333, and Equation (14), line 443):
$\langle x, b(t, x) \rangle + |\sigma(t, x)|^2 \le K_T^2 (1 + |x|^2)$ for all $t \in [0, T]$ and
$x \in \mathbb{R}^r$. -/
def HasDissipativeCoeff (T : ℝ≥0) (K_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
    ⟪x, b t x⟫_ℝ + diffusionNormSq σ t x ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2)

/-- Definitional `↔` characterization of `HasDissipativeCoeff`. -/
@[simp, grind =]
theorem hasDissipativeCoeff_iff {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasDissipativeCoeff T K_T b σ ↔
      0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
        ⟪x, b t x⟫_ℝ + diffusionNormSq σ t x ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) := by rfl

/-- Under `HasDissipativeCoeff`, $\langle x, b(t, x) \rangle \le K_T^2 (1 + \|x\|^2)$ because
$|\sigma(t, x)|^2 \ge 0$. -/
theorem HasDissipativeCoeff.inner_drift_le {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasDissipativeCoeff T K_T b σ) {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    ⟪x, b t x⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) :=
  le_trans (le_add_of_nonneg_right (diffusionNormSq_nonneg σ t x)) (h.2 t ht x)

/-- Under `HasDissipativeCoeff`, for any $\varepsilon \in \mathbb{R}$ with $\varepsilon^2 \le 2$
(in particular for $\varepsilon \in [0, 1]$),
$2 \langle x, b(t, x) \rangle + \varepsilon^2 |\sigma(t, x)|^2 \le
(2 K_T^2 + \varepsilon^2 K_T^2) (1 + \|x\|^2)$ (lines 384 and 480–482). -/
theorem HasDissipativeCoeff.two_inner_add_eps_sq_diffusion_le {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasDissipativeCoeff T K_T b σ) {ε : ℝ} (hε : ε ^ 2 ≤ 2)
    {t : ℝ≥0} (ht : t ≤ T) (x : EuclideanSpace ℝ n) :
    2 * ⟪x, b t x⟫_ℝ + ε ^ 2 * diffusionNormSq σ t x ≤
      (2 * K_T ^ 2 + ε ^ 2 * K_T ^ 2) * (1 + ‖x‖ ^ 2) := by
  have hdiss := h.2 t ht x
  have hσ_nn := diffusionNormSq_nonneg σ t x
  have h1 : ε ^ 2 * diffusionNormSq σ t x ≤ 2 * diffusionNormSq σ t x :=
    mul_le_mul_of_nonneg_right hε hσ_nn
  have h2 : 0 ≤ ε ^ 2 * K_T ^ 2 * (1 + ‖x‖ ^ 2) := by positivity
  linarith

/-- Dissipativity for differences of the drift coefficient (Equation (15), line 445):
$\langle x - y, b(t, x) - b(t, y) \rangle \le K_T^2 (1 + |x - y|^2)$ for all $t \in [0, T]$ and
$x, y \in \mathbb{R}^r$. -/
def HasDifferenceDissipativeDrift (T : ℝ≥0) (K_T : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ K_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
    ⟪x - y, b t x - b t y⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x - y‖ ^ 2)

/-- Definitional `↔` characterization of `HasDifferenceDissipativeDrift`. -/
@[simp, grind =]
theorem hasDifferenceDissipativeDrift_iff {T : ℝ≥0} {K_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasDifferenceDissipativeDrift T K_T b ↔
      0 ≤ K_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
        ⟪x - y, b t x - b t y⟫_ℝ ≤ K_T ^ 2 * (1 + ‖x - y‖ ^ 2) := by rfl

/-- Local Lipschitz condition on the closed ball of radius $N$ (Equation (12), line 339, and
Equation (16), line 452):
$|b(t, x) - b(t, y)| + |\sigma(t, x) - \sigma(t, y)| \le L_{N, T} |x - y|$ for all $t \in [0, T]$
and $|x| \le N$, $|y| \le N$. -/
def HasLocalLipschitzCoeff (T : ℝ≥0) (N L_NT : ℝ)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) : Prop :=
  0 ≤ L_NT ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
    ‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y) ≤ L_NT * ‖x - y‖

/-- Definitional `↔` characterization of `HasLocalLipschitzCoeff`. -/
@[simp, grind =]
theorem hasLocalLipschitzCoeff_iff {T : ℝ≥0} {N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n} :
    HasLocalLipschitzCoeff T N L_NT b σ ↔
      0 ≤ L_NT ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n, ‖x‖ ≤ N → ‖y‖ ≤ N →
        ‖b t x - b t y‖ + Real.sqrt (diffusionDistSq σ σ t x y) ≤ L_NT * ‖x - y‖ := by rfl

/-- Global sum-Lipschitz continuity implies local Lipschitz continuity on every ball of radius
$N$. -/
theorem HasSumLipschitzCoeff.hasLocalLipschitzCoeff {T : ℝ≥0} {L_T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasSumLipschitzCoeff T L_T b σ) (N : ℝ) :
    HasLocalLipschitzCoeff T N L_T b σ :=
  ⟨h.1, fun t ht x y _ _ ↦ h.2 t ht x y⟩

/-- Under `HasLocalLipschitzCoeff`, $\|b(t, x) - b(t, y)\| \le L_{N,T} \|x - y\|$ on
$\{\|x\| \le N, \|y\| \le N\}$. -/
theorem HasLocalLipschitzCoeff.norm_drift_sub_le {T : ℝ≥0} {N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLocalLipschitzCoeff T N L_NT b σ) {t : ℝ≥0} (ht : t ≤ T)
    {x y : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) :
    ‖b t x - b t y‖ ≤ L_NT * ‖x - y‖ :=
  le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (h.2 t ht x y hx hy)

/-- Under `HasLocalLipschitzCoeff`,
$|\sigma(t, x) - \sigma(t, y)|^2 \le L_{N,T}^2 \|x - y\|^2$ on $\{\|x\| \le N, \|y\| \le N\}$. -/
theorem HasLocalLipschitzCoeff.diffusionDistSq_le {T : ℝ≥0} {N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLocalLipschitzCoeff T N L_NT b σ) {t : ℝ≥0} (ht : t ≤ T)
    {x y : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) :
    diffusionDistSq σ σ t x y ≤ L_NT ^ 2 * ‖x - y‖ ^ 2 := by
  have hsqrt : Real.sqrt (diffusionDistSq σ σ t x y) ≤ L_NT * ‖x - y‖ :=
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h.2 t ht x y hx hy)
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt (diffusionDistSq_nonneg σ σ t x y)] at hsq
  exact hsq.trans_eq (by ring)

/-- Under `HasLocalLipschitzCoeff`,
$\langle x - y, b(t, x) - b(t, y) \rangle \le L_{N,T} \|x - y\|^2$ on
$\{\|x\| \le N, \|y\| \le N\}$. -/
theorem HasLocalLipschitzCoeff.inner_drift_sub_le {T : ℝ≥0} {N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLocalLipschitzCoeff T N L_NT b σ) {t : ℝ≥0} (ht : t ≤ T)
    {x y : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ N) (hy : ‖y‖ ≤ N) :
    ⟪x - y, b t x - b t y⟫_ℝ ≤ L_NT * ‖x - y‖ ^ 2 := by
  calc ⟪x - y, b t x - b t y⟫_ℝ
      ≤ ‖x - y‖ * ‖b t x - b t y‖ := real_inner_le_norm (x - y) (b t x - b t y)
    _ ≤ ‖x - y‖ * (L_NT * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (h.norm_drift_sub_le ht hx hy) (norm_nonneg _)
    _ = L_NT * ‖x - y‖ ^ 2 := by ring

end Coefficients

/-! ### 2. Lemma 2.1: Grönwall's Inequality -/

section Gronwall

private lemma intervalIntegrable_sum_range (f : ℕ → ℝ → ℝ) (a b : ℝ) (k : ℕ)
    (hf : ∀ j, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun s ↦ ∑ j ∈ Finset.range k, f j s) volume a b ∧
      (∫ s in a..b, ∑ j ∈ Finset.range k, f j s) =
        ∑ j ∈ Finset.range k, ∫ s in a..b, f j s := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ⟨ih.1.add (hf k), by rw [intervalIntegral.integral_add ih.1 (hf k), ih.2]⟩

/-- Power-series iteration bound for Grönwall's lemma on $[0, T]$: if $m(t) \le B$ on
$[0, T]$ and $m(t) \le C + \alpha \int_0^t m(s)\,ds$ for all $t \in [0, T]$ with
$\alpha \ge 0$, then for every $k \in \mathbb{N}$ and $t \in [0, T]$,
$m(t) \le C \sum_{j < k} \frac{(\alpha t)^j}{j!} + B \frac{(\alpha t)^k}{k!}$. -/
private lemma gronwall_iter_bound {m : ℝ → ℝ} {T C α B : ℝ}
    (hα : 0 ≤ α)
    (hm_bdd : ∀ t ∈ Set.Icc 0 T, m t ≤ B)
    (hm_int : IntegrableOn m (Set.Icc 0 T) volume)
    (hineq : ∀ t ∈ Set.Icc 0 T, m t ≤ C + α * ∫ s in (0 : ℝ)..t, m s) :
    ∀ (k : ℕ), ∀ t ∈ Set.Icc 0 T,
      m t ≤ C * (∑ j ∈ Finset.range k, (α * t) ^ j / (j.factorial : ℝ)) +
        B * ((α * t) ^ k / (k.factorial : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa using hm_bdd t ht
  | succ k ih =>
    intro t ht
    let P (s : ℝ) : ℝ :=
      C * (∑ j ∈ Finset.range k, (α * s) ^ j / (j.factorial : ℝ)) +
        B * ((α * s) ^ k / (k.factorial : ℝ))
    have hterm_iInt (j : ℕ) :
        IntervalIntegrable (fun s : ℝ ↦ (α * s) ^ j / (j.factorial : ℝ)) volume 0 t :=
      (((continuous_const.mul continuous_id).pow j).div_const _).intervalIntegrable 0 t
    obtain ⟨hsum_iInt, hsum_int_eq⟩ :=
      intervalIntegrable_sum_range (fun j s ↦ (α * s) ^ j / (j.factorial : ℝ)) 0 t k hterm_iInt
    have hP_iInt : IntervalIntegrable P volume 0 t :=
      (hsum_iInt.const_mul C).add ((hterm_iInt k).const_mul B)
    have hm_iInt : IntervalIntegrable m volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
      exact hm_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2))
    have hint_le : (∫ s in (0 : ℝ)..t, m s) ≤ ∫ s in (0 : ℝ)..t, P s := by
      refine intervalIntegral.integral_mono_on ht.1 hm_iInt hP_iInt fun s hs ↦ ?_
      exact ih s ⟨hs.1, hs.2.trans ht.2⟩
    have hpow_int (j : ℕ) :
        (∫ s in (0 : ℝ)..t, (α * s) ^ j / (j.factorial : ℝ)) =
          α ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      have hrew : (fun s : ℝ ↦ (α * s) ^ j / (j.factorial : ℝ)) =
          fun s : ℝ ↦ (α ^ j / (j.factorial : ℝ)) * s ^ j := by
        ext s; rw [mul_pow]; ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp
    have hP_eval : α * (∫ s in (0 : ℝ)..t, P s) =
        C * (∑ j ∈ Finset.range k, (α * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) +
          B * ((α * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
      have hP_int_eq : (∫ s in (0 : ℝ)..t, P s) =
          C * (∑ j ∈ Finset.range k, ∫ s in (0 : ℝ)..t, (α * s) ^ j / (j.factorial : ℝ)) +
            B * (∫ s in (0 : ℝ)..t, (α * s) ^ k / (k.factorial : ℝ)) := by
        dsimp only [P]
        rw [intervalIntegral.integral_add (hsum_iInt.const_mul C) ((hterm_iInt k).const_mul B),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsum_int_eq]
      rw [hP_int_eq]
      simp_rw [hpow_int]
      have hterm (j : ℕ) :
          α * (α ^ j * t ^ (j + 1) / ((j + 1).factorial : ℝ)) =
            (α * t) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        rw [mul_pow, pow_succ']; ring
      rw [mul_add, ← mul_assoc, mul_comm α C, mul_assoc C α, Finset.mul_sum]
      simp_rw [hterm]
      rw [← mul_assoc, mul_comm α B, mul_assoc B α, hterm k]
    have hsum_succ :
        C + C * (∑ j ∈ Finset.range k, (α * t) ^ (j + 1) / ((j + 1).factorial : ℝ)) =
          C * (∑ j ∈ Finset.range (k + 1), (α * t) ^ j / (j.factorial : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      ring
    calc m t ≤ C + α * ∫ s in (0 : ℝ)..t, m s := hineq t ht
      _ ≤ C + α * ∫ s in (0 : ℝ)..t, P s :=
          add_le_add_right (mul_le_mul_of_nonneg_left hint_le hα) C
      _ = C * (∑ j ∈ Finset.range (k + 1), (α * t) ^ j / (j.factorial : ℝ)) +
            B * ((α * t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          rw [hP_eval]; linarith [hsum_succ]

/-- **Lemma 2.1 (`\label{Gronwall-Lemma}`, lines 133–141)**:
Let $m(t)$, $t \in [0, T]$, be a non-negative integrable function satisfying
$$m(t) \le C + \alpha \int_0^t m(s)\,ds, \qquad t \in [0, T],$$
with $\alpha \ge 0$. Then $m(t) \le C e^{\alpha t}$ for all $t \in [0, T]$. -/
theorem gronwall_lemma {m : ℝ → ℝ} {T C α : ℝ}
    (hα : 0 ≤ α)
    (hm_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ m t)
    (hm_int : IntegrableOn m (Set.Icc 0 T) volume)
    (hineq : ∀ t ∈ Set.Icc 0 T, m t ≤ C + α * ∫ s in (0 : ℝ)..t, m s) :
    ∀ t ∈ Set.Icc 0 T, m t ≤ C * Real.exp (α * t) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let B : ℝ := C + α * ∫ s in (0 : ℝ)..T, m s
  have hm_bdd : ∀ u ∈ Set.Icc 0 T, m u ≤ B := by
    intro u hu
    have hint_mono : (∫ s in (0 : ℝ)..u, m s) ≤ ∫ s in (0 : ℝ)..T, m s := by
      rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hT]
      refine setIntegral_mono_set (hm_int.mono_set Set.Ioc_subset_Icc_self) ?_ ?_
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hm_nn s ⟨hs.1.le, hs.2⟩
      · exact Eventually.of_forall (Set.Ioc_subset_Ioc_right hu.2)
    exact (hineq u hu).trans (add_le_add_right (mul_le_mul_of_nonneg_left hint_mono hα) C)
  have hiter (k : ℕ) := gronwall_iter_bound hα hm_bdd hm_int hineq k t ht
  have hsum_exp : HasSum (fun j : ℕ ↦ (α * t) ^ j / (j.factorial : ℝ)) (Real.exp (α * t)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (α * t)
  have hlim1 : Tendsto
      (fun k : ℕ ↦ C * (∑ j ∈ Finset.range k, (α * t) ^ j / (j.factorial : ℝ)))
      atTop (𝓝 (C * Real.exp (α * t))) :=
    hsum_exp.tendsto_sum_nat.const_mul C
  have hlim2 : Tendsto
      (fun k : ℕ ↦ B * ((α * t) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsum_exp.summable.tendsto_atTop_zero.const_mul B
  have hlim : Tendsto
      (fun k : ℕ ↦ C * (∑ j ∈ Finset.range k, (α * t) ^ j / (j.factorial : ℝ)) +
        B * ((α * t) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 (C * Real.exp (α * t))) := by
    simpa using hlim1.add hlim2
  exact ge_of_tendsto' hlim hiter

/-- `ℝ≥0` / `nnvolume` formulation of Lemma 2.1:
if $m : \mathbb{R}_{\ge 0} \to \mathbb{R}$ is integrable on $(0, T]$ and satisfies
$m(t) \le C + \alpha \int_{s \in (0, t]} m(s)\,d\text{nnvolume}$ for all $t \le T$, with
$\alpha \ge 0$, then $m(t) \le C e^{\alpha t}$ for all $t \le T$. -/
theorem gronwall_lemma_Ioc {m : ℝ≥0 → ℝ} {T : ℝ≥0} {C α : ℝ}
    (hα : 0 ≤ α)
    (hm_int : IntegrableOn m (Set.Ioc 0 T) nnvolume)
    (hineq : ∀ t ≤ T, m t ≤ C + α * ∫ s in Set.Ioc 0 t, m s ∂nnvolume) :
    ∀ t ≤ T, m t ≤ C * Real.exp (α * (t : ℝ)) := by
  let mT (s : ℝ≥0) : ℝ := if s ≤ T then m s else 0
  have hmT_eq (t : ℝ≥0) (ht : t ≤ T) :
      ∫ s in Set.Ioc 0 t, mT s ∂nnvolume = ∫ s in Set.Ioc 0 t, m s ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [mT]
    exact ite_eq_left (hs.2.trans ht)
  have hmT_int (S : ℝ≥0) : IntegrableOn mT (Set.Ioc 0 S) nnvolume := by
    have hsub : IntegrableOn m (Set.Iic T) (nnvolume.restrict (Set.Ioc 0 S)) := by
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
      exact hm_int.mono_set fun s hs ↦ ⟨hs.2.1, hs.1⟩
    have hind : IntegrableOn (Set.Iic T |>.indicator m) (Set.Ioc 0 S) nnvolume :=
      (integrable_indicator_iff measurableSet_Iic).mpr hsub
    exact hind.congr_fun (fun s _ ↦ by simp [Set.indicator, mT]) measurableSet_Ioc
  let I (t : ℝ≥0) : ℝ := C + α * ∫ s in Set.Ioc 0 t, mT s ∂nnvolume
  have hI_cont : Continuous I :=
    continuous_const.add
      (continuous_const.mul (continuous_integral_Ioc_of_forall_integrable hmT_int))
  let φ (r : ℝ) : ℝ := I r.toNNReal
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) (T : ℝ)) :=
    (hI_cont.comp continuous_real_toNNReal).continuousOn
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ),
      φ r ≤ C + α * ∫ s in (0 : ℝ)..r, φ s := by
    intro r hr
    let t : ℝ≥0 := r.toNNReal
    have ht_coe : (t : ℝ) = r := Real.coe_toNNReal r hr.1
    have htT : t ≤ T := by rw [← NNReal.coe_le_coe, ht_coe]; exact hr.2
    have hI_int_t : IntegrableOn I (Set.Ioc 0 t) nnvolume :=
      hI_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
    have hm_le_I : (∫ s in Set.Ioc 0 t, mT s ∂nnvolume) ≤ ∫ s in Set.Ioc 0 t, I s ∂nnvolume := by
      rw [hmT_eq t htT]
      refine setIntegral_mono_on (hm_int.mono_set (Set.Ioc_subset_Ioc_right htT)) hI_int_t
        measurableSet_Ioc fun s hs ↦ ?_
      have hsT : s ≤ T := hs.2.trans htT
      dsimp only [I]
      rw [hmT_eq s hsT]
      exact hineq s hsT
    have hconv : ∫ s in Set.Ioc 0 t, I s ∂nnvolume = ∫ s in (0 : ℝ)..r, φ s := by
      rw [← timeMeasure_eq_nnvolume_restrict,
        TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
        intervalIntegral.integral_of_le hr.1, ht_coe]
    calc φ r = C + α * ∫ s in Set.Ioc 0 t, mT s ∂nnvolume := rfl
      _ ≤ C + α * ∫ s in Set.Ioc 0 t, I s ∂nnvolume :=
          add_le_add_right (mul_le_mul_of_nonneg_left hm_le_I hα) C
      _ = C + α * ∫ s in (0 : ℝ)..r, φ s := by rw [hconv]
  intro t ht
  have hIt : φ (t : ℝ) ≤ C * Real.exp (α * ((t : ℝ) - 0)) :=
    TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hα hφ_ineq
      (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  have hm_le_It : m t ≤ φ (t : ℝ) := by
    dsimp only [φ, I]
    rw [Real.toNNReal_coe, hmT_eq t ht]
    exact hineq t ht
  rw [sub_zero] at hIt
  exact hm_le_It.trans hIt

/-- Homogeneous ($C = 0$) specialization of Lemma 2.1 (`\label{Gronwall-Lemma}`, used in
Theorem 4.1 line 315 and Theorem 4.2 line 421):
if $m : \mathbb{R}_{\ge 0} \to \mathbb{R}$ is non-negative and integrable on $(0, T]$ and satisfies
$m(t) \le \alpha \int_{s \in (0, t]} m(s)\,d\text{nnvolume}$ for all $t \le T$ with $\alpha \ge 0$,
then $m(t) = 0$ for all $t \le T$. -/
theorem gronwall_lemma_eq_zero_of_le_mul_integral {m : ℝ≥0 → ℝ} {T : ℝ≥0} {α : ℝ}
    (hα : 0 ≤ α)
    (hm_nn : ∀ t ≤ T, 0 ≤ m t)
    (hm_int : IntegrableOn m (Set.Ioc 0 T) nnvolume)
    (hineq : ∀ t ≤ T, m t ≤ α * ∫ s in Set.Ioc 0 t, m s ∂nnvolume) :
    ∀ t ≤ T, m t = 0 := by
  intro t ht
  have hle := gronwall_lemma_Ioc (C := 0) hα hm_int
    (fun s hs ↦ by simpa only [zero_add] using hineq s hs) t ht
  rw [zero_mul] at hle
  exact le_antisymm hle (hm_nn t ht)

end Gronwall

/-! ### 3. Perturbed SDE Solutions, Unperturbed ODE Solutions, and Itô Energy Identities -/

section Solutions

variable {Ω n ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}

/-- Strong $L^2$ solution of the perturbed stochastic differential equation (Equation (2), lines
115–126):
$$dX^\varepsilon(t) = b(t, X^\varepsilon(t))\,dt + \varepsilon \sigma(t, X^\varepsilon(t))\,dW_t,
  \qquad X^\varepsilon(0) = x_0,$$
meaning that `X` is a vector multi-Brownian Itô process with initial condition `x₀`, drift
`b(s, X(s))`, and channel-`k` diffusion `ε • σ_k(s, X(s))`. -/
def IsPerturbedSDESolution (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) : Prop :=
  IsVectorMultiItoProcess ℱ W P hW X x₀
    (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ ε • σ k s (X s ω))

/-- Definitional unfolding of `IsPerturbedSDESolution`. -/
theorem isPerturbedSDESolution_def (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) (X : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X =
      IsVectorMultiItoProcess ℱ W P hW X x₀
        (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ ε • σ k s (X s ω)) := by rfl

/-- Definitional `↔` characterization of `IsPerturbedSDESolution`. -/
@[simp, grind =]
theorem isPerturbedSDESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X ↔
      IsVectorMultiItoProcess ℱ W P hW X x₀
        (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ ε • σ k s (X s ω)) := by rfl

/-- Underlying `IsVectorMultiItoProcess` of a perturbed SDE solution. -/
theorem IsPerturbedSDESolution.isVectorMultiItoProcess
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X) :
    IsVectorMultiItoProcess ℱ W P hW X x₀
      (fun s ω ↦ b s (X s ω)) (fun k s ω ↦ ε • σ k s (X s ω)) :=
  hX

/-- Coordinatewise `IsMultiItoProcess` of a perturbed SDE solution. -/
theorem IsPerturbedSDESolution.coord
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X) (i : n) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ (X t ω).ofLp i) (fun ω ↦ (x₀ ω).ofLp i)
      (fun s ω ↦ (b s (X s ω)).ofLp i) (fun k s ω ↦ ε * (σ k s (X s ω)).ofLp i) :=
  hX i

/-- Almost-sure integral equation satisfied by each coordinate of a perturbed SDE solution
(lines 123–126). -/
theorem IsPerturbedSDESolution.ae_eq_coord
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X) (t : ℝ≥0) (i : n) :
    (fun ω ↦ (X t ω).ofLp i) =ᵐ[P] fun ω ↦
      (x₀ ω).ofLp i + (∫ s in Set.Ioc 0 t, (b s (X s ω)).ofLp i ∂nnvolume) +
        ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (X s ω')).ofLp i) t ω :=
  (hX.coord i).ae_eq t

/-- Strong $L^2$ solution of the unperturbed differential equation (Equation (1),
lines 110–113):
$$\frac{d}{dt} x(t) = b(t, x(t)), \qquad x(0) = x_0,$$
in integral form $x(t) = x_0 + \int_0^t b(s, x(s))\,ds$ almost surely for all $t \ge 0$. -/
def IsODESolution (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x₀ : Ω → EuclideanSpace ℝ n) (x : ℝ≥0 → Ω → EuclideanSpace ℝ n) : Prop :=
  ∀ i : n,
    StronglyMeasurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i) ∧
    MemLp (fun ω ↦ (x₀ ω).ofLp i) 2 P ∧
    IsStronglyPredictable ℱ (fun t ω ↦ (x t ω).ofLp i) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ (x t ω).ofLp i)) ∧
    (∀ t : ℝ≥0, MemLp (fun ω ↦ (x t ω).ofLp i) 2 P) ∧
    BrownianIntegrable ℱ P (fun s ω ↦ (b s (x s ω)).ofLp i) ∧
    ∀ t : ℝ≥0,
      (fun ω ↦ (x t ω).ofLp i) =ᵐ[P] fun ω ↦
        (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume

/-- Definitional unfolding of `IsODESolution`. -/
theorem isODESolution_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (x₀ : Ω → EuclideanSpace ℝ n) (x : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    IsODESolution ℱ P b x₀ x =
      (∀ i : n,
        StronglyMeasurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i) ∧
        MemLp (fun ω ↦ (x₀ ω).ofLp i) 2 P ∧
        IsStronglyPredictable ℱ (fun t ω ↦ (x t ω).ofLp i) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ (x t ω).ofLp i)) ∧
        (∀ t : ℝ≥0, MemLp (fun ω ↦ (x t ω).ofLp i) 2 P) ∧
        BrownianIntegrable ℱ P (fun s ω ↦ (b s (x s ω)).ofLp i) ∧
        ∀ t : ℝ≥0,
          (fun ω ↦ (x t ω).ofLp i) =ᵐ[P] fun ω ↦
            (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume) := by rfl

/-- Definitional `↔` characterization of `IsODESolution`. -/
@[simp, grind =]
theorem isODESolution_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n} :
    IsODESolution ℱ P b x₀ x ↔
      ∀ i : n,
        StronglyMeasurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i) ∧
        MemLp (fun ω ↦ (x₀ ω).ofLp i) 2 P ∧
        IsStronglyPredictable ℱ (fun t ω ↦ (x t ω).ofLp i) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ (x t ω).ofLp i)) ∧
        (∀ t : ℝ≥0, MemLp (fun ω ↦ (x t ω).ofLp i) 2 P) ∧
        BrownianIntegrable ℱ P (fun s ω ↦ (b s (x s ω)).ofLp i) ∧
        ∀ t : ℝ≥0,
          (fun ω ↦ (x t ω).ofLp i) =ᵐ[P] fun ω ↦
            (x₀ ω).ofLp i + ∫ s in Set.Ioc 0 t, (b s (x s ω)).ofLp i ∂nnvolume := by rfl

/-- Every unperturbed ODE solution `IsODESolution ℱ P b x₀ x` is a vector multi-Brownian Itô
process with zero diffusion. -/
theorem IsODESolution.isVectorMultiItoProcess
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsODESolution ℱ P b x₀ x) :
    IsVectorMultiItoProcess ℱ W P hW x x₀ (fun s ω ↦ b s (x s ω)) 0 := by
  have h0_bi : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) := by
    refine ⟨stronglyMeasurable_zero, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hu0 : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext ⟨t, ω⟩; rfl
    rw [hu0]; exact MemLp.zero
  intro i
  obtain ⟨hx₀_m, hx₀_lp, hx_pred, hx_cont, hx_lp, hb_bi, hx_eq⟩ := hx i
  rw [isMultiItoProcess_iff]
  refine ⟨hx₀_m, hx₀_lp, hx_pred, hx_cont, hx_lp, hb_bi, fun _ ↦ h0_bi, fun t ↦ ?_⟩
  filter_upwards [hx_eq t,
    ae_all_iff.mpr fun k : ι ↦ ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t]
    with ω hxt hI0
  have hsum0 : ∑ k : ι, (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hI0 k
  dsimp only [Pi.zero_apply, WithLp.ofLp_zero]
  rw [hsum0, add_zero]
  exact hxt

/-- Every unperturbed ODE solution `IsODESolution ℱ P b x₀ x` is a perturbed SDE solution with
perturbation parameter $\varepsilon = 0$. -/
theorem IsODESolution.isPerturbedSDESolution_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    {x₀ : Ω → EuclideanSpace ℝ n} {x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hx : IsODESolution ℱ P b x₀ x) :
    IsPerturbedSDESolution ℱ W P hW b σ 0 x₀ x := by
  have h0 : (fun (k : ι) (s : ℝ≥0) (ω : Ω) ↦ (0 : ℝ) • σ k s (x s ω)) = 0 := by
    ext k s ω i; simp
  rw [isPerturbedSDESolution_iff, h0]
  exact hx.isVectorMultiItoProcess hW_cont

/-- If `X` solves the perturbed SDE with parameter `ε` and `x` solves the unperturbed ODE with the
same initial condition `x₀`, then `X - x` is a vector multi-Brownian Itô process with initial
value `0`, drift `b(s, X(s)) - b(s, x(s))`, and diffusion `ε • σ_k(s, X(s))`. -/
theorem IsPerturbedSDESolution.sub_ode_isVectorMultiItoProcess
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n}
    {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx : IsODESolution ℱ P b x₀ x) :
    IsVectorMultiItoProcess ℱ W P hW (X - x) 0
      (fun s ω ↦ b s (X s ω) - b s (x s ω))
      (fun k s ω ↦ ε • σ k s (X s ω)) := by
  convert hX.isVectorMultiItoProcess.sub hW_cont (hx.isVectorMultiItoProcess hW_cont) using 1
  · exact (sub_self x₀).symm
  · ext k s ω i; simp

end Solutions

/-! ### 4. Vector Itô Quadratic Expectation Identities -/

section EnergyIdentities

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}

private lemma dotProduct_one_mulVec_eq_norm_sq [DecidableEq n] (v : EuclideanSpace ℝ n) :
    v.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ v.ofLp) = ‖v‖ ^ 2 := by
  rw [Matrix.one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma dotProduct_one_mulVec_eq_inner [DecidableEq n] (u v : EuclideanSpace ℝ n) :
    u.ofLp ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ v.ofLp) = ⟪u, v⟫_ℝ := by
  rw [Matrix.one_mulVec, PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Vector Itô squared-norm expectation identity**: for any vector $L^2$ multi-Brownian Itô
process $X$ driven by cross-orthogonal continuous filtered Brownian motions,
$$\mathbb{E}[\|X(t)\|^2] - \mathbb{E}[\|X_0\|^2] =
  \int_{s \in (0, t]} \mathbb{E}\!\left[2 \langle X(s), a(s) \rangle
    + \sum_{k \in \iota} \|b_k(s)\|^2\right] ds.$$ -/
theorem integral_norm_sq_isVectorMultiItoProcess_sub_eq
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (t : ℝ≥0) :
    (∫ ω, ‖X t ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (2 * ⟪X s ω, a s ω⟫_ℝ + ∑ k : ι, ‖b k s ω‖ ^ 2) ∂P) ∂nnvolume := by
  classical
  have h := hX.integral_quadForm_const_sub_eq hW_cont hW_orth Matrix.isSymm_one t
  simp_rw [dotProduct_one_mulVec_eq_norm_sq, dotProduct_one_mulVec_eq_inner] at h
  exact h

/-- Integrability of the second moment $s \mapsto \mathbb{E}[\|X(s)\|^2]$ on $(0, T]$ with respect
to `nnvolume` for any vector $L^2$ multi-Brownian Itô process $X$. -/
theorem integrableOn_integral_norm_sq_isVectorMultiItoProcess
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n} {X₀ : Ω → EuclideanSpace ℝ n}
    {a : ℝ≥0 → Ω → EuclideanSpace ℝ n} {b : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsVectorMultiItoProcess ℱ W P hW X X₀ a b) (T : ℝ≥0) :
    IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖X s ω‖ ^ 2 ∂P) (Set.Ioc 0 T) nnvolume := by
  have hlp := hX.memLp_timeMeasure hW_cont T
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
  exact hint.integral_prod_left

/-- **Itô expectation identity for a perturbed SDE solution** (lines 172–174 and 470–472):
$$\mathbb{E}[\|X^\varepsilon(t)\|^2] - \mathbb{E}[\|x_0\|^2] =
  \int_{s \in (0, t]} \mathbb{E}\!\left[2 \langle X^\varepsilon(s), b(s, X^\varepsilon(s)) \rangle
    + \varepsilon^2 |\sigma(s, X^\varepsilon(s))|^2\right] ds.$$ -/
theorem IsPerturbedSDESolution.integral_norm_sq_sub_eq
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X) (t : ℝ≥0) :
    (∫ ω, ‖X t ω‖ ^ 2 ∂P) - (∫ ω, ‖x₀ ω‖ ^ 2 ∂P) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (2 * ⟪X s ω, b s (X s ω)⟫_ℝ + ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P)
        ∂nnvolume := by
  rw [integral_norm_sq_isVectorMultiItoProcess_sub_eq hW_cont hW_orth hX.isVectorMultiItoProcess t]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [diffusionNormSq_apply]
  have hsum : (∑ k : ι, ‖ε • σ k s (X s ω)‖ ^ 2) = ε ^ 2 * ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum]

/-- **Itô expectation identity for the difference $X^\varepsilon(t) - x(t)$** between the
perturbed SDE solution and the unperturbed ODE solution (lines 192–194 and 494–496):
$$\mathbb{E}[\|X^\varepsilon(t) - x(t)\|^2] =
  \int_{s \in (0, t]} \mathbb{E}\!\left[
    2 \langle X^\varepsilon(s) - x(s), b(s, X^\varepsilon(s)) - b(s, x(s)) \rangle
    + \varepsilon^2 |\sigma(s, X^\varepsilon(s))|^2\right] ds.$$ -/
theorem IsPerturbedSDESolution.integral_norm_sq_sub_ode_eq
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} {X x : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX : IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X)
    (hx : IsODESolution ℱ P b x₀ x) (t : ℝ≥0) :
    (∫ ω, ‖X t ω - x t ω‖ ^ 2 ∂P) =
      ∫ s in Set.Ioc 0 t,
        (∫ ω, (2 * ⟪X s ω - x s ω, b s (X s ω) - b s (x s ω)⟫_ℝ +
          ε ^ 2 * diffusionNormSq σ s (X s ω)) ∂P) ∂nnvolume := by
  have hdiff := hX.sub_ode_isVectorMultiItoProcess hW_cont hx
  have h := integral_norm_sq_isVectorMultiItoProcess_sub_eq hW_cont hW_orth hdiff t
  simp only [Pi.sub_apply, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, integral_zero, sub_zero] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [diffusionNormSq_apply]
  have hsum : (∑ k : ι, ‖ε • σ k s (X s ω)‖ ^ 2) = ε ^ 2 * ∑ k : ι, ‖σ k s (X s ω)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hsum]

end EnergyIdentities

end Papers.arxiv_2211_03839

end
end
