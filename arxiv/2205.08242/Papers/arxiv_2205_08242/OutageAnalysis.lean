module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaqib Bulla, Shahid M Shah, "Outage
   Analysis of Energy Efficiency in a Finite-Element-IRS Aided Communication System",
   arXiv:2205.08242 (v1), https://arxiv.org/abs/2205.08242. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08242.Optimization
public import Papers.arxiv_2205_08242.ProductMoments
public import Papers.arxiv_2205_08242.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.Sum
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Outage Probability of Energy Efficiency for LOS Rician and Non-LOS Rayleigh IRS Channels

This module formalizes Section III-A ("Case 1: LOS channels between $T_X$-IRS and IRS-$R_X$") and
Section III-B ("Case 2: Non-LOS channels between $T_X$-IRS and IRS-$R_X$"), building on the
single-link Rician/Rayleigh envelope densities and product moments in `ProductMoments`, together
with the end-to-end integration connecting Section II (`SystemModel`), Section III, and Section IV
(`Optimization`), of Aaqib Bulla and Shahid M. Shah, *Outage Analysis of Energy Efficiency in a
Finite-Element-IRS Aided Communication System*, arXiv:2205.08242v1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_08242.losShapeA`, `Papers.arxiv_2205_08242.losScaleB`,
  `Papers.arxiv_2205_08242.laguerreGammaPDF`, `Papers.arxiv_2205_08242.losOutageApprox`,
  `Papers.arxiv_2205_08242.integral_laguerreGammaPDF_eq_lowerIncompleteGamma_div`,
  `Papers.arxiv_2205_08242.los_ee_outage_eq_lowerIncompleteGamma_div`,
  `Papers.arxiv_2205_08242.los_ee_outage_eq_lowerIncompleteGamma_div_sqrt`, and
  `Papers.arxiv_2205_08242.los_ee_outage_sqrt_outageThresholdQ`: Laguerre-series Gamma shape
  $a = N [E(x_i)]^2 / \mathrm{Var}(x_i)$, scale $b = \mathrm{Var}(x_i) / E(x_i)$, density
  $f_X(x)$, and closed-form energy-efficiency outage probability
  $P(X^2 < Q) = P(X < \sqrt{Q}) = F_X(\sqrt{Q}) = \gamma(a, \sqrt{Q}/b) / \Gamma(a)$ under the
  moment-matched Laguerre Gamma surrogate law for LOS Rician channels.
* `Papers.arxiv_2205_08242.cltGaussianCDF` and
  `Papers.arxiv_2205_08242.losCLTOutageApprox`: Large-$N$ central limit theorem Gaussian CDF and
  error-function outage probability approximation for LOS channels.
* `Papers.arxiv_2205_08242.nlosProductMean`, `Papers.arxiv_2205_08242.nlosProductVar`,
  `Papers.arxiv_2205_08242.nlosShapeK`, `Papers.arxiv_2205_08242.nlosScaleTheta`,
  `Papers.arxiv_2205_08242.nlos_moment_matching_iff`, and
  `Papers.arxiv_2205_08242.cdf_nlos_single_element`: Unique solution
  $k = \pi^2 / (16 - \pi^2)$, $\theta = (16 - \pi^2) / (4\pi)$ of the Gamma moment-matching system
  $k\theta = \pi/4$, $k\theta^2 = 1 - \pi^2/16$ for Non-LOS Rayleigh channel products.
* `Papers.arxiv_2205_08242.nlosOutageApprox`,
  `Papers.arxiv_2205_08242.nlos_ee_outage_eq_lowerIncompleteGamma_div`,
  `Papers.arxiv_2205_08242.nlos_ee_outage_sqrt_outageThresholdQ`,
  `Papers.arxiv_2205_08242.exists_nlos_gamma_sum_outage_model`, and
  `Papers.arxiv_2205_08242.nlosCLTOutageApprox`: Closed-form Gamma-sum outage probability formula
  for assumed moment-matched i.i.d. Gamma surrogates, joint non-vacuity witness on the $N$-fold
  product space, and large-$N$ CLT approximation for Non-LOS Rayleigh channels.
* `Papers.arxiv_2205_08242.sqrt_outageThresholdQ_eq_mul_innerFunctionH`,
  `Papers.arxiv_2205_08242.losOutageApprox_outageThresholdQ_eq_objectiveFunctionF`,
  `Papers.arxiv_2205_08242.nlosOutageApprox_outageThresholdQ_eq_objectiveFunctionF`,
  `Papers.arxiv_2205_08242.existsUnique_isMinOn_losOutageApprox_Ioc`,
  `Papers.arxiv_2205_08242.existsUnique_isMinOn_nlosOutageApprox_Ioc`, and
  `Papers.arxiv_2205_08242.strictAntiOn_gammaRateOutageApprox_Ioi`: End-to-end bridge connecting
  the Section II threshold $Q$, the Section III LOS/NLOS outage probabilities, and the Section IV
  optimal transmit power $\omega^*$, contrasted with the strictly decreasing transmit-power profile
  of the conventional rate outage probability.

## Source correspondence

* Section III-A ("Case 1: LOS channels between $T_X$-IRS and IRS-$R_X$", lines 253–283):
  * Theorem 1 and Equations (11)–(13) (lines 253–273): `losShapeA`, `losScaleB`,
    `losShapeA_mul_losScaleB`, `losShapeA_mul_losScaleB_sq`, `integral_fin_sum_eq_mul_mean`,
    `variance_fin_sum_eq_mul_variance`, `sq_integral_fin_sum_div_variance_eq_losShapeA`,
    `variance_fin_sum_div_integral_eq_losScaleB`, `laguerreGammaPDF`,
    `laguerreGammaPDF_eq_gammaPDFReal`, `losOutageApprox`,
    `integral_laguerreGammaPDF_eq_lowerIncompleteGamma_div`,
    `los_ee_outage_eq_lowerIncompleteGamma_div`,
    `los_ee_outage_eq_lowerIncompleteGamma_div_sqrt`, `los_ee_outage_sqrt_outageThresholdQ`.
  * Section III-A-1, Equations (14)–(15) (lines 274–283): `cltGaussianCDF`,
    `cltGaussianCDF_eq_erf`, `cltGaussianCDF_eq_cdf_gaussianReal`, `losCLTOutageApprox`,
    `losCLTOutageApprox_eq_erf`.
* Section III-B ("Case 2: Non-LOS channels between $T_X$-IRS and IRS-$R_X$", lines 291–322):
  * Theorem 2 and Equations (17), (19), (20) (lines 291–316): `nlosProductMean`,
    `nlosProductVar`, `nlosShapeK`, `nlosScaleTheta`, `nlosShapeK_mul_nlosScaleTheta`,
    `nlosShapeK_mul_nlosScaleTheta_sq`, `nlos_moment_matching_iff`, `cdf_nlos_single_element`,
    `nlosOutageApprox`, `nlosOutageApprox_eq_losOutageApprox`,
    `nlos_ee_outage_eq_lowerIncompleteGamma_div`, `nlos_ee_outage_sqrt_outageThresholdQ`,
    `exists_nlos_gamma_sum_outage_model`.
  * Section III-B-1, Equation (21) (lines 317–322): `nlosCLTOutageApprox`,
    `nlosCLTOutageApprox_eq_losCLTOutageApprox`, `nlosCLTOutageApprox_eq_erf`.
* End-to-end integration across Sections II, III, and IV (lines 217–235 and 344–387):
  `outageThresholdQ_eq_mul_sq_innerFunctionH`, `sqrt_outageThresholdQ_eq_mul_innerFunctionH`,
  `outerFunctionG_sqrt_outageThresholdQ_eq_objectiveFunctionF`,
  `losOutageApprox_outageThresholdQ_eq_objectiveFunctionF`, `outerFunctionG_add_one_sub`,
  `outerFunctionG_add_one_ne`, `nlosOutageApprox_outageThresholdQ_eq_objectiveFunctionF`,
  `existsUnique_isMinOn_losOutageApprox_Ioo`, `existsUnique_isMinOn_losOutageApprox_Ioc`,
  `existsUnique_isMinOn_nlosOutageApprox_Ioo`, `existsUnique_isMinOn_nlosOutageApprox_Ioc`,
  `rateOutageThresholdQ`, `gammaRateOutageApprox`, `strictAntiOn_gammaRateOutageApprox_Ioi`,
  `isMinOn_and_unique_gammaRateOutageApprox_Ioc`.

## Formalization notes

* **Gamma-surrogate modeling in Theorems 1 and 2**: In the source paper (`Outage_IRS_EE.tex`,
  lines 253–273 and 291–316), Theorems 1 and 2 obtain closed-form outage expressions by
  approximating the cascaded fading sum $X = \sum_{i=1}^N \alpha_i \beta_i$ with a moment-matched
  Gamma distribution — the first-term Laguerre Gamma approximation in Case 1 (LOS Rician) and
  i.i.d. moment-matched $\mathrm{Gamma}(k, \theta)$ summands in Case 2 (Non-LOS Rayleigh) — with
  approximation accuracy validated empirically by Monte-Carlo simulations in Section V rather than
  by an analytical Gamma-approximation error bound. Accordingly,
  `los_ee_outage_eq_lowerIncompleteGamma_div`, `los_ee_outage_sqrt_outageThresholdQ` (Theorem 1),
  `nlos_ee_outage_eq_lowerIncompleteGamma_div`, and `nlos_ee_outage_sqrt_outageThresholdQ`
  (Theorem 2) prove exact Gamma CDF identities for assumed Gamma-distributed surrogates
  (`HasLaw ... (gammaMeasure ...)`), rather than proving approximation error bounds for true
  Rician or Rayleigh product sums. Exact Rician/Rayleigh product densities and moments are proved
  in `ProductPDFs` and `ProductMoments`, and analytical $O(1/\sqrt{N})$ Berry–Esseen error bounds
  for the true i.i.d. product sums are proved in `BerryEsseen`.
* In Section IV (line 350), the parameter mapping for Case 1 writes $\varphi = a + 1, \lambda = b$,
  whereas Theorem 1 (Equation 11, line 256, and Equation 13, line 271) derives the Case 1 outage
  probability with shape parameter $\varphi = a = N [E(x_i)]^2 / \mathrm{Var}(x_i)$ and scale
  $\lambda = b = \mathrm{Var}(x_i) / E(x_i)$. The two incomplete-gamma ratios differ by the strictly
  positive term $(x/b)^a e^{-x/b} / \Gamma(a+1)$ (`outerFunctionG_add_one_sub`,
  `outerFunctionG_add_one_ne`), but because the unique critical point $\omega^*$ of the inner
  function $h(\omega)$ depends only on $k = \eta_{\mathrm{th}}$ and $c = P_c + P_{\mathrm{IRS}}$,
  both $\varphi = a$ and $\varphi = a + 1$ attain their unique global minimum at the same optimal
  transmit power $\omega^*$.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08242

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped BigOperators Real NNReal

/-! ### Laguerre-Series Gamma Approximation and Outage Probability for LOS Channels -/

/-- Laguerre-series Gamma shape parameter $a = \frac{N [E(x_i)]^2}{\mathrm{Var}(x_i)}$ for the sum
$X = \sum_{i=1}^N x_i$ of $N$ i.i.d. cascaded Rician amplitude products. -/
def losShapeA (N : ℕ) (μ₁ σ₁_sq : ℝ) : ℝ := (N : ℝ) * μ₁ ^ 2 / σ₁_sq

/-- Definitional expansion of `losShapeA`. -/
theorem losShapeA_def (N : ℕ) (μ₁ σ₁_sq : ℝ) :
    losShapeA N μ₁ σ₁_sq = (N : ℝ) * μ₁ ^ 2 / σ₁_sq := by rfl

/-- For $N \ge 1$, $\mu_1 > 0$, and $\sigma_1^2 > 0$, the shape parameter $a$ is strictly
positive. -/
theorem losShapeA_pos {N : ℕ} {μ₁ σ₁_sq : ℝ} (hN : 1 ≤ N) (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq) :
    0 < losShapeA N μ₁ σ₁_sq := by
  rw [losShapeA]; have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity

/-- Laguerre-series Gamma scale parameter $b = \frac{\mathrm{Var}(x_i)}{E(x_i)}$ for the sum
$X = \sum_{i=1}^N x_i$ of $N$ i.i.d. cascaded Rician amplitude products. -/
def losScaleB (μ₁ σ₁_sq : ℝ) : ℝ := σ₁_sq / μ₁

/-- Definitional expansion of `losScaleB`. -/
theorem losScaleB_def (μ₁ σ₁_sq : ℝ) : losScaleB μ₁ σ₁_sq = σ₁_sq / μ₁ := by rfl

/-- For $\mu_1 > 0$ and $\sigma_1^2 > 0$, the scale parameter $b$ is strictly positive. -/
theorem losScaleB_pos {μ₁ σ₁_sq : ℝ} (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq) : 0 < losScaleB μ₁ σ₁_sq :=
  div_pos hσ hμ

/-- Moment-matching mean identity $a \cdot b = N \mu_1$. -/
theorem losShapeA_mul_losScaleB (N : ℕ) {μ₁ σ₁_sq : ℝ} (hμ : μ₁ ≠ 0) (hσ : σ₁_sq ≠ 0) :
    losShapeA N μ₁ σ₁_sq * losScaleB μ₁ σ₁_sq = (N : ℝ) * μ₁ := by
  rw [losShapeA, losScaleB]; field_simp [hμ, hσ]

/-- Moment-matching variance identity $a \cdot b^2 = N \sigma_1^2$. -/
theorem losShapeA_mul_losScaleB_sq (N : ℕ) {μ₁ σ₁_sq : ℝ} (hμ : μ₁ ≠ 0) (hσ : σ₁_sq ≠ 0) :
    losShapeA N μ₁ σ₁_sq * losScaleB μ₁ σ₁_sq ^ 2 = (N : ℝ) * σ₁_sq := by
  rw [losShapeA, losScaleB]; field_simp [hμ, hσ]

/-- By linearity of expectation, the sum $X = \sum_{i=1}^N x_i$ of $N$ integrable random variables
with common mean $E(x_i) = \mu_1$ has mean $E(X) = N \mu_1$. -/
theorem integral_fin_sum_eq_mul_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {x : Fin N → Ω → ℝ} {μ₁ : ℝ} (hint : ∀ i : Fin N, Integrable (x i) P)
    (hmean : ∀ i : Fin N, ∫ ω, x i ω ∂P = μ₁) :
    ∫ ω, (∑ i : Fin N, x i ω) ∂P = (N : ℝ) * μ₁ := by
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]; simp [hmean]

/-- For $N$ pairwise independent square-integrable random variables $x_i$ with common variance
$\mathrm{Var}(x_i) = \sigma_1^2$, the sum $X = \sum_{i=1}^N x_i$ has variance
$\mathrm{Var}(X) = N \sigma_1^2$. -/
theorem variance_fin_sum_eq_mul_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {x : Fin N → Ω → ℝ} {σ₁_sq : ℝ} (hLp : ∀ i : Fin N, MemLp (x i) 2 P)
    (hindep : Set.Pairwise (↑(Finset.univ : Finset (Fin N))) fun i j ↦ x i ⟂ᵢ[P] x j)
    (hvar : ∀ i : Fin N, ProbabilityTheory.variance (x i) P = σ₁_sq) :
    ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin N, x i ω) P = (N : ℝ) * σ₁_sq := by
  have hfun : (fun ω ↦ ∑ i : Fin N, x i ω) = ∑ i ∈ (Finset.univ : Finset (Fin N)), x i :=
    funext fun ω ↦ (Finset.sum_apply ω Finset.univ x).symm
  rw [hfun, ProbabilityTheory.IndepFun.variance_sum (fun i _ ↦ hLp i) hindep]; simp [hvar]

/-- For $N \ge 1$ pairwise independent square-integrable random variables $x_i$ on a probability
space with common mean $\mu_1$ and variance $\sigma_1^2$, the ratio $[E(X)]^2 / \mathrm{Var}(X)$ of
their sum $X = \sum_{i=1}^N x_i$ equals `losShapeA N μ₁ σ₁_sq`. -/
theorem sq_integral_fin_sum_div_variance_eq_losShapeA {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {x : Fin N → Ω → ℝ} {μ₁ σ₁_sq : ℝ}
    (hN : 1 ≤ N) (hLp : ∀ i : Fin N, MemLp (x i) 2 P)
    (hindep : Set.Pairwise (↑(Finset.univ : Finset (Fin N))) fun i j ↦ x i ⟂ᵢ[P] x j)
    (hmean : ∀ i : Fin N, ∫ ω, x i ω ∂P = μ₁)
    (hvar : ∀ i : Fin N, ProbabilityTheory.variance (x i) P = σ₁_sq) :
    (∫ ω, (∑ i : Fin N, x i ω) ∂P) ^ 2 /
        ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin N, x i ω) P =
      losShapeA N μ₁ σ₁_sq := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_fin_sum_eq_mul_mean (fun i ↦ (hLp i).integrable one_le_two) hmean,
    variance_fin_sum_eq_mul_variance hLp hindep hvar, losShapeA]
  calc ((N : ℝ) * μ₁) ^ 2 / ((N : ℝ) * σ₁_sq)
      = ((N : ℝ) * ((N : ℝ) * μ₁ ^ 2)) / ((N : ℝ) * σ₁_sq) := by ring
    _ = (N : ℝ) * μ₁ ^ 2 / σ₁_sq := mul_div_mul_left _ _ hN_ne

/-- For $N \ge 1$ pairwise independent square-integrable random variables $x_i$ on a probability
space with common mean $\mu_1$ and variance $\sigma_1^2$, the ratio $\mathrm{Var}(X) / E(X)$ of
their sum $X = \sum_{i=1}^N x_i$ equals `losScaleB μ₁ σ₁_sq`. -/
theorem variance_fin_sum_div_integral_eq_losScaleB {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} {x : Fin N → Ω → ℝ} {μ₁ σ₁_sq : ℝ}
    (hN : 1 ≤ N) (hLp : ∀ i : Fin N, MemLp (x i) 2 P)
    (hindep : Set.Pairwise (↑(Finset.univ : Finset (Fin N))) fun i j ↦ x i ⟂ᵢ[P] x j)
    (hmean : ∀ i : Fin N, ∫ ω, x i ω ∂P = μ₁)
    (hvar : ∀ i : Fin N, ProbabilityTheory.variance (x i) P = σ₁_sq) :
    ProbabilityTheory.variance (fun ω ↦ ∑ i : Fin N, x i ω) P /
        (∫ ω, (∑ i : Fin N, x i ω) ∂P) =
      losScaleB μ₁ σ₁_sq := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_fin_sum_eq_mul_mean (fun i ↦ (hLp i).integrable one_le_two) hmean,
    variance_fin_sum_eq_mul_variance hLp hindep hvar, losScaleB, mul_div_mul_left _ _ hN_ne]

/-- First-term Laguerre-series Gamma probability density function
$f_X(x) = \frac{x^{a - 1}}{b^a \Gamma(a)} \exp\left(-\frac{x}{b}\right)$ for $x \ge 0$ (and $0$ for
$x < 0$), with shape parameter $a$ and scale parameter $b$. -/
def laguerreGammaPDF (a b x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (a - 1) / (b ^ a * Real.Gamma a) * Real.exp (-(x / b)) else 0

/-- Definitional expansion of `laguerreGammaPDF`. -/
theorem laguerreGammaPDF_def (a b x : ℝ) :
    laguerreGammaPDF a b x =
      if 0 ≤ x then x ^ (a - 1) / (b ^ a * Real.Gamma a) * Real.exp (-(x / b)) else 0 := by rfl

/-- Evaluation of `laguerreGammaPDF` on $[0, \infty)$. -/
theorem laguerreGammaPDF_of_nonneg {a b x : ℝ} (hx : 0 ≤ x) :
    laguerreGammaPDF a b x = x ^ (a - 1) / (b ^ a * Real.Gamma a) * Real.exp (-(x / b)) := by
  rw [laguerreGammaPDF]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `laguerreGammaPDF` vanishes on $(-\infty, 0)$. -/
@[simp, grind =]
theorem laguerreGammaPDF_of_neg {a b x : ℝ} (hx : x < 0) : laguerreGammaPDF a b x = 0 := by
  rw [laguerreGammaPDF]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- For $a > 0$ and $b > 0$, `laguerreGammaPDF a b` coincides with Mathlib's `gammaPDFReal a b⁻¹`
with shape $a$ and rate $r = b^{-1}$. -/
theorem laguerreGammaPDF_eq_gammaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    laguerreGammaPDF a b x = ProbabilityTheory.gammaPDFReal a b⁻¹ x := by
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hba : b ^ a ≠ 0 := (Real.rpow_pos_of_pos hb a).ne'
  rw [laguerreGammaPDF, ProbabilityTheory.gammaPDFReal]
  split_ifs
  · rw [Real.inv_rpow hb.le, inv_mul_eq_div]; field_simp [hGa, hba]
  · rfl

/-- Closed-form Laguerre-Gamma approximation
$P_{\mathrm{out}}(\eta_{\mathrm{th}}) =
\frac{1}{\Gamma(a)}\gamma\left(a, \frac{1}{b}\sqrt{Q}\right)$
for the energy-efficiency outage probability of an $N$-element IRS system over LOS Rician
channels. -/
def losOutageApprox (N : ℕ) (μ₁ σ₁_sq Q : ℝ) : ℝ :=
  (1 / Real.Gamma (losShapeA N μ₁ σ₁_sq)) *
    TauCeti.lowerIncompleteGamma (losShapeA N μ₁ σ₁_sq) ((1 / losScaleB μ₁ σ₁_sq) * √Q)

/-- Definitional expansion of `losOutageApprox`. -/
theorem losOutageApprox_def (N : ℕ) (μ₁ σ₁_sq Q : ℝ) :
    losOutageApprox N μ₁ σ₁_sq Q =
      (1 / Real.Gamma (losShapeA N μ₁ σ₁_sq)) *
        TauCeti.lowerIncompleteGamma (losShapeA N μ₁ σ₁_sq) ((1 / losScaleB μ₁ σ₁_sq) * √Q) := by
  rfl

/-- `losOutageApprox` equals the outer Gamma cumulative distribution function `outerFunctionG`
evaluated at shape $a = \mathrm{losShapeA}\;N\;\mu_1\;\sigma_1^2$, scale
$b = \mathrm{losScaleB}\;\mu_1\;\sigma_1^2$, and argument $\sqrt{Q}$. -/
theorem losOutageApprox_eq_outerFunctionG (N : ℕ) (μ₁ σ₁_sq Q : ℝ) :
    losOutageApprox N μ₁ σ₁_sq Q =
      outerFunctionG (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq) (√Q) := by
  rw [losOutageApprox, outerFunctionG_def, one_div_mul_eq_div, one_div_mul_eq_div]

/-- Integrating the Laguerre-series Gamma density `laguerreGammaPDF a b` from $0$ to $x \ge 0$
yields $\frac{1}{\Gamma(a)}\gamma\left(a, \frac{1}{b} x\right)$. -/
theorem integral_laguerreGammaPDF_eq_lowerIncompleteGamma_div {a b x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, laguerreGammaPDF a b t =
      (1 / Real.Gamma a) * TauCeti.lowerIncompleteGamma a ((1 / b) * x) := by
  have hr : 0 < b⁻¹ := inv_pos.mpr hb
  rw [funext (laguerreGammaPDF_eq_gammaPDFReal ha hb), intervalIntegral.integral_of_le hx]
  have hmass :=
    TauCeti.Probability.measureReal_withDensity_ofReal (μ := volume) (s := Ioc 0 x)
      (ae_of_all _ (ProbabilityTheory.gammaPDFReal_nonneg ha hr)) measurableSet_Ioc
      (TauCeti.Probability.integrable_gammaPDFReal ha hr).integrableOn.aemeasurable
  rw [← TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal] at hmass
  rw [← hmass, TauCeti.Probability.measureReal_Ioc_gammaMeasure ha hr hx,
    mul_zero, TauCeti.regularizedGamma_eq_zero_of_nonpos_right a le_rfl, sub_zero,
    TauCeti.regularizedGamma_eq_div, one_div, one_div, div_eq_inv_mul]

private theorem ae_nonneg_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∀ᵐ y ∂ProbabilityTheory.gammaMeasure a r, 0 ≤ y := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure a r) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have hreal : (ProbabilityTheory.gammaMeasure a r).real (Iic 0) = 0 := by
    rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_gammaMeasure_eq ha hr,
      mul_zero, TauCeti.regularizedGamma_eq_zero_of_nonpos_right a le_rfl]
  have hzero : ProbabilityTheory.gammaMeasure a r (Iic 0) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  have hlt : ProbabilityTheory.gammaMeasure a r {y : ℝ | ¬(0 ≤ y)} = 0 :=
    measure_mono_null (fun _ hy ↦ le_of_lt (not_le.mp hy)) hzero
  exact ae_iff.mpr hlt

private theorem measureReal_sq_lt_eq_lt_sqrt_of_hasLaw_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a r Q : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hQ : 0 ≤ Q)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gammaMeasure a r) P) :
    P.real {ω | X ω ^ 2 < Q} = P.real {ω | X ω < √Q} := by
  have hmeas_sq : MeasurableSet {y : ℝ | y ^ 2 < Q} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [hX.measureReal_eq hmeas_sq, hX.measureReal_eq (p := fun y : ℝ ↦ y < √Q) measurableSet_Iio]
  refine measureReal_congr ?_
  filter_upwards [ae_nonneg_gammaMeasure ha hr] with y hy
  exact ⟨Real.lt_sqrt_of_sq_lt, fun h ↦ by
    calc y ^ 2 < (√Q) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg hy, abs_of_nonneg (Real.sqrt_nonneg Q)]; exact h)
      _ = Q := Real.sq_sqrt hQ⟩

/-- Energy-efficiency outage probability formula for LOS Rician channels under the Laguerre-series
Gamma surrogate law: for $N \ge 1$, $\mu_1 > 0$, $\sigma_1^2 > 0$, $x \ge 0$, and any random
variable $X$ assumed to follow the moment-matched Gamma law with shape
$a = \mathrm{losShapeA}\;N\;\mu_1\;\sigma_1^2$ and rate
$b^{-1} = (\mathrm{losScaleB}\;\mu_1\;\sigma_1^2)^{-1}$, $X$ matches the exact sum mean $N\mu_1$
and sum variance $N\sigma_1^2$, and its outage probability $P(X < x)$ equals
$F_X(x) = \int_0^x f_X(t)\,dt = \frac{1}{\Gamma(a)}\gamma\left(a, \frac{1}{b} x\right)$.
Note that this proves an exact Gamma CDF identity for the moment-matched Gamma surrogate rather
than an analytical approximation error bound for true Rician product sums. -/
theorem los_ee_outage_eq_lowerIncompleteGamma_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {μ₁ σ₁_sq x : ℝ} {X : Ω → ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq) (hx : 0 ≤ x)
    (hX : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gammaMeasure (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq)⁻¹) P) :
    (∫ ω, X ω ∂P = (N : ℝ) * μ₁) ∧
      (ProbabilityTheory.variance X P = (N : ℝ) * σ₁_sq) ∧
      (P.real {ω | X ω < x} = ProbabilityTheory.cdf (P.map X) x) ∧
      (ProbabilityTheory.cdf (P.map X) x =
        ∫ t in (0 : ℝ)..x, laguerreGammaPDF (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq) t) ∧
      (∫ t in (0 : ℝ)..x, laguerreGammaPDF (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq) t =
        (1 / Real.Gamma (losShapeA N μ₁ σ₁_sq)) *
          TauCeti.lowerIncompleteGamma (losShapeA N μ₁ σ₁_sq) ((1 / losScaleB μ₁ σ₁_sq) * x)) := by
  have ha : 0 < losShapeA N μ₁ σ₁_sq := losShapeA_pos hN hμ hσ
  have hb : 0 < losScaleB μ₁ σ₁_sq := losScaleB_pos hμ hσ
  have hr : 0 < (losScaleB μ₁ σ₁_sq)⁻¹ := inv_pos.mpr hb
  let _ : IsProbabilityMeasure
      (ProbabilityTheory.gammaMeasure (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq)⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha hr
  have hint := integral_laguerreGammaPDF_eq_lowerIncompleteGamma_div ha hb hx
  refine ⟨?_, ?_, ?_, ?_, hint⟩
  · have hmap := integral_map hX.aemeasurable (aestronglyMeasurable_id (μ := P.map X))
    simp only [id_eq] at hmap
    rw [← hmap, hX.map_eq, TauCeti.Probability.integral_id_gammaMeasure ha hr, div_inv_eq_mul,
      losShapeA_mul_losScaleB N hμ.ne' hσ.ne']
  · rw [← ProbabilityTheory.variance_id_map hX.aemeasurable, hX.map_eq,
      TauCeti.Probability.variance_id_gammaMeasure ha hr, inv_pow, div_inv_eq_mul,
      losShapeA_mul_losScaleB_sq N hμ.ne' hσ.ne']
  · have hlt : P.real {ω | X ω < x} =
        (ProbabilityTheory.gammaMeasure (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq)⁻¹).real
          (Iio x) := by
      simpa only [Set.Iio_def] using hX.measureReal_eq (p := fun y : ℝ ↦ y < x) measurableSet_Iio
    rw [hlt, hX.map_eq, ProbabilityTheory.cdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic
  · rw [hX.map_eq, TauCeti.Probability.cdf_gammaMeasure_eq ha hr,
      TauCeti.regularizedGamma_eq_div, div_eq_inv_mul, hint, one_div, one_div]

/-- Square-root threshold specialization of `los_ee_outage_eq_lowerIncompleteGamma_div`: for any
nonnegative threshold $Q \ge 0$, a random variable $X$ with the Laguerre-series Gamma law satisfies
$P(X^2 < Q) = P(X < \sqrt{Q}) = F_X(\sqrt{Q}) = \mathrm{losOutageApprox}\;N\;\mu_1\;\sigma_1^2\;Q$.
-/
theorem los_ee_outage_eq_lowerIncompleteGamma_div_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {μ₁ σ₁_sq Q : ℝ} {X : Ω → ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq) (hQ : 0 ≤ Q)
    (hX : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gammaMeasure (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq)⁻¹) P) :
    (P.real {ω | X ω ^ 2 < Q} = P.real {ω | X ω < √Q}) ∧
      (P.real {ω | X ω < √Q} = ProbabilityTheory.cdf (P.map X) (√Q)) ∧
      (ProbabilityTheory.cdf (P.map X) (√Q) = losOutageApprox N μ₁ σ₁_sq Q) := by
  have ha : 0 < losShapeA N μ₁ σ₁_sq := losShapeA_pos hN hμ hσ
  have hr : 0 < (losScaleB μ₁ σ₁_sq)⁻¹ := inv_pos.mpr (losScaleB_pos hμ hσ)
  obtain ⟨_, _, hlt, hcdf, hint⟩ :=
    los_ee_outage_eq_lowerIncompleteGamma_div hN hμ hσ (Real.sqrt_nonneg Q) hX
  exact ⟨measureReal_sq_lt_eq_lt_sqrt_of_hasLaw_gammaMeasure ha hr hQ hX, hlt,
    hcdf.trans (hint.trans (losOutageApprox_def N μ₁ σ₁_sq Q).symm)⟩

/-- Specialization of the LOS Laguerre-Gamma surrogate outage identity (Theorem 1) to the physical
energy-efficiency outage threshold `outageThresholdQ p N₀ P_c P_IRS η_th`. This proves the exact
Gamma CDF identity for a random variable $X$ assumed to follow the moment-matched Laguerre Gamma
surrogate law, rather than proving a Gamma-approximation error bound for true Rician product
sums. -/
theorem los_ee_outage_sqrt_outageThresholdQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {μ₁ σ₁_sq p N₀ P_c P_IRS η_th : ℝ} {X : Ω → ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq)
    (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 ≤ totalPower p P_c P_IRS) (hη : 0 ≤ η_th)
    (hX : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gammaMeasure (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq)⁻¹) P) :
    P.real {ω | X ω ^ 2 < outageThresholdQ p N₀ P_c P_IRS η_th} =
      losOutageApprox N μ₁ σ₁_sq (outageThresholdQ p N₀ P_c P_IRS η_th) := by
  obtain ⟨hsq, hlt, hcdf⟩ := los_ee_outage_eq_lowerIncompleteGamma_div_sqrt hN hμ hσ
    (outageThresholdQ_nonneg hp hN₀ hPT hη) hX
  exact hsq.trans (hlt.trans hcdf)

/-! ### Large-$N$ Central Limit Theorem Approximation for LOS Channels -/

/-- Gaussian cumulative distribution function approximation
$\Psi_X(x) = \Phi\left(\frac{x - \mu}{\sigma}\right)$ with mean $\mu$ and standard deviation
$\sigma$, expressed in terms of the standard normal CDF $\Phi$. -/
def cltGaussianCDF (μ σ x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ)

/-- Definitional expansion of `cltGaussianCDF`. -/
theorem cltGaussianCDF_def (μ σ x : ℝ) :
    cltGaussianCDF μ σ x =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((x - μ) / σ) := by rfl

/-- Error-function representation
$\Psi_X(x) = \frac{1}{2}\left(1 + \mathrm{erf}\left[\frac{x - \mu}{\sqrt{2\sigma^2}}\right]\right)$
for $\sigma > 0$. -/
theorem cltGaussianCDF_eq_erf {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cltGaussianCDF μ σ x = (1 / 2 : ℝ) * (1 + Real.erf ((x - μ) / √(2 * σ ^ 2))) := by
  rw [cltGaussianCDF, TauCeti.Probability.cdf_gaussianReal_zero_one,
    Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le, div_div, mul_comm σ (√2), one_div_mul_eq_div]

/-- For $\sigma > 0$, `cltGaussianCDF μ σ` is the cumulative distribution function of the real
Gaussian measure `gaussianReal μ σ^2`. -/
theorem cltGaussianCDF_eq_cdf_gaussianReal {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    cltGaussianCDF μ σ x =
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  have hsqrt : √(v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x, hsqrt, cltGaussianCDF]

/-- Large-$N$ central limit theorem approximation
$P(X < \sqrt{Q}) \approx \Psi_X(\sqrt{Q}) = \Phi\left(\frac{\sqrt{Q} - N\mu_1}{\sqrt{N\sigma_1^2}}
\right)$ for the energy-efficiency outage probability over LOS channels. -/
def losCLTOutageApprox (N : ℕ) (μ₁ σ₁_sq Q : ℝ) : ℝ :=
  cltGaussianCDF ((N : ℝ) * μ₁) (√((N : ℝ) * σ₁_sq)) (√Q)

/-- Definitional expansion of `losCLTOutageApprox`. -/
theorem losCLTOutageApprox_def (N : ℕ) (μ₁ σ₁_sq Q : ℝ) :
    losCLTOutageApprox N μ₁ σ₁_sq Q =
      cltGaussianCDF ((N : ℝ) * μ₁) (√((N : ℝ) * σ₁_sq)) (√Q) := by rfl

/-- Error-function representation of the large-$N$ LOS outage probability approximation for
$N \ge 1$ and $\sigma_1^2 > 0$. -/
theorem losCLTOutageApprox_eq_erf {N : ℕ} {μ₁ σ₁_sq : ℝ} (hN : 1 ≤ N) (hσ : 0 < σ₁_sq) (Q : ℝ) :
    losCLTOutageApprox N μ₁ σ₁_sq Q =
      (1 / 2 : ℝ) *
        (1 + Real.erf ((√Q - (N : ℝ) * μ₁) / √(2 * ((N : ℝ) * σ₁_sq)))) := by
  have hvar_pos : 0 < (N : ℝ) * σ₁_sq := mul_pos (Nat.cast_pos.mpr hN) hσ
  rw [losCLTOutageApprox, cltGaussianCDF_eq_erf (Real.sqrt_pos.mpr hvar_pos),
    Real.sq_sqrt hvar_pos.le]

/-! ### Non-LOS Rayleigh Gamma Moment-Matching System -/

/-- Mean $E(x_i) = \pi / 4$ of the product of two independent Rayleigh($1/\sqrt{2}$) channel
amplitudes for Non-LOS Rayleigh channels. -/
def nlosProductMean : ℝ := Real.pi / 4

/-- Definitional expansion of `nlosProductMean`. -/
theorem nlosProductMean_def : nlosProductMean = Real.pi / 4 := by rfl

/-- `nlosProductMean` is strictly positive. -/
theorem nlosProductMean_pos : 0 < nlosProductMean := div_pos Real.pi_pos (by norm_num)

/-- Variance $\mathrm{Var}(x_i) = 1 - \pi^2 / 16$ of the product of two independent
Rayleigh($1/\sqrt{2}$) channel amplitudes for Non-LOS Rayleigh channels. -/
def nlosProductVar : ℝ := 1 - Real.pi ^ 2 / 16

/-- Definitional expansion of `nlosProductVar`. -/
theorem nlosProductVar_def : nlosProductVar = 1 - Real.pi ^ 2 / 16 := by rfl

/-- `nlosProductVar` is strictly positive. -/
theorem nlosProductVar_pos : 0 < nlosProductVar := by
  rw [nlosProductVar, ← ricianProductVar_zero]; exact ricianProductVar_zero_pos

/-- Moment-matched Gamma shape parameter $k = \frac{\pi^2}{16 - \pi^2}$ for a single Rayleigh
product $x_i = \alpha_i \beta_i$. -/
def nlosShapeK : ℝ := Real.pi ^ 2 / (16 - Real.pi ^ 2)

/-- Definitional expansion of `nlosShapeK`. -/
theorem nlosShapeK_def : nlosShapeK = Real.pi ^ 2 / (16 - Real.pi ^ 2) := by rfl

/-- The NLOS Gamma shape parameter $k = \pi^2 / (16 - \pi^2)$ is strictly positive. -/
theorem nlosShapeK_pos : 0 < nlosShapeK := by
  rw [nlosShapeK]
  exact div_pos (sq_pos_of_pos Real.pi_pos) (by nlinarith [Real.pi_lt_four, Real.pi_pos])

/-- Moment-matched Gamma scale parameter $\theta = \frac{16 - \pi^2}{4\pi}$ for a single Rayleigh
product $x_i = \alpha_i \beta_i$. -/
def nlosScaleTheta : ℝ := (16 - Real.pi ^ 2) / (4 * Real.pi)

/-- Definitional expansion of `nlosScaleTheta`. -/
theorem nlosScaleTheta_def : nlosScaleTheta = (16 - Real.pi ^ 2) / (4 * Real.pi) := by rfl

/-- The NLOS Gamma scale parameter $\theta = (16 - \pi^2) / (4\pi)$ is strictly positive. -/
theorem nlosScaleTheta_pos : 0 < nlosScaleTheta := by
  rw [nlosScaleTheta]
  exact div_pos (by nlinarith [Real.pi_lt_four, Real.pi_pos]) (by positivity)

/-- First moment-matching equation $k \theta = \pi / 4$. -/
theorem nlosShapeK_mul_nlosScaleTheta : nlosShapeK * nlosScaleTheta = Real.pi / 4 := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden : 16 - Real.pi ^ 2 ≠ 0 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [nlosShapeK, nlosScaleTheta]; field_simp [hpi0, hden]

/-- Second moment-matching equation $k \theta^2 = 1 - \pi^2 / 16$. -/
theorem nlosShapeK_mul_nlosScaleTheta_sq :
    nlosShapeK * nlosScaleTheta ^ 2 = 1 - Real.pi ^ 2 / 16 := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hden : 16 - Real.pi ^ 2 ≠ 0 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [nlosShapeK, nlosScaleTheta]; field_simp [hpi0, hden]; ring

/-- Unique solvability of the NLOS Gamma moment-matching system: a pair $(k, \theta)$ satisfies
$k\theta = \pi / 4$ and $k\theta^2 = 1 - \pi^2 / 16$ if and only if $k = \mathrm{nlosShapeK}$ and
$\theta = \mathrm{nlosScaleTheta}$. -/
theorem nlos_moment_matching_iff {k θ : ℝ} :
    (k * θ = Real.pi / 4 ∧ k * θ ^ 2 = 1 - Real.pi ^ 2 / 16) ↔
      (k = nlosShapeK ∧ θ = nlosScaleTheta) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hk, hθ⟩ ↦ ?_⟩
  · have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hθ_eq : θ = nlosScaleTheta := by
      have hmul : (Real.pi / 4) * θ = 1 - Real.pi ^ 2 / 16 := by
        calc (Real.pi / 4) * θ = (k * θ) * θ := by rw [h1]
          _ = k * θ ^ 2 := by ring
          _ = 1 - Real.pi ^ 2 / 16 := h2
      rw [nlosScaleTheta]
      apply mul_left_cancel₀ (div_ne_zero hpi0 (by norm_num : (4 : ℝ) ≠ 0))
      rw [hmul]; field_simp [hpi0]; ring
    have hk_eq : k = nlosShapeK := by
      apply mul_right_cancel₀ nlosScaleTheta_pos.ne'
      rw [← hθ_eq, h1, hθ_eq, nlosShapeK_mul_nlosScaleTheta]
    exact ⟨hk_eq, hθ_eq⟩
  · rw [hk, hθ]; exact ⟨nlosShapeK_mul_nlosScaleTheta, nlosShapeK_mul_nlosScaleTheta_sq⟩

/-- Cumulative distribution function $F_{x_i}(y) = \gamma(k, y / \theta) / \Gamma(k)$ of the
moment-matched Gamma law for a single Rayleigh product $x_i = \alpha_i \beta_i$. -/
theorem cdf_nlos_single_element (y : ℝ) :
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure nlosShapeK nlosScaleTheta⁻¹) y =
      TauCeti.lowerIncompleteGamma nlosShapeK ((1 / nlosScaleTheta) * y) /
        Real.Gamma nlosShapeK := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq nlosShapeK_pos (inv_pos.mpr nlosScaleTheta_pos),
    TauCeti.regularizedGamma_eq_div, one_div]

/-! ### Closed-Form Outage Probability and Large-$N$ CLT Approximation for NLOS Channels -/

/-- Closed-form Gamma moment-matching approximation
$P_{\mathrm{out}}(\eta_{\mathrm{th}}) = \frac{1}{\Gamma(Nk)}\gamma\left(Nk, \frac{1}{\theta}
\sqrt{Q}\right)$ for the energy-efficiency outage probability of an $N$-element IRS system over
Non-LOS Rayleigh channels. -/
def nlosOutageApprox (N : ℕ) (Q : ℝ) : ℝ :=
  (1 / Real.Gamma ((N : ℝ) * nlosShapeK)) *
    TauCeti.lowerIncompleteGamma ((N : ℝ) * nlosShapeK) ((1 / nlosScaleTheta) * √Q)

/-- Definitional expansion of `nlosOutageApprox`. -/
theorem nlosOutageApprox_def (N : ℕ) (Q : ℝ) :
    nlosOutageApprox N Q =
      (1 / Real.Gamma ((N : ℝ) * nlosShapeK)) *
        TauCeti.lowerIncompleteGamma ((N : ℝ) * nlosShapeK) ((1 / nlosScaleTheta) * √Q) := by rfl

/-- `nlosOutageApprox` equals the outer Gamma cumulative distribution function `outerFunctionG`
evaluated at shape $Nk$, scale $\theta$, and argument $\sqrt{Q}$. -/
theorem nlosOutageApprox_eq_outerFunctionG (N : ℕ) (Q : ℝ) :
    nlosOutageApprox N Q = outerFunctionG ((N : ℝ) * nlosShapeK) nlosScaleTheta (√Q) := by
  rw [nlosOutageApprox, outerFunctionG_def, one_div_mul_eq_div, one_div_mul_eq_div]

/-- Specializing `losShapeA` to the NLOS Rayleigh product moments $\mu_1 = \pi / 4$ and
$\sigma_1^2 = 1 - \pi^2 / 16$ gives $N k$. -/
theorem losShapeA_nlos_eq (N : ℕ) :
    losShapeA N nlosProductMean nlosProductVar = (N : ℝ) * nlosShapeK := by
  have hden : 16 - Real.pi ^ 2 ≠ 0 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [losShapeA, nlosProductMean, nlosProductVar, nlosShapeK]; field_simp [hden]; ring

/-- Specializing `losScaleB` to the NLOS Rayleigh product moments $\mu_1 = \pi / 4$ and
$\sigma_1^2 = 1 - \pi^2 / 16$ gives $\theta$. -/
theorem losScaleB_nlos_eq : losScaleB nlosProductMean nlosProductVar = nlosScaleTheta := by
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [losScaleB, nlosProductMean, nlosProductVar, nlosScaleTheta]; field_simp [hpi0]; ring

/-- The NLOS outage approximation `nlosOutageApprox N Q` is the specialization of
`losOutageApprox N μ₁ σ₁_sq Q` to the Rayleigh product moments $\mu_1 = \pi / 4$ and
$\sigma_1^2 = 1 - \pi^2 / 16$. -/
theorem nlosOutageApprox_eq_losOutageApprox (N : ℕ) (Q : ℝ) :
    nlosOutageApprox N Q = losOutageApprox N nlosProductMean nlosProductVar Q := by
  rw [losOutageApprox, losShapeA_nlos_eq, losScaleB_nlos_eq, nlosOutageApprox]

/-- Energy-efficiency outage probability formula for Non-LOS Rayleigh channels under the
moment-matched Gamma surrogate law: if $x_1, \dots, x_N$ are mutually independent
$\mathrm{Gamma}(k, \theta)$ surrogate random variables on $(\Omega, P)$ with $N \ge 1$ and
$Q \ge 0$, then their sum $X = \sum_{i=1}^N x_i$ has the $\mathrm{Gamma}(Nk, \theta)$ law, and
$P(X^2 < Q) = P(X < \sqrt{Q}) = F_X(\sqrt{Q}) = \frac{1}{\Gamma(Nk)}\gamma\left(Nk, \frac{1}{\theta}
\sqrt{Q}\right)$. Note that this proves an exact Gamma CDF identity for assumed moment-matched
Gamma-distributed surrogates rather than an analytical approximation error bound for true Rayleigh
product sums. -/
theorem nlos_ee_outage_eq_lowerIncompleteGamma_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {Q : ℝ} {x : Fin N → Ω → ℝ}
    (hN : 1 ≤ N) (hQ : 0 ≤ Q) (hindep : ProbabilityTheory.iIndepFun x P)
    (hlaw : ∀ i : Fin N,
      ProbabilityTheory.HasLaw (x i)
        (ProbabilityTheory.gammaMeasure nlosShapeK nlosScaleTheta⁻¹) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin N, x i ω)
        (ProbabilityTheory.gammaMeasure ((N : ℝ) * nlosShapeK) nlosScaleTheta⁻¹) P ∧
      (P.real {ω | (∑ i : Fin N, x i ω) ^ 2 < Q} =
        P.real {ω | (∑ i : Fin N, x i ω) < √Q}) ∧
      (P.real {ω | (∑ i : Fin N, x i ω) < √Q} =
        ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, x i ω)) (√Q)) ∧
      (ProbabilityTheory.cdf (P.map (fun ω ↦ ∑ i : Fin N, x i ω)) (√Q) =
        (1 / Real.Gamma ((N : ℝ) * nlosShapeK)) *
          TauCeti.lowerIncompleteGamma ((N : ℝ) * nlosShapeK) ((1 / nlosScaleTheta) * √Q)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hr : 0 < nlosScaleTheta⁻¹ := inv_pos.mpr nlosScaleTheta_pos
  have hNk : 0 < (N : ℝ) * nlosShapeK := mul_pos (Nat.cast_pos.mpr hN) nlosShapeK_pos
  let _ : IsProbabilityMeasure
      (ProbabilityTheory.gammaMeasure ((N : ℝ) * nlosShapeK) nlosScaleTheta⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hNk hr
  have hsum_law :
      ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin N, x i ω)
        (ProbabilityTheory.gammaMeasure ((N : ℝ) * nlosShapeK) nlosScaleTheta⁻¹) P := by
    have h := hindep.hasLaw_sum_gammaMeasure (s := Finset.univ) (a := fun _ : Fin N ↦ nlosShapeK)
      hr Finset.univ_nonempty (fun _ _ ↦ nlosShapeK_pos) (fun i _ ↦ hlaw i)
    simpa using h
  refine ⟨hsum_law, measureReal_sq_lt_eq_lt_sqrt_of_hasLaw_gammaMeasure hNk hr hQ hsum_law, ?_, ?_⟩
  · have hlt : P.real {ω | (∑ i : Fin N, x i ω) < √Q} =
        (ProbabilityTheory.gammaMeasure ((N : ℝ) * nlosShapeK) nlosScaleTheta⁻¹).real
          (Iio (√Q)) := by
      simpa only [Set.Iio_def] using
        hsum_law.measureReal_eq (p := fun y : ℝ ↦ y < √Q) measurableSet_Iio
    rw [hlt, hsum_law.map_eq, ProbabilityTheory.cdf_eq_real]
    exact measureReal_congr Iio_ae_eq_Iic
  · rw [hsum_law.map_eq, TauCeti.Probability.cdf_gammaMeasure_eq hNk hr,
      TauCeti.regularizedGamma_eq_div, one_div, one_div, div_eq_inv_mul]

/-- Specialization of the NLOS Gamma-sum surrogate outage identity (Theorem 2) to the physical
energy-efficiency outage threshold `outageThresholdQ p N₀ P_c P_IRS η_th`. This proves the exact
Gamma CDF identity for a sum of independent moment-matched Gamma surrogates rather than proving
a Gamma-approximation error bound for true Rayleigh product sums. -/
theorem nlos_ee_outage_sqrt_outageThresholdQ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {p N₀ P_c P_IRS η_th : ℝ} {x : Fin N → Ω → ℝ}
    (hN : 1 ≤ N) (hp : 0 < p) (hN₀ : 0 < N₀) (hPT : 0 ≤ totalPower p P_c P_IRS) (hη : 0 ≤ η_th)
    (hindep : ProbabilityTheory.iIndepFun x P)
    (hlaw : ∀ i : Fin N,
      ProbabilityTheory.HasLaw (x i)
        (ProbabilityTheory.gammaMeasure nlosShapeK nlosScaleTheta⁻¹) P) :
    P.real {ω | (∑ i : Fin N, x i ω) ^ 2 < outageThresholdQ p N₀ P_c P_IRS η_th} =
      nlosOutageApprox N (outageThresholdQ p N₀ P_c P_IRS η_th) := by
  obtain ⟨_, hsq, hlt, hcdf⟩ := nlos_ee_outage_eq_lowerIncompleteGamma_div hN
    (outageThresholdQ_nonneg hp hN₀ hPT hη) hindep hlaw
  exact hsq.trans (hlt.trans (hcdf.trans (nlosOutageApprox_def N _).symm))

/-- Joint non-vacuity witness for the NLOS Gamma-sum outage model: for every IRS size $N \ge 1$,
the $N$-fold product probability space $(\mathbb{R}^N, \bigotimes_{i=1}^N \mathrm{Gamma}(k,
\theta^{-1}))$ with coordinate random variables $x_i(\omega) = \omega_i$ jointly satisfies mutual
independence, the single-element moment-matched Gamma law, and the resulting $\mathrm{Gamma}(Nk,
\theta^{-1})$ sum law. -/
theorem exists_nlos_gamma_sum_outage_model {N : ℕ} (hN : 1 ≤ N) :
    ∃ (P : Measure (Fin N → ℝ)) (_ : IsProbabilityMeasure P) (x : Fin N → (Fin N → ℝ) → ℝ),
      ProbabilityTheory.iIndepFun x P ∧
        (∀ i : Fin N,
          ProbabilityTheory.HasLaw (x i)
            (ProbabilityTheory.gammaMeasure nlosShapeK nlosScaleTheta⁻¹) P) ∧
        ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin N, x i ω)
          (ProbabilityTheory.gammaMeasure ((N : ℝ) * nlosShapeK) nlosScaleTheta⁻¹) P := by
  let μ : Measure ℝ := ProbabilityTheory.gammaMeasure nlosShapeK nlosScaleTheta⁻¹
  let _ : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure nlosShapeK_pos
      (inv_pos.mpr nlosScaleTheta_pos)
  let P : Measure (Fin N → ℝ) := Measure.pi (fun _ : Fin N ↦ μ)
  let x : Fin N → (Fin N → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : ProbabilityTheory.iIndepFun x P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ y ↦ y)
      (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ i : Fin N, ProbabilityTheory.HasLaw (x i) μ P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (MeasureTheory.measurePreserving_eval _ i).map_eq⟩
  have hsum := (nlos_ee_outage_eq_lowerIncompleteGamma_div hN le_rfl hindep hlaw).1
  exact ⟨P, inferInstance, x, hindep, hlaw, hsum⟩

/-- Large-$N$ central limit theorem approximation
$P(X < \sqrt{Q}) \approx \Phi\left(\frac{\sqrt{Q} - N(\pi/4)}{\sqrt{N(1 - \pi^2/16)}}\right)$ for
the energy-efficiency outage probability over Non-LOS Rayleigh channels. -/
def nlosCLTOutageApprox (N : ℕ) (Q : ℝ) : ℝ :=
  cltGaussianCDF ((N : ℝ) * (Real.pi / 4)) (√((N : ℝ) * (1 - Real.pi ^ 2 / 16))) (√Q)

/-- Definitional expansion of `nlosCLTOutageApprox`. -/
theorem nlosCLTOutageApprox_def (N : ℕ) (Q : ℝ) :
    nlosCLTOutageApprox N Q =
      cltGaussianCDF ((N : ℝ) * (Real.pi / 4)) (√((N : ℝ) * (1 - Real.pi ^ 2 / 16))) (√Q) := by rfl

/-- `nlosCLTOutageApprox` is the specialization of `losCLTOutageApprox` to the Rayleigh product
moments $\mu_1 = \pi / 4$ and $\sigma_1^2 = 1 - \pi^2 / 16$. -/
theorem nlosCLTOutageApprox_eq_losCLTOutageApprox (N : ℕ) (Q : ℝ) :
    nlosCLTOutageApprox N Q = losCLTOutageApprox N nlosProductMean nlosProductVar Q := by rfl

/-- Error-function representation of the large-$N$ NLOS outage probability approximation for
$N \ge 1$. -/
theorem nlosCLTOutageApprox_eq_erf {N : ℕ} (hN : 1 ≤ N) (Q : ℝ) :
    nlosCLTOutageApprox N Q =
      (1 / 2 : ℝ) *
        (1 + Real.erf
          ((√Q - (N : ℝ) * (Real.pi / 4)) / √(2 * ((N : ℝ) * (1 - Real.pi ^ 2 / 16))))) := by
  rw [nlosCLTOutageApprox_eq_losCLTOutageApprox]
  exact losCLTOutageApprox_eq_erf hN nlosProductVar_pos Q

/-! ### End-to-End Integration Across System Model, Outage Analysis, and Optimization -/

/-- Exact algebraic bridge between the normalized outage threshold `outageThresholdQ` and the
squared inner function `innerFunctionH`:
$Q(p) = N_0 \cdot [h(\eta_{\mathrm{th}}, P_c + P_{\mathrm{IRS}}, p)]^2$. -/
theorem outageThresholdQ_eq_mul_sq_innerFunctionH {p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hstat : 0 ≤ P_c + P_IRS) (hη : 0 ≤ η_th) :
    outageThresholdQ p N₀ P_c P_IRS η_th =
      N₀ * innerFunctionH η_th (P_c + P_IRS) p ^ 2 := by
  have hnum_nonneg : 0 ≤ (2 : ℝ) ^ (η_th * (p + (P_c + P_IRS))) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (mul_nonneg hη (by linarith)))
  rw [outageThresholdQ_def, avgSNR_def, totalPower_def, innerFunctionH_def,
    Real.sq_sqrt (div_nonneg hnum_nonneg hp.le)]
  have hpow : (p + P_c + P_IRS) * η_th = η_th * (p + (P_c + P_IRS)) := by ring
  rw [hpow, div_div_eq_mul_div, mul_comm _ N₀, mul_div_assoc]

/-- Exact bridge between the square-root outage threshold $\sqrt{Q(p)}$ and the inner function
$h(\eta_{\mathrm{th}}, P_c + P_{\mathrm{IRS}}, p)$:
$\sqrt{Q(p)} = \sqrt{N_0} \cdot h(\eta_{\mathrm{th}}, P_c + P_{\mathrm{IRS}}, p)$. -/
theorem sqrt_outageThresholdQ_eq_mul_innerFunctionH {p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hN₀ : 0 < N₀) (hstat : 0 ≤ P_c + P_IRS) (hη : 0 ≤ η_th) :
    √(outageThresholdQ p N₀ P_c P_IRS η_th) =
      √N₀ * innerFunctionH η_th (P_c + P_IRS) p := by
  rw [outageThresholdQ_eq_mul_sq_innerFunctionH hp hstat hη, Real.sqrt_mul hN₀.le,
    Real.sqrt_sq (innerFunctionH_nonneg _ _ _)]

/-- For any shape parameter $\varphi$ and scale parameter $r$, evaluating the outer Gamma CDF
`outerFunctionG φ r` at $\sqrt{Q(p)}$ yields the composite objective
`objectiveFunctionF φ (r / √N₀) η_th (P_c + P_IRS) p`. -/
theorem outerFunctionG_sqrt_outageThresholdQ_eq_objectiveFunctionF
    (φ r : ℝ) {p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hN₀ : 0 < N₀) (hstat : 0 ≤ P_c + P_IRS) (hη : 0 ≤ η_th) :
    outerFunctionG φ r (√(outageThresholdQ p N₀ P_c P_IRS η_th)) =
      objectiveFunctionF φ (r / √N₀) η_th (P_c + P_IRS) p := by
  rw [sqrt_outageThresholdQ_eq_mul_innerFunctionH hp hN₀ hstat hη, objectiveFunctionF_def,
    outerFunctionG_def, outerFunctionG_def, div_div_eq_mul_div, mul_comm (√N₀)]

/-- As a function of transmit power $p > 0$, the LOS energy-efficiency outage probability
`losOutageApprox` evaluated at `outageThresholdQ p N₀ P_c P_IRS η_th` equals the composite
objective `objectiveFunctionF` with shape $\varphi = a$ and noise-normalized scale
$b / \sqrt{N_0}$. -/
theorem losOutageApprox_outageThresholdQ_eq_objectiveFunctionF {N : ℕ}
    {μ₁ σ₁_sq p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hN₀ : 0 < N₀) (hstat : 0 ≤ P_c + P_IRS) (hη : 0 ≤ η_th) :
    losOutageApprox N μ₁ σ₁_sq (outageThresholdQ p N₀ P_c P_IRS η_th) =
      objectiveFunctionF (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq / √N₀)
        η_th (P_c + P_IRS) p := by
  rw [losOutageApprox_eq_outerFunctionG]
  exact outerFunctionG_sqrt_outageThresholdQ_eq_objectiveFunctionF _ _ hp hN₀ hstat hη

/-- Recurrence difference between the outer Gamma CDF at shifted shape $\varphi = a + 1$ and at
shape $\varphi = a$:
$g(a + 1, b, x) = g(a, b, x) - \frac{(x/b)^a e^{-x/b}}{\Gamma(a + 1)}$. -/
theorem outerFunctionG_add_one_sub {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    outerFunctionG (a + 1) b x =
      outerFunctionG a b x - (x / b) ^ a * Real.exp (-(x / b)) / Real.Gamma (a + 1) := by
  rw [outerFunctionG_eq_regularizedGamma, outerFunctionG_eq_regularizedGamma]
  exact TauCeti.regularizedGamma_add_one ha (div_nonneg hx hb.le)

/-- For $a > 0$, $b > 0$, and $x > 0$, the shifted-shape outer Gamma CDF $g(a + 1, b, x)$ is
strictly smaller than $g(a, b, x)$, and in particular $g(a + 1, b, x) \ne g(a, b, x)$. -/
theorem outerFunctionG_add_one_ne {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    outerFunctionG (a + 1) b x ≠ outerFunctionG a b x := by
  rw [outerFunctionG_add_one_sub ha hb hx.le]
  have hterm : 0 < (x / b) ^ a * Real.exp (-(x / b)) / Real.Gamma (a + 1) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (div_pos hx hb) a) (Real.exp_pos _))
      (Real.Gamma_pos_of_pos (by linarith))
  linarith

/-- As a function of transmit power $p > 0$, the NLOS energy-efficiency outage probability
`nlosOutageApprox` evaluated at `outageThresholdQ p N₀ P_c P_IRS η_th` equals the composite
objective `objectiveFunctionF` with shape $\varphi = Nk$ and noise-normalized scale
$\theta / \sqrt{N_0}$. -/
theorem nlosOutageApprox_outageThresholdQ_eq_objectiveFunctionF {N : ℕ}
    {p N₀ P_c P_IRS η_th : ℝ}
    (hp : 0 < p) (hN₀ : 0 < N₀) (hstat : 0 ≤ P_c + P_IRS) (hη : 0 ≤ η_th) :
    nlosOutageApprox N (outageThresholdQ p N₀ P_c P_IRS η_th) =
      objectiveFunctionF ((N : ℝ) * nlosShapeK) (nlosScaleTheta / √N₀)
        η_th (P_c + P_IRS) p := by
  rw [nlosOutageApprox_eq_outerFunctionG]
  exact outerFunctionG_sqrt_outageThresholdQ_eq_objectiveFunctionF _ _ hp hN₀ hstat hη

private theorem isMinOn_congr {s : Set ℝ} {f g : ℝ → ℝ} {p₀ : ℝ}
    (heq : EqOn f g s) (hp₀ : p₀ ∈ s) : IsMinOn f s p₀ ↔ IsMinOn g s p₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  exact ⟨fun h p hp ↦ by rw [← heq hp₀, ← heq hp]; exact h p hp,
    fun h p hp ↦ by rw [heq hp₀, heq hp]; exact h p hp⟩

/-- End-to-end interior global minimization of the LOS energy-efficiency outage probability over
the open transmit-power interval $(0, P_{\max})$ when $\omega^* < P_{\max}$. -/
theorem existsUnique_isMinOn_losOutageApprox_Ioo {N : ℕ}
    {μ₁ σ₁_sq N₀ P_c P_IRS η_th P_max : ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq) (hN₀ : 0 < N₀)
    (hstat : 0 < P_c + P_IRS) (hη : 0 < η_th)
    (hP : optimalPowerStar η_th (P_c + P_IRS) < P_max) :
    ∃! p₀ : ℝ,
      p₀ ∈ Ioo 0 P_max ∧
        IsMinOn (fun p ↦ losOutageApprox N μ₁ σ₁_sq (outageThresholdQ p N₀ P_c P_IRS η_th))
          (Ioo 0 P_max) p₀ := by
  have ha : 0 < losShapeA N μ₁ σ₁_sq := losShapeA_pos hN hμ hσ
  have hr : 0 < losScaleB μ₁ σ₁_sq / √N₀ :=
    div_pos (losScaleB_pos hμ hσ) (Real.sqrt_pos.mpr hN₀)
  have heq :
      EqOn (fun p ↦ losOutageApprox N μ₁ σ₁_sq (outageThresholdQ p N₀ P_c P_IRS η_th))
        (objectiveFunctionF (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq / √N₀)
          η_th (P_c + P_IRS)) (Ioo 0 P_max) := fun _ hp ↦
    losOutageApprox_outageThresholdQ_eq_objectiveFunctionF hp.1 hN₀ hstat.le hη.le
  obtain ⟨p₀, ⟨hp₀, hmin⟩, hunique⟩ :=
    existsUnique_isMinOn_objectiveFunctionF_Ioo ha hr hη hstat hP
  exact ⟨p₀, ⟨hp₀, (isMinOn_congr heq hp₀).mpr hmin⟩,
    fun p ⟨hp, hp_min⟩ ↦ hunique p ⟨hp, (isMinOn_congr heq hp).mp hp_min⟩⟩

/-- End-to-end constrained global minimization of the LOS energy-efficiency outage probability over
the feasible transmit-power interval $(0, P_{\max}]$ for any $P_{\max} > 0$. -/
theorem existsUnique_isMinOn_losOutageApprox_Ioc {N : ℕ}
    {μ₁ σ₁_sq N₀ P_c P_IRS η_th P_max : ℝ}
    (hN : 1 ≤ N) (hμ : 0 < μ₁) (hσ : 0 < σ₁_sq) (hN₀ : 0 < N₀)
    (hstat : 0 < P_c + P_IRS) (hη : 0 < η_th) (hP : 0 < P_max) :
    ∃! p₀ : ℝ,
      p₀ ∈ Ioc 0 P_max ∧
        IsMinOn (fun p ↦ losOutageApprox N μ₁ σ₁_sq (outageThresholdQ p N₀ P_c P_IRS η_th))
          (Ioc 0 P_max) p₀ := by
  have ha : 0 < losShapeA N μ₁ σ₁_sq := losShapeA_pos hN hμ hσ
  have hr : 0 < losScaleB μ₁ σ₁_sq / √N₀ :=
    div_pos (losScaleB_pos hμ hσ) (Real.sqrt_pos.mpr hN₀)
  have heq :
      EqOn (fun p ↦ losOutageApprox N μ₁ σ₁_sq (outageThresholdQ p N₀ P_c P_IRS η_th))
        (objectiveFunctionF (losShapeA N μ₁ σ₁_sq) (losScaleB μ₁ σ₁_sq / √N₀)
          η_th (P_c + P_IRS)) (Ioc 0 P_max) := fun _ hp ↦
    losOutageApprox_outageThresholdQ_eq_objectiveFunctionF hp.1 hN₀ hstat.le hη.le
  obtain ⟨p₀, ⟨hp₀, hmin⟩, hunique⟩ :=
    existsUnique_isMinOn_objectiveFunctionF_Ioc ha hr hη hstat hP
  exact ⟨p₀, ⟨hp₀, (isMinOn_congr heq hp₀).mpr hmin⟩,
    fun p ⟨hp, hp_min⟩ ↦ hunique p ⟨hp, (isMinOn_congr heq hp).mp hp_min⟩⟩

/-- End-to-end interior global minimization of the NLOS energy-efficiency outage probability over
the open transmit-power interval $(0, P_{\max})$ when $\omega^* < P_{\max}$. -/
theorem existsUnique_isMinOn_nlosOutageApprox_Ioo {N : ℕ}
    {N₀ P_c P_IRS η_th P_max : ℝ}
    (hN : 1 ≤ N) (hN₀ : 0 < N₀) (hstat : 0 < P_c + P_IRS) (hη : 0 < η_th)
    (hP : optimalPowerStar η_th (P_c + P_IRS) < P_max) :
    ∃! p₀ : ℝ,
      p₀ ∈ Ioo 0 P_max ∧
        IsMinOn (fun p ↦ nlosOutageApprox N (outageThresholdQ p N₀ P_c P_IRS η_th))
          (Ioo 0 P_max) p₀ := by
  simp_rw [nlosOutageApprox_eq_losOutageApprox]
  exact existsUnique_isMinOn_losOutageApprox_Ioo hN nlosProductMean_pos nlosProductVar_pos
    hN₀ hstat hη hP

/-- End-to-end constrained global minimization of the NLOS energy-efficiency outage probability
over the feasible transmit-power interval $(0, P_{\max}]$ for any $P_{\max} > 0$. -/
theorem existsUnique_isMinOn_nlosOutageApprox_Ioc {N : ℕ}
    {N₀ P_c P_IRS η_th P_max : ℝ}
    (hN : 1 ≤ N) (hN₀ : 0 < N₀) (hstat : 0 < P_c + P_IRS) (hη : 0 < η_th)
    (hP : 0 < P_max) :
    ∃! p₀ : ℝ,
      p₀ ∈ Ioc 0 P_max ∧
        IsMinOn (fun p ↦ nlosOutageApprox N (outageThresholdQ p N₀ P_c P_IRS η_th))
          (Ioc 0 P_max) p₀ := by
  simp_rw [nlosOutageApprox_eq_losOutageApprox]
  exact existsUnique_isMinOn_losOutageApprox_Ioc hN nlosProductMean_pos nlosProductVar_pos
    hN₀ hstat hη hP

/-! ### Contrast with Conventional Rate Outage Probability Monotonicity -/

/-- Normalized rate outage threshold
$Q_R(p) = \frac{2^{R_{\mathrm{th}}} - 1}{\bar{\gamma}} = \frac{2^{R_{\mathrm{th}}} - 1}{p / N_0}$
for target spectral efficiency $R_{\mathrm{th}}$. -/
def rateOutageThresholdQ (p N₀ R_th : ℝ) : ℝ := ((2 : ℝ) ^ R_th - 1) / avgSNR p N₀

/-- Definitional expansion of `rateOutageThresholdQ`. -/
theorem rateOutageThresholdQ_def (p N₀ R_th : ℝ) :
    rateOutageThresholdQ p N₀ R_th = ((2 : ℝ) ^ R_th - 1) / avgSNR p N₀ := by rfl

/-- Gamma-approximated rate outage probability
$P_{\mathrm{out}}(R_{\mathrm{th}}) = \frac{1}{\Gamma(\varphi)}\gamma\left(\varphi, \frac{1}{r}
\sqrt{Q_R(p)}\right)$ as a function of transmit power $p$. -/
def gammaRateOutageApprox (φ r p N₀ R_th : ℝ) : ℝ :=
  outerFunctionG φ r (√(rateOutageThresholdQ p N₀ R_th))

/-- Definitional expansion of `gammaRateOutageApprox`. -/
theorem gammaRateOutageApprox_def (φ r p N₀ R_th : ℝ) :
    gammaRateOutageApprox φ r p N₀ R_th =
      outerFunctionG φ r (√(rateOutageThresholdQ p N₀ R_th)) := by rfl

/-- In contrast to the unimodal energy-efficiency outage probability, the conventional rate outage
probability `gammaRateOutageApprox φ r p N₀ R_th` is strictly decreasing in transmit power
$p \in (0, \infty)$ for $\varphi > 0$, $r > 0$, $N_0 > 0$, and $R_{\mathrm{th}} > 0$. -/
theorem strictAntiOn_gammaRateOutageApprox_Ioi {φ r N₀ R_th : ℝ}
    (hφ : 0 < φ) (hr : 0 < r) (hN₀ : 0 < N₀) (hR : 0 < R_th) :
    StrictAntiOn (fun p ↦ gammaRateOutageApprox φ r p N₀ R_th) (Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hnum : 0 < (2 : ℝ) ^ R_th - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  have hsnr_lt : avgSNR p₁ N₀ < avgSNR p₂ N₀ := by
    rw [avgSNR_def, avgSNR_def]; exact div_lt_div_of_pos_right hlt hN₀
  have hQ_lt : rateOutageThresholdQ p₂ N₀ R_th < rateOutageThresholdQ p₁ N₀ R_th :=
    div_lt_div_of_pos_left hnum (avgSNR_pos hp₁ hN₀) hsnr_lt
  have hQ₂_pos : 0 < rateOutageThresholdQ p₂ N₀ R_th := div_pos hnum (avgSNR_pos hp₂ hN₀)
  exact strictMonoOn_outerFunctionG hφ hr (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_lt_sqrt hQ₂_pos.le hQ_lt)

/-- Because the rate outage probability is strictly decreasing in transmit power $p > 0$, its unique
global minimum on any feasible power interval $(0, P_{\max}]$ is attained at the maximum available
transmit power $p = P_{\max}$ (in contrast to the energy-efficiency outage probability, which is
minimized at $\min(\omega^*, P_{\max})$ with $\omega^* < (k \log 2)^{-1}$). -/
theorem isMinOn_and_unique_gammaRateOutageApprox_Ioc {φ r N₀ R_th P_max : ℝ}
    (hφ : 0 < φ) (hr : 0 < r) (hN₀ : 0 < N₀) (hR : 0 < R_th) (hP : 0 < P_max) :
    IsMinOn (fun p ↦ gammaRateOutageApprox φ r p N₀ R_th) (Ioc 0 P_max) P_max ∧
      ∀ p ∈ Ioc 0 P_max, p ≠ P_max →
        gammaRateOutageApprox φ r P_max N₀ R_th < gammaRateOutageApprox φ r p N₀ R_th := by
  have hstrict :
      ∀ p ∈ Ioc 0 P_max, p ≠ P_max →
        gammaRateOutageApprox φ r P_max N₀ R_th < gammaRateOutageApprox φ r p N₀ R_th :=
    fun p hp hne ↦
      strictAntiOn_gammaRateOutageApprox_Ioi hφ hr hN₀ hR hp.1 hP (lt_of_le_of_ne hp.2 hne)
  refine ⟨fun p hp ↦ ?_, hstrict⟩
  rcases eq_or_ne p P_max with rfl | hne
  · exact le_rfl
  · exact (hstrict p hp hne).le

end Papers.arxiv_2205_08242

end
