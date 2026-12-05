module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of weak
   solutions to the Riemann problem for degenerate nonlinear diffusion equation",
   arXiv:2210.16546v1, https://arxiv.org/abs/2210.16546. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Self-Similar Diffusion Setup and Normalized Heat Error Function

This module formalizes the parabolic scaling invariance, self-similar variable $\xi = x / \sqrt{t}$,
self-similar Rankine-Hugoniot jump conditions, Riemann initial data, and the normalized heat
error function
$$F(\xi) = \frac{1}{2\sqrt{\pi}} \int_{-\infty}^{\xi} e^{-s^2/4}\,ds$$
from Evgeny Yu. Panov, *On the structure of weak solutions to the Riemann problem for degenerate
nonlinear diffusion equation* (`arXiv:2210.16546v1`).

## Main declarations

* `Papers.arxiv_2210_16546.parabolicScale`: the parabolic scaling transformation
  $(t, x) \mapsto (\lambda^2 t, \lambda x)$.
* `Papers.arxiv_2210_16546.selfSimilarVar`: the self-similar similarity variable
  $\xi = x / \sqrt{t}$.
* `Papers.arxiv_2210_16546.rankineHugoniotJump`: the self-similar Rankine-Hugoniot / Stefan
  jump relation $[v]\,\xi_k / 2 + [(A \circ v)'] = 0$ derived from Eq. (2).
* `Papers.arxiv_2210_16546.riemannInitialData`: the Riemann step initial datum (Eq. (3)).
* `Papers.arxiv_2210_16546.heatError`: the normalized error function
  $F(\xi) = \frac{1}{2\sqrt{\pi}} \int_{-\infty}^{\xi} e^{-s^2/4}\,ds$.
* `Papers.arxiv_2210_16546.heatError_eq_cdf_gaussianReal` and
  `Papers.arxiv_2210_16546.heatError_eq_erf`: closed-form identification of $F(\xi)$ with the
  Gaussian cumulative distribution function and with $(1 + \mathrm{erf}(\xi / 2)) / 2$.
* `Papers.arxiv_2210_16546.hasDerivAt_heatError`,
  `Papers.arxiv_2210_16546.hasDerivAt_deriv_heatError`,
  `Papers.arxiv_2210_16546.lipschitzWith_one_heatError`, and
  `Papers.arxiv_2210_16546.selfSimilar_heat_ode_of_affine_heatError`: calculus, 1-Lipschitz,
  and self-similar ODE properties of $F(\xi)$.

## Source correspondence

* Eq. (1) (`main.tex`, lines 31–51): semilinear diffusion
  equation $u_t = (a^2(u) u_x)_x = A(u)_{xx}$, scaling invariance, normalized error function
  $F(\xi)$, and self-similar ODE $a^2 v'' = -\xi v' / 2$.
* Eq. (2) (`main.tex`, lines 41–44): Rankine-Hugoniot jump
  conditions $[A(u)] = 0$ and $[u] x'(t) + [A(u)_x] = 0$ across discontinuity curves.
* Eq. (3) (`main.tex`, lines 47–49): Riemann initial data.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Real
open scoped Topology NNReal

/-! ### Parabolic scaling, self-similar variable, Rankine-Hugoniot jumps, and Riemann data -/

/-- The parabolic scaling transformation $(t, x) \mapsto (\lambda^2 t, \lambda x)$ under which
the diffusion equation $u_t = A(u)_{xx}$ and Riemann initial data are invariant. -/
def parabolicScale (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam ^ 2 * p.1, lam * p.2)

theorem parabolicScale_def (lam : ℝ) (p : ℝ × ℝ) :
    parabolicScale lam p = (lam ^ 2 * p.1, lam * p.2) := by rfl

@[simp]
theorem parabolicScale_fst (lam t x : ℝ) :
    (parabolicScale lam (t, x)).1 = lam ^ 2 * t := by rfl

@[simp]
theorem parabolicScale_snd (lam t x : ℝ) :
    (parabolicScale lam (t, x)).2 = lam * x := by rfl

/-- The self-similar variable $\xi = x / \sqrt{t}$ for $t > 0$, $x \in \mathbb{R}$. -/
def selfSimilarVar (t x : ℝ) : ℝ :=
  x / √t

theorem selfSimilarVar_def (t x : ℝ) :
    selfSimilarVar t x = x / √t := by rfl

/-- Invariance of the self-similar variable $\xi = x / \sqrt{t}$ under positive parabolic scaling
$(t, x) \mapsto (\lambda^2 t, \lambda x)$ for $\lambda > 0$. -/
theorem selfSimilarVar_parabolicScale {lam : ℝ} (hlam : 0 < lam) (t x : ℝ) :
    selfSimilarVar (parabolicScale lam (t, x)).1 (parabolicScale lam (t, x)).2 =
      selfSimilarVar t x := by
  simp only [selfSimilarVar, parabolicScale_fst, parabolicScale_snd]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam.le, mul_div_mul_left _ _ hlam.ne']

/-- Along a parabolic phase-transition curve $x(t) = \xi_k \sqrt{t}$ ($t > 0$), the spacetime
Rankine-Hugoniot condition $[u] x'(t) + [A(u)_x] = 0$ for a self-similar profile
$u(t, x) = v(x / \sqrt{t})$ with $(A(u))_x = t^{-1/2} (A \circ v)'(\xi)$ factors as
$t^{-1/2} ([v] \xi_k / 2 + [(A \circ v)']) = 0$. -/
def rankineHugoniotJump (uJump fluxDerivJump xiCoord : ℝ) : Prop :=
  uJump * (xiCoord / 2) + fluxDerivJump = 0

theorem rankineHugoniotJump_def (uJump fluxDerivJump xiCoord : ℝ) :
    rankineHugoniotJump uJump fluxDerivJump xiCoord ↔
      uJump * (xiCoord / 2) + fluxDerivJump = 0 := Iff.rfl

@[simp]
theorem rankineHugoniotJump_iff (uJump fluxDerivJump xiCoord : ℝ) :
    rankineHugoniotJump uJump fluxDerivJump xiCoord ↔
      -(uJump * xiCoord / 2) = fluxDerivJump := by
  rw [rankineHugoniotJump_def]
  constructor <;> intro h <;> linarith

/-- Along the parabola $x(t) = \xi_k \sqrt{t}$ for $t > 0$, where $x'(t) = \xi_k / (2 \sqrt{t})$
and $[A(u)_x] = [(A \circ v)'] / \sqrt{t}$, the spacetime Rankine-Hugoniot balance
$[u] x'(t) + [A(u)_x] = 0$ is equivalent to `rankineHugoniotJump`. -/
theorem spacetime_rankineHugoniot_iff_selfSimilar {t : ℝ} (ht : 0 < t)
    (uJump fluxDerivJump xiCoord : ℝ) :
    uJump * (xiCoord / (2 * √t)) + fluxDerivJump / √t = 0 ↔
      rankineHugoniotJump uJump fluxDerivJump xiCoord := by
  have hsqrt : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  rw [rankineHugoniotJump_def]
  have hfactor :
      uJump * (xiCoord / (2 * √t)) + fluxDerivJump / √t =
        (uJump * (xiCoord / 2) + fluxDerivJump) / √t := by
    ring
  rw [hfactor, div_eq_zero_iff, or_iff_left hsqrt]

/-- The Riemann initial datum $u(0, x) = u_-$ for $x < 0$ and $u_+$ for $x > 0$ (Eq. (3)). -/
def riemannInitialData (uMinus uPlus x : ℝ) : ℝ :=
  if x < 0 then uMinus else uPlus

theorem riemannInitialData_def (uMinus uPlus x : ℝ) :
    riemannInitialData uMinus uPlus x = if x < 0 then uMinus else uPlus := by rfl

@[simp]
theorem riemannInitialData_of_lt_zero (uMinus uPlus : ℝ) {x : ℝ} (hx : x < 0) :
    riemannInitialData uMinus uPlus x = uMinus := by
  simp [riemannInitialData, hx]

@[simp]
theorem riemannInitialData_of_pos (uMinus uPlus : ℝ) {x : ℝ} (hx : 0 < x) :
    riemannInitialData uMinus uPlus x = uPlus := by
  rw [riemannInitialData_def, ite_eq_right_iff]
  intro hlt
  linarith

/-- Invariance of the Riemann initial data under positive spatial dilation $x \mapsto \lambda x$
($\lambda > 0$). -/
@[simp]
theorem riemannInitialData_mul_pos (uMinus uPlus : ℝ) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    riemannInitialData uMinus uPlus (lam * x) = riemannInitialData uMinus uPlus x := by
  have hiff : lam * x < 0 ↔ x < 0 :=
    ⟨fun h => neg_of_mul_neg_right h hlam.le, fun h => mul_neg_of_pos_of_neg hlam h⟩
  simp [riemannInitialData, hiff]

/-! ### The normalized heat error function $F(\xi)$ -/

/-- The normalized error function
$$F(\xi) = \frac{1}{2\sqrt{\pi}} \int_{-\infty}^{\xi} e^{-s^2/4}\,ds$$
solving the self-similar heat equation $v'' = -\xi v' / 2$ with $F(-\infty) = 0$ and
$F(+\infty) = 1$. -/
def heatError (ξ : ℝ) : ℝ :=
  1 / (2 * √π) * ∫ s in Iic ξ, rexp (-s ^ 2 / 4)

theorem heatError_def (ξ : ℝ) :
    heatError ξ = 1 / (2 * √π) * ∫ s in Iic ξ, rexp (-s ^ 2 / 4) := by rfl

/-- The integrand $\frac{1}{2\sqrt{\pi}} e^{-s^2/4}$ of `heatError` coincides with the Gaussian
density `gaussianPDFReal 0 2 s` of mean $0$ and variance $2$. -/
theorem gaussianPDFReal_zero_two (s : ℝ) :
    gaussianPDFReal 0 (2 : ℝ≥0) s = 1 / (2 * √π) * rexp (-s ^ 2 / 4) := by
  rw [gaussianPDFReal]
  have hsqrt : √(2 * π * ((2 : ℝ≥0) : ℝ)) = 2 * √π := by
    have h4 : 2 * π * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 * π := by
      push_cast
      ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt, one_div]
  congr 2
  push_cast
  ring

/-- The normalized error function $F(\xi)$ equals the cumulative distribution function of the
Gaussian measure `gaussianReal 0 2`. -/
theorem heatError_eq_cdf_gaussianReal (ξ : ℝ) :
    heatError ξ = cdf (gaussianReal 0 (2 : ℝ≥0)) ξ := by
  have hv : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  rw [TauCeti.Probability.cdf_gaussianReal_eq 0 hv,
    ← TauCeti.Probability.integral_Iic_gaussianPDFReal 0 hv ξ]
  simp_rw [gaussianPDFReal_zero_two]
  rw [MeasureTheory.integral_const_mul, heatError_def]

/-- Closed-form expression of $F(\xi)$ in terms of the Gauss error function:
$F(\xi) = (1 + \mathrm{erf}(\xi / 2)) / 2$. -/
theorem heatError_eq_erf (ξ : ℝ) :
    heatError ξ = (1 + erf (ξ / 2)) / 2 := by
  have hv : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  rw [heatError_eq_cdf_gaussianReal, TauCeti.Probability.cdf_gaussianReal_eq 0 hv]
  have hsqrt : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
    have h4 : 2 * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 := by
      push_cast
      ring
    rw [h4, Real.sqrt_sq (by positivity)]
  rw [sub_zero, hsqrt]

@[simp]
theorem heatError_zero : heatError 0 = 1 / 2 := by
  simp [heatError_eq_erf]

/-- Reflection symmetry $F(-\xi) = 1 - F(\xi)$ used in the proof of Lemma 1 (`main.tex`,
line 87). -/
@[simp]
theorem heatError_neg (ξ : ℝ) : heatError (-ξ) = 1 - heatError ξ := by
  rw [heatError_eq_erf, heatError_eq_erf, neg_div, erf_neg]
  ring

/-- Strict positivity $0 < F(\xi)$ for all $\xi \in \mathbb{R}$. -/
theorem heatError_pos (ξ : ℝ) : 0 < heatError ξ := by
  rw [heatError_eq_cdf_gaussianReal]
  exact TauCeti.Probability.cdf_gaussianReal_pos 0 two_ne_zero ξ

/-- Strict upper bound $F(\xi) < 1$ for all $\xi \in \mathbb{R}$. -/
theorem heatError_lt_one (ξ : ℝ) : heatError ξ < 1 := by
  rw [heatError_eq_cdf_gaussianReal]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 two_ne_zero ξ

/-- The normalized error function $F$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_heatError : StrictMono heatError := by
  intro x y hxy
  rw [heatError_eq_cdf_gaussianReal, heatError_eq_cdf_gaussianReal]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 two_ne_zero hxy

/-- Monotonicity of $F$. -/
theorem monotone_heatError : Monotone heatError :=
  strictMono_heatError.monotone

/-- For $y < x$, the difference $F(x) - F(y)$ is strictly positive. -/
theorem heatError_sub_pos {x y : ℝ} (hyx : y < x) :
    0 < heatError x - heatError y :=
  sub_pos.2 (strictMono_heatError hyx)

/-- For $y < x$, the difference $F(x) - F(y)$ is strictly less than $1$. -/
theorem heatError_sub_lt_one (x y : ℝ) :
    heatError x - heatError y < 1 := by
  linarith [heatError_lt_one x, heatError_pos y]

/-- The derivative of $F(\xi)$ is $F'(\xi) = \frac{1}{2\sqrt{\pi}} e^{-\xi^2/4}$. -/
theorem hasDerivAt_heatError (ξ : ℝ) :
    HasDerivAt heatError (1 / (2 * √π) * rexp (-ξ ^ 2 / 4)) ξ := by
  have h := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 (v := (2 : ℝ≥0)) two_ne_zero ξ
  rw [gaussianPDFReal_zero_two] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall heatError_eq_cdf_gaussianReal)

@[simp]
theorem deriv_heatError (ξ : ℝ) :
    deriv heatError ξ = 1 / (2 * √π) * rexp (-ξ ^ 2 / 4) :=
  (hasDerivAt_heatError ξ).deriv

@[fun_prop]
theorem differentiable_heatError : Differentiable ℝ heatError :=
  fun ξ => (hasDerivAt_heatError ξ).differentiableAt

@[fun_prop]
theorem continuous_heatError : Continuous heatError :=
  differentiable_heatError.continuous

/-- Strict positivity of $F'(\xi) = \frac{1}{2\sqrt{\pi}} e^{-\xi^2/4} > 0$. -/
theorem deriv_heatError_pos (ξ : ℝ) : 0 < deriv heatError ξ := by
  rw [deriv_heatError]
  positivity

theorem deriv_heatError_ne_zero (ξ : ℝ) : deriv heatError ξ ≠ 0 :=
  (deriv_heatError_pos ξ).ne'

/-- Upper bound $F'(x) = \frac{1}{2\sqrt{\pi}} e^{-x^2/4} < 1$ used in the proof of Lemma 1
(`main.tex`, line 88). -/
theorem deriv_heatError_lt_one (ξ : ℝ) : deriv heatError ξ < 1 := by
  rw [deriv_heatError]
  have hexp : rexp (-ξ ^ 2 / 4) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg ξ])
  have hpi : 1 < 2 * √π := by
    have h1 : (1 : ℝ) < π := one_lt_two.trans_le Real.two_le_pi
    have h2 : 1 < √π := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one h1
    linarith
  have hdiv : 1 / (2 * √π) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hle : 1 / (2 * √π) * rexp (-ξ ^ 2 / 4) ≤ 1 / (2 * √π) * 1 :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  linarith

/-- The 1-Lipschitz increment bound $F(y) - F(x) \le y - x$ for $x \le y$ (`main.tex`,
lines 88–90). -/
theorem heatError_sub_le {x y : ℝ} (hxy : x ≤ y) :
    heatError y - heatError x ≤ y - x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope heatError (deriv heatError) hlt
      continuous_heatError.continuousOn
      (fun z _ => (hasDerivAt_heatError z).congr_deriv (deriv_heatError z).symm)
    have hpos : 0 < y - x := sub_pos.2 hlt
    have hslope : (heatError y - heatError x) / (y - x) ≤ 1 := by
      rw [← hc]
      exact (deriv_heatError_lt_one c).le
    exact (div_le_one hpos).1 hslope

/-- The error function $F$ is Lipschitz with constant $1$ (`main.tex`, line 88). -/
theorem lipschitzWith_one_heatError : LipschitzWith 1 heatError := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 (monotone_heatError hyx)),
      abs_of_nonneg (sub_nonneg.2 hyx)]
    exact heatError_sub_le hyx
  · rw [← abs_neg (heatError x - heatError y), ← abs_neg (x - y), neg_sub, neg_sub,
      abs_of_nonneg (sub_nonneg.2 (monotone_heatError hxy)),
      abs_of_nonneg (sub_nonneg.2 hxy)]
    exact heatError_sub_le hxy

/-- The second derivative of $F$ satisfies $F''(\xi) = -(\xi / 2) F'(\xi)$ (`main.tex`,
lines 50 and 117). -/
theorem hasDerivAt_deriv_heatError (ξ : ℝ) :
    HasDerivAt (deriv heatError) (-(ξ / 2) * deriv heatError ξ) ξ := by
  have hquad : HasDerivAt (fun s : ℝ => -s ^ 2 / 4) (-(ξ / 2)) ξ := by
    convert (((hasDerivAt_pow 2 ξ).neg).div_const (4 : ℝ)) using 1
    ring
  have hexp : HasDerivAt (fun s : ℝ => 1 / (2 * √π) * rexp (-s ^ 2 / 4))
      (1 / (2 * √π) * (rexp (-ξ ^ 2 / 4) * -(ξ / 2))) ξ :=
    (hquad.exp).const_mul (1 / (2 * √π))
  have hcongr : (fun s : ℝ => 1 / (2 * √π) * rexp (-s ^ 2 / 4)) = deriv heatError :=
    funext fun s => (deriv_heatError s).symm
  rw [hcongr] at hexp
  convert hexp using 1
  rw [deriv_heatError]
  ring

@[simp]
theorem deriv2_heatError (ξ : ℝ) :
    deriv (deriv heatError) ξ = -(ξ / 2) * deriv heatError ξ :=
  (hasDerivAt_deriv_heatError ξ).deriv

/-- Asymptotic limit $\lim_{\xi \to -\infty} F(\xi) = 0$ (`main.tex`, line 57:
$F(-\infty) = 0$). -/
theorem tendsto_heatError_atBot : Tendsto heatError atBot (𝓝 0) := by
  have hlin : Tendsto (fun ξ : ℝ => ξ / 2) atBot atBot :=
    Tendsto.atBot_div_const two_pos tendsto_id
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_erf_atBot.comp hlin)).div_const (2 : ℝ)
  have hzero : (1 + (-1 : ℝ)) / 2 = 0 := by ring
  rw [hzero] at h
  exact h.congr fun ξ => (heatError_eq_erf ξ).symm

/-- Asymptotic limit $\lim_{\xi \to +\infty} F(\xi) = 1$ (`main.tex`, line 57:
$F(+\infty) = 1$). -/
theorem tendsto_heatError_atTop : Tendsto heatError atTop (𝓝 1) := by
  have hlin : Tendsto (fun ξ : ℝ => ξ / 2) atTop atTop :=
    Tendsto.atTop_div_const two_pos tendsto_id
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_erf_atTop.comp hlin)).div_const (2 : ℝ)
  have hone : (1 + (1 : ℝ)) / 2 = 1 := by ring
  rw [hone] at h
  exact h.congr fun ξ => (heatError_eq_erf ξ).symm

/-- For constant diffusion $a > 0$, any affine-rescaled error profile
$v(\xi) = C_1 F(\xi / a) + C_2$ satisfies the linear self-similar heat ODE
$a^2 v''(\xi) = -(\xi / 2) v'(\xi)$ (`main.tex`, lines 50–51). -/
theorem selfSimilar_heat_ode_of_affine_heatError {a : ℝ} (ha : a ≠ 0) (C₁ C₂ ξ : ℝ) :
    let v : ℝ → ℝ := fun x => C₁ * heatError (x / a) + C₂
    a ^ 2 * deriv (deriv v) ξ = -(ξ / 2) * deriv v ξ := by
  intro v
  have hv' : ∀ x : ℝ, HasDerivAt v (C₁ / a * deriv heatError (x / a)) x := by
    intro x
    have hdiv : HasDerivAt (fun s : ℝ => s / a) (1 / a) x := by
      simpa using (hasDerivAt_id x).div_const a
    have h2 : HasDerivAt heatError (deriv heatError (x / a)) (x / a) :=
      (hasDerivAt_heatError (x / a)).congr_deriv (deriv_heatError _).symm
    have hcomp := h2.comp x hdiv
    have hmul : HasDerivAt v (C₁ * (deriv heatError (x / a) * (1 / a))) x :=
      (hcomp.const_mul C₁).add_const C₂
    refine hmul.congr_deriv ?_
    ring
  have hderiv_v : deriv v = fun x => C₁ / a * deriv heatError (x / a) :=
    funext fun x => (hv' x).deriv
  have hv'' :
      HasDerivAt (deriv v)
        (C₁ / a ^ 2 * (-(ξ / (2 * a)) * deriv heatError (ξ / a))) ξ := by
    rw [hderiv_v]
    have hdiv : HasDerivAt (fun s : ℝ => s / a) (1 / a) ξ := by
      simpa using (hasDerivAt_id ξ).div_const a
    have hcomp := (hasDerivAt_deriv_heatError (ξ / a)).comp ξ hdiv
    have hmul : HasDerivAt (fun x => C₁ / a * deriv heatError (x / a))
        ((C₁ / a) * ((-(ξ / a / 2) * deriv heatError (ξ / a)) * (1 / a))) ξ :=
      hcomp.const_mul (C₁ / a)
    refine hmul.congr_deriv ?_
    ring
  rw [hv''.deriv, hderiv_v]
  field_simp

end Papers.arxiv_2210_16546

end
