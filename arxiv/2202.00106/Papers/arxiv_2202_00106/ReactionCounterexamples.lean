module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2202_00106.Regularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Counterexamples to the Global Strong Comparison Principle with Reaction

This module formalizes the explicit family of counterexamples to the global Strong Comparison
Principle for one-dimensional degenerate $p$-Laplacian Dirichlet problems with convection and a
strictly increasing linear reaction term $\varphi(x, s) = \lambda s$ ($\lambda > 0$) on $(-1, 1)$
under standard Lean axioms.

For $p > 2$, $\frac{p}{p - 2} < \theta_1 < \theta_2$, and $\lambda \ge 2(p - 1)^2(\theta_2 - 1)
\theta_2^{p - 1}$, the radial power functions $u_\theta(x) = 1 - |x|^\theta$ ($\theta = \theta_1,
\theta_2$) are genuine $W_0^{1,p}(-1, 1)$ weak solutions satisfying structural monotonicity
(`HypothesisM`), bounded sources $f_{\theta_1}, f_{\theta_2} \in L^\infty(-1, 1)$ with
$f_{\theta_1}(x) < f_{\theta_2}(x)$ on $(-1, 1) \setminus \{0\}$ (`HypothesisHpm1` and
`HypothesisH0`), and $u_{\theta_1}(x) < u_{\theta_2}(x)$ on $(-1, 1) \setminus \{0\}$, yet they
touch at the interior critical point $x = 0$ with $u_{\theta_1}(0) = u_{\theta_2}(0) = 1$. Both
the explicit polynomial-power convection velocity and the general class of $C^1([-1, 1])$
nondecreasing convection velocities (including the driftless case $b \equiv 0$) are formalized.

## Main declarations

* `Papers.«arxiv-2202.00106».powerSolution`, `Papers.«arxiv-2202.00106».powerSource`:
  the test function $u_\theta(x) = 1 - |x|^\theta$ and its associated $p$-Laplacian source
  $f_\theta(x) = (p - 1)\theta^{p - 1}(\theta - 1)|x|^{(\theta - 1)(p - 1) - 1}
  + \theta b(x)\,\mathrm{sgn}(x)|x|^{\theta - 1} + \varphi(1 - |x|^\theta)$, together with spatial
  derivatives, $C^1$ regularity, $\theta$-derivatives, and `IsDirichletWeakSolution` verification.
* `Papers.«arxiv-2202.00106».counterexampleDrift`:
  the explicit convection velocity
  $b(x) = (p - 1)^2(\theta_1 - 1)\theta_1^{p - 2}|x|^{(p - 2)(\theta_2 - 1) - 2} x$, with its
  $\mathrm{sgn}(x)$ representation, $C^1$ derivative formula, nonnegativity, vanishing derivative
  at $0$, and interior zero locus $\{0\}$.
* `Papers.«arxiv-2202.00106».IsCounterexampleDrift`:
  the general $C^1([-1, 1])$ convection-velocity class with $b(0) = b'(0) = 0$, $b' \ge 0$ on
  $[-1, 1]$, and $0 \le b(x)/x \le (p - 1)^2(\theta_1 - 1)\theta_1^{p - 2}
  |x|^{(p - 2)(\theta_2 - 1) - 2}$ for $0 < |x| \le 1$, inhabited by both $b \equiv 0$ and
  `counterexampleDrift p θ₁ θ₂`.
* `Papers.«arxiv-2202.00106».hasDerivAt_powerSource_theta`,
  `Papers.«arxiv-2202.00106».hasDerivAt_powerSource_linear_theta`,
  `Papers.«arxiv-2202.00106».hasDerivAt_powerSource_pos_of_drift_ratio_bounds`,
  `Papers.«arxiv-2202.00106».drift_ratio_lower_lt_upper_gap`:
  $\theta$-differentiation identities, sufficient bounds on $b(x)/x$ for $\partial_\theta f_\theta
  > 0$ on $(-1, 1) \setminus \{0\}$, and the gap identity between lower and upper bounds.
* `Papers.«arxiv-2202.00106».IsCounterexampleDrift.strong_comparison_counterexample`,
  `Papers.«arxiv-2202.00106».counterexampleDrift_strong_comparison_counterexample`,
  `Papers.«arxiv-2202.00106».concrete_counterexample_p3_theta4_theta5`:
  complete counterexample theorems for the general admissible drift class, the explicit drift
  `counterexampleDrift`, and the concrete instantiation $(p, \theta_1, \theta_2, \lambda) =
  (3, 4, 5, 10000)$.

## Source correspondence

* Section 1.2 (`\label{ss:weak-counter}`), Example `\label{exam-counter}` (`\eqref{e:u_theta}`,
  `\eqref{e:f_theta}`, `\eqref{eq:intro:comparison}`, `\eqref{e:df/d_theta>0}`, `\eqref{e:p,theta}`,
  `\eqref{e:b(x)}`, `\eqref{e:varphi(x)}`, `\eqref{e:b'(x)}`, `\eqref{eq:du/d_theta}`,
  `\eqref{eq:df/d_theta}`, `\eqref{e:df/d_theta}`, `\eqref{ineq:b(x)/x}`, `\eqref{eq:b(x)}`,
  `\eqref{eq:varphi(x)}`, `\eqref{cond:b(x)/x}`) in `arXiv:2202.00106v1`.
* Section 1.2, Example `\label{exam-counter_mod}` and Cuesta–Takáč driftless specialization
  $b \equiv 0$ in `arXiv:2202.00106v1`.
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Private algebraic and analytic helpers for signed powers -/

private lemma rpow_eq_rpow_sub_one_mul {t : ℝ} (ht : 0 < t) (α : ℝ) :
    t ^ α = t ^ (α - 1) * t :=
  calc
    t ^ α = t ^ ((α - 1) + 1) := by rw [sub_add_cancel]
    _ = t ^ (α - 1) * t := by rw [Real.rpow_add ht, Real.rpow_one]

private lemma abs_rpow_sub_one_mul_eq_mul_sign (α x : ℝ) :
    |x| ^ (α - 1) * x = |x| ^ α * Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx, rpow_eq_rpow_sub_one_mul (neg_pos.mpr hx) α]
    ring
  · rw [mul_zero, Real.sign_zero, mul_zero]
  · rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one, rpow_eq_rpow_sub_one_mul hx α]

private lemma pLaplaceFlux_eq_abs_rpow_mul_sign (q x : ℝ) :
    pLaplaceFlux q x = |x| ^ (q - 1) * Real.sign x := by
  rw [pLaplaceFlux_apply, show q - 2 = (q - 1) - 1 by ring, abs_rpow_sub_one_mul_eq_mul_sign]

private lemma mul_sign_eq_div_mul_abs {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    y * Real.sign x = (y / x) * |x| := by
  have hcancel := div_mul_cancel₀ y hx
  rcases hx.lt_or_gt with hlt | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; linarith
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; linarith

private lemma one_lt_of_div_sub_two_lt {p θ : ℝ} (hp : 2 < p) (hθ : p / (p - 2) < θ) :
    1 < θ := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have h1 : 1 < p / (p - 2) := (one_lt_div hp2).mpr (by linarith)
  exact h1.trans hθ

private lemma two_lt_mul_sub_one_of_div_sub_two_lt {p θ : ℝ} (hp : 2 < p)
    (hθ : p / (p - 2) < θ) : 2 < (p - 2) * (θ - 1) := by
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hlt := (div_lt_iff₀ hp2).mp hθ
  linarith

private lemma one_lt_source_exp_of_div_sub_two_lt {p θ : ℝ} (hp : 2 < p)
    (hθ : p / (p - 2) < θ) : 1 < (θ - 1) * (p - 1) - 1 := by
  have h1 : 1 < θ := one_lt_of_div_sub_two_lt hp hθ
  have h2 : 2 < (p - 2) * (θ - 1) := two_lt_mul_sub_one_of_div_sub_two_lt hp hθ
  nlinarith

private lemma hasDerivAt_abs_rpow {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ θ) (θ * |x| ^ (θ - 1) * Real.sign x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ θ) (θ * (-x) ^ (θ - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')
    have hcomp := hd.comp x (hasDerivAt_id x).neg
    rw [show θ * (-x) ^ (θ - 1) * (-1) = θ * |x| ^ (θ - 1) * Real.sign x by
      rw [abs_of_neg hx, Real.sign_of_neg hx]] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht ↦ by
        change |t| ^ θ = (-t) ^ θ
        rw [abs_of_neg ht])
  · rw [Real.sign_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (pLaplaceFlux θ) (𝓝[≠] 0) (𝓝 0) := by
      simpa [pLaplaceFlux_zero] using
        ((continuous_pLaplaceFlux hθ).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul,
      pLaplaceFlux_eq_abs_rpow_mul_sign]
    rcases hs.lt_or_gt with hlt | hgt
    · rw [abs_of_neg hlt, Real.sign_of_neg hlt, rpow_eq_rpow_sub_one_mul (neg_pos.mpr hlt) θ]
      field_simp [hs]
    · rw [abs_of_pos hgt, Real.sign_of_pos hgt, mul_one, rpow_eq_rpow_sub_one_mul hgt θ]
      field_simp [hs]
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ θ) (θ * x ^ (θ - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    rw [show θ * x ^ (θ - 1) = θ * |x| ^ (θ - 1) * Real.sign x by
      rw [abs_of_pos hx, Real.sign_of_pos hx, mul_one]] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
        change |t| ^ θ = t ^ θ
        rw [abs_of_pos ht])

/-! ### Radial power test solutions $u_\theta(x) = 1 - |x|^\theta$ -/

/-- Radial power test function $u_\theta(x) = 1 - |x|^\theta$ on $[-1, 1]$. -/
noncomputable def powerSolution (θ x : ℝ) : ℝ := 1 - |x| ^ θ

theorem powerSolution_def : powerSolution = fun θ x ↦ 1 - |x| ^ θ := by rfl

@[simp]
theorem powerSolution_apply (θ x : ℝ) : powerSolution θ x = 1 - |x| ^ θ := by rfl

/-- Homogeneous Dirichlet boundary value at $-1$: $u_\theta(-1) = 0$. -/
theorem powerSolution_neg_one (θ : ℝ) : powerSolution θ (-1) = 0 := by
  rw [powerSolution_apply, abs_neg, abs_one, Real.one_rpow, sub_self]

/-- Homogeneous Dirichlet boundary value at $1$: $u_\theta(1) = 0$. -/
theorem powerSolution_one (θ : ℝ) : powerSolution θ 1 = 0 := by
  rw [powerSolution_apply, abs_one, Real.one_rpow, sub_self]

/-- Value of $u_\theta$ at the origin for $\theta > 0$: $u_\theta(0) = 1$. -/
theorem powerSolution_zero {θ : ℝ} (hθ : 0 < θ) : powerSolution θ 0 = 1 := by
  rw [powerSolution_apply, abs_zero, Real.zero_rpow hθ.ne', sub_zero]

/-- Evenness of $x \mapsto u_\theta(x)$. -/
theorem powerSolution_neg (θ x : ℝ) : powerSolution θ (-x) = powerSolution θ x := by
  rw [powerSolution_apply, powerSolution_apply, abs_neg]

/-- Spatial derivative of $u_\theta(x) = 1 - |x|^\theta$ on $\mathbb{R}$ for $\theta > 1$:
$u_\theta'(x) = -\theta |x|^{\theta - 1}\,\mathrm{sgn}(x)$. -/
theorem hasDerivAt_powerSolution {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    HasDerivAt (powerSolution θ) (-θ * |x| ^ (θ - 1) * Real.sign x) x := by
  have hd := (hasDerivAt_abs_rpow hθ x).const_sub 1
  simpa [powerSolution_def, neg_mul] using hd

/-- Formula for `deriv (powerSolution θ)` for $\theta > 1$ in terms of $\mathrm{sgn}(x)$. -/
theorem deriv_powerSolution {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    deriv (powerSolution θ) x = -θ * |x| ^ (θ - 1) * Real.sign x :=
  (hasDerivAt_powerSolution hθ x).deriv

/-- Equivalent formula $u_\theta'(x) = -\theta |x|^{\theta - 2} x$ for $\theta > 1$. -/
theorem deriv_powerSolution_eq_mul_self {θ : ℝ} (hθ : 1 < θ) (x : ℝ) :
    deriv (powerSolution θ) x = -θ * |x| ^ (θ - 2) * x := by
  rw [deriv_powerSolution hθ, mul_assoc (-θ), ← abs_rpow_sub_one_mul_eq_mul_sign (θ - 1),
    show θ - 1 - 1 = θ - 2 by ring, ← mul_assoc]

/-- Continuous differentiability $u_\theta \in C^1(\mathbb{R})$ for $\theta > 1$. -/
theorem contDiff_powerSolution {θ : ℝ} (hθ : 1 < θ) : ContDiff ℝ 1 (powerSolution θ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_powerSolution hθ x).differentiableAt, ?_⟩
  have heq : deriv (powerSolution θ) = fun x ↦ -θ * pLaplaceFlux θ x := by
    ext x
    rw [deriv_powerSolution hθ, pLaplaceFlux_eq_abs_rpow_mul_sign, mul_assoc]
  rw [heq]
  exact continuous_const.mul (continuous_pLaplaceFlux hθ)

/-- Partial derivative of $\theta \mapsto u_\theta(x)$ at any $\theta > 0$:
$\partial_\theta u_\theta(x) = -|x|^\theta \log |x|$, which is nonnegative on
$[-1, 1] \setminus \{0\}$ and vanishes at $x = 0$. -/
theorem hasDerivAt_powerSolution_theta {θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    HasDerivAt (fun τ ↦ powerSolution τ x) (-(|x| ^ θ * Real.log |x|)) θ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [abs_zero, Real.log_zero, mul_zero, neg_zero]
    exact (hasDerivAt_const θ (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hθ) fun τ (hτ : 0 < τ) ↦ by
        dsimp only; rw [powerSolution_zero hτ])
  · simpa [powerSolution_apply] using
      (Real.hasStrictDerivAt_const_rpow (abs_pos.mpr hx) θ).hasDerivAt.const_sub 1

/-- Nonnegativity of $\partial_\theta u_\theta(x) = -|x|^\theta \log |x|$ on $[-1, 1]$. -/
theorem partialDeriv_powerSolution_theta_nonneg (θ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    0 ≤ -(|x| ^ θ * Real.log |x|) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  · have hle1 : |x| ≤ 1 := abs_le.mpr hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) θ)
      (Real.log_nonpos (abs_nonneg x) hle1))

/-- Strict ordering $u_{\theta_1}(x) < u_{\theta_2}(x)$ on $(-1, 1) \setminus \{0\}$ whenever
$\theta_1 < \theta_2$. -/
theorem powerSolution_lt_of_lt {θ₁ θ₂ x : ℝ} (hθ : θ₁ < θ₂) (hx : x ∈ Set.Ioo (-1) 1 \ {0}) :
    powerSolution θ₁ x < powerSolution θ₂ x := by
  rw [powerSolution_apply, powerSolution_apply, sub_lt_sub_iff_left]
  exact Real.rpow_lt_rpow_of_exponent_gt (abs_pos.mpr hx.2) (abs_lt.mpr hx.1) hθ

/-- Interior coincidence set $P_0(u_{\theta_1}, u_{\theta_2}) = \{0\}$ for
$0 < \theta_1 < \theta_2$. -/
theorem coincidenceSet_powerSolution {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    coincidenceSet (powerSolution θ₁) (powerSolution θ₂) = {0} := by
  ext x
  rw [mem_coincidenceSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxIoo, heq⟩ ↦ ?_, fun hx0 ↦ ?_⟩
  · by_contra hx0
    exact (powerSolution_lt_of_lt hθ ⟨hxIoo, hx0⟩).ne heq
  · subst hx0
    exact ⟨⟨by norm_num, by norm_num⟩,
      by rw [powerSolution_zero hθ₁, powerSolution_zero (hθ₁.trans hθ)]⟩

/-- Interior strict comparison set $P_1(u_{\theta_1}, u_{\theta_2}) = (-1, 1) \setminus \{0\}$ for
$0 < \theta_1 < \theta_2$. -/
theorem strictComparisonSet_powerSolution {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ : θ₁ < θ₂) :
    strictComparisonSet (powerSolution θ₁) (powerSolution θ₂) = Set.Ioo (-1) 1 \ {0} := by
  ext x
  rw [mem_strictComparisonSet_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hxIoo, hlt⟩ ↦ ⟨hxIoo, fun hx0 ↦ ?_⟩, fun hx ↦ ⟨hx.1, powerSolution_lt_of_lt hθ hx⟩⟩
  subst hx0
  rw [powerSolution_zero hθ₁, powerSolution_zero (hθ₁.trans hθ)] at hlt
  exact hlt.false

/-! ### Explicit source $f_\theta$ and weak-solution verification -/

/-- Explicit $p$-Laplacian flux of $u_\theta'$:
$|u_\theta'(x)|^{p - 2} u_\theta'(x) = -\theta^{p - 1} |x|^{(\theta - 1)(p - 1) - 1} x$ for
$p > 1$ and $\theta > 1$. -/
theorem pLaplaceFlux_deriv_powerSolution {p θ : ℝ} (hp : 1 < p) (hθ : 1 < θ) (x : ℝ) :
    pLaplaceFlux p (deriv (powerSolution θ) x) =
      -(θ ^ (p - 1)) * |x| ^ ((θ - 1) * (p - 1) - 1) * x := by
  have hθ0 : 0 ≤ θ := by linarith
  have hr : 1 < (θ - 1) * (p - 1) + 1 := by
    linarith [mul_pos (sub_pos.mpr hθ) (sub_pos.mpr hp)]
  have hflux_r : ∀ y : ℝ, |y| ^ ((θ - 1) * (p - 1) - 1) * y =
      pLaplaceFlux ((θ - 1) * (p - 1) + 1) y := fun y ↦ by
    rw [pLaplaceFlux_apply]; ring_nf
  rw [deriv_powerSolution hθ, mul_assoc (-θ), ← pLaplaceFlux_eq_abs_rpow_mul_sign,
    neg_mul, pLaplaceFlux_neg, mul_assoc (-(θ ^ (p - 1))), hflux_r]
  rcases le_total 0 x with hx | hx
  · rw [pLaplaceFlux_of_nonneg hθ hx,
      pLaplaceFlux_of_nonneg hp (mul_nonneg hθ0 (Real.rpow_nonneg hx _)),
      Real.mul_rpow hθ0 (Real.rpow_nonneg hx _), ← Real.rpow_mul hx,
      pLaplaceFlux_of_nonneg hr hx, show (θ - 1) * (p - 1) + 1 - 1 = (θ - 1) * (p - 1) by ring,
      neg_mul]
  · rw [pLaplaceFlux_of_nonpos hθ hx, mul_neg, pLaplaceFlux_neg,
      pLaplaceFlux_of_nonneg hp (mul_nonneg hθ0 (Real.rpow_nonneg (neg_nonneg.mpr hx) _)),
      Real.mul_rpow hθ0 (Real.rpow_nonneg (neg_nonneg.mpr hx) _),
      ← Real.rpow_mul (neg_nonneg.mpr hx), pLaplaceFlux_of_nonpos hr hx,
      show (θ - 1) * (p - 1) + 1 - 1 = (θ - 1) * (p - 1) by ring]
    ring

/-- Classical derivative of $x \mapsto |u_\theta'(x)|^{p - 2} u_\theta'(x)$ away from $x = 0$ for
$p > 1$ and $\theta > 1$. -/
theorem hasDerivAt_pLaplaceFlux_deriv_powerSolution {p θ : ℝ} (hp : 1 < p) (hθ : 1 < θ)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ pLaplaceFlux p (deriv (powerSolution θ) t))
      (-(p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1)) x := by
  have heq : (fun t ↦ pLaplaceFlux p (deriv (powerSolution θ) t)) =
      fun t ↦ -(θ ^ (p - 1)) * (|t| ^ ((θ - 1) * (p - 1) - 1) * t) := by
    ext t; rw [pLaplaceFlux_deriv_powerSolution hp hθ, mul_assoc]
  rw [heq]
  rcases hx.lt_or_gt with hlt | hgt
  · have hd : HasDerivAt (fun s : ℝ ↦ s ^ ((θ - 1) * (p - 1)))
        (((θ - 1) * (p - 1)) * (-x) ^ ((θ - 1) * (p - 1) - 1)) (-x) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hlt).ne')
    have hcomp := ((hd.comp x (hasDerivAt_id x).neg).neg).const_mul (-(θ ^ (p - 1)))
    rw [show -(θ ^ (p - 1)) * -(((θ - 1) * (p - 1)) * (-x) ^ ((θ - 1) * (p - 1) - 1) * (-1)) =
        -(p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) by
      rw [abs_of_neg hlt]; ring] at hcomp
    refine hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun t ht ↦ ?_)
    change -(θ ^ (p - 1)) * (|t| ^ ((θ - 1) * (p - 1) - 1) * t) =
      -(θ ^ (p - 1)) * -((-t) ^ ((θ - 1) * (p - 1)))
    rw [abs_of_neg ht, rpow_eq_rpow_sub_one_mul (neg_pos.mpr ht) ((θ - 1) * (p - 1))]
    ring
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ ((θ - 1) * (p - 1)))
        (((θ - 1) * (p - 1)) * x ^ ((θ - 1) * (p - 1) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    have hcomp := hd.const_mul (-(θ ^ (p - 1)))
    rw [show -(θ ^ (p - 1)) * (((θ - 1) * (p - 1)) * x ^ ((θ - 1) * (p - 1) - 1)) =
        -(p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) by
      rw [abs_of_pos hgt]; ring] at hcomp
    refine hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun t ht ↦ ?_)
    change -(θ ^ (p - 1)) * (|t| ^ ((θ - 1) * (p - 1) - 1) * t) =
      -(θ ^ (p - 1)) * t ^ ((θ - 1) * (p - 1))
    rw [abs_of_pos ht, rpow_eq_rpow_sub_one_mul ht ((θ - 1) * (p - 1))]

/-- Source function $f_\theta(x)$ associated to $u_\theta(x) = 1 - |x|^\theta$ for convection
velocity $b : \mathbb{R} \to \mathbb{R}$ and autonomous reaction $\varphi : \mathbb{R} \to
\mathbb{R}$:
$f_\theta(x) = (p - 1)\theta^{p - 1}(\theta - 1)|x|^{(\theta - 1)(p - 1) - 1}
+ \theta b(x)\,\mathrm{sgn}(x)|x|^{\theta - 1} + \varphi(1 - |x|^\theta)$. -/
noncomputable def powerSource (p θ : ℝ) (b φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) +
    θ * b x * Real.sign x * |x| ^ (θ - 1) + φ (1 - |x| ^ θ)

theorem powerSource_def :
    powerSource = fun p θ b φ x ↦
      (p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) +
        θ * b x * Real.sign x * |x| ^ (θ - 1) + φ (1 - |x| ^ θ) := by rfl

@[simp]
theorem powerSource_apply (p θ : ℝ) (b φ : ℝ → ℝ) (x : ℝ) :
    powerSource p θ b φ x =
      (p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) +
        θ * b x * Real.sign x * |x| ^ (θ - 1) + φ (1 - |x| ^ θ) := by rfl

/-- Evaluation of $f_\theta(0) = \varphi(1)$ whenever $\theta > 0$ and
$(\theta - 1)(p - 1) \ne 1$. -/
theorem powerSource_zero {p θ : ℝ} (hθ : 0 < θ) (hexp : (θ - 1) * (p - 1) - 1 ≠ 0)
    (b φ : ℝ → ℝ) : powerSource p θ b φ 0 = φ 1 := by
  rw [powerSource_apply, abs_zero, Real.zero_rpow hexp, Real.sign_zero, Real.zero_rpow hθ.ne']
  ring

/-- Continuity of $f_\theta$ on $[-1, 1]$ when $\theta > 1$, $(\theta - 1)(p - 1) \ge 1$,
$b \in C([-1, 1])$, and $\varphi \in C(\mathbb{R})$. -/
theorem continuousOn_powerSource {p θ : ℝ} {b φ : ℝ → ℝ} (hθ : 1 < θ)
    (hexp : 0 ≤ (θ - 1) * (p - 1) - 1) (hb : ContinuousOn b (Set.Icc (-1) 1))
    (hφ : Continuous φ) : ContinuousOn (powerSource p θ b φ) (Set.Icc (-1) 1) := by
  have heq : powerSource p θ b φ = fun x ↦
      (p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) +
        θ * b x * pLaplaceFlux θ x + φ (powerSolution θ x) := by
    ext x
    rw [powerSource_apply, pLaplaceFlux_eq_abs_rpow_mul_sign, powerSolution_apply]
    ring
  rw [heq]
  have hc1 : ContinuousOn
      (fun x : ℝ ↦ (p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1))
      (Set.Icc (-1) 1) :=
    (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hexp)).continuousOn
  have hc2 : ContinuousOn (fun x : ℝ ↦ θ * b x * pLaplaceFlux θ x) (Set.Icc (-1) 1) :=
    (continuousOn_const.mul hb).mul (continuous_pLaplaceFlux hθ).continuousOn
  have hc3 : ContinuousOn (fun x : ℝ ↦ φ (powerSolution θ x)) (Set.Icc (-1) 1) :=
    (hφ.comp (contDiff_powerSolution hθ).continuous).continuousOn
  exact (hc1.add hc2).add hc3

/-- Boundedness $f_\theta \in L^\infty(-1, 1)$ when $\theta > 1$, $(\theta - 1)(p - 1) \ge 1$,
$b \in C([-1, 1])$, and $\varphi \in C(\mathbb{R})$. -/
theorem memLp_powerSource {p θ : ℝ} {b φ : ℝ → ℝ} (hθ : 1 < θ)
    (hexp : 0 ≤ (θ - 1) * (p - 1) - 1) (hb : ContinuousOn b (Set.Icc (-1) 1))
    (hφ : Continuous φ) :
    MemLp (powerSource p θ b φ) ⊤ (volume.restrict (Set.Ioo (-1) 1)) := by
  have hc := continuousOn_powerSource hθ hexp hb hφ
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact memLp_top_of_bound
    ((hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    C ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hC x (Set.Ioo_subset_Icc_self hx))

/-- For any $p > 1$, $\theta > 1$ with $(\theta - 1)(p - 1) \ge 1$, $b \in C([-1, 1])$, and
$\varphi \in C(\mathbb{R})$, $u_\theta(x) = 1 - |x|^\theta$ is a genuine homogeneous Dirichlet
weak solution of $-(|u'|^{p - 2} u')' - b(x) u' + \varphi(u) = f_\theta(x)$ on $(-1, 1)$. -/
theorem isDirichletWeakSolution_powerSolution {p θ : ℝ} {b φ : ℝ → ℝ} (hp : 1 < p) (hθ : 1 < θ)
    (hexp : 0 ≤ (θ - 1) * (p - 1) - 1) (hb : ContinuousOn b (Set.Icc (-1) 1))
    (hφ : Continuous φ) :
    IsDirichletWeakSolution p b (fun _ s ↦ φ s) (powerSource p θ b φ) (powerSolution θ) := by
  rw [isDirichletWeakSolution_iff]
  refine ⟨?_, powerSolution_neg_one θ, powerSolution_one θ⟩
  refine isWeakSolutionOn_of_hasDerivAt_off_countable (S := {0}) (by norm_num) hp hb
    (hφ.comp continuous_snd).continuousOn (memLp_powerSource hθ hexp hb hφ)
    (contDiff_powerSolution hθ).contDiffOn (Set.countable_singleton 0) ?_
  rintro x ⟨_, hx0⟩
  have hne : x ≠ 0 := Set.mem_singleton_iff.not.mp hx0
  have hd := hasDerivAt_pLaplaceFlux_deriv_powerSolution hp hθ hne
  have hrhs : -(p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) =
      -b x * deriv (powerSolution θ) x + φ (powerSolution θ x) - powerSource p θ b φ x := by
    rw [deriv_powerSolution hθ, powerSolution_apply, powerSource_apply]
    ring
  rwa [hrhs] at hd

/-! ### Explicit convection velocity `counterexampleDrift` -/

/-- Explicit convection velocity
$b(x) = (p - 1)^2 (\theta_1 - 1) \theta_1^{p - 2} |x|^{(p - 2)(\theta_2 - 1) - 2} x$. -/
noncomputable def counterexampleDrift (p θ₁ θ₂ x : ℝ) : ℝ :=
  (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) * x

theorem counterexampleDrift_def :
    counterexampleDrift = fun p θ₁ θ₂ x ↦
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) * x := by rfl

@[simp]
theorem counterexampleDrift_apply (p θ₁ θ₂ x : ℝ) :
    counterexampleDrift p θ₁ θ₂ x =
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) * x := by rfl

/-- Equivalent sign representation
$b(x) = (p - 1)^2 (\theta_1 - 1) \theta_1^{p - 2}
|x|^{(p - 2)(\theta_2 - 1) - 1}\,\mathrm{sgn}(x)$. -/
theorem counterexampleDrift_eq_sign (p θ₁ θ₂ x : ℝ) :
    counterexampleDrift p θ₁ θ₂ x =
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 1) * Real.sign x := by
  rw [counterexampleDrift_apply, mul_assoc ((p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2)),
    show (p - 2) * (θ₂ - 1) - 2 = ((p - 2) * (θ₂ - 1) - 1) - 1 by ring,
    abs_rpow_sub_one_mul_eq_mul_sign, ← mul_assoc]

/-- Vanishing of `counterexampleDrift` at the origin: $b(0) = 0$. -/
theorem counterexampleDrift_zero (p θ₁ θ₂ : ℝ) : counterexampleDrift p θ₁ θ₂ 0 = 0 := by
  rw [counterexampleDrift_apply, mul_zero]

/-- Oddness of `counterexampleDrift`: $b(-x) = -b(x)$. -/
theorem counterexampleDrift_neg (p θ₁ θ₂ x : ℝ) :
    counterexampleDrift p θ₁ θ₂ (-x) = -counterexampleDrift p θ₁ θ₂ x := by
  rw [counterexampleDrift_apply, counterexampleDrift_apply, abs_neg, mul_neg]

private lemma counterexampleDrift_eq_const_mul_pLaplaceFlux (p θ₁ θ₂ x : ℝ) :
    counterexampleDrift p θ₁ θ₂ x =
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * pLaplaceFlux ((p - 2) * (θ₂ - 1)) x := by
  rw [counterexampleDrift_apply, pLaplaceFlux_apply, mul_assoc]

/-- Classical derivative of `counterexampleDrift` on $\mathbb{R}$ when $p > 2$ and
$\theta_2 > \frac{p}{p - 2}$:
$b'(x) = (p - 1)^2(\theta_1 - 1)\theta_1^{p - 2}[(p - 2)(\theta_2 - 1) - 1]
|x|^{(p - 2)(\theta_2 - 1) - 2}$. -/
theorem hasDerivAt_counterexampleDrift {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₂ : p / (p - 2) < θ₂)
    (x : ℝ) :
    HasDerivAt (counterexampleDrift p θ₁ θ₂)
      ((p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) *
        ((p - 2) * (θ₂ - 1) - 1) * |x| ^ ((p - 2) * (θ₂ - 1) - 2)) x := by
  have hq : 2 < (p - 2) * (θ₂ - 1) := two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₂
  have hd := (hasDerivAt_pLaplaceFlux hq x).const_mul ((p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2))
  rw [← mul_assoc] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
    counterexampleDrift_eq_const_mul_pLaplaceFlux p θ₁ θ₂ t)

/-- Formula for `deriv (counterexampleDrift p θ₁ θ₂)` when $p > 2$ and
$\theta_2 > \frac{p}{p - 2}$. -/
theorem deriv_counterexampleDrift {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₂ : p / (p - 2) < θ₂) (x : ℝ) :
    deriv (counterexampleDrift p θ₁ θ₂) x =
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) *
        ((p - 2) * (θ₂ - 1) - 1) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) :=
  (hasDerivAt_counterexampleDrift hp hθ₂ x).deriv

/-- Vanishing derivative $b'(0) = 0$ for `counterexampleDrift` when $p > 2$ and
$\theta_2 > \frac{p}{p - 2}$. -/
theorem deriv_counterexampleDrift_zero {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₂ : p / (p - 2) < θ₂) :
    deriv (counterexampleDrift p θ₁ θ₂) 0 = 0 := by
  have hq : 2 < (p - 2) * (θ₂ - 1) := two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₂
  rw [deriv_counterexampleDrift hp hθ₂, abs_zero, Real.zero_rpow (by linarith), mul_zero]

/-- Vanishing difference quotient $\lim_{x \to 0} b(x) / x = 0$ for `counterexampleDrift` when
$p > 2$ and $\theta_2 > \frac{p}{p - 2}$. -/
theorem tendsto_counterexampleDrift_div_zero {p θ₁ θ₂ : ℝ} (hp : 2 < p)
    (hθ₂ : p / (p - 2) < θ₂) :
    Tendsto (fun x ↦ counterexampleDrift p θ₁ θ₂ x / x) (𝓝[≠] 0) (𝓝 0) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp
    (hasDerivAt_counterexampleDrift (θ₁ := θ₁) hp hθ₂ 0)
  rw [← deriv_counterexampleDrift (θ₁ := θ₁) hp hθ₂ 0,
    deriv_counterexampleDrift_zero (θ₁ := θ₁) hp hθ₂] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [zero_add, counterexampleDrift_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

/-- Nonnegativity $b'(x) \ge 0$ of `deriv (counterexampleDrift p θ₁ θ₂)` when $p > 2$,
$\theta_1 \ge 1$, and $\theta_2 > \frac{p}{p - 2}$. -/
theorem deriv_counterexampleDrift_nonneg {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₁ : 1 ≤ θ₁)
    (hθ₂ : p / (p - 2) < θ₂) (x : ℝ) :
    0 ≤ deriv (counterexampleDrift p θ₁ θ₂) x := by
  have hq : 2 < (p - 2) * (θ₂ - 1) := two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₂
  rw [deriv_counterexampleDrift hp hθ₂]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
    (Real.rpow_nonneg (by linarith) _)) (by linarith)) (Real.rpow_nonneg (abs_nonneg x) _)

/-- Global $C^1(\mathbb{R})$ regularity of `counterexampleDrift` when $p > 2$ and
$\theta_2 > \frac{p}{p - 2}$. -/
theorem contDiff_counterexampleDrift {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₂ : p / (p - 2) < θ₂) :
    ContDiff ℝ 1 (counterexampleDrift p θ₁ θ₂) := by
  have hq : 2 < (p - 2) * (θ₂ - 1) := two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₂
  have heq : counterexampleDrift p θ₁ θ₂ =
      fun x ↦ (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * pLaplaceFlux ((p - 2) * (θ₂ - 1)) x :=
    funext (counterexampleDrift_eq_const_mul_pLaplaceFlux p θ₁ θ₂)
  rw [heq]
  exact contDiff_const.mul (contDiff_pLaplaceFlux hq)

/-- Zero-locus characterization `counterexampleDrift p θ₁ θ₂ x = 0 ↔ x = 0` when $p > 2$,
$\theta_1 > 1$, and $\theta_2 > \frac{p}{p - 2}$. -/
theorem counterexampleDrift_eq_zero_iff {p θ₁ θ₂ x : ℝ} (hp : 2 < p) (hθ₁ : 1 < θ₁)
    (hθ₂ : p / (p - 2) < θ₂) :
    counterexampleDrift p θ₁ θ₂ x = 0 ↔ x = 0 := by
  have hq : 1 < (p - 2) * (θ₂ - 1) := by linarith [two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₂]
  have hc : 0 < (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) :=
    mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (sub_pos.mpr hθ₁))
      (Real.rpow_pos_of_pos (by linarith) _)
  rw [counterexampleDrift_eq_const_mul_pLaplaceFlux, mul_eq_zero,
    pLaplaceFlux_eq_zero_iff hq]
  exact ⟨fun h ↦ h.resolve_left hc.ne', Or.inr⟩

/-- The interior zero locus of `counterexampleDrift` on $(-1, 1)$ is `{0}` when $p > 2$,
$\theta_1 > 1$, and $\theta_2 > \frac{p}{p - 2}$. -/
theorem zeroLocus_counterexampleDrift_Ioo {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₁ : 1 < θ₁)
    (hθ₂ : p / (p - 2) < θ₂) :
    {x ∈ Set.Ioo (-1) 1 | counterexampleDrift p θ₁ θ₂ x = 0} = {0} := by
  ext x
  simp only [Set.mem_sep_iff, Set.mem_singleton_iff, counterexampleDrift_eq_zero_iff hp hθ₁ hθ₂]
  exact ⟨And.right, fun hx ↦ ⟨hx ▸ ⟨by norm_num, by norm_num⟩, hx⟩⟩

/-! ### Partial derivative $\partial_\theta f_\theta$ and sufficient condition on $b(x) / x$ -/

/-- General partial derivative of $\theta \mapsto f_\theta(x)$ at any $\theta > 0$ and $x \ne 0$
when $\varphi$ has derivative $\varphi'$ at $1 - |x|^\theta$. -/
theorem hasDerivAt_powerSource_theta {p θ : ℝ} {b φ : ℝ → ℝ} {φ' x : ℝ} (hθ : 0 < θ)
    (hx : x ≠ 0) (hφ : HasDerivAt φ φ' (1 - |x| ^ θ)) :
    HasDerivAt (fun τ ↦ powerSource p τ b φ x)
      ((p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) * |x| ^ ((θ - 1) * (p - 1) - 1) +
        (p - 1) ^ 2 * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) * Real.log |x| +
        b x * Real.sign x * |x| ^ (θ - 1) +
        θ * b x * Real.sign x * |x| ^ (θ - 1) * Real.log |x| -
        φ' * |x| ^ θ * Real.log |x|) θ := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hd_A : HasDerivAt (fun τ : ℝ ↦ τ ^ (p - 1) * (τ - 1))
      (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) θ := by
    have hd_sub := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hθ.ne')).sub
      (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hθ.ne'))
    rw [show p - 1 - 1 = p - 2 by ring] at hd_sub
    exact hd_sub.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hθ) fun τ (hτ : 0 < τ) ↦ by
        change τ ^ (p - 1) * (τ - 1) = τ ^ p - τ ^ (p - 1)
        rw [rpow_eq_rpow_sub_one_mul hτ p]
        ring)
  have hd_lin1 : HasDerivAt (fun τ : ℝ ↦ (τ - 1) * (p - 1) - 1) (p - 1) θ := by
    simpa using (((hasDerivAt_id θ).sub_const 1).mul_const (p - 1)).sub_const 1
  have hd_B : HasDerivAt (fun τ : ℝ ↦ |x| ^ ((τ - 1) * (p - 1) - 1))
      (Real.log |x| * (p - 1) * |x| ^ ((θ - 1) * (p - 1) - 1)) θ :=
    hd_lin1.const_rpow hx_pos
  have hd_term1 := (hd_A.mul hd_B).const_mul (p - 1)
  have hd_lin2 : HasDerivAt (fun τ : ℝ ↦ τ - 1) 1 θ := (hasDerivAt_id θ).sub_const 1
  have hd_C : HasDerivAt (fun τ : ℝ ↦ |x| ^ (τ - 1)) (Real.log |x| * 1 * |x| ^ (θ - 1)) θ :=
    hd_lin2.const_rpow hx_pos
  have hd_term2 := ((hasDerivAt_id θ).mul hd_C).const_mul (b x * Real.sign x)
  have hd_u : HasDerivAt (fun τ : ℝ ↦ 1 - |x| ^ τ) (-(|x| ^ θ * Real.log |x|)) θ :=
    hasDerivAt_powerSolution_theta hθ x
  have hd_term3 := hφ.comp θ hd_u
  have hd_all := (hd_term1.add hd_term2).add hd_term3
  have hd_eq : HasDerivAt (fun τ ↦ powerSource p τ b φ x)
      ((p - 1) * ((p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) * |x| ^ ((θ - 1) * (p - 1) - 1) +
          θ ^ (p - 1) * (θ - 1) * (Real.log |x| * (p - 1) * |x| ^ ((θ - 1) * (p - 1) - 1))) +
        b x * Real.sign x * (1 * |x| ^ (θ - 1) + θ * (Real.log |x| * 1 * |x| ^ (θ - 1))) +
        φ' * -(|x| ^ θ * Real.log |x|)) θ :=
    hd_all.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq, powerSource_apply]
      ring)
  convert hd_eq using 1
  ring

/-- Factored $\theta$-derivative formula for the linear reaction $\varphi(s) = \lambda s$ at any
$\theta > 0$ and $x \ne 0$. -/
theorem hasDerivAt_powerSource_linear_theta {p θ lam : ℝ} {b : ℝ → ℝ} {x : ℝ} (hθ : 0 < θ)
    (hx : x ≠ 0) :
    HasDerivAt (fun τ ↦ powerSource p τ b (fun s ↦ lam * s) x)
      (|x| ^ (θ - 1) *
          ((p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
              |x| ^ ((θ - 1) * (p - 2) - 1) + b x * Real.sign x) +
        |x| ^ (θ - 1) * Real.log |x| *
          ((p - 1) ^ 2 * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 1) +
            θ * b x * Real.sign x - lam * |x|)) θ := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hφ : HasDerivAt (fun s : ℝ ↦ lam * s) lam (1 - |x| ^ θ) := by
    simpa using (hasDerivAt_id (1 - |x| ^ θ)).const_mul lam
  have hd := hasDerivAt_powerSource_theta (p := p) (b := b) hθ hx hφ
  have hexp1 : |x| ^ ((θ - 1) * (p - 1) - 1) =
      |x| ^ (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 1) := by
    rw [← Real.rpow_add hx_pos,
      show (θ - 1) + ((θ - 1) * (p - 2) - 1) = (θ - 1) * (p - 1) - 1 by ring]
  have hexp2 : |x| ^ θ = |x| ^ (θ - 1) * |x| := rpow_eq_rpow_sub_one_mul hx_pos θ
  convert hd using 1
  rw [hexp1, hexp2]
  ring

/-- Equivalence between the signs of the two brace factors in $\partial_\theta f_\theta$ and the
two-sided inequality on $b(x) / x$ for $\theta > 0$ and $x \ne 0$. -/
theorem brace_signs_iff_drift_ratio_bounds {p θ lam : ℝ} {b : ℝ → ℝ} {x : ℝ} (hθ : 0 < θ)
    (hx : x ≠ 0) :
    (0 < (p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
          |x| ^ ((θ - 1) * (p - 2) - 1) + b x * Real.sign x ∧
      (p - 1) ^ 2 * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 1) +
          θ * b x * Real.sign x - lam * |x| ≤ 0) ↔
      (-(p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
          |x| ^ ((θ - 1) * (p - 2) - 2) < b x / x ∧
        b x / x ≤ -(p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) *
          |x| ^ ((θ - 1) * (p - 2) - 2) + θ⁻¹ * lam) := by
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hexp : |x| ^ ((θ - 1) * (p - 2) - 1) = |x| ^ ((θ - 1) * (p - 2) - 2) * |x| := by
    rw [rpow_eq_rpow_sub_one_mul hx_pos ((θ - 1) * (p - 2) - 1),
      show (θ - 1) * (p - 2) - 1 - 1 = (θ - 1) * (p - 2) - 2 by ring]
  have hθ_pow : θ ^ (p - 1) = θ ^ (p - 2) * θ := by
    rw [rpow_eq_rpow_sub_one_mul hθ (p - 1), show p - 1 - 1 = p - 2 by ring]
  have hb_sign : b x * Real.sign x = (b x / x) * |x| := mul_sign_eq_div_mul_abs hx (b x)
  have h1 : (p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 1) + b x * Real.sign x =
      ((p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 2) + b x / x) * |x| := by
    rw [hexp, hb_sign]; ring
  have h2 : (p - 1) ^ 2 * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 1) +
        θ * b x * Real.sign x - lam * |x| =
      (b x / x - (-(p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) *
        |x| ^ ((θ - 1) * (p - 2) - 2) + θ⁻¹ * lam)) * (θ * |x|) := by
    rw [hexp, hθ_pow, mul_assoc θ (b x), hb_sign]
    have hθ_inv : θ⁻¹ * lam * θ = lam := by field_simp [hθ.ne']
    calc
      (p - 1) ^ 2 * (θ ^ (p - 2) * θ) * (θ - 1) * (|x| ^ ((θ - 1) * (p - 2) - 2) * |x|) +
          θ * (b x / x * |x|) - lam * |x| =
        (p - 1) ^ 2 * (θ ^ (p - 2) * θ) * (θ - 1) * (|x| ^ ((θ - 1) * (p - 2) - 2) * |x|) +
          θ * (b x / x * |x|) - (θ⁻¹ * lam * θ) * |x| := by rw [hθ_inv]
      _ = (b x / x - (-(p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) *
            |x| ^ ((θ - 1) * (p - 2) - 2) + θ⁻¹ * lam)) * (θ * |x|) := by ring
  have hθx_pos : 0 < θ * |x| := mul_pos hθ hx_pos
  rw [h1, h2, mul_pos_iff_of_pos_right hx_pos]
  refine ⟨fun ⟨hl, hr⟩ ↦ ⟨by linarith, ?_⟩, fun ⟨hl, hr⟩ ↦ ⟨by linarith, ?_⟩⟩
  · have hnp := nonpos_of_mul_nonpos_left hr hθx_pos
    linarith
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hθx_pos.le

/-- Strict positivity $\partial_\theta f_\theta(x) > 0$ on $(-1, 1) \setminus \{0\}$ whenever
$b(x) / x$ satisfies the two-sided bound at $\theta > 0$. -/
theorem hasDerivAt_powerSource_pos_of_drift_ratio_bounds {p θ lam : ℝ} {b : ℝ → ℝ} {x : ℝ}
    (hθ : 0 < θ) (hx : x ∈ Set.Ioo (-1) 1 \ {0})
    (hlb : -(p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 2) < b x / x)
    (hub : b x / x ≤ -(p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) *
        |x| ^ ((θ - 1) * (p - 2) - 2) + θ⁻¹ * lam) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun τ ↦ powerSource p τ b (fun s ↦ lam * s) x) d θ := by
  obtain ⟨hb1, hb2⟩ := (brace_signs_iff_drift_ratio_bounds hθ hx.2).mpr ⟨hlb, hub⟩
  refine ⟨_, ?_, hasDerivAt_powerSource_linear_theta hθ hx.2⟩
  have hx_pos : 0 < |x| := abs_pos.mpr hx.2
  have hlog_neg : Real.log |x| < 0 := Real.log_neg hx_pos (abs_lt.mpr hx.1)
  have ht1 : 0 < |x| ^ (θ - 1) *
      ((p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 1) + b x * Real.sign x) :=
    mul_pos (Real.rpow_pos_of_pos hx_pos _) hb1
  have ht2 : 0 ≤ |x| ^ (θ - 1) * Real.log |x| *
      ((p - 1) ^ 2 * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 1) +
        θ * b x * Real.sign x - lam * |x|) :=
    mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hx_pos.le _) hlog_neg.le) hb2
  linarith

/-- Algebraic gap identity $[p \theta^{p - 1} - (p - 1)\theta^{p - 2}] - (p - 1)\theta^{p - 2}
(\theta - 1) = \theta^{p - 1} > 1$ for $p > 1$ and $\theta > 1$, ensuring the lower bound on
$b(x)/x$ is strictly less than the upper bound whenever $\lambda > 0$ and $x \ne 0$. -/
theorem drift_ratio_lower_lt_upper_gap {p θ : ℝ} (hp : 1 < p) (hθ : 1 < θ) :
    (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) - (p - 1) * θ ^ (p - 2) * (θ - 1) = θ ^ (p - 1) ∧
      1 < θ ^ (p - 1) := by
  have hθ0 : 0 < θ := by linarith
  have hpow : θ ^ (p - 1) = θ ^ (p - 2) * θ := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hθ0, Real.rpow_one]
  refine ⟨?_, Real.one_lt_rpow hθ (by linarith)⟩
  rw [hpow]
  ring

/-! ### Explicit lower/upper verifications for `counterexampleDrift` and general drift class -/

/-- Explicit quantitative lower bound on `counterexampleDrift p θ₁ θ₂ x / x` plus the lower
coefficient for $p > 2$, $\frac{p}{p - 2} < \theta_1$, $\theta \in [\theta_1, \theta_2]$, and
$0 < |x| \le 1$. -/
theorem counterexampleDrift_ratio_lower_bound {p θ₁ θ₂ θ x : ℝ} (hp : 2 < p)
    (hθ₁ : p / (p - 2) < θ₁) (hθ : θ ∈ Set.Icc θ₁ θ₂)
    (hx0 : 0 < |x|) (hx1 : |x| ≤ 1) :
    (p - 1) * θ₁ ^ (p - 2) * ((2 * p - 1) * (θ₁ - 1) + 1) *
        |x| ^ ((p - 2) * (θ₂ - 1) - 2) ≤
      counterexampleDrift p θ₁ θ₂ x / x +
        (p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
          |x| ^ ((θ - 1) * (p - 2) - 2) ∧
      0 < (p - 1) * θ₁ ^ (p - 2) * ((2 * p - 1) * (θ₁ - 1) + 1) *
        |x| ^ ((p - 2) * (θ₂ - 1) - 2) := by
  have h1θ₁ : 1 < θ₁ := one_lt_of_div_sub_two_lt hp hθ₁
  have h0θ₁ : 0 < θ₁ := by linarith
  have h0θ : 0 < θ := h0θ₁.trans_le hθ.1
  have hx_ne : x ≠ 0 := abs_pos.mp hx0
  have hdiv : counterexampleDrift p θ₁ θ₂ x / x =
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) := by
    rw [counterexampleDrift_apply, mul_div_cancel_right₀ _ hx_ne]
  have hpowθ : p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2) = (p * θ - (p - 1)) * θ ^ (p - 2) := by
    rw [rpow_eq_rpow_sub_one_mul h0θ (p - 1), show p - 1 - 1 = p - 2 by ring]
    ring
  have hlin_ge : p * θ₁ - (p - 1) ≤ p * θ - (p - 1) := by nlinarith [hθ.1]
  have hlin_pos : 0 < p * θ₁ - (p - 1) := by nlinarith
  have hθ_pow_ge : θ₁ ^ (p - 2) ≤ θ ^ (p - 2) :=
    Real.rpow_le_rpow h0θ₁.le hθ.1 (by linarith)
  have hx_pow_ge : |x| ^ ((p - 2) * (θ₂ - 1) - 2) ≤ |x| ^ ((θ - 1) * (p - 2) - 2) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by nlinarith [hθ.2])
  have hprod_ge :
      (p - 1) * (p * θ₁ - (p - 1)) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) ≤
        (p - 1) * (p * θ - (p - 1)) * θ ^ (p - 2) * |x| ^ ((θ - 1) * (p - 2) - 2) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin_ge (by linarith))
      hθ_pow_ge (Real.rpow_nonneg h0θ₁.le _) (by nlinarith)) hx_pow_ge
      (Real.rpow_nonneg hx0.le _) ?_
    exact mul_nonneg (by nlinarith) (Real.rpow_nonneg h0θ.le _)
  have hpos : 0 < (p - 1) * θ₁ ^ (p - 2) * ((2 * p - 1) * (θ₁ - 1) + 1) *
      |x| ^ ((p - 2) * (θ₂ - 1) - 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos h0θ₁ _)) (by nlinarith))
      (Real.rpow_pos_of_pos hx0 _)
  refine ⟨?_, hpos⟩
  rw [hdiv, hpowθ, ← mul_assoc (p - 1) (p * θ - (p - 1))]
  linarith [show (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) +
      (p - 1) * (p * θ₁ - (p - 1)) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) =
    (p - 1) * θ₁ ^ (p - 2) * ((2 * p - 1) * (θ₁ - 1) + 1) *
      |x| ^ ((p - 2) * (θ₂ - 1) - 2) by ring]

/-- Two-sided bound on $b(x) / x$ for any convection velocity $b$ satisfying
$0 \le b(x) / x \le (p - 1)^2(\theta_1 - 1)\theta_1^{p - 2}|x|^{(p - 2)(\theta_2 - 1) - 2}$
whenever $p > 2$, $\frac{p}{p - 2} < \theta_1 < \theta_2$,
$\lambda \ge 2(p - 1)^2(\theta_2 - 1)\theta_2^{p - 1}$, $\theta \in [\theta_1, \theta_2]$, and
$0 < |x| < 1$. -/
theorem drift_ratio_bounds_of_nonneg_and_upper {p θ₁ θ₂ θ lam x : ℝ} {b : ℝ → ℝ} (hp : 2 < p)
    (hθ₁ : p / (p - 2) < θ₁) (hθ₁₂ : θ₁ < θ₂) (hθ : θ ∈ Set.Icc θ₁ θ₂)
    (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam)
    (hx0 : 0 < |x|) (hx1 : |x| < 1)
    (hb_lo : 0 ≤ b x / x)
    (hb_hi : b x / x ≤
      (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2)) :
    -(p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 2) < b x / x ∧
      b x / x ≤ -(p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) *
        |x| ^ ((θ - 1) * (p - 2) - 2) + θ⁻¹ * lam := by
  have h1θ₁ : 1 < θ₁ := one_lt_of_div_sub_two_lt hp hθ₁
  have h1θ : 1 < θ := h1θ₁.trans_le hθ.1
  have h0θ₁ : 0 < θ₁ := by linarith
  have h0θ : 0 < θ := by linarith
  have h0θ₂ : 0 < θ₂ := h0θ₁.trans hθ₁₂
  refine ⟨?_, ?_⟩
  · have hpowθ : p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2) = (p * (θ - 1) + 1) * θ ^ (p - 2) := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add h0θ, Real.rpow_one]; ring
    have hpos : 0 < (p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 2) := by
      rw [hpowθ]
      exact mul_pos (mul_pos (by linarith)
        (mul_pos (by nlinarith) (Real.rpow_pos_of_pos h0θ _))) (Real.rpow_pos_of_pos hx0 _)
    linarith
  · have hexp₂ : 0 < (p - 2) * (θ₂ - 1) - 2 := by
      linarith [two_lt_mul_sub_one_of_div_sub_two_lt hp (hθ₁.trans hθ₁₂)]
    have hexpθ : 0 < (θ - 1) * (p - 2) - 2 := by
      have h2 := two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₁
      nlinarith [hθ.1]
    have hx_lt1_2 : |x| ^ ((p - 2) * (θ₂ - 1) - 2) < 1 := Real.rpow_lt_one hx0.le hx1 hexp₂
    have hx_lt1_θ : |x| ^ ((θ - 1) * (p - 2) - 2) < 1 := Real.rpow_lt_one hx0.le hx1 hexpθ
    have hterm1 : (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) <
        (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) := by
      have hc1 : (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) ≤
          (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
          (Real.rpow_le_rpow h0θ₁.le hθ₁₂.le (by linarith))
          (Real.rpow_nonneg h0θ₁.le _) (mul_nonneg (sq_nonneg _) (by linarith))
      have hc_pos : 0 < (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) :=
        mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
          (Real.rpow_pos_of_pos h0θ₁ _)
      calc
        (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) <
            (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * 1 :=
          mul_lt_mul_of_pos_left hx_lt1_2 hc_pos
        _ ≤ (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) := by linarith
    have hterm2 : (p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 2) <
        (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) := by
      have hc2 : (p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) ≤
          (p - 1) ^ 2 * θ₂ ^ (p - 2) * (θ₂ - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow h0θ.le hθ.2 (by linarith)) (sq_nonneg _))
          (by linarith [hθ.2]) (by linarith)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h0θ₂.le _))
      have hc_pos : 0 < (p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) :=
        mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos h0θ _))
          (by linarith)
      calc
        (p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) * |x| ^ ((θ - 1) * (p - 2) - 2) <
            (p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) * 1 :=
          mul_lt_mul_of_pos_left hx_lt1_θ hc_pos
        _ ≤ (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) := by linarith
    have hθ_inv_le : θ₂ ^ (p - 2) ≤ θ₂ ^ (p - 1) * θ⁻¹ := by
      have hpow2 : θ₂ ^ (p - 1) = θ₂ ^ (p - 2) * θ₂ := by
        rw [rpow_eq_rpow_sub_one_mul h0θ₂ (p - 1), show p - 1 - 1 = p - 2 by ring]
      have h1 : 1 ≤ θ₂ * θ⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (one_le_div h0θ).mpr hθ.2
      calc
        θ₂ ^ (p - 2) = θ₂ ^ (p - 2) * 1 := (mul_one _).symm
        _ ≤ θ₂ ^ (p - 2) * (θ₂ * θ⁻¹) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h0θ₂.le _)
        _ = θ₂ ^ (p - 1) * θ⁻¹ := by rw [hpow2]; ring
    have hsum_le : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) ≤ θ⁻¹ * lam := by
      calc
        2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 2) ≤
            2 * (p - 1) ^ 2 * (θ₂ - 1) * (θ₂ ^ (p - 1) * θ⁻¹) :=
          mul_le_mul_of_nonneg_left hθ_inv_le
            (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith [h1θ.trans_le hθ.2]))
        _ = θ⁻¹ * (2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1)) := by ring
        _ ≤ θ⁻¹ * lam := mul_le_mul_of_nonneg_left hlam (inv_nonneg.mpr h0θ.le)
    linarith

/-! ### General admissible convection-velocity class and main counterexample theorems -/

/-- General $C^1([-1, 1])$ convection-velocity class for the Strong Comparison Principle
counterexample: $b \in C^1([-1, 1])$ satisfies $b(0) = b'(0) = 0$, $b'(x) \ge 0$ on $[-1, 1]$,
and $0 \le b(x)/x \le (p - 1)^2(\theta_1 - 1)\theta_1^{p - 2}|x|^{(p - 2)(\theta_2 - 1) - 2}$
whenever $0 < |x| \le 1$. -/
def IsCounterexampleDrift (p θ₁ θ₂ : ℝ) (b : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 b (Set.Icc (-1) 1) ∧
    b 0 = 0 ∧
    deriv b 0 = 0 ∧
    (∀ x ∈ Set.Icc (-1) 1, 0 ≤ derivWithin b (Set.Icc (-1) 1) x) ∧
    ∀ x : ℝ, 0 < |x| → |x| ≤ 1 →
      0 ≤ b x / x ∧
        b x / x ≤ (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2)

theorem isCounterexampleDrift_def :
    IsCounterexampleDrift = fun p θ₁ θ₂ b ↦
      ContDiffOn ℝ 1 b (Set.Icc (-1) 1) ∧
        b 0 = 0 ∧
        deriv b 0 = 0 ∧
        (∀ x ∈ Set.Icc (-1) 1, 0 ≤ derivWithin b (Set.Icc (-1) 1) x) ∧
        ∀ x : ℝ, 0 < |x| → |x| ≤ 1 →
          0 ≤ b x / x ∧
            b x / x ≤
              (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) := by rfl

@[simp]
theorem isCounterexampleDrift_iff {p θ₁ θ₂ : ℝ} {b : ℝ → ℝ} :
    IsCounterexampleDrift p θ₁ θ₂ b ↔
      ContDiffOn ℝ 1 b (Set.Icc (-1) 1) ∧
        b 0 = 0 ∧
        deriv b 0 = 0 ∧
        (∀ x ∈ Set.Icc (-1) 1, 0 ≤ derivWithin b (Set.Icc (-1) 1) x) ∧
        ∀ x : ℝ, 0 < |x| → |x| ≤ 1 →
          0 ≤ b x / x ∧
            b x / x ≤
              (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2) :=
  Iff.rfl

/-- Automatic vanishing $b(0) = 0$ and $b'(0) = 0$ for any $b \in C^1([-1, 1])$ satisfying the
two-sided ratio bound with $p > 2$, $\theta_1 \ge 1$, and $\theta_2 > \frac{p}{p - 2}$. -/
theorem eq_zero_and_deriv_eq_zero_of_drift_ratio_bound {p θ₁ θ₂ : ℝ} {b : ℝ → ℝ} (hp : 2 < p)
    (hθ₂ : p / (p - 2) < θ₂) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc (-1) 1))
    (hb_ratio : ∀ x : ℝ, 0 < |x| → |x| ≤ 1 →
      0 ≤ b x / x ∧
        b x / x ≤ (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2) * |x| ^ ((p - 2) * (θ₂ - 1) - 2)) :
    b 0 = 0 ∧ deriv b 0 = 0 := by
  set C := (p - 1) ^ 2 * (θ₁ - 1) * θ₁ ^ (p - 2)
  have hexp : 0 < (p - 2) * (θ₂ - 1) - 2 := by
    linarith [two_lt_mul_sub_one_of_div_sub_two_lt hp hθ₂]
  have hIcc_nhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hupper_lim : Tendsto (fun x : ℝ ↦ C * |x| ^ ((p - 2) * (θ₂ - 1) - 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ C * |x| ^ ((p - 2) * (θ₂ - 1) - 2) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hexp.le)
    simpa [Real.zero_rpow hexp.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hratio_lim : Tendsto (fun x : ℝ ↦ b x / x) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
        with x hx0 hxIoo
      exact (hb_ratio x (abs_pos.mpr hx0) (abs_lt.mpr hxIoo).le).1
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))]
        with x hx0 hxIoo
      exact (hb_ratio x (abs_pos.mpr hx0) (abs_lt.mpr hxIoo).le).2
  have hb0 : b 0 = 0 := by
    have hb_lim1 : Tendsto b (𝓝[≠] 0) (𝓝 (b 0)) :=
      (hb_c1.continuousOn.continuousAt hIcc_nhds).tendsto.mono_left nhdsWithin_le_nhds
    have hb_lim0 : Tendsto b (𝓝[≠] 0) (𝓝 0) := by
      have hmul := hratio_lim.mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx0 : x ≠ 0)
      exact div_mul_cancel₀ (b x) hx0
    exact tendsto_nhds_unique hb_lim1 hb_lim0
  refine ⟨hb0, ?_⟩
  have hdiff0 : DifferentiableAt ℝ b 0 :=
    (hb_c1.differentiableOn one_ne_zero).differentiableAt hIcc_nhds
  have hd_lim1 : Tendsto (fun x : ℝ ↦ x⁻¹ • (b (0 + x) - b 0)) (𝓝[≠] 0) (𝓝 (deriv b 0)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hdiff0.hasDerivAt
  have hd_lim0 : Tendsto (fun x : ℝ ↦ x⁻¹ • (b (0 + x) - b 0)) (𝓝[≠] 0) (𝓝 0) := by
    refine hratio_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [zero_add, hb0, sub_zero, smul_eq_mul, div_eq_inv_mul]
  exact tendsto_nhds_unique hd_lim1 hd_lim0

/-- The driftless Cuesta–Takáč case $b \equiv 0$ belongs to `IsCounterexampleDrift` whenever
$\theta_1 \ge 1$. -/
theorem isCounterexampleDrift_zero {p θ₁ θ₂ : ℝ} (hθ₁ : 1 ≤ θ₁) :
    IsCounterexampleDrift p θ₁ θ₂ (fun _ ↦ 0) := by
  rw [isCounterexampleDrift_iff]
  refine ⟨contDiffOn_const, rfl, deriv_const 0 0, fun x _ ↦ by simp, fun x hx0 _ ↦ ?_⟩
  rw [zero_div]
  refine ⟨le_rfl, mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
    (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hx0.le _)⟩

/-- The explicit convection velocity `counterexampleDrift p θ₁ θ₂` belongs to
`IsCounterexampleDrift p θ₁ θ₂` when $p > 2$, $\theta_1 \ge 1$, and
$\theta_2 > \frac{p}{p - 2}$. -/
theorem isCounterexampleDrift_counterexampleDrift {p θ₁ θ₂ : ℝ} (hp : 2 < p) (hθ₁ : 1 ≤ θ₁)
    (hθ₂ : p / (p - 2) < θ₂) :
    IsCounterexampleDrift p θ₁ θ₂ (counterexampleDrift p θ₁ θ₂) := by
  rw [isCounterexampleDrift_iff]
  refine ⟨(contDiff_counterexampleDrift hp hθ₂).contDiffOn,
    counterexampleDrift_zero p θ₁ θ₂,
    deriv_counterexampleDrift_zero hp hθ₂,
    fun x hx ↦ ?_,
    fun x hx0 _ ↦ ?_⟩
  · rw [((hasDerivAt_counterexampleDrift hp hθ₂ x).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx),
      ← deriv_counterexampleDrift hp hθ₂ x]
    exact deriv_counterexampleDrift_nonneg hp hθ₁ hθ₂ x
  · rw [counterexampleDrift_apply, mul_div_cancel_right₀ _ (abs_pos.mp hx0)]
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg hx0.le _), le_rfl⟩

/-- Every $b$ satisfying `IsCounterexampleDrift` together with linear reaction
$\varphi(x, s) = \lambda s$ ($\lambda \ge 0$) satisfies structural monotonicity `HypothesisM`. -/
theorem IsCounterexampleDrift.hypothesisM {p θ₁ θ₂ lam : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hlam : 0 ≤ lam) :
    HypothesisM b (fun _ s ↦ lam * s) := by
  obtain ⟨hb_c1, _, _, hdb, _⟩ := isCounterexampleDrift_iff.mp hb
  rw [hypothesisM_iff]
  refine ⟨hb_c1, (continuous_const.mul continuous_snd).continuousOn, fun _ _ ↦ lam,
    continuousOn_const, fun _ _ s ↦ by simpa using (hasDerivAt_id s).const_mul lam,
    fun x hx _ ↦ ?_⟩
  have hd_eq : deriv b x = derivWithin b (Set.Icc (-1) 1) x :=
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm
  linarith [hdb x (Set.Ioo_subset_Icc_self hx)]

/-- Every $b$ satisfying `IsCounterexampleDrift` satisfies the two-sided ratio inequality on
$(-1, 1) \setminus \{0\}$ for all $\theta \in [\theta_1, \theta_2]$. -/
theorem IsCounterexampleDrift.drift_ratio_bounds {p θ₁ θ₂ θ lam x : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hp : 2 < p) (hθ₁ : p / (p - 2) < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ : θ ∈ Set.Icc θ₁ θ₂)
    (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam)
    (hx : x ∈ Set.Ioo (-1) 1 \ {0}) :
    -(p - 1) * (p * θ ^ (p - 1) - (p - 1) * θ ^ (p - 2)) *
        |x| ^ ((θ - 1) * (p - 2) - 2) < b x / x ∧
      b x / x ≤ -(p - 1) ^ 2 * θ ^ (p - 2) * (θ - 1) *
        |x| ^ ((θ - 1) * (p - 2) - 2) + θ⁻¹ * lam := by
  obtain ⟨_, _, _, _, hb_ratio⟩ := isCounterexampleDrift_iff.mp hb
  have hx0 : 0 < |x| := abs_pos.mpr hx.2
  have hx1 : |x| < 1 := abs_lt.mpr hx.1
  obtain ⟨hlo, hhi⟩ := hb_ratio x hx0 hx1.le
  exact drift_ratio_bounds_of_nonneg_and_upper hp hθ₁ hθ₁₂ hθ hlam hx0 hx1 hlo hhi

/-- Strict positivity $\partial_\theta f_\theta(x) > 0$ for all $\theta \in [\theta_1, \theta_2]$
and $x \in (-1, 1) \setminus \{0\}$ under `IsCounterexampleDrift`. -/
theorem IsCounterexampleDrift.hasDerivAt_powerSource_pos {p θ₁ θ₂ θ lam x : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hp : 2 < p) (hθ₁ : p / (p - 2) < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hθ : θ ∈ Set.Icc θ₁ θ₂)
    (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam)
    (hx : x ∈ Set.Ioo (-1) 1 \ {0}) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun τ ↦ powerSource p τ b (fun s ↦ lam * s) x) d θ := by
  have h0θ : 0 < θ := (zero_lt_one.trans (one_lt_of_div_sub_two_lt hp hθ₁)).trans_le hθ.1
  obtain ⟨hlb, hub⟩ := hb.drift_ratio_bounds hp hθ₁ hθ₁₂ hθ hlam hx
  exact hasDerivAt_powerSource_pos_of_drift_ratio_bounds h0θ hx hlb hub

/-- Strict source ordering $f_{\theta_1}(x) < f_{\theta_2}(x)$ on $(-1, 1) \setminus \{0\}$ under
`IsCounterexampleDrift`. -/
theorem IsCounterexampleDrift.powerSource_lt {p θ₁ θ₂ lam x : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hp : 2 < p) (hθ₁ : p / (p - 2) < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam)
    (hx : x ∈ Set.Ioo (-1) 1 \ {0}) :
    powerSource p θ₁ b (fun s ↦ lam * s) x < powerSource p θ₂ b (fun s ↦ lam * s) x := by
  have h0θ₁ : 0 < θ₁ := zero_lt_one.trans (one_lt_of_div_sub_two_lt hp hθ₁)
  let g : ℝ → ℝ := fun τ ↦ powerSource p τ b (fun s ↦ lam * s) x
  let g' : ℝ → ℝ := fun τ ↦
    |x| ^ (τ - 1) *
        ((p - 1) * (p * τ ^ (p - 1) - (p - 1) * τ ^ (p - 2)) *
            |x| ^ ((τ - 1) * (p - 2) - 1) + b x * Real.sign x) +
      |x| ^ (τ - 1) * Real.log |x| *
        ((p - 1) ^ 2 * τ ^ (p - 1) * (τ - 1) * |x| ^ ((τ - 1) * (p - 2) - 1) +
          τ * b x * Real.sign x - lam * |x|)
  have hg_deriv : ∀ τ ∈ Set.Icc θ₁ θ₂, HasDerivAt g (g' τ) τ := fun τ hτ ↦
    hasDerivAt_powerSource_linear_theta (h0θ₁.trans_le hτ.1) hx.2
  have hg_cont : ContinuousOn g (Set.Icc θ₁ θ₂) := fun τ hτ ↦
    (hg_deriv τ hτ).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hθ₁₂ hg_cont
    fun τ hτ ↦ hg_deriv τ (Set.Ioo_subset_Icc_self hτ)
  obtain ⟨d, hd_pos, hd⟩ :=
    hb.hasDerivAt_powerSource_pos hp hθ₁ hθ₁₂ (Set.Ioo_subset_Icc_self hc) hlam hx
  have heq : g' c = d := (hg_deriv c (Set.Ioo_subset_Icc_self hc)).unique hd
  rw [← heq, hslope, div_pos_iff_of_pos_right (sub_pos.mpr hθ₁₂)] at hd_pos
  linarith

/-- Nonnegativity $0 \le f_\theta(x)$ on $[-1, 1]$ for $\theta > 1$, $p > 1$, $\lambda \ge 0$, and
$b \in \mathrm{IsCounterexampleDrift}$. -/
theorem IsCounterexampleDrift.powerSource_nonneg {p θ₁ θ₂ θ lam x : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hp : 1 < p) (hθ : 1 < θ) (hlam : 0 ≤ lam)
    (hx : x ∈ Set.Icc (-1) 1) :
    0 ≤ powerSource p θ b (fun s ↦ lam * s) x := by
  obtain ⟨_, _, _, _, hb_ratio⟩ := isCounterexampleDrift_iff.mp hb
  rw [powerSource_apply]
  have ht1 : 0 ≤ (p - 1) * θ ^ (p - 1) * (θ - 1) * |x| ^ ((θ - 1) * (p - 1) - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _))
      (by linarith)) (Real.rpow_nonneg (abs_nonneg x) _)
  have ht2 : 0 ≤ θ * b x * Real.sign x * |x| ^ (θ - 1) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [Real.sign_zero, mul_zero, zero_mul]
    · have hbx : b x * Real.sign x = (b x / x) * |x| := mul_sign_eq_div_mul_abs hx0 (b x)
      rw [mul_assoc θ, hbx]
      have hlo := (hb_ratio x (abs_pos.mpr hx0) (abs_le.mpr hx)).1
      exact mul_nonneg (mul_nonneg (by linarith) (mul_nonneg hlo (abs_nonneg x)))
        (Real.rpow_nonneg (abs_nonneg x) _)
  have ht3 : 0 ≤ lam * (1 - |x| ^ θ) :=
    mul_nonneg hlam (sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg x) (abs_le.mpr hx) (by linarith)))
  linarith

/-- Boundary and global source comparison `HypothesisHpm1` holds for $(f_{\theta_1}, f_{\theta_2})$
under `IsCounterexampleDrift`. -/
theorem IsCounterexampleDrift.hypothesisHpm1 {p θ₁ θ₂ lam : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hp : 2 < p) (hθ₁ : p / (p - 2) < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam) :
    HypothesisHpm1 (powerSource p θ₁ b (fun s ↦ lam * s))
      (powerSource p θ₂ b (fun s ↦ lam * s)) := by
  obtain ⟨hb_c1, _, _, _, _⟩ := isCounterexampleDrift_iff.mp hb
  have h1θ₁ : 1 < θ₁ := one_lt_of_div_sub_two_lt hp hθ₁
  have h1θ₂ : 1 < θ₂ := h1θ₁.trans hθ₁₂
  have hexp₁ : 0 < (θ₁ - 1) * (p - 1) - 1 :=
    zero_lt_one.trans (one_lt_source_exp_of_div_sub_two_lt hp hθ₁)
  have hexp₂ : 0 < (θ₂ - 1) * (p - 1) - 1 :=
    zero_lt_one.trans (one_lt_source_exp_of_div_sub_two_lt hp (hθ₁.trans hθ₁₂))
  have hlam0 : 0 ≤ lam := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (by linarith)) (Real.rpow_nonneg (by linarith) _)) hlam
  have hφ_cont : Continuous (fun s : ℝ ↦ lam * s) := continuous_const.mul continuous_id
  rw [hypothesisHpm1_iff]
  refine ⟨memLp_powerSource h1θ₁ hexp₁.le hb_c1.continuousOn hφ_cont,
    memLp_powerSource h1θ₂ hexp₂.le hb_c1.continuousOn hφ_cont, ?_, fun δ hδ ↦ ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine ⟨hb.powerSource_nonneg (by linarith) h1θ₁ hlam0 (Set.Ioo_subset_Icc_self hx), ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [powerSource_zero (by linarith) hexp₁.ne', powerSource_zero (by linarith) hexp₂.ne']
    · exact (hb.powerSource_lt hp hθ₁ hθ₁₂ hlam ⟨hx, hx0⟩).le
  · refine ⟨?_, ?_⟩
    · set r := min 0 (-1 + δ)
      have hr : -1 < r := lt_min (by norm_num) (by linarith)
      have hpos : 0 < volume (Set.Ioo (-1) r) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hr)
      refine hpos.trans_le (measure_mono fun x hx ↦ ?_)
      have hx0 : x < 0 := hx.2.trans_le (min_le_left _ _)
      have hxIoo : x ∈ Set.Ioo (-1) 1 := ⟨hx.1, hx0.trans one_pos⟩
      exact ⟨⟨hxIoo, hb.powerSource_lt hp hθ₁ hθ₁₂ hlam ⟨hxIoo, hx0.ne⟩⟩,
        ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩⟩
    · set l := max 0 (1 - δ)
      have hl : l < 1 := max_lt (by norm_num) (by linarith)
      have hpos : 0 < volume (Set.Ioo l 1) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hl)
      refine hpos.trans_le (measure_mono fun x hx ↦ ?_)
      have hx0 : 0 < x := (le_max_left _ _).trans_lt hx.1
      have hxIoo : x ∈ Set.Ioo (-1) 1 := ⟨(by norm_num : (-1 : ℝ) < 0).trans hx0, hx.2⟩
      exact ⟨⟨hxIoo, hb.powerSource_lt hp hθ₁ hθ₁₂ hlam ⟨hxIoo, hx0.ne'⟩⟩,
        ⟨(le_max_right _ _).trans_lt hx.1, hx.2⟩⟩

/-- General Strong Comparison Principle counterexample for any convection velocity $b$ in
`IsCounterexampleDrift p θ₁ θ₂`: `HypothesisM` and `HypothesisHpm1` hold, $u_{\theta_1}$ and
$u_{\theta_2}$ are genuine homogeneous Dirichlet weak solutions with $L^\infty$ sources satisfying
$f_{\theta_1}(x) < f_{\theta_2}(x)$ on $(-1, 1) \setminus \{0\}$ and
$f_{\theta_1}(0) = f_{\theta_2}(0) = \lambda$, and $u_{\theta_1}(x) < u_{\theta_2}(x)$ on
$(-1, 1) \setminus \{0\}$, yet $u_{\theta_1}(0) = u_{\theta_2}(0) = 1$ so
`coincidenceSet (powerSolution θ₁) (powerSolution θ₂) = {0}`. -/
theorem IsCounterexampleDrift.strong_comparison_counterexample {p θ₁ θ₂ lam : ℝ} {b : ℝ → ℝ}
    (hb : IsCounterexampleDrift p θ₁ θ₂ b) (hp : 2 < p) (hθ₁ : p / (p - 2) < θ₁)
    (hθ₁₂ : θ₁ < θ₂) (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam) :
    HypothesisM b (fun _ s ↦ lam * s) ∧
      IsDirichletWeakSolution p b (fun _ s ↦ lam * s)
        (powerSource p θ₁ b (fun s ↦ lam * s)) (powerSolution θ₁) ∧
      IsDirichletWeakSolution p b (fun _ s ↦ lam * s)
        (powerSource p θ₂ b (fun s ↦ lam * s)) (powerSolution θ₂) ∧
      MemLp (powerSource p θ₁ b (fun s ↦ lam * s)) ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
      MemLp (powerSource p θ₂ b (fun s ↦ lam * s)) ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
      HypothesisHpm1 (powerSource p θ₁ b (fun s ↦ lam * s))
        (powerSource p θ₂ b (fun s ↦ lam * s)) ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0},
        powerSource p θ₁ b (fun s ↦ lam * s) x < powerSource p θ₂ b (fun s ↦ lam * s) x) ∧
      powerSource p θ₁ b (fun s ↦ lam * s) 0 = lam ∧
      powerSource p θ₂ b (fun s ↦ lam * s) 0 = lam ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0}, powerSolution θ₁ x < powerSolution θ₂ x) ∧
      powerSolution θ₁ 0 = 1 ∧
      powerSolution θ₂ 0 = 1 ∧
      coincidenceSet (powerSolution θ₁) (powerSolution θ₂) = {0} := by
  obtain ⟨hb_c1, _, _, _, _⟩ := isCounterexampleDrift_iff.mp hb
  have h1θ₁ : 1 < θ₁ := one_lt_of_div_sub_two_lt hp hθ₁
  have h1θ₂ : 1 < θ₂ := h1θ₁.trans hθ₁₂
  have hexp₁ : 0 < (θ₁ - 1) * (p - 1) - 1 :=
    zero_lt_one.trans (one_lt_source_exp_of_div_sub_two_lt hp hθ₁)
  have hexp₂ : 0 < (θ₂ - 1) * (p - 1) - 1 :=
    zero_lt_one.trans (one_lt_source_exp_of_div_sub_two_lt hp (hθ₁.trans hθ₁₂))
  have hlam0 : 0 ≤ lam := le_trans (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (by linarith)) (Real.rpow_nonneg (by linarith) _)) hlam
  have hφ_cont : Continuous (fun s : ℝ ↦ lam * s) := continuous_const.mul continuous_id
  have hhpm1 := hb.hypothesisHpm1 hp hθ₁ hθ₁₂ hlam
  obtain ⟨hmem1, hmem2, _⟩ := hypothesisHpm1_iff.mp hhpm1
  refine ⟨hb.hypothesisM hlam0,
    isDirichletWeakSolution_powerSolution (by linarith) h1θ₁ hexp₁.le hb_c1.continuousOn hφ_cont,
    isDirichletWeakSolution_powerSolution (by linarith) h1θ₂ hexp₂.le hb_c1.continuousOn hφ_cont,
    hmem1, hmem2, hhpm1,
    fun x hx ↦ hb.powerSource_lt hp hθ₁ hθ₁₂ hlam hx,
    (powerSource_zero (by linarith) hexp₁.ne' b (fun s ↦ lam * s)).trans (mul_one lam),
    (powerSource_zero (by linarith) hexp₂.ne' b (fun s ↦ lam * s)).trans (mul_one lam),
    fun x hx ↦ powerSolution_lt_of_lt hθ₁₂ hx,
    powerSolution_zero (by linarith),
    powerSolution_zero (by linarith),
    coincidenceSet_powerSolution (by linarith) hθ₁₂⟩

/-- Explicit Strong Comparison Principle counterexample with convection velocity
`b = counterexampleDrift p θ₁ θ₂` and linear reaction $\varphi(x, s) = \lambda s$. -/
theorem counterexampleDrift_strong_comparison_counterexample {p θ₁ θ₂ lam : ℝ} (hp : 2 < p)
    (hθ₁ : p / (p - 2) < θ₁) (hθ₁₂ : θ₁ < θ₂)
    (hlam : 2 * (p - 1) ^ 2 * (θ₂ - 1) * θ₂ ^ (p - 1) ≤ lam) :
    let b := counterexampleDrift p θ₁ θ₂
    HypothesisM b (fun _ s ↦ lam * s) ∧
      IsDirichletWeakSolution p b (fun _ s ↦ lam * s)
        (powerSource p θ₁ b (fun s ↦ lam * s)) (powerSolution θ₁) ∧
      IsDirichletWeakSolution p b (fun _ s ↦ lam * s)
        (powerSource p θ₂ b (fun s ↦ lam * s)) (powerSolution θ₂) ∧
      MemLp (powerSource p θ₁ b (fun s ↦ lam * s)) ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
      MemLp (powerSource p θ₂ b (fun s ↦ lam * s)) ⊤ (volume.restrict (Set.Ioo (-1) 1)) ∧
      HypothesisHpm1 (powerSource p θ₁ b (fun s ↦ lam * s))
        (powerSource p θ₂ b (fun s ↦ lam * s)) ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0},
        powerSource p θ₁ b (fun s ↦ lam * s) x < powerSource p θ₂ b (fun s ↦ lam * s) x) ∧
      powerSource p θ₁ b (fun s ↦ lam * s) 0 = lam ∧
      powerSource p θ₂ b (fun s ↦ lam * s) 0 = lam ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0}, powerSolution θ₁ x < powerSolution θ₂ x) ∧
      powerSolution θ₁ 0 = 1 ∧
      powerSolution θ₂ 0 = 1 ∧
      coincidenceSet (powerSolution θ₁) (powerSolution θ₂) = {0} ∧
      {x ∈ Set.Ioo (-1) 1 | b x = 0} = {0} := by
  have h1θ₁ : 1 < θ₁ := one_lt_of_div_sub_two_lt hp hθ₁
  have hθ₂ : p / (p - 2) < θ₂ := hθ₁.trans hθ₁₂
  have hb := isCounterexampleDrift_counterexampleDrift hp h1θ₁.le hθ₂
  obtain ⟨hm, hsol1, hsol2, hmem1, hmem2, hhpm1, hflt, hf10, hf20, hult, hu10, hu20, hcoinc⟩ :=
    hb.strong_comparison_counterexample hp hθ₁ hθ₁₂ hlam
  exact ⟨hm, hsol1, hsol2, hmem1, hmem2, hhpm1, hflt, hf10, hf20, hult, hu10, hu20, hcoinc,
    zeroLocus_counterexampleDrift_Ioo hp h1θ₁ hθ₂⟩

/-- Concrete non-vacuity instantiation of the Strong Comparison Principle counterexample at
$(p, \theta_1, \theta_2, \lambda) = (3, 4, 5, 10000)$, covering both the explicit convection
velocity `counterexampleDrift 3 4 5` and the driftless case $b \equiv 0$. -/
theorem concrete_counterexample_p3_theta4_theta5 :
    let b := counterexampleDrift 3 4 5
    HypothesisM b (fun _ s ↦ (10000 : ℝ) * s) ∧
      IsDirichletWeakSolution 3 b (fun _ s ↦ (10000 : ℝ) * s)
        (powerSource 3 4 b (fun s ↦ (10000 : ℝ) * s)) (powerSolution 4) ∧
      IsDirichletWeakSolution 3 b (fun _ s ↦ (10000 : ℝ) * s)
        (powerSource 3 5 b (fun s ↦ (10000 : ℝ) * s)) (powerSolution 5) ∧
      IsDirichletWeakSolution 3 (fun _ ↦ 0) (fun _ s ↦ (10000 : ℝ) * s)
        (powerSource 3 4 (fun _ ↦ 0) (fun s ↦ (10000 : ℝ) * s)) (powerSolution 4) ∧
      IsDirichletWeakSolution 3 (fun _ ↦ 0) (fun _ s ↦ (10000 : ℝ) * s)
        (powerSource 3 5 (fun _ ↦ 0) (fun s ↦ (10000 : ℝ) * s)) (powerSolution 5) ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0},
        powerSource 3 4 b (fun s ↦ (10000 : ℝ) * s) x <
          powerSource 3 5 b (fun s ↦ (10000 : ℝ) * s) x) ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0},
        powerSource 3 4 (fun _ ↦ 0) (fun s ↦ (10000 : ℝ) * s) x <
          powerSource 3 5 (fun _ ↦ 0) (fun s ↦ (10000 : ℝ) * s) x) ∧
      (∀ x ∈ Set.Ioo (-1) 1 \ {0}, powerSolution 4 x < powerSolution 5 x) ∧
      coincidenceSet (powerSolution 4) (powerSolution 5) = {0} ∧
      {x ∈ Set.Ioo (-1) 1 | b x = 0} = {0} := by
  have hlam : 2 * ((3 : ℝ) - 1) ^ 2 * ((5 : ℝ) - 1) * (5 : ℝ) ^ ((3 : ℝ) - 1) ≤ 10000 := by
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hex := counterexampleDrift_strong_comparison_counterexample
    (p := 3) (θ₁ := 4) (θ₂ := 5) (lam := 10000) (by norm_num) (by norm_num) (by norm_num) hlam
  have hzero := (isCounterexampleDrift_zero (p := 3) (θ₁ := 4) (θ₂ := 5)
    (by norm_num)).strong_comparison_counterexample
    (lam := 10000) (by norm_num) (by norm_num) (by norm_num) hlam
  exact ⟨hex.1, hex.2.1, hex.2.2.1, hzero.2.1, hzero.2.2.1, hex.2.2.2.2.2.2.1,
    hzero.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hex.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2202_00106
