module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingtang Ma, Zhengyang Lu, Zhenyu Cui,
   "Delta family approach for the stochastic control problems of utility maximization",
   arXiv:2202.12745 (v1), https://arxiv.org/abs/2202.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Investment under the Heston Model

This module formalizes Section 3.1 of Ma, Lu, and Cui (`arXiv:2202.12745v1`), developing the
delta family dynamic programming scheme for continuous-time utility maximization under the Heston
stochastic volatility model under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_12745.affineFromUnit` and `Papers.arxiv_2202_12745.affineToUnit`: Affine
  rescaling maps between $[-1, 1]$ and $[x_{\min}, x_{\max}]$, together with mutual inverse
  identities, interval-mapping bounds, and derivatives (`hasDerivAt_affineFromUnit`,
  `hasDerivAt_affineToUnit`).
- `Papers.arxiv_2202_12745.HestonParams`,
  `Papers.arxiv_2202_12745.heston_wealth_drift_identity`, and
  `Papers.arxiv_2202_12745.hestonGenerator`: Parameters, wealth-drift identity from Equations
  (3.1) and (3.3), and infinitesimal generator $\mathcal{L}^\pi f(x, v)$ of the controlled Heston
  wealth-variance process.
- `Papers.arxiv_2202_12745.hestonOptimalStrategy`,
  `Papers.arxiv_2202_12745.hestonGenerator_quadratic_decomp`, and
  `Papers.arxiv_2202_12745.hestonGenerator_le_optimal`: Closed-form feedback portfolio rule
  $\pi^*$, exact quadratic completion-of-squares decomposition of $\mathcal{L}^\pi f$, and
  pointwise global optimality when $v > 0$, $x \neq 0$, and $f_{xx} < 0$.
- `Papers.arxiv_2202_12745.hestonBasisOptimalStrategy`,
  `Papers.arxiv_2202_12745.hestonGalerkinStep`, and
  `Papers.arxiv_2202_12745.hestonBackwardCoeffs`: Truncated 2D basis optimal strategy and
  backward Euler–Galerkin recursion on `Fin (M1 + 1) × Fin (M2 + 1)` (Algorithm 3).
- `Papers.arxiv_2202_12745.powerUtility`,
  `Papers.arxiv_2202_12745.hestonPowerExampleParams`,
  `Papers.arxiv_2202_12745.hestonDomainBounds`, and
  `Papers.arxiv_2202_12745.hestonPowerExample_domain_values`: Numerical benchmark setup and
  domain-bound verification for power utility maximization (Example 3.1).

## Source correspondence

- `Cui-Ma-HJB-ver8.1.tex`, Section 3.1:
  - Equations (3.1)–(3.3): Heston asset, variance, and controlled wealth SDEs.
  - Equation (3.4): Heston infinitesimal generator $\mathcal{L}^\pi f(x, v)$.
  - Equations (3.5)–(3.8): Affine coordinate maps $\hat{x}, \hat{v}$ and $\tilde{x}, \tilde{v}$.
  - Equations (3.9)–(3.10): Basis expansion, first-order optimality condition, and feedback
    strategy $\pi^*$.
  - Algorithm 3 (Equations (3.11)–(3.12)): 2D backward time-stepping recursion on $[-1, 1]^2$.
  - Example 3.1: Power utility $U(x) = x^{1/2}/(1/2)$ with Kraft (2005) parameters and domain
    extension $[a, b] \times [c, d] = [1, 2] \times [0.3, 0.6]$.
  - See `README.md` (`## Formalization Notes`) for coordinate-map conventions in Algorithm 3 and
    the repaired risk-free wealth drift term `r * x * fx` in Equations (3.3)–(3.4).
-/

public section

namespace Papers.arxiv_2202_12745

open scoped BigOperators

noncomputable section

section AffineRescaling

/-- Forward affine rescaling map `\hat{x}(y) = (xmax - xmin) * (y + 1) / 2 + xmin` sending
`y ∈ [-1, 1]` onto `[xmin, xmax]` (Equations (3.5)–(3.6)). -/
@[expose] def affineFromUnit (xmin xmax y : ℝ) : ℝ :=
  (xmax - xmin) * (y + 1) / 2 + xmin

/-- Inverse affine rescaling map `\tilde{x}(x) = 2 * (x - xmin) / (xmax - xmin) - 1` sending
`x ∈ [xmin, xmax]` onto `[-1, 1]` (Equations (3.7)–(3.8)). -/
@[expose] def affineToUnit (xmin xmax x : ℝ) : ℝ :=
  2 * (x - xmin) / (xmax - xmin) - 1

/-- Left-inverse identity `affineToUnit xmin xmax (affineFromUnit xmin xmax y) = y` for
non-degenerate intervals `xmin ≠ xmax` (Equations (3.5)–(3.8)). -/
theorem affineToUnit_affineFromUnit (xmin xmax y : ℝ) (h : xmin ≠ xmax) :
    affineToUnit xmin xmax (affineFromUnit xmin xmax y) = y := by
  have hne : xmax - xmin ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [affineToUnit, affineFromUnit]
  field_simp
  ring

/-- Right-inverse identity `affineFromUnit xmin xmax (affineToUnit xmin xmax x) = x` for
non-degenerate intervals `xmin ≠ xmax` (Equations (3.5)–(3.8)). -/
theorem affineFromUnit_affineToUnit (xmin xmax x : ℝ) (h : xmin ≠ xmax) :
    affineFromUnit xmin xmax (affineToUnit xmin xmax x) = x := by
  have hne : xmax - xmin ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [affineToUnit, affineFromUnit]
  field_simp
  ring

/-- `affineFromUnit xmin xmax` maps `-1` to the left endpoint `xmin`. -/
@[simp]
theorem affineFromUnit_neg_one (xmin xmax : ℝ) :
    affineFromUnit xmin xmax (-1) = xmin := by
  simp [affineFromUnit]

/-- `affineFromUnit xmin xmax` maps `1` to the right endpoint `xmax`. -/
@[simp]
theorem affineFromUnit_one (xmin xmax : ℝ) :
    affineFromUnit xmin xmax 1 = xmax := by
  simp only [affineFromUnit]
  ring

/-- `affineToUnit xmin xmax` maps `xmin` to `-1`. -/
@[simp]
theorem affineToUnit_left (xmin xmax : ℝ) :
    affineToUnit xmin xmax xmin = -1 := by
  simp [affineToUnit]

/-- `affineToUnit xmin xmax` maps `xmax` to `1` whenever `xmin ≠ xmax`. -/
@[simp]
theorem affineToUnit_right (xmin xmax : ℝ) (h : xmin ≠ xmax) :
    affineToUnit xmin xmax xmax = 1 := by
  have hne : xmax - xmin ≠ 0 := sub_ne_zero.mpr h.symm
  simp only [affineToUnit]
  field_simp
  ring

/-- `affineFromUnit xmin xmax` maps `[-1, 1]` into `[xmin, xmax]` whenever `xmin ≤ xmax`. -/
theorem affineFromUnit_mem_Icc {xmin xmax y : ℝ} (h : xmin ≤ xmax)
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    affineFromUnit xmin xmax y ∈ Set.Icc xmin xmax := by
  rcases hy with ⟨hy1, hy2⟩
  have hdiff : 0 ≤ xmax - xmin := sub_nonneg.mpr h
  refine ⟨?_, ?_⟩
  · simp only [affineFromUnit]
    nlinarith
  · simp only [affineFromUnit]
    nlinarith

/-- `affineToUnit xmin xmax` maps `[xmin, xmax]` into `[-1, 1]` whenever `xmin < xmax`. -/
theorem affineToUnit_mem_Icc {xmin xmax x : ℝ} (h : xmin < xmax)
    (hx : x ∈ Set.Icc xmin xmax) :
    affineToUnit xmin xmax x ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hx with ⟨hx1, hx2⟩
  have hpos : 0 < xmax - xmin := sub_pos.mpr h
  simp only [affineToUnit, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ 2 * (x - xmin) / (xmax - xmin) :=
      div_nonneg (by linarith) (le_of_lt hpos)
    linarith
  · have hle : 2 * (x - xmin) / (xmax - xmin) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith

/-- Derivative of `affineFromUnit xmin xmax` at every `y : ℝ` is `(xmax - xmin) / 2`. -/
theorem hasDerivAt_affineFromUnit (xmin xmax y : ℝ) :
    HasDerivAt (affineFromUnit xmin xmax) ((xmax - xmin) / 2) y := by
  have h1 : HasDerivAt (affineFromUnit xmin xmax) (((xmax - xmin) * 1) / 2) y :=
    ((((hasDerivAt_id' y).add_const (1 : ℝ)).const_mul (xmax - xmin)).div_const 2).add_const xmin
  rw [mul_one] at h1
  exact h1

/-- Derivative of `affineToUnit xmin xmax` at every `x : ℝ` is `2 / (xmax - xmin)`. -/
theorem hasDerivAt_affineToUnit (xmin xmax x : ℝ) :
    HasDerivAt (affineToUnit xmin xmax) (2 / (xmax - xmin)) x := by
  have h1 : HasDerivAt (affineToUnit xmin xmax) ((2 * 1) / (xmax - xmin)) x :=
    ((((hasDerivAt_id' x).sub_const xmin).const_mul (2 : ℝ)).div_const (xmax - xmin)).sub_const 1
  rw [mul_one] at h1
  exact h1

end AffineRescaling

section HestonGeneratorAndOptimality

/-- Model parameters for the Heston stochastic volatility market (Equations (3.1)–(3.3)):
risk-free interest rate `r`, market price of volatility risk `lam`, mean-reversion speed `kappa`,
long-run variance `theta`, volatility of volatility `sigma`, and Brownian correlation `rho`. -/
@[ext] structure HestonParams where
  /-- Risk-free interest rate `r`. -/
  r : ℝ
  /-- Market price of volatility risk `λ`. -/
  lam : ℝ
  /-- Mean-reversion speed `κ` of the variance process. -/
  kappa : ℝ
  /-- Long-run mean variance `θ`. -/
  theta : ℝ
  /-- Volatility-of-volatility parameter `σ`. -/
  sigma : ℝ
  /-- Instantaneous correlation `ρ` between asset and variance Brownian motions. -/
  rho : ℝ

/-- Wealth drift identity from Equations (3.1) and (3.3): substituting
`dS_t / S_t = (r + λ v) dt + √v dW_t^1` into `π dS_t / S_t + (1 - π) r dt` produces the drift
`r + λ π v` (repairing the omitted `r dt` term on the right-hand side of Equation (3.3)). -/
theorem heston_wealth_drift_identity (r lam pi v : ℝ) :
    pi * (r + lam * v) + (1 - pi) * r = r + lam * pi * v := by
  ring

/-- Infinitesimal generator `\mathcal{L}^\pi f(x, v)` of the controlled Heston wealth-variance
diffusion `(X_t, \mathcal{V}_t)` (Equation (3.4), with the risk-free wealth drift term
`p.r * x * fx` restored to match `π dS_t / S_t + (1 - π) r dt` in Equations (3.1)–(3.3)). -/
@[expose] def hestonGenerator (p : HestonParams) (pi x v fx fv fxx fvv fxv : ℝ) : ℝ :=
  (p.r + p.lam * pi * v) * x * fx + p.kappa * (p.theta - v) * fv +
    (pi ^ 2 * v * x ^ 2 / 2) * fxx + (p.sigma ^ 2 * v / 2) * fvv +
    p.rho * pi * p.sigma * x * v * fxv

/-- Literal display of Equation (3.4) in `arXiv:2202.12745v1` omitting `p.r * x * fx`, which
differs from `hestonGenerator` by `p.r * x * fx` (recorded for `README.md#formalization-notes`). -/
theorem hestonGenerator_sub_uncorrected (p : HestonParams) (pi x v fx fv fxx fvv fxv : ℝ) :
    hestonGenerator p pi x v fx fv fxx fvv fxv -
      (p.lam * pi * v * x * fx + p.kappa * (p.theta - v) * fv +
        (pi ^ 2 * v * x ^ 2 / 2) * fxx + (p.sigma ^ 2 * v / 2) * fvv +
        p.rho * pi * p.sigma * x * v * fxv) =
      p.r * x * fx := by
  simp only [hestonGenerator]
  ring

/-- Action of the Heston infinitesimal generator `\mathcal{L}^\pi` on a separable product function
`φ₁(x) * φ₂(v)` (unnumbered display after Equation (3.9)), given values and derivatives
`(φ₁, dφ₁, d2φ₁)` in wealth and `(φ₂, dφ₂, d2φ₂)` in variance. -/
@[expose] def hestonSeparableGenerator (p : HestonParams) (pi x v φ₁ dφ₁ d2φ₁ φ₂ dφ₂ d2φ₂ : ℝ) :
    ℝ :=
  hestonGenerator p pi x v (dφ₁ * φ₂) (φ₁ * dφ₂) (d2φ₁ * φ₂) (φ₁ * d2φ₂) (dφ₁ * dφ₂)

/-- Expanded form of `hestonSeparableGenerator` matching the separable generator formula
following Equation (3.9) (with the risk-free wealth drift term `p.r * x * dφ₁ * φ₂`). -/
theorem hestonSeparableGenerator_eq (p : HestonParams)
    (pi x v φ₁ dφ₁ d2φ₁ φ₂ dφ₂ d2φ₂ : ℝ) :
    hestonSeparableGenerator p pi x v φ₁ dφ₁ d2φ₁ φ₂ dφ₂ d2φ₂ =
      (p.r + p.lam * pi * v) * x * dφ₁ * φ₂ + p.kappa * (p.theta - v) * φ₁ * dφ₂ +
        (pi ^ 2 * v * x ^ 2 / 2) * d2φ₁ * φ₂ + (p.sigma ^ 2 * v / 2) * φ₁ * d2φ₂ +
        p.rho * pi * p.sigma * x * v * dφ₁ * dφ₂ := by
  simp only [hestonSeparableGenerator, hestonGenerator]
  ring

/-- Closed-form Heston optimal portfolio strategy `\pi^* = -(\lambda f_x + \rho \sigma f_{xv}) /
(x f_{xx})` maximizing the quadratic Hamiltonian `\mathcal{L}^\pi f(x, v)` over `\pi ∈ ℝ`
(first-order optimality condition for Equation (3.4) / Equation (3.10)). -/
@[expose] def hestonOptimalStrategy (p : HestonParams) (x fx fxx fxv : ℝ) : ℝ :=
  -(p.lam * fx + p.rho * p.sigma * fxv) / (x * fxx)

/-- Exact quadratic completion-of-squares identity for `hestonGenerator`: whenever `x ≠ 0` and
`fxx ≠ 0`, the generator difference between an arbitrary control `pi` and
`piStar = hestonOptimalStrategy p x fx fxx fxv` equals
`(v * x ^ 2 * fxx / 2) * (pi - piStar) ^ 2`. -/
theorem hestonGenerator_quadratic_decomp (p : HestonParams)
    (pi x v fx fv fxx fvv fxv : ℝ) (hx : x ≠ 0) (hfxx : fxx ≠ 0) :
    hestonGenerator p pi x v fx fv fxx fvv fxv -
      hestonGenerator p (hestonOptimalStrategy p x fx fxx fxv) x v fx fv fxx fvv fxv =
    (v * x ^ 2 * fxx / 2) * (pi - hestonOptimalStrategy p x fx fxx fxv) ^ 2 := by
  have hne : x * fxx ≠ 0 := mul_ne_zero hx hfxx
  simp only [hestonGenerator, hestonOptimalStrategy]
  field_simp
  ring

/-- Global optimality of `hestonOptimalStrategy` (Equation (3.10)): when `0 < v`, `x ≠ 0`, and
`fxx < 0`, `hestonGenerator p pi x v fx fv fxx fvv fxv ≤
hestonGenerator p (hestonOptimalStrategy p x fx fxx fxv) x v fx fv fxx fvv fxv` holds for every
`pi : ℝ`. -/
theorem hestonGenerator_le_optimal (p : HestonParams)
    (pi x v fx fv fxx fvv fxv : ℝ) (hv : 0 < v) (hx : x ≠ 0) (hfxx : fxx < 0) :
    hestonGenerator p pi x v fx fv fxx fvv fxv ≤
      hestonGenerator p (hestonOptimalStrategy p x fx fxx fxv) x v fx fv fxx fvv fxv := by
  have hdecomp :=
    hestonGenerator_quadratic_decomp p pi x v fx fv fxx fvv fxv hx (ne_of_lt hfxx)
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hcoeff : v * x ^ 2 * fxx / 2 < 0 := by
    have h1 : 0 < v * x ^ 2 := mul_pos hv hx2
    have h2 : v * x ^ 2 * fxx < 0 := mul_neg_of_pos_of_neg h1 hfxx
    linarith
  have hsq : 0 ≤ (pi - hestonOptimalStrategy p x fx fxx fxv) ^ 2 := sq_nonneg _
  have hprod : (v * x ^ 2 * fxx / 2) * (pi - hestonOptimalStrategy p x fx fxx fxv) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (le_of_lt hcoeff) hsq
  linarith

/-- Uniqueness characterization of the maximizer: when `0 < v`, `x ≠ 0`, and `fxx < 0`,
equality holds in `hestonGenerator_le_optimal` if and only if
`pi = hestonOptimalStrategy p x fx fxx fxv`. -/
theorem hestonGenerator_eq_optimal_iff (p : HestonParams)
    (pi x v fx fv fxx fvv fxv : ℝ) (hv : 0 < v) (hx : x ≠ 0) (hfxx : fxx < 0) :
    hestonGenerator p pi x v fx fv fxx fvv fxv =
      hestonGenerator p (hestonOptimalStrategy p x fx fxx fxv) x v fx fv fxx fvv fxv ↔
    pi = hestonOptimalStrategy p x fx fxx fxv := by
  have hdecomp :=
    hestonGenerator_quadratic_decomp p pi x v fx fv fxx fvv fxv hx (ne_of_lt hfxx)
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hcoeff : v * x ^ 2 * fxx / 2 ≠ 0 := by
    have h1 : 0 < v * x ^ 2 := mul_pos hv hx2
    have h2 : v * x ^ 2 * fxx < 0 := mul_neg_of_pos_of_neg h1 hfxx
    linarith
  constructor
  · intro heq
    have hzero :
        (v * x ^ 2 * fxx / 2) * (pi - hestonOptimalStrategy p x fx fxx fxv) ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp hzero with hbad | hsq
    · exact absurd hbad hcoeff
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hpi
    rw [hpi]

end HestonGeneratorAndOptimality

section TruncatedBasisStrategy

/-- Truncated 2D basis expansion of the value function at state `(x, v)` evaluated at the
rescaled coordinates `affineToUnit xmin xmax x` and `affineToUnit vmin vmax v`
(Algorithm 3, with corrected rescaled coordinates). -/
@[expose] def hestonApproxValue {M1 M2 : ℕ} (xmin xmax vmin vmax : ℝ)
    (g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ) : ℝ :=
  ∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
    V k1 k2 * g1 k1 (affineToUnit xmin xmax x) * g2 k2 (affineToUnit vmin vmax v)

/-- First `x`-partial derivative of the truncated 2D basis expansion `hestonApproxValue`, obtained
via the chain rule factor `2 / (xmax - xmin)`. -/
@[expose] def hestonApproxValueDx {M1 M2 : ℕ} (xmin xmax vmin vmax : ℝ)
    (dg1 : Fin (M1 + 1) → ℝ → ℝ) (g2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ) : ℝ :=
  ∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
    V k1 k2 * ((2 / (xmax - xmin)) * dg1 k1 (affineToUnit xmin xmax x)) *
      g2 k2 (affineToUnit vmin vmax v)

/-- Second `x`-partial derivative of the truncated 2D basis expansion `hestonApproxValue`,
obtained via the squared chain rule factor `(2 / (xmax - xmin)) ^ 2`. -/
@[expose] def hestonApproxValueDxx {M1 M2 : ℕ} (xmin xmax vmin vmax : ℝ)
    (d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ) : ℝ :=
  ∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
    V k1 k2 * ((2 / (xmax - xmin)) ^ 2 * d2g1 k1 (affineToUnit xmin xmax x)) *
      g2 k2 (affineToUnit vmin vmax v)

/-- Mixed `(x, v)`-partial derivative of the truncated 2D basis expansion `hestonApproxValue`. -/
@[expose] def hestonApproxValueDxv {M1 M2 : ℕ} (xmin xmax vmin vmax : ℝ)
    (dg1 : Fin (M1 + 1) → ℝ → ℝ) (dg2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ) : ℝ :=
  ∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
    V k1 k2 * ((2 / (xmax - xmin)) * dg1 k1 (affineToUnit xmin xmax x)) *
      ((2 / (vmax - vmin)) * dg2 k2 (affineToUnit vmin vmax v))

/-- Chain-rule differentiation of `hestonApproxValue` in `x`: when each `g1 k1` has derivative
`dg1 k1` at `affineToUnit xmin xmax x`, `x ↦ hestonApproxValue ... x v` has derivative
`hestonApproxValueDx ... x v`. -/
theorem hasDerivAt_hestonApproxValue_x {M1 M2 : ℕ} (xmin xmax vmin vmax : ℝ)
    (g1 dg1 : Fin (M1 + 1) → ℝ → ℝ) (g2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ)
    (hg1 : ∀ k1 : Fin (M1 + 1),
      HasDerivAt (g1 k1) (dg1 k1 (affineToUnit xmin xmax x)) (affineToUnit xmin xmax x)) :
    HasDerivAt (fun t : ℝ ↦ hestonApproxValue xmin xmax vmin vmax g1 g2 V t v)
      (hestonApproxValueDx xmin xmax vmin vmax dg1 g2 V x v) x := by
  have htx := hasDerivAt_affineToUnit xmin xmax x
  have hterm : ∀ (k1 : Fin (M1 + 1)) (k2 : Fin (M2 + 1)),
      HasDerivAt
        (fun t : ℝ ↦
          V k1 k2 * g1 k1 (affineToUnit xmin xmax t) * g2 k2 (affineToUnit vmin vmax v))
        (V k1 k2 * ((2 / (xmax - xmin)) * dg1 k1 (affineToUnit xmin xmax x)) *
          g2 k2 (affineToUnit vmin vmax v)) x := by
    intro k1 k2
    have hcomp := HasDerivAt.comp x (hg1 k1) htx
    have hmul := (hcomp.const_mul (V k1 k2)).mul_const (g2 k2 (affineToUnit vmin vmax v))
    convert hmul using 1
    · ext t
      simp [Function.comp]
    · ring
  have hsum := HasDerivAt.sum (u := Finset.univ) fun k1 _ ↦
    HasDerivAt.sum (u := Finset.univ) fun k2 _ ↦ hterm k1 k2
  convert hsum using 1
  · ext t
    simp only [hestonApproxValue, Finset.sum_apply]
  · rfl

/-- Closed-form optimal portfolio strategy `\pi^*` evaluated on a truncated 2D basis expansion
(Equation (3.10) and Algorithm 3, using the corrected rescaled coordinates
`tx = affineToUnit xmin xmax x` and `tv = affineToUnit vmin vmax v`). Here `dg1`, `d2g1` are the
first and second derivatives of `g1` on `[-1, 1]`, and `dg2` is the first derivative of `g2` on
`[-1, 1]`. -/
@[expose] def hestonBasisOptimalStrategy {M1 M2 : ℕ} (p : HestonParams)
    (xmin xmax vmin vmax : ℝ)
    (dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ) : ℝ :=
  let tx := affineToUnit xmin xmax x;
  let tv := affineToUnit vmin vmax v;
  let sx := 2 / (xmax - xmin);
  let sv := 2 / (vmax - vmin);
  -(∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
      V k1 k2 * (p.lam * g2 k2 tv + p.rho * p.sigma * (sv * dg2 k2 tv)) * (sx * dg1 k1 tx)) /
    (x * ∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
      V k1 k2 * (sx ^ 2 * d2g1 k1 tx) * g2 k2 tv)

/-- `hestonBasisOptimalStrategy` equals `hestonOptimalStrategy` applied to the partial
derivatives `hestonApproxValueDx`, `hestonApproxValueDxx`, and `hestonApproxValueDxv` of the
truncated 2D basis expansion (Equation (3.10) and Algorithm 3). -/
theorem hestonBasisOptimalStrategy_eq_hestonOptimalStrategy {M1 M2 : ℕ} (p : HestonParams)
    (xmin xmax vmin vmax : ℝ)
    (dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 : Fin (M2 + 1) → ℝ → ℝ)
    (V : Fin (M1 + 1) → Fin (M2 + 1) → ℝ) (x v : ℝ) :
    hestonBasisOptimalStrategy p xmin xmax vmin vmax dg1 d2g1 g2 dg2 V x v =
      hestonOptimalStrategy p x
        (hestonApproxValueDx xmin xmax vmin vmax dg1 g2 V x v)
        (hestonApproxValueDxx xmin xmax vmin vmax d2g1 g2 V x v)
        (hestonApproxValueDxv xmin xmax vmin vmax dg1 dg2 V x v) := by
  simp only [hestonBasisOptimalStrategy, hestonOptimalStrategy,
    hestonApproxValueDx, hestonApproxValueDxx, hestonApproxValueDxv]
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k1 _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k2 _ ↦ ?_
  ring

end TruncatedBasisStrategy

section Algorithm3Recursion

/-- Terminal expansion coefficients `V^N_{m₁, m₂}` at `t_N = T` obtained by projecting the
terminal utility `U(\hat{x}(y₁))` onto the 2D orthonormal basis `g₁_{m₁}(y₁) g₂_{m₂}(y₂)`
over `[-1, 1]²` (Algorithm 3, Equation (3.12)). -/
@[expose] def hestonTerminalCoeffs {M1 M2 : ℕ} (xmin xmax : ℝ) (U : ℝ → ℝ)
    (g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 : Fin (M2 + 1) → ℝ → ℝ)
    (m1 : Fin (M1 + 1)) (m2 : Fin (M2 + 1)) : ℝ :=
  ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
    U (affineFromUnit xmin xmax y1) * g1 m1 y1 * g2 m2 y2

/-- Single backward Euler–Galerkin time step of Algorithm 3 (Equation (3.11)), advancing basis
coefficients `V_next` from `t_{n+1}` to `t_n = t_{n+1} - h` on `Fin (M1 + 1) × Fin (M2 + 1)`
using the feedback strategy `hestonBasisOptimalStrategy ... V_next x v` at
`(x, v) = (affineFromUnit xmin xmax y1, affineFromUnit vmin vmax y2)`. -/
@[expose] def hestonGalerkinStep {M1 M2 : ℕ} (p : HestonParams) (h : ℝ)
    (xmin xmax vmin vmax : ℝ)
    (g1 dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 d2g2 : Fin (M2 + 1) → ℝ → ℝ)
    (V_next : Fin (M1 + 1) → Fin (M2 + 1) → ℝ)
    (m1 : Fin (M1 + 1)) (m2 : Fin (M2 + 1)) : ℝ :=
  let sx := 2 / (xmax - xmin);
  let sv := 2 / (vmax - vmin);
  V_next m1 m2 + h * ∑ k1 : Fin (M1 + 1), ∑ k2 : Fin (M2 + 1),
    V_next k1 k2 *
      ∫ y1 in (-1 : ℝ)..1, ∫ y2 in (-1 : ℝ)..1,
        let x := affineFromUnit xmin xmax y1;
        let v := affineFromUnit vmin vmax y2;
        let piStar :=
          hestonBasisOptimalStrategy p xmin xmax vmin vmax dg1 d2g1 g2 dg2 V_next x v;
        g1 m1 y1 * g2 m2 y2 *
          hestonSeparableGenerator p piStar x v
            (g1 k1 y1) (sx * dg1 k1 y1) (sx ^ 2 * d2g1 k1 y1)
            (g2 k2 y2) (sv * dg2 k2 y2) (sv ^ 2 * d2g2 k2 y2)

/-- Backward time-stepping recursion of Algorithm 3 (Equations (3.11)–(3.12))
on `Fin (M1 + 1) × Fin (M2 + 1)`: `hestonBackwardCoeffs ... k` is the coefficient array
`V^{N - k}` after `k` backward Euler–Galerkin steps of size `h` starting from the terminal
condition `V^N = hestonTerminalCoeffs ...` at `k = 0`. -/
@[expose] def hestonBackwardCoeffs {M1 M2 : ℕ} (p : HestonParams) (h : ℝ)
    (xmin xmax vmin vmax : ℝ) (U : ℝ → ℝ)
    (g1 dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 d2g2 : Fin (M2 + 1) → ℝ → ℝ) :
    ℕ → Fin (M1 + 1) → Fin (M2 + 1) → ℝ
  | 0 => hestonTerminalCoeffs xmin xmax U g1 g2
  | k + 1 =>
    hestonGalerkinStep p h xmin xmax vmin vmax g1 dg1 d2g1 g2 dg2 d2g2
      (hestonBackwardCoeffs p h xmin xmax vmin vmax U g1 dg1 d2g1 g2 dg2 d2g2 k)

/-- Base case (`k = 0`) of `hestonBackwardCoeffs` equals `hestonTerminalCoeffs`
(Equation (3.12)). -/
@[simp]
theorem hestonBackwardCoeffs_zero {M1 M2 : ℕ} (p : HestonParams) (h : ℝ)
    (xmin xmax vmin vmax : ℝ) (U : ℝ → ℝ)
    (g1 dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 d2g2 : Fin (M2 + 1) → ℝ → ℝ) :
    hestonBackwardCoeffs p h xmin xmax vmin vmax U g1 dg1 d2g1 g2 dg2 d2g2 0 =
      hestonTerminalCoeffs xmin xmax U g1 g2 := rfl

/-- Inductive step (`k + 1`) of `hestonBackwardCoeffs` equals `hestonGalerkinStep` applied to
step `k` (Equation (3.11)). -/
@[simp]
theorem hestonBackwardCoeffs_succ {M1 M2 : ℕ} (p : HestonParams) (h : ℝ)
    (xmin xmax vmin vmax : ℝ) (U : ℝ → ℝ)
    (g1 dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 d2g2 : Fin (M2 + 1) → ℝ → ℝ) (k : ℕ) :
    hestonBackwardCoeffs p h xmin xmax vmin vmax U g1 dg1 d2g1 g2 dg2 d2g2 (k + 1) =
      hestonGalerkinStep p h xmin xmax vmin vmax g1 dg1 d2g1 g2 dg2 d2g2
        (hestonBackwardCoeffs p h xmin xmax vmin vmax U g1 dg1 d2g1 g2 dg2 d2g2 k) := rfl

/-- Zero time-step invariance: when `h = 0`, `hestonBackwardCoeffs` leaves the terminal
coefficients unchanged for every `k : ℕ`. -/
theorem hestonBackwardCoeffs_zero_step {M1 M2 : ℕ} (p : HestonParams)
    (xmin xmax vmin vmax : ℝ) (U : ℝ → ℝ)
    (g1 dg1 d2g1 : Fin (M1 + 1) → ℝ → ℝ) (g2 dg2 d2g2 : Fin (M2 + 1) → ℝ → ℝ) (k : ℕ) :
    hestonBackwardCoeffs p 0 xmin xmax vmin vmax U g1 dg1 d2g1 g2 dg2 d2g2 k =
      hestonTerminalCoeffs xmin xmax U g1 g2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext m1 m2
    simp [hestonBackwardCoeffs_succ, hestonGalerkinStep, ih]

end Algorithm3Recursion

section Example31PowerUtility

/-- Power utility function `U(x) = x^{1/2} / (1/2) = 2 √x` used in Example 3.1. -/
@[expose] def powerUtility (x : ℝ) : ℝ :=
  x ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2)

/-- Benchmark Heston model parameters for Example 3.1 (taken from
Kraft 2005): `r = 0.05`, `ρ = -0.5`, `κ = 10`, `θ = 0.05`, `σ = 0.5`, `λ = 0.5`. -/
@[expose] def hestonPowerExampleParams : HestonParams where
  r := 0.05
  lam := 0.5
  kappa := 10
  theta := 0.05
  sigma := 0.5
  rho := -0.5

/-- Extended computational domain bounds `(x_min, x_max, v_min, v_max)` constructed from a target
evaluation rectangle `[a, b] × [c, d]` in Example 3.1:
`x_min = (3a - b)/2`, `x_max = (9b - 7a)/2`, `v_min = (3c - d)/2`, `v_max = (9d - 7c)/2`. -/
@[expose] def hestonDomainBounds (a b c d : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  ((3 * a - b) / 2, (9 * b - 7 * a) / 2, (3 * c - d) / 2, (9 * d - 7 * c) / 2)

/-- Whenever `a < b` and `c < d`, the extended computational rectangle
`[x_min, x_max] × [v_min, v_max] = hestonDomainBounds a b c d` strictly encloses `[a, b] × [c, d]`
and is non-degenerate (`x_min < x_max` and `v_min < v_max`). -/
theorem hestonDomainBounds_encloses {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    let bounds := hestonDomainBounds a b c d
    bounds.1 < a ∧ b < bounds.2.1 ∧ bounds.1 < bounds.2.1 ∧
      bounds.2.2.1 < c ∧ d < bounds.2.2.2 ∧ bounds.2.2.1 < bounds.2.2.2 := by
  simp only [hestonDomainBounds]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Numerical domain bounds and non-vacuity verification for Example 3.1:
for `[a, b] = [1, 2]` and `[c, d] = [0.3, 0.6]`,
`hestonDomainBounds 1 2 0.3 0.6 = (0.5, 5.5, 0.15, 1.65)`, with `0.5 < 5.5`, `0.15 < 1.65`,
`0 < 0.15` (strict positivity of variance on the truncated domain), and `powerUtility 1 = 2`. -/
theorem hestonPowerExample_domain_values :
    hestonDomainBounds 1 2 0.3 0.6 = (0.5, 5.5, 0.15, 1.65) ∧
      (0.5 : ℝ) < 5.5 ∧ (0.15 : ℝ) < 1.65 ∧ (0 : ℝ) < 0.15 ∧ powerUtility 1 = 2 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, ?_⟩
  · simp only [hestonDomainBounds]
    norm_num
  · simp only [powerUtility, Real.one_rpow]
    norm_num

/-- Non-vacuity of the generator maximization theorem on `hestonPowerExampleParams`: at the
benchmark midpoint `(x, v) = (1.5, 0.45) ∈ [1, 2] × [0.3, 0.6]` and for any strictly concave
wealth profile (`fxx < 0`), `hestonOptimalStrategy hestonPowerExampleParams` globally maximizes
`hestonGenerator hestonPowerExampleParams` over all `pi : ℝ`. -/
theorem hestonPowerExample_optimal_midpoint (pi fx fv fxx fvv fxv : ℝ) (hfxx : fxx < 0) :
    hestonGenerator hestonPowerExampleParams pi 1.5 0.45 fx fv fxx fvv fxv ≤
      hestonGenerator hestonPowerExampleParams
        (hestonOptimalStrategy hestonPowerExampleParams 1.5 fx fxx fxv)
        1.5 0.45 fx fv fxx fvv fxv :=
  hestonGenerator_le_optimal hestonPowerExampleParams pi 1.5 0.45 fx fv fxx fvv fxv
    (by norm_num) (by norm_num) hfxx

end Example31PowerUtility

end

end Papers.arxiv_2202_12745
