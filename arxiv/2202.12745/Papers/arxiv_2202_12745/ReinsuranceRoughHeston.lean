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

public import Papers.arxiv_2202_12745.DensityExpansion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Reinsurance-Investment under Heston and Rough Heston Models

This module formalizes Section 3.2 of Ma, Lu, and Cui (`arXiv:2202.12745v1`), covering the
wealth conversion transformation for proportional reinsurance-investment problems, the Heston
infinitesimal generator and closed-form optimal strategies, the Laplace spectral representation
of the rough Heston fractional kernel, the Markovian multi-factor rough Heston lift and its
generator and closed-form optimizers, the backward delta-family time-stepping recursion, and
the numerical parameter specification.

## Main declarations

- `Papers.arxiv_2202_12745.reinsuranceDiscountShift` and
  `Papers.arxiv_2202_12745.reinsuranceDiscountShiftClosed`: Discounted net reinsurance loading
  shift $D(t)$, its closed form, terminal condition $D(T) = 0$, differential equation
  $D'(t) = r D(t) - c(\eta - \vartheta)$, and `wealthConversion_drift_identity`.
- `Papers.arxiv_2202_12745.hestonReinsuranceGenerator`,
  `Papers.arxiv_2202_12745.hestonOptimalPi`, `Papers.arxiv_2202_12745.reinsuranceOptimalQ`, and
  `Papers.arxiv_2202_12745.reinsuranceOptimalQNonneg`: Heston reinsurance-investment generator,
  closed-form optimal controls, quadratic decomposition, and global optimality proofs over
  $\mathbb{R} \times \mathbb{R}$ and $[0, \infty) \times \mathbb{R}$.
- `Papers.arxiv_2202_12745.fractionalKernel`, `Papers.arxiv_2202_12745.laplaceSpectralDensity`,
  and `Papers.arxiv_2202_12745.fractionalKernel_eq_laplace_integral`: Fractional kernel
  $K(t) = t^{\alpha - 1} / \Gamma(\alpha)$ and proof of its Laplace transform representation for
  $0 < \alpha < 1$ and $t > 0$.
- `Papers.arxiv_2202_12745.smoothedKernel`, `Papers.arxiv_2202_12745.roughVarianceLift`,
  `Papers.arxiv_2202_12745.roughHestonReinsuranceGenerator`,
  `Papers.arxiv_2202_12745.roughHestonOptimalPi`, and
  `Papers.arxiv_2202_12745.roughHestonOptimalQ`: Multi-factor Markovian lift of the rough
  Heston model, its infinitesimal generator, and global optimality of the closed-form feedback
  controls.
- `Papers.arxiv_2202_12745.roughHestonBackwardCoeffs`,
  `Papers.arxiv_2202_12745.example32_no_arbitrage`, and
  `Papers.arxiv_2202_12745.example32_initial_converted_wealth`: Multi-dimensional delta-family
  backward recursion and calibrated numerical parameters with no-arbitrage verification
  ($\eta < \vartheta$).

## Source correspondence

- `Cui-Ma-HJB-ver8.1.tex`, Section 3.2, Equations (3.13)–(3.20):
  surplus and wealth processes (Equation (3.13)), wealth conversion transformation and
  converted wealth SDE (Equations (3.15)–(3.16)), Heston reinsurance-investment
  generator (with `r * x * fx` restored from Equation (3.15)) and optimal strategies, fractional
  kernel Laplace representation, multi-factor rough Heston approximation (Equations (3.17)–(3.18)),
  multi-factor generator and closed-form optimal controls, Algorithm 4 (Equations (3.19)–(3.20)),
  and Example 3.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_12745

open MeasureTheory
open scoped BigOperators

section WealthConversion

/-- Instantaneous drift of the insurer's surplus process `c * (eta - vartheta * (1 - qhat))`
for claim rate `c`, insurer safety loading `eta`, reinsurer safety loading `vartheta`, and
retention level `qhat`. -/
@[expose] def reinsuranceSurplusDrift (c eta vartheta qhat : ℝ) : ℝ :=
  c * (eta - vartheta * (1 - qhat))

/-- Decomposition of the insurer's surplus drift into the baseline spread `c * (eta - vartheta)`
and the proportional retention drift `c * vartheta * qhat`. -/
theorem reinsuranceSurplusDrift_eq (c eta vartheta qhat : ℝ) :
    reinsuranceSurplusDrift c eta vartheta qhat =
      c * (eta - vartheta) + c * vartheta * qhat := by
  unfold reinsuranceSurplusDrift
  ring

/-- Discounted future reinsurance spread shift
`D(t) = c * (eta - vartheta) * ∫ s in t..T, exp (-r * (s - t))` used to convert the affine
reinsurance-investment wealth process into a linear homogeneous wealth process. -/
@[expose] def reinsuranceDiscountShift (r c eta vartheta T t : ℝ) : ℝ :=
  c * (eta - vartheta) * ∫ s in t..T, Real.exp (-r * (s - t))

/-- Closed-form expression `c * (eta - vartheta) * (1 - exp (-r * (T - t))) / r` for the
discounted reinsurance spread shift when `r ≠ 0`. -/
@[expose] def reinsuranceDiscountShiftClosed (r c eta vartheta T t : ℝ) : ℝ :=
  c * (eta - vartheta) * (1 - Real.exp (-r * (T - t))) / r

/-- At maturity `t = T`, the integral discount shift vanishes: `D(T) = 0`. -/
@[simp]
theorem reinsuranceDiscountShift_terminal (r c eta vartheta T : ℝ) :
    reinsuranceDiscountShift r c eta vartheta T T = 0 := by
  simp [reinsuranceDiscountShift]

/-- At maturity `t = T`, the closed-form discount shift vanishes. -/
@[simp]
theorem reinsuranceDiscountShiftClosed_terminal (r c eta vartheta T : ℝ) :
    reinsuranceDiscountShiftClosed r c eta vartheta T T = 0 := by
  simp [reinsuranceDiscountShiftClosed]

/-- For nonzero interest rate `r ≠ 0`, the integral discount shift equals its closed-form
exponential expression. -/
theorem reinsuranceDiscountShift_eq_closed {r : ℝ} (hr : r ≠ 0) (c eta vartheta T t : ℝ) :
    reinsuranceDiscountShift r c eta vartheta T t =
      reinsuranceDiscountShiftClosed r c eta vartheta T t := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-r * (s - t)) / r
  have hderiv : ∀ s ∈ Set.uIcc t T, HasDerivAt F (Real.exp (-r * (s - t))) s := by
    intro s _
    have hlin : HasDerivAt (fun u : ℝ ↦ -r * (u - t)) (-r) s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul (-r)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * (u - t)))
        (Real.exp (-r * (s - t)) * (-r)) s := hlin.exp
    convert (hexp.neg).div_const r using 1
    field_simp [hr]
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-r * (s - t))) volume t T := by
    refine Continuous.intervalIntegrable ?_ t T
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  unfold reinsuranceDiscountShift reinsuranceDiscountShiftClosed
  rw [hftc]
  dsimp only [F]
  have htt : -r * (t - t) = 0 := by ring
  rw [htt, Real.exp_zero]
  field_simp [hr]
  ring

/-- Ordinary differential equation satisfied by the closed-form discount shift for `r ≠ 0`:
`D'(t) = r * D(t) - c * (eta - vartheta)`. -/
theorem hasDerivAt_reinsuranceDiscountShiftClosed {r : ℝ} (hr : r ≠ 0)
    (c eta vartheta T t : ℝ) :
    HasDerivAt (reinsuranceDiscountShiftClosed r c eta vartheta T)
      (r * reinsuranceDiscountShiftClosed r c eta vartheta T t - c * (eta - vartheta)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -r * (T - s)) r t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    convert hsub.const_mul (-r) using 1
    ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * (T - s)))
      (Real.exp (-r * (T - t)) * r) t := hlin.exp
  have hnum : HasDerivAt (fun s : ℝ ↦ c * (eta - vartheta) * (1 - Real.exp (-r * (T - s))))
      (c * (eta - vartheta) * -(Real.exp (-r * (T - t)) * r)) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (c * (eta - vartheta))
  refine (hnum.div_const r).congr_deriv ?_
  unfold reinsuranceDiscountShiftClosed
  field_simp [hr]
  ring

/-- Drift equivalence under the wealth conversion `X = Xhat + D`, `pi * X = pihat`, and
`q * X = qhat`: adding the shift drift `r * D - c * (eta - vartheta)` eliminates the affine
reinsurance term and produces the linear wealth drift `X * (r + lam * pi * v + c * vartheta * q)`.
-/
theorem wealthConversion_drift_identity
    {r lam c eta vartheta v X Xhat D pi pihat q qhat : ℝ}
    (hX : X = Xhat + D) (hpi : pi * X = pihat) (hq : q * X = qhat) :
    (r * Xhat + lam * pihat * v + c * (eta - vartheta) + c * vartheta * qhat) +
      (r * D - c * (eta - vartheta)) =
      X * (r + lam * pi * v + c * vartheta * q) := by
  rw [← hpi, ← hq, hX]
  ring

/-- Diffusion coefficient equivalence under the normalized controls `pi * X = pihat` and
`q * X = qhat`. -/
theorem wealthConversion_diffusion_identity {b v X pi pihat q qhat : ℝ}
    (hpi : pi * X = pihat) (hq : q * X = qhat) :
    pihat * Real.sqrt v = X * (pi * Real.sqrt v) ∧ b * qhat = X * (b * q) := by
  rw [← hpi, ← hq]
  exact ⟨by ring, by ring⟩

end WealthConversion

section HestonReinsurance

/-- Infinitesimal generator of the converted Heston reinsurance-investment process (Equation (3.15))
acting on partial derivatives `(fx, fv, fxx, fvv, fxv)` at state `(x, v)` and controls `(q, pi)`,
including the risk-free wealth drift term `r * x * fx` from Equation (3.15). -/
@[expose] def hestonReinsuranceGenerator
    (r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv : ℝ) : ℝ :=
  (r + lam * pi * v + c * vartheta * q) * x * fx
    + kappa * (theta - v) * fv
    + (sigma ^ 2 * v / 2) * fvv
    + ((pi ^ 2 * v + b ^ 2 * q ^ 2) * x ^ 2 / 2) * fxx
    + rho * pi * sigma * x * v * fxv

/-- Literal display of the Section 3.2 Heston reinsurance generator omitting `r * x * fx`, which
differs from `hestonReinsuranceGenerator` by `r * x * fx` (recorded in
`README.md#formalization-notes`). -/
theorem hestonReinsuranceGenerator_sub_uncorrected
    (r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv : ℝ) :
    hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv -
      ((lam * pi * v + c * vartheta * q) * x * fx
        + kappa * (theta - v) * fv
        + (sigma ^ 2 * v / 2) * fvv
        + ((pi ^ 2 * v + b ^ 2 * q ^ 2) * x ^ 2 / 2) * fxx
        + rho * pi * sigma * x * v * fxv) =
      r * x * fx := by
  unfold hestonReinsuranceGenerator
  ring

/-- Closed-form optimal risky-asset investment fraction `pi*` under the Heston model. -/
@[expose] def hestonOptimalPi (lam sigma rho x fx fxx fxv : ℝ) : ℝ :=
  -((lam * fx + rho * sigma * fxv) / (x * fxx))

/-- Closed-form unconstrained optimal reinsurance retention fraction `q*` under the Heston
model. -/
@[expose] def reinsuranceOptimalQ (c b vartheta x fx fxx : ℝ) : ℝ :=
  -(c * vartheta * fx) / (b ^ 2 * x * fxx)

/-- Closed-form non-negative optimal reinsurance retention fraction `max 0 q*` enforcing the
retention constraint `q ≥ 0`. -/
@[expose] def reinsuranceOptimalQNonneg (c b vartheta x fx fxx : ℝ) : ℝ :=
  max 0 (reinsuranceOptimalQ c b vartheta x fx fxx)

/-- Exact quadratic completion-of-squares decomposition of `hestonReinsuranceGenerator` around the
unconstrained stationary controls `(reinsuranceOptimalQ, hestonOptimalPi)`. -/
theorem hestonReinsuranceGenerator_sub_opt
    (r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv : ℝ)
    (hb : b ≠ 0) (hx : x ≠ 0) (hfxx : fxx ≠ 0) :
    hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv -
      hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta
        (reinsuranceOptimalQ c b vartheta x fx fxx)
        (hestonOptimalPi lam sigma rho x fx fxx fxv) x v fx fv fxx fvv fxv =
      (v * x ^ 2 * fxx / 2) * (pi - hestonOptimalPi lam sigma rho x fx fxx fxv) ^ 2 +
        (b ^ 2 * x ^ 2 * fxx / 2) * (q - reinsuranceOptimalQ c b vartheta x fx fxx) ^ 2 := by
  unfold hestonReinsuranceGenerator hestonOptimalPi reinsuranceOptimalQ
  field_simp [hb, hx, hfxx]
  ring

private lemma neg_half_quad {a u fxx : ℝ} (ha : 0 < a) (hu : u ≠ 0) (hfxx : fxx < 0) :
    a * u ^ 2 * fxx / 2 ≤ 0 := by
  have h1 : 0 < a * u ^ 2 := mul_pos ha (sq_pos_of_ne_zero hu)
  have h2 : a * u ^ 2 * fxx < 0 := mul_neg_of_pos_of_neg h1 hfxx
  linarith

/-- Global unconstrained optimality of `(reinsuranceOptimalQ, hestonOptimalPi)` over
`(q, pi) ∈ ℝ × ℝ` whenever `0 < v`, `b ≠ 0`, `x ≠ 0`, and `fxx < 0`. -/
theorem hestonReinsuranceGenerator_le_optimal
    {r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv : ℝ}
    (hv : 0 < v) (hb : b ≠ 0) (hx : x ≠ 0) (hfxx : fxx < 0) :
    hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv ≤
      hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta
        (reinsuranceOptimalQ c b vartheta x fx fxx)
        (hestonOptimalPi lam sigma rho x fx fxx fxv) x v fx fv fxx fvv fxv := by
  have hdiff := hestonReinsuranceGenerator_sub_opt r lam kappa theta sigma rho c b vartheta
    q pi x v fx fv fxx fvv fxv hb hx hfxx.ne
  have ht1 : (v * x ^ 2 * fxx / 2) * (pi - hestonOptimalPi lam sigma rho x fx fxx fxv) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_half_quad hv hx hfxx) (sq_nonneg _)
  have ht2 : (b ^ 2 * x ^ 2 * fxx / 2) * (q - reinsuranceOptimalQ c b vartheta x fx fxx) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_half_quad (sq_pos_of_ne_zero hb) hx hfxx) (sq_nonneg _)
  linarith

/-- Global constrained optimality of `(reinsuranceOptimalQNonneg, hestonOptimalPi)` over
`q ≥ 0` and `pi ∈ ℝ` whenever `0 < v`, `b ≠ 0`, `x ≠ 0`, and `fxx < 0`. -/
theorem hestonReinsuranceGenerator_le_optimal_nonneg
    {r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv : ℝ}
    (hq : 0 ≤ q) (hv : 0 < v) (hb : b ≠ 0) (hx : x ≠ 0) (hfxx : fxx < 0) :
    hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta q pi x v fx fv fxx fvv fxv ≤
      hestonReinsuranceGenerator r lam kappa theta sigma rho c b vartheta
        (reinsuranceOptimalQNonneg c b vartheta x fx fxx)
        (hestonOptimalPi lam sigma rho x fx fxx fxv) x v fx fv fxx fvv fxv := by
  set qStar := reinsuranceOptimalQ c b vartheta x fx fxx
  set piStar := hestonOptimalPi lam sigma rho x fx fxx fxv
  have hdiff_q := hestonReinsuranceGenerator_sub_opt r lam kappa theta sigma rho c b vartheta
    q pi x v fx fv fxx fvv fxv hb hx hfxx.ne
  have hdiff_opt := hestonReinsuranceGenerator_sub_opt r lam kappa theta sigma rho c b vartheta
    (max 0 qStar) piStar x v fx fv fxx fvv fxv hb hx hfxx.ne
  have ht1 : (v * x ^ 2 * fxx / 2) * (pi - piStar) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_half_quad hv hx hfxx) (sq_nonneg _)
  have hsq_comp : (max 0 qStar - qStar) ^ 2 ≤ (q - qStar) ^ 2 := by
    rcases le_total 0 qStar with h0 | h0
    · rw [max_eq_right h0]; nlinarith
    · rw [max_eq_left h0]; nlinarith
  have ht2 : (b ^ 2 * x ^ 2 * fxx / 2) * (q - qStar) ^ 2 ≤
      (b ^ 2 * x ^ 2 * fxx / 2) * (max 0 qStar - qStar) ^ 2 :=
    mul_le_mul_of_nonpos_left hsq_comp (neg_half_quad (sq_pos_of_ne_zero hb) hx hfxx)
  unfold reinsuranceOptimalQNonneg
  dsimp only [qStar, piStar] at hdiff_q hdiff_opt ht1 ht2 ⊢
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hdiff_opt
  linarith

end HestonReinsurance

section RoughHestonLaplaceAndLift

/-- Fractional Volterra kernel `K(t) = t ^ (alpha - 1) / Gamma alpha` of the rough Heston
variance process for Hurst-related exponent `alpha ∈ (0, 1)`. -/
@[expose] def fractionalKernel (alpha t : ℝ) : ℝ :=
  t ^ (alpha - 1) / Real.Gamma alpha

/-- Laplace spectral density `gamma ^ (-alpha) / (Gamma alpha * Gamma (1 - alpha))` representing
the fractional kernel `K(t)` as a Laplace transform of a positive measure on `(0, ∞)`. -/
@[expose] def laplaceSpectralDensity (alpha gamma : ℝ) : ℝ :=
  gamma ^ (-alpha) / (Real.Gamma alpha * Real.Gamma (1 - alpha))

/-- Positivity of `laplaceSpectralDensity alpha gamma` for `0 < alpha < 1` and `0 < gamma`. -/
theorem laplaceSpectralDensity_pos {alpha gamma : ℝ}
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (hg : 0 < gamma) :
    0 < laplaceSpectralDensity alpha gamma := by
  unfold laplaceSpectralDensity
  have h1a : 0 < 1 - alpha := by linarith
  exact div_pos (Real.rpow_pos_of_pos hg (-alpha))
    (mul_pos (Real.Gamma_pos_of_pos ha0) (Real.Gamma_pos_of_pos h1a))

/-- Laplace transform representation of the fractional kernel for `0 < alpha < 1` and `0 < t`:
`K(t) = ∫ gamma in Ioi 0, exp (-gamma * t) * laplaceSpectralDensity alpha gamma`. -/
theorem fractionalKernel_eq_laplace_integral {alpha t : ℝ}
    (ha0 : 0 < alpha) (ha1 : alpha < 1) (ht : 0 < t) :
    fractionalKernel alpha t =
      ∫ gamma in Set.Ioi (0 : ℝ),
        Real.exp (-gamma * t) * laplaceSpectralDensity alpha gamma := by
  have h1a : 0 < 1 - alpha := by linarith
  have hGamma_a : Real.Gamma alpha ≠ 0 := by
    refine Real.Gamma_ne_zero fun m ↦ ?_
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGamma_1a : Real.Gamma (1 - alpha) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m ↦ ?_
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hcongr :
      (fun gamma : ℝ ↦ Real.exp (-gamma * t) * laplaceSpectralDensity alpha gamma) =
        fun gamma : ℝ ↦
          (gamma ^ ((1 - alpha) - 1) * Real.exp (-(t * gamma))) /
            (Real.Gamma alpha * Real.Gamma (1 - alpha)) := by
    ext gamma
    unfold laplaceSpectralDensity
    have hexp : -gamma * t = -(t * gamma) := by ring
    have hpow : (1 - alpha) - 1 = -alpha := by ring
    rw [hexp, hpow]
    ring
  rw [hcongr, integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi h1a ht,
    mul_div_mul_right _ _ hGamma_1a]
  unfold fractionalKernel
  congr 1
  rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  congr 1
  ring

/-- Multi-factor smoothed exponential kernel `K^l(t) = ∑ i, weights i * exp (-meanReversions i * t)`
obtained by approximating the Laplace measure by `l` Dirac masses. -/
@[expose] def smoothedKernel {l : ℕ} (weights meanReversions : Fin l → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin l, weights i * Real.exp (-meanReversions i * t)

/-- Multi-factor Markovian lift of the rough variance process
`V^l = xi + ∑ i, weights i * v i`. -/
@[expose] def roughVarianceLift {l : ℕ} (weights : Fin l → ℝ) (xi : ℝ) (v : Fin l → ℝ) : ℝ :=
  xi + ∑ i : Fin l, weights i * v i

/-- Non-negativity of `smoothedKernel` when all quadrature weights are non-negative. -/
theorem smoothedKernel_nonneg {l : ℕ} {weights meanReversions : Fin l → ℝ}
    (hw : ∀ i, 0 ≤ weights i) (t : ℝ) :
    0 ≤ smoothedKernel weights meanReversions t := by
  unfold smoothedKernel
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.exp_nonneg _)

/-- Positivity of `roughVarianceLift` when `0 < xi` and `0 ≤ weights i * v i` for all factors. -/
theorem roughVarianceLift_pos {l : ℕ} {weights : Fin l → ℝ} {xi : ℝ} {v : Fin l → ℝ}
    (hxi : 0 < xi) (hwv : ∀ i, 0 ≤ weights i * v i) :
    0 < roughVarianceLift weights xi v := by
  unfold roughVarianceLift
  have hsum : 0 ≤ ∑ i : Fin l, weights i * v i := Finset.sum_nonneg fun i _ ↦ hwv i
  linarith

/-- Infinitesimal generator of the converted multi-factor rough Heston reinsurance-investment
process acting on first- and second-order partial derivatives `(fx, fxx, fvi, fvivj, fxvi)` at
state `(x, v)` and controls `(q, pi)`. -/
@[expose] def roughHestonReinsuranceGenerator {l : ℕ}
    (r lam kappa sigma rho c b vartheta q pi x xi : ℝ)
    (weights meanReversions v : Fin l → ℝ)
    (fx fxx : ℝ) (fvi fxvi : Fin l → ℝ) (fvivj : Fin l → Fin l → ℝ) : ℝ :=
  let vLift := roughVarianceLift weights xi v
  (r + lam * pi * vLift + c * vartheta * q) * x * fx
    + (1 / 2 : ℝ) * x ^ 2 * (pi ^ 2 * vLift + b ^ 2 * q ^ 2) * fxx
    - ∑ i : Fin l, (meanReversions i * v i + kappa * vLift) * fvi i
    + (1 / 2 : ℝ) * ∑ i : Fin l, ∑ j : Fin l, sigma ^ 2 * vLift * fvivj i j
    + ∑ i : Fin l, rho * sigma * x * pi * vLift * fxvi i

/-- Closed-form optimal risky-asset investment fraction `pi*` in the multi-factor rough Heston
model. -/
@[expose] def roughHestonOptimalPi {l : ℕ}
    (lam sigma rho x fx fxx : ℝ) (fxvi : Fin l → ℝ) : ℝ :=
  -((lam * fx + rho * sigma * ∑ i : Fin l, fxvi i) / (x * fxx))

/-- Closed-form non-negative optimal reinsurance retention fraction `q*` in the multi-factor
rough Heston model. -/
@[expose] def roughHestonOptimalQ (c b vartheta x fx fxx : ℝ) : ℝ :=
  max 0 (-(c * vartheta * fx) / (b ^ 2 * x * fxx))

/-- Exact quadratic completion-of-squares decomposition of `roughHestonReinsuranceGenerator`
around the unconstrained stationary controls `(reinsuranceOptimalQ, roughHestonOptimalPi)`. -/
theorem roughHestonReinsuranceGenerator_sub_opt {l : ℕ}
    (r lam kappa sigma rho c b vartheta q pi x xi : ℝ)
    (weights meanReversions v : Fin l → ℝ)
    (fx fxx : ℝ) (fvi fxvi : Fin l → ℝ) (fvivj : Fin l → Fin l → ℝ)
    (hb : b ≠ 0) (hx : x ≠ 0) (hfxx : fxx ≠ 0) :
    roughHestonReinsuranceGenerator r lam kappa sigma rho c b vartheta q pi x xi
        weights meanReversions v fx fxx fvi fxvi fvivj -
      roughHestonReinsuranceGenerator r lam kappa sigma rho c b vartheta
        (reinsuranceOptimalQ c b vartheta x fx fxx)
        (roughHestonOptimalPi lam sigma rho x fx fxx fxvi) x xi
        weights meanReversions v fx fxx fvi fxvi fvivj =
      (roughVarianceLift weights xi v * x ^ 2 * fxx / 2) *
          (pi - roughHestonOptimalPi lam sigma rho x fx fxx fxvi) ^ 2 +
        (b ^ 2 * x ^ 2 * fxx / 2) * (q - reinsuranceOptimalQ c b vartheta x fx fxx) ^ 2 := by
  unfold roughHestonReinsuranceGenerator roughHestonOptimalPi reinsuranceOptimalQ
  dsimp only
  have hfactor : ∀ p : ℝ,
      (∑ i : Fin l, rho * sigma * x * p * roughVarianceLift weights xi v * fxvi i) =
        rho * sigma * x * p * roughVarianceLift weights xi v * ∑ i : Fin l, fxvi i := fun p ↦ by
    rw [← Finset.mul_sum]
  rw [hfactor pi, hfactor (-((lam * fx + rho * sigma * ∑ j : Fin l, fxvi j) / (x * fxx)))]
  field_simp [hb, hx, hfxx]
  ring

/-- Global optimality of `(roughHestonOptimalQ, roughHestonOptimalPi)` over `q ≥ 0` and
`pi ∈ ℝ` whenever `0 < roughVarianceLift weights xi v`, `b ≠ 0`, `x ≠ 0`, and `fxx < 0`. -/
theorem roughHestonReinsuranceGenerator_le_optimal {l : ℕ}
    {r lam kappa sigma rho c b vartheta q pi x xi : ℝ}
    {weights meanReversions v : Fin l → ℝ}
    {fx fxx : ℝ} {fvi fxvi : Fin l → ℝ} {fvivj : Fin l → Fin l → ℝ}
    (hq : 0 ≤ q) (hv : 0 < roughVarianceLift weights xi v)
    (hb : b ≠ 0) (hx : x ≠ 0) (hfxx : fxx < 0) :
    roughHestonReinsuranceGenerator r lam kappa sigma rho c b vartheta q pi x xi
        weights meanReversions v fx fxx fvi fxvi fvivj ≤
      roughHestonReinsuranceGenerator r lam kappa sigma rho c b vartheta
        (roughHestonOptimalQ c b vartheta x fx fxx)
        (roughHestonOptimalPi lam sigma rho x fx fxx fxvi) x xi
        weights meanReversions v fx fxx fvi fxvi fvivj := by
  set qStar := reinsuranceOptimalQ c b vartheta x fx fxx
  set piStar := roughHestonOptimalPi lam sigma rho x fx fxx fxvi
  have hdiff_q := roughHestonReinsuranceGenerator_sub_opt r lam kappa sigma rho c b vartheta
    q pi x xi weights meanReversions v fx fxx fvi fxvi fvivj hb hx hfxx.ne
  have hdiff_opt := roughHestonReinsuranceGenerator_sub_opt r lam kappa sigma rho c b vartheta
    (max 0 qStar) piStar x xi weights meanReversions v fx fxx fvi fxvi fvivj hb hx hfxx.ne
  have ht1 : (roughVarianceLift weights xi v * x ^ 2 * fxx / 2) * (pi - piStar) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_half_quad hv hx hfxx) (sq_nonneg _)
  have hsq_comp : (max 0 qStar - qStar) ^ 2 ≤ (q - qStar) ^ 2 := by
    rcases le_total 0 qStar with h0 | h0
    · rw [max_eq_right h0]; nlinarith
    · rw [max_eq_left h0]; nlinarith
  have ht2 : (b ^ 2 * x ^ 2 * fxx / 2) * (q - qStar) ^ 2 ≤
      (b ^ 2 * x ^ 2 * fxx / 2) * (max 0 qStar - qStar) ^ 2 :=
    mul_le_mul_of_nonpos_left hsq_comp (neg_half_quad (sq_pos_of_ne_zero hb) hx hfxx)
  unfold roughHestonOptimalQ
  dsimp only [qStar, piStar] at hdiff_q hdiff_opt ht1 ht2 ⊢
  unfold reinsuranceOptimalQ at hdiff_q hdiff_opt ht2
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hdiff_opt
  linarith

end RoughHestonLaplaceAndLift

section AlgorithmAndExample

/-- Affine map transforming reference coordinates `y ∈ [-1, 1]` to physical state coordinates
in `[vmin, vmax]` for the rough Heston multi-factor grid. -/
@[expose] def roughAffineToDomain (vmin vmax y : ℝ) : ℝ :=
  (vmax - vmin) * (y + 1) / 2 + vmin

/-- Affine map transforming physical state coordinates `v ∈ [vmin, vmax]` to reference
coordinates in `[-1, 1]` for the rough Heston multi-factor grid. -/
@[expose] def roughAffineToUnit (vmin vmax v : ℝ) : ℝ :=
  2 * (v - vmin) / (vmax - vmin) - 1

/-- Left-inverse identity `roughAffineToUnit vmin vmax (roughAffineToDomain vmin vmax y) = y` when
`vmin ≠ vmax`. -/
theorem roughAffineToUnit_roughAffineToDomain {vmin vmax : ℝ} (h : vmin ≠ vmax) (y : ℝ) :
    roughAffineToUnit vmin vmax (roughAffineToDomain vmin vmax y) = y := by
  have hne : vmax - vmin ≠ 0 := sub_ne_zero.mpr h.symm
  unfold roughAffineToUnit roughAffineToDomain
  field_simp [hne]
  ring

/-- Right-inverse identity `roughAffineToDomain vmin vmax (roughAffineToUnit vmin vmax v) = v` when
`vmin ≠ vmax`. -/
theorem roughAffineToDomain_roughAffineToUnit {vmin vmax : ℝ} (h : vmin ≠ vmax) (v : ℝ) :
    roughAffineToDomain vmin vmax (roughAffineToUnit vmin vmax v) = v := by
  have hne : vmax - vmin ≠ 0 := sub_ne_zero.mpr h.symm
  unfold roughAffineToUnit roughAffineToDomain
  field_simp [hne]
  ring

/-- Finite rectangular multi-index truncation box
`∏ j : Fin (l + 1), {0, ..., M j}` for the multi-dimensional delta family expansion. -/
@[expose] def multiIndexBox {l : ℕ} (M : Fin (l + 1) → ℕ) : Finset (Fin (l + 1) → ℕ) :=
  Fintype.piFinset fun j : Fin (l + 1) ↦ Finset.range (M j + 1)

/-- Terminal expansion coefficients `V_m^N` obtained by integrating the terminal utility
`U (roughAffineToDomain xmin xmax (y 0))` against the tensor-product basis `tensorBasisFun g m y`
over the `(l + 1)`-dimensional reference hypercube `[-1, 1]^(l + 1)`. -/
@[expose] def roughHestonTerminalCoeff {l : ℕ}
    (g : Fin (l + 1) → ℕ → ℝ → ℝ) (U : ℝ → ℝ) (xmin xmax : ℝ)
    (m : Fin (l + 1) → ℕ) : ℝ :=
  ∫ y : Fin (l + 1) → ℝ,
    U (roughAffineToDomain xmin xmax (y 0)) * tensorBasisFun g m y
    ∂Measure.pi (fun _ : Fin (l + 1) ↦ volume.restrict (Set.Icc (-1 : ℝ) 1))

/-- Single backward Euler time step updating the multi-factor delta-family expansion
coefficients `V^{n+1} ↦ V^n` via the generator inner-product matrix `genMatrix`. -/
@[expose] def roughHestonBackwardStep {l : ℕ} (M : Fin (l + 1) → ℕ) (h : ℝ)
    (genMatrix : (Fin (l + 1) → ℕ) → (Fin (l + 1) → ℕ) → ℝ)
    (VNext : (Fin (l + 1) → ℕ) → ℝ) (m : Fin (l + 1) → ℕ) : ℝ :=
  VNext m + h * ∑ k ∈ multiIndexBox M, VNext k * genMatrix m k

/-- Backward time-stepping recursion computing the delta-family expansion coefficients
`stepsFromTerminal` steps backward from maturity `t_N = T` (with `stepsFromTerminal = 0` giving
the terminal coefficients `V^N`). -/
@[expose] def roughHestonBackwardCoeffs {l : ℕ}
    (M : Fin (l + 1) → ℕ) (h : ℝ)
    (g : Fin (l + 1) → ℕ → ℝ → ℝ) (U : ℝ → ℝ) (xmin xmax : ℝ)
    (genMatrix : ℕ → (Fin (l + 1) → ℕ) → (Fin (l + 1) → ℕ) → ℝ) :
    ℕ → (Fin (l + 1) → ℕ) → ℝ
  | 0 => roughHestonTerminalCoeff g U xmin xmax
  | s + 1 =>
      roughHestonBackwardStep M h (genMatrix s)
        (roughHestonBackwardCoeffs M h g U xmin xmax genMatrix s)

/-- Reconstructed value function approximation `∑ m ∈ multiIndexBox M, V_m * tensorBasisFun g m v`
from truncated delta-family coefficients `V`. -/
@[expose] def roughHestonApproxValue {l : ℕ} (M : Fin (l + 1) → ℕ)
    (g : Fin (l + 1) → ℕ → ℝ → ℝ) (V : (Fin (l + 1) → ℕ) → ℝ)
    (v : Fin (l + 1) → ℝ) : ℝ :=
  ∑ m ∈ multiIndexBox M, V m * tensorBasisFun g m v

/-- At zero backward steps (`t_N = T`), `roughHestonBackwardCoeffs` equals the terminal projection
`roughHestonTerminalCoeff`. -/
@[simp]
theorem roughHestonBackwardCoeffs_zero {l : ℕ}
    (M : Fin (l + 1) → ℕ) (h : ℝ)
    (g : Fin (l + 1) → ℕ → ℝ → ℝ) (U : ℝ → ℝ) (xmin xmax : ℝ)
    (genMatrix : ℕ → (Fin (l + 1) → ℕ) → (Fin (l + 1) → ℕ) → ℝ) :
    roughHestonBackwardCoeffs M h g U xmin xmax genMatrix 0 =
      roughHestonTerminalCoeff g U xmin xmax := rfl

/-- At `s + 1` backward steps, `roughHestonBackwardCoeffs` satisfies the backward Euler step
equation. -/
theorem roughHestonBackwardCoeffs_succ {l : ℕ}
    (M : Fin (l + 1) → ℕ) (h : ℝ)
    (g : Fin (l + 1) → ℕ → ℝ → ℝ) (U : ℝ → ℝ) (xmin xmax : ℝ)
    (genMatrix : ℕ → (Fin (l + 1) → ℕ) → (Fin (l + 1) → ℕ) → ℝ)
    (s : ℕ) (m : Fin (l + 1) → ℕ) :
    roughHestonBackwardCoeffs M h g U xmin xmax genMatrix (s + 1) m =
      roughHestonBackwardCoeffs M h g U xmin xmax genMatrix s m +
        h * ∑ k ∈ multiIndexBox M,
          roughHestonBackwardCoeffs M h g U xmin xmax genMatrix s k * genMatrix s m k := rfl

/-- Calibrated insurance claim arrival rate `c = 0.13`. -/
@[expose] def example32C : ℝ := 0.13
/-- Calibrated insurance claim volatility `b = 0.6`. -/
@[expose] def example32B : ℝ := 0.6
/-- Calibrated insurer safety loading `eta = 0.3`. -/
@[expose] def example32Eta : ℝ := 0.3
/-- Calibrated reinsurer safety loading `vartheta = 0.5`. -/
@[expose] def example32Vartheta : ℝ := 0.5
/-- Calibrated minimum guaranteed terminal wealth threshold `L = 0`. -/
@[expose] def example32L : ℝ := 0
/-- Calibrated initial variance `V_0 = 0.02`. -/
@[expose] def example32V0 : ℝ := 0.02
/-- Calibrated number of Markovian variance approximation factors `l = 3`. -/
@[expose] def example32l : ℕ := 3
/-- Calibrated equity market price of risk `lambda = 0.5`. -/
@[expose] def example32Lam : ℝ := 0.5
/-- Calibrated leverage correlation `rho = -0.7`. -/
@[expose] def example32Rho : ℝ := -0.7
/-- Calibrated variance mean-reversion speed `kappa = 0.3`. -/
@[expose] def example32Kappa : ℝ := 0.3
/-- Calibrated long-run variance level `theta = 0.02`. -/
@[expose] def example32Theta : ℝ := 0.02
/-- Calibrated volatility of variance `sigma = 0.3`. -/
@[expose] def example32Sigma : ℝ := 0.3
/-- Calibrated risk-free interest rate `r = 0.05`. -/
@[expose] def example32R : ℝ := 0.05
/-- Calibrated initial unshifted wealth `xhat_0 = 5`. -/
@[expose] def example32Xhat0 : ℝ := 5
/-- Calibrated investment horizon `T = 1`. -/
@[expose] def example32T : ℝ := 1
/-- Calibrated basis truncation order `M = 20` per dimension. -/
@[expose] def example32M : ℕ := 20
/-- Calibrated backward time-stepping grid size `N = 2000`. -/
@[expose] def example32N : ℕ := 2000
/-- Calibrated lower wealth truncation bound `x_min = 1`. -/
@[expose] def example32Xmin : ℝ := 1
/-- Calibrated upper wealth truncation bound `x_max = 20`. -/
@[expose] def example32Xmax : ℝ := 20
/-- Calibrated lower Heston variance truncation bound `v_min = 0`. -/
@[expose] def example32VminHeston : ℝ := 0
/-- Calibrated upper Heston variance truncation bound `v_max = 1`. -/
@[expose] def example32VmaxHeston : ℝ := 1
/-- Calibrated lower multi-factor variance truncation bound `v^l_min = -0.2`. -/
@[expose] def example32VminFactor : ℝ := -0.2
/-- Calibrated upper multi-factor variance truncation bound `v^l_max = 0.2`. -/
@[expose] def example32VmaxFactor : ℝ := 0.2

/-- Verification of the no-arbitrage reinsurance safety-loading condition `eta < vartheta`
together with positivity of `c`, `b`, and `eta` for the calibrated reinsurance parameters. -/
theorem example32_no_arbitrage :
    example32Eta < example32Vartheta ∧
      0 < example32C ∧ 0 < example32B ∧ 0 < example32Eta := by
  dsimp only [example32Eta, example32Vartheta, example32C, example32B]
  norm_num

/-- Verification of the rough Heston parameter well-posedness conditions (`l = 3`, `r > 0`,
`V_0 > 0`, `-1 ≤ rho ≤ 1`, `kappa > 0`, `theta > 0`, `sigma > 0`). -/
theorem example32_roughHeston_valid :
    example32l = 3 ∧ 0 < example32R ∧ 0 < example32V0 ∧
      (-1 ≤ example32Rho ∧ example32Rho ≤ 1) ∧
      0 < example32Kappa ∧ 0 < example32Theta ∧ 0 < example32Sigma := by
  dsimp only [example32l, example32R, example32V0, example32Rho, example32Kappa,
    example32Theta, example32Sigma]
  norm_num

/-- Exact closed-form initial converted wealth `x_0 = xhat_0 + D(0)` and rigorous enclosure
`4.974 ≤ x_0 ≤ 4.975` (matching the reported three-decimal value `4.975`). -/
theorem example32_initial_converted_wealth :
    example32Xhat0 +
        reinsuranceDiscountShift example32R example32C example32Eta example32Vartheta
          example32T 0 =
      5 - (13 / 25 : ℝ) * (1 - Real.exp (-1 / 20)) ∧
    (4.974 : ℝ) ≤
      example32Xhat0 +
        reinsuranceDiscountShift example32R example32C example32Eta example32Vartheta
          example32T 0 ∧
    example32Xhat0 +
        reinsuranceDiscountShift example32R example32C example32Eta example32Vartheta
          example32T 0 ≤ 4.975 := by
  dsimp only [example32Xhat0, example32R, example32C, example32Eta, example32Vartheta,
    example32T]
  have hr : (0.05 : ℝ) ≠ 0 := by norm_num
  rw [reinsuranceDiscountShift_eq_closed hr]
  unfold reinsuranceDiscountShiftClosed
  have hexact : (5 : ℝ) + 0.13 * (0.3 - 0.5) * (1 - Real.exp (-0.05 * (1 - 0))) / 0.05 =
      5 - (13 / 25 : ℝ) * (1 - Real.exp (-1 / 20)) := by
    have harg : (-0.05 : ℝ) * (1 - 0) = -1 / 20 := by norm_num
    rw [harg]
    ring
  have hlower_exp : (19 / 20 : ℝ) ≤ Real.exp (-1 / 20) := by
    have h := Real.add_one_le_exp (-1 / 20 : ℝ)
    linarith
  have hupper_exp : Real.exp (-1 / 20) ≤ 800 / 841 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_one, Nat.factorial_two] at hsum
    have h1 : (841 / 800 : ℝ) ≤ Real.exp (1 / 20 : ℝ) := by norm_num at hsum; linarith
    have hneg : Real.exp (-1 / 20 : ℝ) = (Real.exp (1 / 20 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [hneg]
    have hinv : (Real.exp (1 / 20 : ℝ))⁻¹ ≤ (841 / 800 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) h1
    linarith
  rw [hexact]
  refine ⟨rfl, ?_, ?_⟩ <;> linarith

end AlgorithmAndExample

end Papers.arxiv_2202_12745
