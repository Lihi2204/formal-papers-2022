module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Valencia-Negrete, "Approximate
   solutions for Dorodnitzyn's gaseous boundary layer limit formula", arXiv:2201.00282v1,
   https://arxiv.org/abs/2201.00282v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Source: Carla V. Valencia-Negrete, "Approximate solutions for Dorodnitzyn's gaseous boundary
  layer limit formula", arXiv:2201.00282 (v1), https://arxiv.org/abs/2201.00282v1
- Copyright: Copyright © 2022 Carla V. Valencia-Negrete.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- Disclaimer: The source work is licensed "as-is" without warranties of any kind (see Section 5,
  Disclaimer of Warranties and Limitation of Liability, of CC BY 4.0).
- Adaptation notice: This Lean 4 formalization is an AI-generated adaptation of the source
  preprint; nothing in this formalization implies endorsement by the original author or licensor.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compressible Enthalpy Power Series and Pohlhausen Quartic Approximations

This module formalizes the physical power-law viscosity factor, binomial power-series expansion,
Taylor polynomial asymptotics, and Pohlhausen quartic velocity profile approximations for
Dorodnitzyn's gaseous boundary-layer limit equation in Carla V. Valencia-Negrete,
*Approximate solutions for Dorodnitzyn's gaseous boundary layer limit formula*
(`arXiv:2201.00282v1`).

## Main declarations

- **Physical power-law viscosity and enthalpy factor**:
  - `Papers.arxiv_2201_00282.totalEnthalpy`, `Papers.arxiv_2201_00282.powerLawViscosityRatio`,
    `Papers.arxiv_2201_00282.viscosityExponent_eq`, `Papers.arxiv_2201_00282.enthalpyFactor`,
    `Papers.arxiv_2201_00282.enthalpyFactor_pos`,
    `Papers.arxiv_2201_00282.enthalpyFactor_eq_one_div_rpow`,
    `Papers.arxiv_2201_00282.contDiffAt_enthalpyFactor`,
    `Papers.arxiv_2201_00282.hasDerivAt_enthalpyFactor`.
- **Binomial power series and Taylor asymptotics**:
  - `Papers.arxiv_2201_00282.enthalpySeriesCoeff`, `Papers.arxiv_2201_00282.hasSum_enthalpyFactor`,
    `Papers.arxiv_2201_00282.hasSum_enthalpyFactor_of_abs_lt_sqrt`.
  - `Papers.arxiv_2201_00282.enthalpyQuadApprox`,
    `Papers.arxiv_2201_00282.isBigO_enthalpyFactor_sub_quadApprox`,
    `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_quadApprox`.
  - `Papers.arxiv_2201_00282.enthalpyQuarticApprox`,
    `Papers.arxiv_2201_00282.enthalpyQuarticApprox_eq`,
    `Papers.arxiv_2201_00282.isBigO_enthalpyFactor_sub_quarticApprox`,
    `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_quarticApprox`.
  - `Papers.arxiv_2201_00282.enthalpySexticApprox`,
    `Papers.arxiv_2201_00282.isBigO_enthalpyFactor_sub_sexticApprox`,
    `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_sexticApprox_pow_six`,
    `Papers.arxiv_2201_00282.isLittleO_enthalpyFactor_sub_sexticApprox_pow_seven`.
  - `Papers.arxiv_2201_00282.enthalpyLiteralEq3Approx`,
    `Papers.arxiv_2201_00282.tendsto_enthalpyFactor_sub_literalEq3Approx_div_pow_four`,
    `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_four`,
    `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_six`,
    `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_quadApprox_pow_four`,
    `Papers.arxiv_2201_00282.not_isLittleO_enthalpyFactor_sub_quarticApprox_pow_six`.
- **Pohlhausen quartic profile and Picard integral asymptotics**:
  - `Papers.arxiv_2201_00282.pohlhausenLambda`, `Papers.arxiv_2201_00282.pohlhausenQuartic`,
    `Papers.arxiv_2201_00282.pohlhausenProfile`,
    `Papers.arxiv_2201_00282.pohlhausenQuartic_boundary_iff`,
    `Papers.arxiv_2201_00282.pohlhausenProfile_zero_lam`.
  - `Papers.arxiv_2201_00282.isBigO_pohlhausen_picard_integral`,
    `Papers.arxiv_2201_00282.isLittleO_pohlhausen_picard_integral`.

## Source correspondence

- Section 1 (`template.tex:97-119`) and Section 2 (`template.tex:193`):
  total enthalpy $i_0 = c_p T_0$, empirical power-law viscosity ratio
  $\mu / \mu_h = (T / T_h)^{19/25}$, exponent relation $19/25 - 1 = -6/25$, and nonlinear factor
  $f(u) = (1 - u^2 / (2 i_0))^{-6/25}$.
- Section 3, Lemma 2 (Eq. 3, `template.tex:230-262`):
  convergent binomial power-series expansion and low-degree Taylor approximations of
  $(1 - u^2 / (2 i_0))^{-6/25}$ near $u = 0$.
- Section 3, Remark 1 (`template.tex:264-274`) and Picard substitution in the proof of Theorem 1
  (Eq. 4, `template.tex:304-315`):
  Pohlhausen parameter $\lambda$, fourth-degree boundary-value polynomial
  $A z + B z^2 + C z^3 + D z^4$, constant-free-stream specialization $2 U z - 2 U z^3 + U z^4$,
  and asymptotic expansion of the integrated quartic enthalpy approximation.

## Formalization notes

- **Statement discrepancies in Lemma 2 (Eq. 3, `template.tex:232-237`)**:
  In Eq. (3), the second quartic term generated by $\frac{1}{2}\theta^2$ in
  $\exp(\theta) = 1 + \theta + \frac{1}{2}\theta^2 + \cdots$ with
  $\theta = -\frac{6}{25}\ln(1 - u^2 / (2 i_0))$ is written with coefficient
  $\frac{1}{2} \cdot \frac{6}{25}$ rather than $\frac{1}{2} \cdot (\frac{6}{25})^2$, giving total
  $u^4 / (2 i_0)^2$ coefficient $\frac{6}{25} = \frac{150}{625}$ instead of the binomial coefficient
  $\binom{6/25 + 1}{2} = \frac{93}{625}$ (`enthalpySeriesCoeff_two`,
  `enthalpySeriesCoeff_two_eq_split`). For every $i_0 > 0$, the literal Eq. (3) remainder divided
  by $u^4$ tends to $-\frac{57}{625 (2 i_0)^2} \neq 0$ as $u \to 0$
  (`tendsto_enthalpyFactor_sub_literalEq3Approx_div_pow_four`), so it is neither $o(u^4)$ nor
  $o(u^6)$ (`not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_four`,
  `not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_six`). Moreover, even with the corrected
  quartic coefficient $\frac{93}{625}$ (`enthalpyQuarticApprox`), the remainder is $O(u^6)$ and
  $o(u^5)$ (`isBigO_enthalpyFactor_sub_quarticApprox`,
  `isLittleO_enthalpyFactor_sub_quarticApprox`), not $o(u^6)$
  (`not_isLittleO_enthalpyFactor_sub_quarticApprox_pow_six`), because the $u^6$ coefficient is
  $\binom{6/25 + 2}{3} = \frac{1736}{15625} \neq 0$ (`enthalpySeriesCoeff_three`); including that
  sextic term (`enthalpySexticApprox`) yields $O(u^8)$ and $o(u^6)$. Analogously, in Section 1
  (`template.tex:117-119`), the quadratic truncation remainder is $O(u^4)$ and $o(u^3)$
  (`isBigO_enthalpyFactor_sub_quadApprox`, `isLittleO_enthalpyFactor_sub_quadApprox`), not
  $o(u^4)$ (`not_isLittleO_enthalpyFactor_sub_quadApprox_pow_four`), since the $u^4$ coefficient
  $\frac{93}{625 (2 i_0)^2}$ is nonzero for $i_0 > 0$.
- **Exponent discrepancy in the Picard integral (`template.tex:79-80, 285-286, 308-315`)**:
  Substituting $u_0(\tau) = 2 U \tau - 2 U \tau^3 + U \tau^4$ into
  $1 + \frac{6}{25}\frac{u_0(\tau)^2}{2 i_0} + \cdots$ produces leading quadratic term
  $\frac{6}{25}\frac{4 U^2}{2 i_0}\tau^2 + O(\tau^4)$, whose integral over $[0, z]$ has cubic term
  $\frac{6}{25}\frac{1}{2 i_0}\frac{4 U^2}{3} z^3$ with remainder $O(z^5)$
  (`isBigO_pohlhausen_picard_integral`) and $o(z^4)$ (`isLittleO_pohlhausen_picard_integral`),
  rather than $\frac{4 U^2}{3} z^4 + o(z^5)$.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2201_00282

/-! ### 1. Physical power-law viscosity and enthalpy factor -/

/-- Constant total enthalpy $i_0 = c_p T_0$, given specific heat at constant pressure $c_p$ and
absolute surface temperature $T_0$. -/
noncomputable def totalEnthalpy (cₚ T₀ : ℝ) : ℝ :=
  cₚ * T₀

theorem totalEnthalpy_def (cₚ T₀ : ℝ) : totalEnthalpy cₚ T₀ = cₚ * T₀ :=
  rfl

/-- Total enthalpy $c_p T_0$ is strictly positive when both $c_p$ and $T_0$ are strictly
positive. -/
theorem totalEnthalpy_pos {cₚ T₀ : ℝ} (hcₚ : 0 < cₚ) (hT₀ : 0 < T₀) :
    0 < totalEnthalpy cₚ T₀ :=
  mul_pos hcₚ hT₀

/-- Empirical power-law dynamic viscosity ratio $(T / T_h)^{19/25}$ for absolute temperature $T$
and free-stream temperature $T_h$. -/
noncomputable def powerLawViscosityRatio (T Tₕ : ℝ) : ℝ :=
  (T / Tₕ) ^ ((19 : ℝ) / 25)

theorem powerLawViscosityRatio_def (T Tₕ : ℝ) :
    powerLawViscosityRatio T Tₕ = (T / Tₕ) ^ ((19 : ℝ) / 25) :=
  rfl

/-- The power-law viscosity ratio $(T / T_h)^{19/25}$ is strictly positive for $T > 0$ and
$T_h > 0$. -/
theorem powerLawViscosityRatio_pos {T Tₕ : ℝ} (hT : 0 < T) (hTₕ : 0 < Tₕ) :
    0 < powerLawViscosityRatio T Tₕ :=
  Real.rpow_pos_of_pos (div_pos hT hTₕ) _

/-- Arithmetic relation $19/25 - 1 = -6/25$ linking the power-law viscosity exponent $19/25$ to the
compressible boundary-layer exponent $-6/25$. -/
theorem viscosityExponent_eq : (19 : ℝ) / 25 - 1 = -(6 / 25) := by
  norm_num

/-- Compressible enthalpy factor $(1 - u^2 / (2 i_0))^{-6/25}$ appearing on the right-hand side of
Dorodnitzyn's boundary-layer limit ordinary differential equation. -/
noncomputable def enthalpyFactor (i₀ u : ℝ) : ℝ :=
  (1 - u ^ 2 / (2 * i₀)) ^ (-(6 / 25 : ℝ))

theorem enthalpyFactor_def (i₀ u : ℝ) :
    enthalpyFactor i₀ u = (1 - u ^ 2 / (2 * i₀)) ^ (-(6 / 25 : ℝ)) :=
  rfl

@[simp, grind =]
theorem enthalpyFactor_zero (i₀ : ℝ) : enthalpyFactor i₀ 0 = 1 := by
  simp [enthalpyFactor]

@[simp, grind =]
theorem enthalpyFactor_neg (i₀ u : ℝ) : enthalpyFactor i₀ (-u) = enthalpyFactor i₀ u := by
  simp [enthalpyFactor]

private lemma one_sub_sq_div_two_mul_pos {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu : u ^ 2 < 2 * i₀) :
    0 < 1 - u ^ 2 / (2 * i₀) :=
  sub_pos.mpr ((div_lt_one (mul_pos zero_lt_two hi₀)).mpr hu)

/-- For $i_0 > 0$ and $u^2 < 2 i_0$, the enthalpy factor $(1 - u^2 / (2 i_0))^{-6/25}$ is strictly
positive. -/
theorem enthalpyFactor_pos {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu : u ^ 2 < 2 * i₀) :
    0 < enthalpyFactor i₀ u :=
  Real.rpow_pos_of_pos (one_sub_sq_div_two_mul_pos hi₀ hu) _

/-- For $i_0 > 0$ and $u^2 < 2 i_0$, the enthalpy factor equals the reciprocal positive fractional
power $1 / (1 - u^2 / (2 i_0))^{6/25}$. -/
theorem enthalpyFactor_eq_one_div_rpow {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu : u ^ 2 < 2 * i₀) :
    enthalpyFactor i₀ u = 1 / (1 - u ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) := by
  rw [enthalpyFactor, Real.rpow_neg (one_sub_sq_div_two_mul_pos hi₀ hu).le, one_div]

/-- For $i_0 > 0$ and $u^2 < 2 i_0$, `enthalpyFactor i₀` is $C^n$ at $u$ for every smoothness order
$n$. -/
theorem contDiffAt_enthalpyFactor {i₀ u : ℝ} {n : WithTop ℕ∞} (hi₀ : 0 < i₀)
    (hu : u ^ 2 < 2 * i₀) :
    ContDiffAt ℝ n (enthalpyFactor i₀) u := by
  have hbase : ContDiffAt ℝ n (fun v : ℝ ↦ 1 - v ^ 2 / (2 * i₀)) u :=
    contDiffAt_const.sub ((contDiffAt_id.pow 2).div_const (2 * i₀))
  exact hbase.rpow_const_of_ne (one_sub_sq_div_two_mul_pos hi₀ hu).ne'

/-- Derivative of `enthalpyFactor i₀` at $u$ in the subsonic-enthalpy regime $i_0 > 0$,
$u^2 < 2 i_0$. -/
theorem hasDerivAt_enthalpyFactor {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu : u ^ 2 < 2 * i₀) :
    HasDerivAt (enthalpyFactor i₀)
      ((6 / 25) * (u / i₀) * (1 - u ^ 2 / (2 * i₀)) ^ (-(31 / 25 : ℝ))) u := by
  have hpos : 0 < 1 - u ^ 2 / (2 * i₀) := one_sub_sq_div_two_mul_pos hi₀ hu
  have hinner : HasDerivAt (fun v : ℝ ↦ 1 - v ^ 2 / (2 * i₀)) (-(2 * u / (2 * i₀))) u := by
    simpa using (((hasDerivAt_pow 2 u).div_const (2 * i₀)).const_sub (1 : ℝ))
  have hrpow := hinner.rpow_const (p := -(6 / 25 : ℝ)) (Or.inl hpos.ne')
  unfold enthalpyFactor
  convert hrpow using 1
  have hdiv : 2 * u / (2 * i₀) = u / i₀ := mul_div_mul_left u i₀ two_ne_zero
  have hexp : -(6 / 25 : ℝ) - 1 = -(31 / 25 : ℝ) := by norm_num
  rw [hdiv, hexp]
  ring

/-! ### 2. Binomial series coefficients and convergent power series -/

/-- Generalized binomial coefficient $\binom{6/25 + n - 1}{n}$ governing the Maclaurin expansion
of $(1 - x)^{-6/25} = \sum_{n=0}^\infty \binom{6/25 + n - 1}{n} x^n$. -/
noncomputable def enthalpySeriesCoeff (n : ℕ) : ℝ :=
  Ring.choose ((6 / 25 : ℝ) + n - 1) n

theorem enthalpySeriesCoeff_def (n : ℕ) :
    enthalpySeriesCoeff n = Ring.choose ((6 / 25 : ℝ) + n - 1) n :=
  rfl

@[simp]
theorem enthalpySeriesCoeff_zero : enthalpySeriesCoeff 0 = 1 := by
  simp [enthalpySeriesCoeff]

@[simp]
theorem enthalpySeriesCoeff_one : enthalpySeriesCoeff 1 = 6 / 25 := by
  simp [enthalpySeriesCoeff]

@[simp]
theorem enthalpySeriesCoeff_two : enthalpySeriesCoeff 2 = 93 / 625 := by
  rw [enthalpySeriesCoeff_def]
  have h := Ring.choose_smul_choose ((6 / 25 : ℝ) + (2 : ℕ) - 1) (n := 2) (k := 1) (by decide)
  rw [show Nat.choose 2 1 = 2 by decide, nsmul_eq_mul, Ring.choose_one_right,
    Ring.choose_one_right] at h
  push_cast at h ⊢
  linarith

/-- Decomposition of the second binomial coefficient $\frac{93}{625}$ into the linear-logarithm
contribution $\frac{1}{2}\cdot\frac{6}{25}$ and quadratic-logarithm contribution
$\frac{1}{2}\cdot(\frac{6}{25})^2$ from $\exp(-\frac{6}{25}\ln(1 - x))$. -/
theorem enthalpySeriesCoeff_two_eq_split :
    enthalpySeriesCoeff 2 = (6 / 25) / 2 + (1 / 2) * (6 / 25) ^ 2 := by
  rw [enthalpySeriesCoeff_two]
  norm_num

@[simp]
theorem enthalpySeriesCoeff_three : enthalpySeriesCoeff 3 = 1736 / 15625 := by
  rw [enthalpySeriesCoeff_def]
  have h := Ring.choose_smul_choose ((6 / 25 : ℝ) + (3 : ℕ) - 1) (n := 3) (k := 1) (by decide)
  have h2 : Ring.choose ((6 / 25 : ℝ) + (3 : ℕ) - 1 - (1 : ℕ)) 2 = 93 / 625 := by
    rw [← enthalpySeriesCoeff_two, enthalpySeriesCoeff_def]
    congr 1
    norm_num
  rw [show Nat.choose 3 1 = 3 by decide, show 3 - 1 = 2 by decide, nsmul_eq_mul,
    Ring.choose_one_right, h2] at h
  push_cast at h ⊢
  linarith

private noncomputable def enthalpyPowerSeries : FormalMultilinearSeries ℝ ℝ ℝ :=
  .ofScalars ℝ enthalpySeriesCoeff

private lemma enthalpyPowerSeries_apply (n : ℕ) (x : ℝ) :
    enthalpyPowerSeries n (fun _ ↦ x) = enthalpySeriesCoeff n * x ^ n := by
  rw [enthalpyPowerSeries, FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, Fin.prod_const, smul_eq_mul, mul_comm]

/-- For $i_0 > 0$ and $u^2 < 2 i_0$, the binomial power series
$\sum_{n=0}^\infty \binom{6/25 + n - 1}{n} (u^2 / (2 i_0))^n$ converges to `enthalpyFactor i₀ u`. -/
theorem hasSum_enthalpyFactor {i₀ u : ℝ} (hi₀ : 0 < i₀) (hu : u ^ 2 < 2 * i₀) :
    HasSum (fun n : ℕ ↦ enthalpySeriesCoeff n * (u ^ 2 / (2 * i₀)) ^ n)
      (enthalpyFactor i₀ u) := by
  have h2i₀ : 0 < 2 * i₀ := mul_pos zero_lt_two hi₀
  have hx_nonneg : 0 ≤ u ^ 2 / (2 * i₀) := div_nonneg (sq_nonneg u) h2i₀.le
  have hx_lt_one : u ^ 2 / (2 * i₀) < 1 := (div_lt_one h2i₀).mpr hu
  have hx_ball : u ^ 2 / (2 * i₀) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg hx_nonneg]
    exact ENNReal.ofReal_lt_one.mpr hx_lt_one
  have hser : HasSum (fun n : ℕ ↦ enthalpyPowerSeries n (fun _ ↦ u ^ 2 / (2 * i₀)))
      (1 / (1 - (0 + u ^ 2 / (2 * i₀))) ^ ((6 : ℝ) / 25)) :=
    (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((6 : ℝ) / 25)).hasSum hx_ball
  rw [enthalpyFactor_eq_one_div_rpow hi₀ hu]
  simpa only [enthalpyPowerSeries_apply, zero_add] using hser

/-- Norm-bound form of `hasSum_enthalpyFactor`: for $i_0 > 0$ and $|u| < \sqrt{2 i_0}$, the
binomial power series converges to `enthalpyFactor i₀ u`. -/
theorem hasSum_enthalpyFactor_of_abs_lt_sqrt {i₀ u : ℝ} (hi₀ : 0 < i₀)
    (hu : |u| < Real.sqrt (2 * i₀)) :
    HasSum (fun n : ℕ ↦ enthalpySeriesCoeff n * (u ^ 2 / (2 * i₀)) ^ n)
      (enthalpyFactor i₀ u) := by
  have hsq : u ^ 2 < 2 * i₀ := by
    have hlt := pow_lt_pow_left₀ hu (abs_nonneg u) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt (mul_pos zero_lt_two hi₀).le] at hlt
  exact hasSum_enthalpyFactor hi₀ hsq

/-! ### 3. Taylor polynomials and asymptotic expansions near zero -/

private lemma hasFPowerSeriesAt_one_div_one_sub_rpow :
    HasFPowerSeriesAt (fun x : ℝ ↦ 1 / (1 - x) ^ ((6 : ℝ) / 25)) enthalpyPowerSeries 0 :=
  (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero ((6 : ℝ) / 25)).hasFPowerSeriesAt

private lemma eventuallyEq_enthalpyFactor_one_div_rpow {i₀ : ℝ} (hi₀ : 0 < i₀) :
    enthalpyFactor i₀ =ᶠ[𝓝 0] fun u : ℝ ↦ 1 / (1 - u ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) := by
  have hopen : IsOpen {u : ℝ | u ^ 2 < 2 * i₀} :=
    isOpen_lt (continuous_pow 2) continuous_const
  have hmem : (0 : ℝ) ∈ {u : ℝ | u ^ 2 < 2 * i₀} := by
    simpa using mul_pos zero_lt_two hi₀
  filter_upwards [hopen.mem_nhds hmem] with u hu
  exact enthalpyFactor_eq_one_div_rpow hi₀ hu

private lemma isBigO_enthalpyFactor_sub_partialSum {i₀ : ℝ} (hi₀ : 0 < i₀) (m : ℕ) :
    (fun u : ℝ ↦ enthalpyFactor i₀ u - enthalpyPowerSeries.partialSum m (u ^ 2 / (2 * i₀)))
      =O[𝓝 0] (fun u : ℝ ↦ u ^ (2 * m)) := by
  have hbase :
      (fun x : ℝ ↦ 1 / (1 - x) ^ ((6 : ℝ) / 25) - enthalpyPowerSeries.partialSum m x)
        =O[𝓝 0] (fun x : ℝ ↦ ‖x‖ ^ m) := by
    simpa using hasFPowerSeriesAt_one_div_one_sub_rpow.isBigO_sub_partialSum_pow m
  have htend : Tendsto (fun u : ℝ ↦ u ^ 2 / (2 * i₀)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ ↦ u ^ 2 / (2 * i₀)) :=
      (continuous_pow 2).div_const (2 * i₀)
    simpa using hcont.tendsto 0
  have hcomp := hbase.comp_tendsto htend
  have hcongr :
      (fun u : ℝ ↦ enthalpyFactor i₀ u - enthalpyPowerSeries.partialSum m (u ^ 2 / (2 * i₀)))
        =ᶠ[𝓝 0]
      (fun u : ℝ ↦
        1 / (1 - u ^ 2 / (2 * i₀)) ^ ((6 : ℝ) / 25) -
          enthalpyPowerSeries.partialSum m (u ^ 2 / (2 * i₀))) :=
    (eventuallyEq_enthalpyFactor_one_div_rpow hi₀).sub EventuallyEq.rfl
  have hrhs :
      (fun u : ℝ ↦ ‖u ^ 2 / (2 * i₀)‖ ^ m) =O[𝓝 0] (fun u : ℝ ↦ u ^ (2 * m)) := by
    rw [isBigO_iff]
    refine ⟨|2 * i₀|⁻¹ ^ m, Eventually.of_forall fun u ↦ ?_⟩
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) m), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, abs_pow, abs_pow, div_eq_mul_inv, mul_pow, pow_mul, mul_comm]
  exact (hcomp.congr' hcongr.symm EventuallyEq.rfl).trans hrhs

/-- Quadratic Maclaurin approximation $1 + \frac{6}{25} \frac{u^2}{2 i_0}$ to
`enthalpyFactor i₀ u`. -/
noncomputable def enthalpyQuadApprox (i₀ u : ℝ) : ℝ :=
  1 + (6 / 25) * (u ^ 2 / (2 * i₀))

theorem enthalpyQuadApprox_def (i₀ u : ℝ) :
    enthalpyQuadApprox i₀ u = 1 + (6 / 25) * (u ^ 2 / (2 * i₀)) :=
  rfl

@[simp, grind =]
theorem enthalpyQuadApprox_zero (i₀ : ℝ) : enthalpyQuadApprox i₀ 0 = 1 := by
  simp [enthalpyQuadApprox]

/-- For $i_0 > 0$, subtracting the quadratic approximation `enthalpyQuadApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $O(u^4)$ remainder as $u \to 0$. -/
theorem isBigO_enthalpyFactor_sub_quadApprox {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpyQuadApprox i₀ u) =O[𝓝 0] (fun u ↦ u ^ 4) := by
  have h := isBigO_enthalpyFactor_sub_partialSum hi₀ 2
  refine h.congr' (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, enthalpyPowerSeries_apply, enthalpySeriesCoeff_zero,
    enthalpySeriesCoeff_one, enthalpyQuadApprox]
  ring

/-- For $i_0 > 0$, subtracting the quadratic approximation `enthalpyQuadApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $o(u^3)$ remainder as $u \to 0$. -/
theorem isLittleO_enthalpyFactor_sub_quadApprox {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpyQuadApprox i₀ u) =o[𝓝 0] (fun u ↦ u ^ 3) :=
  (isBigO_enthalpyFactor_sub_quadApprox hi₀).trans_isLittleO (isLittleO_pow_pow (by decide))

/-- Quartic Maclaurin approximation to `enthalpyFactor i₀ u` written in exponential-logarithmic
split form $1 + \frac{6}{25}\frac{u^2}{2 i_0} + \frac{6}{25}\frac{u^4}{2 (2 i_0)^2} +
\frac{1}{2}(\frac{6}{25})^2 \frac{u^4}{(2 i_0)^2}$. -/
noncomputable def enthalpyQuarticApprox (i₀ u : ℝ) : ℝ :=
  1 + (6 / 25) * (u ^ 2 / (2 * i₀)) + (6 / 25) * (u ^ 4 / (2 * (2 * i₀) ^ 2)) +
    (1 / 2) * (6 / 25) ^ 2 * (u ^ 4 / (2 * i₀) ^ 2)

theorem enthalpyQuarticApprox_def (i₀ u : ℝ) :
    enthalpyQuarticApprox i₀ u =
      1 + (6 / 25) * (u ^ 2 / (2 * i₀)) + (6 / 25) * (u ^ 4 / (2 * (2 * i₀) ^ 2)) +
        (1 / 2) * (6 / 25) ^ 2 * (u ^ 4 / (2 * i₀) ^ 2) :=
  rfl

@[simp, grind =]
theorem enthalpyQuarticApprox_zero (i₀ : ℝ) : enthalpyQuarticApprox i₀ 0 = 1 := by
  simp [enthalpyQuarticApprox]

/-- Collected-coefficient form of `enthalpyQuarticApprox`: the two $u^4$ terms combine to
$\frac{93}{625} \frac{u^4}{(2 i_0)^2}$. -/
theorem enthalpyQuarticApprox_eq (i₀ u : ℝ) :
    enthalpyQuarticApprox i₀ u =
      1 + (6 / 25) * (u ^ 2 / (2 * i₀)) + (93 / 625) * (u ^ 4 / (2 * i₀) ^ 2) := by
  rw [enthalpyQuarticApprox]
  ring

/-- For $i_0 > 0$, subtracting the quartic approximation `enthalpyQuarticApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $O(u^6)$ remainder as $u \to 0$. -/
theorem isBigO_enthalpyFactor_sub_quarticApprox {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) =O[𝓝 0] (fun u ↦ u ^ 6) := by
  have h := isBigO_enthalpyFactor_sub_partialSum hi₀ 3
  refine h.congr' (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, enthalpyPowerSeries_apply, enthalpySeriesCoeff_zero,
    enthalpySeriesCoeff_one, enthalpySeriesCoeff_two, enthalpyQuarticApprox_eq]
  ring

/-- For $i_0 > 0$, subtracting the quartic approximation `enthalpyQuarticApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $o(u^5)$ remainder as $u \to 0$. -/
theorem isLittleO_enthalpyFactor_sub_quarticApprox {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) =o[𝓝 0] (fun u ↦ u ^ 5) :=
  (isBigO_enthalpyFactor_sub_quarticApprox hi₀).trans_isLittleO (isLittleO_pow_pow (by decide))

/-- Sextic Maclaurin approximation to `enthalpyFactor i₀ u`, extending `enthalpyQuarticApprox`
by the degree-six binomial term $\frac{1736}{15625} \frac{u^6}{(2 i_0)^3}$. -/
noncomputable def enthalpySexticApprox (i₀ u : ℝ) : ℝ :=
  enthalpyQuarticApprox i₀ u + (1736 / 15625) * (u ^ 6 / (2 * i₀) ^ 3)

theorem enthalpySexticApprox_def (i₀ u : ℝ) :
    enthalpySexticApprox i₀ u =
      enthalpyQuarticApprox i₀ u + (1736 / 15625) * (u ^ 6 / (2 * i₀) ^ 3) :=
  rfl

@[simp, grind =]
theorem enthalpySexticApprox_zero (i₀ : ℝ) : enthalpySexticApprox i₀ 0 = 1 := by
  simp [enthalpySexticApprox]

/-- For $i_0 > 0$, subtracting the sextic approximation `enthalpySexticApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $O(u^8)$ remainder as $u \to 0$. -/
theorem isBigO_enthalpyFactor_sub_sexticApprox {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpySexticApprox i₀ u) =O[𝓝 0] (fun u ↦ u ^ 8) := by
  have h := isBigO_enthalpyFactor_sub_partialSum hi₀ 4
  refine h.congr' (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, enthalpyPowerSeries_apply, enthalpySeriesCoeff_zero,
    enthalpySeriesCoeff_one, enthalpySeriesCoeff_two, enthalpySeriesCoeff_three,
    enthalpySexticApprox, enthalpyQuarticApprox_eq]
  ring

/-- For $i_0 > 0$, subtracting the sextic approximation `enthalpySexticApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $o(u^6)$ remainder as $u \to 0$. -/
theorem isLittleO_enthalpyFactor_sub_sexticApprox_pow_six {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpySexticApprox i₀ u) =o[𝓝 0] (fun u ↦ u ^ 6) :=
  (isBigO_enthalpyFactor_sub_sexticApprox hi₀).trans_isLittleO (isLittleO_pow_pow (by decide))

/-- For $i_0 > 0$, subtracting the sextic approximation `enthalpySexticApprox i₀ u` from
`enthalpyFactor i₀ u` leaves a $o(u^7)$ remainder as $u \to 0$. -/
theorem isLittleO_enthalpyFactor_sub_sexticApprox_pow_seven {i₀ : ℝ} (hi₀ : 0 < i₀) :
    (fun u ↦ enthalpyFactor i₀ u - enthalpySexticApprox i₀ u) =o[𝓝 0] (fun u ↦ u ^ 7) :=
  (isBigO_enthalpyFactor_sub_sexticApprox hi₀).trans_isLittleO (isLittleO_pow_pow (by decide))

/-! ### 4. Exact limit and sharpness disproofs for quadratic and quartic expansions -/

/-- Literal quartic polynomial written with unsquared factor $\frac{1}{2} \cdot \frac{6}{25}$ in
the final $u^4 / (2 i_0)^2$ term. -/
noncomputable def enthalpyLiteralEq3Approx (i₀ u : ℝ) : ℝ :=
  1 + (6 / 25) * (u ^ 2 / (2 * i₀)) + (6 / 25) * (u ^ 4 / (2 * (2 * i₀) ^ 2)) +
    (1 / 2) * (6 / 25) * (u ^ 4 / (2 * i₀) ^ 2)

theorem enthalpyLiteralEq3Approx_def (i₀ u : ℝ) :
    enthalpyLiteralEq3Approx i₀ u =
      1 + (6 / 25) * (u ^ 2 / (2 * i₀)) + (6 / 25) * (u ^ 4 / (2 * (2 * i₀) ^ 2)) +
        (1 / 2) * (6 / 25) * (u ^ 4 / (2 * i₀) ^ 2) :=
  rfl

@[simp, grind =]
theorem enthalpyLiteralEq3Approx_zero (i₀ : ℝ) : enthalpyLiteralEq3Approx i₀ 0 = 1 := by
  simp [enthalpyLiteralEq3Approx]

private lemma eq_zero_of_const_mul_pow_isLittleO {c : ℝ} {k : ℕ}
    (h : (fun u : ℝ ↦ c * u ^ k) =o[𝓝 0] (fun u : ℝ ↦ u ^ k)) :
    c = 0 := by
  have hlim0 : Tendsto (fun u : ℝ ↦ c * u ^ k / u ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    (h.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hlimc : Tendsto (fun u : ℝ ↦ c * u ^ k / u ^ k) (𝓝[≠] (0 : ℝ)) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (mul_div_cancel_right₀ c (pow_ne_zero k hu)).symm
  exact tendsto_nhds_unique hlimc hlim0

/-- For every $i_0 > 0$, dividing `enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u` by $u^4$
converges to $-\frac{57}{625} / (2 i_0)^2$ as $u \to 0$ with $u \neq 0$. -/
theorem tendsto_enthalpyFactor_sub_literalEq3Approx_div_pow_four {i₀ : ℝ} (hi₀ : 0 < i₀) :
    Tendsto (fun u ↦ (enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u) / u ^ 4)
      (𝓝[≠] 0) (𝓝 (-(57 / 625) / (2 * i₀) ^ 2)) := by
  have ho4 : (fun u ↦ enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) =o[𝓝 0]
      (fun u ↦ u ^ 4) :=
    (isBigO_enthalpyFactor_sub_quarticApprox hi₀).trans_isLittleO (isLittleO_pow_pow (by decide))
  have hrem0 :
      Tendsto (fun u ↦ (enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) / u ^ 4)
        (𝓝[≠] 0) (𝓝 0) :=
    (ho4.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hsum :
      Tendsto
        (fun u ↦ (enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) / u ^ 4 +
          (-(57 / 625) / (2 * i₀) ^ 2))
        (𝓝[≠] 0) (𝓝 (0 + (-(57 / 625) / (2 * i₀) ^ 2))) :=
    hrem0.add tendsto_const_nhds
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  have hdiff : enthalpyQuarticApprox i₀ u - enthalpyLiteralEq3Approx i₀ u =
      (-(57 / 625) / (2 * i₀) ^ 2) * u ^ 4 := by
    rw [enthalpyQuarticApprox_eq, enthalpyLiteralEq3Approx]
    ring
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
  calc
    (enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) / u ^ 4 + (-(57 / 625) / (2 * i₀) ^ 2)
      = (enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u +
          (-(57 / 625) / (2 * i₀) ^ 2) * u ^ 4) / u ^ 4 := by
          rw [add_div, mul_div_cancel_right₀ _ hu4]
    _ = (enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u) / u ^ 4 := by
          rw [← hdiff]
          ring

/-- For every $i_0 > 0$, `enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u` is not $o(u^4)$ as
$u \to 0$. -/
theorem not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_four {i₀ : ℝ} (hi₀ : 0 < i₀) :
    ¬ ((fun u ↦ enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u) =o[𝓝 0]
      (fun u ↦ u ^ 4)) := by
  intro h
  have h0 : Tendsto (fun u ↦ (enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u) / u ^ 4)
      (𝓝[≠] 0) (𝓝 0) :=
    (h.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have heq : -(57 / 625 : ℝ) / (2 * i₀) ^ 2 = 0 :=
    tendsto_nhds_unique (tendsto_enthalpyFactor_sub_literalEq3Approx_div_pow_four hi₀) h0
  have hneg : -(57 / 625 : ℝ) / (2 * i₀) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (pow_pos (mul_pos zero_lt_two hi₀) 2)
  exact hneg.ne heq

/-- For every $i_0 > 0$, `enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u` is not $o(u^6)$ as
$u \to 0$. -/
theorem not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_six {i₀ : ℝ} (hi₀ : 0 < i₀) :
    ¬ ((fun u ↦ enthalpyFactor i₀ u - enthalpyLiteralEq3Approx i₀ u) =o[𝓝 0]
      (fun u ↦ u ^ 6)) := by
  intro h
  exact not_isLittleO_enthalpyFactor_sub_literalEq3Approx_pow_four hi₀
    (h.trans (isLittleO_pow_pow (by decide)))

/-- Sharpness of the quadratic approximation: for every $i_0 > 0$,
`enthalpyFactor i₀ u - enthalpyQuadApprox i₀ u` is not $o(u^4)$ as $u \to 0$. -/
theorem not_isLittleO_enthalpyFactor_sub_quadApprox_pow_four {i₀ : ℝ} (hi₀ : 0 < i₀) :
    ¬ ((fun u ↦ enthalpyFactor i₀ u - enthalpyQuadApprox i₀ u) =o[𝓝 0]
      (fun u ↦ u ^ 4)) := by
  intro h2
  have h4 : (fun u ↦ enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) =o[𝓝 0]
      (fun u ↦ u ^ 4) :=
    (isBigO_enthalpyFactor_sub_quarticApprox hi₀).trans_isLittleO (isLittleO_pow_pow (by decide))
  have hsub : (fun u : ℝ ↦ ((93 / 625 : ℝ) / (2 * i₀) ^ 2) * u ^ 4) =o[𝓝 0]
      (fun u ↦ u ^ 4) := by
    refine (h2.sub h4).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    dsimp only [Pi.sub_apply]
    rw [enthalpyQuadApprox, enthalpyQuarticApprox_eq]
    ring
  have hc0 : (93 / 625 : ℝ) / (2 * i₀) ^ 2 = 0 :=
    eq_zero_of_const_mul_pow_isLittleO hsub
  have hcpos : 0 < (93 / 625 : ℝ) / (2 * i₀) ^ 2 :=
    div_pos (by norm_num) (pow_pos (mul_pos zero_lt_two hi₀) 2)
  exact hcpos.ne' hc0

/-- Sharpness of the quartic approximation: for every $i_0 > 0$,
`enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u` is not $o(u^6)$ as $u \to 0$. -/
theorem not_isLittleO_enthalpyFactor_sub_quarticApprox_pow_six {i₀ : ℝ} (hi₀ : 0 < i₀) :
    ¬ ((fun u ↦ enthalpyFactor i₀ u - enthalpyQuarticApprox i₀ u) =o[𝓝 0]
      (fun u ↦ u ^ 6)) := by
  intro h4
  have h6 := isLittleO_enthalpyFactor_sub_sexticApprox_pow_six hi₀
  have hsub : (fun u : ℝ ↦ ((1736 / 15625 : ℝ) / (2 * i₀) ^ 3) * u ^ 6) =o[𝓝 0]
      (fun u ↦ u ^ 6) := by
    refine (h4.sub h6).congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    dsimp only [Pi.sub_apply]
    rw [enthalpySexticApprox]
    ring
  have hc0 : (1736 / 15625 : ℝ) / (2 * i₀) ^ 3 = 0 :=
    eq_zero_of_const_mul_pow_isLittleO hsub
  have hcpos : 0 < (1736 / 15625 : ℝ) / (2 * i₀) ^ 3 :=
    div_pos (by norm_num) (pow_pos (mul_pos zero_lt_two hi₀) 3)
  exact hcpos.ne' hc0

/-! ### 5. Pohlhausen quartic velocity profile and Picard integral asymptotics -/

/-- Pohlhausen boundary-layer parameter
$\lambda = (-\delta / (1 - U^2)) (\partial U / \partial \ell)$. -/
noncomputable def pohlhausenLambda (δ U dUdl : ℝ) : ℝ :=
  (-δ / (1 - U ^ 2)) * dUdl

theorem pohlhausenLambda_def (δ U dUdl : ℝ) :
    pohlhausenLambda δ U dUdl = (-δ / (1 - U ^ 2)) * dUdl :=
  rfl

@[simp]
theorem pohlhausenLambda_zero_right (δ U : ℝ) : pohlhausenLambda δ U 0 = 0 := by
  simp [pohlhausenLambda]

/-- Homogeneous-at-zero fourth-degree velocity polynomial $A z + B z^2 + C z^3 + D z^4$ in the
normalized height coordinate $z = s / \delta$. -/
noncomputable def pohlhausenQuartic (A B C D z : ℝ) : ℝ :=
  A * z + B * z ^ 2 + C * z ^ 3 + D * z ^ 4

theorem pohlhausenQuartic_def (A B C D z : ℝ) :
    pohlhausenQuartic A B C D z = A * z + B * z ^ 2 + C * z ^ 3 + D * z ^ 4 :=
  rfl

@[simp]
theorem pohlhausenQuartic_zero (A B C D : ℝ) : pohlhausenQuartic A B C D 0 = 0 := by
  simp [pohlhausenQuartic]

/-- Pohlhausen fourth-degree velocity profile with coefficients determined by free-stream velocity
$U$ and Pohlhausen parameter $\lambda$. -/
noncomputable def pohlhausenProfile (U lam z : ℝ) : ℝ :=
  pohlhausenQuartic (U * (2 + lam / 6)) (-U * (lam / 2)) (U * (lam / 2 - 2))
    (U * (1 - lam / 6)) z

theorem pohlhausenProfile_def (U lam z : ℝ) :
    pohlhausenProfile U lam z =
      pohlhausenQuartic (U * (2 + lam / 6)) (-U * (lam / 2)) (U * (lam / 2 - 2))
        (U * (1 - lam / 6)) z :=
  rfl

@[simp]
theorem pohlhausenProfile_zero (U lam : ℝ) : pohlhausenProfile U lam 0 = 0 := by
  simp [pohlhausenProfile]

private lemma hasDerivAt_pohlhausenQuartic (A B C D z : ℝ) :
    HasDerivAt (pohlhausenQuartic A B C D)
      (A + 2 * B * z + 3 * C * z ^ 2 + 4 * D * z ^ 3) z := by
  unfold pohlhausenQuartic
  have h1 : HasDerivAt (fun x : ℝ ↦ A * x) (A * 1) z := (hasDerivAt_id z).const_mul A
  have h2 : HasDerivAt (fun x : ℝ ↦ B * x ^ 2) (B * ((2 : ℕ) * z ^ (2 - 1))) z :=
    (hasDerivAt_pow 2 z).const_mul B
  have h3 : HasDerivAt (fun x : ℝ ↦ C * x ^ 3) (C * ((3 : ℕ) * z ^ (3 - 1))) z :=
    (hasDerivAt_pow 3 z).const_mul C
  have h4 : HasDerivAt (fun x : ℝ ↦ D * x ^ 4) (D * ((4 : ℕ) * z ^ (4 - 1))) z :=
    (hasDerivAt_pow 4 z).const_mul D
  convert ((h1.add h2).add h3).add h4 using 1
  push_cast
  ring

private lemma deriv_pohlhausenQuartic_eq (A B C D : ℝ) :
    deriv (pohlhausenQuartic A B C D) =
      fun z ↦ A + 2 * B * z + 3 * C * z ^ 2 + 4 * D * z ^ 3 := by
  ext z
  exact (hasDerivAt_pohlhausenQuartic A B C D z).deriv

private lemma iteratedDeriv_two_pohlhausenQuartic (A B C D z : ℝ) :
    iteratedDeriv 2 (pohlhausenQuartic A B C D) z =
      2 * B + 6 * C * z + 12 * D * z ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_pohlhausenQuartic_eq]
  have h0 : HasDerivAt (fun _ : ℝ ↦ A) 0 z := hasDerivAt_const z A
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * B * x) (2 * B * 1) z :=
    (hasDerivAt_id z).const_mul (2 * B)
  have h2 : HasDerivAt (fun x : ℝ ↦ 3 * C * x ^ 2) (3 * C * ((2 : ℕ) * z ^ (2 - 1))) z :=
    (hasDerivAt_pow 2 z).const_mul (3 * C)
  have h3 : HasDerivAt (fun x : ℝ ↦ 4 * D * x ^ 3) (4 * D * ((3 : ℕ) * z ^ (3 - 1))) z :=
    (hasDerivAt_pow 3 z).const_mul (4 * D)
  rw [(((h0.fun_add h1).fun_add h2).fun_add h3).deriv]
  push_cast
  ring

/-- Boundary-condition characterization of the Pohlhausen quartic coefficients $A, B, C, D$:
evaluating $P(1) = U$, $P'(1) = 0$, $P''(1) = 0$, and $P''(0) = -U \lambda$ uniquely determines
the four coefficients of `pohlhausenProfile U lam`. -/
theorem pohlhausenQuartic_boundary_iff {A B C D U lam : ℝ} :
    (pohlhausenQuartic A B C D 1 = U ∧
      deriv (pohlhausenQuartic A B C D) 1 = 0 ∧
      iteratedDeriv 2 (pohlhausenQuartic A B C D) 1 = 0 ∧
      iteratedDeriv 2 (pohlhausenQuartic A B C D) 0 = -U * lam) ↔
    (A = U * (2 + lam / 6) ∧
      B = -U * (lam / 2) ∧
      C = U * (lam / 2 - 2) ∧
      D = U * (1 - lam / 6)) := by
  rw [deriv_pohlhausenQuartic_eq, iteratedDeriv_two_pohlhausenQuartic,
    iteratedDeriv_two_pohlhausenQuartic]
  simp only [pohlhausenQuartic, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring, by ring⟩

/-- Constant-free-stream specialization ($\lambda = 0$) of the Pohlhausen velocity profile:
$2 U z - 2 U z^3 + U z^4$. -/
theorem pohlhausenProfile_zero_lam (U z : ℝ) :
    pohlhausenProfile U 0 z = 2 * U * z - 2 * U * z ^ 3 + U * z ^ 4 := by
  unfold pohlhausenProfile pohlhausenQuartic
  ring

private noncomputable def picardHighDegreeFactor (i₀ U τ : ℝ) : ℝ :=
  (6 / 25) * (1 / (2 * i₀)) * U ^ 2 * (-8 + 4 * τ + 4 * τ ^ 2 - 4 * τ ^ 3 + τ ^ 4) +
    (93 / 625) * (1 / (2 * i₀) ^ 2) * (2 * U - 2 * U * τ ^ 2 + U * τ ^ 3) ^ 4

private lemma enthalpyQuarticApprox_pohlhausen_split (i₀ U τ : ℝ) :
    enthalpyQuarticApprox i₀ (pohlhausenProfile U 0 τ) =
      (1 + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2) * τ ^ 2) +
        τ ^ 4 * picardHighDegreeFactor i₀ U τ := by
  rw [enthalpyQuarticApprox_eq, pohlhausenProfile_zero_lam, picardHighDegreeFactor]
  ring

private lemma integral_picard_leading (i₀ U z : ℝ) :
    (∫ τ in (0 : ℝ)..z, (1 + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2) * τ ^ 2)) =
      z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 3 := by
  let K : ℝ := (6 / 25) * (1 / (2 * i₀))
  let F : ℝ → ℝ := fun τ ↦ τ + K * (4 * U ^ 2 / 3) * τ ^ 3
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt F (1 + K * (4 * U ^ 2) * τ ^ 2) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 τ := hasDerivAt_id τ
    have h2 : HasDerivAt (fun x : ℝ ↦ K * (4 * U ^ 2 / 3) * x ^ 3)
        (K * (4 * U ^ 2 / 3) * ((3 : ℕ) * τ ^ (3 - 1))) τ :=
      (hasDerivAt_pow 3 τ).const_mul (K * (4 * U ^ 2 / 3))
    convert h1.add h2 using 1
    push_cast
    ring
  have hint :
      IntervalIntegrable (fun τ : ℝ ↦ 1 + K * (4 * U ^ 2) * τ ^ 2) MeasureTheory.volume 0 z :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [F, K] using hftc

/-- Substituting the constant-free-stream Pohlhausen profile $u_0(\tau) = 2 U \tau - 2 U \tau^3 +
U \tau^4$ into the quartic enthalpy approximation and integrating over $[0, z]$ yields
$\delta c \left(z + \frac{6}{25} \frac{1}{2 i_0} \frac{4 U^2}{3} z^3\right)$ up to a $O(z^5)$
remainder as $z \to 0$. -/
theorem isBigO_pohlhausen_picard_integral (i₀ δ c U : ℝ) :
    (fun z ↦
      δ * c * (∫ τ in (0 : ℝ)..z, enthalpyQuarticApprox i₀ (pohlhausenProfile U 0 τ)) -
        δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 3))
      =O[𝓝 0] (fun z ↦ z ^ 5) := by
  have hcontH : Continuous (picardHighDegreeFactor i₀ U) := by
    unfold picardHighDegreeFactor
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcontH.continuousOn
  rw [isBigO_iff]
  refine ⟨‖δ * c‖ * M, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with z hz
  have hz_abs : |z| ≤ 1 := by simpa [Real.dist_eq] using hz
  have hint1 : IntervalIntegrable
      (fun τ : ℝ ↦ 1 + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2) * τ ^ 2)
      MeasureTheory.volume 0 z :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 z
  have hint2 : IntervalIntegrable
      (fun τ : ℝ ↦ τ ^ 4 * picardHighDegreeFactor i₀ U τ)
      MeasureTheory.volume 0 z :=
    ((continuous_pow 4).mul hcontH).intervalIntegrable 0 z
  have hsplit_int :
      (∫ τ in (0 : ℝ)..z, enthalpyQuarticApprox i₀ (pohlhausenProfile U 0 τ)) -
        (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 3) =
      ∫ τ in (0 : ℝ)..z, τ ^ 4 * picardHighDegreeFactor i₀ U τ := by
    simp_rw [enthalpyQuarticApprox_pohlhausen_split]
    rw [intervalIntegral.integral_add hint1 hint2, integral_picard_leading]
    ring
  have hbound_rem :
      ‖∫ τ in (0 : ℝ)..z, τ ^ 4 * picardHighDegreeFactor i₀ U τ‖ ≤ M * ‖z ^ 5‖ := by
    have hle : ‖∫ τ in (0 : ℝ)..z, τ ^ 4 * picardHighDegreeFactor i₀ U τ‖ ≤
        |z| ^ 4 * M * |z - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        have hτ_abs : |τ| ≤ |z| := by
          rcases Set.mem_uIoc.mp hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · rw [abs_of_pos h0, abs_of_pos (h0.trans_le h1)]
            exact h1
          · rw [abs_of_nonpos h1, abs_of_neg (h0.trans_le h1)]
            linarith
        have hτ_Icc : τ ∈ Set.Icc (-1 : ℝ) 1 :=
          abs_le.mp (hτ_abs.trans hz_abs)
        have hHM : |picardHighDegreeFactor i₀ U τ| ≤ M := by
          simpa only [Real.norm_eq_abs] using hM τ hτ_Icc
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg τ) hτ_abs 4) hHM
          (abs_nonneg _) (pow_nonneg (abs_nonneg z) 4)
    calc
      ‖∫ τ in (0 : ℝ)..z, τ ^ 4 * picardHighDegreeFactor i₀ U τ‖
        ≤ |z| ^ 4 * M * |z - 0| := hle
      _ = M * |z| ^ 5 := by rw [sub_zero]; ring
      _ = M * ‖z ^ 5‖ := by rw [Real.norm_eq_abs, abs_pow]
  calc
    ‖δ * c * (∫ τ in (0 : ℝ)..z, enthalpyQuarticApprox i₀ (pohlhausenProfile U 0 τ)) -
        δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 3)‖
      = ‖δ * c * ((∫ τ in (0 : ℝ)..z, enthalpyQuarticApprox i₀ (pohlhausenProfile U 0 τ)) -
          (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 3))‖ := by
          rw [mul_sub]
    _ = ‖δ * c‖ * ‖∫ τ in (0 : ℝ)..z, τ ^ 4 * picardHighDegreeFactor i₀ U τ‖ := by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, hsplit_int]
    _ ≤ ‖δ * c‖ * (M * ‖z ^ 5‖) :=
          mul_le_mul_of_nonneg_left hbound_rem (norm_nonneg _)
    _ = ‖δ * c‖ * M * ‖z ^ 5‖ := by ring

/-- Little-$o$ corollary of `isBigO_pohlhausen_picard_integral`: the Picard integral remainder is
$o(z^4)$ as $z \to 0$. -/
theorem isLittleO_pohlhausen_picard_integral (i₀ δ c U : ℝ) :
    (fun z ↦
      δ * c * (∫ τ in (0 : ℝ)..z, enthalpyQuarticApprox i₀ (pohlhausenProfile U 0 τ)) -
        δ * c * (z + (6 / 25) * (1 / (2 * i₀)) * (4 * U ^ 2 / 3) * z ^ 3))
      =o[𝓝 0] (fun z ↦ z ^ 4) :=
  (isBigO_pohlhausen_picard_integral i₀ δ c U).trans_isLittleO (isLittleO_pow_pow (by decide))

end Papers.arxiv_2201_00282
end
