module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Kong, Steven Kisseleff, Symeon
   Chatzinotas, Björn Ottersten, Melike Erol-Kantarci, "On the Impacts of Phase Shifting Design
   and Eavesdropping Uncertainty on Secrecy Metrics of RIS-aided Systems", arXiv:2202.05979
   (v1), https://arxiv.org/abs/2202.05979. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05979.SystemModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Discrete Phase-Shifting SNR Distributions

This module formalizes the exponential fading power law and Bob's and Eve's SNR probability
density functions (PDFs) and cumulative distribution functions (CDFs) under random discrete phase
shifting from Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike
Erol-Kantarci, *"On the Impacts of Phase Shifting Design and Eavesdropping Uncertainty on Secrecy
Metrics of RIS-aided Systems"*, `arXiv:2202.05979v1`. All results in this module are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_05979.expScalePDF`, `Papers.arxiv_2202_05979.expScaleCDF`: Exponential
  fading power density $f_X(x) = \frac{1}{L} e^{-x/L}$ and CDF $F_X(x) = 1 - e^{-x/L}$.
* `Papers.arxiv_2202_05979.pdfBobDiscrete`, `Papers.arxiv_2202_05979.cdfBobDiscrete`: Bob's
  discrete-phase SNR PDF $f_B^D(\gamma)$ and CDF $F_B^D(\gamma)$, together with derivative,
  monotonicity, bounds, integrability, and normalization theorems.
* `Papers.arxiv_2202_05979.pdfEveDiscrete`, `Papers.arxiv_2202_05979.cdfEveDiscrete`: Eve's
  discrete-phase SNR PDF $f_E^D(\gamma)$ and CDF $F_E^D(\gamma)$ in terms of
  `TauCeti.lowerIncompleteGamma`, together with marginal integral derivations
  `prop_pdfEveDiscrete_eq_integral`, `prop_cdfEveDiscrete_eq_integral`, derivative relation
  `hasDerivAt_cdfEveDiscrete`, integrability `integrableOn_pdfEveDiscrete`, normalization
  `integral_Ioi_pdfEveDiscrete`, CDF-as-integral `cdfEveDiscrete_eq_integral_Ioo`, boundary limits
  `tendsto_cdfEveDiscrete_nhdsGT_zero` and `tendsto_cdfEveDiscrete_atTop`, and range bounds
  `cdfEveDiscrete_nonneg` and `cdfEveDiscrete_le_one`.

## Source correspondence

* Section II.C, Eqs. (7)–(8):
  `pdfBobDiscrete`, `cdfBobDiscrete`, `hasDerivAt_cdfBobDiscrete`,
  `intervalIntegral_pdfBobDiscrete`, `integral_Ioi_pdfBobDiscrete`.
* Section II.C, Proposition 2, Eqs. (9)–(10) and Appendix A, Eqs. (19)–(20): `pdfEveDiscrete`,
  `cdfEveDiscrete`,
  `prop_pdfEveDiscrete_eq_integral`, `prop_cdfEveDiscrete_eq_integral`,
  `hasDerivAt_cdfEveDiscrete`, `integral_Ioi_pdfEveDiscrete`, `cdfEveDiscrete_eq_integral_Ioo`.

## Formalization notes

* None in the equations formalized in this module (note that in Appendix C the source paper writes
  $\frac{L R_i^\delta}{\bar{\gamma}_E} x$ inside $\gamma(1 + 2/\delta, \cdot)$ when substituting
  Eq. (9) , whereas Eq. (9) itself correctly has
  $\frac{R_i^\delta}{L \bar{\gamma}_E} \gamma$ as proved in `prop_pdfEveDiscrete_eq_integral`).
-/

public section

noncomputable section

open Filter MeasureTheory Set

open scoped Interval Real Topology

namespace Papers.arxiv_2202_05979

/-! ### Exponential fading power law and Bob's discrete-phase SNR distributions -/

/-- Exponential probability density function $f_X(x) = \frac{1}{L} \exp(-x / L)$ of the squared
composite fading magnitude $X = |\epsilon_L|^2 \sim \mathrm{Exp}(1/L)$ under random discrete phase
shifting in the large-$L$ central limit regime. -/
def expScalePDF (L : ℝ) (x : ℝ) : ℝ :=
  (1 / L) * Real.exp (-(x / L))

theorem expScalePDF_def (L : ℝ) (x : ℝ) :
    expScalePDF L x = (1 / L) * Real.exp (-(x / L)) := by rfl

/-- Exponential cumulative distribution function $F_X(x) = 1 - \exp(-x / L)$ of the squared
composite fading magnitude $X = |\epsilon_L|^2$. -/
def expScaleCDF (L : ℝ) (x : ℝ) : ℝ :=
  1 - Real.exp (-(x / L))

theorem expScaleCDF_def (L : ℝ) (x : ℝ) :
    expScaleCDF L x = 1 - Real.exp (-(x / L)) := by rfl

/-- Bob's SNR probability density function
$f_B^D(\gamma) = \frac{1}{L\bar{\gamma}_B} \exp\left(-\frac{\gamma}{L\bar{\gamma}_B}\right)$
under random discrete phase shifting. -/
def pdfBobDiscrete (L γBarB γ : ℝ) : ℝ :=
  (1 / (L * γBarB)) * Real.exp (-(γ / (L * γBarB)))

theorem pdfBobDiscrete_def (L γBarB γ : ℝ) :
    pdfBobDiscrete L γBarB γ = (1 / (L * γBarB)) * Real.exp (-(γ / (L * γBarB))) := by rfl

/-- Bob's SNR cumulative distribution function
$F_B^D(\gamma) = 1 - \exp\left(-\frac{\gamma}{L\bar{\gamma}_B}\right)$
under random discrete phase shifting. -/
def cdfBobDiscrete (L γBarB γ : ℝ) : ℝ :=
  1 - Real.exp (-(γ / (L * γBarB)))

theorem cdfBobDiscrete_def (L γBarB γ : ℝ) :
    cdfBobDiscrete L γBarB γ = 1 - Real.exp (-(γ / (L * γBarB))) := by rfl

/-- Bob's discrete-phase SNR PDF $f_B^D(\gamma)$ is nonnegative everywhere when $L > 0$ and
$\bar{\gamma}_B > 0$. -/
theorem pdfBobDiscrete_nonneg {L γBarB : ℝ} (γ : ℝ) (hL : 0 < L) (hB : 0 < γBarB) :
    0 ≤ pdfBobDiscrete L γBarB γ := by
  rw [pdfBobDiscrete]
  positivity

/-- Bob's discrete-phase SNR CDF $F_B^D(\gamma)$ is nonnegative for $\gamma \ge 0$ when $L > 0$
and $\bar{\gamma}_B > 0$. -/
theorem cdfBobDiscrete_nonneg {L γBarB γ : ℝ} (hL : 0 < L) (hB : 0 < γBarB) (hγ : 0 ≤ γ) :
    0 ≤ cdfBobDiscrete L γBarB γ := by
  rw [cdfBobDiscrete, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hγ (mul_pos hL hB).le))

/-- Bob's discrete-phase SNR CDF $F_B^D(\gamma)$ is at most $1$ everywhere. -/
theorem cdfBobDiscrete_le_one (L γBarB γ : ℝ) : cdfBobDiscrete L γBarB γ ≤ 1 := by
  rw [cdfBobDiscrete]
  linarith [Real.exp_pos (-(γ / (L * γBarB)))]

/-- Bob's discrete-phase SNR CDF $F_B^D$ is monotone nondecreasing on $\mathbb{R}$ when
$L > 0$ and $\bar{\gamma}_B > 0$. -/
theorem monotone_cdfBobDiscrete {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    Monotone (cdfBobDiscrete L γBarB) := by
  intro x y hxy
  have hLB : 0 ≤ L * γBarB := (mul_pos hL hB).le
  unfold cdfBobDiscrete
  gcongr

/-- The derivative of Bob's discrete-phase SNR CDF $F_B^D(\gamma)$ is the PDF $f_B^D(\gamma)$. -/
theorem hasDerivAt_cdfBobDiscrete {L γBarB : ℝ} (γ : ℝ) (hL : 0 < L) (hB : 0 < γBarB) :
    HasDerivAt (cdfBobDiscrete L γBarB) (pdfBobDiscrete L γBarB γ) γ := by
  have hLB : 0 < L * γBarB := mul_pos hL hB
  unfold cdfBobDiscrete pdfBobDiscrete
  have hlin : HasDerivAt (fun x : ℝ ↦ -(x / (L * γBarB))) (-(1 / (L * γBarB))) γ :=
    HasDerivAt.neg (f := fun x : ℝ ↦ x / (L * γBarB)) ((hasDerivAt_id γ).div_const (L * γBarB))
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x / (L * γBarB))))
      (Real.exp (-(γ / (L * γBarB))) * -(1 / (L * γBarB))) γ :=
    (Real.hasDerivAt_exp _).comp γ hlin
  convert (hasDerivAt_const γ (1 : ℝ)).sub hexp using 1
  have hLB_ne : L * γBarB ≠ 0 := hLB.ne'
  field_simp
  ring

/-- Integrating Bob's discrete-phase SNR PDF $f_B^D(t)$ over $[0, \gamma]$ recovers the CDF
$F_B^D(\gamma)$. -/
theorem intervalIntegral_pdfBobDiscrete {L γBarB : ℝ} (γ : ℝ) (hL : 0 < L) (hB : 0 < γBarB) :
    (∫ t in (0 : ℝ)..γ, pdfBobDiscrete L γBarB t) = cdfBobDiscrete L γBarB γ := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) γ,
      HasDerivAt (cdfBobDiscrete L γBarB) (pdfBobDiscrete L γBarB t) t :=
    fun t _ ↦ hasDerivAt_cdfBobDiscrete t hL hB
  have hint : IntervalIntegrable (pdfBobDiscrete L γBarB) volume 0 γ := by
    unfold pdfBobDiscrete
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.div_const _).neg)).intervalIntegrable 0 γ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [cdfBobDiscrete]

/-- Bob's discrete-phase SNR PDF $f_B^D(\gamma)$ is integrable on $(0, \infty)$ for $L > 0$ and
$\bar{\gamma}_B > 0$. -/
theorem integrableOn_pdfBobDiscrete {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    IntegrableOn (pdfBobDiscrete L γBarB) (Ioi (0 : ℝ)) := by
  have hLB : 0 < L * γBarB := mul_pos hL hB
  have hcont : ContinuousWithinAt (cdfBobDiscrete L γBarB) (Ici 0) 0 := by
    unfold cdfBobDiscrete
    exact (continuous_const.sub
      (Real.continuous_exp.comp (continuous_id.div_const _).neg)).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (cdfBobDiscrete L γBarB) (pdfBobDiscrete L γBarB x) x :=
    fun x _ ↦ hasDerivAt_cdfBobDiscrete x hL hB
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ pdfBobDiscrete L γBarB x :=
    fun x _ ↦ pdfBobDiscrete_nonneg x hL hB
  have hlim : Tendsto (cdfBobDiscrete L γBarB) atTop (𝓝 (1 : ℝ)) := by
    unfold cdfBobDiscrete
    simpa only [sub_zero, Function.comp_apply, id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hLB)))
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim

/-- Bob's discrete-phase SNR PDF $f_B^D(\gamma)$ integrates to $1$ over $(0, \infty)$ for
$L > 0$ and $\bar{\gamma}_B > 0$. -/
theorem integral_Ioi_pdfBobDiscrete {L γBarB : ℝ} (hL : 0 < L) (hB : 0 < γBarB) :
    (∫ γ in Ioi (0 : ℝ), pdfBobDiscrete L γBarB γ) = 1 := by
  have hLB : 0 < L * γBarB := mul_pos hL hB
  have hcont : ContinuousWithinAt (cdfBobDiscrete L γBarB) (Ici 0) 0 := by
    unfold cdfBobDiscrete
    exact (continuous_const.sub
      (Real.continuous_exp.comp (continuous_id.div_const _).neg)).continuousWithinAt
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (cdfBobDiscrete L γBarB) (pdfBobDiscrete L γBarB x) x :=
    fun x _ ↦ hasDerivAt_cdfBobDiscrete x hL hB
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ pdfBobDiscrete L γBarB x :=
    fun x _ ↦ pdfBobDiscrete_nonneg x hL hB
  have hlim : Tendsto (cdfBobDiscrete L γBarB) atTop (𝓝 (1 : ℝ)) := by
    unfold cdfBobDiscrete
    simpa only [sub_zero, Function.comp_apply, id_eq] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hLB)))
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim
  simpa [cdfBobDiscrete] using h

/-! ### Eve's discrete-phase SNR distributions -/

/-- Eve's SNR probability density function $f_E^D(\gamma)$ under random discrete phase shifting:
$$f_E^D(\gamma) = \frac{2}{\delta L \bar{\gamma}_E (R_2^2 - R_1^2)}
  \left(\frac{L\bar{\gamma}_E}{\gamma}\right)^{1 + 2/\delta}
  \left[\gamma\left(1 + \frac{2}{\delta}, \frac{R_2^\delta}{L\bar{\gamma}_E}\gamma\right) -
    \gamma\left(1 + \frac{2}{\delta}, \frac{R_1^\delta}{L\bar{\gamma}_E}\gamma\right)\right].$$ -/
def pdfEveDiscrete (δ L γBarE R₁ R₂ γ : ℝ) : ℝ :=
  (2 / (δ * L * γBarE * (R₂ ^ 2 - R₁ ^ 2))) * (L * γBarE / γ) ^ (1 + 2 / δ) *
    (TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * γ) -
      TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * γ))

theorem pdfEveDiscrete_def (δ L γBarE R₁ R₂ γ : ℝ) :
    pdfEveDiscrete δ L γBarE R₁ R₂ γ =
      (2 / (δ * L * γBarE * (R₂ ^ 2 - R₁ ^ 2))) * (L * γBarE / γ) ^ (1 + 2 / δ) *
        (TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * γ) -
          TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * γ)) := by
  rfl

/-- Eve's SNR cumulative distribution function $F_E^D(\gamma)$ under random discrete phase
shifting:
$$F_E^D(\gamma) = 1 - \frac{2}{\delta (R_2^2 - R_1^2)}
  \left(\frac{L\bar{\gamma}_E}{\gamma}\right)^{2/\delta}
  \left[\gamma\left(\frac{2}{\delta}, \frac{R_2^\delta \gamma}{L\bar{\gamma}_E}\right) -
    \gamma\left(\frac{2}{\delta}, \frac{R_1^\delta \gamma}{L\bar{\gamma}_E}\right)\right].$$ -/
def cdfEveDiscrete (δ L γBarE R₁ R₂ γ : ℝ) : ℝ :=
  1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (L * γBarE / γ) ^ (2 / δ) *
    (TauCeti.lowerIncompleteGamma (2 / δ) (R₂ ^ δ * γ / (L * γBarE)) -
      TauCeti.lowerIncompleteGamma (2 / δ) (R₁ ^ δ * γ / (L * γBarE)))

theorem cdfEveDiscrete_def (δ L γBarE R₁ R₂ γ : ℝ) :
    cdfEveDiscrete δ L γBarE R₁ R₂ γ =
      1 - (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (L * γBarE / γ) ^ (2 / δ) *
        (TauCeti.lowerIncompleteGamma (2 / δ) (R₂ ^ δ * γ / (L * γBarE)) -
          TauCeti.lowerIncompleteGamma (2 / δ) (R₁ ^ δ * γ / (L * γBarE))) := by
  rfl

/-! ### Euler incomplete Gamma integral identities and marginal derivations -/

/-- Scaled lower incomplete Gamma integral on $[0, u]$: for $\nu > 0$, $\mu > 0$, and $u \ge 0$,
$$\int_0^u y^{\nu - 1} e^{-\mu y} \, dy = \mu^{-\nu} \gamma(\nu, \mu u).$$ -/
theorem intervalIntegral_rpow_mul_exp_neg {ν μ u : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (hu : 0 ≤ u) :
    (∫ y in (0 : ℝ)..u, y ^ (ν - 1) * Real.exp (-(μ * y))) =
      μ ^ (-ν) * TauCeti.lowerIncompleteGamma ν (μ * u) := by
  rw [← abs_of_pos hν, abs_of_pos hν,
    TauCeti.lowerIncompleteGamma_eq_integral (mul_nonneg hμ.le hu)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ t ^ (ν - 1) * Real.exp (-t)) (a := 0) (b := u) hμ.ne'
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hcongr : (∫ y in (0 : ℝ)..u, (μ * y) ^ (ν - 1) * Real.exp (-(μ * y))) =
      μ ^ (ν - 1) * ∫ y in (0 : ℝ)..u, y ^ (ν - 1) * Real.exp (-(μ * y)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hu] at hy
    rw [Real.mul_rpow hμ.le hy.1, mul_assoc]
  rw [hcongr] at hcomp
  have hpow_ne : μ ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hμ (ν - 1)).ne'
  have hpow_inv : (μ ^ (ν - 1))⁻¹ * μ⁻¹ = μ ^ (-ν) := by
    rw [← Real.rpow_neg hμ.le, ← Real.rpow_neg_one, ← Real.rpow_add hμ]
    congr 1
    ring
  calc
    (∫ y in (0 : ℝ)..u, y ^ (ν - 1) * Real.exp (-(μ * y)))
      = (μ ^ (ν - 1))⁻¹ * (μ ^ (ν - 1) *
          ∫ y in (0 : ℝ)..u, y ^ (ν - 1) * Real.exp (-(μ * y))) := by
        rw [inv_mul_cancel_left₀ hpow_ne]
    _ = (μ ^ (ν - 1))⁻¹ * (μ⁻¹ * ∫ t in (0 : ℝ)..μ * u, t ^ (ν - 1) * Real.exp (-t)) := by
        rw [hcomp]
    _ = μ ^ (-ν) * ∫ t in (0 : ℝ)..μ * u, t ^ (ν - 1) * Real.exp (-t) := by
        rw [← mul_assoc, hpow_inv]

/-- Interval integrability of the scaled Euler integrand $y^{\nu - 1} e^{-\mu y}$ for $\nu > 0$. -/
theorem intervalIntegrable_rpow_mul_exp_neg_mul {ν : ℝ} (hν : 0 < ν) (μ a b : ℝ) :
    IntervalIntegrable (fun y : ℝ ↦ y ^ (ν - 1) * Real.exp (-(μ * y))) volume a b :=
  (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < ν - 1)).mul_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn

/-- Scaled lower incomplete Gamma integral on $[u_1, u_2]$: for $\nu > 0$, $\mu > 0$, and
$0 \le u_1 \le u_2$,
$$\int_{u_1}^{u_2} y^{\nu - 1} e^{-\mu y} \, dy =
  \mu^{-\nu} \left(\gamma(\nu, \mu u_2) - \gamma(\nu, \mu u_1)\right).$$ -/
theorem setIntegral_Icc_rpow_mul_exp_neg {ν μ u₁ u₂ : ℝ} (hν : 0 < ν) (hμ : 0 < μ)
    (hu₁ : 0 ≤ u₁) (hu : u₁ ≤ u₂) :
    (∫ y in Icc u₁ u₂, y ^ (ν - 1) * Real.exp (-(μ * y))) =
      μ ^ (-ν) *
        (TauCeti.lowerIncompleteGamma ν (μ * u₂) - TauCeti.lowerIncompleteGamma ν (μ * u₁)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_rpow_mul_exp_neg_mul hν μ 0 u₁)
    (intervalIntegrable_rpow_mul_exp_neg_mul hν μ u₁ u₂)
  have hsub : (∫ y in u₁..u₂, y ^ (ν - 1) * Real.exp (-(μ * y))) =
      (∫ y in (0 : ℝ)..u₂, y ^ (ν - 1) * Real.exp (-(μ * y))) -
        (∫ y in (0 : ℝ)..u₁, y ^ (ν - 1) * Real.exp (-(μ * y))) :=
    eq_sub_of_add_eq' hadj
  rw [hsub, intervalIntegral_rpow_mul_exp_neg hν hμ (hu₁.trans hu),
    intervalIntegral_rpow_mul_exp_neg hν hμ hu₁, ← mul_sub]

/-- Derivation of Eve's discrete-phase SNR PDF $f_E^D(\gamma)$ via the distance-power marginal
integral
$$\frac{1}{\bar{\gamma}_E} \int_{R_1^\delta}^{R_2^\delta}
  y f_X\left(\frac{\gamma y}{\bar{\gamma}_E}\right) f_Y(y) \, dy = f_E^D(\gamma).$$ -/
theorem prop_pdfEveDiscrete_eq_integral {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    (1 / γBarE) *
        (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y * expScalePDF L (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) =
      pdfEveDiscrete δ L γBarE R₁ R₂ γ := by
  have hν : 0 < 1 + 2 / δ := by positivity
  have hμ : 0 < γ / (L * γBarE) := by positivity
  have hu₁ : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁.le δ
  have hu : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁.le hR.le hδ.le
  have hcongr :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          y * expScalePDF L (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) =
        (2 / (δ * L * (R₂ ^ 2 - R₁ ^ 2))) *
          ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
            y ^ ((1 + 2 / δ) - 1) * Real.exp (-((γ / (L * γBarE)) * y)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    rw [expScalePDF_def, distPowerDensity_def]
    have hy_pow : y * y ^ (2 / δ - 1) = y ^ ((1 + 2 / δ) - 1) := by
      calc
        y * y ^ (2 / δ - 1) = y ^ (1 : ℝ) * y ^ (2 / δ - 1) := by rw [Real.rpow_one]
        _ = y ^ (1 + (2 / δ - 1)) := (Real.rpow_add hy_pos 1 (2 / δ - 1)).symm
        _ = y ^ ((1 + 2 / δ) - 1) := by ring_nf
    have hexp_arg : -(γ * y / γBarE / L) = -((γ / (L * γBarE)) * y) := by
      rw [div_div]
      ring
    rw [hexp_arg]
    calc
      y * (1 / L * Real.exp (-((γ / (L * γBarE)) * y))) *
          (2 * y ^ (2 / δ - 1) / (δ * (R₂ ^ 2 - R₁ ^ 2)))
        = 2 / (δ * L * (R₂ ^ 2 - R₁ ^ 2)) *
            ((y * y ^ (2 / δ - 1)) * Real.exp (-((γ / (L * γBarE)) * y))) := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = 2 / (δ * L * (R₂ ^ 2 - R₁ ^ 2)) *
            (y ^ (1 + 2 / δ - 1) * Real.exp (-((γ / (L * γBarE)) * y))) := by
          rw [hy_pow]
  rw [hcongr, setIntegral_Icc_rpow_mul_exp_neg hν hμ hu₁ hu]
  have hpow : (γ / (L * γBarE)) ^ (-(1 + 2 / δ)) = (L * γBarE / γ) ^ (1 + 2 / δ) := by
    rw [Real.rpow_neg hμ.le, ← Real.inv_rpow hμ.le, inv_div]
  have harg₁ : γ / (L * γBarE) * R₁ ^ δ = R₁ ^ δ / (L * γBarE) * γ := by ring
  have harg₂ : γ / (L * γBarE) * R₂ ^ δ = R₂ ^ δ / (L * γBarE) * γ := by ring
  rw [hpow, harg₁, harg₂, pdfEveDiscrete_def]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Derivation of Eve's discrete-phase SNR CDF $F_E^D(\gamma)$ via the distance-power marginal
integral
$$\int_{R_1^\delta}^{R_2^\delta} F_X\left(\frac{y\gamma}{\bar{\gamma}_E}\right) f_Y(y) \, dy =
  F_E^D(\gamma).$$ -/
theorem prop_cdfEveDiscrete_eq_integral {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
        expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y) =
      cdfEveDiscrete δ L γBarE R₁ R₂ γ := by
  have hν : 0 < 2 / δ := by positivity
  have hμ : 0 < γ / (L * γBarE) := by positivity
  have hu₁ : 0 ≤ R₁ ^ δ := Real.rpow_nonneg hR₁.le δ
  have hu : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁.le hR.le hδ.le
  have hint₁ : IntegrableOn (distPowerDensity δ R₁ R₂) (Icc (R₁ ^ δ) (R₂ ^ δ)) :=
    integrableOn_distPowerDensity hR₁
  have hint₂ : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-(y * γ / γBarE / L)) * distPowerDensity δ R₁ R₂ y)
      (Icc (R₁ ^ δ) (R₂ ^ δ)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (Real.continuous_exp.comp
      (((continuous_id.mul continuous_const).div_const _).div_const _).neg).continuousOn.mul
      (continuousOn_distPowerDensity hR₁)
  have hsub :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y) =
        (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), distPowerDensity δ R₁ R₂ y) -
          (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
            Real.exp (-(y * γ / γBarE / L)) * distPowerDensity δ R₁ R₂ y) := by
    rw [← MeasureTheory.integral_sub hint₁ hint₂]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [expScaleCDF_def]
    ring
  rw [hsub, integral_distPowerDensity hδ hR₁ hR]
  have hcongr :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          Real.exp (-(y * γ / γBarE / L)) * distPowerDensity δ R₁ R₂ y) =
        (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) *
          ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
            y ^ (2 / δ - 1) * Real.exp (-((γ / (L * γBarE)) * y)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [distPowerDensity_def]
    have hexp_arg : -(y * γ / γBarE / L) = -((γ / (L * γBarE)) * y) := by
      rw [div_div]
      ring
    rw [hexp_arg]
    ring
  rw [hcongr, setIntegral_Icc_rpow_mul_exp_neg hν hμ hu₁ hu]
  have hpow : (γ / (L * γBarE)) ^ (-(2 / δ)) = (L * γBarE / γ) ^ (2 / δ) := by
    rw [Real.rpow_neg hμ.le, ← Real.inv_rpow hμ.le, inv_div]
  have harg₁ : γ / (L * γBarE) * R₁ ^ δ = R₁ ^ δ * γ / (L * γBarE) := by ring
  have harg₂ : γ / (L * γBarE) * R₂ ^ δ = R₂ ^ δ * γ / (L * γBarE) := by ring
  rw [hpow, harg₁, harg₂, cdfEveDiscrete_def]
  ring

/-- Helper derivative identity for the incomplete Gamma scaling term:
$\frac{d}{d\gamma}\left[\gamma^{-s} \gamma(s, a\gamma)\right] =
  -\gamma^{-(s+1)} \gamma(s + 1, a\gamma)$ for $s > 0$, $a > 0$, and $\gamma > 0$. -/
private lemma hasDerivAt_rpow_neg_mul_lowerIncompleteGamma {s a γ : ℝ} (hs : 0 < s) (ha : 0 < a)
    (hγ : 0 < γ) :
    HasDerivAt (fun x : ℝ ↦ x ^ (-s) * TauCeti.lowerIncompleteGamma s (a * x))
      (-(γ ^ (-(s + 1)) * TauCeti.lowerIncompleteGamma (s + 1) (a * γ))) γ := by
  have haγ : 0 < a * γ := mul_pos ha hγ
  have hd₁ : HasDerivAt (fun x : ℝ ↦ x ^ (-s)) ((-s) * γ ^ (-s - 1)) γ :=
    Real.hasDerivAt_rpow_const (Or.inl hγ.ne')
  have hd₂ : HasDerivAt (fun x : ℝ ↦ TauCeti.lowerIncompleteGamma s (a * x))
      (((a * γ) ^ (s - 1) * Real.exp (-(a * γ))) * a) γ :=
    (TauCeti.hasDerivAt_lowerIncompleteGamma hs haγ).comp γ
      (by simpa using (hasDerivAt_id γ).const_mul a)
  convert hd₁.mul hd₂ using 1
  rw [TauCeti.lowerIncompleteGamma_add_one hs haγ.le]
  have hpow : γ ^ (-s) * (((a * γ) ^ (s - 1) * Real.exp (-(a * γ))) * a) =
      γ ^ (-(s + 1)) * ((a * γ) ^ s * Real.exp (-(a * γ))) := by
    have ha_pow : (a * γ) ^ (s - 1) * a = (a * γ) ^ s * γ⁻¹ := by
      rw [Real.mul_rpow ha.le hγ.le, Real.mul_rpow ha.le hγ.le]
      have ha1 : a ^ (s - 1) * a = a ^ s := by
        calc
          a ^ (s - 1) * a = a ^ (s - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = a ^ (s - 1 + 1) := (Real.rpow_add ha (s - 1) 1).symm
          _ = a ^ s := by ring_nf
      have hγ1 : γ ^ (s - 1) = γ ^ s * γ⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hγ, Real.rpow_neg_one]
      calc
        a ^ (s - 1) * γ ^ (s - 1) * a = (a ^ (s - 1) * a) * γ ^ (s - 1) := by ring
        _ = a ^ s * (γ ^ s * γ⁻¹) := by rw [ha1, hγ1]
        _ = a ^ s * γ ^ s * γ⁻¹ := by ring
    have hγ_pow : γ ^ (-s) * γ⁻¹ = γ ^ (-(s + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hγ]
      congr 1
      ring
    calc
      γ ^ (-s) * (((a * γ) ^ (s - 1) * Real.exp (-(a * γ))) * a)
        = γ ^ (-s) * (((a * γ) ^ (s - 1) * a) * Real.exp (-(a * γ))) := by ring
      _ = γ ^ (-s) * (((a * γ) ^ s * γ⁻¹) * Real.exp (-(a * γ))) := by rw [ha_pow]
      _ = (γ ^ (-s) * γ⁻¹) * ((a * γ) ^ s * Real.exp (-(a * γ))) := by ring
      _ = γ ^ (-(s + 1)) * ((a * γ) ^ s * Real.exp (-(a * γ))) := by rw [hγ_pow]
  have hsub_eq : (-s - 1 : ℝ) = -(s + 1) := by ring
  rw [hpow, hsub_eq]
  ring

/-- The derivative of Eve's discrete-phase SNR CDF $F_E^D(\gamma)$ at any $\gamma > 0$ equals Eve's
discrete-phase SNR PDF $f_E^D(\gamma)$. -/
theorem hasDerivAt_cdfEveDiscrete {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    HasDerivAt (cdfEveDiscrete δ L γBarE R₁ R₂) (pdfEveDiscrete δ L γBarE R₁ R₂ γ) γ := by
  have hR₂ : 0 < R₂ := hR₁.trans hR
  have hB : 0 < L * γBarE := mul_pos hL hE
  have hs : 0 < 2 / δ := div_pos two_pos hδ
  have ha₁ : 0 < R₁ ^ δ / (L * γBarE) := div_pos (Real.rpow_pos_of_pos hR₁ δ) hB
  have ha₂ : 0 < R₂ ^ δ / (L * γBarE) := div_pos (Real.rpow_pos_of_pos hR₂ δ) hB
  have hd₁ := hasDerivAt_rpow_neg_mul_lowerIncompleteGamma hs ha₁ hγ
  have hd₂ := hasDerivAt_rpow_neg_mul_lowerIncompleteGamma hs ha₂ hγ
  let C := (2 / (δ * (R₂ ^ 2 - R₁ ^ 2))) * (L * γBarE) ^ (2 / δ)
  have hmain : HasDerivAt
      (fun x : ℝ ↦ 1 - C * (x ^ (-(2 / δ)) *
        TauCeti.lowerIncompleteGamma (2 / δ) (R₂ ^ δ / (L * γBarE) * x) -
        x ^ (-(2 / δ)) *
        TauCeti.lowerIncompleteGamma (2 / δ) (R₁ ^ δ / (L * γBarE) * x)))
      (pdfEveDiscrete δ L γBarE R₁ R₂ γ) γ := by
    convert (hasDerivAt_const γ (1 : ℝ)).sub ((hd₂.sub hd₁).const_mul C) using 1
    unfold C pdfEveDiscrete
    have hs1 : 2 / δ + 1 = 1 + 2 / δ := add_comm _ _
    rw [hs1]
    have hpow : (L * γBarE / γ) ^ (1 + 2 / δ) =
        (L * γBarE) * (L * γBarE) ^ (2 / δ) * γ ^ (-(1 + 2 / δ)) := by
      rw [Real.div_rpow hB.le hγ.le, Real.rpow_add hB, Real.rpow_one, Real.rpow_neg hγ.le,
        div_eq_mul_inv]
    rw [hpow]
    have hB_ne : L * γBarE ≠ 0 := hB.ne'
    have hδ_ne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hγ] with x hx
  unfold cdfEveDiscrete C
  have hx_pow : (L * γBarE / x) ^ (2 / δ) = (L * γBarE) ^ (2 / δ) * x ^ (-(2 / δ)) := by
    rw [Real.div_rpow hB.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have harg₁ : R₁ ^ δ * x / (L * γBarE) = R₁ ^ δ / (L * γBarE) * x := by ring
  have harg₂ : R₂ ^ δ * x / (L * γBarE) = R₂ ^ δ / (L * γBarE) * x := by ring
  rw [hx_pow, harg₁, harg₂]
  ring

/-- Eve's discrete-phase SNR PDF $f_E^D(\gamma)$ is nonnegative for $\gamma > 0$ when $\delta > 0$,
$L > 0$, $\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem pdfEveDiscrete_nonneg {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 ≤ pdfEveDiscrete δ L γBarE R₁ R₂ γ := by
  have hsq : R₁ ^ 2 < R₂ ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hR₁, abs_of_pos (hR₁.trans hR)])
  have hsub : 0 < R₂ ^ 2 - R₁ ^ 2 := sub_pos.mpr hsq
  have hpow_le : R₁ ^ δ ≤ R₂ ^ δ := Real.rpow_le_rpow hR₁.le hR.le hδ.le
  have hB : 0 < L * γBarE := mul_pos hL hE
  have hmono :
      TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * γ) ≤
        TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * γ) := by
    apply TauCeti.lowerIncompleteGamma_monotone
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hB.le) hγ.le
  have hdiff : 0 ≤ TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₂ ^ δ / (L * γBarE) * γ) -
      TauCeti.lowerIncompleteGamma (1 + 2 / δ) (R₁ ^ δ / (L * γBarE) * γ) :=
    sub_nonneg.mpr hmono
  unfold pdfEveDiscrete
  positivity

/-! ### Integrability, normalization, CDF-as-integral, and boundary limits for Eve's SNR -/

/-- Joint density kernel $K(\gamma, y) = \frac{1}{\bar{\gamma}_E} y
f_X\left(\frac{\gamma y}{\bar{\gamma}_E}\right) f_Y(y)$ for Eve's SNR $\gamma$ and distance power
$y$, factored as $f_Y(y) \cdot f_B^D(L \bar{\gamma}_E / y, 1, \gamma)$. -/
private lemma eveJointKernel_eq {δ L γBarE R₁ R₂ γ y : ℝ} (hL : 0 < L) (hE : 0 < γBarE)
    (hy : 0 < y) :
    (1 / γBarE) * (y * expScalePDF L (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) =
      distPowerDensity δ R₁ R₂ y * pdfBobDiscrete (L * γBarE / y) 1 γ := by
  rw [expScalePDF_def, pdfBobDiscrete_def]
  have hexp : -(γ * y / γBarE / L) = -(γ / (L * γBarE / y * 1)) := by
    have hL' : L ≠ 0 := hL.ne'
    have hE' : γBarE ≠ 0 := hE.ne'
    have hy' : y ≠ 0 := hy.ne'
    field_simp
  rw [hexp]
  have hL' : L ≠ 0 := hL.ne'
  have hE' : γBarE ≠ 0 := hE.ne'
  have hy' : y ≠ 0 := hy.ne'
  field_simp

/-- Product integrability of the joint kernel $(\gamma, y) \mapsto \frac{1}{\bar{\gamma}_E} y
f_X(\gamma y / \bar{\gamma}_E) f_Y(y)$ on $(0, \infty) \times [R_1^\delta, R_2^\delta]$. -/
private lemma integrable_eveJointKernel {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (1 / γBarE) * (p.2 * expScalePDF L (p.1 * p.2 / γBarE) * distPowerDensity δ R₁ R₂ p.2))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (R₁ ^ δ) (R₂ ^ δ)))) := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set ν := volume.restrict (Icc (R₁ ^ δ) (R₂ ^ δ))
  set K : ℝ × ℝ → ℝ := fun p ↦
    (1 / γBarE) * (p.2 * expScalePDF L (p.1 * p.2 / γBarE) * distPowerDensity δ R₁ R₂ p.2)
  rw [MeasureTheory.integrable_prod_iff']
  · refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
      have hcongr : (fun γ : ℝ ↦ K (γ, y)) =
          fun γ : ℝ ↦ distPowerDensity δ R₁ R₂ y * pdfBobDiscrete (L * γBarE / y) 1 γ := by
        ext γ
        exact eveJointKernel_eq hL hE hy_pos
      rw [hcongr]
      exact (integrableOn_pdfBobDiscrete (by positivity) one_pos).const_mul _
    · refine (integrableOn_distPowerDensity hR₁).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
      have hfY_nn : 0 ≤ distPowerDensity δ R₁ R₂ y := distPowerDensity_nonneg hδ hR₁ hR hy_pos.le
      have hinner : (∫ γ in Ioi (0 : ℝ), ‖K (γ, y)‖) = distPowerDensity δ R₁ R₂ y := by
        have hEq : (fun γ : ℝ ↦ ‖K (γ, y)‖) =
            fun γ : ℝ ↦ distPowerDensity δ R₁ R₂ y * pdfBobDiscrete (L * γBarE / y) 1 γ := by
          ext γ
          rw [show K (γ, y) = distPowerDensity δ R₁ R₂ y * pdfBobDiscrete (L * γBarE / y) 1 γ from
            eveJointKernel_eq hL hE hy_pos]
          exact Real.norm_of_nonneg (mul_nonneg hfY_nn
            (pdfBobDiscrete_nonneg γ (by positivity) one_pos))
        rw [hEq, MeasureTheory.integral_const_mul,
          integral_Ioi_pdfBobDiscrete (by positivity) one_pos, mul_one]
      exact hinner.symm
  · have hcont : ContinuousOn K (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2) (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) :=
        continuous_snd.continuousOn
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ expScalePDF L (p.1 * p.2 / γBarE))
          (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) := by
        have hc : Continuous (fun p : ℝ × ℝ ↦ (1 / L) * Real.exp (-(p.1 * p.2 / γBarE / L))) :=
          continuous_const.mul (Real.continuous_exp.comp
            (((continuous_fst.mul continuous_snd).div_const γBarE).div_const L).neg)
        exact hc.continuousOn
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ distPowerDensity δ R₁ R₂ p.2)
          (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) :=
        (continuousOn_distPowerDensity hR₁).comp continuous_snd.continuousOn
          (fun _ hp ↦ hp.2)
      exact continuousOn_const.mul ((h1.mul h2).mul h3)
    rw [show μ.prod ν = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ Icc (R₁ ^ δ) (R₂ ^ δ)) from
      Measure.prod_restrict (Ioi (0 : ℝ)) (Icc (R₁ ^ δ) (R₂ ^ δ))]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Icc)

/-- Eve's discrete-phase SNR PDF $f_E^D(\gamma)$ is integrable on $(0, \infty)$ for $\delta > 0$,
$L > 0$, $\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem integrableOn_pdfEveDiscrete {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    IntegrableOn (pdfEveDiscrete δ L γBarE R₁ R₂) (Ioi (0 : ℝ)) := by
  have hprod := integrable_eveJointKernel hδ hL hE hR₁ hR
  refine hprod.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ hγ
  rw [MeasureTheory.integral_const_mul, prop_pdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ]

/-- Eve's discrete-phase SNR PDF $f_E^D(\gamma)$ integrates to $1$ over $(0, \infty)$ for
$\delta > 0$, $L > 0$, $\bar{\gamma}_E > 0$, and $0 < R_1 < R_2$. -/
theorem integral_Ioi_pdfEveDiscrete {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    (∫ γ in Ioi (0 : ℝ), pdfEveDiscrete δ L γBarE R₁ R₂ γ) = 1 := by
  have hprod := integrable_eveJointKernel hδ hL hE hR₁ hR
  have hEq :
      (∫ γ in Ioi (0 : ℝ), pdfEveDiscrete δ L γBarE R₁ R₂ γ) =
        ∫ γ in Ioi (0 : ℝ), ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          (1 / γBarE) * (y * expScalePDF L (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun γ hγ ↦ ?_
    rw [MeasureTheory.integral_const_mul, prop_pdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ]
  rw [hEq, MeasureTheory.integral_integral_swap hprod]
  have hInner :
      (∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), ∫ γ in Ioi (0 : ℝ),
          (1 / γBarE) * (y * expScalePDF L (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y)) =
        ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ), distPowerDensity δ R₁ R₂ y := by
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    have hfun : (fun γ : ℝ ↦
          (1 / γBarE) * (y * expScalePDF L (γ * y / γBarE) * distPowerDensity δ R₁ R₂ y)) =
        fun γ : ℝ ↦ distPowerDensity δ R₁ R₂ y * pdfBobDiscrete (L * γBarE / y) 1 γ := by
      ext γ
      exact eveJointKernel_eq hL hE hy_pos
    rw [hfun, MeasureTheory.integral_const_mul,
      integral_Ioi_pdfBobDiscrete (by positivity) one_pos, mul_one]
  rw [hInner, integral_distPowerDensity hδ hR₁ hR]

/-- Integrating Eve's discrete-phase SNR PDF $f_E^D(t)$ over $(0, \gamma)$ recovers Eve's CDF
$F_E^D(\gamma)$ for every $\gamma > 0$. -/
theorem cdfEveDiscrete_eq_integral_Ioo {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    (∫ t in Ioo (0 : ℝ) γ, pdfEveDiscrete δ L γBarE R₁ R₂ t) =
      cdfEveDiscrete δ L γBarE R₁ R₂ γ := by
  have hprod := (integrable_eveJointKernel hδ hL hE hR₁ hR).mono_measure
    (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioi_self : Ioo (0 : ℝ) γ ⊆ Ioi 0) le_rfl) le_rfl)
  have hEq :
      (∫ t in Ioo (0 : ℝ) γ, pdfEveDiscrete δ L γBarE R₁ R₂ t) =
        ∫ t in Ioo (0 : ℝ) γ, ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          (1 / γBarE) * (y * expScalePDF L (t * y / γBarE) * distPowerDensity δ R₁ R₂ y) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [MeasureTheory.integral_const_mul, prop_pdfEveDiscrete_eq_integral hδ hL hE hR₁ hR ht.1]
  rw [hEq, MeasureTheory.integral_integral_swap hprod,
    ← prop_cdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
  have hfun : (fun t : ℝ ↦
        (1 / γBarE) * (y * expScalePDF L (t * y / γBarE) * distPowerDensity δ R₁ R₂ y)) =
      fun t : ℝ ↦ distPowerDensity δ R₁ R₂ y * pdfBobDiscrete (L * γBarE / y) 1 t := by
    ext t
    exact eveJointKernel_eq hL hE hy_pos
  rw [hfun, MeasureTheory.integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hγ.le,
    intervalIntegral_pdfBobDiscrete γ (by positivity) one_pos]
  rw [cdfBobDiscrete_def, expScaleCDF_def]
  have hexp : -(γ / (L * γBarE / y * 1)) = -(y * γ / γBarE / L) := by
    have hL' : L ≠ 0 := hL.ne'
    have hE' : γBarE ≠ 0 := hE.ne'
    have hy' : y ≠ 0 := hy_pos.ne'
    field_simp
  rw [hexp, mul_comm]

/-- Eve's discrete-phase SNR CDF $F_E^D(\gamma)$ is nonnegative for $\gamma > 0$. -/
theorem cdfEveDiscrete_nonneg {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    0 ≤ cdfEveDiscrete δ L γBarE R₁ R₂ γ := by
  rw [← prop_cdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ]
  refine setIntegral_nonneg measurableSet_Icc fun y hy ↦ ?_
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
  have hexp : 0 ≤ expScaleCDF L (y * γ / γBarE) := by
    rw [expScaleCDF_def, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact mul_nonneg hexp (distPowerDensity_nonneg hδ hR₁ hR hy_pos.le)

/-- Eve's discrete-phase SNR CDF $F_E^D(\gamma)$ is at most $1$ for $\gamma > 0$. -/
theorem cdfEveDiscrete_le_one {δ L γBarE R₁ R₂ γ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hγ : 0 < γ) :
    cdfEveDiscrete δ L γBarE R₁ R₂ γ ≤ 1 := by
  rw [← prop_cdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ, ← integral_distPowerDensity hδ hR₁ hR]
  have hint : IntegrableOn
      (fun y : ℝ ↦ expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y)
      (Icc (R₁ ^ δ) (R₂ ^ δ)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    have hc : Continuous (fun y : ℝ ↦ 1 - Real.exp (-(y * γ / γBarE / L))) :=
      continuous_const.sub (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).div_const γBarE).div_const L).neg)
    exact hc.continuousOn.mul (continuousOn_distPowerDensity hR₁)
  refine setIntegral_mono_on hint (integrableOn_distPowerDensity hR₁)
    measurableSet_Icc fun y hy ↦ ?_
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
  have hexp : expScaleCDF L (y * γ / γBarE) ≤ 1 := by
    rw [expScaleCDF_def]
    linarith [Real.exp_pos (-(y * γ / γBarE / L))]
  have hfY : 0 ≤ distPowerDensity δ R₁ R₂ y := distPowerDensity_nonneg hδ hR₁ hR hy_pos.le
  calc
    expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y
      ≤ 1 * distPowerDensity δ R₁ R₂ y := mul_le_mul_of_nonneg_right hexp hfY
    _ = distPowerDensity δ R₁ R₂ y := one_mul _

/-- As $\gamma \to 0^+$, Eve's discrete-phase SNR CDF $F_E^D(\gamma)$ converges to $0$. -/
theorem tendsto_cdfEveDiscrete_nhdsGT_zero {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Tendsto (cdfEveDiscrete δ L γBarE R₁ R₂) (𝓝[>] 0) (𝓝 0) := by
  have hEq :
      (fun γ : ℝ ↦ ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y) =ᶠ[𝓝[>] 0]
        cdfEveDiscrete δ L γBarE R₁ R₂ := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact prop_cdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ
  refine Filter.Tendsto.congr' hEq ?_
  have hlim :
      Tendsto
        (fun γ : ℝ ↦ ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y)
        (𝓝[>] 0) (𝓝 (∫ _y in Icc (R₁ ^ δ) (R₂ ^ δ), (0 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (distPowerDensity δ R₁ R₂) ?_ ?_ (integrableOn_distPowerDensity hR₁) ?_
    · filter_upwards with γ
      have hc : Continuous (fun y : ℝ ↦ 1 - Real.exp (-(y * γ / γBarE / L))) :=
        continuous_const.sub (Real.continuous_exp.comp
          (((continuous_id.mul continuous_const).div_const γBarE).div_const L).neg)
      exact (hc.continuousOn.mul (continuousOn_distPowerDensity hR₁)).aestronglyMeasurable
        measurableSet_Icc
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
      have hγ_pos : 0 < γ := hγ
      have hfY : 0 ≤ distPowerDensity δ R₁ R₂ y := distPowerDensity_nonneg hδ hR₁ hR hy_pos.le
      have hexp_nn : 0 ≤ expScaleCDF L (y * γ / γBarE) := by
        rw [expScaleCDF_def, sub_nonneg]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hexp_le : expScaleCDF L (y * γ / γBarE) ≤ 1 := by
        rw [expScaleCDF_def]
        linarith [Real.exp_pos (-(y * γ / γBarE / L))]
      rw [Real.norm_of_nonneg (mul_nonneg hexp_nn hfY)]
      calc
        expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y
          ≤ 1 * distPowerDensity δ R₁ R₂ y := mul_le_mul_of_nonneg_right hexp_le hfY
        _ = distPowerDensity δ R₁ R₂ y := one_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y _
      have hc : Continuous (fun γ : ℝ ↦
          (1 - Real.exp (-(y * γ / γBarE / L))) * distPowerDensity δ R₁ R₂ y) :=
        (continuous_const.sub (Real.continuous_exp.comp
          (((continuous_const.mul continuous_id).div_const γBarE).div_const L).neg)).mul
          continuous_const
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa [expScaleCDF_def] using h0
  simpa using hlim

/-- As $\gamma \to +\infty$, Eve's discrete-phase SNR CDF $F_E^D(\gamma)$ converges to $1$. -/
theorem tendsto_cdfEveDiscrete_atTop {δ L γBarE R₁ R₂ : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hE : 0 < γBarE) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    Tendsto (cdfEveDiscrete δ L γBarE R₁ R₂) atTop (𝓝 1) := by
  have hEq :
      (fun γ : ℝ ↦ ∫ y in Icc (R₁ ^ δ) (R₂ ^ δ),
          expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y) =ᶠ[atTop]
        cdfEveDiscrete δ L γBarE R₁ R₂ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact prop_cdfEveDiscrete_eq_integral hδ hL hE hR₁ hR hγ
  refine Filter.Tendsto.congr' hEq ?_
  rw [← integral_distPowerDensity hδ hR₁ hR]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (distPowerDensity δ R₁ R₂) ?_ ?_ (integrableOn_distPowerDensity hR₁) ?_
  · filter_upwards with γ
    have hc : Continuous (fun y : ℝ ↦ 1 - Real.exp (-(y * γ / γBarE / L))) :=
      continuous_const.sub (Real.continuous_exp.comp
        (((continuous_id.mul continuous_const).div_const γBarE).div_const L).neg)
    exact (hc.continuousOn.mul (continuousOn_distPowerDensity hR₁)).aestronglyMeasurable
      measurableSet_Icc
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    have hfY : 0 ≤ distPowerDensity δ R₁ R₂ y := distPowerDensity_nonneg hδ hR₁ hR hy_pos.le
    have hexp_nn : 0 ≤ expScaleCDF L (y * γ / γBarE) := by
      rw [expScaleCDF_def, sub_nonneg]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hexp_le : expScaleCDF L (y * γ / γBarE) ≤ 1 := by
      rw [expScaleCDF_def]
      linarith [Real.exp_pos (-(y * γ / γBarE / L))]
    rw [Real.norm_of_nonneg (mul_nonneg hexp_nn hfY)]
    calc
      expScaleCDF L (y * γ / γBarE) * distPowerDensity δ R₁ R₂ y
        ≤ 1 * distPowerDensity δ R₁ R₂ y := mul_le_mul_of_nonneg_right hexp_le hfY
      _ = distPowerDensity δ R₁ R₂ y := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hR₁ δ) hy.1
    have harg : Tendsto (fun γ : ℝ ↦ -(y * γ / γBarE / L)) atTop atBot := by
      refine tendsto_neg_atTop_atBot.comp ?_
      exact ((tendsto_id.const_mul_atTop hy_pos).atTop_div_const hE).atTop_div_const hL
    have hexp : Tendsto (fun γ : ℝ ↦ expScaleCDF L (y * γ / γBarE)) atTop (𝓝 1) := by
      simpa [expScaleCDF_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp harg)
    simpa using hexp.mul_const (distPowerDensity δ R₁ R₂ y)

end Papers.arxiv_2202_05979
