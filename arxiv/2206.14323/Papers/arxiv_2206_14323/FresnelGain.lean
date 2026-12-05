module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A wideband
   generalization of the near-field region for extremely large phased-arrays", arXiv:2206.14323
   (v1), https://arxiv.org/abs/2206.14323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import Papers.arxiv_2206_14323.BeamformingGain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fresnel Beamforming Gain Function and Continuum Limit

This module formalizes the compressed two-parameter space $(\gamma_1, \gamma_2)$, the continuum
Fresnel beamforming gain $\mathcal{G}(\gamma_1, \gamma_2)$, Lemma 2 (`lem: mu r theta f fresnel`),
the narrowband specialization $\mathcal{G}^{\mathrm{nb}}(\gamma_2)$, and symmetry and unit-bound
properties of Deshpande et al., *A wideband generalization of the near-field region for extremely
large phased-arrays* (`arXiv:2206.14323v1`).

## Main declarations

* `gamma1`, `gamma2`, `gamma1_mul_gamma2_eq`: normalized wideband and near-field parameters and
  their product identity.
* `fresnelCDiff`, `fresnelSDiff`, `fresnelGain`, `fresnelGainNb`: continuum Fresnel beamforming
  gain $\mathcal{G}(\gamma_1, \gamma_2)$ and narrowband specialization
  $\mathcal{G}^{\mathrm{nb}}(\gamma_2)$, with value `1` on the removable boundary $\gamma_2 = 0$.
* `fresnelGain_neg_left`, `fresnelGain_neg_right`, `fresnelGain_le_one`,
  `continuous_fresnelGain`: symmetry, unit upper bound, and global continuity.
* `gainNfWbApprox_eq_completedSquare`: exact completion-of-the-square identity rewriting
  $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(\bar{f})$ as a Riemann sum of $e^{j 2\pi (a m N - b)^2}$.
* `abs_gainNfWbApprox_sub_fresnelGain_le`, `tendsto_gainNfWbApprox_fresnelGain`,
  `gainNfWbApprox_sub_fresnelGain_isBigO`: explicit $\mathcal{O}(1/N)$ Riemann-sum error bound and
  continuum limit under fixed normalized aperture $\bar{L}$ ($\bar{d}_N = \bar{L}/N$).

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v1`):
  - Section III Equations (6)–(7) (`\label{eqn: gamma1}`, `L660-668`):
    `gamma1`, `gamma2`, `gamma1_mul_gamma2_eq`.
  - Section III Lemma 2 (`\label{lem: mu r theta f fresnel}`, Equations (8)–(10), `L676-695`):
    `fresnelCDiff`, `fresnelSDiff`, `fresnelGain`, `quadCoeffA`, `quadCoeffB`,
    `gainNfWbApprox_eq_completedSquare`, `abs_gainNfWbApprox_sub_fresnelGain_le`,
    `tendsto_gainNfWbApprox_fresnelGain`, `gainNfWbApprox_sub_fresnelGain_isBigO`.
  - Section III narrowband reduction and symmetry discussion (`L697-721`): `fresnelGainNb`,
    `fresnelGain_zero_left`, `fresnelGain_neg_left`, `fresnelGain_neg_right`,
    `fresnelGain_le_one`, `continuous_fresnelGain`.

## Formalization Notes

* Lemma 2: the prose statement writes "for large $N$ with
  fixed $d$", whereas the proof step uses $N \bar{d} = \bar{L}$ with $\gamma_2$ held constant as
  $N \to \infty$ (the fixed-aperture continuum limit $\bar{d}_N = \bar{L} / N$). Under literally
  fixed $d > 0$ (and fixed $r > 0, \cos \theta \ne 0, 1 + \bar{f} > 0$), $\gamma_2 \propto N \to
  \infty$ so the right-hand side of Equation (8) depends on $N$ and vanishes, while discrete
  aliasing at e.g. $\bar{r} = \bar{d}^2 / 2, \theta = 0, \bar{f} = 0$ makes
  $\mu_{\mathrm{nf,wb}}^{\mathrm{approx}} = 1$ for odd $N$. This module proves Lemma 2 under the
  intended fixed-aperture scaling $\bar{d}_N = \bar{L} / N$; the fixed-$d$ counterexample is
  formalized in `Errata.lean` and recorded in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2206_14323

open Complex Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Compressed Parameters $(\gamma_1, \gamma_2)$ and Continuum Fresnel Gain $\mathcal{G}$ -/

/-- Wideband beam-squint parameter
$\gamma_1 = -\tan(\theta) \bar{f} \sqrt{\frac{2 \bar{r}}{1 + \bar{f}}}$. -/
noncomputable def gamma1 (fbar rbar θ : ℝ) : ℝ :=
  -Real.tan θ * fbar * Real.sqrt (2 * rbar / (1 + fbar))

theorem gamma1_def (fbar rbar θ : ℝ) :
    gamma1 fbar rbar θ = -Real.tan θ * fbar * Real.sqrt (2 * rbar / (1 + fbar)) := by rfl

@[simp]
theorem gamma1_apply (fbar rbar θ : ℝ) :
    gamma1 fbar rbar θ = -Real.tan θ * fbar * Real.sqrt (2 * rbar / (1 + fbar)) := by rfl

/-- Near-field curvature parameter
$\gamma_2 = \bar{L} \cos(\theta) \sqrt{\frac{1 + \bar{f}}{2 \bar{r}}}$. -/
noncomputable def gamma2 (fbar rbar Lbar θ : ℝ) : ℝ :=
  Lbar * Real.cos θ * Real.sqrt ((1 + fbar) / (2 * rbar))

theorem gamma2_def (fbar rbar Lbar θ : ℝ) :
    gamma2 fbar rbar Lbar θ = Lbar * Real.cos θ * Real.sqrt ((1 + fbar) / (2 * rbar)) := by rfl

@[simp]
theorem gamma2_apply (fbar rbar Lbar θ : ℝ) :
    gamma2 fbar rbar Lbar θ = Lbar * Real.cos θ * Real.sqrt ((1 + fbar) / (2 * rbar)) := by rfl

/-- Symmetric Fresnel cosine difference $\bar{\mathcal{C}}(\gamma_1, \gamma_2) =
\mathcal{C}(\gamma_1 + \gamma_2) - \mathcal{C}(\gamma_1 - \gamma_2)$. -/
noncomputable def fresnelCDiff (γ₁ γ₂ : ℝ) : ℝ :=
  Real.fresnelC (γ₁ + γ₂) - Real.fresnelC (γ₁ - γ₂)

theorem fresnelCDiff_def (γ₁ γ₂ : ℝ) :
    fresnelCDiff γ₁ γ₂ = Real.fresnelC (γ₁ + γ₂) - Real.fresnelC (γ₁ - γ₂) := by rfl

@[simp]
theorem fresnelCDiff_apply (γ₁ γ₂ : ℝ) :
    fresnelCDiff γ₁ γ₂ = Real.fresnelC (γ₁ + γ₂) - Real.fresnelC (γ₁ - γ₂) := by rfl

/-- Symmetric Fresnel sine difference $\bar{\mathcal{S}}(\gamma_1, \gamma_2) =
\mathcal{S}(\gamma_1 + \gamma_2) - \mathcal{S}(\gamma_1 - \gamma_2)$. -/
noncomputable def fresnelSDiff (γ₁ γ₂ : ℝ) : ℝ :=
  Real.fresnelS (γ₁ + γ₂) - Real.fresnelS (γ₁ - γ₂)

theorem fresnelSDiff_def (γ₁ γ₂ : ℝ) :
    fresnelSDiff γ₁ γ₂ = Real.fresnelS (γ₁ + γ₂) - Real.fresnelS (γ₁ - γ₂) := by rfl

@[simp]
theorem fresnelSDiff_apply (γ₁ γ₂ : ℝ) :
    fresnelSDiff γ₁ γ₂ = Real.fresnelS (γ₁ + γ₂) - Real.fresnelS (γ₁ - γ₂) := by rfl

/-- Continuum Fresnel beamforming gain $\mathcal{G}(\gamma_1, \gamma_2) =
\left|\frac{\bar{\mathcal{C}}(\gamma_1, \gamma_2) +
j \bar{\mathcal{S}}(\gamma_1, \gamma_2)}{2 \gamma_2}\right|$
for $\gamma_2 \ne 0$, extended continuously by `1` at the removable singularity $\gamma_2 = 0$. -/
noncomputable def fresnelGain (γ₁ γ₂ : ℝ) : ℝ :=
  if γ₂ = 0 then 1
  else ‖((fresnelCDiff γ₁ γ₂ : ℂ) + Complex.I * (fresnelSDiff γ₁ γ₂ : ℂ)) / (2 * (γ₂ : ℂ))‖

theorem fresnelGain_def (γ₁ γ₂ : ℝ) :
    fresnelGain γ₁ γ₂ =
      if γ₂ = 0 then 1
      else ‖((fresnelCDiff γ₁ γ₂ : ℂ) + Complex.I * (fresnelSDiff γ₁ γ₂ : ℂ)) /
        (2 * (γ₂ : ℂ))‖ := by rfl

@[simp]
theorem fresnelGain_zero_right (γ₁ : ℝ) : fresnelGain γ₁ 0 = 1 := by
  simp [fresnelGain_def]

theorem fresnelGain_of_ne_zero (γ₁ : ℝ) {γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    fresnelGain γ₁ γ₂ =
      ‖((fresnelCDiff γ₁ γ₂ : ℂ) + Complex.I * (fresnelSDiff γ₁ γ₂ : ℂ)) / (2 * (γ₂ : ℂ))‖ := by
  simp [fresnelGain_def, hγ₂]

theorem fresnelGain_eq_sqrt_div (γ₁ : ℝ) {γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    fresnelGain γ₁ γ₂ =
      Real.sqrt (fresnelCDiff γ₁ γ₂ ^ 2 + fresnelSDiff γ₁ γ₂ ^ 2) / (2 * |γ₂|) := by
  rw [fresnelGain_of_ne_zero γ₁ hγ₂, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  congr 1
  simp; ring

/-- Narrowband continuum Fresnel beamforming gain
$\mathcal{G}^{\mathrm{nb}}(\gamma_2) =
\left|\frac{\mathcal{C}(\gamma_2) + j \mathcal{S}(\gamma_2)}{\gamma_2}\right|$
for $\gamma_2 \ne 0$, extended continuously by `1` at $\gamma_2 = 0$. -/
noncomputable def fresnelGainNb (γ₂ : ℝ) : ℝ :=
  if γ₂ = 0 then 1
  else ‖((Real.fresnelC γ₂ : ℂ) + Complex.I * (Real.fresnelS γ₂ : ℂ)) / (γ₂ : ℂ)‖

theorem fresnelGainNb_def (γ₂ : ℝ) :
    fresnelGainNb γ₂ =
      if γ₂ = 0 then 1
      else ‖((Real.fresnelC γ₂ : ℂ) + Complex.I * (Real.fresnelS γ₂ : ℂ)) / (γ₂ : ℂ)‖ := by rfl

@[simp]
theorem fresnelGainNb_zero : fresnelGainNb 0 = 1 := by simp [fresnelGainNb_def]

theorem fresnelGainNb_of_ne_zero {γ₂ : ℝ} (hγ₂ : γ₂ ≠ 0) :
    fresnelGainNb γ₂ =
      ‖((Real.fresnelC γ₂ : ℂ) + Complex.I * (Real.fresnelS γ₂ : ℂ)) / (γ₂ : ℂ)‖ := by
  simp [fresnelGainNb_def, hγ₂]

/-- Narrowband specialization: setting $\gamma_1 = 0$ in $\mathcal{G}(\gamma_1, \gamma_2)$
recovers $\mathcal{G}^{\mathrm{nb}}(\gamma_2)$. -/
@[simp]
theorem fresnelGain_zero_left (γ₂ : ℝ) : fresnelGain 0 γ₂ = fresnelGainNb γ₂ := by
  by_cases hγ₂ : γ₂ = 0
  · subst hγ₂; simp
  · rw [fresnelGain_of_ne_zero 0 hγ₂, fresnelGainNb_of_ne_zero hγ₂, fresnelCDiff_apply,
      fresnelSDiff_apply, zero_add, zero_sub, Real.fresnelC_neg, Real.fresnelS_neg]
    congr 1
    have hγc : (γ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₂
    field_simp [hγc]
    push_cast
    ring

/-- Evenness of $\mathcal{G}(\gamma_1, \gamma_2)$ in $\gamma_1$:
$\mathcal{G}(-\gamma_1, \gamma_2) = \mathcal{G}(\gamma_1, \gamma_2)$. -/
@[simp]
theorem fresnelGain_neg_left (γ₁ γ₂ : ℝ) : fresnelGain (-γ₁) γ₂ = fresnelGain γ₁ γ₂ := by
  by_cases hγ₂ : γ₂ = 0
  · subst hγ₂; simp
  · rw [fresnelGain_eq_sqrt_div (-γ₁) hγ₂, fresnelGain_eq_sqrt_div γ₁ hγ₂]
    have hc : fresnelCDiff (-γ₁) γ₂ = fresnelCDiff γ₁ γ₂ := by
      rw [fresnelCDiff_apply, fresnelCDiff_apply,
        show -γ₁ + γ₂ = -(γ₁ - γ₂) by ring, show -γ₁ - γ₂ = -(γ₁ + γ₂) by ring,
        Real.fresnelC_neg, Real.fresnelC_neg]
      ring
    have hs : fresnelSDiff (-γ₁) γ₂ = fresnelSDiff γ₁ γ₂ := by
      rw [fresnelSDiff_apply, fresnelSDiff_apply,
        show -γ₁ + γ₂ = -(γ₁ - γ₂) by ring, show -γ₁ - γ₂ = -(γ₁ + γ₂) by ring,
        Real.fresnelS_neg, Real.fresnelS_neg]
      ring
    rw [hc, hs]

/-- Evenness of $\mathcal{G}(\gamma_1, \gamma_2)$ in $\gamma_2$:
$\mathcal{G}(\gamma_1, -\gamma_2) = \mathcal{G}(\gamma_1, \gamma_2)$. -/
@[simp]
theorem fresnelGain_neg_right (γ₁ γ₂ : ℝ) : fresnelGain γ₁ (-γ₂) = fresnelGain γ₁ γ₂ := by
  by_cases hγ₂ : γ₂ = 0
  · subst hγ₂; simp
  · rw [fresnelGain_eq_sqrt_div γ₁ (neg_ne_zero.mpr hγ₂), fresnelGain_eq_sqrt_div γ₁ hγ₂, abs_neg]
    have hc : fresnelCDiff γ₁ (-γ₂) = -fresnelCDiff γ₁ γ₂ := by
      rw [fresnelCDiff_apply, fresnelCDiff_apply,
        show γ₁ + -γ₂ = γ₁ - γ₂ by ring, show γ₁ - -γ₂ = γ₁ + γ₂ by ring]
      ring
    have hs : fresnelSDiff γ₁ (-γ₂) = -fresnelSDiff γ₁ γ₂ := by
      rw [fresnelSDiff_apply, fresnelSDiff_apply,
        show γ₁ + -γ₂ = γ₁ - γ₂ by ring, show γ₁ - -γ₂ = γ₁ + γ₂ by ring]
      ring
    rw [hc, hs, neg_sq, neg_sq]

theorem fresnelGain_nonneg (γ₁ γ₂ : ℝ) : 0 ≤ fresnelGain γ₁ γ₂ := by
  rw [fresnelGain_def]
  split_ifs
  · exact zero_le_one
  · exact norm_nonneg _

/-! ### 2. Unit-Interval Integral Representation of $\mathcal{G}(\gamma_1, \gamma_2)$ -/

/-- Evaluation of the complex Fresnel integral $\int_a^b \exp\bigl(j \frac{\pi}{2} u^2\bigr)\,du$
in terms of `Real.fresnelC` and `Real.fresnelS`. -/
theorem integral_cexp_pi_div_two_sq (a b : ℝ) :
    ∫ u in a..b, Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.fresnelC b - Real.fresnelC a : ℝ) : ℂ) +
        Complex.I * ((Real.fresnelS b - Real.fresnelS a : ℝ) : ℂ) := by
  have hpt : ∀ u : ℝ,
      Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I) =
        ((Real.cos (Real.pi / 2 * u ^ 2) : ℝ) : ℂ) +
          Complex.I * ((Real.sin (Real.pi / 2 * u ^ 2) : ℝ) : ℂ) := fun u ↦ by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hc : IntervalIntegrable (fun u : ℝ ↦ ((Real.cos (Real.pi / 2 * u ^ 2) : ℝ) : ℂ))
      volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦
      ((Real.cos (Real.pi / 2 * u ^ 2) : ℝ) : ℂ)).intervalIntegrable a b
  have hs : IntervalIntegrable
      (fun u : ℝ ↦ Complex.I * ((Real.sin (Real.pi / 2 * u ^ 2) : ℝ) : ℂ)) volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.I * ((Real.sin (Real.pi / 2 * u ^ 2) : ℝ) : ℂ)).intervalIntegrable a b
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hc hs, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have hfc : ∫ u in a..b, Real.cos (Real.pi / 2 * u ^ 2) = Real.fresnelC b - Real.fresnelC a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_fresnelC x)
      ((by fun_prop : Continuous fun u : ℝ ↦
        Real.cos (Real.pi / 2 * u ^ 2)).intervalIntegrable a b)
  have hfs : ∫ u in a..b, Real.sin (Real.pi / 2 * u ^ 2) = Real.fresnelS b - Real.fresnelS a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_fresnelS x)
      ((by fun_prop : Continuous fun u : ℝ ↦
        Real.sin (Real.pi / 2 * u ^ 2)).intervalIntegrable a b)
  rw [hfc, hfs]

/-- Integral representation of $\mathcal{G}(\gamma_1, \gamma_2)$ over the unit interval $[0, 1]$
valid for **all** $(\gamma_1, \gamma_2) \in \mathbb{R}^2$ (including $\gamma_2 = 0$):
$\mathcal{G}(\gamma_1, \gamma_2) =
\left|\int_0^1
\exp\bigl(j \frac{\pi}{2} (2 \gamma_2 t + \gamma_1 - \gamma_2)^2\bigr)\,dt\right|$. -/
theorem fresnelGain_eq_norm_unit_integral (γ₁ γ₂ : ℝ) :
    fresnelGain γ₁ γ₂ =
      ‖∫ t in (0 : ℝ)..1,
        Complex.exp (((Real.pi / 2 * (2 * γ₂ * t + (γ₁ - γ₂)) ^ 2 : ℝ) : ℂ) * Complex.I)‖ := by
  by_cases hγ₂ : γ₂ = 0
  · subst hγ₂
    simp only [fresnelGain_zero_right, mul_zero, zero_mul, zero_add, sub_zero]
    rw [intervalIntegral.integral_const, sub_zero, one_smul, Complex.norm_exp_ofReal_mul_I]
  · rw [fresnelGain_of_ne_zero γ₁ hγ₂]
    have hchg := intervalIntegral.integral_comp_mul_add
      (f := fun u : ℝ ↦ Complex.exp (((Real.pi / 2 * u ^ 2 : ℝ) : ℂ) * Complex.I))
      (a := (0 : ℝ)) (b := 1) (c := 2 * γ₂) (mul_ne_zero two_ne_zero hγ₂) (γ₁ - γ₂)
    rw [mul_zero, zero_add, mul_one, show 2 * γ₂ + (γ₁ - γ₂) = γ₁ + γ₂ by ring,
      integral_cexp_pi_div_two_sq] at hchg
    rw [hchg, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← div_eq_inv_mul]
    rfl

/-- Universal upper bound $\mathcal{G}(\gamma_1, \gamma_2) \le 1$ (0 dB maximum). -/
theorem fresnelGain_le_one (γ₁ γ₂ : ℝ) : fresnelGain γ₁ γ₂ ≤ 1 := by
  rw [fresnelGain_eq_norm_unit_integral]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hunit : ∀ t : ℝ,
      ‖Complex.exp (((Real.pi / 2 * (2 * γ₂ * t + (γ₁ - γ₂)) ^ 2 : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    fun _ ↦ Complex.norm_exp_ofReal_mul_I _
  simp_rw [hunit]
  simp

/-- Continuity of $\mathcal{G}$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_fresnelGain : Continuous fun p : ℝ × ℝ ↦ fresnelGain p.1 p.2 := by
  simp_rw [fresnelGain_eq_norm_unit_integral]
  refine Continuous.norm ?_
  have hcont : Continuous fun p : (ℝ × ℝ) × ℝ ↦
      Complex.exp (((Real.pi / 2 * (2 * p.1.2 * p.2 + (p.1.1 - p.1.2)) ^ 2 : ℝ) : ℂ) *
        Complex.I) := by
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

/-! ### 3. Finite-$N$ Completion of the Square and Continuum Limit -/

/-- Quadratic phase coefficient $a = \cos(\theta) \bar{d} \sqrt{\frac{1 + \bar{f}}{2 \bar{r}}}$. -/
noncomputable def quadCoeffA (dbar rbar θ fbar : ℝ) : ℝ :=
  Real.cos θ * dbar * Real.sqrt ((1 + fbar) / (2 * rbar))

theorem quadCoeffA_def (dbar rbar θ fbar : ℝ) :
    quadCoeffA dbar rbar θ fbar = Real.cos θ * dbar * Real.sqrt ((1 + fbar) / (2 * rbar)) := by rfl

/-- Linear/shift phase coefficient
$b = \frac{1}{a} \left(\frac{(1 + \bar{f}) \bar{d}^2 \cos^2(\theta) (N - 1)}{4 \bar{r}} +
\frac{\bar{d} \sin(\theta) \bar{f}}{2}\right)$. -/
noncomputable def quadCoeffB (N : ℕ) (dbar rbar θ fbar : ℝ) : ℝ :=
  ((1 + fbar) * dbar ^ 2 * Real.cos θ ^ 2 * ((N : ℝ) - 1) / (4 * rbar) +
    dbar * Real.sin θ * fbar / 2) / quadCoeffA dbar rbar θ fbar

theorem quadCoeffB_def (N : ℕ) (dbar rbar θ fbar : ℝ) :
    quadCoeffB N dbar rbar θ fbar =
      ((1 + fbar) * dbar ^ 2 * Real.cos θ ^ 2 * ((N : ℝ) - 1) / (4 * rbar) +
        dbar * Real.sin θ * fbar / 2) / quadCoeffA dbar rbar θ fbar := by rfl

/-- Completion-of-the-square identity: when $\cos \theta \ne 0$, $\bar{d} \ne 0$, $\bar{r} > 0$,
and $1 + \bar{f} > 0$, the finite-$N$ Fresnel beamforming gain equals
$\left|\frac{1}{N} \sum_{n=0}^{N-1} \exp(j 2\pi (a n - b)^2)\right|$
(where $m = n/N$ gives $a m N - b = a n - b$). -/
theorem gainNfWbApprox_eq_completedSquare (N : ℕ) {dbar rbar θ fbar : ℝ}
    (hcos : Real.cos θ ≠ 0) (hdbar : dbar ≠ 0) (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    gainNfWbApprox N dbar rbar θ fbar =
      ‖((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (2 * Real.pi * Complex.I *
          (((quadCoeffA dbar rbar θ fbar * (n : ℝ) -
            quadCoeffB N dbar rbar θ fbar : ℝ) ^ 2 : ℝ) : ℂ))‖ := by
  rw [gainNfWbApprox_def]
  set a : ℝ := quadCoeffA dbar rbar θ fbar
  set b : ℝ := quadCoeffB N dbar rbar θ fbar
  have hratio_pos : 0 < (1 + fbar) / (2 * rbar) := by positivity
  have ha_ne : a ≠ 0 := by
    dsimp only [a]; rw [quadCoeffA_def]
    exact mul_ne_zero (mul_ne_zero hcos hdbar) (Real.sqrt_pos.mpr hratio_pos).ne'
  have ha_sq : a ^ 2 = (fbar + 1) * (dbar ^ 2 / (2 * rbar)) * Real.cos θ ^ 2 := by
    dsimp only [a]; rw [quadCoeffA_def, mul_pow, mul_pow, Real.sq_sqrt hratio_pos.le]
    field_simp [hrbar.ne']; ring
  set C₁ : ℝ := a ^ 2 * (((N : ℝ) - 1) / 2) ^ 2 - b ^ 2
  set S : ℂ := ∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
    (((a * (n : ℝ) - b : ℝ) ^ 2 : ℝ) : ℂ))
  have hfactor :
      (∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        ((phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n : ℝ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (C₁ : ℂ)) * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    have hab : a * b =
        (1 + fbar) * dbar ^ 2 * Real.cos θ ^ 2 * ((N : ℝ) - 1) / (4 * rbar) +
          dbar * Real.sin θ * fbar / 2 := by
      dsimp only [b]; rw [quadCoeffB_def]
      exact mul_div_cancel₀ _ ha_ne
    have hph :
        phaseWb dbar θ fbar n + phaseNf N dbar rbar θ fbar n =
          C₁ + (a * (n : ℝ) - b) ^ 2 := by
      dsimp only [C₁]
      rw [phaseWb_apply, phaseNf_apply, ← ha_sq]
      calc -(n : ℝ) * dbar * Real.sin θ * fbar + a ^ 2 * ((n : ℝ) - ((N : ℝ) - 1) / 2) ^ 2
          = a ^ 2 * (((N : ℝ) - 1) / 2) ^ 2 + a ^ 2 * (n : ℝ) ^ 2 -
              2 * (n : ℝ) *
                (a ^ 2 * (((N : ℝ) - 1) / 2) + dbar * Real.sin θ * fbar / 2) := by ring
        _ = a ^ 2 * (((N : ℝ) - 1) / 2) ^ 2 + a ^ 2 * (n : ℝ) ^ 2 -
              2 * (n : ℝ) * (a * b) := by
            congr 2
            rw [ha_sq, hab]
            field_simp [hrbar.ne']; ring
        _ = a ^ 2 * (((N : ℝ) - 1) / 2) ^ 2 - b ^ 2 + (a * (n : ℝ) - b) ^ 2 := by ring
    rw [hph]; push_cast; ring
  have harg : 2 * Real.pi * Complex.I * (C₁ : ℂ) = (((2 * Real.pi * C₁ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  have hmul :
      (N : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * Complex.I * (C₁ : ℂ)) * S) =
        Complex.exp (((2 * Real.pi * C₁ : ℝ) : ℂ) * Complex.I) * ((N : ℂ)⁻¹ * S) := by
    rw [harg]; ring
  rw [hfactor, hmul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Lipschitz phase bound $|\exp(j 2\pi a) - \exp(j 2\pi b)| \le 2 \pi |a - b|$. -/
theorem norm_exp_two_pi_I_sub_le (a b : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))‖ ≤ 2 * Real.pi * |a - b| := by
  have hfact :
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (b : ℂ)) =
        Complex.exp (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (((2 * Real.pi * (a - b) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have h1 : 2 * Real.pi * Complex.I * (a : ℂ) =
        (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I +
          ((2 * Real.pi * (a - b) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have h2 : 2 * Real.pi * Complex.I * (b : ℂ) =
        (((2 * Real.pi * b : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, h2]
  set w : ℝ := Real.pi * (a - b)
  have h2w : 2 * Real.pi * (a - b) = 2 * w := by dsimp only [w]; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, h2w, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq :
      ‖(Real.cos (2 * w) : ℂ) + (Real.sin (2 * w) : ℂ) * Complex.I - 1‖ ^ 2 =
        (2 * |Real.sin w|) ^ 2 := by
    have hre : ((Real.cos (2 * w) : ℂ) + (Real.sin (2 * w) : ℂ) * Complex.I - 1).re =
        Real.cos (2 * w) - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, Complex.one_re]
      ring
    have him : ((Real.cos (2 * w) : ℂ) + (Real.sin (2 * w) : ℂ) * Complex.I - 1).im =
        Real.sin (2 * w) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add,
        Complex.one_im, sub_zero]
      ring
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.cos_two_mul', Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq w, sq_abs (Real.sin w)]
  have heq : ‖(Real.cos (2 * w) : ℂ) + (Real.sin (2 * w) : ℂ) * Complex.I - 1‖ =
      2 * |Real.sin w| :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa using hsq)
  rw [heq]
  have hsin_le := Real.abs_sin_le_abs (x := w)
  calc 2 * |Real.sin w| ≤ 2 * |w| := by linarith
    _ = 2 * Real.pi * |a - b| := by
        dsimp only [w]
        rw [abs_mul, abs_of_pos Real.pi_pos]; ring

/-- Exact identity $\gamma_1 \gamma_2 = -\bar{f} \bar{L} \sin \theta$ on the physical frequency
and range domain when $\cos \theta \ne 0$. -/
theorem gamma1_mul_gamma2_eq {fbar rbar Lbar θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    gamma1 fbar rbar θ * gamma2 fbar rbar Lbar θ = -fbar * Lbar * Real.sin θ := by
  rw [gamma1_apply, gamma2_apply, Real.tan_eq_sin_div_cos]
  have hmul_sqrt :
      Real.sqrt (2 * rbar / (1 + fbar)) * Real.sqrt ((1 + fbar) / (2 * rbar)) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * rbar / (1 + fbar) * ((1 + fbar) / (2 * rbar)) = 1 by
        field_simp [hrbar.ne', hfbar.ne'],
      Real.sqrt_one]
  calc -(Real.sin θ / Real.cos θ) * fbar * Real.sqrt (2 * rbar / (1 + fbar)) *
        (Lbar * Real.cos θ * Real.sqrt ((1 + fbar) / (2 * rbar)))
      = (-fbar * Lbar * (Real.sin θ / Real.cos θ * Real.cos θ)) *
          (Real.sqrt (2 * rbar / (1 + fbar)) * Real.sqrt ((1 + fbar) / (2 * rbar))) := by ring
    _ = -fbar * Lbar * Real.sin θ := by rw [div_mul_cancel₀ _ hcos, hmul_sqrt, mul_one]

/-- Unit-interval integral representation of $\mathcal{G}(\gamma_1, \gamma_2)$ after factoring out
the constant quadratic phase $\exp\bigl(j \frac{\pi}{2} (\gamma_1 - \gamma_2)^2\bigr)$. -/
theorem fresnelGain_eq_norm_expanded_integral (γ₁ γ₂ : ℝ) :
    fresnelGain γ₁ γ₂ =
      ‖∫ t in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((γ₁ * γ₂ - γ₂ ^ 2) * t + γ₂ ^ 2 * t ^ 2 : ℝ)) : ℂ))‖ := by
  rw [fresnelGain_eq_norm_unit_integral]
  set c₀ : ℝ := (γ₁ - γ₂) ^ 2 / 4
  have hpt : ∀ t : ℝ,
      Complex.exp (((Real.pi / 2 * (2 * γ₂ * t + (γ₁ - γ₂)) ^ 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * c₀ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((((γ₁ * γ₂ - γ₂ ^ 2) * t + γ₂ ^ 2 * t ^ 2 : ℝ)) : ℂ)) := fun t ↦ by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [c₀]
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Explicit $\mathcal{O}(1/N)$ Riemann-sum error bound: for fixed normalized aperture $\bar{L}$,
distance $\bar{r} > 0$, frequency $\bar{f}$ with $1 + \bar{f} > 0$, and non-endfire angle $\theta$
($\cos \theta \ne 0$), setting $\bar{d}_N = \bar{L} / N$ gives
$\bigl|\mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(N, \bar{L}/N, \bar{r}, \theta, \bar{f}) -
\mathcal{G}(\gamma_1, \gamma_2)\bigr| \le
\frac{2 \pi (|\bar{f} \bar{L} \sin \theta| + 4 \gamma_2^2)}{N}$
for every $N \ge 1$. -/
theorem abs_gainNfWbApprox_sub_fresnelGain_le {N : ℕ} (hN : 0 < N)
    {Lbar rbar θ fbar : ℝ} (hcos : Real.cos θ ≠ 0) (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    |gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar -
        fresnelGain (gamma1 fbar rbar θ) (gamma2 fbar rbar Lbar θ)| ≤
      2 * Real.pi * (|fbar * Lbar * Real.sin θ| + 4 * gamma2 fbar rbar Lbar θ ^ 2) / (N : ℝ) := by
  set γ₁ : ℝ := gamma1 fbar rbar θ
  set γ₂ : ℝ := gamma2 fbar rbar Lbar θ
  set β : ℝ := -fbar * Lbar * Real.sin θ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hγ₂_sq : γ₂ ^ 2 = (fbar + 1) * (Lbar ^ 2 / (2 * rbar)) * Real.cos θ ^ 2 := by
    dsimp only [γ₂]
    rw [gamma2_apply, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hfbar.le (by positivity))]
    field_simp [hrbar.ne']; ring
  have hγ₁γ₂ : γ₁ * γ₂ = β := gamma1_mul_gamma2_eq hcos hrbar hfbar
  -- Rewrite gainNfWbApprox by factoring out the n-independent phase γ₂² ((N-1)/(2N))²
  have hdisc :
      gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar =
        ‖((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I *
            (((β * ((k : ℝ) / (N : ℝ)) +
              γ₂ ^ 2 * (((k : ℝ) / (N : ℝ)) ^ 2 -
                ((k : ℝ) / (N : ℝ)) * (((N : ℝ) - 1) / (N : ℝ))) : ℝ)) : ℂ))‖ := by
    rw [gainNfWbApprox_def]
    set C₀ : ℝ := γ₂ ^ 2 * (((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2
    set g : ℕ → ℂ := fun k ↦
      Complex.exp (2 * Real.pi * Complex.I *
        (((β * ((k : ℝ) / (N : ℝ)) +
          γ₂ ^ 2 * (((k : ℝ) / (N : ℝ)) ^ 2 -
            ((k : ℝ) / (N : ℝ)) * (((N : ℝ) - 1) / (N : ℝ))) : ℝ)) : ℂ))
    have hsum :
        (∑ n : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          ((phaseWb (Lbar / (N : ℝ)) θ fbar n +
            phaseNf N (Lbar / (N : ℝ)) rbar θ fbar n : ℝ) : ℂ))) =
          Complex.exp (((2 * Real.pi * C₀ : ℝ) : ℂ) * Complex.I) * ∑ k ∈ Finset.range N, g k := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I *
          ((phaseWb (Lbar / (N : ℝ)) θ fbar k +
            phaseNf N (Lbar / (N : ℝ)) rbar θ fbar k : ℝ) : ℂ))) N,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]
      rw [← Complex.exp_add]
      congr 1
      have hph :
          phaseWb (Lbar / (N : ℝ)) θ fbar k + phaseNf N (Lbar / (N : ℝ)) rbar θ fbar k =
            C₀ + (β * ((k : ℝ) / (N : ℝ)) +
              γ₂ ^ 2 * (((k : ℝ) / (N : ℝ)) ^ 2 -
                ((k : ℝ) / (N : ℝ)) * (((N : ℝ) - 1) / (N : ℝ)))) := by
        dsimp only [C₀, β]
        rw [phaseWb_apply, phaseNf_apply]
        have hnf :
            (fbar + 1) * ((Lbar / (N : ℝ)) ^ 2 / (2 * rbar)) * Real.cos θ ^ 2 *
              ((k : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 =
              γ₂ ^ 2 * ((k : ℝ) / (N : ℝ) - ((N : ℝ) - 1) / (2 * (N : ℝ))) ^ 2 := by
          rw [hγ₂_sq]
          field_simp [hN_ne, hrbar.ne']
        rw [hnf]
        field_simp [hN_ne]
        ring
      rw [hph]; push_cast; ring
    rw [hsum, show (N : ℂ)⁻¹ *
        (Complex.exp (((2 * Real.pi * C₀ : ℝ) : ℂ) * Complex.I) * ∑ k ∈ Finset.range N, g k) =
        Complex.exp (((2 * Real.pi * C₀ : ℝ) : ℂ) * Complex.I) *
          ((N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, g k) by ring,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hdisc, fresnelGain_eq_norm_expanded_integral, hγ₁γ₂]
  set ψd : ℕ → ℝ := fun k ↦
    β * ((k : ℝ) / (N : ℝ)) +
      γ₂ ^ 2 * (((k : ℝ) / (N : ℝ)) ^ 2 - ((k : ℝ) / (N : ℝ)) * (((N : ℝ) - 1) / (N : ℝ)))
  set ψc : ℝ → ℝ := fun t ↦ (β - γ₂ ^ 2) * t + γ₂ ^ 2 * t ^ 2
  set fc_int : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * ((ψc t : ℝ) : ℂ))
  -- Partition ∫₀¹ fc_int(t) dt into N subintervals [k/N, (k+1)/N]
  have hcont_fc : Continuous fc_int := by dsimp only [fc_int, ψc]; fun_prop
  have hpart :
      ∫ t in (0 : ℝ)..1, fc_int t =
        ∑ k ∈ Finset.range N,
          ∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), fc_int t := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fc_int) (μ := volume) (a := fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (n := N)
      (fun k _ ↦ hcont_fc.intervalIntegrable _ _)
    simpa [div_self hN_ne] using hadj.symm
  have hconst_int : ∀ k : ℕ,
      ((N : ℂ)⁻¹) * Complex.exp (2 * Real.pi * Complex.I * ((ψd k : ℝ) : ℂ)) =
        ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          Complex.exp (2 * Real.pi * Complex.I * ((ψd k : ℝ) : ℂ)) := by
    intro k
    rw [intervalIntegral.integral_const, Complex.real_smul]
    congr 1
    push_cast
    field_simp [hN_ne]
    ring
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hsum_eq :
      ((N : ℂ)⁻¹) * ∑ k ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * ((ψd k : ℝ) : ℂ)) =
        ∑ k ∈ Finset.range N,
          ∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
            Complex.exp (2 * Real.pi * Complex.I * ((ψd k : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hconst_int k
  rw [hsum_eq, hpart, ← Finset.sum_sub_distrib]
  set Bnd : ℝ := 2 * Real.pi * (|fbar * Lbar * Real.sin θ| + 4 * γ₂ ^ 2) / (N : ℝ)
  have hsub_le : ∀ k ∈ Finset.range N,
      ‖(∫ _t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)),
          Complex.exp (2 * Real.pi * Complex.I * ((ψd k : ℝ) : ℂ))) -
        (∫ t in ((k : ℝ) / (N : ℝ))..(((k + 1 : ℕ) : ℝ) / (N : ℝ)), fc_int t)‖ ≤
        Bnd / (N : ℝ) := by
    intro k hk
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
    have hab : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      gcongr; exact Nat.le_succ k
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hcont_fc.intervalIntegrable _ _)]
    have hpt_le : ∀ t ∈ Set.uIoc ((k : ℝ) / (N : ℝ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)),
        ‖Complex.exp (2 * Real.pi * Complex.I * ((ψd k : ℝ) : ℂ)) - fc_int t‖ ≤ Bnd := by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1.le
      have ht1 : t ≤ 1 := by
        refine le_trans ht.2 ?_
        rw [div_le_one hN_pos]
        exact_mod_cast hk_le
      have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
      have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 :=
        (div_le_one hN_pos).mpr (by linarith)
      have htk_nonneg : 0 ≤ t - (k : ℝ) / (N : ℝ) := sub_nonneg.mpr ht.1.le
      have htk_le : t - (k : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
        have h2 := ht.2
        push_cast at h2
        linarith [show ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) by
          field_simp [hN_ne]; ring]
      have htk_abs : |t - (k : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
        rw [abs_of_nonneg htk_nonneg]; exact htk_le
      dsimp only [fc_int]
      refine (norm_exp_two_pi_I_sub_le (ψd k) (ψc t)).trans ?_
      dsimp only [Bnd]
      rw [mul_div_assoc]
      gcongr
      -- Bound |ψd k - ψc t| ≤ (|fbar * Lbar * sin θ| + 4 γ₂²) / N
      have hdiff :
          ψd k - ψc t =
            -β * (t - (k : ℝ) / (N : ℝ)) +
              γ₂ ^ 2 * ((k : ℝ) / (N : ℝ) - t) * ((k : ℝ) / (N : ℝ) + t - 1) +
              γ₂ ^ 2 * ((k : ℝ) / (N : ℝ)) / (N : ℝ) := by
        dsimp only [ψd, ψc]
        field_simp [hN_ne]
        ring
      rw [hdiff]
      have habs_beta : |-β| = |fbar * Lbar * Real.sin θ| := by
        dsimp only [β]
        rw [show -(-fbar * Lbar * Real.sin θ) = fbar * Lbar * Real.sin θ by ring]
      have hsum_t : |(k : ℝ) / (N : ℝ) + t - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have ht1_le :
          |-β * (t - (k : ℝ) / (N : ℝ))| ≤ |fbar * Lbar * Real.sin θ| / (N : ℝ) := by
        rw [abs_mul, habs_beta]
        calc |fbar * Lbar * Real.sin θ| * |t - (k : ℝ) / (N : ℝ)|
            ≤ |fbar * Lbar * Real.sin θ| * (1 / (N : ℝ)) := by gcongr
          _ = |fbar * Lbar * Real.sin θ| / (N : ℝ) := mul_one_div _ _
      have ht2_le :
          |γ₂ ^ 2 * ((k : ℝ) / (N : ℝ) - t) * ((k : ℝ) / (N : ℝ) + t - 1)| ≤
            γ₂ ^ 2 / (N : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg γ₂), abs_sub_comm]
        calc γ₂ ^ 2 * |t - (k : ℝ) / (N : ℝ)| * |(k : ℝ) / (N : ℝ) + t - 1|
            ≤ γ₂ ^ 2 * (1 / (N : ℝ)) * 1 := by gcongr
          _ = γ₂ ^ 2 / (N : ℝ) := by ring
      have ht3_le : |γ₂ ^ 2 * ((k : ℝ) / (N : ℝ)) / (N : ℝ)| ≤ γ₂ ^ 2 / (N : ℝ) := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg γ₂), abs_of_nonneg hk0,
          abs_of_pos hN_pos]
        gcongr
        exact mul_le_of_le_one_right (sq_nonneg γ₂) hk1
      have htri :
          |-β * (t - (k : ℝ) / (N : ℝ)) +
              γ₂ ^ 2 * ((k : ℝ) / (N : ℝ) - t) * ((k : ℝ) / (N : ℝ) + t - 1) +
              γ₂ ^ 2 * ((k : ℝ) / (N : ℝ)) / (N : ℝ)| ≤
            |-β * (t - (k : ℝ) / (N : ℝ))| +
              |γ₂ ^ 2 * ((k : ℝ) / (N : ℝ) - t) * ((k : ℝ) / (N : ℝ) + t - 1)| +
              |γ₂ ^ 2 * ((k : ℝ) / (N : ℝ)) / (N : ℝ)| :=
        abs_add_three _ _ _
      have hdiv_sum :
          |fbar * Lbar * Real.sin θ| / (N : ℝ) + γ₂ ^ 2 / (N : ℝ) + γ₂ ^ 2 / (N : ℝ) ≤
            (|fbar * Lbar * Real.sin θ| + 4 * γ₂ ^ 2) / (N : ℝ) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg γ₂]) hN_pos.le
      linarith [htri, ht1_le, ht2_le, ht3_le, hdiv_sum]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt_le).trans ?_
    have hlen : |(((k + 1 : ℕ) : ℝ) / (N : ℝ)) - (k : ℝ) / (N : ℝ)| = 1 / (N : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      push_cast; field_simp [hN_ne]; ring
    rw [hlen, mul_one_div]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.range N, ‖_‖
      ≤ ∑ _k ∈ Finset.range N, Bnd / (N : ℝ) := Finset.sum_le_sum hsub_le
    _ = (N : ℝ) * (Bnd / (N : ℝ)) := by simp
    _ = Bnd := mul_div_cancel₀ _ hN_ne

/-- Fixed-aperture continuum limit: for fixed normalized aperture $\bar{L}$, distance $\bar{r} > 0$,
frequency $\bar{f}$ with $1 + \bar{f} > 0$, and non-endfire angle $\cos \theta \ne 0$,
$\lim_{N \to \infty} \mu_{\mathrm{nf,wb}}^{\mathrm{approx}}(N, \bar{L}/N, \bar{r}, \theta, \bar{f})
= \mathcal{G}(\gamma_1, \gamma_2)$. -/
theorem tendsto_gainNfWbApprox_fresnelGain {Lbar rbar θ fbar : ℝ}
    (hcos : Real.cos θ ≠ 0) (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    Tendsto (fun N : ℕ ↦ gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar) atTop
      (𝓝 (fresnelGain (gamma1 fbar rbar θ) (gamma2 fbar rbar Lbar θ))) := by
  set C : ℝ := 2 * Real.pi * (|fbar * Lbar * Real.sin θ| + 4 * gamma2 fbar rbar Lbar θ ^ 2)
  have hzero : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hzero ε hε), eventually_gt_atTop 0] with N hN_eps hN_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (by dsimp only [C]; positivity) (Nat.cast_nonneg N))] at hN_eps
  rw [Real.dist_eq]
  exact (abs_gainNfWbApprox_sub_fresnelGain_le hN_pos hcos hrbar hfbar).trans_lt hN_eps

/-- Asymptotic $\mathcal{O}(1/N)$ convergence rate of the finite-$N$ Fresnel beamforming gain to
$\mathcal{G}(\gamma_1, \gamma_2)$ under fixed normalized aperture $\bar{d}_N = \bar{L} / N$ and
$\cos \theta \ne 0$. -/
theorem gainNfWbApprox_sub_fresnelGain_isBigO {Lbar rbar θ fbar : ℝ}
    (hcos : Real.cos θ ≠ 0) (hrbar : 0 < rbar) (hfbar : 0 < 1 + fbar) :
    (fun N : ℕ ↦
        gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar -
          fresnelGain (gamma1 fbar rbar θ) (gamma2 fbar rbar Lbar θ)) =O[atTop]
      (fun N : ℕ ↦ 1 / (N : ℝ)) := by
  set C : ℝ := 2 * Real.pi * (|fbar * Lbar * Real.sin θ| + 4 * gamma2 fbar rbar Lbar θ ^ 2)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos)]
  calc |gainNfWbApprox N (Lbar / (N : ℝ)) rbar θ fbar -
          fresnelGain (gamma1 fbar rbar θ) (gamma2 fbar rbar Lbar θ)|
      ≤ C / (N : ℝ) := abs_gainNfWbApprox_sub_fresnelGain_le hN hcos hrbar hfbar
    _ = C * (1 / (N : ℝ)) := by ring
    _ ≤ (C + 1) * (1 / (N : ℝ)) := by gcongr; linarith

end Papers.arxiv_2206_14323
