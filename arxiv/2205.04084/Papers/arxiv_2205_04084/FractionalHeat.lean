module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debajyoti Choudhuri, "A quick sneak-peek at the $s$-fractional Laplacian operator",
arXiv:2205.04084, https://arxiv.org/abs/2205.04084. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.FractionalEvolution.FujitaExponent
public import Papers.arxiv_2205_04084.Definition

import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Fractional Heat Equation, Poisson Kernel, Decay Dichotomy, and Fourier Errata

Formalization of Section 3, Surprise 2 (`\eqref{heat}`, lines 169–176) of Debajyoti Choudhuri,
*A quick sneak-peek at the $s$-fractional Laplacian operator* (`arXiv:2205.04084`):

1. **Cauchy / Poisson heat kernel (`s = 1 / 2`)**: defines
   `poissonHeatKernel t x = t / (π * (t ^ 2 + x ^ 2))`, identifies it with both
   `TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (1 / 2) t x` and the 1D Fourier
   fractional heat kernel `FractionalEvolution.fractionalHeatKernel 1 (1 / 2) t x` via
   `TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs`.
2. **Classical fractional heat PDE `\eqref{heat}`**: computes the time derivative `∂_t u` and
   spatial half-Laplacian `(-Δ)^{1/2} u` (both `fracLaplacian1D` and `fracLaplacianPV`) to verify
   `∂_t u = -(-Δ)^{1/2} u` on `ℝ × (0, ∞)`.
3. **Unit mass and Dirac delta initial condition**: establishes `∫ x, poissonHeatKernel t x = 1`
   for `t > 0` and approximate-identity convergence `(poissonHeatKernel t * φ)(0) → φ(0)` as
   `t → 0⁺` for every bounded continuous `φ : ℝ → ℝ`.
4. **Polynomial vs. exponential tail decay**: contrasts the inverse-quadratic tail
   `x ^ 2 * poissonHeatKernel 1 x → π⁻¹` (causing `exp(c |x|) * poissonHeatKernel 1 x → +∞`
   for every `c > 0`) with the super-exponential Gaussian decay of the classical heat kernel
   `exp(c |x|) * fractionalHeatKernel 1 1 1 (WithLp.toLp 2 (fun _ ↦ x)) → 0`.
5. **Erratum witnesses for line 176**: refutes the printed integrand `exp (i ξ x) exp |ξ|` by
   proving non-integrability for every `x : ℝ`, evaluates the corrected two-sided exponential
   Fourier integral `∫ ξ, exp (i ξ x) exp (-|ξ|) = 2 / (1 + x ^ 2)`, and records that its total
   spatial integral is `2 * π ≠ 1`, documenting the omitted `(2 * π)⁻¹` Fourier inversion factor.

## Main declarations

* `Papers.arxiv_2205_04084.poissonHeatKernel`, `Papers.arxiv_2205_04084.poissonHeatKernel_def`,
  `Papers.arxiv_2205_04084.poissonHeatKernel_pos`,
  `Papers.arxiv_2205_04084.poissonHeatKernel_nonneg`,
  `Papers.arxiv_2205_04084.poissonHeatKernel_neg`,
  `Papers.arxiv_2205_04084.poissonHeatKernel_eq_fracPoissonKernel`,
  `Papers.arxiv_2205_04084.fractionalHeatKernel_one_half_eq_poissonHeatKernel`: Cauchy / Poisson
  heat
  kernel for `s = 1 / 2`, basic API, and Fourier heat kernel identification.
* `Papers.arxiv_2205_04084.hasDerivAt_poissonHeatKernel_time`,
  `Papers.arxiv_2205_04084.halfLaplacian1D_poissonHeatKernel`,
  `Papers.arxiv_2205_04084.fracLaplacian1D_poissonHeatKernel`,
  `Papers.arxiv_2205_04084.fracLaplacianPV_poissonHeatKernel`,
  `Papers.arxiv_2205_04084.hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacian1D`,
  `Papers.arxiv_2205_04084.hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacianPV`: exact time
  derivative, half-Laplacian evaluations, and fractional heat PDE verification.
* `Papers.arxiv_2205_04084.integrable_poissonHeatKernel`,
  `Papers.arxiv_2205_04084.integral_poissonHeatKernel`,
  `Papers.arxiv_2205_04084.integrable_poissonHeatKernel_mul`,
  `Papers.arxiv_2205_04084.tendsto_integral_poissonHeatKernel_mul`: mass-one normalization and
  approximate-identity convergence to the Dirac delta initial condition as `t → 0⁺`.
* `Papers.arxiv_2205_04084.tendsto_sq_mul_poissonHeatKernel`,
  `Papers.arxiv_2205_04084.tendsto_exp_mul_fractionalHeatKernel_one_atTop`,
  `Papers.arxiv_2205_04084.tendsto_exp_mul_poissonHeatKernel_atTop`: polynomial decay rate `π⁻¹ /
  x²`
  versus Gaussian decay of the classical heat kernel.
* `Papers.arxiv_2205_04084.not_integrable_cexp_mul_exp_abs`,
  `Papers.arxiv_2205_04084.integral_cexp_mul_exp_neg_abs`,
  `Papers.arxiv_2205_04084.integral_two_div_one_add_sq`,
  `Papers.arxiv_2205_04084.integral_two_div_one_add_sq_ne_one`,
  `Papers.arxiv_2205_04084.inv_two_pi_mul_integral_cexp_mul_exp_neg_abs`: line 176 Fourier
  integral
  erratum witnesses.

## Source correspondence

* `notes_on_fractional_Laplacian.tex`, Section 3, Surprise 2
  (`\label{heat}`, lines 169–176):
  - Fractional heat kernel (`s = 1 / 2`): `Papers.arxiv_2205_04084.poissonHeatKernel`,
    `Papers.arxiv_2205_04084.poissonHeatKernel_eq_fracPoissonKernel`,
    `Papers.arxiv_2205_04084.fractionalHeatKernel_one_half_eq_poissonHeatKernel`.
  - PDE `\partial_t u = -(-\Delta)^{1/2} u` on `\mathbb{R} \times (0, \infty)`:
    `Papers.arxiv_2205_04084.hasDerivAt_poissonHeatKernel_time`,
    `Papers.arxiv_2205_04084.fracLaplacian1D_poissonHeatKernel`,
    `Papers.arxiv_2205_04084.fracLaplacianPV_poissonHeatKernel`,
    `Papers.arxiv_2205_04084.hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacian1D`,
    `Papers.arxiv_2205_04084.hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacianPV`.
  - Initial condition `u(\cdot, 0) = \delta_0`:
    `Papers.arxiv_2205_04084.integral_poissonHeatKernel`,
    `Papers.arxiv_2205_04084.tendsto_integral_poissonHeatKernel_mul`.
  - Polynomial vs. exponential decay (lines 169, 176):
    `Papers.arxiv_2205_04084.tendsto_sq_mul_poissonHeatKernel`,
    `Papers.arxiv_2205_04084.tendsto_exp_mul_fractionalHeatKernel_one_atTop`,
    `Papers.arxiv_2205_04084.tendsto_exp_mul_poissonHeatKernel_atTop`.
  - Line 176 Fourier inversion erratum witnesses:
    `Papers.arxiv_2205_04084.not_integrable_cexp_mul_exp_abs`,
    `Papers.arxiv_2205_04084.integral_cexp_mul_exp_neg_abs`,
    `Papers.arxiv_2205_04084.integral_two_div_one_add_sq`,
    `Papers.arxiv_2205_04084.integral_two_div_one_add_sq_ne_one`,
    `Papers.arxiv_2205_04084.inv_two_pi_mul_integral_cexp_mul_exp_neg_abs`.

## Formalization Notes

* Line 176 prints `u(x, 1) = \mathfrak{F}^{-1}(e^{-|\xi|}) = \int_{\mathbb{R}} e^{i \xi \cdot x}
  e^{|\xi|} \, d\xi = \frac{2}{1 + |x|^2}`, which has two discrepancies:
  1. The printed integrand `e^{i \xi x} e^{|\xi|}` has a positive exponent `+|\xi|` and is not
     Lebesgue integrable for any `x : ℝ` (`not_integrable_cexp_mul_exp_abs`); replacing `e^{|\xi|}`
     by `e^{-|\xi|}` yields `2 / (1 + x ^ 2)` (`integral_cexp_mul_exp_neg_abs`).
  2. Evaluating `∫ ξ, e^{i ξ x} e^{-|\xi|} d\xi = 2 / (1 + x ^ 2)` omits the `(2 * π)⁻¹`
     normalization factor of the angular-frequency inverse Fourier transform, giving total mass
     `2 * π ≠ 1` (`integral_two_div_one_add_sq`, `integral_two_div_one_add_sq_ne_one`), whereas the
     normalized fundamental solution at `t = 1` is `poissonHeatKernel 1 x = 1 / (π * (1 + x ^ 2))`
     of mass `1` (`inv_two_pi_mul_integral_cexp_mul_exp_neg_abs`, `integral_poissonHeatKernel`).
-/

@[expose] public section

noncomputable section


namespace Papers.arxiv_2205_04084

open Filter MeasureTheory Set FractionalEvolution
open scoped Real Topology

section PoissonHeatKernel

/-- The 1D Cauchy / Poisson heat kernel `u(x, t) = t / (π * (t ^ 2 + x ^ 2))` solving the
half-order fractional heat equation `∂_t u = -(-Δ)^{1/2} u` with Dirac delta initial datum. -/
def poissonHeatKernel (t x : ℝ) : ℝ :=
  t / (Real.pi * (t ^ 2 + x ^ 2))

/-- Definitional formula for `poissonHeatKernel`. -/
theorem poissonHeatKernel_def (t x : ℝ) :
    poissonHeatKernel t x = t / (Real.pi * (t ^ 2 + x ^ 2)) :=
  rfl

/-- Strict positivity of `poissonHeatKernel t x` for `t > 0`. -/
theorem poissonHeatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < poissonHeatKernel t x := by
  rw [poissonHeatKernel_def]
  positivity

/-- Nonnegativity of `poissonHeatKernel t x` for `t ≥ 0`. -/
theorem poissonHeatKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ poissonHeatKernel t x := by
  rw [poissonHeatKernel_def]
  positivity

/-- Spatial evenness `poissonHeatKernel t (-x) = poissonHeatKernel t x`. -/
@[simp]
theorem poissonHeatKernel_neg (t x : ℝ) :
    poissonHeatKernel t (-x) = poissonHeatKernel t x := by
  simp [poissonHeatKernel_def]

/-- Vanishing of `poissonHeatKernel 0 x`. -/
@[simp]
theorem poissonHeatKernel_zero_left (x : ℝ) :
    poissonHeatKernel 0 x = 0 := by
  simp [poissonHeatKernel_def]

/-- Continuity of `x ↦ poissonHeatKernel t x` for `t > 0`. -/
theorem continuous_poissonHeatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (poissonHeatKernel t) := by
  rw [funext (poissonHeatKernel_def t)]
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_pow 2)))
    fun x ↦ by positivity

/-- Pointwise upper bound `poissonHeatKernel t x ≤ (π * t)⁻¹` for `t > 0`. -/
theorem poissonHeatKernel_le_inv_pi_mul {t : ℝ} (ht : 0 < t) (x : ℝ) :
    poissonHeatKernel t x ≤ (Real.pi * t)⁻¹ := by
  rw [poissonHeatKernel_def, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos, sq_nonneg x]

/-- Exact identification of `poissonHeatKernel t x` with the 1D half-order fractional Poisson
kernel `TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (1 / 2) t x`. -/
theorem poissonHeatKernel_eq_fracPoissonKernel (t x : ℝ) :
    poissonHeatKernel t x = TauCeti.RealFracSobolev.fracPoissonKernel (E := ℝ) (1 / 2) t x := by
  rw [poissonHeatKernel_def, TauCeti.RealFracSobolev.fracPoissonKernel_def,
    Module.finrank_self, Nat.cast_one,
    show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
    TauCeti.RealFracSobolev.fracPoissonConst_one_half_one,
    show 2 * (2 : ℝ)⁻¹ = 1 by norm_num,
    show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    Real.rpow_one, Real.rpow_one, Real.norm_eq_abs, sq_abs]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, add_comm (x ^ 2) (t ^ 2)]
  ring

/-- For `t > 0` and `x : EuclideanSpace ℝ (Fin 1)`, the Fourier-transform fractional heat kernel
`fractionalHeatKernel 1 (1 / 2) t x` equals `poissonHeatKernel t (x 0)`. -/
theorem fractionalHeatKernel_one_half_eq_poissonHeatKernel {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    fractionalHeatKernel 1 (1 / 2) t x = poissonHeatKernel t (x 0) := by
  let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he_norm : ∀ u : ℝ, ‖e u‖ = |u| := fun u ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [e, MeasurableEquiv.toLp_apply, MeasurableEquiv.funUnique_symm_apply, Real.norm_eq_abs,
      Real.sqrt_sq_eq_abs]
  have he_inner : ∀ u : ℝ, inner ℝ x (e u) = x 0 * u := fun u ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [e, MeasurableEquiv.toLp_apply, MeasurableEquiv.funUnique_symm_apply, RCLike.inner_apply,
      mul_comm]
  rw [fractionalHeatKernel_def, ← he.integral_comp' (f := e)]
  have hintegrand :
      (fun u : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ x (e u) : ℂ)) *
          (fractionalHeatSymbol 1 (1 / 2) t (e u) : ℂ)) =
        fun u : ℝ ↦
          Complex.exp (((2 * Real.pi * x 0 : ℝ) : ℂ) * (u : ℂ) * Complex.I) *
            (Real.exp (-(2 * Real.pi * t * |u|)) : ℂ) := by
    ext u
    rw [he_inner u, fractionalHeatSymbol_apply, he_norm u,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    congr 2
    · push_cast; ring
    · congr 1; ring
  rw [hintegrand, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs (a := 2 * Real.pi * t)
      (by positivity) (2 * Real.pi * x 0), Complex.ofReal_re, poissonHeatKernel_def]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_ne : t ^ 2 + x 0 ^ 2 ≠ 0 := by positivity
  field_simp [hpi_ne, hden_ne]

end PoissonHeatKernel

section HeatPDE

/-- Time derivative of the Cauchy / Poisson heat kernel for `t > 0`:
`∂_t poissonHeatKernel t x = (x ^ 2 - t ^ 2) / (π * (t ^ 2 + x ^ 2) ^ 2)`. -/
theorem hasDerivAt_poissonHeatKernel_time {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ poissonHeatKernel τ x)
      ((x ^ 2 - t ^ 2) / (Real.pi * (t ^ 2 + x ^ 2) ^ 2)) t := by
  have hden : HasDerivAt (fun τ : ℝ ↦ Real.pi * (τ ^ 2 + x ^ 2)) (Real.pi * (2 * t)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 + x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).add_const (x ^ 2)
    exact h1.const_mul Real.pi
  have hden_ne : Real.pi * (t ^ 2 + x ^ 2) ≠ 0 := by positivity
  have hdiv := (hasDerivAt_id' t).div hden hden_ne
  refine hdiv.congr_deriv ?_
  field_simp [Real.pi_ne_zero, (by positivity : t ^ 2 + x ^ 2 ≠ 0)]
  ring_nf

/-- Global integrability of `secondDiffKernel1D (poissonHeatKernel t) x` on `ℝ` for `t > 0`. -/
theorem integrable_secondDiffKernel1D_poissonHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (secondDiffKernel1D (poissonHeatKernel t) x) := by
  have hint_base : Integrable (secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) (x / t)) :=
    (integrable_secondDiffKernel1D_iff_integrableOn_Ioi _ (x / t)).mpr
      (integrableOn_secondDiffKernel1D_inv_one_add_sq (x / t))
  have hint_rescaled :
      Integrable (secondDiffKernel1D (fun y : ℝ ↦ (1 + (y / t) ^ 2)⁻¹) x) := by
    have heq :
        secondDiffKernel1D (fun y : ℝ ↦ (1 + (y / t) ^ 2)⁻¹) x =
          fun s : ℝ ↦ (t ^ 2)⁻¹ * secondDiffKernel1D (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) (x / t)
            (t⁻¹ * s) :=
      funext fun s ↦ secondDiffKernel1D_rescale ht.ne' (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) x s
    rw [heq]
    exact (hint_base.comp_mul_left' (inv_ne_zero ht.ne')).const_mul (t ^ 2)⁻¹
  have hfun :
      poissonHeatKernel t = fun y : ℝ ↦ (Real.pi * t)⁻¹ * (1 + (y / t) ^ 2)⁻¹ := by
    ext y
    rw [poissonHeatKernel_def]
    field_simp [Real.pi_ne_zero, ht.ne', (by positivity : t ^ 2 + y ^ 2 ≠ 0)]
  rw [hfun]
  have heq2 :
      secondDiffKernel1D (fun y : ℝ ↦ (Real.pi * t)⁻¹ * (1 + (y / t) ^ 2)⁻¹) x =
        fun s : ℝ ↦ (Real.pi * t)⁻¹ *
          secondDiffKernel1D (fun y : ℝ ↦ (1 + (y / t) ^ 2)⁻¹) x s :=
    funext fun s ↦ secondDiffKernel1D_smul (Real.pi * t)⁻¹ _ x s
  rw [heq2]
  exact hint_rescaled.const_mul (Real.pi * t)⁻¹

/-- Exact evaluation of the unnormalized 1D half-Laplacian on `poissonHeatKernel t` for `t > 0`:
`halfLaplacian1D (poissonHeatKernel t) x = (x ^ 2 - t ^ 2) / (t ^ 2 + x ^ 2) ^ 2`. -/
theorem halfLaplacian1D_poissonHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    halfLaplacian1D (poissonHeatKernel t) x = (x ^ 2 - t ^ 2) / (t ^ 2 + x ^ 2) ^ 2 := by
  have hfun :
      poissonHeatKernel t = fun y : ℝ ↦ (Real.pi * t)⁻¹ * (t ^ 2 / (t ^ 2 + y ^ 2)) := by
    ext y
    rw [poissonHeatKernel_def]
    field_simp [Real.pi_ne_zero, ht.ne', (by positivity : t ^ 2 + y ^ 2 ≠ 0)]
  rw [hfun, halfLaplacian1D_smul, halfLaplacian1D_rescaled_inv_sq ht x]
  field_simp [Real.pi_ne_zero, ht.ne', (by positivity : t ^ 2 + x ^ 2 ≠ 0)]

/-- Exact evaluation of `fracLaplacian1D (1 / 2)` on `poissonHeatKernel t` for `t > 0`:
`fracLaplacian1D (1 / 2) (poissonHeatKernel t) x = (t ^ 2 - x ^ 2) / (π * (t ^ 2 + x ^ 2) ^ 2)`. -/
theorem fracLaplacian1D_poissonHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    fracLaplacian1D (1 / 2) (poissonHeatKernel t) x =
      (t ^ 2 - x ^ 2) / (Real.pi * (t ^ 2 + x ^ 2) ^ 2) := by
  have hbridge :=
    halfLaplacian1D_eq_neg_pi_mul_fracLaplacian1D
      (integrable_secondDiffKernel1D_poissonHeatKernel ht x)
  rw [halfLaplacian1D_poissonHeatKernel ht x] at hbridge
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : t ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hden] at hbridge ⊢
  linarith

/-- Exact evaluation of the principal-value fractional Laplacian `fracLaplacianPV` on
`poissonHeatKernel t` for `t > 0`:
`fracLaplacianPV (1 / 2) (poissonHeatKernel t) x = (t ^ 2 - x ^ 2) / (π * (t ^ 2 + x ^ 2) ^ 2)`. -/
theorem fracLaplacianPV_poissonHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    fracLaplacianPV (1 / 2) (poissonHeatKernel t) x =
      (t ^ 2 - x ^ 2) / (Real.pi * (t ^ 2 + x ^ 2) ^ 2) := by
  have hu_cont : ContDiff ℝ 2 (poissonHeatKernel t) := by
    rw [funext (poissonHeatKernel_def t)]
    exact contDiff_const.div
      (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2)))
      fun y ↦ by positivity
  have hu_meas : AEStronglyMeasurable (poissonHeatKernel t) volume :=
    hu_cont.continuous.aestronglyMeasurable
  have hu_bdd : ∀ y : ℝ, |poissonHeatKernel t y| ≤ (Real.pi * t)⁻¹ := fun y ↦ by
    rw [abs_of_pos (poissonHeatKernel_pos ht y)]
    exact poissonHeatKernel_le_inv_pi_mul ht y
  rw [fracLaplacianPV_eq_fracLaplacianPointwise_of_contDiff
      (by norm_num) (by norm_num) hu_meas hu_bdd hu_cont.contDiffAt,
    ← fracLaplacian1D_eq_fracLaplacianPointwise (by norm_num) (by norm_num),
    fracLaplacian1D_poissonHeatKernel ht x]

/-- The Cauchy / Poisson heat kernel `poissonHeatKernel t x` solves the classical 1D half-order
fractional heat equation `∂_t u = -(-Δ)^{1/2} u` on `ℝ × (0, ∞)`. -/
theorem hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacian1D {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ poissonHeatKernel τ x)
      (-fracLaplacian1D (1 / 2) (poissonHeatKernel t) x) t := by
  rw [fracLaplacian1D_poissonHeatKernel ht x]
  convert hasDerivAt_poissonHeatKernel_time ht x using 1
  ring

/-- Principal-value formulation of the half-order fractional heat equation
`∂_t u = -(-Δ)^{1/2}_{PV} u` for `poissonHeatKernel` on `ℝ × (0, ∞)`. -/
theorem hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacianPV {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ poissonHeatKernel τ x)
      (-fracLaplacianPV (1 / 2) (poissonHeatKernel t) x) t := by
  rw [fracLaplacianPV_poissonHeatKernel ht x]
  convert hasDerivAt_poissonHeatKernel_time ht x using 1
  ring

end HeatPDE

section MassAndDiracInitial

/-- Integrability of `poissonHeatKernel t` on `ℝ` for every `t > 0`. -/
theorem integrable_poissonHeatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (poissonHeatKernel t) := by
  have hfun :
      poissonHeatKernel t = fun x : ℝ ↦ (Real.pi * t)⁻¹ * (1 + (t⁻¹ * x) ^ 2)⁻¹ := by
    ext x
    rw [poissonHeatKernel_def]
    field_simp [Real.pi_ne_zero, ht.ne', (by positivity : t ^ 2 + x ^ 2 ≠ 0)]
  rw [hfun]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero ht.ne')).const_mul (Real.pi * t)⁻¹

/-- Unit mass of the Cauchy / Poisson heat kernel: `∫ x, poissonHeatKernel t x = 1` for all
`t > 0`. -/
theorem integral_poissonHeatKernel {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, poissonHeatKernel t x = 1 := by
  simp_rw [poissonHeatKernel_eq_fracPoissonKernel t]
  exact TauCeti.RealFracSobolev.integral_fracPoissonKernel (E := ℝ) (by norm_num) ht

/-- Integrability of `x ↦ poissonHeatKernel t x * φ x` for `t > 0` and bounded continuous
`φ : ℝ → ℝ`. -/
theorem integrable_poissonHeatKernel_mul {t : ℝ} (ht : 0 < t) {φ : ℝ → ℝ}
    (hφCont : Continuous φ) {M : ℝ} (hφBdd : ∀ x : ℝ, |φ x| ≤ M) :
    Integrable (fun x : ℝ ↦ poissonHeatKernel t x * φ x) := by
  refine ((integrable_poissonHeatKernel ht).mul_const M).mono'
    ((continuous_poissonHeatKernel ht).aestronglyMeasurable.mul hφCont.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonHeatKernel_pos ht x)]
  exact mul_le_mul_of_nonneg_left (hφBdd x) (poissonHeatKernel_pos ht x).le

/-- Dirac delta initial condition `u(·, 0) = δ_0`: for every bounded continuous `φ : ℝ → ℝ`,
`∫ x, poissonHeatKernel t x * φ x → φ 0` as `t → 0⁺`. -/
theorem tendsto_integral_poissonHeatKernel_mul {φ : ℝ → ℝ} (hφCont : Continuous φ)
    {M : ℝ} (hφBdd : ∀ x : ℝ, |φ x| ≤ M) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, poissonHeatKernel t x * φ x) (𝓝[>] 0) (𝓝 (φ 0)) := by
  have hscale :
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∫ x : ℝ, poissonHeatKernel t x * φ x) =
          ∫ y : ℝ, poissonHeatKernel 1 y * φ (t * y) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hcomp :=
      Measure.integral_comp_mul_left (fun x : ℝ ↦ poissonHeatKernel t x * φ x) t
    have hrewrite :
        (fun y : ℝ ↦ poissonHeatKernel 1 y * φ (t * y)) =
          fun y : ℝ ↦ t * (poissonHeatKernel t (t * y) * φ (t * y)) := by
      ext y
      rw [poissonHeatKernel_def, poissonHeatKernel_def]
      field_simp [Real.pi_ne_zero, ht.ne', (by positivity : 1 + y ^ 2 ≠ 0)]
    rw [hrewrite, integral_const_mul, hcomp, smul_eq_mul, abs_inv, abs_of_pos ht,
      mul_inv_cancel_left₀ ht.ne']
  have htend_scaled :
      Tendsto (fun t : ℝ ↦ ∫ y : ℝ, poissonHeatKernel 1 y * φ (t * y)) (𝓝[>] 0)
        (𝓝 (∫ y : ℝ, poissonHeatKernel 1 y * φ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ poissonHeatKernel 1 y * M)
      (Eventually.of_forall fun t ↦
        ((continuous_poissonHeatKernel zero_lt_one).mul
          (hφCont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ .of_forall fun y ↦ ?_)
      ((integrable_poissonHeatKernel zero_lt_one).mul_const M)
      (.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonHeatKernel_pos zero_lt_one y)]
      exact mul_le_mul_of_nonneg_left (hφBdd (t * y))
        (poissonHeatKernel_pos zero_lt_one y).le
    · have h0 : Tendsto (fun t : ℝ ↦ t * y) (𝓝[>] 0) (𝓝 (0 * y)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h0
      exact tendsto_const_nhds.mul (hφCont.continuousAt.tendsto.comp h0)
  have hlim_val : ∫ y : ℝ, poissonHeatKernel 1 y * φ 0 = φ 0 := by
    rw [integral_mul_const, integral_poissonHeatKernel zero_lt_one, one_mul]
  rw [hlim_val] at htend_scaled
  exact htend_scaled.congr' (hscale.mono fun _ h ↦ h.symm)

end MassAndDiracInitial

section PolynomialVsExponentialDecay

/-- Exact inverse-quadratic spatial tail asymptotics of the half-order fractional heat kernel at
`t = 1`: `x ^ 2 * poissonHeatKernel 1 x → π⁻¹` as `x → +∞`. -/
theorem tendsto_sq_mul_poissonHeatKernel :
    Tendsto (fun x : ℝ ↦ x ^ 2 * poissonHeatKernel 1 x) atTop (𝓝 Real.pi⁻¹) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.pi⁻¹ * (1 + (x⁻¹) ^ 2)⁻¹) atTop (𝓝 Real.pi⁻¹) := by
    have hden : Tendsto (fun x : ℝ ↦ 1 + (x⁻¹) ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)
    simpa using tendsto_const_nhds.mul (hden.inv₀ (by norm_num))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [poissonHeatKernel_def]
  have hden1 : 1 ^ 2 + x ^ 2 ≠ 0 := by positivity
  have hden2 : 1 + (x⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hx.ne', hden1, hden2]
  ring

/-- For every `c : ℝ` (and in particular every `c > 0`), the classical heat kernel (`α = 1`) at
`t = 1` decays faster than `e^{-c |x|}`:
`exp (c * |x|) * fractionalHeatKernel 1 1 1 (WithLp.toLp 2 (fun _ ↦ x)) → 0` as `x → +∞`. -/
theorem tendsto_exp_mul_fractionalHeatKernel_one_atTop (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.exp (c * |x|) *
      fractionalHeatKernel 1 1 1 (WithLp.toLp 2 (fun _ ↦ x))) atTop (𝓝 0) := by
  have hexp_bot : Tendsto (fun x : ℝ ↦ c * x - x ^ 2 / 4) atTop atBot := by
    have hsub : Tendsto (fun x : ℝ ↦ x / 4 - c) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4)).atTop_add
          (tendsto_const_nhds (x := -c))
    have hmul : Tendsto (fun x : ℝ ↦ x * (x / 4 - c)) atTop atTop :=
      tendsto_id.atTop_mul_atTop₀ hsub
    have hneg : Tendsto (fun x : ℝ ↦ -(x * (x / 4 - c))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun x ↦ ?_
    ring
  have hlim :
      Tendsto (fun x : ℝ ↦ (4 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (c * x - x ^ 2 / 4))
        atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_const_nhds (x := (4 * Real.pi) ^ (-(1 : ℝ) / 2))).mul
        (Real.tendsto_exp_atBot.comp hexp_bot)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [fractionalHeatKernel_one_eq_gaussian 1 zero_lt_one]
  have hnorm_sq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ ^ 2 = x ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, abs_of_nonneg hx, Nat.cast_one, mul_one, mul_one, mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Polynomial tail dominance over exponential decay: for every `c > 0`,
`exp (c * |x|) * poissonHeatKernel 1 x → +∞` as `x → +∞`. -/
theorem tendsto_exp_mul_poissonHeatKernel_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.exp (c * |x|) * poissonHeatKernel 1 x) atTop atTop := by
  have hlim :
      Tendsto (fun x : ℝ ↦ (Real.exp (c * x) / x ^ (2 : ℝ)) * (x ^ 2 * poissonHeatKernel 1 x))
        atTop atTop :=
    Filter.Tendsto.atTop_mul_pos (by positivity : (0 : ℝ) < Real.pi⁻¹)
      (tendsto_exp_mul_div_rpow_atTop 2 c hc) tendsto_sq_mul_poissonHeatKernel
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [abs_of_pos hx, Real.rpow_two]
  field_simp [hx.ne']

end PolynomialVsExponentialDecay

section Line176Errata

/-- Refutation of the integrand printed on line 176: for every `x : ℝ`,
`ξ ↦ exp (i * ξ * x) * exp |ξ|` is not Lebesgue integrable on `ℝ`. -/
theorem not_integrable_cexp_mul_exp_abs (x : ℝ) :
    ¬ Integrable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (Real.exp |ξ| : ℂ)) := by
  intro h
  have hIoi : IntegrableOn (fun ξ : ℝ ↦ Real.exp (1 * ξ)) (Ioi 0) := by
    refine h.norm.integrableOn.congr_fun (fun ξ (hξ : 0 < ξ) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hunit : ‖Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show Complex.I * (ξ : ℂ) * (x : ℂ) = (((ξ * x : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul, abs_of_pos hξ, one_mul]
  have hlt : (1 : ℝ) < 0 := TauCeti.integrableOn_exp_mul_Ioi_iff.mp hIoi
  norm_num at hlt

/-- Exact evaluation of the corrected two-sided exponential oscillatory integral for line 176:
`∫ ξ, exp (i * ξ * x) * exp (-|ξ|) = 2 / (1 + x ^ 2)` for every `x : ℝ`. -/
theorem integral_cexp_mul_exp_neg_abs (x : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (Real.exp (-|ξ|) : ℂ)) =
      ((2 / (1 + x ^ 2) : ℝ) : ℂ) := by
  have heq :
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * (Real.exp (-|ξ|) : ℂ)) =
        fun ξ : ℝ ↦ Complex.exp ((x : ℂ) * ξ * Complex.I) * (Real.exp (-(1 * |ξ|)) : ℂ) := by
    ext ξ
    rw [one_mul]
    congr 2
    ring
  rw [heq, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs zero_lt_one x]
  norm_num

/-- Total spatial mass of the unnormalized Lorentzian `x ↦ 2 / (1 + x ^ 2)` from line 176:
`∫ x, 2 / (1 + x ^ 2) = 2 * π`. -/
theorem integral_two_div_one_add_sq :
    ∫ x : ℝ, (2 : ℝ) / (1 + x ^ 2) = 2 * Real.pi := by
  have heq : (fun x : ℝ ↦ (2 : ℝ) / (1 + x ^ 2)) = fun x : ℝ ↦ 2 * (1 + x ^ 2)⁻¹ :=
    funext fun x ↦ div_eq_mul_inv 2 (1 + x ^ 2)
  rw [heq, integral_const_mul, integral_univ_inv_one_add_sq]

/-- The total spatial mass of `x ↦ 2 / (1 + x ^ 2)` is `2 * π ≠ 1`, witnessing the missing
`(2 * π)⁻¹` Fourier inversion factor on line 176. -/
theorem integral_two_div_one_add_sq_ne_one :
    ∫ x : ℝ, (2 : ℝ) / (1 + x ^ 2) ≠ 1 := by
  rw [integral_two_div_one_add_sq]
  linarith [Real.two_le_pi]

/-- Restoring the `(2 * π)⁻¹` inverse Fourier normalization factor recovers the unit-mass Cauchy /
Poisson heat kernel `poissonHeatKernel 1 x` from the corrected exponential oscillatory integral. -/
theorem inv_two_pi_mul_integral_cexp_mul_exp_neg_abs (x : ℝ) :
    (2 * Real.pi)⁻¹ *
      (∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) *
        (Real.exp (-|ξ|) : ℂ)).re =
      poissonHeatKernel 1 x := by
  rw [integral_cexp_mul_exp_neg_abs x, Complex.ofReal_re, poissonHeatKernel_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : 1 ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hpi, hden]

end Line176Errata

end Papers.arxiv_2205_04084
