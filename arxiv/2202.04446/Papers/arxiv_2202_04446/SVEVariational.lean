module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darryl D. Holm, Ruiao Hu, Oliver D. Street,
   "Coupling of waves to sea surface currents via horizontal density gradients",
   arXiv:2202.04446 (v2), https://arxiv.org/abs/2202.04446, DOI:
   https://doi.org/10.1007/978-3-031-18988-3_8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04446.EulerianFormCalculus

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Slowly Varying Envelope (SVE) Variational Equations and Wave Action

Formalization of the WKB/SVE ansatz, phase-averaged Hamilton's principle, variational equations,
dispersion relation, wave-action conservation, and reduced Euler–Poincaré equation from Section 2.4
of Holm–Hu–Street (`arXiv:2202.04446v2`).

## Main declarations

* `Papers.arxiv_2202_04446.sveElevation`,
  `Papers.arxiv_2202_04446.phaseAvg_sveWaveLagrangian`: the WKB/SVE vertical elevation ansatz
  `\eqref{SVE-ansatz}` and exact phase-averaged wave Lagrangian `\eqref{HP-WCI-SVE}`.
* `Papers.arxiv_2202_04446.sveFrequency`, `Papers.arxiv_2202_04446.sveWavenumber`,
  `Papers.arxiv_2202_04446.materialDeriv_eq_neg_freq_add_wavenumber`,
  `Papers.arxiv_2202_04446.sveDispersion_of_ampSq_variation`: Doppler-shifted frequency,
  wavenumber, and the SVE dispersion relation from the $\delta |a|^2$ variation.
* `Papers.arxiv_2202_04446.SatisfiesSveVariations`,
  `Papers.arxiv_2202_04446.sve_amplitude_advection`,
  `Papers.arxiv_2202_04446.sve_eulerPoincare_reduced`: SVE variational system
  `\eqref{var-derivs-SVE}`, wave-action implication `\eqref{AdvecQuants-SVE}`, and reduced
  Euler–Poincaré equation `\eqref{EPeqn-SVE}`.

## Source correspondence

* Section 2.4 (`\eqref{SVE-ansatz}`--`\eqref{EPeqn-SVE}`, lines 680--798 and 829--841) of
  `main.tex` (`arXiv:2202.04446v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04446

open ContinuousAlternatingMap MeasureTheory Set TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: WKB / SVE Ansatz and Phase-Averaged Wave Lagrangian -/

/-- Slowly varying envelope (SVE) WKB ansatz for vertical wave elevation:
$\zeta(t, r) = \Re(a(t, r) \exp(i \theta(t, r) / \varepsilon))$ (`\eqref{SVE-ansatz}`). -/
def sveElevation (a : ℝ → PlanarVec → ℂ) (θ : ℝ → PlanarVec → ℝ)
    (ε t : ℝ) (r : PlanarVec) : ℝ :=
  Complex.re (a t r * Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ)))

lemma sveElevation_def (a : ℝ → PlanarVec → ℂ) (θ : ℝ → PlanarVec → ℝ) (ε : ℝ) :
    sveElevation a θ ε = fun t r ↦
      Complex.re (a t r * Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))) := (rfl)

@[simp, grind =] lemma sveElevation_apply (a : ℝ → PlanarVec → ℂ) (θ : ℝ → PlanarVec → ℝ)
    (ε t : ℝ) (r : PlanarVec) :
    sveElevation a θ ε t r =
      Complex.re (a t r * Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))) := (rfl)

/-- Wave kinetic minus potential Lagrangian density from `\eqref{HP-WCI}`. -/
def sveWaveLagrangianDensity (P : ComParams) (D ρ ζ ζDot : ℝ) : ℝ :=
  (P.sigma ^ 2 / 2) * D * ρ * ζDot ^ 2 - (P.rhoRef / ρ) * (ζ ^ 2 / (2 * P.froude ^ 2)) * D * ρ

lemma sveWaveLagrangianDensity_def (P : ComParams) (D ρ ζ ζDot : ℝ) :
    sveWaveLagrangianDensity P D ρ ζ ζDot =
      (P.sigma ^ 2 / 2) * D * ρ * ζDot ^ 2 -
        (P.rhoRef / ρ) * (ζ ^ 2 / (2 * P.froude ^ 2)) * D * ρ := (rfl)

@[simp, grind =] lemma sveWaveLagrangianDensity_apply (P : ComParams) (D ρ ζ ζDot : ℝ) :
    sveWaveLagrangianDensity P D ρ ζ ζDot =
      (P.sigma ^ 2 / 2) * D * ρ * ζDot ^ 2 -
        (P.rhoRef / ρ) * (ζ ^ 2 / (2 * P.froude ^ 2)) * D * ρ := (rfl)

/-- Phase-averaged SVE wave Lagrangian density with exact prefactor $\sigma^2 / 4$
(`\eqref{HP-WCI-SVE}`). -/
def sveAvgWaveLagrangianDensity (P : ComParams) (D ρ : ℝ) (a aDot : ℂ) (θDot ε : ℝ) : ℝ :=
  (P.sigma ^ 2 / 4) * D * ρ *
    (‖aDot‖ ^ 2 + (2 / ε) * θDot * Complex.im (star a * aDot) +
      (‖a‖ ^ 2 / ε ^ 2) *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2))))

lemma sveAvgWaveLagrangianDensity_def (P : ComParams) (D ρ : ℝ) (a aDot : ℂ) (θDot ε : ℝ) :
    sveAvgWaveLagrangianDensity P D ρ a aDot θDot ε =
      (P.sigma ^ 2 / 4) * D * ρ *
        (‖aDot‖ ^ 2 + (2 / ε) * θDot * Complex.im (star a * aDot) +
          (‖a‖ ^ 2 / ε ^ 2) *
            (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) := (rfl)

@[simp, grind =] lemma sveAvgWaveLagrangianDensity_apply (P : ComParams) (D ρ : ℝ)
    (a aDot : ℂ) (θDot ε : ℝ) :
    sveAvgWaveLagrangianDensity P D ρ a aDot θDot ε =
      (P.sigma ^ 2 / 4) * D * ρ *
        (‖aDot‖ ^ 2 + (2 / ε) * θDot * Complex.im (star a * aDot) +
          (‖a‖ ^ 2 / ε ^ 2) *
            (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) := (rfl)

/-- Leading-order $O(\sigma^2 / \varepsilon^2)$ SVE wave Lagrangian density
(`\eqref{HP-WCI-SVE}`). -/
def sveLeadingWaveLagrangianDensity (P : ComParams) (D ρ : ℝ) (a : ℂ) (θDot ε : ℝ) : ℝ :=
  (P.sigma ^ 2 * ‖a‖ ^ 2 / (4 * ε ^ 2)) * D * ρ *
    (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))

lemma sveLeadingWaveLagrangianDensity_def (P : ComParams) (D ρ : ℝ) (a : ℂ) (θDot ε : ℝ) :
    sveLeadingWaveLagrangianDensity P D ρ a θDot ε =
      (P.sigma ^ 2 * ‖a‖ ^ 2 / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2))) := (rfl)

@[simp, grind =] lemma sveLeadingWaveLagrangianDensity_apply (P : ComParams) (D ρ : ℝ) (a : ℂ)
    (θDot ε : ℝ) :
    sveLeadingWaveLagrangianDensity P D ρ a θDot ε =
      (P.sigma ^ 2 * ‖a‖ ^ 2 / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2))) := (rfl)

/-- Trigonometric expansion of $\Re(z e^{i \varphi})$. -/
theorem re_mul_exp_I_eq (z : ℂ) (φ : ℝ) :
    Complex.re (z * Complex.exp (Complex.I * (φ : ℂ))) =
      z.re * Real.cos φ - z.im * Real.sin φ := by
  rw [mul_comm Complex.I (φ : ℂ)]
  simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Exact phase average over $[0, 2\pi]$ of $(\Re(z e^{i\varphi}))^2$ equals $\frac{1}{2}|z|^2$. -/
theorem phaseAvg_sq_re_mul_exp (z : ℂ) :
    (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (Complex.re (z * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 =
      (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
  have hexp : ∀ φ : ℝ,
      (Complex.re (z * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 =
        z.re ^ 2 * Real.cos φ ^ 2 + z.im ^ 2 * Real.sin φ ^ 2 -
          2 * z.re * z.im * (Real.sin φ * Real.cos φ) := fun φ ↦ by
    rw [re_mul_exp_I_eq]; ring
  simp_rw [hexp]
  have hcos : IntervalIntegrable (fun φ ↦ z.re ^ 2 * Real.cos φ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hsin : IntervalIntegrable (fun φ ↦ z.im ^ 2 * Real.sin φ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hcross : IntervalIntegrable (fun φ ↦ 2 * z.re * z.im * (Real.sin φ * Real.cos φ))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable
      0 (2 * Real.pi)
  have hsum : IntervalIntegrable (fun φ ↦ z.re ^ 2 * Real.cos φ ^ 2 + z.im ^ 2 * Real.sin φ ^ 2)
      volume 0 (2 * Real.pi) := hcos.add hsin
  rw [intervalIntegral.integral_sub hsum hcross, intervalIntegral.integral_add hcos hsin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    integral_sin_mul_cos₁]
  simp only [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hnorm]
  field_simp [Real.pi_ne_zero]
  ring

/-- Exact squared-norm expansion for $\dot{a} + \frac{i}{\varepsilon}\dot{\theta} a$
(`\eqref{HP-WCI-SVE}`). -/
theorem norm_sq_add_I_smul_eq (a aDot : ℂ) (θDot ε : ℝ) :
    ‖aDot + Complex.I * ((θDot / ε : ℝ) : ℂ) * a‖ ^ 2 =
      ‖aDot‖ ^ 2 + (2 / ε) * θDot * Complex.im (star a * aDot) +
        (‖a‖ ^ 2 / ε ^ 2) * θDot ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

/-- Material derivative of the SVE elevation ansatz `\eqref{SVE-ansatz}`. -/
theorem materialDeriv_sveElevation {v : ℝ → PlanarVec → PlanarVec}
    {a : ℝ → PlanarVec → ℂ} {θ : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec}
    (hat : DifferentiableAt ℝ (fun s ↦ a s r) t) (har : DifferentiableAt ℝ (a t) r)
    (hθt : DifferentiableAt ℝ (fun s ↦ θ s r) t) (hθr : DifferentiableAt ℝ (θ t) r) :
    materialDeriv v (sveElevation a θ ε) t r =
      Complex.re (((partialTime a t r + fderiv ℝ (a t) r (v t r)) +
        Complex.I * ((materialDeriv v θ t r / ε : ℝ) : ℂ) * a t r) *
          Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))) := by
  have hphase_t : HasDerivAt (fun s ↦ Complex.exp (Complex.I * ((θ s r / ε : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ)) *
        (Complex.I * ((partialTime θ t r / ε : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun s ↦ θ s r / ε) (partialTime θ t r / ε) t := by
      rw [partialTime_apply]; exact hθt.hasDerivAt.div_const ε
    exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).const_mul Complex.I).cexp
  have hprod_t : HasDerivAt (fun s ↦ Complex.re (a s r *
      Complex.exp (Complex.I * ((θ s r / ε : ℝ) : ℂ))))
      (Complex.re ((partialTime a t r +
        Complex.I * ((partialTime θ t r / ε : ℝ) : ℂ) * a t r) *
          Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ)))) t := by
    have ha' : HasDerivAt (fun s ↦ a s r) (partialTime a t r) t := by
      rw [partialTime_apply]; exact hat.hasDerivAt
    have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ha'.fun_mul hphase_t)
    refine hc.congr_deriv ?_
    simp only [Complex.reCLM_apply]; congr 1; ring
  have hpt : partialTime (sveElevation a θ ε) t r =
      Complex.re ((partialTime a t r +
        Complex.I * ((partialTime θ t r / ε : ℝ) : ℂ) * a t r) *
          Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))) := by
    simpa [sveElevation_def, partialTime_apply] using hprod_t.deriv
  have hphase_r : HasFDerivAt (fun y ↦ Complex.exp (Complex.I * ((θ t y / ε : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (ε⁻¹ • fderiv ℝ (θ t) r)))) r := by
    have h1 : HasFDerivAt (fun y ↦ θ t y / ε) (ε⁻¹ • fderiv ℝ (θ t) r) r := by
      convert hθr.hasFDerivAt.const_mul ε⁻¹ using 1; ext y; ring
    exact ((Complex.ofRealCLM.hasFDerivAt.comp r h1).const_smul Complex.I).cexp
  have hprod_r := Complex.reCLM.hasFDerivAt.comp r (har.hasFDerivAt.fun_mul hphase_r)
  have hpr : ⟪v t r, gradient (sveElevation a θ ε t) r⟫_ℝ =
      Complex.re ((fderiv ℝ (a t) r (v t r) +
        Complex.I * ((⟪v t r, gradient (θ t) r⟫_ℝ / ε : ℝ) : ℂ) * a t r) *
          Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))) := by
    rw [real_inner_comm, inner_gradient_left]
    have hfun : (⇑Complex.reCLM ∘ fun i ↦ a t i * Complex.exp (Complex.I * ((θ t i / ε : ℝ) : ℂ))) =
        sveElevation a θ ε t := by ext y; simp [sveElevation_apply]
    have hfd := congrArg (fun L : PlanarVec →L[ℝ] ℝ ↦ L (v t r)) hprod_r.fderiv
    rw [hfun] at hfd
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
      Complex.reCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [real_inner_comm (gradient (θ t) r) (v t r), inner_gradient_left]
    congr 1; push_cast; rw [div_eq_inv_mul]; ring
  rw [materialDeriv_apply, hpt, hpr, ← Complex.add_re]
  congr 1; rw [materialDeriv_apply]; push_cast; ring

/-- Exact phase average over $\varphi \in [0, 2\pi]$ of the wave Lagrangian density
`\eqref{HP-WCI}` along `\eqref{SVE-ansatz}`, yielding the exact prefactor $\sigma^2 / 4$. -/
theorem phaseAvg_sveWaveLagrangian (P : ComParams) {D ρ : ℝ}
    {v : ℝ → PlanarVec → PlanarVec} {a : ℝ → PlanarVec → ℂ} {θ : ℝ → PlanarVec → ℝ}
    {ε t : ℝ} {r : PlanarVec} (hε : ε ≠ 0) (hρ : ρ ≠ 0)
    (hat : DifferentiableAt ℝ (fun s ↦ a s r) t) (har : DifferentiableAt ℝ (a t) r)
    (hθt : DifferentiableAt ℝ (fun s ↦ θ s r) t) (hθr : DifferentiableAt ℝ (θ t) r) :
    (2 * Real.pi)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          sveWaveLagrangianDensity P D ρ
            (sveElevation a (fun s y ↦ θ s y + ε * φ) ε t r)
            (materialDeriv v (sveElevation a (fun s y ↦ θ s y + ε * φ) ε) t r) =
      sveAvgWaveLagrangianDensity P D ρ (a t r)
        (partialTime a t r + fderiv ℝ (a t) r (v t r)) (materialDeriv v θ t r) ε := by
  set aDot : ℂ := partialTime a t r + fderiv ℝ (a t) r (v t r)
  set θDot : ℝ := materialDeriv v θ t r
  set z₀ : ℂ := a t r * Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))
  set w₀ : ℂ := (aDot + Complex.I * ((θDot / ε : ℝ) : ℂ) * a t r) *
    Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))
  have hexp_shift : ∀ φ : ℝ,
      Complex.exp (Complex.I * (((θ t r + ε * φ) / ε : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) :=
    fun φ ↦ by
      have hdiv : (θ t r + ε * φ) / ε = θ t r / ε + φ := by field_simp [hε]
      rw [hdiv]; push_cast; rw [mul_add, Complex.exp_add]
  have hζ_eq : ∀ φ : ℝ, sveElevation a (fun s y ↦ θ s y + ε * φ) ε t r =
      Complex.re (z₀ * Complex.exp (Complex.I * (φ : ℂ))) := fun φ ↦ by
    simp only [sveElevation_apply, hexp_shift, z₀, mul_assoc]
  have hdζ_eq : ∀ φ : ℝ,
      materialDeriv v (sveElevation a (fun s y ↦ θ s y + ε * φ) ε) t r =
        Complex.re (w₀ * Complex.exp (Complex.I * (φ : ℂ))) := fun φ ↦ by
    have hm : materialDeriv v (fun s y ↦ θ s y + ε * φ) t r = θDot := by
      simp only [materialDeriv_apply, partialTime_apply, θDot]
      rw [deriv_add_const, gradient, gradient, fderiv_add_const]
    rw [materialDeriv_sveElevation hat har (hθt.add_const _) (hθr.add_const _), hm, hexp_shift]
    simp only [w₀, aDot, mul_assoc]
  have hint_eq : ∀ φ : ℝ,
      sveWaveLagrangianDensity P D ρ
          (sveElevation a (fun s y ↦ θ s y + ε * φ) ε t r)
          (materialDeriv v (sveElevation a (fun s y ↦ θ s y + ε * φ) ε) t r) =
        ((P.sigma ^ 2 / 2) * D * ρ) *
            (Complex.re (w₀ * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 -
          ((P.rhoRef / ρ) * (1 / (2 * P.froude ^ 2)) * D * ρ) *
            (Complex.re (z₀ * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 := fun φ ↦ by
    rw [sveWaveLagrangianDensity_def, hζ_eq, hdζ_eq]; ring
  simp_rw [hint_eq]
  have hcont : ∀ c : ℂ, Continuous fun φ : ℝ ↦
      (Complex.re (c * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 := fun c ↦ by
    simp_rw [re_mul_exp_I_eq]
    exact ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul Real.continuous_sin)).pow 2
  rw [intervalIntegral.integral_sub
      (((hcont w₀).intervalIntegrable 0 (2 * Real.pi)).const_mul _)
      (((hcont z₀).intervalIntegrable 0 (2 * Real.pi)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub]
  have h1 : (2 * Real.pi)⁻¹ * (((P.sigma ^ 2 / 2) * D * ρ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.re (w₀ * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2) =
      ((P.sigma ^ 2 / 2) * D * ρ) * ((1 / 2 : ℝ) * ‖w₀‖ ^ 2) := by
    rw [← phaseAvg_sq_re_mul_exp w₀]; ring
  have h2 : (2 * Real.pi)⁻¹ * (((P.rhoRef / ρ) * (1 / (2 * P.froude ^ 2)) * D * ρ) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.re (z₀ * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2) =
      ((P.rhoRef / ρ) * (1 / (2 * P.froude ^ 2)) * D * ρ) * ((1 / 2 : ℝ) * ‖z₀‖ ^ 2) := by
    rw [← phaseAvg_sq_re_mul_exp z₀]; ring
  rw [h1, h2]
  have hunit : ‖Complex.exp (Complex.I * ((θ t r / ε : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I (θ t r / ε)
  have hnw : ‖w₀‖ ^ 2 = ‖aDot + Complex.I * ((θDot / ε : ℝ) : ℂ) * a t r‖ ^ 2 := by
    simp only [w₀, norm_mul, hunit, mul_one]
  have hnz : ‖z₀‖ ^ 2 = ‖a t r‖ ^ 2 := by
    simp only [z₀, norm_mul, hunit, mul_one]
  rw [hnw, hnz, norm_sq_add_I_smul_eq, sveAvgWaveLagrangianDensity_def]
  field_simp [hε, hρ, P.hsigma, P.hfroude]
  ring

/-- Algebraic relation between the exact $\sigma^2 / 4$ phase-averaged SVE Lagrangian density and
the $\sigma^2 / 8$ expression printed in the intermediate lines of `\eqref{HP-WCI-SVE}`. -/
theorem sveAvgWaveLagrangianDensity_eq_double_intermediate (P : ComParams) (D ρ : ℝ)
    (a aDot : ℂ) (θDot ε : ℝ) :
    sveAvgWaveLagrangianDensity P D ρ a aDot θDot ε =
      2 * ((P.sigma ^ 2 / 8) * D * ρ *
        (‖aDot‖ ^ 2 + (2 / ε) * θDot * Complex.im (star a * aDot) +
          (‖a‖ ^ 2 / ε ^ 2) *
            (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2))))) := by
  rw [sveAvgWaveLagrangianDensity_def]; ring

/-- Algebraic relation between the exact $\sigma^2 / 4$ leading-order SVE wave Lagrangian
density and the $\sigma^2 / 8$ leading-order expression printed in `\eqref{HP-WCI-SVE}`. -/
theorem sveLeadingWaveLagrangianDensity_eq_double_intermediate (P : ComParams) (D ρ : ℝ)
    (a : ℂ) (θDot ε : ℝ) :
    sveLeadingWaveLagrangianDensity P D ρ a θDot ε =
      2 * ((P.sigma ^ 2 * ‖a‖ ^ 2 / (8 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) := by
  rw [sveLeadingWaveLagrangianDensity_def]; ring

/-! ### Section 2: Frequency, Wavenumber, Dispersion, Wave Action, and Euler–Poincaré -/

/-- SVE wave frequency $\omega(\mathbf{r}, t) = -\partial_t \theta(\mathbf{r}, t)$
(`\eqref{var-derivs-SVE}`). -/
def sveFrequency (θ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) : ℝ :=
  -partialTime θ t r

lemma sveFrequency_def (θ : ℝ → PlanarVec → ℝ) :
    sveFrequency θ = fun t r ↦ -partialTime θ t r := (rfl)

@[simp, grind =] lemma sveFrequency_apply (θ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    sveFrequency θ t r = -partialTime θ t r := (rfl)

/-- SVE wavevector $\mathbf{k}(\mathbf{r}, t) = \nabla_{\mathbf{r}} \theta(\mathbf{r}, t)$
(`\eqref{var-derivs-SVE}`). -/
def sveWavenumber (θ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) : PlanarVec :=
  gradient (θ t) r

lemma sveWavenumber_def (θ : ℝ → PlanarVec → ℝ) :
    sveWavenumber θ = fun t r ↦ gradient (θ t) r := (rfl)

@[simp, grind =] lemma sveWavenumber_apply (θ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    sveWavenumber θ t r = gradient (θ t) r := (rfl)

/-- Doppler-shifted frequency identity $\frac{d\theta}{dt} = -\omega + \hat{\mathbf{v}} \cdot
\mathbf{k}$ (`\eqref{var-derivs-SVE}`). -/
theorem materialDeriv_eq_neg_freq_add_wavenumber (v : ℝ → PlanarVec → PlanarVec)
    (θ : ℝ → PlanarVec → ℝ) (t : ℝ) (r : PlanarVec) :
    materialDeriv v θ t r = -sveFrequency θ t r + ⟪v t r, sveWavenumber θ t r⟫_ℝ := by
  simp [materialDeriv_apply, sveFrequency_apply, sveWavenumber_apply]

/-- Factorization of `sveLeadingWaveLagrangianDensity` as $|a|^2$ times the $\delta |a|^2$
coefficient. -/
theorem sveLeadingWaveLagrangianDensity_eq_ampSq_mul (P : ComParams) (D ρ : ℝ) (a : ℂ)
    (θDot ε : ℝ) :
    sveLeadingWaveLagrangianDensity P D ρ a θDot ε =
      ‖a‖ ^ 2 * ((P.sigma ^ 2 / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) := by
  rw [sveLeadingWaveLagrangianDensity_def]; ring

/-- Derivative ($\delta |a|^2$ variation) of the leading-order SVE wave Lagrangian density with
respect to squared amplitude $s = |a|^2$ (`\eqref{var-derivs-SVE}`). -/
theorem hasDerivAt_sveLeadingWaveLagrangianDensity_ampSq (P : ComParams) (D ρ θDot ε s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ (P.sigma ^ 2 * u / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2))))
      ((P.sigma ^ 2 / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) s := by
  have hlin :
      (fun u : ℝ ↦ (P.sigma ^ 2 * u / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) =
      fun u ↦ u * ((P.sigma ^ 2 / (4 * ε ^ 2)) * D * ρ *
        (θDot ^ 2 - (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) := by
    ext u; ring
  rw [hlin]
  simpa using (hasDerivAt_id s).mul_const _

/-- Vanishing of the $\delta |a|^2$ variation of `sveLeadingWaveLagrangianDensity` yields the SVE
dispersion equation $(\frac{d\theta}{dt})^2 = \frac{\rho_{\mathrm{ref}}}{\rho}
\frac{\varepsilon^2}{\sigma^2 Fr^2}$ (`\eqref{var-derivs-SVE}`). -/
theorem sveLeadingWaveLagrangian_ampSq_variation_eq_zero_iff (P : ComParams)
    {v : ℝ → PlanarVec → PlanarVec} {θ : ℝ → PlanarVec → ℝ} {D ρ ε t : ℝ} {r : PlanarVec}
    (s : ℝ) (hD : D ≠ 0) (hρ : ρ ≠ 0) (hε : ε ≠ 0) :
    deriv (fun u : ℝ ↦ (P.sigma ^ 2 * u / (4 * ε ^ 2)) * D * ρ *
        ((materialDeriv v θ t r) ^ 2 -
          (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) s = 0 ↔
      (materialDeriv v θ t r) ^ 2 =
        (P.rhoRef / ρ) * (ε ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)) := by
  rw [(hasDerivAt_sveLeadingWaveLagrangianDensity_ampSq P D ρ (materialDeriv v θ t r) ε s).deriv]
  have hfac : (P.sigma ^ 2 / (4 * ε ^ 2)) * D * ρ ≠ 0 :=
    mul_ne_zero (mul_ne_zero
      (div_ne_zero (pow_ne_zero 2 P.hsigma) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε)))
      hD) hρ
  rw [mul_eq_zero, or_iff_right hfac, sub_eq_zero]

/-- At the canonical SVE scaling $\varepsilon = \sigma Fr$, vanishing of the $\delta |a|^2$
variation yields $(-\omega + \hat{\mathbf{v}}\cdot\mathbf{k})^2 = \frac{\rho_{\mathrm{ref}}}{\rho}$
(`\eqref{var-derivs-SVE}`). -/
theorem sveDispersion_of_ampSq_variation (P : ComParams)
    {v : ℝ → PlanarVec → PlanarVec} {θ : ℝ → PlanarVec → ℝ} {D ρ t : ℝ} {r : PlanarVec}
    (s : ℝ) (hD : D ≠ 0) (hρ : ρ ≠ 0)
    (hvar : deriv (fun u : ℝ ↦
      (P.sigma ^ 2 * u / (4 * (P.sigma * P.froude) ^ 2)) * D * ρ *
        ((materialDeriv v θ t r) ^ 2 -
          (P.rhoRef / ρ) * ((P.sigma * P.froude) ^ 2 / (P.sigma ^ 2 * P.froude ^ 2)))) s = 0) :
    (materialDeriv v θ t r) ^ 2 = P.rhoRef / ρ ∧
      (-sveFrequency θ t r + ⟪v t r, sveWavenumber θ t r⟫_ℝ) ^ 2 = P.rhoRef / ρ := by
  have hε : P.sigma * P.froude ≠ 0 := mul_ne_zero P.hsigma P.hfroude
  have hsq := (sveLeadingWaveLagrangian_ampSq_variation_eq_zero_iff P s hD hρ hε).mp hvar
  have hunit : (P.sigma * P.froude) ^ 2 / (P.sigma ^ 2 * P.froude ^ 2) = 1 := by
    field_simp [P.hsigma, P.hfroude]
  rw [hunit, mul_one] at hsq
  refine ⟨hsq, ?_⟩
  rwa [← materialDeriv_eq_neg_freq_add_wavenumber]

/-- SVE wave-action conjugate factor $\mathcal{N} = \frac{\sigma^2 |a|^2}{4\varepsilon^2}$
(`\eqref{var-derivs-SVE}`). -/
def sveN (P : ComParams) (aSq : ℝ → PlanarVec → ℝ) (ε t : ℝ) (r : PlanarVec) : ℝ :=
  (P.sigma ^ 2 / (4 * ε ^ 2)) * aSq t r

lemma sveN_def (P : ComParams) (aSq : ℝ → PlanarVec → ℝ) (ε : ℝ) :
    sveN P aSq ε = fun t r ↦ (P.sigma ^ 2 / (4 * ε ^ 2)) * aSq t r := (rfl)

@[simp, grind =] lemma sveN_apply (P : ComParams) (aSq : ℝ → PlanarVec → ℝ)
    (ε t : ℝ) (r : PlanarVec) :
    sveN P aSq ε t r = (P.sigma ^ 2 / (4 * ε ^ 2)) * aSq t r := (rfl)

/-- Wave action density $\mathcal{A} = D \rho \mathcal{N} \frac{d\theta}{dt}$
(`\eqref{var-derivs-SVE}`). -/
def waveActionDensity (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (aSq θ D ρ : ℝ → PlanarVec → ℝ) (ε t : ℝ) (r : PlanarVec) : ℝ :=
  D t r * ρ t r * sveN P aSq ε t r * materialDeriv v θ t r

lemma waveActionDensity_def (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (aSq θ D ρ : ℝ → PlanarVec → ℝ) (ε : ℝ) :
    waveActionDensity P v aSq θ D ρ ε = fun t r ↦
      D t r * ρ t r * sveN P aSq ε t r * materialDeriv v θ t r := (rfl)

@[simp, grind =] lemma waveActionDensity_apply (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (aSq θ D ρ : ℝ → PlanarVec → ℝ) (ε t : ℝ) (r : PlanarVec) :
    waveActionDensity P v aSq θ D ρ ε t r =
      D t r * ρ t r * sveN P aSq ε t r * materialDeriv v θ t r := (rfl)

/-- Variational relations from `\eqref{var-derivs-SVE}` and the SVE Euler–Poincaré equation
`\eqref{EPeqn-SVE}` (positive dispersion branch $\frac{d\theta}{dt} = \sqrt{\rho_{\mathrm{ref}}
/ \rho}$). -/
def SatisfiesSveVariations (P : ComParams) (v : ℝ → PlanarVec → PlanarVec)
    (aSq θ D ρ p : ℝ → PlanarVec → ℝ) (ε : ℝ) (I : Set ℝ) : Prop :=
  ε ≠ 0 ∧
  SatisfiesAdvectionLaws v D ρ I ∧
  (∀ t ∈ I, ∀ r : PlanarVec,
    0 < ρ t r ∧
    ContDiffAt ℝ 2 (v t) r ∧
    ContDiffAt ℝ 2 (aSq t) r ∧
    ContDiffAt ℝ 2 (ρ t) r ∧
    ContDiffAt ℝ 2 (θ t) r ∧
    DifferentiableAt ℝ (p t) r ∧
    DifferentiableAt ℝ (fun s ↦ v s r) t ∧
    DifferentiableAt ℝ (fun s ↦ aSq s r) t ∧
    DifferentiableAt ℝ (fun s ↦ θ s r) t ∧
    (materialDeriv v θ t r) ^ 2 = P.rhoRef / ρ t r ∧
    materialDeriv v θ t r = Real.sqrt (P.rhoRef / ρ t r) ∧
    partialTime (waveActionDensity P v aSq θ D ρ ε) t r +
      pointwiseDiv (fun y ↦ waveActionDensity P v aSq θ D ρ ε t y • v t y) r = 0 ∧
    eulerianFormDeriv v (fun s y ↦
      sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) t r =
      (1 / ρ t r) • spatialDiff (fun y ↦ (ρ t y / 2) * ‖v t y‖ ^ 2 - p t y) r -
      (((1 / 2 : ℝ) * ‖v t r‖ ^ 2) / ρ t r) • spatialDiff (ρ t) r)

theorem satisfiesSveVariations_iff {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε : ℝ} {I : Set ℝ} :
    SatisfiesSveVariations P v aSq θ D ρ p ε I ↔
      ε ≠ 0 ∧ SatisfiesAdvectionLaws v D ρ I ∧ (∀ t ∈ I, ∀ r : PlanarVec,
        0 < ρ t r ∧ ContDiffAt ℝ 2 (v t) r ∧ ContDiffAt ℝ 2 (aSq t) r ∧
        ContDiffAt ℝ 2 (ρ t) r ∧ ContDiffAt ℝ 2 (θ t) r ∧ DifferentiableAt ℝ (p t) r ∧
        DifferentiableAt ℝ (fun s ↦ v s r) t ∧ DifferentiableAt ℝ (fun s ↦ aSq s r) t ∧
        DifferentiableAt ℝ (fun s ↦ θ s r) t ∧
        (materialDeriv v θ t r) ^ 2 = P.rhoRef / ρ t r ∧
        materialDeriv v θ t r = Real.sqrt (P.rhoRef / ρ t r) ∧
        partialTime (waveActionDensity P v aSq θ D ρ ε) t r +
          pointwiseDiv (fun y ↦ waveActionDensity P v aSq θ D ρ ε t y • v t y) r = 0 ∧
        eulerianFormDeriv v (fun s y ↦
          sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) t r =
          (1 / ρ t r) • spatialDiff (fun y ↦ (ρ t y / 2) * ‖v t y‖ ^ 2 - p t y) r -
          (((1 / 2 : ℝ) * ‖v t r‖ ^ 2) / ρ t r) • spatialDiff (ρ t) r) := Iff.rfl

/-- Algebraic identity $\sqrt{\rho_{\mathrm{ref}} / \rho} = \sqrt{\rho \rho_{\mathrm{ref}}} /
\rho$ for positive $\rho, \rho_{\mathrm{ref}}$. -/
theorem sqrt_div_eq_sqrt_mul_div {ρ ρRef : ℝ} (hρ : 0 < ρ) (hρRef : 0 < ρRef) :
    Real.sqrt (ρRef / ρ) = Real.sqrt (ρ * ρRef) / ρ := by
  symm
  rw [div_eq_iff (ne_of_gt hρ)]
  calc Real.sqrt (ρ * ρRef)
      = Real.sqrt ((ρRef / ρ) * ρ ^ 2) := by
          congr 1; field_simp [ne_of_gt hρ]
    _ = Real.sqrt (ρRef / ρ) * Real.sqrt (ρ ^ 2) :=
          Real.sqrt_mul (div_nonneg (le_of_lt hρRef) (le_of_lt hρ)) (ρ ^ 2)
    _ = Real.sqrt (ρRef / ρ) * ρ := by rw [Real.sqrt_sq (le_of_lt hρ)]

/-! ### Section 3: Shared Operator Calculus Helpers and Variational Consequences -/

/-- Global spatial $C^m$-regularity of a slice $f(t)$ for $t \in I$ from `ContDiffOn` on
$I \times \mathbb{R}^2$. -/
lemma contDiffOn_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f : ℝ → PlanarVec → E} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ I) (hf : ContDiffOn ℝ m (Function.uncurry f) (I ×ˢ univ)) :
    ContDiff ℝ m (f t) := by
  have hc : ContDiffOn ℝ m (Function.uncurry f ∘ fun y : PlanarVec ↦ (t, y)) univ :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ ↦ ⟨ht, mem_univ _⟩
  exact contDiffOn_univ.mp hc

/-- Differentiability of the exterior differential `spatialDiff f` at a $C^2$ point. -/
lemma spatialDiff_differentiableAt {f : PlanarVec → ℝ} {r : PlanarVec}
    (hf : ContDiffAt ℝ 2 f r) : DifferentiableAt ℝ (spatialDiff f) r := by
  let ofSub : (PlanarVec →L[ℝ] ℝ) →L[ℝ] (PlanarVec [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := PlanarVec) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have h1 : (fun y ↦ ofSub (innerSL ℝ (gradient f y))) = spatialDiff f := by
    ext y ξ
    rw [spatialDiff_eq_sharpOneForm_gradient, sharpOneForm_def]
    rfl
  rw [← h1]
  exact ofSub.differentiableAt.comp r ((innerSL ℝ).differentiableAt.comp r
    ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num)))

/-- Divergence product rule $\nabla \cdot (f \mathbf{v}) = f \, \nabla \cdot \mathbf{v} +
\langle \mathbf{v}, \nabla f \rangle$. -/
lemma pointwiseDiv_smul {f : PlanarVec → ℝ} {v : PlanarVec → PlanarVec}
    {r : PlanarVec} (hf : DifferentiableAt ℝ f r) (hv : DifferentiableAt ℝ v r) :
    pointwiseDiv (fun y ↦ f y • v y) r = f r * pointwiseDiv v r + ⟪v r, gradient f r⟫_ℝ := by
  rw [pointwiseDiv_euclideanFinTwo_eq, pointwiseDiv_euclideanFinTwo_eq, inner_planarVec_eq]
  have h0 : fderiv ℝ (fun y ↦ f y • v y) r (EuclideanSpace.single 0 1) =
      fderiv ℝ f r (EuclideanSpace.single 0 1) • v r +
        f r • fderiv ℝ v r (EuclideanSpace.single 0 1) := by
    rw [fderiv_fun_smul hf hv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have h1 : fderiv ℝ (fun y ↦ f y • v y) r (EuclideanSpace.single 1 1) =
      fderiv ℝ f r (EuclideanSpace.single 1 1) • v r +
        f r • fderiv ℝ v r (EuclideanSpace.single 1 1) := by
    rw [fderiv_fun_smul hf hv]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  rw [h0, h1]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_coord, partialSpace_apply]
  ring

/-- Product rule for the material derivative `materialDeriv`. -/
lemma materialDeriv_mul {v : ℝ → PlanarVec → PlanarVec} {f g : ℝ → PlanarVec → ℝ}
    {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hfr : DifferentiableAt ℝ (f t) r)
    (hgt : DifferentiableAt ℝ (fun s ↦ g s r) t) (hgr : DifferentiableAt ℝ (g t) r) :
    materialDeriv v (fun s y ↦ f s y * g s y) t r =
      materialDeriv v f t r * g t r + f t r * materialDeriv v g t r := by
  simp only [materialDeriv_apply, partialTime_apply]
  rw [(hft.hasDerivAt.fun_mul hgt.hasDerivAt).deriv, real_inner_comm, inner_gradient_left,
    fderiv_fun_mul hfr hgr]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [real_inner_comm (gradient (f t) r) (v t r), inner_gradient_left,
    real_inner_comm (gradient (g t) r) (v t r), inner_gradient_left]
  ring

/-- Constant-scalar scaling rule for `materialDeriv`. -/
lemma materialDeriv_const_mul {v : ℝ → PlanarVec → PlanarVec} (c : ℝ)
    {f : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec}
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hfr : DifferentiableAt ℝ (f t) r) :
    materialDeriv v (fun s y ↦ c * f s y) t r = c * materialDeriv v f t r := by
  have hm := materialDeriv_mul (v := v) (f := fun _ _ ↦ c) (g := f)
    (differentiableAt_const c) (differentiableAt_const c) hft hfr
  simpa [materialDeriv_apply, partialTime_apply] using hm

/-- Chain rule for `materialDeriv v (fun s y ↦ √(f s y))` at a positive point. -/
lemma materialDeriv_sqrt_comp {v : ℝ → PlanarVec → PlanarVec}
    {f : ℝ → PlanarVec → ℝ} {t : ℝ} {r : PlanarVec} (hfpos : 0 < f t r)
    (hft : DifferentiableAt ℝ (fun s ↦ f s r) t) (hfr : DifferentiableAt ℝ (f t) r) :
    materialDeriv v (fun s y ↦ Real.sqrt (f s y)) t r =
      (1 / (2 * Real.sqrt (f t r))) * materialDeriv v f t r := by
  simp only [materialDeriv_apply, partialTime_apply]
  have hdt : deriv (fun s ↦ Real.sqrt (f s r)) t =
      (1 / (2 * Real.sqrt (f t r))) * deriv (fun s ↦ f s r) t := by
    have hd := ((Real.hasDerivAt_sqrt (ne_of_gt hfpos)).comp t hft.hasDerivAt).deriv
    change deriv (fun s ↦ Real.sqrt (f s r)) t = _ at hd
    rw [hd]
  have hdr : ⟪v t r, gradient (fun y ↦ Real.sqrt (f t y)) r⟫_ℝ =
      (1 / (2 * Real.sqrt (f t r))) * ⟪v t r, gradient (f t) r⟫_ℝ := by
    have hfd := ((Real.hasDerivAt_sqrt (ne_of_gt hfpos)).comp_hasFDerivAt r
      hfr.hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ Real.sqrt (f t y)) r = _ at hfd
    rw [real_inner_comm, inner_gradient_left, hfd]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [real_inner_comm (gradient (f t) r) (v t r), inner_gradient_left]
  rw [hdt, hdr]; ring

/-- Advection of $\sqrt{c \rho}$ when $D_t \rho = 0$. -/
lemma materialDeriv_sqrt_mul_const_eq_zero {v : ℝ → PlanarVec → PlanarVec}
    {ρ : ℝ → PlanarVec → ℝ} {c : ℝ} {t : ℝ} {r : PlanarVec}
    (hρpos : 0 < ρ t r) (hcpos : 0 < c)
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ s r) t) (hρr : DifferentiableAt ℝ (ρ t) r)
    (hadv : materialDeriv v ρ t r = 0) :
    materialDeriv v (fun s y ↦ Real.sqrt (ρ s y * c)) t r = 0 := by
  have hm : (fun s y ↦ ρ s y * c) = fun s y ↦ c * ρ s y := by ext s y; ring
  have h1 : materialDeriv v (fun s y ↦ ρ s y * c) t r = 0 := by
    rw [hm, materialDeriv_const_mul c hρt hρr, hadv, mul_zero]
  rw [materialDeriv_sqrt_comp (mul_pos hρpos hcpos) (hρt.mul_const c) (hρr.mul_const c), h1,
    mul_zero]

/-- Advection of $\sqrt{c / \rho}$ when $D_t \rho = 0$. -/
lemma materialDeriv_sqrt_const_div_eq_zero {v : ℝ → PlanarVec → PlanarVec}
    {ρ : ℝ → PlanarVec → ℝ} {c : ℝ} {t : ℝ} {r : PlanarVec}
    (hρpos : 0 < ρ t r) (hcpos : 0 < c)
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ s r) t) (hρr : DifferentiableAt ℝ (ρ t) r)
    (hadv : materialDeriv v ρ t r = 0) :
    materialDeriv v (fun s y ↦ Real.sqrt (c / ρ s y)) t r = 0 := by
  have hdt : DifferentiableAt ℝ (fun s ↦ c / ρ s r) t :=
    (differentiableAt_const c).fun_div hρt (ne_of_gt hρpos)
  have hdr : DifferentiableAt ℝ (fun y ↦ c / ρ t y) r := by
    have heq : (fun y ↦ c * (ρ t y)⁻¹) = fun y ↦ c / ρ t y := by
      ext y; rw [div_eq_mul_inv]
    rw [← heq]
    exact (((hasDerivAt_inv (ne_of_gt hρpos)).const_mul c).comp_hasFDerivAt r
      hρr.hasFDerivAt).differentiableAt
  have hdiv : materialDeriv v (fun s y ↦ c / ρ s y) t r = 0 := by
    simp only [materialDeriv_apply, partialTime_apply]
    have hdt' : deriv (fun s ↦ c / ρ s r) t = -(c * deriv (fun s ↦ ρ s r) t) / ρ t r ^ 2 := by
      have hd := ((hasDerivAt_const t c).fun_div hρt.hasDerivAt (ne_of_gt hρpos)).deriv
      simpa using hd
    have hdr' : ⟪v t r, gradient (fun y ↦ c / ρ t y) r⟫_ℝ =
        -(c * ⟪v t r, gradient (ρ t) r⟫_ℝ) / ρ t r ^ 2 := by
      have hf := (((hasDerivAt_inv (ne_of_gt hρpos)).const_mul c).comp_hasFDerivAt r
        hρr.hasFDerivAt).fderiv
      have heq : (fun y ↦ c * y⁻¹) ∘ ρ t = fun y ↦ c / ρ t y := by
        ext y; simp [div_eq_mul_inv]
      rw [heq] at hf
      rw [real_inner_comm, inner_gradient_left, hf]
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [real_inner_comm (gradient (ρ t) r) (v t r), inner_gradient_left]
      field_simp [ne_of_gt hρpos]
    have hadv' : deriv (fun s ↦ ρ s r) t + ⟪v t r, gradient (ρ t) r⟫_ℝ = 0 := by
      simpa [materialDeriv_apply, partialTime_apply] using hadv
    rw [hdt', hdr']
    calc -(c * deriv (fun s ↦ ρ s r) t) / ρ t r ^ 2 +
          -(c * ⟪v t r, gradient (ρ t) r⟫_ℝ) / ρ t r ^ 2
        = -(c * (deriv (fun s ↦ ρ s r) t + ⟪v t r, gradient (ρ t) r⟫_ℝ)) / ρ t r ^ 2 := by ring
      _ = 0 := by rw [hadv']; ring
  rw [materialDeriv_sqrt_comp (div_pos hcpos hρpos) hdt hdr, hdiv, mul_zero]

/-- From `\eqref{var-derivs-SVE}`, wave-action conservation, dispersion
$\frac{d\theta}{dt} = \sqrt{\rho_{\mathrm{ref}} / \rho}$, buoyancy advection, and
incompressibility imply advection of $|a|^2$ (`\eqref{AdvecQuants-SVE}`). -/
theorem sve_amplitude_advection {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ interior I) :
    materialDeriv v aSq t r = 0 := by
  rcases satisfiesSveVariations_iff.mp hsve with ⟨hε, hadv, hvar⟩
  have htI : t ∈ I := interior_subset ht
  rcases (satisfiesAdvectionLaws_iff.mp hadv) t htI r with
    ⟨hv_r, _, hρ_r, _, hρ_t, _, hdiv, _, hρ_adv⟩
  rcases hvar t htI r with
    ⟨hρ_pos, _, haSq_r, _, _, _, _, haSq_t, _, _, _, hwave_cons, _⟩
  set c : ℝ := P.sigma ^ 2 / (4 * ε ^ 2)
  set g : ℝ → PlanarVec → ℝ := fun s y ↦ c * Real.sqrt (ρ s y * P.rhoRef) * aSq s y
  have hwave_eq : ∀ s ∈ I, ∀ y : PlanarVec,
      waveActionDensity P v aSq θ D ρ ε s y = g s y := fun s hs y ↦ by
    have hDs : D s y = 1 := ((satisfiesAdvectionLaws_iff.mp hadv) s hs y).2.2.2.2.2.1
    have hρs_pos : 0 < ρ s y := (hvar s hs y).1
    have hdisps : materialDeriv v θ s y = Real.sqrt (P.rhoRef / ρ s y) :=
      (hvar s hs y).2.2.2.2.2.2.2.2.2.2.1
    rw [waveActionDensity_apply, sveN_apply, hDs, hdisps,
      sqrt_div_eq_sqrt_mul_div hρs_pos P.hrhoRef]
    simp only [g, c]; field_simp [ne_of_gt hρs_pos]
  have hsq_t : DifferentiableAt ℝ (fun s ↦ Real.sqrt (ρ s r * P.rhoRef)) t := by
    have hc := (Real.hasDerivAt_sqrt (ne_of_gt (mul_pos hρ_pos P.hrhoRef))).comp t
      (hρ_t.mul_const P.rhoRef).hasDerivAt
    exact hc.differentiableAt
  have hsq_r : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ t y * P.rhoRef)) r := by
    have hc := (Real.hasDerivAt_sqrt (ne_of_gt (mul_pos hρ_pos P.hrhoRef))).comp_hasFDerivAt r
      (hρ_r.mul_const P.rhoRef).hasFDerivAt
    exact hc.differentiableAt
  have hg_r : DifferentiableAt ℝ (g t) r :=
    (hsq_r.const_mul c).mul (haSq_r.differentiableAt (by norm_num))
  have hdt : partialTime (waveActionDensity P v aSq θ D ρ ε) t r = partialTime g t r := by
    simp only [partialTime_apply]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp ht] with s hs
    exact hwave_eq s hs r
  have hdr : pointwiseDiv (fun y ↦ waveActionDensity P v aSq θ D ρ ε t y • v t y) r =
      ⟪v t r, gradient (g t) r⟫_ℝ := by
    have heq : (fun y ↦ waveActionDensity P v aSq θ D ρ ε t y • v t y) =
        fun y ↦ g t y • v t y := by ext y; rw [hwave_eq t htI y]
    rw [heq, pointwiseDiv_smul hg_r hv_r, hdiv, mul_zero, zero_add]
  have hmg0 : materialDeriv v g t r = 0 := by
    rw [materialDeriv_apply, ← hdt, ← hdr]; exact hwave_cons
  have hmg : materialDeriv v g t r =
      c * Real.sqrt (ρ t r * P.rhoRef) * materialDeriv v aSq t r := by
    have hge : g = fun s y ↦ c * (Real.sqrt (ρ s y * P.rhoRef) * aSq s y) := by
      ext s y; simp [g, mul_assoc]
    rw [hge, materialDeriv_const_mul c (hsq_t.mul haSq_t)
      (hsq_r.mul (haSq_r.differentiableAt (by norm_num))),
      materialDeriv_mul hsq_t hsq_r haSq_t (haSq_r.differentiableAt (by norm_num)),
      materialDeriv_sqrt_mul_const_eq_zero hρ_pos P.hrhoRef hρ_t hρ_r hρ_adv]
    ring
  rw [hmg0] at hmg
  have hc_ne : c ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 P.hsigma) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hε))
  have hprod_ne : c * Real.sqrt (ρ t r * P.rhoRef) ≠ 0 :=
    mul_ne_zero hc_ne (ne_of_gt (Real.sqrt_pos.mpr (mul_pos hρ_pos P.hrhoRef)))
  exact (mul_eq_zero.mp hmg.symm).resolve_left hprod_ne

/-- Reduced SVE Euler–Poincaré equation (`\eqref{EPeqn-SVE}`):
$(\partial_t + \mathcal{L}_{\hat{\mathbf{v}}})(\hat{\mathbf{v}}\cdot d\mathbf{r} +
\mathcal{N}\,d(\frac{d\theta}{dt})) = -\rho^{-1}\,dp + d(\frac{1}{2}|\hat{\mathbf{v}}|^2)$. -/
theorem sve_eulerPoincare_reduced {P : ComParams} {v : ℝ → PlanarVec → PlanarVec}
    {aSq θ D ρ p : ℝ → PlanarVec → ℝ} {ε t : ℝ} {r : PlanarVec} {I : Set ℝ}
    (hsve : SatisfiesSveVariations P v aSq θ D ρ p ε I) (ht : t ∈ I) :
    eulerianFormDeriv v (fun s y ↦
      sharpOneForm (v s) y + sveN P aSq ε s y • spatialDiff (materialDeriv v θ s) y) t r =
      -((1 / ρ t r) • spatialDiff (p t) r) +
        spatialDiff (fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2) r := by
  rcases satisfiesSveVariations_iff.mp hsve with ⟨_, hadv, hvar⟩
  rcases (satisfiesAdvectionLaws_iff.mp hadv) t ht r with ⟨_, _, hρ_r, _, _, _, _, _, _⟩
  rcases hvar t ht r with ⟨hρ_pos, hv_cont, _, _, _, hp_r, _, _, _, _, _, _, hep⟩
  rw [hep]
  set k : PlanarVec → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖v t y‖ ^ 2
  have hv_r : DifferentiableAt ℝ (v t) r := hv_cont.differentiableAt (by norm_num)
  have hk_r : DifferentiableAt ℝ k r := by
    have hinner : (fun y ↦ ‖v t y‖ ^ 2) = fun y ↦ ⟪v t y, v t y⟫_ℝ := by
      ext y; rw [real_inner_self_eq_norm_sq]
    exact (hinner ▸ (hv_r.inner ℝ hv_r)).const_mul (1 / 2 : ℝ)
  have hfun : (fun y ↦ (ρ t y / 2) * ‖v t y‖ ^ 2 - p t y) = fun y ↦ ρ t y * k y - p t y := by
    ext y; simp only [k]; ring
  ext ξ
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    spatialDiff_apply, hfun]
  rw [fderiv_fun_sub (hρ_r.fun_mul hk_r) hp_r, fderiv_fun_mul hρ_r hk_r]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, k]
  field_simp [ne_of_gt hρ_pos]; ring

end Papers.arxiv_2202_04446
