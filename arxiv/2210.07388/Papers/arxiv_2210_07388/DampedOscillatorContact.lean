module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Maciel, Inocencio Ortiz, Christian E.
   Schaerer, "A Herglotz-based integrator for nonholonomic mechanical systems",
   arXiv:2210.07388 (arXiv:2210.07388v1), https://arxiv.org/abs/2210.07388. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_07388.DiscreteDiscretization

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Damped Oscillator Contact Integrators and First-Order vs. Second-Order Action Discretizations

Contact-geometric realizations and multi-step trajectory comparisons for Maciel–Ortiz–Schaerer
(`arXiv:2210.07388v1`, Section 3.2 and Remark 3.1):
1. Explicit global contact diffeomorphisms on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$
   equipped with `TauCeti.innerProductContactForm ℝ` for the Rayleigh-damped harmonic oscillator
   under both the first-order ($z_j$-only) and second-order (midpoint-action) discretizations,
   proving exact conformal pullback factors, `PreservesCoorientation`, and `IsContactomorphism`
   under standard Lean axioms.
2. General $N$-step stationary rollout theorems for discrete Herglotz steps, a concrete multi-step
   comparison witness separating the first-order and second-order damped oscillator integrators
   (`83 / 128` vs. `5 / 8` at step `2`), and negative contact-geometry witnesses.

## Main declarations
- Damped oscillator Lagrangians & integrators: `dampedOscillatorContactLagrangian`,
  `dampedOscillatorFirstOrderLd`, `dampedOscillatorMidpointLd`,
  `dampedOscillatorFirstOrderStep`, `mpullback_dampedOscillatorFirstOrderStep`,
  `preservesCoorientation_dampedOscillatorFirstOrderStep`,
  `isContactomorphism_dampedOscillatorFirstOrderStep`, `dampedOscillatorMidpointStep`,
  `mpullback_dampedOscillatorMidpointStep`, `preservesCoorientation_dampedOscillatorMidpointStep`,
  `isContactomorphism_dampedOscillatorMidpointStep`.
- Multi-step rollouts & witnesses: `isDiscreteHerglotzAction_iterate_of_step`,
  `isDiscreteHerglotzEL_iterate_of_step`, `isDiscreteHerglotzStationary_iterate_of_step`,
  `isDiscreteHerglotzStationary_dampedOscillatorFirstOrderStep_iterate`,
  `isDiscreteHerglotzStationary_dampedOscillatorMidpointStep_iterate`,
  `dampedOscillator_firstOrder_vs_midpoint_witness`, `nonContactMomentumScale`,
  `not_isContactomorphism_nonContactMomentumScale`,
  `not_isStrictContactomorphism_dampedOscillatorFirstOrderStep`,
  `not_isStrictContactomorphism_dampedOscillatorMidpointStep`.

## Source correspondence
- `Article-NonHolonomic_corrected_ARXIV.tex` (`arXiv:2210.07388v1`):
  Section 3.2 (eqs. (3.2) and (3.3), contact preservation, and
  Remark 3.1 comparing first-order $z_j$-only and second-order $(z_j, z_{j+1})$ discretizations).
-/

@[expose] public section

namespace Papers.arxiv_2210_07388

open Filter VariationalIntegrator
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

/-! ### 1. Damped Harmonic Oscillator Discrete Contact Lagrangians -/

section DampedOscillatorLagrangians

/-- Continuous contact-type Lagrangian $L(q, v, z) = \frac{m}{2} v^2 - \frac{k}{2} q^2 - \alpha z$
for the Rayleigh-damped harmonic oscillator. -/
noncomputable def dampedOscillatorContactLagrangian (m k α : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  (m / 2) * p.1.2 ^ 2 - (k / 2) * p.1.1 ^ 2 - α * p.2
lemma dampedOscillatorContactLagrangian_def (m k α : ℝ) (p : (ℝ × ℝ) × ℝ) :
    dampedOscillatorContactLagrangian m k α p =
      (m / 2) * p.1.2 ^ 2 - (k / 2) * p.1.1 ^ 2 - α * p.2 := rfl

/-- First-order (`z_j`-only, trapezoidal potential) discrete contact Lagrangian for the damped
harmonic oscillator. -/
noncomputable def dampedOscillatorFirstOrderLd (m k α h q₀ q₁ z₀ z₁ : ℝ) : ℝ :=
  let _ := z₁
  (m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2) - α * z₀
lemma dampedOscillatorFirstOrderLd_def (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    dampedOscillatorFirstOrderLd m k α h q₀ q₁ z₀ z₁ =
      (m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2) - α * z₀ := rfl

/-- `dampedOscillatorFirstOrderLd` equals the trapezoidal spatial quadrature of
`dampedOscillatorContactLagrangian` combined with `leftPointActionDiscretization`. -/
theorem dampedOscillatorFirstOrderLd_eq_trapezoidal (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    dampedOscillatorFirstOrderLd m k α h q₀ q₁ z₀ z₁ =
      (inducedDiscreteContactLagrangian (dampedOscillatorContactLagrangian m k α)
          (leftPointDiscretization h) leftPointActionDiscretization q₀ q₁ z₀ z₁ +
        inducedDiscreteContactLagrangian (dampedOscillatorContactLagrangian m k α)
          (fun a b ↦ (b, h⁻¹ * (b - a))) leftPointActionDiscretization q₀ q₁ z₀ z₁) / 2 := by
  simp only [dampedOscillatorFirstOrderLd_def, inducedDiscreteContactLagrangian_apply,
    dampedOscillatorContactLagrangian_def, leftPointDiscretization_def,
    leftPointActionDiscretization_apply, smul_eq_mul]
  ring

/-- Second-order (midpoint action, trapezoidal potential) discrete contact Lagrangian for the
damped harmonic oscillator. -/
noncomputable def dampedOscillatorMidpointLd (m k α h q₀ q₁ z₀ z₁ : ℝ) : ℝ :=
  (m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2) - α * (z₀ + z₁) / 2
lemma dampedOscillatorMidpointLd_def (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    dampedOscillatorMidpointLd m k α h q₀ q₁ z₀ z₁ =
      (m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2) - α * (z₀ + z₁) / 2 := rfl

/-- `dampedOscillatorMidpointLd` equals the trapezoidal spatial quadrature of
`dampedOscillatorContactLagrangian` combined with `midpointActionDiscretization`. -/
theorem dampedOscillatorMidpointLd_eq_trapezoidal (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    dampedOscillatorMidpointLd m k α h q₀ q₁ z₀ z₁ =
      (inducedDiscreteContactLagrangian (dampedOscillatorContactLagrangian m k α)
          (leftPointDiscretization h) midpointActionDiscretization q₀ q₁ z₀ z₁ +
        inducedDiscreteContactLagrangian (dampedOscillatorContactLagrangian m k α)
          (fun a b ↦ (b, h⁻¹ * (b - a))) midpointActionDiscretization q₀ q₁ z₀ z₁) / 2 := by
  simp only [dampedOscillatorMidpointLd_def, inducedDiscreteContactLagrangian_apply,
    dampedOscillatorContactLagrangian_def, leftPointDiscretization_def,
    midpointActionDiscretization_apply, smul_eq_mul]
  ring

private noncomputable def oscillatorTemplateLd (m k c₀ c₁ h q₀ q₁ z₀ z₁ : ℝ) : ℝ :=
  (m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2) - c₀ * z₀ - c₁ * z₁

private lemma hasStrictFDerivAt_oscillatorTemplateLd (m k c₀ c₁ h q₀ q₁ z₀ z₁ : ℝ) :
    ∃ L' : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun t : ℝ × ℝ × ℝ × ℝ ↦
      oscillatorTemplateLd m k c₀ c₁ h t.1 t.2.1 t.2.2.1 t.2.2.2) L' (q₀, q₁, z₀, z₁) := by
  have hcd : ContDiff ℝ ∞ (fun t : ℝ × ℝ × ℝ × ℝ ↦
      oscillatorTemplateLd m k c₀ c₁ h t.1 t.2.1 t.2.2.1 t.2.2.2) :=
    (((contDiff_const.mul ((((contDiff_fst.comp contDiff_snd).sub contDiff_fst).div_const h).pow
      2)).sub (contDiff_const.mul ((contDiff_fst.pow 2).add
      ((contDiff_fst.comp contDiff_snd).pow 2)))).sub
      (contDiff_const.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).sub
      (contDiff_const.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact ⟨_, hcd.contDiffAt.hasStrictFDerivAt_fderiv (by simp)⟩

private lemma oscillatorTemplateLd_D1 (m k c₀ c₁ h q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD1 (oscillatorTemplateLd m k c₀ c₁ h) q₀ q₁ z₀ z₁ v =
      (-(m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₀) * v := by
  have h1 := (((((hasDerivAt_id' q₀).const_sub q₁).div_const h).fun_pow 2).const_mul (m / 2))
  have h2 := (((hasDerivAt_id' q₀).fun_pow 2).add_const (q₁ ^ 2)).const_mul (k / 4)
  have hd : HasDerivAt (fun x : ℝ ↦ oscillatorTemplateLd m k c₀ c₁ h x q₁ z₀ z₁)
      (-(m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₀) q₀ := by
    refine (((h1.sub h2).sub_const (c₀ * z₀)).sub_const (c₁ * z₁)).congr_deriv ?_
    norm_num [div_eq_mul_inv, inv_pow]; ring
  rw [discreteHerglotzD1_apply]
  change fderiv ℝ (fun x : ℝ ↦ oscillatorTemplateLd m k c₀ c₁ h x q₁ z₀ z₁) q₀ v = _
  rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]

private lemma oscillatorTemplateLd_D2 (m k c₀ c₁ h q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD2 (oscillatorTemplateLd m k c₀ c₁ h) q₀ q₁ z₀ z₁ v =
      ((m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₁) * v := by
  have h1 := (((((hasDerivAt_id' q₁).sub_const q₀).div_const h).fun_pow 2).const_mul (m / 2))
  have h2 := (((hasDerivAt_id' q₁).fun_pow 2).const_add (q₀ ^ 2)).const_mul (k / 4)
  have hd : HasDerivAt (fun y : ℝ ↦ oscillatorTemplateLd m k c₀ c₁ h q₀ y z₀ z₁)
      ((m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₁) q₁ := by
    refine (((h1.sub h2).sub_const (c₀ * z₀)).sub_const (c₁ * z₁)).congr_deriv ?_
    norm_num [div_eq_mul_inv, inv_pow]; ring
  rw [discreteHerglotzD2_apply]
  change fderiv ℝ (fun y : ℝ ↦ oscillatorTemplateLd m k c₀ c₁ h q₀ y z₀ z₁) q₁ v = _
  rw [hd.hasFDerivAt.fderiv]; simp [mul_comm]

private lemma oscillatorTemplateLd_D3 (m k c₀ c₁ h q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD3 (oscillatorTemplateLd m k c₀ c₁ h) q₀ q₁ z₀ z₁ = -c₀ := by
  have hlin := ((hasDerivAt_id' z₀).const_mul c₀).const_sub
    ((m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2))
  have hd : HasDerivAt (fun w : ℝ ↦ oscillatorTemplateLd m k c₀ c₁ h q₀ q₁ w z₁) (-c₀) z₀ :=
    (hlin.sub_const (c₁ * z₁)).congr_deriv (by ring)
  rw [discreteHerglotzD3_def]; exact hd.deriv

private lemma oscillatorTemplateLd_D4 (m k c₀ c₁ h q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD4 (oscillatorTemplateLd m k c₀ c₁ h) q₀ q₁ z₀ z₁ = -c₁ := by
  have hlin := ((hasDerivAt_id' z₁).const_mul c₁).const_sub
    ((m / 2) * ((q₁ - q₀) / h) ^ 2 - (k / 4) * (q₀ ^ 2 + q₁ ^ 2) - c₀ * z₀)
  have hd : HasDerivAt (fun w : ℝ ↦ oscillatorTemplateLd m k c₀ c₁ h q₀ q₁ z₀ w) (-c₁) z₁ :=
    hlin.congr_deriv (by ring)
  rw [discreteHerglotzD4_def]; exact hd.deriv

private lemma dampedOscillatorFirstOrderLd_eq_template (m k α h : ℝ) :
    dampedOscillatorFirstOrderLd m k α h = oscillatorTemplateLd m k α 0 h := by
  funext q₀ q₁ z₀ z₁; simp [dampedOscillatorFirstOrderLd_def, oscillatorTemplateLd]

private lemma dampedOscillatorMidpointLd_eq_template (m k α h : ℝ) :
    dampedOscillatorMidpointLd m k α h = oscillatorTemplateLd m k (α / 2) (α / 2) h := by
  funext q₀ q₁ z₀ z₁; simp only [dampedOscillatorMidpointLd_def, oscillatorTemplateLd]; ring

/-- Strict Fréchet differentiability of `dampedOscillatorFirstOrderLd` at any point. -/
theorem hasStrictFDerivAt_dampedOscillatorFirstOrderLd (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    ∃ L' : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun t : ℝ × ℝ × ℝ × ℝ ↦
      dampedOscillatorFirstOrderLd m k α h t.1 t.2.1 t.2.2.1 t.2.2.2) L' (q₀, q₁, z₀, z₁) :=
  dampedOscillatorFirstOrderLd_eq_template m k α h ▸
    hasStrictFDerivAt_oscillatorTemplateLd m k α 0 h q₀ q₁ z₀ z₁

/-- First spatial partial derivative of `dampedOscillatorFirstOrderLd`. -/
theorem dampedOscillatorFirstOrderLd_D1 (m k α h q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD1 (dampedOscillatorFirstOrderLd m k α h) q₀ q₁ z₀ z₁ v =
      (-(m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₀) * v :=
  dampedOscillatorFirstOrderLd_eq_template m k α h ▸
    oscillatorTemplateLd_D1 m k α 0 h q₀ q₁ z₀ z₁ v

/-- Second spatial partial derivative of `dampedOscillatorFirstOrderLd`. -/
theorem dampedOscillatorFirstOrderLd_D2 (m k α h q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD2 (dampedOscillatorFirstOrderLd m k α h) q₀ q₁ z₀ z₁ v =
      ((m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₁) * v :=
  dampedOscillatorFirstOrderLd_eq_template m k α h ▸
    oscillatorTemplateLd_D2 m k α 0 h q₀ q₁ z₀ z₁ v

/-- First action partial derivative `∂₃` of `dampedOscillatorFirstOrderLd`. -/
theorem dampedOscillatorFirstOrderLd_D3 (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD3 (dampedOscillatorFirstOrderLd m k α h) q₀ q₁ z₀ z₁ = -α :=
  dampedOscillatorFirstOrderLd_eq_template m k α h ▸
    oscillatorTemplateLd_D3 m k α 0 h q₀ q₁ z₀ z₁

/-- Second action partial derivative `∂₄` of `dampedOscillatorFirstOrderLd` (identically `0`). -/
theorem dampedOscillatorFirstOrderLd_D4 (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD4 (dampedOscillatorFirstOrderLd m k α h) q₀ q₁ z₀ z₁ = 0 := by
  rw [dampedOscillatorFirstOrderLd_eq_template]
  simpa using oscillatorTemplateLd_D4 m k α 0 h q₀ q₁ z₀ z₁

/-- Strict Fréchet differentiability of `dampedOscillatorMidpointLd` at any point. -/
theorem hasStrictFDerivAt_dampedOscillatorMidpointLd (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    ∃ L' : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun t : ℝ × ℝ × ℝ × ℝ ↦
      dampedOscillatorMidpointLd m k α h t.1 t.2.1 t.2.2.1 t.2.2.2) L' (q₀, q₁, z₀, z₁) :=
  dampedOscillatorMidpointLd_eq_template m k α h ▸
    hasStrictFDerivAt_oscillatorTemplateLd m k (α / 2) (α / 2) h q₀ q₁ z₀ z₁

/-- First spatial partial derivative of `dampedOscillatorMidpointLd`. -/
theorem dampedOscillatorMidpointLd_D1 (m k α h q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD1 (dampedOscillatorMidpointLd m k α h) q₀ q₁ z₀ z₁ v =
      (-(m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₀) * v :=
  dampedOscillatorMidpointLd_eq_template m k α h ▸
    oscillatorTemplateLd_D1 m k (α / 2) (α / 2) h q₀ q₁ z₀ z₁ v

/-- Second spatial partial derivative of `dampedOscillatorMidpointLd`. -/
theorem dampedOscillatorMidpointLd_D2 (m k α h q₀ q₁ z₀ z₁ v : ℝ) :
    discreteHerglotzD2 (dampedOscillatorMidpointLd m k α h) q₀ q₁ z₀ z₁ v =
      ((m / h ^ 2) * (q₁ - q₀) - (k / 2) * q₁) * v :=
  dampedOscillatorMidpointLd_eq_template m k α h ▸
    oscillatorTemplateLd_D2 m k (α / 2) (α / 2) h q₀ q₁ z₀ z₁ v

/-- First action partial derivative `∂₃` of `dampedOscillatorMidpointLd`. -/
theorem dampedOscillatorMidpointLd_D3 (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD3 (dampedOscillatorMidpointLd m k α h) q₀ q₁ z₀ z₁ = -(α / 2) :=
  dampedOscillatorMidpointLd_eq_template m k α h ▸
    oscillatorTemplateLd_D3 m k (α / 2) (α / 2) h q₀ q₁ z₀ z₁

/-- Second action partial derivative `∂₄` of `dampedOscillatorMidpointLd`. -/
theorem dampedOscillatorMidpointLd_D4 (m k α h q₀ q₁ z₀ z₁ : ℝ) :
    discreteHerglotzD4 (dampedOscillatorMidpointLd m k α h) q₀ q₁ z₀ z₁ = -(α / 2) :=
  dampedOscillatorMidpointLd_eq_template m k α h ▸
    oscillatorTemplateLd_D4 m k (α / 2) (α / 2) h q₀ q₁ z₀ z₁

end DampedOscillatorLagrangians

/-! ### 2. Global Contact Diffeomorphisms for First- and Second-Order Integrators -/

section DampedOscillatorIntegrators

private lemma contMDiff_oscillatorStepMap (a b c d e f g s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x : ℝ × ℝ × ℝ ↦
      let q := a * x.1 + b * x.2.1
      let p := (c * (q - x.1) + d * q) / s
      let z := (e * x.2.2 + f * (q - x.1) ^ 2 + g * (x.1 ^ 2 + q ^ 2)) / s
      (q, p, z)) := by
  have hq0 : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ x.1) := contDiff_fst
  have hp0 : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ x.2.1) := contDiff_fst.comp contDiff_snd
  have hz0 : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ x.2.2) := contDiff_snd.comp contDiff_snd
  have hq : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦ a * x.1 + b * x.2.1) :=
    (contDiff_const.mul hq0).add (contDiff_const.mul hp0)
  have hp : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦
      (c * ((a * x.1 + b * x.2.1) - x.1) + d * (a * x.1 + b * x.2.1)) / s) :=
    ((contDiff_const.mul (hq.sub hq0)).add (contDiff_const.mul hq)).div_const s
  have hz : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ ↦
      (e * x.2.2 + f * ((a * x.1 + b * x.2.1) - x.1) ^ 2 +
        g * (x.1 ^ 2 + (a * x.1 + b * x.2.1) ^ 2)) / s) :=
    (((contDiff_const.mul hz0).add (contDiff_const.mul ((hq.sub hq0).pow 2))).add
      (contDiff_const.mul ((hq0.pow 2).add (hq.pow 2)))).div_const s
  exact (hq.prodMk (hp.prodMk hz)).contMDiff

/-- Global diffeomorphism on `ℝ × ℝ × ℝ` realizing the first-order (`z_j`-only, trapezoidal
potential) contact integrator for the Rayleigh-damped harmonic oscillator under `m ≠ 0`, `h ≠ 0`,
and `1 - α * h ≠ 0`. -/
noncomputable def dampedOscillatorFirstOrderStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun x :=
    let q₁ := (1 - k * h ^ 2 / (2 * m)) * x.1 + (h * (1 - α * h) / m) * x.2.1
    let p₁ := ((m / h) * (q₁ - x.1) + (-(k * h / 2)) * q₁) / 1
    let z₁ := ((1 - α * h) * x.2.2 + (m / (2 * h)) * (q₁ - x.1) ^ 2 +
      (-(k * h / 4)) * (x.1 ^ 2 + q₁ ^ 2)) / 1
    (q₁, p₁, z₁)
  invFun y :=
    let q₀ := (1 - k * h ^ 2 / (2 * m)) * y.1 + (-(h / m)) * y.2.1
    let p₀ := ((-(m / h)) * (q₀ - y.1) + (k * h / 2) * q₀) / (1 - α * h)
    let z₀ := (1 * y.2.2 + (-(m / (2 * h))) * (q₀ - y.1) ^ 2 +
      (k * h / 4) * (y.1 ^ 2 + q₀ ^ 2)) / (1 - α * h)
    (q₀, p₀, z₀)
  left_inv x := by
    have hα' : 1 - h * α ≠ 0 := by rwa [mul_comm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp [hm, hh, hα, hα'] <;> ring
  right_inv y := by
    have hα' : 1 - h * α ≠ 0 := by rwa [mul_comm]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp [hm, hh, hα, hα'] <;> ring
  contMDiff_toFun := by exact contMDiff_oscillatorStepMap _ _ _ _ _ _ _ 1
  contMDiff_invFun := by exact contMDiff_oscillatorStepMap _ _ _ _ _ _ _ (1 - α * h)

@[simp, grind =] lemma dampedOscillatorFirstOrderStep_apply (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) (x : ℝ × ℝ × ℝ) :
    dampedOscillatorFirstOrderStep m k α h hm hh hα x =
      (let q₁ := (1 - k * h ^ 2 / (2 * m)) * x.1 + (h * (1 - α * h) / m) * x.2.1
       let p₁ := (m / h) * (q₁ - x.1) - (k * h / 2) * q₁
       let z₁ := (1 - α * h) * x.2.2 + (m / (2 * h)) * (q₁ - x.1) ^ 2 -
         (k * h / 4) * (x.1 ^ 2 + q₁ ^ 2)
       (q₁, p₁, z₁)) := by
  change (dampedOscillatorFirstOrderStep m k α h hm hh hα).toFun x = _
  simp only [dampedOscillatorFirstOrderStep, div_one, neg_mul, ← sub_eq_add_neg]

@[simp, grind =] lemma dampedOscillatorFirstOrderStep_symm_apply (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) (y : ℝ × ℝ × ℝ) :
    (dampedOscillatorFirstOrderStep m k α h hm hh hα).symm y =
      (let q₀ := (1 - k * h ^ 2 / (2 * m)) * y.1 - (h / m) * y.2.1
       let p₀ := ((m / h) * (y.1 - q₀) + (k * h / 2) * q₀) / (1 - α * h)
       let z₀ := (y.2.2 - (m / (2 * h)) * (y.1 - q₀) ^ 2 +
         (k * h / 4) * (q₀ ^ 2 + y.1 ^ 2)) / (1 - α * h)
       (q₀, p₀, z₀)) := by
  change (dampedOscillatorFirstOrderStep m k α h hm hh hα).invFun y = _
  simp only [dampedOscillatorFirstOrderStep, one_mul, neg_mul, ← sub_eq_add_neg]
  refine Prod.ext rfl
    (Prod.ext (congrArg (· / (1 - α * h)) (by ring)) (congrArg (· / (1 - α * h)) (by ring)))

private lemma dampedOscillatorFirstOrderStep_stepEqs {m k α h : ℝ}
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) (x : ℝ × ℝ × ℝ) :
    let e := dampedOscillatorFirstOrderStep m k α h hm hh hα
    ((e x).2.2 - x.2.2 =
      h * dampedOscillatorFirstOrderLd m k α h x.1 (e x).1 x.2.2 (e x).2.2) ∧
    (∀ v : ℝ, ⟪x.2.1, v⟫_ℝ =
      discreteContactMomentumMinus (dampedOscillatorFirstOrderLd m k α h)
        h x.1 (e x).1 x.2.2 (e x).2.2 v) ∧
    (∀ v : ℝ, ⟪(e x).2.1, v⟫_ℝ =
      discreteContactMomentumPlus (dampedOscillatorFirstOrderLd m k α h)
        h x.1 (e x).1 x.2.2 (e x).2.2 v) := by
  intro e
  refine ⟨?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [e, dampedOscillatorFirstOrderStep_apply, dampedOscillatorFirstOrderLd_def]
    field_simp [hm, hh]; ring
  · simp only [e, discreteContactMomentumMinus_apply, dampedOscillatorFirstOrderLd_D1,
      dampedOscillatorFirstOrderLd_D3, dampedOscillatorFirstOrderStep_apply,
      RCLike.inner_apply, conj_trivial]
    have hD1 : -(m / h ^ 2) *
        (((1 - k * h ^ 2 / (2 * m)) * x.1 + (h * (1 - α * h) / m) * x.2.1) - x.1) -
        k / 2 * x.1 = -(1 - α * h) * (x.2.1 / h) := by
      field_simp [hm, hh]; ring
    rw [hD1, show 1 + h * -α = 1 - α * h by ring]
    calc v * x.2.1 = (h / (1 - α * h) * (1 - α * h)) * (x.2.1 / h) * v := by
          rw [div_mul_cancel₀ h hα, mul_div_cancel₀ x.2.1 hh]; ring
      _ = -(h / (1 - α * h)) * (-(1 - α * h) * (x.2.1 / h) * v) := by ring
  · simp only [e, discreteContactMomentumPlus_apply, dampedOscillatorFirstOrderLd_D2,
      dampedOscillatorFirstOrderLd_D4, dampedOscillatorFirstOrderStep_apply,
      RCLike.inner_apply, conj_trivial]
    field_simp [hm, hh]; ring

/-- Exact conformal pullback of `TauCeti.innerProductContactForm ℝ` under
`dampedOscillatorFirstOrderStep`: the conformal factor is `1 - α * h`. -/
theorem mpullback_dampedOscillatorFirstOrderStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) (x : ℝ × ℝ × ℝ) :
    (TauCeti.SmoothForm.mpullback (dampedOscillatorFirstOrderStep m k α h hm hh hα)
        (dampedOscillatorFirstOrderStep m k α h hm hh hα).contMDiff
        (TauCeti.innerProductContactForm ℝ)).1 x =
      (1 - α * h) • (TauCeti.innerProductContactForm ℝ).1 x := by
  let e := dampedOscillatorFirstOrderStep m k α h hm hh hα
  obtain ⟨_, hpM, hpP⟩ := dampedOscillatorFirstOrderStep_stepEqs hm hh hα x
  have hmp := mpullback_innerProductContactForm_of_discreteHerglotzStep
    (contMDiff_iff_contDiff.mp e.contMDiff)
    (hasStrictFDerivAt_dampedOscillatorFirstOrderLd m k α h x.1 (e x).1 x.2.2 (e x).2.2
      |>.choose_spec.hasFDerivAt.differentiableAt)
    (Eventually.of_forall fun y ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα y).1)
    hpM hpP (by rw [dampedOscillatorFirstOrderLd_D3]; convert hα using 1; ring)
    (by rw [dampedOscillatorFirstOrderLd_D4]; norm_num)
  convert hmp using 2; rw [dampedOscillatorFirstOrderLd_D3, dampedOscillatorFirstOrderLd_D4]; ring

/-- Under `1 - α * h > 0`, `dampedOscillatorFirstOrderStep` preserves the coorientation of
`TauCeti.innerProductContactForm ℝ`. -/
theorem preservesCoorientation_dampedOscillatorFirstOrderStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 0 < 1 - α * h) :
    (dampedOscillatorFirstOrderStep m k α h hm hh hα.ne').PreservesCoorientation
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) :=
  preservesCoorientation_of_discreteHerglotzStep
    (dampedOscillatorFirstOrderStep m k α h hm hh hα.ne')
    (Ld := dampedOscillatorFirstOrderLd m k α h) (h := h)
    (fun _ ↦ (hasStrictFDerivAt_dampedOscillatorFirstOrderLd m k α h _ _ _ _).choose_spec
      |>.hasFDerivAt.differentiableAt)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα.ne' x).1)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα.ne' x).2.1)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα.ne' x).2.2)
    (fun _ ↦ by rw [dampedOscillatorFirstOrderLd_D3]; convert hα.ne' using 1; ring)
    (fun _ ↦ by rw [dampedOscillatorFirstOrderLd_D4]; norm_num)
    (fun _ ↦ by
      rw [dampedOscillatorFirstOrderLd_D3, dampedOscillatorFirstOrderLd_D4]
      convert hα using 1; ring)

/-- Under `m ≠ 0`, `h ≠ 0`, and `1 - α * h ≠ 0`, `dampedOscillatorFirstOrderStep` is a
contactomorphism of `TauCeti.innerProductContactForm ℝ`. -/
theorem isContactomorphism_dampedOscillatorFirstOrderStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) :
    (dampedOscillatorFirstOrderStep m k α h hm hh hα).IsContactomorphism
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) :=
  isContactomorphism_of_discreteHerglotzStep
    (dampedOscillatorFirstOrderStep m k α h hm hh hα)
    (Ld := dampedOscillatorFirstOrderLd m k α h) (h := h)
    (fun _ ↦ (hasStrictFDerivAt_dampedOscillatorFirstOrderLd m k α h _ _ _ _).choose_spec
      |>.hasFDerivAt.differentiableAt)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα x).1)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα x).2.1)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα x).2.2)
    (fun _ ↦ by rw [dampedOscillatorFirstOrderLd_D3]; convert hα using 1; ring)
    (fun _ ↦ by rw [dampedOscillatorFirstOrderLd_D4]; norm_num)

/-- Global diffeomorphism on `ℝ × ℝ × ℝ` realizing the second-order (midpoint action) contact
integrator for the Rayleigh-damped harmonic oscillator under `m ≠ 0`, `h ≠ 0`,
`1 - α * h / 2 ≠ 0`, and `1 + α * h / 2 ≠ 0`. -/
noncomputable def dampedOscillatorMidpointStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun x :=
    let q₁ := (1 - k * h ^ 2 / (2 * m)) * x.1 + (h * (1 - α * h / 2) / m) * x.2.1
    let p₁ := ((m / h) * (q₁ - x.1) + (-(k * h / 2)) * q₁) / (1 + α * h / 2)
    let z₁ := ((1 - α * h / 2) * x.2.2 + (m / (2 * h)) * (q₁ - x.1) ^ 2 +
      (-(k * h / 4)) * (x.1 ^ 2 + q₁ ^ 2)) / (1 + α * h / 2)
    (q₁, p₁, z₁)
  invFun y :=
    let q₀ := (1 - k * h ^ 2 / (2 * m)) * y.1 + (-(h * (1 + α * h / 2) / m)) * y.2.1
    let p₀ := ((-(m / h)) * (q₀ - y.1) + (k * h / 2) * q₀) / (1 - α * h / 2)
    let z₀ := ((1 + α * h / 2) * y.2.2 + (-(m / (2 * h))) * (q₀ - y.1) ^ 2 +
      (k * h / 4) * (y.1 ^ 2 + q₀ ^ 2)) / (1 - α * h / 2)
    (q₀, p₀, z₀)
  left_inv x := by
    have hm1 : 2 - α * h ≠ 0 := fun h0 ↦ hαMinus (by linarith)
    have hm2 : 2 - h * α ≠ 0 := fun h0 ↦ hαMinus (by linarith)
    have hp1 : 2 + α * h ≠ 0 := fun h0 ↦ hαPlus (by linarith)
    have hp2 : 2 + h * α ≠ 0 := fun h0 ↦ hαPlus (by linarith)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp only <;> field_simp [hm, hh, hm1, hm2, hp1, hp2] <;> ring
  right_inv y := by
    have hm1 : 2 - α * h ≠ 0 := fun h0 ↦ hαMinus (by linarith)
    have hm2 : 2 - h * α ≠ 0 := fun h0 ↦ hαMinus (by linarith)
    have hp1 : 2 + α * h ≠ 0 := fun h0 ↦ hαPlus (by linarith)
    have hp2 : 2 + h * α ≠ 0 := fun h0 ↦ hαPlus (by linarith)
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      dsimp only <;> field_simp [hm, hh, hm1, hm2, hp1, hp2] <;> ring
  contMDiff_toFun := by exact contMDiff_oscillatorStepMap _ _ _ _ _ _ _ (1 + α * h / 2)
  contMDiff_invFun := by exact contMDiff_oscillatorStepMap _ _ _ _ _ _ _ (1 - α * h / 2)

@[simp, grind =] lemma dampedOscillatorMidpointStep_apply (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0)
    (x : ℝ × ℝ × ℝ) :
    dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus x =
      (let q₁ := (1 - k * h ^ 2 / (2 * m)) * x.1 + (h * (1 - α * h / 2) / m) * x.2.1
       let p₁ := ((m / h) * (q₁ - x.1) - (k * h / 2) * q₁) / (1 + α * h / 2)
       let z₁ := ((1 - α * h / 2) * x.2.2 + (m / (2 * h)) * (q₁ - x.1) ^ 2 -
         (k * h / 4) * (x.1 ^ 2 + q₁ ^ 2)) / (1 + α * h / 2)
       (q₁, p₁, z₁)) := by
  change (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus).toFun x = _
  simp only [dampedOscillatorMidpointStep, neg_mul, ← sub_eq_add_neg]

@[simp, grind =] lemma dampedOscillatorMidpointStep_symm_apply (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0)
    (y : ℝ × ℝ × ℝ) :
    (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus).symm y =
      (let q₀ := (1 - k * h ^ 2 / (2 * m)) * y.1 - (h * (1 + α * h / 2) / m) * y.2.1
       let p₀ := ((m / h) * (y.1 - q₀) + (k * h / 2) * q₀) / (1 - α * h / 2)
       let z₀ := ((1 + α * h / 2) * y.2.2 - (m / (2 * h)) * (y.1 - q₀) ^ 2 +
         (k * h / 4) * (q₀ ^ 2 + y.1 ^ 2)) / (1 - α * h / 2)
       (q₀, p₀, z₀)) := by
  change (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus).invFun y = _
  simp only [dampedOscillatorMidpointStep, neg_mul, ← sub_eq_add_neg]
  refine Prod.ext rfl
    (Prod.ext (congrArg (· / (1 - α * h / 2)) (by ring))
      (congrArg (· / (1 - α * h / 2)) (by ring)))

private lemma dampedOscillatorMidpointStep_stepEqs {m k α h : ℝ}
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0)
    (x : ℝ × ℝ × ℝ) :
    let e := dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus
    ((e x).2.2 - x.2.2 =
      h * dampedOscillatorMidpointLd m k α h x.1 (e x).1 x.2.2 (e x).2.2) ∧
    (∀ v : ℝ, ⟪x.2.1, v⟫_ℝ =
      discreteContactMomentumMinus (dampedOscillatorMidpointLd m k α h)
        h x.1 (e x).1 x.2.2 (e x).2.2 v) ∧
    (∀ v : ℝ, ⟪(e x).2.1, v⟫_ℝ =
      discreteContactMomentumPlus (dampedOscillatorMidpointLd m k α h)
        h x.1 (e x).1 x.2.2 (e x).2.2 v) := by
  intro e
  have hp1 : 2 + α * h ≠ 0 := fun h0 ↦ hαPlus (by linarith)
  have hp2 : 2 + h * α ≠ 0 := fun h0 ↦ hαPlus (by linarith)
  refine ⟨?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · simp only [e, dampedOscillatorMidpointStep_apply, dampedOscillatorMidpointLd_def]
    field_simp [hm, hh, hp1, hp2]; ring
  · simp only [e, discreteContactMomentumMinus_apply, dampedOscillatorMidpointLd_D1,
      dampedOscillatorMidpointLd_D3, dampedOscillatorMidpointStep_apply,
      RCLike.inner_apply, conj_trivial]
    have hD1 : -(m / h ^ 2) *
        (((1 - k * h ^ 2 / (2 * m)) * x.1 + (h * (1 - α * h / 2) / m) * x.2.1) - x.1) -
        k / 2 * x.1 = -(1 - α * h / 2) * (x.2.1 / h) := by
      field_simp [hm, hh]; ring
    rw [hD1, show 1 + h * -(α / 2) = 1 - α * h / 2 by ring]
    calc v * x.2.1 = (h / (1 - α * h / 2) * (1 - α * h / 2)) * (x.2.1 / h) * v := by
          rw [div_mul_cancel₀ h hαMinus, mul_div_cancel₀ x.2.1 hh]; ring
      _ = -(h / (1 - α * h / 2)) * (-(1 - α * h / 2) * (x.2.1 / h) * v) := by ring
  · simp only [e, discreteContactMomentumPlus_apply, dampedOscillatorMidpointLd_D2,
      dampedOscillatorMidpointLd_D4, dampedOscillatorMidpointStep_apply,
      RCLike.inner_apply, conj_trivial]
    field_simp [hm, hh, hp1, hp2]; ring

/-- Exact conformal pullback of `TauCeti.innerProductContactForm ℝ` under
`dampedOscillatorMidpointStep`: the conformal factor is `(1 - α * h / 2) / (1 + α * h / 2)`. -/
theorem mpullback_dampedOscillatorMidpointStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0)
    (x : ℝ × ℝ × ℝ) :
    (TauCeti.SmoothForm.mpullback (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus)
        (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus).contMDiff
        (TauCeti.innerProductContactForm ℝ)).1 x =
      ((1 - α * h / 2) / (1 + α * h / 2)) • (TauCeti.innerProductContactForm ℝ).1 x := by
  let e := dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus
  obtain ⟨_, hpM, hpP⟩ := dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x
  have hmp := mpullback_innerProductContactForm_of_discreteHerglotzStep
    (contMDiff_iff_contDiff.mp e.contMDiff)
    (hasStrictFDerivAt_dampedOscillatorMidpointLd m k α h x.1 (e x).1 x.2.2 (e x).2.2
      |>.choose_spec.hasFDerivAt.differentiableAt)
    (Eventually.of_forall fun y ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus y).1)
    hpM hpP (by rw [dampedOscillatorMidpointLd_D3]; convert hαMinus using 1; ring)
    (by rw [dampedOscillatorMidpointLd_D4]; convert hαPlus using 1; ring)
  convert hmp using 2; rw [dampedOscillatorMidpointLd_D3, dampedOscillatorMidpointLd_D4]; ring

/-- Under `1 - α * h / 2 > 0` and `1 + α * h / 2 > 0`, `dampedOscillatorMidpointStep` preserves
the coorientation of `TauCeti.innerProductContactForm ℝ`. -/
theorem preservesCoorientation_dampedOscillatorMidpointStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 0 < 1 - α * h / 2) (hαPlus : 0 < 1 + α * h / 2) :
    (dampedOscillatorMidpointStep m k α h hm hh hαMinus.ne' hαPlus.ne').PreservesCoorientation
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) :=
  preservesCoorientation_of_discreteHerglotzStep
    (dampedOscillatorMidpointStep m k α h hm hh hαMinus.ne' hαPlus.ne')
    (Ld := dampedOscillatorMidpointLd m k α h) (h := h)
    (fun _ ↦ (hasStrictFDerivAt_dampedOscillatorMidpointLd m k α h _ _ _ _).choose_spec
      |>.hasFDerivAt.differentiableAt)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus.ne' hαPlus.ne' x).1)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus.ne' hαPlus.ne' x).2.1)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus.ne' hαPlus.ne' x).2.2)
    (fun _ ↦ by rw [dampedOscillatorMidpointLd_D3]; convert hαMinus.ne' using 1; ring)
    (fun _ ↦ by rw [dampedOscillatorMidpointLd_D4]; convert hαPlus.ne' using 1; ring)
    (fun _ ↦ by
      rw [dampedOscillatorMidpointLd_D3, dampedOscillatorMidpointLd_D4]
      convert div_pos hαMinus hαPlus using 2 <;> ring)

/-- Under `m ≠ 0`, `h ≠ 0`, `1 - α * h / 2 ≠ 0`, and `1 + α * h / 2 ≠ 0`,
`dampedOscillatorMidpointStep` is a contactomorphism of `TauCeti.innerProductContactForm ℝ`. -/
theorem isContactomorphism_dampedOscillatorMidpointStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0) :
    (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus).IsContactomorphism
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) :=
  isContactomorphism_of_discreteHerglotzStep
    (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus)
    (Ld := dampedOscillatorMidpointLd m k α h) (h := h)
    (fun _ ↦ (hasStrictFDerivAt_dampedOscillatorMidpointLd m k α h _ _ _ _).choose_spec
      |>.hasFDerivAt.differentiableAt)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x).1)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x).2.1)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x).2.2)
    (fun _ ↦ by rw [dampedOscillatorMidpointLd_D3]; convert hαMinus using 1; ring)
    (fun _ ↦ by rw [dampedOscillatorMidpointLd_D4]; convert hαPlus using 1; ring)

end DampedOscillatorIntegrators

/-! ### 3. Multi-Step Stationary Trajectories and Negative Witnesses -/

section MultiStepTrajectories

/-- Any finite rollout `(q_j, z_j) = ((Φ^[j] x₀).1, (Φ^[j] x₀).2.2)` of a discrete Herglotz step
satisfies `IsDiscreteHerglotzAction`. -/
theorem isDiscreteHerglotzAction_iterate_of_step {Ld : ℝ → ℝ → ℝ → ℝ → ℝ} {h : ℝ}
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hact : ∀ x : ℝ × ℝ × ℝ, (Φ x).2.2 - x.2.2 = h * Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2)
    {N : ℕ} (x₀ : ℝ × ℝ × ℝ) :
    IsDiscreteHerglotzAction Ld h
      (fun j : Fin (N + 1) ↦ (Φ^[j.1] x₀).1)
      (fun j : Fin (N + 1) ↦ (Φ^[j.1] x₀).2.2) := fun j ↦ by
  have hsucc : Φ^[j.succ.1] x₀ = Φ (Φ^[j.castSucc.1] x₀) := by
    simp only [Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
  simpa only [hsucc] using hact (Φ^[j.castSucc.1] x₀)

/-- Any finite rollout of a discrete Herglotz step matching the left and right discrete contact
momenta satisfies `IsDiscreteHerglotzEL`. -/
theorem isDiscreteHerglotzEL_iterate_of_step {Ld : ℝ → ℝ → ℝ → ℝ → ℝ} {h : ℝ}
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hh : h ≠ 0)
    (hpMinus : ∀ (x : ℝ × ℝ × ℝ) (v : ℝ),
      ⟪x.2.1, v⟫_ℝ = discreteContactMomentumMinus Ld h x.1 (Φ x).1 x.2.2 (Φ x).2.2 v)
    (hpPlus : ∀ (x : ℝ × ℝ × ℝ) (v : ℝ),
      ⟪(Φ x).2.1, v⟫_ℝ = discreteContactMomentumPlus Ld h x.1 (Φ x).1 x.2.2 (Φ x).2.2 v)
    (hD3 : ∀ x : ℝ × ℝ × ℝ, 1 + h * discreteHerglotzD3 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 ≠ 0)
    (hD4 : ∀ x : ℝ × ℝ × ℝ, 1 - h * discreteHerglotzD4 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 ≠ 0)
    {N : ℕ} (x₀ : ℝ × ℝ × ℝ) :
    IsDiscreteHerglotzEL Ld h
      (fun j : Fin (N + 1) ↦ (Φ^[j.1] x₀).1)
      (fun j : Fin (N + 1) ↦ (Φ^[j.1] x₀).2.2) := by
  have hstep : ∀ k : Fin N, Φ^[k.succ.1] x₀ = Φ (Φ^[k.castSucc.1] x₀) := fun k ↦ by
    simp only [Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
  refine (isDiscreteHerglotzEL_iff_contactMomentum_match hh
    (fun k ↦ by simpa only [hstep k] using hD3 (Φ^[k.castSucc.1] x₀))
    (fun k ↦ by simpa only [hstep k] using hD4 (Φ^[k.castSucc.1] x₀))).mpr fun j hj ↦ ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hp1 := hpPlus (Φ^[j.castSucc.1] x₀) v
  have hm2 := hpMinus (Φ^[j.succ.1] x₀) v
  have hs2 : Φ^[j.1 + 2] x₀ = Φ (Φ^[j.succ.1] x₀) := by
    simp only [Fin.val_succ, Function.iterate_succ_apply']
  rw [← hstep j] at hp1; rw [← hs2] at hm2; exact hp1.symm.trans hm2

/-- Any finite rollout of a smooth discrete Herglotz step is stationary for the terminal discrete
Herglotz variational principle. -/
theorem isDiscreteHerglotzStationary_iterate_of_step {Ld : ℝ → ℝ → ℝ → ℝ → ℝ} {h : ℝ}
    (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (hh : h ≠ 0)
    (hLd : ∀ x : ℝ × ℝ × ℝ, ∃ L' : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasStrictFDerivAt
      (fun t : ℝ × ℝ × ℝ × ℝ ↦ Ld t.1 t.2.1 t.2.2.1 t.2.2.2) L'
      (x.1, (Φ x).1, x.2.2, (Φ x).2.2))
    (hact : ∀ x : ℝ × ℝ × ℝ, (Φ x).2.2 - x.2.2 = h * Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2)
    (hpMinus : ∀ (x : ℝ × ℝ × ℝ) (v : ℝ),
      ⟪x.2.1, v⟫_ℝ = discreteContactMomentumMinus Ld h x.1 (Φ x).1 x.2.2 (Φ x).2.2 v)
    (hpPlus : ∀ (x : ℝ × ℝ × ℝ) (v : ℝ),
      ⟪(Φ x).2.1, v⟫_ℝ = discreteContactMomentumPlus Ld h x.1 (Φ x).1 x.2.2 (Φ x).2.2 v)
    (hD3 : ∀ x : ℝ × ℝ × ℝ, 1 + h * discreteHerglotzD3 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 ≠ 0)
    (hD4 : ∀ x : ℝ × ℝ × ℝ, 1 - h * discreteHerglotzD4 Ld x.1 (Φ x).1 x.2.2 (Φ x).2.2 ≠ 0)
    {N : ℕ} (x₀ : ℝ × ℝ × ℝ) :
    let q : Fin (N + 1) → ℝ := fun j ↦ (Φ^[j.1] x₀).1
    let z : Fin (N + 1) → ℝ := fun j ↦ (Φ^[j.1] x₀).2.2
    IsDiscreteHerglotzAction Ld h q z ∧ IsDiscreteHerglotzEL Ld h q z ∧
      ∀ (δq : Fin (N + 1) → ℝ), IsFixedEndpointVariation δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction Ld h (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0 := by
  intro q z
  have hact' := isDiscreteHerglotzAction_iterate_of_step Φ hact (N := N) x₀
  have hel := isDiscreteHerglotzEL_iterate_of_step Φ hh hpMinus hpPlus hD3 hD4 (N := N) x₀
  have hstep : ∀ j : Fin N, Φ^[j.succ.1] x₀ = Φ (Φ^[j.castSucc.1] x₀) := fun j ↦ by
    simp only [Fin.val_succ, Fin.val_castSucc, Function.iterate_succ_apply']
  exact ⟨hact', hel, (isDiscreteHerglotzStationary_iff_isDiscreteHerglotzEL hh hact'
    (fun j ↦ by simpa only [q, z, hstep j] using hLd (Φ^[j.castSucc.1] x₀))
    (fun j ↦ by simpa only [q, z, hstep j] using hD3 (Φ^[j.castSucc.1] x₀))
    (fun j ↦ by simpa only [q, z, hstep j] using hD4 (Φ^[j.castSucc.1] x₀))).mpr hel⟩

/-- Every finite trajectory generated by `dampedOscillatorFirstOrderStep` satisfies
`IsDiscreteHerglotzAction`, `IsDiscreteHerglotzEL`, and terminal discrete Herglotz stationarity. -/
theorem isDiscreteHerglotzStationary_dampedOscillatorFirstOrderStep_iterate (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα : 1 - α * h ≠ 0) {N : ℕ} (x₀ : ℝ × ℝ × ℝ) :
    let e := dampedOscillatorFirstOrderStep m k α h hm hh hα
    let q : Fin (N + 1) → ℝ := fun j ↦ (e^[j.1] x₀).1
    let z : Fin (N + 1) → ℝ := fun j ↦ (e^[j.1] x₀).2.2
    IsDiscreteHerglotzAction (dampedOscillatorFirstOrderLd m k α h) h q z ∧
      IsDiscreteHerglotzEL (dampedOscillatorFirstOrderLd m k α h) h q z ∧
      ∀ (δq : Fin (N + 1) → ℝ), IsFixedEndpointVariation δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction (dampedOscillatorFirstOrderLd m k α h) h
            (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0 :=
  isDiscreteHerglotzStationary_iterate_of_step
    (dampedOscillatorFirstOrderStep m k α h hm hh hα) hh
    (fun _ ↦ hasStrictFDerivAt_dampedOscillatorFirstOrderLd m k α h _ _ _ _)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα x).1)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα x).2.1)
    (fun x ↦ (dampedOscillatorFirstOrderStep_stepEqs hm hh hα x).2.2)
    (fun _ ↦ by rw [dampedOscillatorFirstOrderLd_D3]; convert hα using 1; ring)
    (fun _ ↦ by rw [dampedOscillatorFirstOrderLd_D4]; norm_num) x₀

/-- Every finite trajectory generated by `dampedOscillatorMidpointStep` satisfies
`IsDiscreteHerglotzAction`, `IsDiscreteHerglotzEL`, and terminal discrete Herglotz stationarity. -/
theorem isDiscreteHerglotzStationary_dampedOscillatorMidpointStep_iterate (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0)
    {N : ℕ} (x₀ : ℝ × ℝ × ℝ) :
    let e := dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus
    let q : Fin (N + 1) → ℝ := fun j ↦ (e^[j.1] x₀).1
    let z : Fin (N + 1) → ℝ := fun j ↦ (e^[j.1] x₀).2.2
    IsDiscreteHerglotzAction (dampedOscillatorMidpointLd m k α h) h q z ∧
      IsDiscreteHerglotzEL (dampedOscillatorMidpointLd m k α h) h q z ∧
      ∀ (δq : Fin (N + 1) → ℝ), IsFixedEndpointVariation δq →
        ∀ (zFam : ℝ → Fin (N + 1) → ℝ), zFam 0 = z → (∀ ε, zFam ε 0 = z 0) →
          (∀ᶠ ε in 𝓝 0, IsDiscreteHerglotzAction (dampedOscillatorMidpointLd m k α h) h
            (fun i ↦ q i + ε • δq i) (zFam ε)) →
          (∀ i, DifferentiableAt ℝ (fun ε ↦ zFam ε i) 0) →
          HasDerivAt (fun ε ↦ zFam ε (Fin.last N)) 0 0 :=
  isDiscreteHerglotzStationary_iterate_of_step
    (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus) hh
    (fun _ ↦ hasStrictFDerivAt_dampedOscillatorMidpointLd m k α h _ _ _ _)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x).1)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x).2.1)
    (fun x ↦ (dampedOscillatorMidpointStep_stepEqs hm hh hαMinus hαPlus x).2.2)
    (fun _ ↦ by rw [dampedOscillatorMidpointLd_D3]; convert hαMinus using 1; ring)
    (fun _ ↦ by rw [dampedOscillatorMidpointLd_D4]; convert hαPlus using 1; ring) x₀

/-- Concrete multi-step stationary trajectory comparison (`m = 1`, `k = 1`, `α = 1`, `h = 1 / 2`,
initial state `(1, 0, 0)`, `N = 2` steps): both the first-order (`z_j`-only) and second-order
(midpoint-action) integrators produce genuine stationary trajectories for their respective discrete
Herglotz principles, while diverging already at `q₂` (`83 / 128` vs. `5 / 8`). -/
theorem dampedOscillator_firstOrder_vs_midpoint_witness :
    let e1 := dampedOscillatorFirstOrderStep 1 1 1 (1 / 2)
      one_ne_zero (by norm_num) (by norm_num)
    let e2 := dampedOscillatorMidpointStep 1 1 1 (1 / 2)
      one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    let q1 : Fin 3 → ℝ := fun j ↦ (e1^[j.1] (1, 0, 0)).1
    let z1 : Fin 3 → ℝ := fun j ↦ (e1^[j.1] (1, 0, 0)).2.2
    let q2 : Fin 3 → ℝ := fun j ↦ (e2^[j.1] (1, 0, 0)).1
    let z2 : Fin 3 → ℝ := fun j ↦ (e2^[j.1] (1, 0, 0)).2.2
    (IsDiscreteHerglotzAction (dampedOscillatorFirstOrderLd 1 1 1 (1 / 2)) (1 / 2) q1 z1 ∧
      IsDiscreteHerglotzEL (dampedOscillatorFirstOrderLd 1 1 1 (1 / 2)) (1 / 2) q1 z1) ∧
    (IsDiscreteHerglotzAction (dampedOscillatorMidpointLd 1 1 1 (1 / 2)) (1 / 2) q2 z2 ∧
      IsDiscreteHerglotzEL (dampedOscillatorMidpointLd 1 1 1 (1 / 2)) (1 / 2) q2 z2) ∧
    (q1 0 = 1 ∧ q1 1 = 7 / 8 ∧ q1 2 = 83 / 128) ∧
    (q2 0 = 1 ∧ q2 1 = 7 / 8 ∧ q2 2 = 5 / 8) ∧ q1 2 ≠ q2 2 := by
  intro e1 e2 q1 z1 q2 z2
  obtain ⟨hact1, hel1, -⟩ := isDiscreteHerglotzStationary_dampedOscillatorFirstOrderStep_iterate
    1 1 1 (1 / 2) one_ne_zero (by norm_num) (by norm_num) (N := 2) (1, 0, 0)
  obtain ⟨hact2, hel2, -⟩ := isDiscreteHerglotzStationary_dampedOscillatorMidpointStep_iterate
    1 1 1 (1 / 2) one_ne_zero (by norm_num) (by norm_num) (by norm_num) (N := 2) (1, 0, 0)
  have hq1_1 : q1 1 = 7 / 8 := by norm_num [q1, e1]
  have hq1_2 : q1 2 = 83 / 128 := by norm_num [q1, e1, Function.iterate_succ_apply']
  have hq2_1 : q2 1 = 7 / 8 := by norm_num [q2, e2]
  have hq2_2 : q2 2 = 5 / 8 := by norm_num [q2, e2, Function.iterate_succ_apply']
  refine ⟨⟨hact1, hel1⟩, ⟨hact2, hel2⟩, ⟨rfl, hq1_1, hq1_2⟩, ⟨rfl, hq2_1, hq2_2⟩, ?_⟩
  rw [hq1_2, hq2_2]; norm_num

/-- Non-contact momentum-damping diffeomorphism `(q, p, z) ↦ (q, c * p, z)` on `ℝ × ℝ × ℝ`
(`c ≠ 0`), which scales momentum without scaling the action variable `z`. -/
noncomputable def nonContactMomentumScale (c : ℝ) (hc : c ≠ 0) :
    (ℝ × ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) where
  toFun x := (x.1, c * x.2.1, x.2.2)
  invFun y := (y.1, y.2.1 / c, y.2.2)
  left_inv x := by refine Prod.ext rfl (Prod.ext ?_ rfl); field_simp [hc]
  right_inv y := by refine Prod.ext rfl (Prod.ext ?_ rfl); field_simp [hc]
  contMDiff_toFun :=
    (contDiff_fst.prodMk ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))).contMDiff
  contMDiff_invFun :=
    (contDiff_fst.prodMk (((contDiff_fst.comp contDiff_snd).div_const c).prodMk
      (contDiff_snd.comp contDiff_snd))).contMDiff
@[simp, grind =] lemma nonContactMomentumScale_apply (c : ℝ) (hc : c ≠ 0) (x : ℝ × ℝ × ℝ) :
    nonContactMomentumScale c hc x = (x.1, c * x.2.1, x.2.2) := rfl

/-- Negative contact-geometry witness: rescaling momentum without action via
`nonContactMomentumScale c hc` fails `IsContactomorphism` of `TauCeti.innerProductContactForm ℝ`
for every `c ≠ 1`. -/
theorem not_isContactomorphism_nonContactMomentumScale (c : ℝ) (hc : c ≠ 0) (hc1 : c ≠ 1) :
    ¬ (nonContactMomentumScale c hc).IsContactomorphism
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) := by
  intro hiso
  rw [Diffeomorph.isContactomorphism_iff] at hiso
  let x : ℝ × ℝ × ℝ := (0, 1, 0)
  let v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x := (1, 0, 1)
  have hmem : v ∈ (TauCeti.innerProductContactForm ℝ).kerDistribution x := by
    rw [TauCeti.mem_kerDistribution_innerProductContactForm]; simp [x, v]
  have hmap := (hiso x v).mpr hmem
  rw [TauCeti.mem_kerDistribution_innerProductContactForm] at hmap
  let L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((c • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hL : (nonContactMomentumScale c hc : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = L := by
    funext y; simp [L, nonContactMomentumScale_apply]
  have hf : fderiv ℝ (nonContactMomentumScale c hc) x = L := by
    rw [hL, ContinuousLinearMap.fderiv]
  have hmf : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (nonContactMomentumScale c hc) x v =
      (1, 0, 1) := by
    rw [mfderiv_eq_fderiv, hf]; change L (1, 0, 1) = (1, 0, 1); simp [L]
  rw [hmf] at hmap
  simp only [nonContactMomentumScale_apply, x, mul_one, RCLike.inner_apply, conj_trivial] at hmap
  exact hc1 (by linarith)

/-- Under nonzero damping (`α ≠ 0`, `h ≠ 0`), `dampedOscillatorFirstOrderStep` is a conformal
(non-strict) contactomorphism: it fails `IsStrictContactomorphism`. -/
theorem not_isStrictContactomorphism_dampedOscillatorFirstOrderStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα0 : α ≠ 0) (hα : 1 - α * h ≠ 0) :
    ¬ (dampedOscillatorFirstOrderStep m k α h hm hh hα).IsStrictContactomorphism
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) := by
  rw [Diffeomorph.isStrictContactomorphism_def]; intro heq
  have h0 := congrArg
    (fun β : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 ↦ β.1 0) heq
  rw [mpullback_dampedOscillatorFirstOrderStep] at h0
  have hc := smul_left_injective ℝ
    ((TauCeti.isContactForm_innerProductContactForm ℝ).apply_ne_zero 0)
    (h0.trans (one_smul ℝ _).symm)
  exact hα0 (mul_eq_zero.mp (by linarith) |>.resolve_right hh)

/-- Under nonzero damping (`α ≠ 0`, `h ≠ 0`), `dampedOscillatorMidpointStep` is a conformal
(non-strict) contactomorphism: it fails `IsStrictContactomorphism`. -/
theorem not_isStrictContactomorphism_dampedOscillatorMidpointStep (m k α h : ℝ)
    (hm : m ≠ 0) (hh : h ≠ 0) (hα0 : α ≠ 0)
    (hαMinus : 1 - α * h / 2 ≠ 0) (hαPlus : 1 + α * h / 2 ≠ 0) :
    ¬ (dampedOscillatorMidpointStep m k α h hm hh hαMinus hαPlus).IsStrictContactomorphism
      (TauCeti.innerProductContactForm ℝ) (TauCeti.innerProductContactForm ℝ) := by
  rw [Diffeomorph.isStrictContactomorphism_def]; intro heq
  have h0 := congrArg
    (fun β : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 ↦ β.1 0) heq
  rw [mpullback_dampedOscillatorMidpointStep] at h0
  have hc := smul_left_injective ℝ
    ((TauCeti.isContactForm_innerProductContactForm ℝ).apply_ne_zero 0)
    (h0.trans (one_smul ℝ _).symm)
  have hp2 : 2 + α * h ≠ 0 := fun h0 ↦ hαPlus (by linarith)
  have hsub : 1 - α * h / 2 = 1 + α * h / 2 := by
    have hmul := congrArg (fun t ↦ t * (1 + α * h / 2)) hc
    field_simp [hp2] at hmul; linarith
  exact hα0 (mul_eq_zero.mp (by linarith) |>.resolve_right hh)

end MultiStepTrajectories

end Papers.arxiv_2210_07388
