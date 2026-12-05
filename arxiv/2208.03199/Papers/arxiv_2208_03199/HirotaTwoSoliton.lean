module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Takanobu
   Taira, "Moduli spaces for PT-regularized solitons", arXiv:2208.03199 (v1),
   https://arxiv.org/abs/2208.03199, DOI: https://doi.org/10.1007/JHEP10(2022)109. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03199.TwoSolitonProfile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Exact Hirota Two-Soliton Solution and Degenerate Reduction

Complete formalization of Section 3.5 of `arXiv:2208.03199v1` under standard Lean axioms: the
exact Hirota tau-function Bullough–Dodd two-soliton wave equation, the degenerate one-parameter
reduction `(P(\kappa), Q(\kappa), \beta(\kappa, \lambda), k(\kappa))`, breather-region avoidance
`|k(\kappa)| > \sqrt{3}`, bright and dark superposition matching, the `\beta \mapsto \beta + i\pi`
(`P \mapsto -P`) bright-to-dark crossing identity, and bright two-peakon singularity trajectories
and collective-coordinate separation.

## Main declarations

- **Exact Hirota two-soliton PDE**: `phiTwoExact_pde`.
- **Interaction parameters & breather avoidance**: `kappa_quartic_sub_pos`,
  `kappa_quartic_add_pos`, `paramQ_sub_three`, `three_le_paramQ`, `paramQ_eq_three_iff`,
  `paramQ_ne_three`, `tendsto_paramQ_atTop`, `tendsto_paramQ_atBot`, `paramP_sq_sub_one`,
  `one_lt_paramP_of_sqrt_three_lt_abs`, `paramP_lt_neg_one_of_abs_lt_sqrt_three`,
  `waveNumberFromKappa_sq_sub_three`, `sqrt_three_lt_abs_waveNumberFromKappa`,
  `sqrt_waveNumberFromKappa_sq_sub_three`.
- **Degenerate reduction, bright-to-dark bridge & peakon poles**:
  `tauZero_div_tauOne_eq_phiTwoDegenerateRatio_bright`, `phiTwoExact_eq_phiTwoDegenerate_bright`,
  `tauZero_div_tauOne_eq_phiTwoDegenerateRatio_dark`, `phiTwoExact_eq_phiTwoDegenerate_dark`,
  `superposition_matching_ratio`, `exactModulus_zero`, `deriv_exactModulus_zero`,
  `cosh_add_I_mul_pi`, `degenerateRatio_beta_add_I_pi_eq_neg_paramP`,
  `superposition_matching_ratio_dark`, `brightTwoSoliton_pole_iff`, `brightTwoSolitonPole_sub_eq`,
  `brightTwoSolitonPole_sub_eq_div_waveNumber`.

## Source correspondence

Corresponds to Section 3.5 of `NHModuli.tex` (`arXiv:2208.03199v1`,
lines 309–384): , , , , and
.

## Formalization Notes

In  (`NHModuli.tex:331`), the specialization `c_1 = c_2 = -\lambda` produces
Eq. (3.27) when `P(\kappa) / \lambda > 0` (`_bright`), whereas `P(\kappa) / \lambda < 0` (`_dark`,
e.g. `0 < |\kappa| < \sqrt{3}` with `\lambda > 0`) requires `c_1 = c_2 = +\lambda`; see
`README.md#formalization-notes` and `ErrataTwoSoliton.lean` (`erratum_twosolsp_dark_sign`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_03199

open Complex Filter Set
open scoped Real Topology

/-! ### Section 3.5: Exact Hirota tau-function two-soliton PDE -/

private def biquad (a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ E₁ E₂ : ℂ) : ℂ :=
  a₀₀ + a₁₀ * E₁ + a₀₁ * E₂ + a₂₀ * E₁ ^ 2 + a₀₂ * E₂ ^ 2 + a₁₁ * E₁ * E₂ +
    a₂₁ * E₁ ^ 2 * E₂ + a₁₂ * E₁ * E₂ ^ 2 + a₂₂ * E₁ ^ 2 * E₂ ^ 2

private lemma hasDerivAt_biquad_exp (a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ u₁ u₂ γ₁ γ₂ : ℂ)
    (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
        (u₁ * Complex.exp (γ₁ * (r : ℂ))) (u₂ * Complex.exp (γ₂ * (r : ℂ))))
      (biquad 0 (γ₁ * a₁₀) (γ₂ * a₀₁) (2 * γ₁ * a₂₀) (2 * γ₂ * a₀₂) ((γ₁ + γ₂) * a₁₁)
        ((2 * γ₁ + γ₂) * a₂₁) ((γ₁ + 2 * γ₂) * a₁₂) ((2 * γ₁ + 2 * γ₂) * a₂₂)
        (u₁ * Complex.exp (γ₁ * (s : ℂ))) (u₂ * Complex.exp (γ₂ * (s : ℂ)))) s := by
  set E₁ := u₁ * Complex.exp (γ₁ * (s : ℂ))
  set E₂ := u₂ * Complex.exp (γ₂ * (s : ℂ))
  have hd₁ : HasDerivAt (fun r : ℝ ↦ u₁ * Complex.exp (γ₁ * (r : ℂ))) (γ₁ * E₁) s := by
    have hl : HasDerivAt (fun r : ℝ ↦ γ₁ * (r : ℂ)) γ₁ s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul γ₁
    simpa [E₁, mul_assoc, mul_left_comm, mul_comm] using hl.cexp.const_mul u₁
  have hd₂ : HasDerivAt (fun r : ℝ ↦ u₂ * Complex.exp (γ₂ * (r : ℂ))) (γ₂ * E₂) s := by
    have hl : HasDerivAt (fun r : ℝ ↦ γ₂ * (r : ℂ)) γ₂ s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul γ₂
    simpa [E₂, mul_assoc, mul_left_comm, mul_comm] using hl.cexp.const_mul u₂
  have hsq₁ : HasDerivAt (fun r : ℝ ↦ (u₁ * Complex.exp (γ₁ * (r : ℂ))) ^ 2)
      (2 * E₁ * (γ₁ * E₁)) s := (hd₁.pow 2).congr_deriv (by simp only [E₁]; ring)
  have hsq₂ : HasDerivAt (fun r : ℝ ↦ (u₂ * Complex.exp (γ₂ * (r : ℂ))) ^ 2)
      (2 * E₂ * (γ₂ * E₂)) s := (hd₂.pow 2).congr_deriv (by simp only [E₂]; ring)
  refine (((((((((hasDerivAt_const s a₀₀).add (hd₁.const_mul a₁₀)).add (hd₂.const_mul a₀₁)).add
    (hsq₁.const_mul a₂₀)).add (hsq₂.const_mul a₀₂)).add ((hd₁.const_mul a₁₁).mul hd₂)).add
    ((hsq₁.const_mul a₂₁).mul hd₂)).add ((hd₁.const_mul a₁₂).mul hsq₂)).add
    ((hsq₁.const_mul a₂₂).mul hsq₂)).congr_deriv (by simp only [biquad, E₁, E₂]; ring)

private lemma contDiff_biquad_exp (a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ u₁ u₂ γ₁ γ₂ : ℂ) :
    ContDiff ℝ 2 (fun r : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (u₁ * Complex.exp (γ₁ * (r : ℂ))) (u₂ * Complex.exp (γ₂ * (r : ℂ)))) := by
  have he₁ : ContDiff ℝ 2 (fun r : ℝ ↦ u₁ * Complex.exp (γ₁ * (r : ℂ))) :=
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  have he₂ : ContDiff ℝ 2 (fun r : ℝ ↦ u₂ * Complex.exp (γ₂ * (r : ℂ))) :=
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  simp only [biquad]
  exact ((((((((contDiff_const.add (contDiff_const.mul he₁)).add
    (contDiff_const.mul he₂)).add (contDiff_const.mul (he₁.pow 2))).add
    (contDiff_const.mul (he₂.pow 2))).add ((contDiff_const.mul he₁).mul he₂)).add
    ((contDiff_const.mul (he₁.pow 2)).mul he₂)).add ((contDiff_const.mul he₁).mul (he₂.pow 2))).add
    ((contDiff_const.mul (he₁.pow 2)).mul (he₂.pow 2)))

private lemma second_deriv_biquad_exp (a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ u₁ u₂ γ₁ γ₂ : ℂ)
    (s : ℝ) :
    deriv (deriv (fun r : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
        (u₁ * Complex.exp (γ₁ * (r : ℂ))) (u₂ * Complex.exp (γ₂ * (r : ℂ))))) s =
      biquad 0 (γ₁ ^ 2 * a₁₀) (γ₂ ^ 2 * a₀₁) (4 * γ₁ ^ 2 * a₂₀) (4 * γ₂ ^ 2 * a₀₂)
        ((γ₁ + γ₂) ^ 2 * a₁₁) ((2 * γ₁ + γ₂) ^ 2 * a₂₁) ((γ₁ + 2 * γ₂) ^ 2 * a₁₂)
        ((2 * γ₁ + 2 * γ₂) ^ 2 * a₂₂)
        (u₁ * Complex.exp (γ₁ * (s : ℂ))) (u₂ * Complex.exp (γ₂ * (s : ℂ))) := by
  have hd1 : deriv (fun r : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (u₁ * Complex.exp (γ₁ * (r : ℂ))) (u₂ * Complex.exp (γ₂ * (r : ℂ)))) =
      fun r : ℝ ↦ biquad 0 (γ₁ * a₁₀) (γ₂ * a₀₁) (2 * γ₁ * a₂₀) (2 * γ₂ * a₀₂)
        ((γ₁ + γ₂) * a₁₁) ((2 * γ₁ + γ₂) * a₂₁) ((γ₁ + 2 * γ₂) * a₁₂)
        ((2 * γ₁ + 2 * γ₂) * a₂₂)
        (u₁ * Complex.exp (γ₁ * (r : ℂ))) (u₂ * Complex.exp (γ₂ * (r : ℂ))) :=
    funext fun r ↦ (hasDerivAt_biquad_exp _ _ _ _ _ _ _ _ _ _ _ _ _ r).deriv
  rw [hd1, (hasDerivAt_biquad_exp _ _ _ _ _ _ _ _ _ _ _ _ _ s).deriv]
  simp only [biquad]; ring

private lemma biquad_wave_bilinear {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ c₁ c₂ : ℂ) (x t : ℝ) :
    let F : ℝ → ℝ → ℂ := fun y s ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (c₁ * Complex.exp (solitonGamma α₁ y s)) (c₂ * Complex.exp (solitonGamma α₂ y s))
    let E₁ := c₁ * Complex.exp (solitonGamma α₁ x t)
    let E₂ := c₂ * Complex.exp (solitonGamma α₂ x t)
    let f := biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ E₁ E₂
    let d1 := biquad 0 a₁₀ 0 (2 * a₂₀) 0 a₁₁ (2 * a₂₁) a₁₂ (2 * a₂₂) E₁ E₂
    let d2 := biquad 0 0 a₀₁ 0 (2 * a₀₂) a₁₁ a₂₁ (2 * a₁₂) (2 * a₂₂) E₁ E₂
    let d11 := biquad 0 a₁₀ 0 (4 * a₂₀) 0 a₁₁ (4 * a₂₁) a₁₂ (4 * a₂₂) E₁ E₂
    let d22 := biquad 0 0 a₀₁ 0 (4 * a₀₂) a₁₁ a₂₁ (4 * a₁₂) (4 * a₂₂) E₁ E₂
    let d12 := biquad 0 0 0 0 0 a₁₁ (2 * a₂₁) (2 * a₁₂) (4 * a₂₂) E₁ E₂
    α₁ * α₂ * ((deriv (deriv (F x)) t * F x t - (deriv (F x) t) ^ 2) -
        (deriv (deriv (fun y ↦ F y t)) x * F x t - (deriv (fun y ↦ F y t) x) ^ 2)) =
      -3 * (α₁ * α₂) * ((d11 * f - d1 ^ 2) + (d22 * f - d2 ^ 2)) -
        3 * (α₁ ^ 2 + α₂ ^ 2) * (d12 * f - d1 * d2) := by
  intro F E₁ E₂ f d1 d2 d11 d22 d12
  let k₃ := ((√3 / 2 : ℝ) : ℂ)
  let γt₁ := k₃ * (α₁ - α₁⁻¹)
  let γt₂ := k₃ * (α₂ - α₂⁻¹)
  let γx₁ := -k₃ * (α₁ + α₁⁻¹)
  let γx₂ := -k₃ * (α₂ + α₂⁻¹)
  let ut₁ := c₁ * Complex.exp (γx₁ * (x : ℂ))
  let ut₂ := c₂ * Complex.exp (γx₂ * (x : ℂ))
  let ux₁ := c₁ * Complex.exp (γt₁ * (t : ℂ))
  let ux₂ := c₂ * Complex.exp (γt₂ * (t : ℂ))
  have hFt : F x = fun s : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (ut₁ * Complex.exp (γt₁ * (s : ℂ))) (ut₂ * Complex.exp (γt₂ * (s : ℂ))) := by
    ext s; simp only [F, ut₁, ut₂, γt₁, γt₂, γx₁, γx₂, k₃, solitonGamma_apply]
    congr 1 <;> (rw [mul_assoc, ← Complex.exp_add]; congr 2; ring)
  have hFx : (fun y ↦ F y t) = fun y : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (ux₁ * Complex.exp (γx₁ * (y : ℂ))) (ux₂ * Complex.exp (γx₂ * (y : ℂ))) := by
    ext y; simp only [F, ux₁, ux₂, γt₁, γt₂, γx₁, γx₂, k₃, solitonGamma_apply]
    congr 1 <;> (rw [mul_assoc, ← Complex.exp_add]; congr 2; ring)
  have hut₁ : ut₁ * Complex.exp (γt₁ * (t : ℂ)) = E₁ := by
    simp only [ut₁, E₁, γt₁, γx₁, k₃, solitonGamma_apply]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hut₂ : ut₂ * Complex.exp (γt₂ * (t : ℂ)) = E₂ := by
    simp only [ut₂, E₂, γt₂, γx₂, k₃, solitonGamma_apply]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hux₁ : ux₁ * Complex.exp (γx₁ * (x : ℂ)) = E₁ := by
    simp only [ux₁, E₁, γt₁, γx₁, k₃, solitonGamma_apply]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hux₂ : ux₂ * Complex.exp (γx₂ * (x : ℂ)) = E₂ := by
    simp only [ux₂, E₂, γt₂, γx₂, k₃, solitonGamma_apply]
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hf_eq : biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ E₁ E₂ = f := rfl
  rw [hFt, second_deriv_biquad_exp, (hasDerivAt_biquad_exp _ _ _ _ _ _ _ _ _ _ _ _ _ t).deriv,
    hFx, second_deriv_biquad_exp, (hasDerivAt_biquad_exp _ _ _ _ _ _ _ _ _ _ _ _ _ x).deriv]
  dsimp only
  rw [hut₁, hut₂, hux₁, hux₂, hf_eq]
  have hk₃ : k₃ ^ 2 = 3 / 4 := by
    simp only [k₃]; norm_cast; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hγ₁ : γt₁ ^ 2 - γx₁ ^ 2 = -3 := by
    simp only [γt₁, γx₁]
    rw [show (k₃ * (α₁ - α₁⁻¹)) ^ 2 - (-k₃ * (α₁ + α₁⁻¹)) ^ 2 =
      k₃ ^ 2 * ((α₁ - α₁⁻¹) ^ 2 - (α₁ + α₁⁻¹) ^ 2) by ring, hk₃]
    field_simp; ring
  have hγ₂ : γt₂ ^ 2 - γx₂ ^ 2 = -3 := by
    simp only [γt₂, γx₂]
    rw [show (k₃ * (α₂ - α₂⁻¹)) ^ 2 - (-k₃ * (α₂ + α₂⁻¹)) ^ 2 =
      k₃ ^ 2 * ((α₂ - α₂⁻¹) ^ 2 - (α₂ + α₂⁻¹) ^ 2) by ring, hk₃]
    field_simp; ring
  have hγ₁₂ : α₁ * α₂ * (γt₁ * γt₂ - γx₁ * γx₂) = -(3 / 2 : ℂ) * (α₁ ^ 2 + α₂ ^ 2) := by
    simp only [γt₁, γt₂, γx₁, γx₂]
    rw [show α₁ * α₂ * (k₃ * (α₁ - α₁⁻¹) * (k₃ * (α₂ - α₂⁻¹)) -
        (-k₃ * (α₁ + α₁⁻¹)) * (-k₃ * (α₂ + α₂⁻¹))) =
      k₃ ^ 2 * (α₁ * α₂ * ((α₁ - α₁⁻¹) * (α₂ - α₂⁻¹) - (α₁ + α₁⁻¹) * (α₂ + α₂⁻¹))) by ring, hk₃]
    field_simp; ring
  have hbilin : ∀ (p q r p' q' r' : ℂ),
      (biquad 0 (p * a₁₀) (q * a₀₁) (4 * p * a₂₀) (4 * q * a₀₂)
          ((p + 2 * r + q) * a₁₁) ((4 * p + 4 * r + q) * a₂₁)
          ((p + 4 * r + 4 * q) * a₁₂) ((4 * p + 8 * r + 4 * q) * a₂₂) E₁ E₂ * f -
        (p * d1 ^ 2 + 2 * r * d1 * d2 + q * d2 ^ 2)) -
      (biquad 0 (p' * a₁₀) (q' * a₀₁) (4 * p' * a₂₀) (4 * q' * a₀₂)
          ((p' + 2 * r' + q') * a₁₁) ((4 * p' + 4 * r' + q') * a₂₁)
          ((p' + 4 * r' + 4 * q') * a₁₂) ((4 * p' + 8 * r' + 4 * q') * a₂₂) E₁ E₂ * f -
        (p' * d1 ^ 2 + 2 * r' * d1 * d2 + q' * d2 ^ 2)) =
      (p - p') * (d11 * f - d1 ^ 2) + (q - q') * (d22 * f - d2 ^ 2) +
        2 * (r - r') * (d12 * f - d1 * d2) := by
    intros; simp only [f, d1, d2, d11, d22, d12, biquad]; ring
  have hdt_lin : biquad 0 (γt₁ * a₁₀) (γt₂ * a₀₁) (2 * γt₁ * a₂₀) (2 * γt₂ * a₀₂)
      ((γt₁ + γt₂) * a₁₁) ((2 * γt₁ + γt₂) * a₂₁) ((γt₁ + 2 * γt₂) * a₁₂)
      ((2 * γt₁ + 2 * γt₂) * a₂₂) E₁ E₂ ^ 2 =
      γt₁ ^ 2 * d1 ^ 2 + 2 * (γt₁ * γt₂) * d1 * d2 + γt₂ ^ 2 * d2 ^ 2 := by
    simp only [d1, d2, biquad]; ring
  have hdx_lin : biquad 0 (γx₁ * a₁₀) (γx₂ * a₀₁) (2 * γx₁ * a₂₀) (2 * γx₂ * a₀₂)
      ((γx₁ + γx₂) * a₁₁) ((2 * γx₁ + γx₂) * a₂₁) ((γx₁ + 2 * γx₂) * a₁₂)
      ((2 * γx₁ + 2 * γx₂) * a₂₂) E₁ E₂ ^ 2 =
      γx₁ ^ 2 * d1 ^ 2 + 2 * (γx₁ * γx₂) * d1 * d2 + γx₂ ^ 2 * d2 ^ 2 := by
    simp only [d1, d2, biquad]; ring
  have hdtt_rw : biquad 0 (γt₁ ^ 2 * a₁₀) (γt₂ ^ 2 * a₀₁) (4 * γt₁ ^ 2 * a₂₀)
      (4 * γt₂ ^ 2 * a₀₂) ((γt₁ + γt₂) ^ 2 * a₁₁) ((2 * γt₁ + γt₂) ^ 2 * a₂₁)
      ((γt₁ + 2 * γt₂) ^ 2 * a₁₂) ((2 * γt₁ + 2 * γt₂) ^ 2 * a₂₂) E₁ E₂ =
      biquad 0 (γt₁ ^ 2 * a₁₀) (γt₂ ^ 2 * a₀₁) (4 * γt₁ ^ 2 * a₂₀) (4 * γt₂ ^ 2 * a₀₂)
        ((γt₁ ^ 2 + 2 * (γt₁ * γt₂) + γt₂ ^ 2) * a₁₁)
        ((4 * γt₁ ^ 2 + 4 * (γt₁ * γt₂) + γt₂ ^ 2) * a₂₁)
        ((γt₁ ^ 2 + 4 * (γt₁ * γt₂) + 4 * γt₂ ^ 2) * a₁₂)
        ((4 * γt₁ ^ 2 + 8 * (γt₁ * γt₂) + 4 * γt₂ ^ 2) * a₂₂) E₁ E₂ := by
    simp only [biquad]; ring
  have hdxx_rw : biquad 0 (γx₁ ^ 2 * a₁₀) (γx₂ ^ 2 * a₀₁) (4 * γx₁ ^ 2 * a₂₀)
      (4 * γx₂ ^ 2 * a₀₂) ((γx₁ + γx₂) ^ 2 * a₁₁) ((2 * γx₁ + γx₂) ^ 2 * a₂₁)
      ((γx₁ + 2 * γx₂) ^ 2 * a₁₂) ((2 * γx₁ + 2 * γx₂) ^ 2 * a₂₂) E₁ E₂ =
      biquad 0 (γx₁ ^ 2 * a₁₀) (γx₂ ^ 2 * a₀₁) (4 * γx₁ ^ 2 * a₂₀) (4 * γx₂ ^ 2 * a₀₂)
        ((γx₁ ^ 2 + 2 * (γx₁ * γx₂) + γx₂ ^ 2) * a₁₁)
        ((4 * γx₁ ^ 2 + 4 * (γx₁ * γx₂) + γx₂ ^ 2) * a₂₁)
        ((γx₁ ^ 2 + 4 * (γx₁ * γx₂) + 4 * γx₂ ^ 2) * a₁₂)
        ((4 * γx₁ ^ 2 + 8 * (γx₁ * γx₂) + 4 * γx₂ ^ 2) * a₂₂) E₁ E₂ := by
    simp only [biquad]; ring
  rw [hdt_lin, hdx_lin, hdtt_rw, hdxx_rw, hbilin, hγ₁, hγ₂]
  linear_combination 2 * (d12 * f - d1 * d2) * hγ₁₂

private def polyTauZero (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) : ℂ :=
  let D := (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2)
  let NA := (α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2)
  let N₀ := 2 * α₁ ^ 4 - α₁ ^ 2 * α₂ ^ 2 + 2 * α₂ ^ 4
  biquad (D ^ 2) (-4 * D ^ 2) (-4 * D ^ 2) (D ^ 2) (D ^ 2) (8 * D * N₀) (-4 * D * NA)
    (-4 * D * NA) (NA ^ 2) (c₁ * Complex.exp (solitonGamma α₁ x t))
    (c₂ * Complex.exp (solitonGamma α₂ x t))

private def polyTauOne (α₁ α₂ c₁ c₂ : ℂ) (x t : ℝ) : ℂ :=
  let D := (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2)
  let NA := (α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2)
  let N₁ := α₁ ^ 4 + 4 * α₁ ^ 2 * α₂ ^ 2 + α₂ ^ 4
  biquad (D ^ 2) (2 * D ^ 2) (2 * D ^ 2) (D ^ 2) (D ^ 2) (4 * D * N₁) (2 * D * NA)
    (2 * D * NA) (NA ^ 2) (c₁ * Complex.exp (solitonGamma α₁ x t))
    (c₂ * Complex.exp (solitonGamma α₂ x t))

private lemma polyTau_eq_mul {α₁ α₂ : ℂ} (hD : (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) ≠ 0)
    (c₁ c₂ : ℂ) (x t : ℝ) :
    let D := (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2)
    polyTauZero α₁ α₂ c₁ c₂ x t = D ^ 2 * tauZero α₁ α₂ c₁ c₂ x t ∧
      polyTauOne α₁ α₂ c₁ c₂ x t = D ^ 2 * tauOne α₁ α₂ c₁ c₂ x t := by
  intro D; simp only [polyTauZero, polyTauOne, tauZero_apply, tauOne_apply, biquad]
  generalize Complex.exp (solitonGamma α₁ x t) = g₁
  generalize Complex.exp (solitonGamma α₂ x t) = g₂
  dsimp only [D]; generalize hd : (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) = d at hD ⊢
  exact ⟨by field_simp; ring, by field_simp⟩

private lemma hirota_polyTauZero {α₁ α₂ c₁ c₂ : ℂ} {x t : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    (deriv (deriv (polyTauZero α₁ α₂ c₁ c₂ x)) t * polyTauZero α₁ α₂ c₁ c₂ x t -
        (deriv (polyTauZero α₁ α₂ c₁ c₂ x) t) ^ 2) -
      (deriv (deriv (fun y ↦ polyTauZero α₁ α₂ c₁ c₂ y t)) x * polyTauZero α₁ α₂ c₁ c₂ x t -
        (deriv (fun y ↦ polyTauZero α₁ α₂ c₁ c₂ y t) x) ^ 2) =
      polyTauOne α₁ α₂ c₁ c₂ x t ^ 2 - polyTauZero α₁ α₂ c₁ c₂ x t ^ 2 := by
  apply mul_left_cancel₀ (mul_ne_zero hα₁ hα₂)
  let D := (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2)
  let NA := (α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2)
  let N₀ := 2 * α₁ ^ 4 - α₁ ^ 2 * α₂ ^ 2 + 2 * α₂ ^ 4
  let N₁ := α₁ ^ 4 + 4 * α₁ ^ 2 * α₂ ^ 2 + α₂ ^ 4
  have h := biquad_wave_bilinear hα₁ hα₂ (D ^ 2) (-4 * D ^ 2) (-4 * D ^ 2) (D ^ 2) (D ^ 2)
    (8 * D * N₀) (-4 * D * NA) (-4 * D * NA) (NA ^ 2) c₁ c₂ x t
  change _ = _ at h
  have hfn : polyTauZero α₁ α₂ c₁ c₂ = fun y s ↦ biquad (D ^ 2) (-4 * D ^ 2) (-4 * D ^ 2)
      (D ^ 2) (D ^ 2) (8 * D * N₀) (-4 * D * NA) (-4 * D * NA) (NA ^ 2)
      (c₁ * Complex.exp (solitonGamma α₁ y s)) (c₂ * Complex.exp (solitonGamma α₂ y s)) := rfl
  have hfn1 : polyTauOne α₁ α₂ c₁ c₂ x t = biquad (D ^ 2) (2 * D ^ 2) (2 * D ^ 2)
      (D ^ 2) (D ^ 2) (4 * D * N₁) (2 * D * NA) (2 * D * NA) (NA ^ 2)
      (c₁ * Complex.exp (solitonGamma α₁ x t)) (c₂ * Complex.exp (solitonGamma α₂ x t)) := rfl
  rw [hfn, h, hfn1]; dsimp only [biquad]
  generalize c₁ * Complex.exp (solitonGamma α₁ x t) = E₁
  generalize c₂ * Complex.exp (solitonGamma α₂ x t) = E₂
  have hD_sp : D = ((α₁ ^ 2 + α₂ ^ 2) + 2 * (α₁ * α₂)) * ((α₁ ^ 2 + α₂ ^ 2) + (α₁ * α₂)) := by
    dsimp only [D]; ring
  have hNA_sp : NA = ((α₁ ^ 2 + α₂ ^ 2) - 2 * (α₁ * α₂)) * ((α₁ ^ 2 + α₂ ^ 2) - (α₁ * α₂)) := by
    dsimp only [NA]; ring
  have hN₀_sp : N₀ = 2 * (α₁ ^ 2 + α₂ ^ 2) ^ 2 - 5 * (α₁ * α₂) ^ 2 := by dsimp only [N₀]; ring
  have hN₁_sp : N₁ = (α₁ ^ 2 + α₂ ^ 2) ^ 2 + 2 * (α₁ * α₂) ^ 2 := by dsimp only [N₁]; ring
  rw [hD_sp, hNA_sp, hN₀_sp, hN₁_sp]
  generalize α₁ ^ 2 + α₂ ^ 2 = s; generalize α₁ * α₂ = p; ring

private lemma hirota_polyTauOne {α₁ α₂ c₁ c₂ : ℂ} {x t : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) :
    (deriv (deriv (polyTauOne α₁ α₂ c₁ c₂ x)) t * polyTauOne α₁ α₂ c₁ c₂ x t -
        (deriv (polyTauOne α₁ α₂ c₁ c₂ x) t) ^ 2) -
      (deriv (deriv (fun y ↦ polyTauOne α₁ α₂ c₁ c₂ y t)) x * polyTauOne α₁ α₂ c₁ c₂ x t -
        (deriv (fun y ↦ polyTauOne α₁ α₂ c₁ c₂ y t) x) ^ 2) =
      polyTauZero α₁ α₂ c₁ c₂ x t * polyTauOne α₁ α₂ c₁ c₂ x t -
        polyTauOne α₁ α₂ c₁ c₂ x t ^ 2 := by
  apply mul_left_cancel₀ (mul_ne_zero hα₁ hα₂)
  let D := (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2)
  let NA := (α₁ - α₂) ^ 2 * (α₁ ^ 2 - α₁ * α₂ + α₂ ^ 2)
  let N₀ := 2 * α₁ ^ 4 - α₁ ^ 2 * α₂ ^ 2 + 2 * α₂ ^ 4
  let N₁ := α₁ ^ 4 + 4 * α₁ ^ 2 * α₂ ^ 2 + α₂ ^ 4
  have h := biquad_wave_bilinear hα₁ hα₂ (D ^ 2) (2 * D ^ 2) (2 * D ^ 2) (D ^ 2) (D ^ 2)
    (4 * D * N₁) (2 * D * NA) (2 * D * NA) (NA ^ 2) c₁ c₂ x t
  change _ = _ at h
  have hfn : polyTauOne α₁ α₂ c₁ c₂ = fun y s ↦ biquad (D ^ 2) (2 * D ^ 2) (2 * D ^ 2)
      (D ^ 2) (D ^ 2) (4 * D * N₁) (2 * D * NA) (2 * D * NA) (NA ^ 2)
      (c₁ * Complex.exp (solitonGamma α₁ y s)) (c₂ * Complex.exp (solitonGamma α₂ y s)) := rfl
  have hfn0 : polyTauZero α₁ α₂ c₁ c₂ x t = biquad (D ^ 2) (-4 * D ^ 2) (-4 * D ^ 2)
      (D ^ 2) (D ^ 2) (8 * D * N₀) (-4 * D * NA) (-4 * D * NA) (NA ^ 2)
      (c₁ * Complex.exp (solitonGamma α₁ x t)) (c₂ * Complex.exp (solitonGamma α₂ x t)) := rfl
  rw [hfn, h, hfn0]; dsimp only [biquad]
  generalize c₁ * Complex.exp (solitonGamma α₁ x t) = E₁
  generalize c₂ * Complex.exp (solitonGamma α₂ x t) = E₂
  have hD_sp : D = ((α₁ ^ 2 + α₂ ^ 2) + 2 * (α₁ * α₂)) * ((α₁ ^ 2 + α₂ ^ 2) + (α₁ * α₂)) := by
    dsimp only [D]; ring
  have hNA_sp : NA = ((α₁ ^ 2 + α₂ ^ 2) - 2 * (α₁ * α₂)) * ((α₁ ^ 2 + α₂ ^ 2) - (α₁ * α₂)) := by
    dsimp only [NA]; ring
  have hN₀_sp : N₀ = 2 * (α₁ ^ 2 + α₂ ^ 2) ^ 2 - 5 * (α₁ * α₂) ^ 2 := by dsimp only [N₀]; ring
  have hN₁_sp : N₁ = (α₁ ^ 2 + α₂ ^ 2) ^ 2 + 2 * (α₁ * α₂) ^ 2 := by dsimp only [N₁]; ring
  rw [hD_sp, hNA_sp, hN₀_sp, hN₁_sp]
  generalize α₁ ^ 2 + α₂ ^ 2 = s; generalize α₁ * α₂ = p; ring

private lemma second_deriv_log_div {f g : ℝ → ℂ} {s : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hslit : f s / g s ∈ Complex.slitPlane) :
    deriv (deriv (fun r ↦ Complex.log (f r / g r))) s =
      (deriv (deriv f) s * f s - (deriv f s) ^ 2) / (f s) ^ 2 -
        (deriv (deriv g) s * g s - (deriv g s) ^ 2) / (g s) ^ 2 := by
  have hfg_ne : f s / g s ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hfs : f s ≠ 0 := fun h0 ↦ hfg_ne (by rw [h0, zero_div])
  have hgs : g s ≠ 0 := fun h0 ↦ hfg_ne (by rw [h0, div_zero])
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg2 : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hcont_q : ContinuousAt (fun r ↦ f r / g r) s :=
    hf.continuous.continuousAt.div hg.continuous.continuousAt hgs
  have hev_slit : ∀ᶠ r in 𝓝 s, f r / g r ∈ Complex.slitPlane :=
    hcont_q.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds hslit)
  have hderiv1 : deriv (fun r ↦ Complex.log (f r / g r)) =ᶠ[𝓝 s]
      fun r ↦ deriv f r / f r - deriv g r / g r := by
    filter_upwards [hev_slit] with r hr
    have hr_ne : f r / g r ≠ 0 := Complex.slitPlane_ne_zero hr
    have hfr : f r ≠ 0 := fun h0 ↦ hr_ne (by rw [h0, zero_div])
    have hgr : g r ≠ 0 := fun h0 ↦ hr_ne (by rw [h0, div_zero])
    have hq : HasDerivAt (fun u ↦ f u / g u)
        ((deriv f r * g r - f r * deriv g r) / g r ^ 2) r :=
      (hf1 r).hasDerivAt.div (hg1 r).hasDerivAt hgr
    rw [(hq.clog_real hr).deriv]
    field_simp
  rw [hderiv1.deriv_eq]
  have hd_sub : HasDerivAt (fun r ↦ deriv f r / f r - deriv g r / g r)
      ((deriv (deriv f) s * f s - deriv f s * deriv f s) / f s ^ 2 -
        (deriv (deriv g) s * g s - deriv g s * deriv g s) / g s ^ 2) s :=
    ((hf2 s).hasDerivAt.div (hf1 s).hasDerivAt hfs).sub
      ((hg2 s).hasDerivAt.div (hg1 s).hasDerivAt hgs)
  rw [hd_sub.deriv]
  ring

private lemma contDiff_tau_slice (a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂ c₁ c₂ α₁ α₂ : ℂ) (x t : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (c₁ * Complex.exp (solitonGamma α₁ x s)) (c₂ * Complex.exp (solitonGamma α₂ x s))) ∧
    ContDiff ℝ 2 (fun y : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
      (c₁ * Complex.exp (solitonGamma α₁ y t)) (c₂ * Complex.exp (solitonGamma α₂ y t))) := by
  let k₃ := ((√3 / 2 : ℝ) : ℂ)
  constructor
  · have hfn : (fun s : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
        (c₁ * Complex.exp (solitonGamma α₁ x s)) (c₂ * Complex.exp (solitonGamma α₂ x s))) =
      fun s : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
        ((c₁ * Complex.exp (-k₃ * (α₁ + α₁⁻¹) * (x : ℂ))) *
          Complex.exp ((k₃ * (α₁ - α₁⁻¹)) * (s : ℂ)))
        ((c₂ * Complex.exp (-k₃ * (α₂ + α₂⁻¹) * (x : ℂ))) *
          Complex.exp ((k₃ * (α₂ - α₂⁻¹)) * (s : ℂ))) := by
      ext s; simp only [solitonGamma_apply, k₃]
      congr 1 <;> (rw [mul_assoc, ← Complex.exp_add]; congr 2; ring)
    rw [hfn]; exact contDiff_biquad_exp _ _ _ _ _ _ _ _ _ _ _ _ _
  · have hfn : (fun y : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
        (c₁ * Complex.exp (solitonGamma α₁ y t)) (c₂ * Complex.exp (solitonGamma α₂ y t))) =
      fun y : ℝ ↦ biquad a₀₀ a₁₀ a₀₁ a₂₀ a₀₂ a₁₁ a₂₁ a₁₂ a₂₂
        ((c₁ * Complex.exp (k₃ * (α₁ - α₁⁻¹) * (t : ℂ))) *
          Complex.exp ((-k₃ * (α₁ + α₁⁻¹)) * (y : ℂ)))
        ((c₂ * Complex.exp (k₃ * (α₂ - α₂⁻¹) * (t : ℂ))) *
          Complex.exp ((-k₃ * (α₂ + α₂⁻¹)) * (y : ℂ))) := by
      ext y; simp only [solitonGamma_apply, k₃]
      congr 1 <;> (rw [mul_assoc, ← Complex.exp_add]; congr 2; ring)
    rw [hfn]; exact contDiff_biquad_exp _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Exact Hirota two-soliton field `\tilde{\varphi}^{(2)}(x, t) = \ln(\tau_0 / \tau_1)` satisfies
the Bullough–Dodd wave equation off the logarithmic branch cut and singular locus. -/
theorem phiTwoExact_pde {α₁ α₂ c₁ c₂ : ℂ} {x t : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (hD : (α₁ + α₂) ^ 2 * (α₁ ^ 2 + α₁ * α₂ + α₂ ^ 2) ≠ 0)
    (hslit : tauZero α₁ α₂ c₁ c₂ x t / tauOne α₁ α₂ c₁ c₂ x t ∈ Complex.slitPlane) :
    deriv (deriv (phiTwoExact α₁ α₂ c₁ c₂ x)) t -
      deriv (deriv (fun y ↦ phiTwoExact α₁ α₂ c₁ c₂ y t)) x +
      bulloughDoddForce (phiTwoExact α₁ α₂ c₁ c₂ x t) = 0 := by
  have hrat : ∀ y s, polyTauZero α₁ α₂ c₁ c₂ y s / polyTauOne α₁ α₂ c₁ c₂ y s =
      tauZero α₁ α₂ c₁ c₂ y s / tauOne α₁ α₂ c₁ c₂ y s := by
    intro y s
    obtain ⟨hp0, hp1⟩ := polyTau_eq_mul hD c₁ c₂ y s
    rw [hp0, hp1, mul_div_mul_left _ _ (pow_ne_zero 2 hD)]
  have hphi_eq : phiTwoExact α₁ α₂ c₁ c₂ = fun y s ↦
      Complex.log (polyTauZero α₁ α₂ c₁ c₂ y s / polyTauOne α₁ α₂ c₁ c₂ y s) := by
    ext y s; rw [phiTwoExact_apply, hrat]
  have hslit_p : polyTauZero α₁ α₂ c₁ c₂ x t / polyTauOne α₁ α₂ c₁ c₂ x t ∈ Complex.slitPlane := by
    rwa [hrat]
  have hne : polyTauZero α₁ α₂ c₁ c₂ x t / polyTauOne α₁ α₂ c₁ c₂ x t ≠ 0 :=
    Complex.slitPlane_ne_zero hslit_p
  have hp₀_ne : polyTauZero α₁ α₂ c₁ c₂ x t ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_div])
  have hp₁_ne : polyTauOne α₁ α₂ c₁ c₂ x t ≠ 0 := fun h0 ↦ hne (by rw [h0, div_zero])
  obtain ⟨hcd_t0, hcd_x0⟩ := contDiff_tau_slice _ _ _ _ _ _ _ _ _ c₁ c₂ α₁ α₂ x t
  obtain ⟨hcd_t1, hcd_x1⟩ := contDiff_tau_slice _ _ _ _ _ _ _ _ _ c₁ c₂ α₁ α₂ x t
  have hdt : deriv (deriv (phiTwoExact α₁ α₂ c₁ c₂ x)) t =
      (deriv (deriv (polyTauZero α₁ α₂ c₁ c₂ x)) t * polyTauZero α₁ α₂ c₁ c₂ x t -
        (deriv (polyTauZero α₁ α₂ c₁ c₂ x) t) ^ 2) / (polyTauZero α₁ α₂ c₁ c₂ x t) ^ 2 -
      (deriv (deriv (polyTauOne α₁ α₂ c₁ c₂ x)) t * polyTauOne α₁ α₂ c₁ c₂ x t -
        (deriv (polyTauOne α₁ α₂ c₁ c₂ x) t) ^ 2) / (polyTauOne α₁ α₂ c₁ c₂ x t) ^ 2 := by
    rw [hphi_eq]
    exact second_deriv_log_div hcd_t0 hcd_t1 hslit_p
  have hdx : deriv (deriv (fun y ↦ phiTwoExact α₁ α₂ c₁ c₂ y t)) x =
      (deriv (deriv (fun y ↦ polyTauZero α₁ α₂ c₁ c₂ y t)) x * polyTauZero α₁ α₂ c₁ c₂ x t -
        (deriv (fun y ↦ polyTauZero α₁ α₂ c₁ c₂ y t) x) ^ 2) / (polyTauZero α₁ α₂ c₁ c₂ x t) ^ 2 -
      (deriv (deriv (fun y ↦ polyTauOne α₁ α₂ c₁ c₂ y t)) x * polyTauOne α₁ α₂ c₁ c₂ x t -
        (deriv (fun y ↦ polyTauOne α₁ α₂ c₁ c₂ y t) x) ^ 2) / (polyTauOne α₁ α₂ c₁ c₂ x t) ^ 2 := by
    rw [hphi_eq]
    exact second_deriv_log_div hcd_x0 hcd_x1 hslit_p
  have hforce : bulloughDoddForce (phiTwoExact α₁ α₂ c₁ c₂ x t) =
      polyTauZero α₁ α₂ c₁ c₂ x t / polyTauOne α₁ α₂ c₁ c₂ x t -
        polyTauOne α₁ α₂ c₁ c₂ x t ^ 2 / polyTauZero α₁ α₂ c₁ c₂ x t ^ 2 := by
    rw [congrFun (congrFun hphi_eq x) t, bulloughDoddForce_apply, Complex.exp_log hne]
    set R := polyTauZero α₁ α₂ c₁ c₂ x t / polyTauOne α₁ α₂ c₁ c₂ x t
    have h2 : (-2 : ℂ) * Complex.log R = -((2 : ℕ) * Complex.log R) := by push_cast; ring
    rw [h2, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log hne]
    simp only [R]; field_simp
  rw [hdt, hdx, hforce]
  have h0 := hirota_polyTauZero (c₁ := c₁) (c₂ := c₂) (x := x) (t := t) hα₁ hα₂
  have h1 := hirota_polyTauOne (c₁ := c₁) (c₂ := c₂) (x := x) (t := t) hα₁ hα₂
  field_simp
  linear_combination polyTauOne α₁ α₂ c₁ c₂ x t ^ 2 * h0 - polyTauZero α₁ α₂ c₁ c₂ x t ^ 2 * h1

/-! ### Positivity, domain properties, breather avoidance, and degenerate reduction -/

/-- Strict positivity `\kappa^4 - 3\kappa^2 + 9 > 0` for all real `\kappa`. -/
theorem kappa_quartic_sub_pos (κ : ℝ) : 0 < κ ^ 4 - 3 * κ ^ 2 + 9 := by
  nlinarith [sq_nonneg (κ ^ 2 - 3 / 2)]

/-- Strict positivity `\kappa^4 + 3\kappa^2 + 9 > 0` for all real `\kappa`. -/
theorem kappa_quartic_add_pos (κ : ℝ) : 0 < κ ^ 4 + 3 * κ ^ 2 + 9 := by
  nlinarith [sq_nonneg (κ ^ 2 + 3 / 2)]

/-- Exact deviation `Q(\kappa) - 3 = 27\kappa^2 / (\kappa^4 - 3\kappa^2 + 9)` from the
two-soliton superposition constant `Q_e = 3`. -/
theorem paramQ_sub_three (κ : ℝ) :
    paramQ κ - 3 = 27 * κ ^ 2 / (κ ^ 4 - 3 * κ ^ 2 + 9) := by
  rw [paramQ_apply, div_sub' (kappa_quartic_sub_pos κ).ne']
  congr 1; ring

/-- Lower bound `3 \le Q(\kappa)` for all real `\kappa`. -/
theorem three_le_paramQ (κ : ℝ) : 3 ≤ paramQ κ := by
  have h := paramQ_sub_three κ
  have hnn : 0 ≤ 27 * κ ^ 2 / (κ ^ 4 - 3 * κ ^ 2 + 9) :=
    div_nonneg (by positivity) (kappa_quartic_sub_pos κ).le
  linarith

/-- Characterization `Q(\kappa) = 3 \leftrightarrow \kappa = 0`. -/
theorem paramQ_eq_three_iff (κ : ℝ) : paramQ κ = 3 ↔ κ = 0 := by
  have h := paramQ_sub_three κ
  have hd : 0 < κ ^ 4 - 3 * κ ^ 2 + 9 := kappa_quartic_sub_pos κ
  constructor
  · intro hq
    have h0 : 27 * κ ^ 2 / (κ ^ 4 - 3 * κ ^ 2 + 9) = 0 := by linarith
    rw [div_eq_zero_iff] at h0
    rcases h0 with hn | hden
    · nlinarith
    · exfalso; exact hd.ne' hden
  · rintro rfl
    simp [paramQ_apply]; norm_num

/-- Strict inequality `Q(\kappa) \neq 3` for every nonzero `\kappa`. -/
theorem paramQ_ne_three {κ : ℝ} (hκ : κ ≠ 0) : paramQ κ ≠ 3 :=
  mt (paramQ_eq_three_iff κ).mp hκ

/-- Asymptotic limit `\lim_{\kappa \to +\infty} Q(\kappa) = 3`. -/
theorem tendsto_paramQ_atTop : Tendsto paramQ atTop (𝓝 3) := by
  have hinv : Tendsto (fun κ : ℝ ↦ κ⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hrat : Tendsto (fun κ : ℝ ↦ 27 * κ⁻¹ ^ 2 / (1 - 3 * κ⁻¹ ^ 2 + 9 * (κ⁻¹ ^ 2) ^ 2))
      atTop (𝓝 0) := by
    have hnum : Tendsto (fun κ : ℝ ↦ 27 * κ⁻¹ ^ 2) atTop (𝓝 (27 * 0)) := hinv.const_mul 27
    have hden : Tendsto (fun κ : ℝ ↦ 1 - 3 * κ⁻¹ ^ 2 + 9 * (κ⁻¹ ^ 2) ^ 2) atTop
        (𝓝 (1 - 3 * 0 + 9 * 0 ^ 2)) :=
      (tendsto_const_nhds.sub (hinv.const_mul 3)).add ((hinv.pow 2).const_mul 9)
    rw [show (0 : ℝ) = 27 * 0 / (1 - 3 * 0 + 9 * 0 ^ 2) by norm_num]
    exact hnum.div hden (by norm_num)
  have h3 := hrat.const_add 3
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with κ hκ
  have hne : κ ≠ 0 := hκ.out.ne'
  have hd : κ ^ 4 - 3 * κ ^ 2 + 9 ≠ 0 := (kappa_quartic_sub_pos κ).ne'
  have hmul : κ ^ 4 * (1 - 3 * κ⁻¹ ^ 2 + 9 * (κ⁻¹ ^ 2) ^ 2) = κ ^ 4 - 3 * κ ^ 2 + 9 := by
    field_simp
  have hd' : 1 - 3 * κ⁻¹ ^ 2 + 9 * (κ⁻¹ ^ 2) ^ 2 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmul; exact hd hmul.symm
  rw [show paramQ κ = 3 + (paramQ κ - 3) by ring, paramQ_sub_three]
  congr 1; rw [div_eq_div_iff hd' hd]; field_simp

/-- Asymptotic limit `\lim_{\kappa \to -\infty} Q(\kappa) = 3`. -/
theorem tendsto_paramQ_atBot : Tendsto paramQ atBot (𝓝 3) := by
  have heven : paramQ = fun κ ↦ paramQ (-κ) := by ext κ; simp only [paramQ_apply]; ring
  rw [heven]; exact tendsto_paramQ_atTop.comp tendsto_neg_atBot_atTop

/-- Rational identity for `P(\kappa)^2 - 1` away from `\kappa = \pm\sqrt{3}`. -/
theorem paramP_sq_sub_one {κ : ℝ} (hκ3 : κ ^ 2 ≠ 3) :
    paramP κ ^ 2 - 1 =
      18 * κ ^ 2 * (κ ^ 4 + 9) / ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) := by
  rw [paramP_apply]
  have hsub_ne : κ ^ 2 - 3 ≠ 0 := sub_ne_zero.mpr hκ3
  have hq_pos := kappa_quartic_sub_pos κ
  have hp_pos := kappa_quartic_add_pos κ
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hq_pos.le,
    div_sub_one (mul_ne_zero (pow_ne_zero 2 hsub_ne) hq_pos.ne')]
  congr 1; ring

private lemma one_lt_paramP_sq {κ : ℝ} (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) : 1 < paramP κ ^ 2 := by
  have h := paramP_sq_sub_one hκ3
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ0
  have hd : 0 < (κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hκ3)) (kappa_quartic_sub_pos κ)
  have hrhs : 0 < 18 * κ ^ 2 * (κ ^ 4 + 9) / ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) :=
    div_pos (by positivity) hd
  linarith

/-- Bright-regime inequality `P(\kappa) > 1` for `|\kappa| > \sqrt{3}`. -/
theorem one_lt_paramP_of_sqrt_three_lt_abs {κ : ℝ} (hκ : √3 < |κ|) : 1 < paramP κ := by
  have hsq : 3 < κ ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs κ, Real.sqrt_nonneg 3]
  have hκ0 : κ ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
  have hpos : 0 < paramP κ := by
    rw [paramP_apply]
    have h1 : 0 < κ ^ 2 - 3 := by linarith
    have h2 := Real.sqrt_pos.mpr (kappa_quartic_add_pos κ)
    have h3 := Real.sqrt_pos.mpr (kappa_quartic_sub_pos κ)
    positivity
  nlinarith [one_lt_paramP_sq hκ0 (by linarith)]

/-- Dark-regime inequality `P(\kappa) < -1` for `0 < |\kappa| < \sqrt{3}`. -/
theorem paramP_lt_neg_one_of_abs_lt_sqrt_three {κ : ℝ} (hκ0 : κ ≠ 0) (hκ : |κ| < √3) :
    paramP κ < -1 := by
  have hsq : κ ^ 2 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs κ, abs_nonneg κ]
  have hneg : paramP κ < 0 := by
    rw [paramP_apply]
    exact div_neg_of_pos_of_neg
      (mul_pos (by positivity) (Real.sqrt_pos.mpr (kappa_quartic_add_pos κ)))
      (mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (kappa_quartic_sub_pos κ)))
  nlinarith [one_lt_paramP_sq hκ0 (by linarith)]

/-- Dispersion square identity `k(\kappa)^2 - 3 = ((\kappa^2 - 3) / (2\kappa))^2` for
`\kappa \neq 0`. -/
theorem waveNumberFromKappa_sq_sub_three {κ : ℝ} (hκ : κ ≠ 0) :
    waveNumberFromKappa κ ^ 2 - 3 = ((κ ^ 2 - 3) / (2 * κ)) ^ 2 := by
  rw [waveNumberFromKappa_apply]; field_simp; ring

/-- Exclusion of the one-soliton breather region `|k(\kappa)| > \sqrt{3}` for
`\kappa \notin \{0, \sqrt{3}, -\sqrt{3}\}`. -/
theorem sqrt_three_lt_abs_waveNumberFromKappa {κ : ℝ} (hκ0 : κ ≠ 0) (hκp : κ ≠ √3)
    (hκm : κ ≠ -√3) : √3 < |waveNumberFromKappa κ| := by
  have hκ3 : κ ^ 2 - 3 ≠ 0 := by
    intro h0
    have hsq : κ ^ 2 = √3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl <;> contradiction
  have hpos : 0 < waveNumberFromKappa κ ^ 2 - 3 := by
    rw [waveNumberFromKappa_sq_sub_three hκ0]
    exact sq_pos_of_ne_zero (div_ne_zero hκ3 (mul_ne_zero two_ne_zero hκ0))
  have hsq : √3 ^ 2 < |waveNumberFromKappa κ| ^ 2 := by
    rw [Real.sq_sqrt (by norm_num), sq_abs]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hsq

/-- Explicit square root `\sqrt{k(\kappa)^2 - 3} = |\kappa^2 - 3| / (2|\kappa|)` for
`\kappa \neq 0`. -/
theorem sqrt_waveNumberFromKappa_sq_sub_three {κ : ℝ} (hκ : κ ≠ 0) :
    √(waveNumberFromKappa κ ^ 2 - 3) = |κ ^ 2 - 3| / (2 * |κ|) := by
  rw [waveNumberFromKappa_sq_sub_three hκ, Real.sqrt_sq_eq_abs, abs_div, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma tau_degenerate_specialization {κ lam x t c : ℝ}
    (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (hc : c = -paramP κ * Real.exp (-paramBeta κ lam))
    (hden : paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam) ≠ 0) :
    tauZero ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) (c : ℂ) (c : ℂ) x t /
      tauOne ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) (c : ℂ) (c : ℂ) x t =
      (phiTwoDegenerateRatio κ lam x t : ℂ) := by
  have hs3 : (√3 : ℝ) ≠ 0 := by positivity
  have hs3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_4 : (√3 : ℝ) ^ 4 = 9 := by
    rw [show (√3 : ℝ) ^ 4 = ((√3 : ℝ) ^ 2) ^ 2 by ring, hs3_sq]; norm_num
  set θt := (3 / (2 * κ) - κ / 2) * t; set θx := (3 / (2 * κ) + κ / 2) * x
  set β := paramBeta κ lam; set P := paramP κ; set Q := paramQ κ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0
  have hs3c : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3
  have hs3c_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast hs3_sq
  have hΓ₁ : solitonGamma ((√3 / κ : ℝ) : ℂ) x t = ((θt - θx : ℝ) : ℂ) := by
    rw [solitonGamma_apply]; simp only [θt, θx]; push_cast; field_simp; rw [hs3c_sq]; ring
  have hΓ₂ : solitonGamma ((κ / √3 : ℝ) : ℂ) x t = ((-θt - θx : ℝ) : ℂ) := by
    rw [solitonGamma_apply]; simp only [θt, θx]; push_cast; field_simp; rw [hs3c_sq]; ring
  let a₁r : ℝ := √3 / κ; let a₂r : ℝ := κ / √3
  let Dr : ℝ := (a₁r + a₂r) ^ 2 * (a₁r ^ 2 + a₁r * a₂r + a₂r ^ 2)
  have hDr : Dr = (κ ^ 2 + 3) ^ 2 * (κ ^ 4 + 3 * κ ^ 2 + 9) / (9 * κ ^ 4) := by
    simp only [Dr, a₁r, a₂r]; field_simp; rw [hs3_4, hs3_sq]; ring
  have hP2 : P ^ 2 = (κ ^ 2 + 3) ^ 2 * (κ ^ 4 + 3 * κ ^ 2 + 9) /
      ((κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9)) := by
    simp only [P, paramP_apply, div_pow, mul_pow,
      Real.sq_sqrt (kappa_quartic_add_pos κ).le, Real.sq_sqrt (kappa_quartic_sub_pos κ).le]
  have h1 : κ ^ 2 - 3 ≠ 0 := sub_ne_zero.mpr hκ3
  have h2 : κ ^ 4 - 3 * κ ^ 2 + 9 ≠ 0 := (kappa_quartic_sub_pos κ).ne'
  have h2' : κ ^ 2 * (κ ^ 2 - 3) + 9 ≠ 0 := by linarith [kappa_quartic_sub_pos κ]
  have h3 : κ ^ 4 + 3 * κ ^ 2 + 9 ≠ 0 := (kappa_quartic_add_pos κ).ne'
  have h3' : κ ^ 2 * (κ ^ 2 + 3) + 9 ≠ 0 := by linarith [kappa_quartic_add_pos κ]
  have h4 : κ ^ 2 + 3 ≠ 0 := by positivity
  let Ar : ℝ := (a₁r - a₂r) ^ 2 * (a₁r ^ 2 - a₁r * a₂r + a₂r ^ 2) / Dr
  have hAr : Ar * P ^ 2 = 1 := by
    have hAr_num : (a₁r - a₂r) ^ 2 * (a₁r ^ 2 - a₁r * a₂r + a₂r ^ 2) =
        (κ ^ 2 - 3) ^ 2 * (κ ^ 4 - 3 * κ ^ 2 + 9) / (9 * κ ^ 4) := by
      simp only [a₁r, a₂r]; field_simp; rw [hs3_4, hs3_sq]; ring
    simp only [Ar]; rw [hAr_num, hDr, hP2]; field_simp
  let B₀r : ℝ := 8 * ((2 * a₁r ^ 4 - a₁r ^ 2 * a₂r ^ 2 + 2 * a₂r ^ 4) / Dr)
  let B₁r : ℝ := 4 * ((a₁r ^ 4 + 4 * a₁r ^ 2 * a₂r ^ 2 + a₂r ^ 4) / Dr)
  have hB₁_num : a₁r ^ 4 + 4 * a₁r ^ 2 * a₂r ^ 2 + a₂r ^ 4 =
      (κ ^ 8 + 36 * κ ^ 4 + 81) / (9 * κ ^ 4) := by
    simp only [a₁r, a₂r]; field_simp; rw [hs3_4]; ring
  have hB₀_num : 2 * a₁r ^ 4 - a₁r ^ 2 * a₂r ^ 2 + 2 * a₂r ^ 4 =
      (2 * κ ^ 8 - 9 * κ ^ 4 + 162) / (9 * κ ^ 4) := by
    simp only [a₁r, a₂r]; field_simp; rw [hs3_4]; ring
  have hB₁_id : P ^ 2 * B₁r = 2 * P ^ 2 + 2 := by
    simp only [B₁r]; rw [hB₁_num, hDr, hP2]; field_simp; ring
  have hB₀_id : P ^ 2 * (B₀r - B₁r) = 4 * Q := by
    simp only [B₀r, B₁r, Q, paramQ_apply]; rw [hB₀_num, hB₁_num, hDr, hP2]; field_simp; ring
  set Et := Real.exp θt
  set Y := Real.exp (θx + β)
  have hEt_ne : Et ≠ 0 := (Real.exp_pos θt).ne'
  have hY_ne : Y ≠ 0 := (Real.exp_pos (θx + β)).ne'
  set e₁ := c * Real.exp (θt - θx)
  set e₂ := c * Real.exp (-θt - θx)
  have he1Y : e₁ * Y = -P * Et := by
    simp only [e₁, hc, Et, Y]
    rw [mul_assoc (-P), mul_assoc (-P), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have he2Y : e₂ * Y = -P * Et⁻¹ := by
    simp only [e₂, hc, Et, Y, ← Real.exp_neg θt]
    rw [mul_assoc (-P), mul_assoc (-P), ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have ha_add_b : e₁ * Y + e₂ * Y = -2 * P * Real.cosh θt := by
    rw [he1Y, he2Y]; simp only [Et, Real.cosh_eq, Real.exp_neg]; ring
  have hab : (e₁ * Y) * (e₂ * Y) = P ^ 2 := by
    rw [he1Y, he2Y]; linear_combination P ^ 2 * mul_inv_cancel₀ hEt_ne
  have hCxY : 2 * Real.cosh (θx + β) * Y = Y ^ 2 + 1 := by
    simp only [Y, Real.cosh_eq]
    have hY_inv : Real.exp (-(θx + β)) * Real.exp (θx + β) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination hY_inv
  set t0r : ℝ := 1 - 4 * e₁ - 4 * e₂ + e₁ ^ 2 + e₂ ^ 2 + B₀r * e₁ * e₂ -
    4 * Ar * e₁ ^ 2 * e₂ - 4 * Ar * e₁ * e₂ ^ 2 + Ar ^ 2 * e₁ ^ 2 * e₂ ^ 2
  set t1r : ℝ := 1 + 2 * e₁ + 2 * e₂ + e₁ ^ 2 + e₂ ^ 2 + B₁r * e₁ * e₂ +
    2 * Ar * e₁ ^ 2 * e₂ + 2 * Ar * e₁ * e₂ ^ 2 + Ar ^ 2 * e₁ ^ 2 * e₂ ^ 2
  have ht0_cast : tauZero ((a₁r : ℝ) : ℂ) ((a₂r : ℝ) : ℂ) (c : ℂ) (c : ℂ) x t = (t0r : ℂ) := by
    rw [tauZero_apply, hΓ₁, hΓ₂, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    simp only [t0r, e₁, e₂, Ar, B₀r, Dr]; push_cast; ring
  have ht1_cast : tauOne ((a₁r : ℝ) : ℂ) ((a₂r : ℝ) : ℂ) (c : ℂ) (c : ℂ) x t = (t1r : ℂ) := by
    rw [tauOne_apply, hΓ₁, hΓ₂, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    simp only [t1r, e₁, e₂, Ar, B₁r, Dr]; push_cast; ring
  clear_value Ar B₀r B₁r Dr
  have ht1_val : t1r * Y ^ 2 = 4 * (P * Real.cosh θt - Real.cosh (θx + β)) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hY_ne)
    have hexp : t1r * Y ^ 2 * Y ^ 2 = Y ^ 4 + 2 * (e₁ * Y + e₂ * Y) * Y ^ 3 +
        ((e₁ * Y + e₂ * Y) ^ 2 + (B₁r - 2) * ((e₁ * Y) * (e₂ * Y))) * Y ^ 2 +
        2 * (Ar * ((e₁ * Y) * (e₂ * Y))) * (e₁ * Y + e₂ * Y) * Y +
        (Ar * ((e₁ * Y) * (e₂ * Y))) ^ 2 := by simp only [t1r]; ring
    rw [hexp, ha_add_b, hab]
    have hb1 : (B₁r - 2) * P ^ 2 = 2 := by linear_combination hB₁_id
    rw [hb1, hAr]
    linear_combination (4 * P * Real.cosh θt * Y - 2 * Real.cosh (θx + β) * Y - Y ^ 2 - 1) * hCxY
  have hdiff_val : (t0r - t1r) * Y ^ 2 = 4 * (Q + 6 * P * Real.cosh θt * Real.cosh (θx + β)) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hY_ne)
    have hexp : (t0r - t1r) * Y ^ 2 * Y ^ 2 = -6 * (e₁ * Y + e₂ * Y) * Y ^ 3 +
        (B₀r - B₁r) * ((e₁ * Y) * (e₂ * Y)) * Y ^ 2 -
        6 * (Ar * ((e₁ * Y) * (e₂ * Y))) * (e₁ * Y + e₂ * Y) * Y := by simp only [t0r, t1r]; ring
    rw [hexp, ha_add_b, hab]
    have hb0 : (B₀r - B₁r) * P ^ 2 = 4 * Q := by linear_combination hB₀_id
    rw [hb0, hAr]; linear_combination -12 * P * Real.cosh θt * Y * hCxY
  have ht1_ne : t1r ≠ 0 := fun h0 ↦
    hden (by have hsq0 : 4 * (P * Real.cosh θt - Real.cosh (θx + β)) ^ 2 = 0 := by
               rw [← ht1_val, h0, zero_mul]
             nlinarith)
  rw [show ((√3 / κ : ℝ) : ℂ) = (a₁r : ℂ) by rfl,
    show ((κ / √3 : ℝ) : ℂ) = (a₂r : ℂ) by rfl, ht0_cast, ht1_cast, ← Complex.ofReal_div]
  congr 1; rw [phiTwoDegenerateRatio_apply]
  change t0r / t1r = 1 + (Q + 6 * P * Real.cosh θt * Real.cosh (θx + β)) /
    (P * Real.cosh θt - Real.cosh (θx + β)) ^ 2
  have hquot : t0r / t1r = 1 + ((t0r - t1r) * Y ^ 2) / (t1r * Y ^ 2) := by field_simp; ring
  rw [hquot, ht1_val, hdiff_val]; field_simp

/-- Exact degenerate specialization `\tau_0 / \tau_1` in the regime `P(\kappa) / \lambda > 0`
(`c_1 = c_2 = -\lambda`), covering bright two-peakon scattering (`|\kappa| > \sqrt{3}`,
`\lambda > 0`). -/
theorem tauZero_div_tauOne_eq_phiTwoDegenerateRatio_bright {κ lam x t : ℝ}
    (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (hlam : lam ≠ 0) (hpos : 0 < paramP κ / lam)
    (hden : paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam) ≠ 0) :
    tauZero ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) x t /
      tauOne ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) x t =
      (phiTwoDegenerateRatio κ lam x t : ℂ) := by
  refine tau_degenerate_specialization hκ0 hκ3 ?_ hden
  have hP : paramP κ ≠ 0 := fun h0 ↦ hpos.ne' (by rw [h0, zero_div])
  rw [paramBeta_apply]
  have hsq : paramP κ ^ 2 / lam ^ 2 = (paramP κ / lam) ^ 2 := (div_pow _ _ 2).symm
  rw [hsq, Real.log_pow, show -(1 / 2 * ((2 : ℕ) * Real.log (paramP κ / lam))) =
    -Real.log (paramP κ / lam) by push_cast; ring, Real.exp_neg, Real.exp_log hpos]
  field_simp

/-- Exact field specialization `\tilde{\varphi}^{(2)} = \ln(\tau_0 / \tau_1)` in the bright
regime `P(\kappa) / \lambda > 0` (`c_1 = c_2 = -\lambda`). -/
theorem phiTwoExact_eq_phiTwoDegenerate_bright {κ lam x t : ℝ}
    (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (hlam : lam ≠ 0) (hpos : 0 < paramP κ / lam)
    (hden : paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam) ≠ 0) :
    phiTwoExact ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) ((-lam : ℝ) : ℂ) ((-lam : ℝ) : ℂ) x t =
      phiTwoDegenerate κ lam x t := by
  rw [phiTwoExact_apply, phiTwoDegenerate_apply,
    tauZero_div_tauOne_eq_phiTwoDegenerateRatio_bright hκ0 hκ3 hlam hpos hden]

/-- Exact degenerate specialization `\tau_0 / \tau_1` in the regime `P(\kappa) / \lambda < 0`
(`c_1 = c_2 = +\lambda`), covering dark double-peakon scattering (`0 < |\kappa| < \sqrt{3}`,
`\lambda > 0`). -/
theorem tauZero_div_tauOne_eq_phiTwoDegenerateRatio_dark {κ lam x t : ℝ}
    (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (hlam : lam ≠ 0) (hneg : paramP κ / lam < 0)
    (hden : paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam) ≠ 0) :
    tauZero ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) (lam : ℂ) (lam : ℂ) x t /
      tauOne ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) (lam : ℂ) (lam : ℂ) x t =
      (phiTwoDegenerateRatio κ lam x t : ℂ) := by
  refine tau_degenerate_specialization hκ0 hκ3 ?_ hden
  have hP : paramP κ ≠ 0 := fun h0 ↦ hneg.ne (by rw [h0, zero_div])
  rw [paramBeta_apply]
  have hpos : 0 < -(paramP κ / lam) := neg_pos.mpr hneg
  have hsq : paramP κ ^ 2 / lam ^ 2 = (-(paramP κ / lam)) ^ 2 := by ring
  rw [hsq, Real.log_pow, show -(1 / 2 * ((2 : ℕ) * Real.log (-(paramP κ / lam)))) =
    -Real.log (-(paramP κ / lam)) by push_cast; ring, Real.exp_neg, Real.exp_log hpos]
  field_simp

/-- Exact field specialization `\tilde{\varphi}^{(2)} = \ln(\tau_0 / \tau_1)` in the dark regime
`P(\kappa) / \lambda < 0` (`c_1 = c_2 = +\lambda`). -/
theorem phiTwoExact_eq_phiTwoDegenerate_dark {κ lam x t : ℝ}
    (hκ0 : κ ≠ 0) (hκ3 : κ ^ 2 ≠ 3) (hlam : lam ≠ 0) (hneg : paramP κ / lam < 0)
    (hden : paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
      Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam) ≠ 0) :
    phiTwoExact ((√3 / κ : ℝ) : ℂ) ((κ / √3 : ℝ) : ℂ) (lam : ℂ) (lam : ℂ) x t =
      phiTwoDegenerate κ lam x t := by
  rw [phiTwoExact_apply, phiTwoDegenerate_apply,
    tauZero_div_tauOne_eq_phiTwoDegenerateRatio_dark hκ0 hκ3 hlam hneg hden]

/-- Formal superposition matching: replacing `Q(\kappa)` by `3` in `phiTwoDegenerateRatio`
reproduces the two-soliton superposition argument evaluated along `exactModulus \kappa t` for
`|\kappa| > \sqrt{3}`. -/
theorem superposition_matching_ratio {κ : ℝ} (hκ : √3 < |κ|) (lam x t : ℝ) :
    1 + (3 + 6 * Real.cosh (exactModulus κ t) *
        Real.cosh (waveNumberFromKappa κ * x + paramBeta κ lam)) /
      (Real.cosh (exactModulus κ t) -
        Real.cosh (waveNumberFromKappa κ * x + paramBeta κ lam)) ^ 2 =
      1 + (3 + 6 * paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) *
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) /
      (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) ^ 2 := by
  have h1 : 1 ≤ paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) := by
    nlinarith [(one_lt_paramP_of_sqrt_three_lt_abs hκ).le,
      Real.one_le_cosh ((3 / (2 * κ) - κ / 2) * t)]
  rw [exactModulus_apply, Real.cosh_arcosh h1, waveNumberFromKappa_apply]; ring

/-- Initial value `u(0) = \mathrm{arccosh}(P(\kappa))` of the analytic collective coordinate. -/
theorem exactModulus_zero (κ : ℝ) : exactModulus κ 0 = Real.arcosh (paramP κ) := by
  simp [exactModulus_apply]

/-- Vanishing initial velocity `\dot{u}(0) = 0` of the analytic collective coordinate for
`|\kappa| > \sqrt{3}`. -/
theorem deriv_exactModulus_zero {κ : ℝ} (hκ : √3 < |κ|) : deriv (exactModulus κ) 0 = 0 := by
  have hP : 1 < paramP κ := one_lt_paramP_of_sqrt_three_lt_abs hκ
  have harg : 1 < paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * 0) := by simpa using hP
  have hinner : HasDerivAt (fun t : ℝ ↦ paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t))
      (paramP κ * (Real.sinh ((3 / (2 * κ) - κ / 2) * 0) * (3 / (2 * κ) - κ / 2))) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ (3 / (2 * κ) - κ / 2) * t) (3 / (2 * κ) - κ / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (3 / (2 * κ) - κ / 2)
    exact (hl.cosh).const_mul (paramP κ)
  rw [exactModulus_def, (hinner.arcosh harg).deriv]; simp

/-- Imaginary half-period antiperiodicity `\cosh(z + i\pi) = -\cosh(z)` underlying the
`\beta \mapsto \beta + i\pi` bright-to-dark transition. -/
theorem cosh_add_I_mul_pi (z : ℂ) :
    Complex.cosh (z + Complex.I * (Real.pi : ℂ)) = -Complex.cosh z := by
  rw [Complex.cosh_add, show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring

/-- Crossing from the bright to the dark regime in the specialized two-soliton ratio: shifting
`\beta \mapsto \beta + i\pi` is algebraically identical to negating `P(\kappa) \mapsto -P(\kappa)`.
-/
theorem degenerateRatio_beta_add_I_pi_eq_neg_paramP (κ x t : ℝ) (β : ℂ) :
    1 + ((paramQ κ : ℂ) + 6 * (paramP κ : ℂ) *
        (Real.cosh ((3 / (2 * κ) - κ / 2) * t) : ℂ) *
        Complex.cosh (((3 / (2 * κ) + κ / 2) * x : ℂ) + (β + Complex.I * (Real.pi : ℂ)))) /
      ((paramP κ : ℂ) * (Real.cosh ((3 / (2 * κ) - κ / 2) * t) : ℂ) -
        Complex.cosh (((3 / (2 * κ) + κ / 2) * x : ℂ) + (β + Complex.I * (Real.pi : ℂ)))) ^ 2 =
    1 + ((paramQ κ : ℂ) + 6 * (-(paramP κ : ℂ)) *
        (Real.cosh ((3 / (2 * κ) - κ / 2) * t) : ℂ) *
        Complex.cosh (((3 / (2 * κ) + κ / 2) * x : ℂ) + β)) /
      ((-(paramP κ : ℂ)) * (Real.cosh ((3 / (2 * κ) - κ / 2) * t) : ℂ) -
        Complex.cosh (((3 / (2 * κ) + κ / 2) * x : ℂ) + β)) ^ 2 := by
  have hshift : (((3 / (2 * κ) + κ / 2) * x : ℂ) + (β + Complex.I * (Real.pi : ℂ))) =
      (((3 / (2 * κ) + κ / 2) * x : ℂ) + β) + Complex.I * (Real.pi : ℂ) := by ring
  rw [hshift, cosh_add_I_mul_pi]; congr 1; congr 1 <;> ring

/-- Dark-regime superposition matching (`0 < |\kappa| < \sqrt{3}`, `P(\kappa) < -1`): replacing
`Q(\kappa)` by `3` in `phiTwoDegenerateRatio` reproduces the dark superposition argument evaluated
along `\mathrm{arccosh}(-P(\kappa) \cosh((3/(2\kappa) - \kappa/2)t))`. -/
theorem superposition_matching_ratio_dark {κ : ℝ} (hκ0 : κ ≠ 0) (hκ : |κ| < √3)
    (lam x t : ℝ) :
    let uDark := Real.arcosh (-paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t))
    1 + (3 - 6 * Real.cosh uDark *
        Real.cosh (waveNumberFromKappa κ * x + paramBeta κ lam)) /
      (Real.cosh uDark +
        Real.cosh (waveNumberFromKappa κ * x + paramBeta κ lam)) ^ 2 =
      1 + (3 + 6 * paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) *
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) /
      (paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam)) ^ 2 := by
  intro uDark
  have h1 : 1 ≤ -paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) := by
    nlinarith [paramP_lt_neg_one_of_abs_lt_sqrt_three hκ0 hκ,
      Real.one_le_cosh ((3 / (2 * κ) - κ / 2) * t)]
  dsimp only [uDark]; rw [Real.cosh_arcosh h1, waveNumberFromKappa_apply]
  congr 1; congr 1 <;> ring

private lemma real_cosh_eq_iff {z r : ℝ} (hr : 1 ≤ r) :
    Real.cosh z = r ↔ z = Real.arcosh r ∨ z = -Real.arcosh r := by
  refine ⟨fun hz ↦ abs_eq (Real.arcosh_nonneg hr) |>.mp ?_, ?_⟩
  · rw [← hz, Real.arcosh_cosh_eq_abs]
  · rintro (rfl | rfl) <;> simp [Real.cosh_arcosh hr]

/-- Exact characterization of the two bright two-peakon singularity trajectories `x_\pm(t)` for
`\kappa > \sqrt{3}`. -/
theorem brightTwoSoliton_pole_iff {κ : ℝ} (hκ : √3 < κ) (lam x t : ℝ) :
    paramP κ * Real.cosh ((3 / (2 * κ) - κ / 2) * t) -
        Real.cosh ((3 / (2 * κ) + κ / 2) * x + paramBeta κ lam) = 0 ↔
      x = brightTwoSolitonPolePlus κ lam t ∨ x = brightTwoSolitonPoleMinus κ lam t := by
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hκ_ne : κ ≠ 0 := hκ_pos.ne'
  have hP : 1 < paramP κ := one_lt_paramP_of_sqrt_three_lt_abs (by rwa [abs_of_pos hκ_pos])
  have hfreq : (3 / (2 * κ) - κ / 2) * t = -((κ ^ 2 - 3) / (2 * κ) * t) := by field_simp; ring
  have hcosh_t : Real.cosh ((3 / (2 * κ) - κ / 2) * t) =
      Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) := by rw [hfreq, Real.cosh_neg]
  have hk_eq : 3 / (2 * κ) + κ / 2 = (κ ^ 2 + 3) / (2 * κ) := by field_simp; ring
  have hA1 : 1 ≤ paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) := by
    nlinarith [Real.one_le_cosh ((κ ^ 2 - 3) / (2 * κ) * t)]
  rw [hcosh_t, hk_eq, brightTwoSolitonPolePlus_apply, brightTwoSolitonPoleMinus_apply]
  generalize hA_eq : paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t) = A at hA1 ⊢
  rw [sub_eq_zero, eq_comm, real_cosh_eq_iff hA1]
  generalize Real.arcosh A = r; generalize paramBeta κ lam = b
  have hden : κ ^ 2 + 3 ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rintro (hp | hm)
    · left; field_simp at hp ⊢; linarith
    · right; field_simp at hm ⊢; linarith
  · rintro (rfl | rfl)
    · left; field_simp; ring
    · right; field_simp; ring

/-- Inter-peakon distance `x_+(t) - x_-(t) = \frac{4\kappa}{3 + \kappa^2} u(t)` in terms of the
analytic modulus `u(t)`. -/
theorem brightTwoSolitonPole_sub_eq (κ lam t : ℝ) (hκ : κ ≠ 0) :
    brightTwoSolitonPolePlus κ lam t - brightTwoSolitonPoleMinus κ lam t =
      (4 * κ / (3 + κ ^ 2)) * exactModulus κ t := by
  rw [brightTwoSolitonPolePlus_apply, brightTwoSolitonPoleMinus_apply, exactModulus_apply]
  have hfreq : (3 / (2 * κ) - κ / 2) * t = -((κ ^ 2 - 3) / (2 * κ) * t) := by field_simp; ring
  rw [hfreq, Real.cosh_neg]
  generalize Real.arcosh (paramP κ * Real.cosh ((κ ^ 2 - 3) / (2 * κ) * t)) = r
  have hd1 : κ ^ 2 + 3 ≠ 0 := by positivity
  have hd2 : 3 + κ ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- Inter-peakon distance `x_+(t) - x_-(t) = \frac{2}{k(\kappa)} u(t)` matching the collective
coordinate separation. -/
theorem brightTwoSolitonPole_sub_eq_div_waveNumber (κ lam t : ℝ) (hκ : κ ≠ 0) :
    brightTwoSolitonPolePlus κ lam t - brightTwoSolitonPoleMinus κ lam t =
      (2 / waveNumberFromKappa κ) * exactModulus κ t := by
  rw [brightTwoSolitonPole_sub_eq κ lam t hκ, waveNumberFromKappa_apply]
  have hd2 : 3 + κ ^ 2 ≠ 0 := by positivity
  have hk_ne : 3 / (2 * κ) + κ / 2 ≠ 0 := by intro h0; field_simp at h0; exact hd2 (by linarith)
  field_simp; ring

end Papers.arxiv_2208_03199
