module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Rybczyński, Zbigniew Włodarczyk,
   "Non-exponential decay in classical stochastic processes with memory", arXiv:2205.13889 (v1),
   https://arxiv.org/abs/2205.13889, DOI: https://doi.org/10.5506/APhysPolB.54.2-A2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_2205_13889.LaplaceSolution
public import Papers.arxiv_2205_13889.SurvivalDynamics
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Residue Summation and Bromwich Contour Inversion (Appendix A, Part 2)

Formalizes the residue computation and Bromwich contour inversion in Appendix A (`sec:Appendix`,
Eq. (A2) and L267–268) of Rybczyński and Włodarczyk (`arXiv:2205.13889v1`), deriving the
analytical survival formulas of Sections 3–4 (`survivalOverdamped`, `survivalCritical`,
`survivalUnderdamped`, `survivalUnified`) directly from `meanLaplaceRatio P₀ γ τ`:

1. **Characteristic polynomial factorizations & explicit residues (`TauCeti.Contour.residue`)**:
   Factorizations of `charPoly γ τ` and residue evaluations of $e^{s t} P_0 / (s + K(s))$ in all
   three damping regimes: overdamped ($4\gamma\tau^2 < 1$, Eq. (11)), critically damped
   ($4\gamma\tau^2 = 1$, double pole), and underdamped ($4\gamma\tau^2 > 1$, Sec. 4).
2. **Rectangular contour Bromwich inversion & `BromwichHalfPlane` bridge**:
   Convergence of the symmetric vertical Bromwich integral to $P_0 S(t)$ via
   `TauCeti.Contour.classicalResidueTheorem_starConvex` on `Complex.rectBoundary`
   (`bromwich_rect_tendsto_survival`), `HasHalfPlaneDecay` subtraction bridge via
   `bromwichHalfPlaneReal`, direct Laplace transform check `laplaceTransform_survivalUnified`,
   pathwise Eq. (A1) Bromwich Laplace identity `laplaceTransform_bromwichPathwise_eq`,
   end-to-end stochastic Eq. (12) variance expansion `stochastic_master_survival_eq_and_taylor`,
   and joint non-vacuity witness at $A = 0.3$.

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2205_13889

open Complex Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Roots of $s + K(s)$ and Explicit Residues (`TauCeti.Contour.residue`) -/

private lemma re_pos_ne_zero {z : ℂ} (hz : 0 < z.re) : z ≠ 0 :=
  fun h ↦ by simp [h] at hz

private lemma one_add_tau_mul_ne_zero {τ : ℝ} (hτ : 0 < τ) {s : ℂ} (hs : -1 / τ < s.re) :
    (τ : ℂ) * s + 1 ≠ 0 := by
  refine re_pos_ne_zero ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.one_re]
  have hmul : τ * (-1 / τ) < τ * s.re := mul_lt_mul_of_pos_left hs hτ
  have hneg : τ * (-1 / τ) = -1 := by field_simp [hτ.ne']
  linarith

private noncomputable def rootOver1 (γ τ : ℝ) : ℂ :=
  ((-(1 + decayParamA γ τ) / (2 * τ) : ℝ) : ℂ)
private noncomputable def rootOver2 (γ τ : ℝ) : ℂ :=
  ((-(1 - decayParamA γ τ) / (2 * τ) : ℝ) : ℂ)
private noncomputable def rootCrit (τ : ℝ) : ℂ := ((-(1 / (2 * τ)) : ℝ) : ℂ)
private noncomputable def rootUnderPlus (γ τ : ℝ) : ℂ :=
  (-(1 / (2 * τ) : ℝ) : ℂ) + (underdampedFreq γ τ : ℂ) * Complex.I
private noncomputable def rootUnderMinus (γ τ : ℝ) : ℂ :=
  (-(1 / (2 * τ) : ℝ) : ℂ) - (underdampedFreq γ τ : ℂ) * Complex.I

private lemma rootOver_ne {γ τ : ℝ} (hτ : 0 < τ) (h : 4 * γ * τ ^ 2 < 1) :
    rootOver1 γ τ ≠ rootOver2 γ τ := fun heq ↦ by
  have hA_pos : 0 < decayParamA γ τ := decayParamA_pos h
  have hre := congrArg Complex.re heq
  simp only [rootOver1, rootOver2, Complex.ofReal_re] at hre
  field_simp [hτ.ne'] at hre; linarith

private lemma rootUnder_ne {γ τ : ℝ} (hτ : 0 < τ) (h : 1 < 4 * γ * τ ^ 2) :
    rootUnderPlus γ τ ≠ rootUnderMinus γ τ := fun heq ↦ by
  have hω_pos : 0 < underdampedFreq γ τ := underdampedFreq_pos hτ.ne' h
  have him := congrArg Complex.im heq
  simp only [rootUnderPlus, rootUnderMinus, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
    add_zero] at him; linarith

theorem charPoly_eq_factor_overdamped {γ τ : ℝ} (hτ : τ ≠ 0) (h : 4 * γ * τ ^ 2 ≤ 1) (z : ℂ) :
    charPoly γ τ z =
      (τ : ℂ) * (z - ((-(1 + decayParamA γ τ) / (2 * τ) : ℝ) : ℂ)) *
        (z - ((-(1 - decayParamA γ τ) / (2 * τ) : ℝ) : ℂ)) := by
  have hA : (decayParamA γ τ : ℂ) ^ 2 = 1 - 4 * (γ : ℂ) * (τ : ℂ) ^ 2 := by
    exact_mod_cast decayParamA_sq h
  rw [charPoly_apply]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hτ]; linear_combination hA

theorem charPoly_eq_factor_critical {γ τ : ℝ} (hτ : τ ≠ 0) (h : 4 * γ * τ ^ 2 = 1) (z : ℂ) :
    charPoly γ τ z = (τ : ℂ) * (z - ((-(1 / (2 * τ)) : ℝ) : ℂ)) ^ 2 := by
  have hγ : 4 * (γ : ℂ) * (τ : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [charPoly_apply]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hτ]; linear_combination hγ

theorem charPoly_eq_factor_underdamped {γ τ : ℝ} (hτ : τ ≠ 0) (h : 1 ≤ 4 * γ * τ ^ 2) (z : ℂ) :
    charPoly γ τ z =
      (τ : ℂ) * (z - ((-(1 / (2 * τ) : ℝ) : ℂ) + (underdampedFreq γ τ : ℂ) * Complex.I)) *
        (z - ((-(1 / (2 * τ) : ℝ) : ℂ) - (underdampedFreq γ τ : ℂ) * Complex.I)) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hω : (underdampedFreq γ τ : ℂ) ^ 2 = (γ : ℂ) - (4 * (τ : ℂ) ^ 2)⁻¹ := by
    exact_mod_cast underdampedFreq_sq hτ h
  have hω' : (underdampedFreq γ τ : ℂ) ^ 2 * (4 * (τ : ℂ) ^ 2) =
      (γ : ℂ) * (4 * (τ : ℂ) ^ 2) - 1 := by
    rw [hω, sub_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hτc))]
  rw [charPoly_apply]; push_cast; field_simp [hτc]
  linear_combination -hω' + 4 * (τ : ℂ) ^ 2 * (underdampedFreq γ τ : ℂ) ^ 2 * Complex.I_sq

private lemma meanLaplaceRatio_eventuallyEq_rational_nhdsNE (P₀ γ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (t : ℝ) (z₀ : ℂ) :
    (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s) =ᶠ[𝓝[≠] z₀]
      fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRational P₀ γ τ s := by
  have hden : ∀ᶠ s in 𝓝[≠] z₀, (τ : ℂ) * s + 1 ≠ 0 := by
    by_cases h0 : (τ : ℂ) * z₀ + 1 = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hmul := mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) (sub_ne_zero.mpr hs)
      rwa [show (τ : ℂ) * s + 1 = (τ : ℂ) * (s - z₀) by linear_combination h0]
    · exact ((by fun_prop : Continuous fun s : ℂ ↦ (τ : ℂ) * s + 1).continuousAt.eventually_ne
        h0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hden] with s hs; rw [meanLaplaceRatio_eq_rational hs]

private lemma residue_cexp_mul_ratio_simple {P₀ γ τ : ℝ} (hτ : τ ≠ 0) {r₁ r₂ : ℂ}
    (hne : r₁ ≠ r₂) (hfac : ∀ z : ℂ, charPoly γ τ z = (τ : ℂ) * (z - r₁) * (z - r₂)) (t : ℝ) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s) r₁ =
      Complex.exp (r₁ * (t : ℂ)) * (P₀ : ℂ) * ((τ : ℂ) * r₁ + 1) / ((τ : ℂ) * (r₁ - r₂)) := by
  rw [TauCeti.Contour.residue_congr_nhdsNE
    (meanLaplaceRatio_eventuallyEq_rational_nhdsNE P₀ γ hτ t r₁)]
  let g : ℂ → ℂ := fun s ↦
    Complex.exp (s * (t : ℂ)) * (P₀ : ℂ) * ((τ : ℂ) * s + 1) / ((τ : ℂ) * (s - r₂))
  have hg : AnalyticAt ℂ g r₁ := (by fun_prop : AnalyticAt ℂ _ r₁).div (by fun_prop)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ) (sub_ne_zero.mpr hne))
  have heq : (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRational P₀ γ τ s) =
      fun s ↦ g s / (s - r₁) ^ (0 + 1) := funext fun s ↦ by
    dsimp only [g]; rw [meanLaplaceRational_apply, hfac s, pow_one, div_div]; ring_nf
  rw [heq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg 0]; simp [g]

/-- **Residue sum in the overdamped regime** ($4\gamma\tau^2 < 1$, Eq. (11)): the two simple-pole
residues of $e^{st} P_0 / (s + K(s))$ sum to $P_0 S(t)$. -/
theorem residue_meanLaplaceRatio_overdamped_sum (P₀ : ℝ) {γ τ : ℝ} (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 < 1) (t : ℝ) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s)
        ((-(1 + decayParamA γ τ) / (2 * τ) : ℝ) : ℂ) +
      TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s)
        ((-(1 - decayParamA γ τ) / (2 * τ) : ℝ) : ℂ) =
      ((P₀ * survivalOverdamped γ τ t : ℝ) : ℂ) := by
  change TauCeti.Contour.residue _ (rootOver1 γ τ) +
    TauCeti.Contour.residue _ (rootOver2 γ τ) = _
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hA0 : (decayParamA γ τ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (decayParamA_pos h).ne'
  have hne := rootOver_ne hτ h
  have hfac := charPoly_eq_factor_overdamped hτ.ne' h.le
  rw [residue_cexp_mul_ratio_simple hτ.ne' hne hfac t,
    residue_cexp_mul_ratio_simple hτ.ne' hne.symm
      (fun z ↦ by rw [hfac z]; dsimp only [rootOver1, rootOver2]; ring) t]
  rw [show (τ : ℂ) * rootOver1 γ τ + 1 = ((1 - decayParamA γ τ : ℝ) : ℂ) / 2 by
      rw [rootOver1]; push_cast; field_simp [hτ0]; ring,
    show (τ : ℂ) * rootOver2 γ τ + 1 = ((1 + decayParamA γ τ : ℝ) : ℂ) / 2 by
      rw [rootOver2]; push_cast; field_simp [hτ0]; ring,
    show (τ : ℂ) * (rootOver1 γ τ - rootOver2 γ τ) = -(decayParamA γ τ : ℂ) by
      rw [rootOver1, rootOver2]; push_cast; field_simp [hτ0]; ring,
    show (τ : ℂ) * (rootOver2 γ τ - rootOver1 γ τ) = (decayParamA γ τ : ℂ) by
      rw [rootOver1, rootOver2]; push_cast; field_simp [hτ0]; ring,
    show Complex.exp (rootOver1 γ τ * (t : ℂ)) =
        (Real.exp (-t * (1 + decayParamA γ τ) / (2 * τ)) : ℂ) by
      rw [rootOver1, ← Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; ring,
    show Complex.exp (rootOver2 γ τ * (t : ℂ)) =
        (Real.exp (-t * (1 - decayParamA γ τ) / (2 * τ)) : ℂ) by
      rw [rootOver2, ← Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; ring,
    survivalOverdamped_apply]
  push_cast; field_simp [hA0]; ring

/-- **Residue in the critically damped regime** ($4\gamma\tau^2 = 1$): the double pole at
$s = -1/(2\tau)$ gives $P_0 (1 + t/(2\tau)) e^{-t/(2\tau)}$. -/
theorem residue_meanLaplaceRatio_critical (P₀ : ℝ) {γ τ : ℝ} (hτ : 0 < τ)
    (h : 4 * γ * τ ^ 2 = 1) (t : ℝ) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s)
        ((-(1 / (2 * τ)) : ℝ) : ℂ) =
      ((P₀ * survivalCritical τ t : ℝ) : ℂ) := by
  change TauCeti.Contour.residue _ (rootCrit τ) = _
  rw [TauCeti.Contour.residue_congr_nhdsNE
    (meanLaplaceRatio_eventuallyEq_rational_nhdsNE P₀ γ hτ.ne' t (rootCrit τ))]
  let g : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * (P₀ : ℂ) * ((τ : ℂ) * s + 1) / (τ : ℂ)
  have heq : (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRational P₀ γ τ s) =
      fun s ↦ g s / (s - rootCrit τ) ^ (1 + 1) := funext fun s ↦ by
    dsimp only [g, rootCrit]
    rw [meanLaplaceRational_apply, charPoly_eq_factor_critical hτ.ne' h s]
    norm_num; rw [div_div]; ring_nf
  have hd : HasDerivAt g
      (((t : ℂ) * Complex.exp (rootCrit τ * (t : ℂ)) * (P₀ : ℂ) * ((τ : ℂ) * rootCrit τ + 1) +
        Complex.exp (rootCrit τ * (t : ℂ)) * (P₀ : ℂ) * (τ : ℂ)) / (τ : ℂ)) (rootCrit τ) := by
    have h1 : HasDerivAt (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * (P₀ : ℂ))
        ((t : ℂ) * Complex.exp (rootCrit τ * (t : ℂ)) * (P₀ : ℂ)) (rootCrit τ) :=
      (((hasDerivAt_id (rootCrit τ)).mul_const (t : ℂ)).cexp.mul_const (P₀ : ℂ)).congr_deriv
        (by simp [mul_comm])
    have h2 : HasDerivAt (fun s : ℂ ↦ (τ : ℂ) * s + 1) (τ : ℂ) (rootCrit τ) := by
      simpa using ((hasDerivAt_id (rootCrit τ)).const_mul (τ : ℂ)).add_const 1
    exact ((h1.mul h2).div_const (τ : ℂ)).congr_deriv (by ring)
  rw [heq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt (by fun_prop) 1, iteratedDeriv_one,
    hd.deriv, survivalCritical_apply,
    show Complex.exp (rootCrit τ * (t : ℂ)) = (Real.exp (-t / (2 * τ)) : ℂ) by
      rw [rootCrit, ← Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; ring,
    rootCrit]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']; ring

/-- **Residue sum in the underdamped regime** ($4\gamma\tau^2 > 1$): the complex-conjugate simple
poles $-1/(2\tau) \pm i\omega$ sum to the damped oscillation formula. -/
theorem residue_meanLaplaceRatio_underdamped_sum (P₀ : ℝ) {γ τ : ℝ} (hτ : 0 < τ)
    (h : 1 < 4 * γ * τ ^ 2) (t : ℝ) :
    TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s)
        ((-(1 / (2 * τ) : ℝ) : ℂ) + (underdampedFreq γ τ : ℂ) * Complex.I) +
      TauCeti.Contour.residue
        (fun s : ℂ ↦ Complex.exp (s * (t : ℂ)) * meanLaplaceRatio P₀ γ τ s)
        ((-(1 / (2 * τ) : ℝ) : ℂ) - (underdampedFreq γ τ : ℂ) * Complex.I) =
      ((P₀ * survivalUnderdamped γ τ t : ℝ) : ℂ) := by
  change TauCeti.Contour.residue _ (rootUnderPlus γ τ) +
    TauCeti.Contour.residue _ (rootUnderMinus γ τ) = _
  have hω_pos : 0 < underdampedFreq γ τ := underdampedFreq_pos hτ.ne' h
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hω0 : (underdampedFreq γ τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  have hne := rootUnder_ne hτ h
  have hfac := charPoly_eq_factor_underdamped hτ.ne' h.le
  rw [residue_cexp_mul_ratio_simple hτ.ne' hne hfac t,
    residue_cexp_mul_ratio_simple hτ.ne' hne.symm
      (fun z ↦ by rw [hfac z]; dsimp only [rootUnderPlus, rootUnderMinus]; ring) t]
  have hexp_pm : ∀ c : ℝ,
      Complex.exp (((-(1 / (2 * τ) : ℝ) : ℂ) + (c * underdampedFreq γ τ : ℝ) * Complex.I) *
          (t : ℂ)) = (Real.exp (-t / (2 * τ)) : ℂ) *
        ((Real.cos (c * underdampedFreq γ τ * t) : ℂ) +
          (Real.sin (c * underdampedFreq γ τ * t) : ℂ) * Complex.I) := fun c ↦ by
    rw [add_mul, Complex.exp_add,
      show ((-(1 / (2 * τ) : ℝ) : ℂ) * (t : ℂ)) = ((-t / (2 * τ) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_exp, show (c * underdampedFreq γ τ : ℝ) * Complex.I * (t : ℂ) =
        ((c * underdampedFreq γ τ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show (τ : ℂ) * rootUnderPlus γ τ + 1 =
        1 / 2 + (τ : ℂ) * (underdampedFreq γ τ : ℂ) * Complex.I by
      rw [rootUnderPlus]; push_cast; field_simp [hτ0]; ring,
    show (τ : ℂ) * rootUnderMinus γ τ + 1 =
        1 / 2 - (τ : ℂ) * (underdampedFreq γ τ : ℂ) * Complex.I by
      rw [rootUnderMinus]; push_cast; field_simp [hτ0]; ring,
    show (τ : ℂ) * (rootUnderPlus γ τ - rootUnderMinus γ τ) =
        2 * (τ : ℂ) * (underdampedFreq γ τ : ℂ) * Complex.I by
      rw [rootUnderPlus, rootUnderMinus]; ring,
    show (τ : ℂ) * (rootUnderMinus γ τ - rootUnderPlus γ τ) =
        -(2 * (τ : ℂ) * (underdampedFreq γ τ : ℂ) * Complex.I) by
      rw [rootUnderPlus, rootUnderMinus]; ring,
    show rootUnderPlus γ τ = (-(1 / (2 * τ) : ℝ) : ℂ) +
        ((1 : ℝ) * underdampedFreq γ τ : ℝ) * Complex.I by simp [rootUnderPlus],
    show rootUnderMinus γ τ = (-(1 / (2 * τ) : ℝ) : ℂ) +
        ((-1 : ℝ) * underdampedFreq γ τ : ℝ) * Complex.I by simp [rootUnderMinus, sub_eq_add_neg],
    hexp_pm 1, hexp_pm (-1), survivalUnderdamped_apply]
  simp only [one_mul, neg_mul, Real.cos_neg, Real.sin_neg]; push_cast
  field_simp [hτ0, hω0, Complex.I_ne_zero]; ring

/-! ### 2. Rectangular Contour Bromwich Inversion (Eq. (A2)) and `BromwichHalfPlane` Bridge -/

private lemma charPoly_roots_exist {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) :
    ∃ r₁ r₂ : ℂ, -(1 / τ) ≤ r₁.re ∧ r₁.re ≤ 0 ∧ |r₁.im| ≤ underdampedFreq γ τ ∧
      -(1 / τ) ≤ r₂.re ∧ r₂.re ≤ 0 ∧ |r₂.im| ≤ underdampedFreq γ τ ∧
      ∀ z : ℂ, charPoly γ τ z = (τ : ℂ) * (z - r₁) * (z - r₂) := by
  have hω0 : 0 ≤ underdampedFreq γ τ := by rw [underdampedFreq_apply]; positivity
  have hτ2 : 0 < 2 * τ := by positivity
  have hre_bnd : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → -(1 / τ) ≤ -(x / (2 * τ)) ∧ -(x / (2 * τ)) ≤ 0 :=
    fun x hx0 hx2 ↦ ⟨by rw [neg_le_neg_iff, div_le_div_iff₀ hτ2 hτ]; nlinarith,
      neg_nonpos.mpr (div_nonneg hx0 hτ2.le)⟩
  have hc1 : -(1 / τ) ≤ -(1 / (2 * τ)) :=
    by rw [neg_le_neg_iff, div_le_div_iff₀ hτ2 hτ]; linarith
  have hc2 : -(1 / (2 * τ)) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one hτ2.le)
  rcases lt_trichotomy (4 * γ * τ ^ 2) 1 with h1 | h2 | h3
  · have hA0 : 0 ≤ decayParamA γ τ := decayParamA_nonneg γ τ
    have hA1 : decayParamA γ τ ≤ 1 := by
      rw [decayParamA_apply]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg τ])
    obtain ⟨h1l, h1u⟩ := hre_bnd (1 + decayParamA γ τ) (by linarith) (by linarith)
    obtain ⟨h2l, h2u⟩ := hre_bnd (1 - decayParamA γ τ) (by linarith) (by linarith)
    refine ⟨rootOver1 γ τ, rootOver2 γ τ, ?_, ?_, ?_, ?_, ?_, ?_,
      charPoly_eq_factor_overdamped hτ.ne' h1.le⟩
    all_goals simp only [rootOver1, rootOver2, Complex.ofReal_re, Complex.ofReal_im,
      neg_div, abs_zero]
    all_goals assumption
  · refine ⟨rootCrit τ, rootCrit τ, ?_, ?_, ?_, ?_, ?_, ?_, fun z ↦ by
        simpa only [rootCrit, sq, mul_assoc] using charPoly_eq_factor_critical hτ.ne' h2 z⟩
    all_goals simp only [rootCrit, Complex.ofReal_re, Complex.ofReal_im, abs_zero]; assumption
  · refine ⟨rootUnderPlus γ τ, rootUnderMinus γ τ,
      by simpa [rootUnderPlus] using hc1, by simpa [rootUnderPlus] using hc2,
      by simpa [rootUnderPlus] using (abs_of_nonneg hω0).le,
      by simpa [rootUnderMinus] using hc1, by simpa [rootUnderMinus] using hc2,
      by simpa [rootUnderMinus] using (abs_of_nonneg hω0).le,
      charPoly_eq_factor_underdamped hτ.ne' h3.le⟩

theorem charPoly_ne_zero_of_re_pos {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) {z : ℂ} (hz : 0 < z.re) :
    charPoly γ τ z ≠ 0 ∧ (τ : ℂ) * z + 1 ≠ 0 := by
  obtain ⟨r₁, r₂, _, hr₁, _, _, hr₂, _, hfac⟩ := charPoly_roots_exist hγ hτ
  have hne : ∀ r : ℂ, r.re ≤ 0 → z - r ≠ 0 := fun r hr ↦ re_pos_ne_zero (by simp; linarith)
  refine ⟨?_, one_add_tau_mul_ne_zero hτ ((div_neg_of_neg_of_pos (by norm_num) hτ).trans hz)⟩
  rw [hfac z]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') (hne r₁ hr₁)) (hne r₂ hr₂)

theorem add_kernelLaplace_ne_zero_of_re_pos {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) {z : ℂ}
    (hz : 0 < z.re) : z + kernelLaplace γ τ z ≠ 0 := by
  obtain ⟨hc, hd⟩ := charPoly_ne_zero_of_re_pos hγ hτ hz
  exact (not_congr (add_kernelLaplace_eq_zero_iff hd)).mpr hc

private lemma norm_sub_root_ge_of_re_nonpos {r z : ℂ} {σ₁ : ℝ} (hr : r.re ≤ 0) (hσ₁ : 0 < σ₁)
    (hz : σ₁ ≤ z.re) : 1 + ‖z‖ ≤ ((1 + ‖r‖) / σ₁ + 1) * ‖z - r‖ := by
  have h1 : σ₁ ≤ ‖z - r‖ := (by linarith : σ₁ ≤ z.re - r.re).trans
    ((le_abs_self _).trans (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - r)))
  have h2 : 1 + ‖r‖ ≤ ((1 + ‖r‖) / σ₁) * ‖z - r‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ₁]; nlinarith [norm_nonneg r]
  have htri : ‖z‖ ≤ ‖z - r‖ + ‖r‖ := by simpa using norm_add_le (z - r) r
  linarith

theorem hasHalfPlaneDecay_meanLaplaceRatio_sub (P₀ : ℝ) {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ) :
    HasHalfPlaneDecay 0 0 (fun s : ℂ ↦ meanLaplaceRatio P₀ γ τ s - (P₀ : ℂ) / (s + 1)) := by
  rw [hasHalfPlaneDecay_iff]
  have hsub_eq : ∀ z : ℂ, 0 < z.re → meanLaplaceRatio P₀ γ τ z - (P₀ : ℂ) / (z + 1) =
      (P₀ : ℂ) * ((τ : ℂ) * z + 1 - (τ : ℂ) * (γ : ℂ)) / (charPoly γ τ z * (z + 1)) := by
    intro z hz; obtain ⟨hc, hd⟩ := charPoly_ne_zero_of_re_pos hγ hτ hz
    rw [meanLaplaceRatio_eq_rational hd, meanLaplaceRational_apply,
      div_sub_div _ _ hc (re_pos_ne_zero (by simp; linarith))]
    congr 1; rw [charPoly_apply]; ring
  refine ⟨?_, fun σ₁ hσ₁ ↦ ?_⟩
  · refine DifferentiableOn.congr (f := fun z : ℂ ↦
        (P₀ : ℂ) * ((τ : ℂ) * z + 1 - (τ : ℂ) * (γ : ℂ)) / (charPoly γ τ z * (z + 1)))
      (fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_) hsub_eq
    have hz_re : (0 : ℝ) < z.re := hz
    obtain ⟨hc, _⟩ := charPoly_ne_zero_of_re_pos hγ hτ hz_re
    have hdiff_c : DifferentiableAt ℂ (charPoly γ τ) z := by simp only [charPoly_def]; fun_prop
    exact (by fun_prop : DifferentiableAt ℂ _ z).div (hdiff_c.mul (by fun_prop))
      (mul_ne_zero hc (re_pos_ne_zero (by simp; linarith)))
  · obtain ⟨r₁, r₂, _, hr₁, _, _, hr₂, _, hfac⟩ := charPoly_roots_exist hγ hτ
    let K₁ := (1 + ‖r₁‖) / σ₁ + 1; let K₂ := (1 + ‖r₂‖) / σ₁ + 1
    let K₃ := (1 + ‖(-1 : ℂ)‖) / σ₁ + 1; let M : ℝ := max τ |1 - τ * γ|
    have hK : 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ := ⟨by positivity, by positivity, by positivity⟩
    refine ⟨|P₀| * M * (K₁ * K₂ * K₃) / τ, by positivity, fun z hz ↦ ?_⟩
    rw [hsub_eq z (hσ₁.trans_le hz), norm_div, hfac z]
    have hden_lb : (τ / (K₁ * K₂ * K₃)) * (1 + ‖z‖) ^ 3 ≤
        ‖(τ : ℂ) * (z - r₁) * (z - r₂) * (z + 1)‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      have hprod : (1 + ‖z‖) ^ 3 ≤ (K₁ * K₂ * K₃) * (‖z - r₁‖ * ‖z - r₂‖ * ‖z + 1‖) := by
        have hb1 := norm_sub_root_ge_of_re_nonpos hr₁ hσ₁ hz
        have hb2 := norm_sub_root_ge_of_re_nonpos hr₂ hσ₁ hz
        have hb3 : 1 + ‖z‖ ≤ K₃ * ‖z + 1‖ := by
          simpa only [sub_neg_eq_add] using
            norm_sub_root_ge_of_re_nonpos (r := -1) (by norm_num) hσ₁ hz
        nlinarith [mul_le_mul (mul_le_mul hb1 hb2 (by positivity) (by positivity)) hb3
          (by positivity) (by positivity)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < K₁ * K₂ * K₃)]; nlinarith
    have hnum_ub : ‖(P₀ : ℂ) * ((τ : ℂ) * z + 1 - (τ : ℂ) * (γ : ℂ))‖ ≤
        |P₀| * M * (1 + ‖z‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc,
        show (τ : ℂ) * z + 1 - (τ : ℂ) * (γ : ℂ) =
          (τ : ℂ) * z + ((1 - τ * γ : ℝ) : ℂ) by push_cast; ring]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hτ.le,
        Real.norm_eq_abs]
      nlinarith [le_max_left τ |1 - τ * γ|, le_max_right τ |1 - τ * γ|, norm_nonneg z]
    have hz1_pos : 0 < 1 + ‖z‖ := by positivity
    exact (div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb).trans_eq
      (by field_simp [hτ.ne', hK.1.ne', hK.2.1.ne', hK.2.2.ne', hz1_pos.ne'])

private lemma rect_bromwich_tendsto {g : ℂ → ℂ} {S : Finset ℂ} {σ t R₀ C : ℝ} (hσ : 0 < σ)
    (ht : 0 < t) (hR₀ : 0 < R₀) (hC : 0 ≤ C)
    (hS_box : ∀ r ∈ S, -R₀ < r.re ∧ r.re < σ ∧ |r.im| < R₀)
    (hg_diff : DifferentiableOn ℂ g (Set.univ \ (S : Set ℂ)))
    (hg_mero : ∀ r ∈ S, MeromorphicAt g r)
    (hg_bound : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ in (-R)..R, Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
          g ((σ : ℂ) + (y : ℂ) * Complex.I)) atTop
      (𝓝 (∑ r ∈ S,
        TauCeti.Contour.residue (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * g z) r)) := by
  let f : ℂ → ℂ := fun z ↦ Complex.exp (z * (t : ℂ)) * g z
  let resSum : ℂ := ∑ r ∈ S, TauCeti.Contour.residue f r
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ (S : Set ℂ)) :=
    ((by fun_prop : Differentiable ℂ fun z : ℂ ↦
      Complex.exp (z * (t : ℂ))).differentiableOn.mono (Set.subset_univ _)).mul hg_diff
  have hf_mero : ∀ r ∈ S, MeromorphicAt f r := fun r hr ↦
    ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (z * (t : ℂ))) r).meromorphicAt).mul
      (hg_mero r hr)
  have hbox_eq : ∀ R : ℝ, max R₀ 1 ≤ R →
      (2 * (Real.pi : ℂ))⁻¹ *
          (∫ y : ℝ in (-R)..R, f ((σ : ℂ) + (y : ℂ) * Complex.I)) - resSum =
        (2 * (Real.pi : ℂ))⁻¹ * (∫ y : ℝ in (-R)..R, f ((-R : ℂ) + (y : ℂ) * Complex.I)) +
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ((∫ x : ℝ in (-R)..σ, f ((x : ℂ) + (R : ℂ) * Complex.I)) -
              ∫ x : ℝ in (-R)..σ, f ((x : ℂ) + (-R : ℝ) * Complex.I)) := fun R hR ↦ by
    let z₀ : ℂ := (-R : ℝ) + (-R : ℝ) * Complex.I; let w₀ : ℂ := (σ : ℂ) + (R : ℝ) * Complex.I
    have hzw : z₀.re = -R ∧ z₀.im = -R ∧ w₀.re = σ ∧ w₀.im = R := by simp [z₀, w₀]
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans hR
    have hfront_off : ∀ p ∈ frontier (Complex.Rectangle z₀ w₀), p ∉ (S : Set ℂ) :=
      fun p hp hpS ↦ by
      obtain ⟨hre1, hre2, him⟩ := hS_box p hpS
      rw [Complex.frontier_rectangle, hzw.1, hzw.2.1, hzw.2.2.1, hzw.2.2.2] at hp
      simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with ⟨_, hpim | hpim⟩ | ⟨hpre | hpre, _⟩ <;>
        linarith [(abs_lt.mp him).1, (abs_lt.mp him).2]
    have hres := TauCeti.Contour.classicalResidueTheorem_starConvex (starConvex_univ (0 : ℂ))
      isOpen_univ hf_diff (fun r hr _ ↦ hf_mero r hr) (Complex.isPiecewiseC1On_rectBoundary z₀ w₀)
      (fun _ _ ↦ Set.mem_univ _)
      ((Complex.rectBoundary_zero z₀ w₀).trans (Complex.rectBoundary_four z₀ w₀).symm)
      (fun u _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier u))
    have hsum_eq : (∑ r ∈ S,
        (TauCeti.Contour.windingNumber (Complex.rectBoundary z₀ w₀) 0 4 r : ℂ) *
          TauCeti.Contour.residue f r) = resSum := Finset.sum_congr rfl fun r hr ↦ by
      obtain ⟨hre1, hre2, him⟩ := hS_box r hr
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hzw.1, hzw.2.1, hzw.2.2.1, hzw.2.2.2]
        exact ⟨⟨by linarith, hre2⟩,
          ⟨by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩⟩)]; simp
    rw [hsum_eq, Complex.integral_rectBoundary
        (hf_diff.continuousOn.mono fun p hp ↦ ⟨Set.mem_univ p, hfront_off p hp⟩),
      hzw.1, hzw.2.1, hzw.2.2.1, hzw.2.2.2] at hres
    have hpi0 : 2 * (Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hden : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi0 Complex.I_ne_zero
    simp only [smul_eq_mul, Complex.ofReal_neg] at hres ⊢
    apply mul_left_cancel₀ hden
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      show 2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ))⁻¹ = Complex.I by
        field_simp [hpi0], mul_inv_cancel₀ hden, one_mul]
    linear_combination hres
  have hnorm_f_exp : ∀ x y : ℝ, ‖f ((x : ℂ) + (y : ℂ) * Complex.I)‖ =
      Real.exp (x * t) * ‖g ((x : ℂ) + (y : ℂ) * Complex.I)‖ := fun x y ↦ by
    dsimp only [f]; rw [norm_mul, Complex.norm_exp]; congr 1; simp [Complex.mul_re]
  have hhor_bound : ∀ sgn : ℝ, |sgn| = 1 → ∀ R : ℝ, max R₀ 1 ≤ R →
      ‖∫ x : ℝ in (-R)..σ, f ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖ ≤
        (C / R) * (Real.exp (t * σ) / t) := fun sgn hsgn R hR ↦ by
    have hRR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans hR
    have hRpos : 0 < R := hR₀.trans_le hRR₀
    have hle : -R ≤ σ := by linarith
    have hcont : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + (sgn * R : ℝ) * Complex.I))
        (Set.Icc (-R) σ) :=
      hf_diff.continuousOn.comp (by fun_prop : Continuous fun x : ℝ ↦
          (x : ℂ) + (sgn * R : ℝ) * Complex.I).continuousOn fun x _ ↦
        ⟨Set.mem_univ _, fun hxS ↦ by
          have him := (hS_box _ hxS).2.2
          simp [abs_mul, hsgn, abs_of_pos hRpos] at him; linarith⟩
    have hmono : (∫ x : ℝ in (-R)..σ, ‖f ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖) ≤
        ∫ x : ℝ in (-R)..σ, (C / R) * Real.exp (t * x) := by
      refine intervalIntegral.integral_mono_on hle ((hcont.norm).intervalIntegrable_of_Icc hle)
        ((by fun_prop : Continuous fun x : ℝ ↦ (C / R) * Real.exp (t * x)).intervalIntegrable _ _)
        fun x _ ↦ ?_
      rw [hnorm_f_exp]
      have hnormz : R ≤ ‖(x : ℂ) + (sgn * R : ℝ) * Complex.I‖ := by
        simpa [abs_mul, hsgn, abs_of_pos hRpos] using
          Complex.abs_im_le_norm ((x : ℂ) + (sgn * R : ℝ) * Complex.I)
      have hg_le := (hg_bound _ (hRR₀.trans hnormz)).trans
        (div_le_div_of_nonneg_left hC hRpos hnormz)
      exact (mul_le_mul_of_nonneg_left hg_le (Real.exp_pos _).le).trans_eq (by ring_nf)
    calc ‖∫ x : ℝ in (-R)..σ, f ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖
        ≤ ∫ x : ℝ in (-R)..σ, ‖f ((x : ℂ) + (sgn * R : ℝ) * Complex.I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ (C / R) * ((Real.exp (t * σ) - Real.exp (t * (-R))) / t) := hmono.trans_eq (by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left (fun u ↦ Real.exp u) ht.ne',
            integral_exp, smul_eq_mul]; ring)
      _ ≤ (C / R) * (Real.exp (t * σ) / t) := by gcongr; linarith [Real.exp_pos (t * (-R))]
  have hvert_bound : ∀ R : ℝ, max R₀ 1 ≤ R →
      ‖∫ y : ℝ in (-R)..R, f ((-R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ 2 * C * Real.exp (-R * t) :=
    fun R hR ↦ by
      have hRR₀ : R₀ ≤ R := (le_max_left R₀ 1).trans hR
      have hRpos : 0 < R := hR₀.trans_le hRR₀
      have hbd : ∀ y ∈ Set.uIoc (-R) R,
          ‖f ((-R : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (C / R) * Real.exp (-R * t) := fun y _ ↦ by
        rw [show ((-R : ℂ) + (y : ℂ) * Complex.I) = ((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I by
          push_cast; rfl, hnorm_f_exp]
        have hnormz : R ≤ ‖((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ := by
          simpa [abs_neg, abs_of_pos hRpos] using
            Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        exact (mul_le_mul_of_nonneg_left ((hg_bound _ (hRR₀.trans hnormz)).trans
          (div_le_div_of_nonneg_left hC hRpos hnormz)) (Real.exp_pos _).le).trans_eq (by ring)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans_eq
        (by rw [show R - (-R) = 2 * R by ring, abs_of_pos (by linarith)]; field_simp [hRpos.ne'])
  have hdiff_zero : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
      (∫ y : ℝ in (-R)..R, f ((σ : ℂ) + (y : ℂ) * Complex.I)) - resSum) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hL1 : Tendsto (fun R : ℝ ↦ Real.exp (-R * t)) atTop (𝓝 0) := by
      simp_rw [show ∀ R : ℝ, -R * t = (-t) * R from fun R ↦ by ring]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
    have hupper : Tendsto (fun R : ℝ ↦ (2 * Real.pi)⁻¹ * (2 * C * Real.exp (-R * t)) +
        (2 * Real.pi)⁻¹ * (2 * ((C / R) * (Real.exp (t * σ) / t)))) atTop (𝓝 0) := by
      simpa using ((hL1.const_mul (2 * C)).const_mul (2 * Real.pi)⁻¹).add
        ((((tendsto_const_nhds.div_atTop tendsto_id).mul_const (Real.exp (t * σ) / t)).const_mul
          2).const_mul (2 * Real.pi)⁻¹)
    refine squeeze_zero' (eventually_atTop.mpr ⟨max R₀ 1, fun _ _ ↦ norm_nonneg _⟩)
      (eventually_atTop.mpr ⟨max R₀ 1, fun R hR ↦ ?_⟩) hupper
    rw [hbox_eq R hR]
    have hpi_c : ‖2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by simp
    have hb_top := hhor_bound 1 (by norm_num) R hR
    have hb_bot := hhor_bound (-1) (by norm_num) R hR
    simp only [one_mul, neg_one_mul] at hb_top hb_bot
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_inv, hpi_c, norm_inv, norm_mul, Complex.norm_I, mul_one, hpi_c]
    exact add_le_add (mul_le_mul_of_nonneg_left (hvert_bound R hR) (by positivity))
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (by positivity))
  simpa using hdiff_zero.add_const resSum

private lemma finset_eq_of_charPoly_roots {γ τ : ℝ} (hτ : τ ≠ 0) {r₁ r₂ a b : ℂ} (hne : a ≠ b)
    (hfac : ∀ z : ℂ, charPoly γ τ z = (τ : ℂ) * (z - r₁) * (z - r₂))
    (hfac' : ∀ z : ℂ, charPoly γ τ z = (τ : ℂ) * (z - a) * (z - b)) :
    (if r₁ = r₂ then ({r₁} : Finset ℂ) else {r₁, r₂}) = {a, b} := by
  have hmem : ∀ w : ℂ, charPoly γ τ w = 0 → w ∈ ({r₁, r₂} : Finset ℂ) := fun w hw ↦ by
    rw [hfac w] at hw
    rcases mul_eq_zero.mp hw with hτr | h2
    · exact (mul_eq_zero.mp hτr).elim (fun h0 ↦ absurd h0 (Complex.ofReal_ne_zero.mpr hτ))
        (fun h1 ↦ by simp [sub_eq_zero.mp h1])
    · simp [sub_eq_zero.mp h2]
  have ha : a ∈ ({r₁, r₂} : Finset ℂ) := hmem a (by rw [hfac' a]; simp)
  have hb : b ∈ ({r₁, r₂} : Finset ℂ) := hmem b (by rw [hfac' b]; simp)
  have h12 : r₁ ≠ r₂ := fun h12 ↦ by
    rw [h12, Finset.insert_eq_self.mpr (Finset.mem_singleton.mpr rfl),
      Finset.mem_singleton] at ha hb; exact hne (ha.trans hb.symm)
  simp only [h12, ↓reduceIte]
  exact (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
    (by rw [Finset.card_pair hne, Finset.card_pair h12])).symm

/-- **Bromwich contour inversion for the mean non-decay probability (Eq. (A2) $\to$ Eq. (11))**:
for $\gamma \ge 0$, $\tau > 0$, $\sigma > 0$, and $t > 0$, the symmetric vertical contour integral
of $e^{st} P_0 / (s + K(s))$ converges to $P_0 S(t)$ (`survivalUnified γ τ t`) across all three
damping regimes. -/
theorem bromwich_rect_tendsto_survival (P₀ : ℝ) {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ in (-R)..R, Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
          meanLaplaceRatio P₀ γ τ ((σ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 ((P₀ * survivalUnified γ τ t : ℝ) : ℂ)) := by
  let R₀ : ℝ := max (2 * (1 / τ + underdampedFreq γ τ + 1)) 1
  let C : ℝ := 4 * |P₀| * (τ + 1) / τ
  have hR₀ : 0 < R₀ := by positivity
  have hC : 0 ≤ C := by positivity
  have hω0 : 0 ≤ underdampedFreq γ τ := by rw [underdampedFreq_apply]; positivity
  obtain ⟨r₁, r₂, hr₁_lo, hr₁_hi, hr₁_im, hr₂_lo, hr₂_hi, hr₂_im, hfac⟩ :=
    charPoly_roots_exist hγ hτ
  have hbox_r : ∀ r : ℂ, -(1 / τ) ≤ r.re → r.re ≤ 0 → |r.im| ≤ underdampedFreq γ τ →
      -R₀ < r.re ∧ r.re < σ ∧ |r.im| < R₀ := fun r _ hhi him ↦ by
    have hR₀_ge : 1 / τ + underdampedFreq γ τ + 1 ≤ R₀ := le_trans
      (by linarith [one_div_pos.mpr hτ]) (le_max_left (2 * (1 / τ + underdampedFreq γ τ + 1)) 1)
    exact ⟨by linarith [one_div_pos.mpr hτ], hhi.trans_lt hσ, him.trans_lt (by linarith)⟩
  have hbound : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖meanLaplaceRational P₀ γ τ z‖ ≤ C / ‖z‖ := fun z hz ↦ by
    have hRpole : 2 * (1 / τ + underdampedFreq γ τ + 1) ≤ ‖z‖ := (le_max_left _ _).trans hz
    have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hnorm_r : ∀ r : ℂ, -(1 / τ) ≤ r.re → r.re ≤ 0 → |r.im| ≤ underdampedFreq γ τ →
        ‖z‖ / 2 ≤ ‖z - r‖ := fun r _ hhi him ↦ by
      have hr_norm : ‖r‖ ≤ 1 / τ + underdampedFreq γ τ :=
        (Complex.norm_le_abs_re_add_abs_im r).trans (by rw [abs_of_nonpos hhi]; linarith)
      have : ‖z‖ ≤ ‖z - r‖ + ‖r‖ := by simpa using norm_add_le (z - r) r
      linarith
    rw [meanLaplaceRational_apply, norm_div, hfac z]
    have hden_lb : (τ / 4) * ‖z‖ ^ 2 ≤ ‖(τ : ℂ) * (z - r₁) * (z - r₂)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      have hb1 := hnorm_r r₁ hr₁_lo hr₁_hi hr₁_im; have hb2 := hnorm_r r₂ hr₂_lo hr₂_hi hr₂_im
      nlinarith [mul_le_mul hb1 hb2 (by positivity) (by positivity)]
    have hnum_ub : ‖(P₀ : ℂ) * ((τ : ℂ) * z + 1)‖ ≤ |P₀| * (τ + 1) * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le, norm_one]; linarith
    exact (div_le_div₀ (by positivity) hnum_ub (by positivity) hden_lb).trans_eq
      (by dsimp only [C]; field_simp [hτ.ne', (zero_lt_one.trans_le hz1).ne'])
  have hcongr_vert : (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
      ∫ y : ℝ in (-R)..R, Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        meanLaplaceRatio P₀ γ τ ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ in (-R)..R, Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
          meanLaplaceRational P₀ γ τ ((σ : ℂ) + (y : ℂ) * Complex.I) := funext fun R ↦
    congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·) (intervalIntegral.integral_congr fun y _ ↦ congrArg _
      (meanLaplaceRatio_eq_rational (charPoly_ne_zero_of_re_pos hγ hτ (by simp [hσ])).2))
  rw [hcongr_vert]
  let S : Finset ℂ := if r₁ = r₂ then {r₁} else {r₁, r₂}
  have hS_box : ∀ r ∈ S, -R₀ < r.re ∧ r.re < σ ∧ |r.im| < R₀ := fun r hr ↦ by
    have hmem : r = r₁ ∨ r = r₂ := by dsimp only [S] at hr; split_ifs at hr <;> simp_all
    rcases hmem with rfl | rfl
    exacts [hbox_r r hr₁_lo hr₁_hi hr₁_im, hbox_r r hr₂_lo hr₂_hi hr₂_im]
  have hg_diff : DifferentiableOn ℂ (meanLaplaceRational P₀ γ τ) (Set.univ \ (S : Set ℂ)) :=
    fun z hz ↦ by
      have hne1 : z ≠ r₁ := fun h ↦ hz.2 (by by_cases h12 : r₁ = r₂ <;> simp [S, h12, h])
      have hne2 : z ≠ r₂ := fun h ↦ hz.2 (by by_cases h12 : r₁ = r₂ <;> simp [S, h12, h])
      have hc : charPoly γ τ z ≠ 0 := by
        rw [hfac z]
        exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') (sub_ne_zero.mpr hne1))
          (sub_ne_zero.mpr hne2)
      rw [meanLaplaceRational_def]
      exact ((by fun_prop : DifferentiableAt ℂ _ z).div
        (by simp only [charPoly_def]; fun_prop) hc).differentiableWithinAt
  have hg_mero : ∀ r ∈ S, MeromorphicAt (meanLaplaceRational P₀ γ τ) r := fun r _ ↦ by
    rw [meanLaplaceRational_def]
    exact (by fun_prop : AnalyticAt ℂ _ r).meromorphicAt.div
      (by simp only [charPoly_def]; fun_prop : AnalyticAt ℂ (charPoly γ τ) r).meromorphicAt
  have hlim := rect_bromwich_tendsto hσ ht hR₀ hC hS_box hg_diff hg_mero hbound
  have hsum_val : (∑ r ∈ S, TauCeti.Contour.residue
      (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * meanLaplaceRational P₀ γ τ z) r) =
      ((P₀ * survivalUnified γ τ t : ℝ) : ℂ) := by
    have hres_eq : ∀ r : ℂ,
        TauCeti.Contour.residue
            (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * meanLaplaceRational P₀ γ τ z) r =
          TauCeti.Contour.residue
            (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * meanLaplaceRatio P₀ γ τ z) r := fun r ↦
      (TauCeti.Contour.residue_congr_nhdsNE
        (meanLaplaceRatio_eventuallyEq_rational_nhdsNE P₀ γ hτ.ne' t r)).symm
    rcases lt_trichotomy (4 * γ * τ ^ 2) 1 with hov | hcr | hun
    · have hne := rootOver_ne hτ hov; dsimp only [S]
      rw [finset_eq_of_charPoly_roots hτ.ne' hne hfac
          (charPoly_eq_factor_overdamped hτ.ne' hov.le), Finset.sum_pair hne, hres_eq, hres_eq,
        survivalUnified_of_overdamped hov]
      simpa only [rootOver1, rootOver2] using residue_meanLaplaceRatio_overdamped_sum P₀ hτ hov t
    · have hroot : ∀ r, charPoly γ τ r = 0 → r = rootCrit τ := fun r hr ↦ by
        rw [charPoly_eq_factor_critical hτ.ne' hcr] at hr
        exact (mul_eq_zero.mp hr).elim (fun h0 ↦ absurd h0 (Complex.ofReal_ne_zero.mpr hτ.ne'))
          (fun hsq ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      rw [show S = {rootCrit τ} by
          simp [S, hroot r₁ (by rw [hfac r₁]; simp), hroot r₂ (by rw [hfac r₂]; simp)],
        Finset.sum_singleton, hres_eq, survivalUnified_of_critical hcr]
      simpa only [rootCrit] using residue_meanLaplaceRatio_critical P₀ hτ hcr t
    · have hne := rootUnder_ne hτ hun; dsimp only [S]
      rw [finset_eq_of_charPoly_roots hτ.ne' hne hfac
          (charPoly_eq_factor_underdamped hτ.ne' hun.le), Finset.sum_pair hne, hres_eq, hres_eq,
        survivalUnified_of_underdamped hun]
      simpa only [rootUnderPlus, rootUnderMinus] using
        residue_meanLaplaceRatio_underdamped_sum P₀ hτ hun t
  rwa [hsum_val] at hlim

/-- Overdamped specialization of `bromwich_rect_tendsto_survival` recovering Eq. (11)
(`survivalOverdamped`) directly from Eq. (A2). -/
theorem bromwich_rect_tendsto_survivalOverdamped (P₀ : ℝ) {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ)
    (hov : 4 * γ * τ ^ 2 < 1) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
        ∫ y : ℝ in (-R)..R, Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
          meanLaplaceRatio P₀ γ τ ((σ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 ((P₀ * survivalOverdamped γ τ t : ℝ) : ℂ)) := by
  simpa only [survivalUnified_of_overdamped hov] using
    bromwich_rect_tendsto_survival P₀ hγ hτ hσ ht

/-- **Bromwich half-plane representation**: subtracting $P_0 / (s + 1)$ yields a decaying
function in `HasHalfPlaneDecay 0 0` whose `bromwichHalfPlaneReal` equals
$P_0 S(t) - P_0 e^{-t}$ for all $t > 0$. -/
theorem bromwichHalfPlaneReal_eq_survival (P₀ : ℝ) {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    P₀ * Real.exp (-t) +
        bromwichHalfPlaneReal σ (fun s : ℂ ↦ meanLaplaceRatio P₀ γ τ s - (P₀ : ℂ) / (s + 1)) t =
      P₀ * survivalUnified γ τ t := by
  let F : ℂ → ℂ := fun s ↦ meanLaplaceRatio P₀ γ τ s - (P₀ : ℂ) / (s + 1)
  have hdecay : HasHalfPlaneDecay 0 0 F := hasHalfPlaneDecay_meanLaplaceRatio_sub P₀ hγ hτ
  have hvint : Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * F z) σ :=
    hdecay.verticalIntegrable_cexp_mul hσ t
  have hF_lim : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ in (-R)..R,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        F ((σ : ℂ) + (y : ℂ) * Complex.I)) atTop (𝓝 (bromwichHalfPlane σ F t)) := by
    rw [bromwichHalfPlane_def, verticalLineIntegral_def, one_div]
    exact (intervalIntegral_tendsto_integral hvint tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have hg2_lim : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ in (-R)..R,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        ((P₀ : ℂ) / (((σ : ℂ) + (y : ℂ) * Complex.I) + 1)))
      atTop (𝓝 ((P₀ * Real.exp (-t) : ℝ) : ℂ)) := by
    have hres_lim := rect_bromwich_tendsto (g := fun z : ℂ ↦ (P₀ : ℂ) / (z + 1))
      (S := {-1}) hσ ht (by norm_num : (0 : ℝ) < 2) (by positivity : (0 : ℝ) ≤ 2 * |P₀|)
      (fun r hr ↦ by simp [Finset.mem_singleton.mp hr]; linarith)
      (fun z hz ↦ ((by fun_prop : DifferentiableAt ℂ _ z).div (by fun_prop) fun h0 ↦
        hz.2 (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h0))).differentiableWithinAt)
      (fun r _ ↦ (by fun_prop : AnalyticAt ℂ _ r).meromorphicAt.div (by fun_prop)) fun z _ ↦ by
        have htri : ‖z‖ ≤ ‖z + 1‖ + ‖(-1 : ℂ)‖ := by simpa using norm_add_le (z + 1) (-1)
        have hz1 : ‖z‖ / 2 ≤ ‖z + 1‖ := by rw [norm_neg, norm_one] at htri; linarith
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hz1).trans_eq (by ring)
    have hres_val : TauCeti.Contour.residue
        (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * ((P₀ : ℂ) / (z + 1))) (-1) =
        ((P₀ * Real.exp (-t) : ℝ) : ℂ) := by
      rw [show (fun z : ℂ ↦ Complex.exp (z * (t : ℂ)) * ((P₀ : ℂ) / (z + 1))) = fun z ↦
          (Complex.exp (z * (t : ℂ)) * (P₀ : ℂ)) / (z - (-1)) ^ (0 + 1) from funext fun z ↦ by
            rw [pow_one, sub_neg_eq_add, mul_div_assoc'],
        TauCeti.Contour.residue_div_sub_pow_of_analyticAt (by fun_prop) 0]
      simp [Complex.ofReal_exp, mul_comm]
    simpa [Finset.sum_singleton, hres_val] using hres_lim
  have hadd_lim : Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ * ∫ y : ℝ in (-R)..R,
      Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
        meanLaplaceRatio P₀ γ τ ((σ : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (((P₀ * Real.exp (-t) : ℝ) : ℂ) + bromwichHalfPlane σ F t)) := by
    refine (hg2_lim.add hF_lim).congr' (.of_forall fun R ↦ ?_)
    have h1 : IntervalIntegrable (fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
          ((P₀ : ℂ) / (((σ : ℂ) + (y : ℂ) * Complex.I) + 1))) volume (-R) R :=
      Continuous.intervalIntegrable ((by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ))).mul
          (continuous_const.div (by fun_prop) fun y h0 ↦ by
            have := congrArg Complex.re h0; simp at this; linarith)) _ _
    rw [← mul_add, ← intervalIntegral.integral_add h1 hvint.intervalIntegrable]
    exact congrArg ((2 * (Real.pi : ℂ))⁻¹ * ·)
      (intervalIntegral.integral_congr fun y _ ↦ by dsimp only [F]; ring)
  have hre := congrArg Complex.re (tendsto_nhds_unique hadd_lim
    (bromwich_rect_tendsto_survival P₀ hγ hτ hσ ht))
  rwa [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re, ← bromwichHalfPlaneReal_def] at hre

/-- **Direct Laplace transform check**: for $\gamma \ge 0$, $\tau > 0$, and $\mathrm{Re}(s) > 0$,
$\mathcal{L}[P_0 S](s) = P_0 / (s + K(s))$. -/
theorem laplaceTransform_survivalUnified (P₀ : ℝ) {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 < τ)
    {s : ℂ} (hs : 0 < s.re) :
    LaplaceTransform.laplaceTransform (fun t ↦ P₀ * survivalUnified γ τ t) s =
      meanLaplaceRatio P₀ γ τ s := by
  let F : ℂ → ℂ := fun z ↦ meanLaplaceRatio P₀ γ τ z - (P₀ : ℂ) / (z + 1)
  have hdecay : HasHalfPlaneDecay 0 0 F := hasHalfPlaneDecay_meanLaplaceRatio_sub P₀ hγ hτ
  have hconj : ∀ z : ℂ, (0 : ℝ) < z.re → F (star z) = star (F z) := fun z _ ↦ by
    simp only [F, meanLaplaceRatio_apply, kernelLaplace_apply, Complex.star_def, map_sub,
      map_div₀, map_add, map_mul, Complex.conj_ofReal, map_one]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((P₀ * survivalUnified γ τ t : ℝ) : ℂ))
      (fun t : ℝ ↦ (P₀ : ℂ) * Complex.exp (-(s + 1) * (t : ℂ)) +
        Complex.exp (-s * (t : ℂ)) * bromwichHalfPlane 1 F t) (Set.Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [← bromwichHalfPlaneReal_eq_survival P₀ hγ hτ (by norm_num : (0 : ℝ) < 1)
        (Set.mem_Ioi.mp ht), Complex.ofReal_add,
      ofReal_bromwichHalfPlaneReal_eq (by norm_num : (0 : ℝ) < 1) hconj t, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, mul_add,
      mul_left_comm (Complex.exp (-s * (t : ℂ))) (P₀ : ℂ), ← Complex.exp_add,
      show -s * (t : ℂ) + -(t : ℂ) = -(s + 1) * (t : ℂ) by ring]
  have ha : (-(s + 1)).re < 0 := by simp; linarith
  have hI1 : (∫ t : ℝ in Set.Ioi 0, (P₀ : ℂ) * Complex.exp (-(s + 1) * (t : ℂ))) =
      (P₀ : ℂ) / (s + 1) := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi ha 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [re_pos_ne_zero (by simp; linarith : 0 < (s + 1).re)]
  rw [LaplaceTransform.laplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul _)
      ((integrableOn_cexp_neg_mul_bromwichHalfPlane hdecay (by norm_num) hs).mono_set
        Set.Ioi_subset_Ici_self),
    hI1, integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hdecay (by norm_num) hs]
  dsimp only [F]; ring

/-- **End-to-End Stochastic Survival Law & Short-Time Quadratic Expansion (Eqs. (5)–(12))**:
for a mean-zero noise process $\eta$ with variance $\gamma = \mathrm{Var}(\eta(0))$ and memory
kernel $\kappa(u) = \gamma e^{-|u|/\tau}$ ($\tau > 0$), if $P$ solves the pathwise master equation
with $\mathbb{E}[P(0)] = 1$, then $S(t) = \mathbb{E}[P(t)]$ coincides with `survivalUnified γ τ t`
on $[0, \infty)$, satisfies the quadratic short-time expansion
$S(t) - (1 - \frac{1}{2}\mathrm{Var}(\eta(0)) t^2) = O(|t|^3)$ as $t \to 0^+$, and equals
`survivalOverdamped γ τ t` whenever $4\gamma\tau^2 < 1$. -/
theorem stochastic_master_survival_eq_and_taylor
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P η : Ω → ℝ → ℝ} {κ : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hκ : ∀ u, κ u = ProbabilityTheory.variance (fun ω ↦ η ω 0) μ * expCorrelator τ u)
    (hP0 : ∫ ω, P ω 0 ∂μ = 1)
    (hP_meas : ∀ t ∈ Set.Ici (0 : ℝ), AEStronglyMeasurable (fun ω ↦ P ω t) μ)
    (hP_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun ω ↦ P ω t) μ)
    (hP_deriv : ∀ t ∈ Set.Ici (0 : ℝ), ∀ ω, HasDerivWithinAt (P ω)
      (-(∫ s in (0 : ℝ)..t, κ (t - s) * P ω s) + η ω t) (Set.Ici 0) t)
    (hB_loc : ∀ T ∈ Set.Ici (0 : ℝ), ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ u ∈ Set.Icc 0 T, ∀ ω, |-(∫ s in (0 : ℝ)..u, κ (u - s) * P ω s) + η ω u| ≤ B ω)
    (hη_int : ∀ t ∈ Set.Ici (0 : ℝ), Integrable (fun ω ↦ η ω t) μ)
    (hη_mean : ∀ t ∈ Set.Ici (0 : ℝ), ∫ ω, η ω t ∂μ = 0)
    (hκP_int : ∀ t ∈ Set.Ici (0 : ℝ),
      Integrable (fun p : Ω × ℝ ↦ κ (t - p.2) * P p.1 p.2)
        (μ.prod (volume.restrict (Set.Ioc 0 t)))) :
    let γ : ℝ := ProbabilityTheory.variance (fun ω ↦ η ω 0) μ
    (∀ t ∈ Set.Ici (0 : ℝ), (∫ ω, P ω t ∂μ) = survivalUnified γ τ t) ∧
      Asymptotics.IsBigO (𝓝[Set.Ici 0] 0)
        (fun t : ℝ ↦ (∫ ω, P ω t ∂μ) - (1 - (1 / 2) * γ * t ^ 2))
        (fun t : ℝ ↦ |t| ^ 3) ∧
      (4 * γ * τ ^ 2 < 1 →
        ∀ t ∈ Set.Ici (0 : ℝ), (∫ ω, P ω t ∂μ) = survivalOverdamped γ τ t) := by
  dsimp only
  set γ : ℝ := ProbabilityTheory.variance (fun ω ↦ η ω 0) μ
  have hvolt := master_expectation_isMasterVolterraSol (γ := γ) (τ := τ)
    hκ hP0 hP_meas hP_int hP_deriv hB_loc hη_int hη_mean hκP_int
  have hode := (isMasterVolterraSol_iff_isDampedDecayODEOn hτ).mp hvolt
  exact ⟨eq_survivalUnified_of_isDampedDecayODEOn hτ hode,
    isDampedDecayODEOn_taylor_two hode,
    fun hov ↦ eq_survivalOverdamped_of_isDampedDecayODEOn hτ hov hode⟩

/-- **Pathwise Bromwich Reconstruction Laplace Identity (Eq. (A1))**:
for a pathwise solution $P(t)$ of the master equation with exponential kernel
$\gamma e^{-|t|/\tau}$ and $P(0) = P_0$, if
$F(s) = (P_0 + \mathcal{L}[\eta](s)) / (s + K(s)) - P_0 / (s + 1)$ lies in `HasHalfPlaneDecay 0 0`
and satisfies Hermitian symmetry $F(\bar{z}) = \overline{F(z)}$ on $\mathrm{Re}(z) > 0$, then the
Bromwich reconstruction $P_0 e^{-t} + \mathrm{bromwichHalfPlaneReal}\,\sigma\,F\,t$ ($\sigma > 0$)
has Laplace transform $(P_0 + \mathcal{L}[\eta](z)) / (z + K(z))$ on $\mathrm{Re}(z) > 0$. -/
theorem laplaceTransform_bromwichPathwise_eq {P η : ℝ → ℝ} {γ τ P₀ σ : ℝ}
    (hγ : 0 ≤ γ) (hτ : 0 < τ) (hσ : 0 < σ)
    (hP0 : P 0 = P₀)
    (hP_cont : ContinuousOn P (Set.Ici 0))
    (hP_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt P
      (-(∫ r in (0 : ℝ)..t, γ * expCorrelator τ (t - r) * P r) + η t) t)
    (hP_int : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (P t : ℂ)) (Set.Ioi 0))
    (hη_int : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (η t : ℂ)) (Set.Ioi 0))
    (hP_lim : ∀ z : ℂ, 0 < z.re →
      Tendsto (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (P t : ℂ)) atTop (𝓝 0))
    (hdecay : HasHalfPlaneDecay 0 0 (fun z : ℂ ↦
      ((P₀ : ℂ) + LaplaceTransform.laplaceTransform η z) / (z + kernelLaplace γ τ z) -
        (P₀ : ℂ) / (z + 1)))
    (hconj : ∀ z : ℂ, 0 < z.re →
      ((P₀ : ℂ) + LaplaceTransform.laplaceTransform η (star z)) /
          (star z + kernelLaplace γ τ (star z)) - (P₀ : ℂ) / (star z + 1) =
        star (((P₀ : ℂ) + LaplaceTransform.laplaceTransform η z) /
          (z + kernelLaplace γ τ z) - (P₀ : ℂ) / (z + 1)))
    {z : ℂ} (hz : 0 < z.re) :
    LaplaceTransform.laplaceTransform
      (fun t : ℝ ↦ P₀ * Real.exp (-t) +
        bromwichHalfPlaneReal σ (fun s : ℂ ↦
          ((P₀ : ℂ) + LaplaceTransform.laplaceTransform η s) / (s + kernelLaplace γ τ s) -
            (P₀ : ℂ) / (s + 1)) t) z =
      LaplaceTransform.laplaceTransform P z := by
  let F : ℂ → ℂ := fun s ↦
    ((P₀ : ℂ) + LaplaceTransform.laplaceTransform η s) / (s + kernelLaplace γ τ s) -
      (P₀ : ℂ) / (s + 1)
  have hzτ : -1 / τ < z.re := (div_neg_of_neg_of_pos (by norm_num) hτ).trans hz
  have hP_lap := pathwise_master_laplace_expCorrelator hτ hzτ hP_cont hP_deriv
    (hP_int z hz) (hη_int z hz) (hP_lim z hz) (add_kernelLaplace_ne_zero_of_re_pos hγ hτ hz)
  rw [hP0] at hP_lap
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
        ((P₀ * Real.exp (-t) + bromwichHalfPlaneReal σ F t : ℝ) : ℂ))
      (fun t : ℝ ↦ (P₀ : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) +
        Complex.exp (-z * (t : ℂ)) * bromwichHalfPlane σ F t) (Set.Ioi 0) := fun t _ ↦ by
    dsimp only
    rw [Complex.ofReal_add, ofReal_bromwichHalfPlaneReal_eq hσ hconj t, Complex.ofReal_mul,
      Complex.ofReal_exp, Complex.ofReal_neg, mul_add,
      mul_left_comm (Complex.exp (-z * (t : ℂ))) (P₀ : ℂ), ← Complex.exp_add,
      show -z * (t : ℂ) + -(t : ℂ) = -(z + 1) * (t : ℂ) by ring]
  have ha : (-(z + 1)).re < 0 := by simp; linarith
  have hI1 : (∫ t : ℝ in Set.Ioi 0, (P₀ : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))) =
      (P₀ : ℂ) / (z + 1) := by
    rw [integral_const_mul, integral_exp_mul_complex_Ioi ha 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [re_pos_ne_zero (by simp; linarith : 0 < (z + 1).re)]
  rw [LaplaceTransform.laplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_add ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul _)
      ((integrableOn_cexp_neg_mul_bromwichHalfPlane hdecay hσ hz).mono_set
        Set.Ioi_subset_Ici_self),
    hI1, integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hdecay hσ hz, hP_lap]
  ring

/-- **Joint Non-Vacuity Witness (Appendix A, $A = 0.3$, $\tau = 1$, $\gamma = 91/400$)**:
verifies kernel transform `kernelLaplace`, residue sum matching `survivalOverdamped`, rectangular
Bromwich inversion, and direct Laplace transform check simultaneously. -/
theorem witness_laplace_bromwich_A_three_tenths :
    let γ : ℝ := 91 / 400
    let τ : ℝ := 1
    LaplaceTransform.laplaceTransform (fun t ↦ γ * expCorrelator τ t) (1 : ℂ) =
        ((91 / 800 : ℝ) : ℂ) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun R : ℝ ↦ (2 * (Real.pi : ℂ))⁻¹ *
          ∫ y : ℝ in (-R)..R, Complex.exp (((1 : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
            meanLaplaceRatio 1 γ τ ((1 : ℂ) + (y : ℂ) * Complex.I))
          atTop (𝓝 ((survivalOverdamped γ τ t : ℝ) : ℂ))) ∧
      LaplaceTransform.laplaceTransform (survivalOverdamped γ τ) (1 : ℂ) =
        ((800 / 891 : ℝ) : ℂ) := by
  have hK := laplaceTransform_memoryKernel (91 / 400) one_pos (s := (1 : ℂ)) (by norm_num)
  rw [kernelLaplace_apply] at hK
  simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] at hK
  have hK_val : ((91 : ℂ) / 400 * 1) / (1 * 1 + 1) = ((91 / 800 : ℝ) : ℂ) := by
    push_cast; norm_num
  have hL := laplaceTransform_survivalUnified 1 (γ := 91 / 400) (τ := 1) (by norm_num) one_pos
    (s := (1 : ℂ)) (by simp)
  have hov : 4 * (91 / 400 : ℝ) * 1 ^ 2 < 1 := by norm_num
  have heq : (fun t ↦ (1 : ℝ) * survivalUnified (91 / 400) 1 t) = survivalOverdamped (91 / 400) 1 :=
    funext fun t ↦ by rw [one_mul, survivalUnified_of_overdamped hov]
  rw [heq, meanLaplaceRatio_apply, kernelLaplace_apply] at hL
  simp only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] at hL
  have hL_val : (1 : ℂ) / (1 + ((91 : ℂ) / 400 * 1) / (1 * 1 + 1)) =
      ((800 / 891 : ℝ) : ℂ) := by
    push_cast; norm_num
  refine ⟨hK.trans hK_val, fun t ht ↦ ?_, hL.trans hL_val⟩
  simpa only [one_mul, Complex.ofReal_one] using
    bromwich_rect_tendsto_survivalOverdamped 1 (by norm_num) one_pos hov one_pos ht

end Papers.arxiv_2205_13889
