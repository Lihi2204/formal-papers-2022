module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v3), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09442.UncertaintyAlgebra
public import Papers.arxiv_2212_09442.TimeReparametrization
public import Papers.arxiv_2212_09442.ErmakovNoether

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moment Equations of Motion, Uncertainty Casimir, and Intrinsic Clock Bridge

Formalization of the second half of Section 5 (`QuantumUncertainty-reboot.tex:856-903`) of
Etera R. Livine, *"Quantum Uncertainty as an Intrinsic Clock"* (`arXiv:2212.09442v3`):

## Main declarations

* Quadratic moment equations of motion (`hasDerivAt_moments_of_sol`,
  `hasDerivAt_moments_of_gaussian`, `hasDerivAt_moments_of_gaussian_of_eqOn`), dominated-convergence
  non-vacuity witness (`hasDerivAt_moments_of_sol_gaussian_witness`), and Erratum 5 counterexample
  (`erratum_moment_eom_counterexample`, `L856-865`).
* Casimir Poisson commutativity with the full `sl₂(ℝ)` quadratic algebra
  (`schrodingerPoisson_uncertaintyCasimir_quadObs`), conservation
  (`hasDerivAt_uncertaintyCasimir_zero_of_sol`, `hasDerivAt_uncertaintyCasimir_zero_of_gaussian`,
  `hasDerivAt_uncertaintyCasimir_zero_of_gaussian_of_eqOn`), and Robertson–Schrödinger lower bound
  `ħ² / 4 ≤ uncertaintyCasimir ħ ψ` (`uncertaintyCasimir_ge_hbar_sq_div_four`).
* Exact match with `ODE.ermakovInvariant` (`uncertaintyCasimir_eq_ermakovInvariant_gaussian`) and
  the local-interval end-to-end synthesis `quantum_uncertainty_intrinsic_clock_bridge` with its
  global expanding free-particle witness `quantum_uncertainty_intrinsic_clock_witness`.
-/

public section

namespace Papers.arxiv_2212_09442

open MeasureTheory Filter PaperLib
open scoped SchwartzMap Topology

/-! ### 1. Local Integrability Helpers on `𝓢(ℝ, ℂ)` -/

private lemma su_conj_mul_self' (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma su_mul_int' (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ f x * g x) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ) f g).integrable

private lemma su_conj_int' (f g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) * g x) :=
  su_mul_int' (f.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)) g

private lemma su_xPow_tg' (n : ℕ) :
    Function.HasTemperateGrowth (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) :=
  Complex.hasTemperateGrowth_ofReal.comp (Function.HasTemperateGrowth.id'.pow n)

private noncomputable def suXPowS' (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ)) ψ

private lemma suXPowS'_apply (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    suXPowS' n ψ x = ((x ^ n : ℝ) : ℂ) * ψ x :=
  SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg' n) ψ x

private lemma su_xPow_normSq_int' (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ x ^ n * ‖ψ x‖ ^ 2) := by
  rw [show (fun x : ℝ ↦ x ^ n * ‖ψ x‖ ^ 2) =
      fun x : ℝ ↦ (starRingEnd ℂ (ψ x) * suXPowS' n ψ x).re from
    funext fun x ↦ by rw [suXPowS'_apply, mul_left_comm, su_conj_mul_self', ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_comm]]
  exact (su_conj_int' ψ (suXPowS' n ψ)).re

private lemma su_xPow_im_conj_deriv_int' (n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ x ^ n * (starRingEnd ℂ (f x) * deriv f x).im) := by
  have hi : Integrable (fun x : ℝ ↦ starRingEnd ℂ (f x) *
      suXPowS' n (SchwartzMap.derivCLM ℂ ℂ f) x) :=
    su_conj_int' f (suXPowS' n (SchwartzMap.derivCLM ℂ ℂ f))
  refine hi.im.congr (ae_of_all _ fun x ↦ ?_); dsimp only
  rw [RCLike.im_to_complex, suXPowS'_apply, SchwartzMap.derivCLM_apply ℂ f x, mul_left_comm,
    Complex.im_ofReal_mul]

private lemma su_hbar_x_im_conj_deriv_eq_expD' (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    ħ * ∫ x : ℝ, x * (starRingEnd ℂ (ψ x) * deriv ψ x).im = expD ħ ψ := by
  have hi : Integrable (fun x : ℝ ↦ (x : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) :=
    (su_conj_int' ψ (suXPowS' 1 (SchwartzMap.derivCLM ℂ ℂ ψ))).congr
      (ae_of_all _ fun x ↦ by
        dsimp only; rw [suXPowS'_apply, SchwartzMap.derivCLM_apply ℂ ψ x, pow_one]; ring)
  have h1 : Integrable (fun x : ℝ ↦ (2 : ℂ) * ((x : ℂ) * (starRingEnd ℂ (ψ x) * deriv ψ x)) +
      starRingEnd ℂ (ψ x) * ψ x) :=
    (hi.const_mul (2 : ℂ)).fun_add (su_conj_int' ψ ψ)
  have h2 : Integrable (fun x : ℝ ↦
      (-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x))) :=
    (h1.const_mul (-Complex.I * (ħ : ℂ) / 2)).congr (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hrhs : ((-Complex.I * (ħ : ℂ) / 2) *
      ∫ x : ℝ, starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x)).re =
      ∫ x : ℝ, ((-Complex.I * (ħ : ℂ) / 2) *
        (starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x))).re := by
    rw [← MeasureTheory.integral_const_mul (-Complex.I * (ħ : ℂ) / 2), ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm h2]; rfl
  have hpt (x : ℝ) : ((-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) *
      (2 * (x : ℂ) * deriv ψ x + ψ x))).re =
      ħ * (x * (starRingEnd ℂ (ψ x) * deriv ψ x).im) := by
    have hid : (-Complex.I * (ħ : ℂ) / 2) * (starRingEnd ℂ (ψ x) *
        (2 * (x : ℂ) * deriv ψ x + ψ x)) =
        ((ħ * x : ℝ) : ℂ) * (-Complex.I * (starRingEnd ℂ (ψ x) * deriv ψ x)) +
          Complex.I * ((-ħ / 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_add, su_conj_mul_self']; push_cast; ring
    have hI0 : (Complex.I * ((-ħ / 2 * ‖ψ x‖ ^ 2 : ℝ) : ℂ)).re = 0 := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hid, Complex.add_re, hI0, add_zero, Complex.re_ofReal_mul]
    simp [Complex.mul_re]; ring
  rw [expD_apply, hrhs]; simp_rw [hpt, MeasureTheory.integral_const_mul]

/-! ### 2. Moment Equations of Motion, Erratum 5 (`L856-865`), and Time Differentiation -/

/-- Field Hamiltonian Poisson bracket `{expX2, schrodingerFieldHam ħ m ω_t} = (2 / m) * expD ħ`. -/
theorem schrodingerPoisson_expX2_schrodingerFieldHam {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ expX2 (schrodingerFieldHam ħ m ω_t) ψ = (2 / m) * expD ħ ψ := by
  have hham : (fun η ↦ (1 / (2 * m) : ℝ) * expP2 ħ η + (1 / 2 : ℝ) * m * ω_t ^ 2 * expX2 η) =
      schrodingerFieldHam ħ m ω_t := funext fun η ↦ by rw [schrodingerFieldHam_eq_exp]; ring
  rw [← hham]
  have hx2 := isSchrodingerHamVFAt_expX2 hħ ψ
  have hp2 := isSchrodingerHamVFAt_expP2 hħ ψ
  rw [schrodingerPoisson_add_right hħ hx2 (hp2.const_mul hħ _) (hx2.const_mul hħ _),
    schrodingerPoisson_const_mul_right hħ _ hx2 hp2,
    schrodingerPoisson_const_mul_right hħ _ hx2 hx2,
    schrodingerPoisson_expX2_expP2, schrodingerPoisson_self]
  field_simp [hm]; ring

/-- Field Hamiltonian Poisson bracket `{expP2 ħ, schrodingerFieldHam ħ m ω_t} = -2 m ω_t² expD ħ`.
-/
theorem schrodingerPoisson_expP2_schrodingerFieldHam {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (expP2 ħ) (schrodingerFieldHam ħ m ω_t) ψ =
      -2 * m * ω_t ^ 2 * expD ħ ψ := by
  have hham : (fun η ↦ (1 / (2 * m) : ℝ) * expP2 ħ η + (1 / 2 : ℝ) * m * ω_t ^ 2 * expX2 η) =
      schrodingerFieldHam ħ m ω_t := funext fun η ↦ by rw [schrodingerFieldHam_eq_exp]; ring
  rw [← hham]
  have hx2 := isSchrodingerHamVFAt_expX2 hħ ψ
  have hp2 := isSchrodingerHamVFAt_expP2 hħ ψ
  rw [schrodingerPoisson_add_right hħ hp2 (hp2.const_mul hħ _) (hx2.const_mul hħ _),
    schrodingerPoisson_const_mul_right hħ _ hp2 hp2,
    schrodingerPoisson_const_mul_right hħ _ hp2 hx2,
    schrodingerPoisson_self, ← schrodingerPoisson_neg_symm, schrodingerPoisson_expX2_expP2]
  field_simp [hm]; ring

/-- Field Hamiltonian Poisson bracket `{expD ħ, schrodingerFieldHam ħ m ω_t} =
expP2 ħ / m - m * ω_t^2 * expX2`. -/
theorem schrodingerPoisson_expD_schrodingerFieldHam {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (expD ħ) (schrodingerFieldHam ħ m ω_t) ψ =
      expP2 ħ ψ / m - m * ω_t ^ 2 * expX2 ψ := by
  have hham : (fun η ↦ (1 / (2 * m) : ℝ) * expP2 ħ η + (1 / 2 : ℝ) * m * ω_t ^ 2 * expX2 η) =
      schrodingerFieldHam ħ m ω_t := funext fun η ↦ by rw [schrodingerFieldHam_eq_exp]; ring
  rw [← hham]
  have hx2 := isSchrodingerHamVFAt_expX2 hħ ψ
  have hp2 := isSchrodingerHamVFAt_expP2 hħ ψ
  have hd := isSchrodingerHamVFAt_expD hħ ψ
  rw [schrodingerPoisson_add_right hħ hd (hp2.const_mul hħ _) (hx2.const_mul hħ _),
    schrodingerPoisson_const_mul_right hħ _ hd hp2,
    schrodingerPoisson_const_mul_right hħ _ hd hx2,
    schrodingerPoisson_expD_expP2, schrodingerPoisson_expD_expX2]
  field_simp [hm]; ring

private lemma hasDerivAt_re_conj_prod {u v : ℝ → ℂ} {u' v' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ (starRingEnd ℂ (u s) * v s).re)
      (starRingEnd ℂ u' * v t + starRingEnd ℂ (u t) * v').re t := by
  have hcu : HasDerivAt (fun s ↦ starRingEnd ℂ (u s)) (starRingEnd ℂ u') t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hu
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcu.mul hv)

private lemma abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx]; nlinarith [sq_nonneg (x + 1 / 2)]
  · rw [abs_of_nonneg hx]; nlinarith [sq_nonneg (x - 1 / 2)]

private lemma hasDerivAt_moment_integrals {ħ : ℝ} (hħ : ħ ≠ 0) {ψ ψ_dot : ℝ → 𝓢(ℝ, ℂ)}
    {t : ℝ} {U : Set ℝ} {M : ℝ → ℝ} (hU : U ∈ 𝓝 t)
    (hM_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * (M x) ^ 2))
    (hM_bound : ∀ s ∈ U, ∀ x : ℝ,
      ‖ψ s x‖ ≤ M x ∧ ‖deriv (ψ s) x‖ ≤ M x ∧ ‖ψ_dot s x‖ ≤ M x ∧ ‖deriv (ψ_dot s) x‖ ≤ M x)
    (hderiv : ∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ ψ r x) (ψ_dot s x) s)
    (hderiv_x : ∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ deriv (ψ r) x) (deriv (ψ_dot s) x) s) :
    HasDerivAt (fun s ↦ expX2 (ψ s))
        (schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ expX2 (ψ t)) (ψ_dot t)) t ∧
      HasDerivAt (fun s ↦ expP2 ħ (ψ s))
        (schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ (expP2 ħ) (ψ t)) (ψ_dot t)) t ∧
      HasDerivAt (fun s ↦ expD ħ (ψ s))
        (schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ (expD ħ) (ψ t)) (ψ_dot t)) t := by
  have hM_nonneg : ∀ x : ℝ, 0 ≤ M x :=
    fun x ↦ (norm_nonneg (ψ t x)).trans (hM_bound t (mem_of_mem_nhds hU) x).1
  have hx2_int := isSchrodingerHamVFAt_expX2 hħ (ψ t)
  have hp2_int := isSchrodingerHamVFAt_expP2 hħ (ψ t)
  have hd_int := isSchrodingerHamVFAt_expD hħ (ψ t)
  have h1 : HasDerivAt (fun s ↦ expX2 (ψ s))
      (schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ expX2 (ψ t)) (ψ_dot t)) t := by
    let F : ℝ → ℝ → ℝ := fun s x ↦ x ^ 2 * ‖ψ s x‖ ^ 2
    let F' : ℝ → ℝ → ℝ := fun s x ↦ 2 * x ^ 2 * (starRingEnd ℂ (ψ s x) * ψ_dot s x).re
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := Eventually.of_forall fun s ↦
      ((continuous_pow 2).mul ((ψ s).continuous.norm.pow 2)).aestronglyMeasurable
    have hF_int : Integrable (F t) volume := by
      rw [show F t = fun x : ℝ ↦ x ^ 2 * ‖ψ t x‖ ^ 2 from rfl]; exact su_xPow_normSq_int' 2 (ψ t)
    have hF'_meas : AEStronglyMeasurable (F' t) volume :=
      ((continuous_const.mul (continuous_pow 2)).mul (Complex.continuous_re.comp
        ((Complex.continuous_conj.comp (ψ t).continuous).mul
          (ψ_dot t).continuous))).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂volume, ∀ s ∈ U, ‖F' s x‖ ≤ 2 * ((1 + x ^ 2) * (M x) ^ 2) :=
      ae_of_all _ fun x s hs ↦ by
        obtain ⟨hb1, _, hb3, _⟩ := hM_bound s hs x
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg x)]
        have hre : |(starRingEnd ℂ (ψ s x) * ψ_dot s x).re| ≤ M x * M x :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul hb1 hb3 (norm_nonneg _) (hM_nonneg x))
        calc 2 * x ^ 2 * |(starRingEnd ℂ (ψ s x) * ψ_dot s x).re|
            ≤ 2 * x ^ 2 * (M x * M x) := mul_le_mul_of_nonneg_left hre (by positivity)
          _ ≤ 2 * ((1 + x ^ 2) * (M x) ^ 2) := by
            rw [sq (M x)]; nlinarith [sq_nonneg (M x)]
    have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun r ↦ F r x) (F' s x) s :=
      ae_of_all _ fun x s hs ↦ by
        have hre := hasDerivAt_re_conj_prod (hderiv s hs x) (hderiv s hs x)
        have heq : (fun r ↦ F r x) = fun r ↦ x ^ 2 * (starRingEnd ℂ (ψ r x) * ψ r x).re :=
          funext fun r ↦ by dsimp only [F]; rw [su_conj_mul_self', Complex.ofReal_re]
        rw [heq]
        refine (hre.const_mul (x ^ 2)).congr_deriv ?_
        have hsym : starRingEnd ℂ (ψ_dot s x) * ψ s x + starRingEnd ℂ (ψ s x) * ψ_dot s x =
            starRingEnd ℂ (starRingEnd ℂ (ψ s x) * ψ_dot s x) +
              starRingEnd ℂ (ψ s x) * ψ_dot s x := by
          rw [map_mul, Complex.conj_conj, mul_comm (ψ s x)]
        dsimp only [F']; rw [hsym, Complex.add_re, Complex.conj_re]; ring
    obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int
      hF'_meas hbound (hM_int.const_mul 2) hdiff
    have hval : ∫ x : ℝ, F' t x =
        schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ expX2 (ψ t)) (ψ_dot t) := by
      rw [schrodingerHamVF_eq hħ hx2_int, schrodingerSymplecticForm_eq_re]
      simp_rw [F', mul_assoc]; rw [MeasureTheory.integral_const_mul (2 : ℝ)]
      congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
      rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (su_xPow_tg' 2), smul_eq_mul,
        smul_eq_mul]
      have hid : Complex.I * ((ħ : ℂ) * (starRingEnd ℂ (ψ_dot t x) *
          (-(Complex.I / (ħ : ℂ)) * (((x ^ 2 : ℝ) : ℂ) * ψ t x)))) =
          ((x ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ (ψ t x) * ψ_dot t x) := by
        calc Complex.I * ((ħ : ℂ) * (starRingEnd ℂ (ψ_dot t x) *
              (-(Complex.I / (ħ : ℂ)) * (((x ^ 2 : ℝ) : ℂ) * ψ t x))))
            = -(Complex.I * Complex.I) * ((ħ : ℂ) / (ħ : ℂ)) * ((x ^ 2 : ℝ) : ℂ) *
                (starRingEnd ℂ (ψ_dot t x) * ψ t x) := by ring
          _ = _ := by
            rw [Complex.I_mul_I, div_self (Complex.ofReal_ne_zero.mpr hħ), map_mul,
              Complex.conj_conj]; ring
      rw [hid, Complex.re_ofReal_mul, Complex.conj_re]
    have hfun : (fun s ↦ ∫ x : ℝ, F s x) = fun s ↦ expX2 (ψ s) :=
      funext fun s ↦ by dsimp only [F]; rw [expX2_apply]
    rw [hfun] at hder; rwa [hval] at hder
  have h2 : HasDerivAt (fun s ↦ expP2 ħ (ψ s))
      (schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ (expP2 ħ) (ψ t)) (ψ_dot t)) t := by
    let F : ℝ → ℝ → ℝ := fun s x ↦ ħ ^ 2 * ‖deriv (ψ s) x‖ ^ 2
    let F' : ℝ → ℝ → ℝ :=
      fun s x ↦ 2 * ħ ^ 2 * (starRingEnd ℂ (deriv (ψ s) x) * deriv (ψ_dot s) x).re
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := Eventually.of_forall fun s ↦
      (continuous_const.mul ((SchwartzMap.derivCLM ℂ ℂ (ψ s)).continuous.norm.pow 2 |>.congr
        fun x ↦ by simp [SchwartzMap.derivCLM_apply])).aestronglyMeasurable
    have hF_int : Integrable (F t) volume := by
      have hi := (su_xPow_normSq_int' 0 (SchwartzMap.derivCLM ℂ ℂ (ψ t))).const_mul (ħ ^ 2)
      exact hi.congr (ae_of_all _ fun x ↦ by
        dsimp only [F]; rw [pow_zero, one_mul, SchwartzMap.derivCLM_apply ℂ (ψ t) x])
    have hF'_meas : AEStronglyMeasurable (F' t) volume :=
      (continuous_const.mul (Complex.continuous_re.comp ((Complex.continuous_conj.comp
        ((SchwartzMap.derivCLM ℂ ℂ (ψ t)).continuous.congr fun x ↦ by
          simp [SchwartzMap.derivCLM_apply])).mul
        ((SchwartzMap.derivCLM ℂ ℂ (ψ_dot t)).continuous.congr fun x ↦ by
          simp [SchwartzMap.derivCLM_apply])))).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂volume, ∀ s ∈ U, ‖F' s x‖ ≤ 2 * ħ ^ 2 * ((1 + x ^ 2) * (M x) ^ 2) :=
      ae_of_all _ fun x s hs ↦ by
        obtain ⟨_, hb2, _, hb4⟩ := hM_bound s hs x
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ħ ^ 2)]
        have hre : |(starRingEnd ℂ (deriv (ψ s) x) * deriv (ψ_dot s) x).re| ≤ M x * M x :=
          (Complex.abs_re_le_norm _).trans (by
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul hb2 hb4 (norm_nonneg _) (hM_nonneg x))
        calc 2 * ħ ^ 2 * |(starRingEnd ℂ (deriv (ψ s) x) * deriv (ψ_dot s) x).re|
            ≤ 2 * ħ ^ 2 * (M x * M x) := mul_le_mul_of_nonneg_left hre (by positivity)
          _ ≤ 2 * ħ ^ 2 * ((1 + x ^ 2) * (M x) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (by nlinarith [sq_nonneg (M x), sq_nonneg x] :
                  M x * M x ≤ (1 + x ^ 2) * (M x) ^ 2) (by positivity)
    have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun r ↦ F r x) (F' s x) s :=
      ae_of_all _ fun x s hs ↦ by
        have hre := hasDerivAt_re_conj_prod (hderiv_x s hs x) (hderiv_x s hs x)
        have heq : (fun r ↦ F r x) =
            fun r ↦ ħ ^ 2 * (starRingEnd ℂ (deriv (ψ r) x) * deriv (ψ r) x).re :=
          funext fun r ↦ by dsimp only [F]; rw [su_conj_mul_self', Complex.ofReal_re]
        rw [heq]; refine (hre.const_mul (ħ ^ 2)).congr_deriv ?_
        have hsym : starRingEnd ℂ (deriv (ψ_dot s) x) * deriv (ψ s) x +
            starRingEnd ℂ (deriv (ψ s) x) * deriv (ψ_dot s) x =
            starRingEnd ℂ (starRingEnd ℂ (deriv (ψ s) x) * deriv (ψ_dot s) x) +
              starRingEnd ℂ (deriv (ψ s) x) * deriv (ψ_dot s) x := by
          rw [map_mul, Complex.conj_conj, mul_comm (deriv (ψ s) x)]
        dsimp only [F']; rw [hsym, Complex.add_re, Complex.conj_re]; ring
    obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int
      hF'_meas hbound (hM_int.const_mul (2 * ħ ^ 2)) hdiff
    have hval : ∫ x : ℝ, F' t x =
        schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ (expP2 ħ) (ψ t)) (ψ_dot t) := by
      rw [schrodingerHamVF_eq hħ hp2_int, schrodingerSymplecticForm_eq_re]
      let dψ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ (ψ t)
      let dψ_dot : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ (ψ_dot t)
      have hibp : ∫ x : ℝ, starRingEnd ℂ (dψ_dot x) * dψ x =
          -∫ x : ℝ, starRingEnd ℂ (ψ_dot t x) * deriv (deriv (ψ t)) x := by
        let fbar : 𝓢(ℝ, ℂ) := (ψ_dot t).postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        have hfbar (x : ℝ) : fbar x = starRingEnd ℂ (ψ_dot t x) := by
          simp [fbar, SchwartzMap.postcompCLM_apply]
        have hdfbar (x : ℝ) : deriv fbar x = starRingEnd ℂ (dψ_dot x) := by
          rw [show (⇑fbar) = ⇑Complex.conjCLE ∘ ⇑(ψ_dot t) from funext hfbar,
            (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x ((ψ_dot t).hasDerivAt x)).deriv]
          change starRingEnd ℂ (deriv (ψ_dot t) x) = starRingEnd ℂ (dψ_dot x)
          rw [SchwartzMap.derivCLM_apply ℂ (ψ_dot t) x]
        have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul fbar dψ
        simp_rw [hfbar, hdfbar, show deriv dψ = deriv (deriv (ψ t)) from by
          rw [show ⇑dψ = deriv (ψ t) from funext (SchwartzMap.derivCLM_apply ℂ (ψ t))]] at h
        rw [h, neg_neg]
      have hi1 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (dψ_dot x) * dψ x) := su_conj_int' dψ_dot dψ
      have hi2 : Integrable (fun x : ℝ ↦ starRingEnd ℂ (ψ_dot t x) * deriv (deriv (ψ t)) x) :=
        (su_conj_int' (ψ_dot t) (SchwartzMap.derivCLM ℂ ℂ dψ)).congr (ae_of_all _ fun x ↦ by
          dsimp only [dψ]; rw [SchwartzMap.derivCLM_apply ℂ _ x,
            show ⇑(SchwartzMap.derivCLM ℂ ℂ (ψ t)) = deriv (ψ t) from
              funext (SchwartzMap.derivCLM_apply ℂ (ψ t))])
      have hre := congrArg Complex.re (congrArg ((ħ : ℂ) ^ 2 * ·) hibp)
      rw [← MeasureTheory.integral_const_mul ((ħ : ℂ) ^ 2), ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (hi1.const_mul ((ħ : ℂ) ^ 2)),
        mul_neg, Complex.neg_re, ← MeasureTheory.integral_const_mul ((ħ : ℂ) ^ 2),
        ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (hi2.const_mul ((ħ : ℂ) ^ 2))] at hre
      have hL : ∫ x : ℝ, F' t x =
          2 * ∫ x : ℝ, ((ħ : ℂ) ^ 2 * (starRingEnd ℂ (dψ_dot x) * dψ x)).re := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [F', dψ, dψ_dot]
        rw [SchwartzMap.derivCLM_apply ℂ (ψ t) x, SchwartzMap.derivCLM_apply ℂ (ψ_dot t) x,
          show ((ħ : ℂ) ^ 2 * (starRingEnd ℂ (deriv (ψ_dot t) x) * deriv (ψ t) x)) =
            ((ħ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (starRingEnd ℂ (deriv (ψ t) x) *
              deriv (ψ_dot t) x) by rw [map_mul, Complex.conj_conj]; push_cast; ring,
          Complex.re_ofReal_mul, Complex.conj_re]; ring
      have hR : 2 * ∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ_dot t x) *
            ((Complex.I * (ħ : ℂ)) • SchwartzMap.derivCLM ℂ ℂ dψ) x).re =
          2 * (-∫ x : ℝ, ((ħ : ℂ) ^ 2 *
            (starRingEnd ℂ (ψ_dot t x) * deriv (deriv (ψ t)) x)).re) := by
        rw [← integral_neg]; congr 1
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        rw [smul_apply, smul_eq_mul, SchwartzMap.derivCLM_apply ℂ _ x,
          show ⇑dψ = deriv (ψ t) from funext (SchwartzMap.derivCLM_apply ℂ (ψ t)),
          ← Complex.neg_re]
        congr 1; calc Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ_dot t x) *
              (Complex.I * (ħ : ℂ) * deriv (deriv (ψ t)) x)
            = (Complex.I * Complex.I) * (ħ : ℂ) ^ 2 *
                (starRingEnd ℂ (ψ_dot t x) * deriv (deriv (ψ t)) x) := by ring
          _ = _ := by rw [Complex.I_mul_I]; ring
      rw [hL, hR]; congr 1
    have hfun : (fun s ↦ ∫ x : ℝ, F s x) = fun s ↦ expP2 ħ (ψ s) :=
      funext fun s ↦ by dsimp only [F]; rw [MeasureTheory.integral_const_mul, expP2_apply]
    rw [hfun] at hder; rwa [hval] at hder
  have h3 : HasDerivAt (fun s ↦ expD ħ (ψ s))
      (schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ (expD ħ) (ψ t)) (ψ_dot t)) t := by
    let F : ℝ → ℝ → ℝ :=
      fun s x ↦ ħ * (x * (starRingEnd ℂ (ψ s x) * deriv (ψ s) x).im)
    let F' : ℝ → ℝ → ℝ := fun s x ↦ ħ * (x * (starRingEnd ℂ (ψ_dot s x) * deriv (ψ s) x +
      starRingEnd ℂ (ψ s x) * deriv (ψ_dot s) x).im)
    have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := Eventually.of_forall fun s ↦
      (continuous_const.mul (continuous_id.mul (Complex.continuous_im.comp
        ((Complex.continuous_conj.comp (ψ s).continuous).mul
          ((SchwartzMap.derivCLM ℂ ℂ (ψ s)).continuous.congr fun x ↦ by
            simp [SchwartzMap.derivCLM_apply]))))).aestronglyMeasurable
    have hF_int : Integrable (F t) volume := (su_xPow_im_conj_deriv_int' 1 (ψ t)).const_mul ħ
      |>.congr (ae_of_all _ fun x ↦ by dsimp only [F]; rw [pow_one])
    have hF'_meas : AEStronglyMeasurable (F' t) volume :=
      (continuous_const.mul (continuous_id.mul (Complex.continuous_im.comp
        (((Complex.continuous_conj.comp (ψ_dot t).continuous).mul
          ((SchwartzMap.derivCLM ℂ ℂ (ψ t)).continuous.congr fun x ↦ by
            simp [SchwartzMap.derivCLM_apply])).add ((Complex.continuous_conj.comp
          (ψ t).continuous).mul ((SchwartzMap.derivCLM ℂ ℂ (ψ_dot t)).continuous.congr fun x ↦ by
            simp [SchwartzMap.derivCLM_apply])))))).aestronglyMeasurable
    have hbound : ∀ᵐ x ∂volume, ∀ s ∈ U,
        ‖F' s x‖ ≤ 2 * |ħ| * ((1 + x ^ 2) * (M x) ^ 2) :=
      ae_of_all _ fun x s hs ↦ by
        obtain ⟨hb1, hb2, hb3, hb4⟩ := hM_bound s hs x
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have him : |(starRingEnd ℂ (ψ_dot s x) * deriv (ψ s) x +
            starRingEnd ℂ (ψ s x) * deriv (ψ_dot s) x).im| ≤ 2 * (M x) ^ 2 :=
          (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans (by
            rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj, sq (M x), two_mul]
            exact add_le_add (mul_le_mul hb3 hb2 (norm_nonneg _) (hM_nonneg x))
              (mul_le_mul hb1 hb4 (norm_nonneg _) (hM_nonneg x))))
        calc |ħ| * (|x| * |(starRingEnd ℂ (ψ_dot s x) * deriv (ψ s) x +
              starRingEnd ℂ (ψ s x) * deriv (ψ_dot s) x).im|)
            ≤ |ħ| * ((1 + x ^ 2) * (2 * (M x) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (abs_le_one_add_sq x) him (abs_nonneg _)
                (by positivity)) (abs_nonneg ħ)
          _ = 2 * |ħ| * ((1 + x ^ 2) * (M x) ^ 2) := by ring
    have hdiff : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun r ↦ F r x) (F' s x) s :=
      ae_of_all _ fun x s hs ↦ by
        have hcu : HasDerivAt (fun r ↦ starRingEnd ℂ (ψ r x)) (starRingEnd ℂ (ψ_dot s x)) s :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hderiv s hs x)
        have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hcu.mul (hderiv_x s hs x))
        exact ((him.const_mul x).const_mul ħ).congr_deriv (by dsimp only [F']; simp)
    obtain ⟨_, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hF_meas hF_int
      hF'_meas hbound (hM_int.const_mul (2 * |ħ|)) hdiff
    have hval : ∫ x : ℝ, F' t x =
        schrodingerSymplecticForm ħ hħ (schrodingerHamVF ħ hħ (expD ħ) (ψ t)) (ψ_dot t) := by
      rw [schrodingerHamVF_eq hħ hd_int, schrodingerSymplecticForm_apply]
      let f : 𝓢(ℝ, ℂ) := (suXPowS' 1 (ψ_dot t)).postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      let g : 𝓢(ℝ, ℂ) := ψ t
      have hf (x : ℝ) : f x = (x : ℂ) * starRingEnd ℂ (ψ_dot t x) := by
        simp [f, SchwartzMap.postcompCLM_apply, suXPowS'_apply]
      have hdf (x : ℝ) : deriv f x =
          starRingEnd ℂ (ψ_dot t x) + (x : ℂ) * starRingEnd ℂ (deriv (ψ_dot t) x) := by
        have hc : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (ψ_dot t y))
            (starRingEnd ℂ (deriv (ψ_dot t) x)) x :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x ((ψ_dot t).hasDerivAt x)
        have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * starRingEnd ℂ (ψ_dot t y))
            (1 * starRingEnd ℂ (ψ_dot t x) + (x : ℂ) * starRingEnd ℂ (deriv (ψ_dot t) x)) x :=
          ((hasDerivAt_id' x).ofReal_comp).mul hc
        rw [show (⇑f) = fun y : ℝ ↦ (y : ℂ) * starRingEnd ℂ (ψ_dot t y) from funext hf,
          hd.deriv, one_mul]
      have hibp := congrArg Complex.im (SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul f g)
      have hi1 : Integrable (fun x : ℝ ↦ f x * deriv g x) :=
        (su_mul_int' f (SchwartzMap.derivCLM ℂ ℂ g)).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply])
      have hi2 : Integrable (fun x : ℝ ↦ deriv f x * g x) :=
        (su_mul_int' (SchwartzMap.derivCLM ℂ ℂ f) g).congr
          (ae_of_all _ fun x ↦ by dsimp only; rw [SchwartzMap.derivCLM_apply])
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi1, Complex.neg_im,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi2] at hibp
      have h1_int : Integrable (fun x : ℝ ↦ x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im) :=
        (su_conj_int' (ψ_dot t) (suXPowS' 1 (SchwartzMap.derivCLM ℂ ℂ (ψ t)))).im.congr
          (ae_of_all _ fun x ↦ by
            dsimp only; rw [RCLike.im_to_complex, suXPowS'_apply, pow_one,
              SchwartzMap.derivCLM_apply ℂ (ψ t) x, mul_left_comm, Complex.im_ofReal_mul])
      have h2_int : Integrable (fun x : ℝ ↦ x * (starRingEnd ℂ (ψ t x) * deriv (ψ_dot t) x).im) :=
        (su_conj_int' (ψ t) (suXPowS' 1 (SchwartzMap.derivCLM ℂ ℂ (ψ_dot t)))).im.congr
          (ae_of_all _ fun x ↦ by
            dsimp only; rw [RCLike.im_to_complex, suXPowS'_apply, pow_one,
              SchwartzMap.derivCLM_apply ℂ (ψ_dot t) x, mul_left_comm, Complex.im_ofReal_mul])
      have hi_sym : Integrable (fun x : ℝ ↦ (starRingEnd ℂ (ψ_dot t x) * ψ t x).im) :=
        (su_conj_int' (ψ_dot t) (ψ t)).im
      have hibp_im : ∫ x : ℝ, x * (starRingEnd ℂ (ψ t x) * deriv (ψ_dot t) x).im =
          (∫ x : ℝ, (starRingEnd ℂ (ψ_dot t x) * ψ t x).im) +
            ∫ x : ℝ, x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im := by
        have hl (x : ℝ) : (f x * deriv g x).im =
            x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im := by
          rw [hf, mul_assoc, Complex.im_ofReal_mul]
        have hr (x : ℝ) : (deriv f x * g x).im = (starRingEnd ℂ (ψ_dot t x) * ψ t x).im -
            x * (starRingEnd ℂ (ψ t x) * deriv (ψ_dot t) x).im := by
          rw [hdf, add_mul, Complex.add_im, mul_assoc, Complex.im_ofReal_mul]
          have hc : (starRingEnd ℂ (deriv (ψ_dot t) x) * g x).im =
              -(starRingEnd ℂ (ψ t x) * deriv (ψ_dot t) x).im := by
            rw [← Complex.conj_im (starRingEnd ℂ (ψ t x) * deriv (ψ_dot t) x),
              map_mul, Complex.conj_conj, mul_comm (ψ t x)]
          rw [hc]; ring
        simp_rw [Complex.imCLM_apply, hl, hr] at hibp
        rw [integral_sub hi_sym h2_int] at hibp; linarith
      have hL : ∫ x : ℝ, F' t x =
          ħ * ((∫ x : ℝ, (starRingEnd ℂ (ψ_dot t x) * ψ t x).im) +
            2 * ∫ x : ℝ, x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im) := by
        have hspl (x : ℝ) : F' t x = ħ * (x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im +
            x * (starRingEnd ℂ (ψ t x) * deriv (ψ_dot t) x).im) := by
          dsimp only [F']; rw [Complex.add_im, mul_add]
        simp_rw [hspl, MeasureTheory.integral_const_mul, integral_add h1_int h2_int, hibp_im]; ring
      have hR : 2 * ħ * ∫ x : ℝ, (starRingEnd ℂ ((-(SchwartzMap.smulLeftCLM ℂ
          (fun x : ℝ ↦ (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ (ψ t)) + (1 / 2 : ℝ) • ψ t)) x) *
          ψ_dot t x).im =
          ħ * ((∫ x : ℝ, (starRingEnd ℂ (ψ_dot t x) * ψ t x).im) +
            2 * ∫ x : ℝ, x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im) := by
        have hptR (x : ℝ) : (starRingEnd ℂ ((-(SchwartzMap.smulLeftCLM ℂ
            (fun x : ℝ ↦ (x : ℂ)) (SchwartzMap.derivCLM ℂ ℂ (ψ t)) + (1 / 2 : ℝ) • ψ t)) x) *
            ψ_dot t x).im =
            x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im +
              (1 / 2 : ℝ) * (starRingEnd ℂ (ψ_dot t x) * ψ t x).im := by
          change (starRingEnd ℂ (-(SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))
            (SchwartzMap.derivCLM ℂ ℂ (ψ t)) x + ((1 / 2 : ℝ) : ℂ) * ψ t x)) * ψ_dot t x).im = _
          rw [SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal,
            SchwartzMap.derivCLM_apply ℂ (ψ t) x, smul_eq_mul, map_neg, map_add]
          simp_rw [map_mul, Complex.conj_ofReal]
          rw [neg_add, add_mul, Complex.add_im]
          have hc1 : (-((x : ℂ) * starRingEnd ℂ (deriv (ψ t) x)) * ψ_dot t x).im =
              x * (starRingEnd ℂ (ψ_dot t x) * deriv (ψ t) x).im := by
            rw [neg_mul, Complex.neg_im, ← Complex.conj_im, map_mul, map_mul,
              Complex.conj_ofReal, Complex.conj_conj, mul_assoc, Complex.im_ofReal_mul,
              mul_comm (deriv (ψ t) x)]
          have hc2 : (-(((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ t x)) * ψ_dot t x).im =
              (1 / 2 : ℝ) * (starRingEnd ℂ (ψ_dot t x) * ψ t x).im := by
            rw [neg_mul, Complex.neg_im, ← Complex.conj_im, map_mul, map_mul,
              Complex.conj_ofReal, Complex.conj_conj, mul_assoc, Complex.im_ofReal_mul,
              mul_comm (ψ t x)]
          rw [hc1, hc2]
        simp_rw [hptR, integral_add h1_int (hi_sym.const_mul (1 / 2 : ℝ)),
          MeasureTheory.integral_const_mul]; ring
      rw [hL, hR]
    have hfun : (fun s ↦ ∫ x : ℝ, F s x) = fun s ↦ expD ħ (ψ s) := funext fun s ↦ by
      dsimp only [F]; rw [MeasureTheory.integral_const_mul, su_hbar_x_im_conj_deriv_eq_expD']
    rw [hfun] at hder; rwa [hval] at hder
  exact ⟨h1, h2, h3⟩

/-- Closed quadratic moment equations of motion for any regular `𝓢(ℝ, ℂ)` solution of the 1D
harmonic Schrödinger PDE at `t ∈ I`:
`d/dt ⟨x̂²⟩ = (2 / m) ⟨D̂⟩`, `d/dt ⟨p̂²⟩ = -2 m ω(t)² ⟨D̂⟩`,
and `d/dt ⟨D̂⟩ = ⟨p̂²⟩ / m - m ω(t)² ⟨x̂²⟩`. -/
theorem hasDerivAt_moments_of_sol {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) {ω : ℝ → ℝ}
    {ψ ψ_dot : ℝ → 𝓢(ℝ, ℂ)} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {U : Set ℝ} {M : ℝ → ℝ} (hU : U ∈ 𝓝 t)
    (hM_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * (M x) ^ 2))
    (hM_bound : ∀ s ∈ U, ∀ x : ℝ,
      ‖ψ s x‖ ≤ M x ∧ ‖deriv (ψ s) x‖ ≤ M x ∧ ‖ψ_dot s x‖ ≤ M x ∧ ‖deriv (ψ_dot s) x‖ ≤ M x)
    (hderiv : ∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ ψ r x) (ψ_dot s x) s)
    (hderiv_x : ∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ deriv (ψ r) x) (deriv (ψ_dot s) x) s)
    (hsol : IsSchrodingerSolOn ħ m ω (fun s x ↦ ψ s x) I) :
    HasDerivAt (fun s ↦ expX2 (ψ s)) ((2 / m) * expD ħ (ψ t)) t ∧
      HasDerivAt (fun s ↦ expP2 ħ (ψ s)) (-2 * m * ω t ^ 2 * expD ħ (ψ t)) t ∧
      HasDerivAt (fun s ↦ expD ħ (ψ s)) (expP2 ħ (ψ t) / m - m * ω t ^ 2 * expX2 (ψ t)) t := by
  have hvf_eq : ψ_dot t = schrodingerHamVF ħ hħ (schrodingerFieldHam ħ m (ω t)) (ψ t) := by
    have hiff := (isSchrodingerSolOn_iff_hamVF hħ hm ω ψ ψ_dot {t}
      (fun s hs x ↦ by
        rcases Set.mem_singleton_iff.mp hs with rfl
        exact hderiv s (mem_of_mem_nhds hU) x)).mp
      (isSchrodingerSolOn_iff.mpr fun s hs x ↦ by
        rcases Set.mem_singleton_iff.mp hs with rfl; exact isSchrodingerSolOn_iff.mp hsol s ht x)
    exact hiff t rfl
  obtain ⟨h1, h2, h3⟩ :=
    hasDerivAt_moment_integrals hħ hU hM_int hM_bound hderiv hderiv_x
  rw [hvf_eq, ← schrodingerPoisson_def, schrodingerPoisson_expX2_schrodingerFieldHam hħ hm] at h1
  rw [hvf_eq, ← schrodingerPoisson_def, schrodingerPoisson_expP2_schrodingerFieldHam hħ hm] at h2
  rw [hvf_eq, ← schrodingerPoisson_def, schrodingerPoisson_expD_schrodingerFieldHam hħ hm] at h3
  exact ⟨h1, h2, h3⟩

/-- Closed quadratic moment equations of motion along any Gaussian solution of the 1D harmonic
Schrödinger PDE on open `I`. -/
theorem hasDerivAt_moments_of_gaussian {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hα : ∀ t : ℝ, 0 < α t)
    (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hp : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t) (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hsol : IsSchrodingerSolOn ħ m ω (fun t x ↦ gaussianWavepacket ħ (gaussianNormFactor (α t))
      (γ t) (q t) (p t) (α t) (β t) (hα t) x) I)
    {t : ℝ} (ht : t ∈ I) :
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s) (hα s)
    HasDerivAt (fun s ↦ expX2 (ψ s)) ((2 / m) * expD ħ (ψ t)) t ∧
      HasDerivAt (fun s ↦ expP2 ħ (ψ s)) (-2 * m * ω t ^ 2 * expD ħ (ψ t)) t ∧
      HasDerivAt (fun s ↦ expD ħ (ψ s)) (expP2 ħ (ψ t) / m - m * ω t ^ 2 * expX2 (ψ t)) t := by
  intro ψ
  obtain ⟨hq', hp', hα', hβ', _⟩ :=
    ((isSchrodingerSolOn_gaussianWavepacket_iff hħ hm hq hp hαd hβ hγ hα).mp hsol) t ht
  have heqX2 : (fun s ↦ expX2 (ψ s)) = fun s ↦ q s ^ 2 + α s ^ 2 :=
    funext fun s ↦ expX2_gaussianWavepacket ħ (γ s) (q s) (p s) (α s) (β s) (hα s)
  have heqP2 : (fun s ↦ expP2 ħ (ψ s)) = fun s ↦ p s ^ 2 + β s ^ 2 + ħ ^ 2 / (4 * α s ^ 2) :=
    funext fun s ↦ expP2_gaussianWavepacket hħ.ne' (γ s) (q s) (p s) (hα s) (β s)
  have heqD : (fun s ↦ expD ħ (ψ s)) = fun s ↦ p s * q s + α s * β s :=
    funext fun s ↦ expD_gaussianWavepacket hħ.ne' (γ s) (q s) (p s) (hα s) (β s)
  rw [heqX2, heqP2, heqD, expX2_gaussianWavepacket, expP2_gaussianWavepacket hħ.ne',
    expD_gaussianWavepacket hħ.ne']
  refine ⟨?_, ?_, ?_⟩
  · refine (((hq t ht).hasDerivAt.fun_pow 2).fun_add
      ((hαd t ht).hasDerivAt.fun_pow 2)).congr_deriv ?_
    rw [hq', hα']; simp only [Nat.cast_ofNat]; field_simp [hm.ne']; ring
  · have h4α : HasDerivAt (fun s ↦ (4 * α s ^ 2)⁻¹)
        (-(8 * α t * deriv α t) / (4 * α t ^ 2) ^ 2) t := by
      have h4 : HasDerivAt (fun s ↦ 4 * α s ^ 2) (8 * α t * deriv α t) t :=
        ((hαd t ht).hasDerivAt.fun_pow 2 |>.const_mul 4).congr_deriv
          (by simp [Nat.cast_ofNat]; ring)
      exact (h4.inv (by have := hα t; positivity)).congr_deriv (by ring)
    have hP2 := ((hp t ht).hasDerivAt.fun_pow 2 |>.fun_add ((hβ t ht).hasDerivAt.fun_pow 2))
      |>.fun_add (h4α.const_mul (ħ ^ 2))
    rw [show (fun s ↦ p s ^ 2 + β s ^ 2 + ħ ^ 2 / (4 * α s ^ 2)) =
        fun s ↦ p s ^ 2 + β s ^ 2 + ħ ^ 2 * (4 * α s ^ 2)⁻¹ from
      funext fun s ↦ by rw [div_eq_mul_inv]]
    refine hP2.congr_deriv ?_
    rw [hp', hα', hβ']; simp only [Nat.cast_ofNat]; field_simp [hm.ne', (hα t).ne']; ring
  · refine (((hp t ht).hasDerivAt.mul (hq t ht).hasDerivAt).fun_add
      ((hαd t ht).hasDerivAt.mul (hβ t ht).hasDerivAt)).congr_deriv ?_
    rw [hq', hp', hα', hβ']; field_simp [hm.ne', (hα t).ne']; ring

/-- Local-interval version of `hasDerivAt_moments_of_gaussian` on an open set `I`, requiring
`0 < α t` only on `I`. -/
theorem hasDerivAt_moments_of_gaussian_of_eqOn {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hα : ∀ t ∈ I, 0 < α t)
    (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hp : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t) (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) {ψ : ℝ → 𝓢(ℝ, ℂ)}
    (hψ : ∀ t (ht : t ∈ I), ψ t =
      gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t) (α t) (β t)
        (hα t ht))
    (hsol : IsSchrodingerSolOn ħ m ω (fun t x ↦ ψ t x) I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ expX2 (ψ s)) ((2 / m) * expD ħ (ψ t)) t ∧
      HasDerivAt (fun s ↦ expP2 ħ (ψ s)) (-2 * m * ω t ^ 2 * expD ħ (ψ t)) t ∧
      HasDerivAt (fun s ↦ expD ħ (ψ s)) (expP2 ħ (ψ t) / m - m * ω t ^ 2 * expX2 (ψ t)) t := by
  obtain ⟨hq', hp', hα', hβ', _⟩ :=
    ((isSchrodingerSolOn_gaussianWavepacket_iff_of_eqOn hħ hm hI hq hp hαd hβ hγ hα
      (fun s hs x ↦ by rw [hψ s hs])).mp hsol) t ht
  have hevX2 : (fun s ↦ expX2 (ψ s)) =ᶠ[𝓝 t] fun s ↦ q s ^ 2 + α s ^ 2 :=
    Eventually.mono (hI.mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [hψ s hs, expX2_gaussianWavepacket]
  have hevP2 : (fun s ↦ expP2 ħ (ψ s)) =ᶠ[𝓝 t]
      fun s ↦ p s ^ 2 + β s ^ 2 + ħ ^ 2 * (4 * α s ^ 2)⁻¹ :=
    Eventually.mono (hI.mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [hψ s hs, expP2_gaussianWavepacket hħ.ne', div_eq_mul_inv]
  have hevD : (fun s ↦ expD ħ (ψ s)) =ᶠ[𝓝 t] fun s ↦ p s * q s + α s * β s :=
    Eventually.mono (hI.mem_nhds ht) fun s hs ↦ by
      dsimp only; rw [hψ s hs, expD_gaussianWavepacket hħ.ne']
  rw [hψ t ht, expX2_gaussianWavepacket, expP2_gaussianWavepacket hħ.ne',
    expD_gaussianWavepacket hħ.ne']
  refine ⟨?_, ?_, ?_⟩
  · refine ((((hq t ht).hasDerivAt.fun_pow 2).fun_add
      ((hαd t ht).hasDerivAt.fun_pow 2)).congr_of_eventuallyEq hevX2).congr_deriv ?_
    rw [hq', hα']; simp only [Nat.cast_ofNat]; field_simp [hm.ne']; ring
  · have h4α : HasDerivAt (fun s ↦ (4 * α s ^ 2)⁻¹)
        (-(8 * α t * deriv α t) / (4 * α t ^ 2) ^ 2) t := by
      have h4 : HasDerivAt (fun s ↦ 4 * α s ^ 2) (8 * α t * deriv α t) t :=
        ((hαd t ht).hasDerivAt.fun_pow 2 |>.const_mul 4).congr_deriv
          (by simp [Nat.cast_ofNat]; ring)
      exact (h4.inv (by have := hα t ht; positivity)).congr_deriv (by ring)
    have hP2 := ((hp t ht).hasDerivAt.fun_pow 2 |>.fun_add ((hβ t ht).hasDerivAt.fun_pow 2))
      |>.fun_add (h4α.const_mul (ħ ^ 2))
    refine (hP2.congr_of_eventuallyEq hevP2).congr_deriv ?_
    rw [hp', hα', hβ']; simp only [Nat.cast_ofNat]; field_simp [hm.ne', (hα t ht).ne']; ring
  · refine ((((hp t ht).hasDerivAt.mul (hq t ht).hasDerivAt).fun_add
      ((hαd t ht).hasDerivAt.mul (hβ t ht).hasDerivAt)).congr_of_eventuallyEq hevD).congr_deriv ?_
    rw [hq', hp', hα', hβ']; field_simp [hm.ne', (hα t ht).ne']; ring

/-- Erratum 5 (`QuantumUncertainty-reboot.tex:856-865`): global normalized harmonic oscillator
Gaussian Schrödinger solution (`ħ = 2, m = 1, ω = 1`) refuting all three erroneous `ħ²` /
stray-`∂_t` moment equations of motion at `t = π / 4`. -/
theorem erratum_moment_eom_counterexample :
    let ħ : ℝ := 2; let m : ℝ := 1; let ω : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := Real.cos; let p : ℝ → ℝ := fun t ↦ -Real.sin t
    let α : ℝ → ℝ := fun _ ↦ 1; let β : ℝ → ℝ := fun _ ↦ 0
    let γ : ℝ → ℝ := fun t ↦ (1 / 8 : ℝ) * Real.sin (2 * t) - t / 2
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s)
        one_pos
    let t : ℝ := Real.pi / 4
    IsSchrodingerSolOn ħ m ω (fun s x ↦ ψ s x) Set.univ ∧
      (∀ s : ℝ, normSqIntegral (ψ s) = 1) ∧
      deriv (fun s ↦ expX2 (ψ s)) t ≠ (2 * ħ ^ 2 / m) * expD ħ (ψ t) ∧
      deriv (fun s ↦ expP2 ħ (ψ s)) t ≠ -2 * ħ ^ 2 * m * ω t ^ 2 * expD ħ (ψ t) ∧
      deriv (fun s ↦ expD ħ (ψ s)) t ≠
        (ħ ^ 2 / m) * deriv (fun s ↦ expP2 ħ (ψ s)) t - ħ ^ 2 * m * ω t ^ 2 * expX2 (ψ t) := by
  intro ħ m ω q p α β γ ψ t
  have hsol : IsSchrodingerSolOn ħ m ω (fun s x ↦ ψ s x) Set.univ := by
    refine (isSchrodingerSolOn_gaussianWavepacket_iff (ħ := ħ) (m := m) (ω := ω)
      (q := q) (p := p) (α := α) (β := β) (γ := γ) (I := Set.univ)
      (by norm_num) (by norm_num)
      (fun _ _ ↦ Real.differentiableAt_cos) (fun _ _ ↦ Real.differentiableAt_sin.neg)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
      (fun s _ ↦ (((Real.differentiableAt_sin.comp s
        (differentiableAt_id.const_mul 2)).const_mul (1 / 8 : ℝ))).sub
        (differentiableAt_id.div_const 2)) (fun _ ↦ one_pos)).mpr ?_
    intro s _
    have hq' : deriv q s = -Real.sin s := (Real.hasDerivAt_cos s).deriv
    have hp' : deriv p s = -Real.cos s := by
      have : HasDerivAt p (-Real.cos s) s := (Real.hasDerivAt_sin s).neg
      exact this.deriv
    have hα' : deriv α s = 0 := deriv_const s 1
    have hβ' : deriv β s = 0 := deriv_const s 0
    have hγ' : deriv γ s = (1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2 := by
      have hd : HasDerivAt γ ((1 / 8 : ℝ) * (Real.cos (2 * s) * (2 * 1)) - 1 / 2) s :=
        (((Real.hasDerivAt_sin (2 * s)).comp s ((hasDerivAt_id' s).const_mul 2)).const_mul
          (1 / 8 : ℝ)).fun_sub ((hasDerivAt_id' s).div_const 2)
      rw [hd.deriv]; ring
    refine ⟨by rw [hq']; dsimp only [p, m]; ring, by rw [hp']; dsimp only [m, ω, q]; ring,
      by rw [hα']; dsimp only [β, m]; ring, by rw [hβ']; dsimp only [m, ω, α, ħ]; norm_num, ?_⟩
    rw [hγ', Real.cos_two_mul]; dsimp only [p, q, m, ω, ħ, α]
    have hsc := Real.sin_sq_add_cos_sq s; linarith
  obtain ⟨hdX2, hdP2, hdD⟩ := hasDerivAt_moments_of_gaussian (by norm_num : 0 < ħ)
    (by norm_num : 0 < m) (fun _ ↦ one_pos)
    (fun _ _ ↦ Real.differentiableAt_cos) (fun _ _ ↦ Real.differentiableAt_sin.neg)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    (fun s _ ↦ (((Real.differentiableAt_sin.comp s (differentiableAt_id.const_mul 2)).const_mul
      (1 / 8 : ℝ))).sub (differentiableAt_id.div_const 2)) hsol (Set.mem_univ t)
  have hnorm : ∀ s : ℝ, normSqIntegral (ψ s) = 1 := fun s ↦
    normSqIntegral_gaussianWavepacket_normalized ħ (γ s) (q s) (p s) (α s) (β s) one_pos
  have hexpD : expD ħ (ψ t) = -(1 / 2 : ℝ) := by
    rw [expD_gaussianWavepacket (by norm_num : ħ ≠ 0)]
    dsimp only [p, q, α, β, t]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]; ring_nf
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hexpX2 : expX2 (ψ t) = 3 / 2 := by
    rw [expX2_gaussianWavepacket]
    dsimp only [q, α, t]
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hexpP2 : expP2 ħ (ψ t) = 3 / 2 := by
    rw [expP2_gaussianWavepacket (by norm_num : ħ ≠ 0)]
    dsimp only [p, β, ħ, α, t]
    rw [neg_sq, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdX2' : deriv (fun s ↦ expX2 (ψ s)) t = (2 / m) * expD ħ (ψ t) := hdX2.deriv
  have hdP2' : deriv (fun s ↦ expP2 ħ (ψ s)) t = -2 * m * ω t ^ 2 * expD ħ (ψ t) := hdP2.deriv
  have hdD' : deriv (fun s ↦ expD ħ (ψ s)) t =
      expP2 ħ (ψ t) / m - m * ω t ^ 2 * expX2 (ψ t) := hdD.deriv
  refine ⟨hsol, hnorm, ?_, ?_, ?_⟩
  · rw [hdX2', hexpD]; dsimp only [m, ħ]; norm_num
  · rw [hdP2', hexpD]; dsimp only [m, ħ, ω]; norm_num
  · rw [hdD', hdP2', hexpP2, hexpX2, hexpD]; dsimp only [m, ħ, ω]; norm_num

/-- Non-vacuity witness showing that the normalized harmonic-oscillator Gaussian wavepacket
trajectory (`ħ = 2, m = 1, ω = 1, α = 1, β = 0`) satisfies all dominated-convergence regularity
and PDE hypotheses of `hasDerivAt_moments_of_sol` and
`hasDerivAt_uncertaintyCasimir_zero_of_sol`. -/
theorem hasDerivAt_moments_of_sol_gaussian_witness :
    let ħ : ℝ := 2; let m : ℝ := 1; let ω : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := Real.cos; let p : ℝ → ℝ := fun s ↦ -Real.sin s
    let α : ℝ → ℝ := fun _ ↦ 1; let β : ℝ → ℝ := fun _ ↦ 0
    let γ : ℝ → ℝ := fun s ↦ (1 / 8 : ℝ) * Real.sin (2 * s) - s / 2
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun s ↦
      gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s)
        one_pos
    ∃ (ψ_dot : ℝ → 𝓢(ℝ, ℂ)) (U : Set ℝ) (M : ℝ → ℝ),
      U ∈ 𝓝 (0 : ℝ) ∧
        Integrable (fun x : ℝ ↦ (1 + x ^ 2) * (M x) ^ 2) ∧
        (∀ s ∈ U, ∀ x : ℝ,
          ‖ψ s x‖ ≤ M x ∧ ‖deriv (ψ s) x‖ ≤ M x ∧
            ‖ψ_dot s x‖ ≤ M x ∧ ‖deriv (ψ_dot s) x‖ ≤ M x) ∧
        (∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ ψ r x) (ψ_dot s x) s) ∧
        (∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ deriv (ψ r) x) (deriv (ψ_dot s) x) s) ∧
        IsSchrodingerSolOn ħ m ω (fun s x ↦ ψ s x) Set.univ := by
  intro ħ m ω q p α β γ ψ
  let N : ℝ := gaussianNormFactor 1
  have hN : 0 ≤ N := by dsimp only [N]; rw [gaussianNormFactor_apply]; positivity
  have hA : gaussianWidthA ħ 1 0 = (1 / 4 : ℂ) := by
    rw [gaussianWidthA_def]; dsimp only [ħ]; norm_num
  let Φ : ℝ → ℝ → ℂ := fun s x ↦
    Complex.I * (γ s : ℂ) + Complex.I * ((x : ℂ) * (p s : ℂ) / 2) -
      (1 / 4 : ℂ) * ((x : ℂ) - (q s : ℂ)) ^ 2
  have hψ_eq (s x : ℝ) : ψ s x = (N : ℂ) * Complex.exp (Φ s x) := by
    dsimp only [ψ, N, Φ, α, β]
    rw [gaussianWavepacket_apply, hA, mul_assoc (gaussianNormFactor 1 : ℂ),
      mul_assoc (gaussianNormFactor 1 : ℂ), ← Complex.exp_add, ← Complex.exp_add]
    congr 2; dsimp only [ħ]; push_cast; ring
  let a₀ : ℝ → ℂ := fun s ↦ ((q s / 2 : ℝ) : ℂ) + Complex.I * ((p s / 2 : ℝ) : ℂ)
  let a₁ : ℂ := -(1 / 2 : ℂ)
  let c₀ : ℝ → ℂ := fun s ↦
    Complex.I * (((1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2 : ℝ) : ℂ) +
      ((q s * Real.sin s / 2 : ℝ) : ℂ)
  let c₁ : ℝ → ℂ := fun s ↦ ((-Real.sin s / 2 : ℝ) : ℂ) + Complex.I * ((-Real.cos s / 2 : ℝ) : ℂ)
  let ψ_dot : ℝ → 𝓢(ℝ, ℂ) := fun s ↦ c₀ s • ψ s + c₁ s • suXPowS' 1 (ψ s)
  have hψ_dot_apply (s x : ℝ) : ψ_dot s x = (c₀ s + c₁ s * (x : ℂ)) * ψ s x := by
    dsimp only [ψ_dot]
    rw [add_apply, smul_apply, smul_apply, suXPowS'_apply, smul_eq_mul, smul_eq_mul, pow_one]
    ring
  have hdψ_x (s x : ℝ) : HasDerivAt (fun y ↦ ψ s y) ((a₀ s + a₁ * (x : ℂ)) * ψ s x) x := by
    have hdΦ : HasDerivAt (fun y ↦ Φ s y) (a₀ s + a₁ * (x : ℂ)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * ((y : ℂ) * (p s : ℂ) / 2))
          (Complex.I * (1 * (p s : ℂ) / 2)) x :=
        (((hasDerivAt_id' x).ofReal_comp.mul_const (p s : ℂ)).div_const (2 : ℂ)).const_mul
          Complex.I
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 4 : ℂ) * ((y : ℂ) - (q s : ℂ)) ^ 2)
          ((1 / 4 : ℂ) * (2 * ((x : ℂ) - (q s : ℂ)) ^ (2 - 1) * 1)) x :=
        (((hasDerivAt_id' x).ofReal_comp.sub_const (q s : ℂ)).pow 2).const_mul (1 / 4 : ℂ)
      exact (((hasDerivAt_const x (Complex.I * (γ s : ℂ))).add h1).sub h2).congr_deriv
        (by dsimp only [a₀, a₁]; push_cast; ring)
    rw [show (fun y ↦ ψ s y) = fun y ↦ (N : ℂ) * Complex.exp (Φ s y) from funext (hψ_eq s)]
    exact (hdΦ.cexp.const_mul (N : ℂ)).congr_deriv (by rw [hψ_eq s x]; ring)
  have hderiv_ψ (s x : ℝ) : deriv (ψ s) x = (a₀ s + a₁ * (x : ℂ)) * ψ s x := (hdψ_x s x).deriv
  have hderiv_t (s x : ℝ) : HasDerivAt (fun r ↦ ψ r x) (ψ_dot s x) s := by
    have hγd : HasDerivAt γ ((1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2) s := by
      refine ((((Real.hasDerivAt_sin (2 * s)).comp s
        ((hasDerivAt_id' s).const_mul 2)).const_mul (1 / 8 : ℝ)).fun_sub
        ((hasDerivAt_id' s).div_const 2)).congr_deriv ?_
      ring
    have hdΦ : HasDerivAt (fun r ↦ Φ r x) (c₀ s + c₁ s * (x : ℂ)) s := by
      have h1 : HasDerivAt (fun r ↦ Complex.I * (γ r : ℂ))
          (Complex.I * (((1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2 : ℝ) : ℂ)) s :=
        hγd.ofReal_comp.const_mul Complex.I
      have h2 : HasDerivAt (fun r ↦ Complex.I * ((x : ℂ) * (p r : ℂ) / 2))
          (Complex.I * ((x : ℂ) * ((-Real.cos s : ℝ) : ℂ) / 2)) s :=
        ((((Real.hasDerivAt_sin s).neg.ofReal_comp.const_mul (x : ℂ)).div_const (2 : ℂ)).const_mul
          Complex.I)
      have h3 : HasDerivAt (fun r ↦ (1 / 4 : ℂ) * ((x : ℂ) - (q r : ℂ)) ^ 2)
          ((1 / 4 : ℂ) * (2 * ((x : ℂ) - (q s : ℂ)) ^ (2 - 1) * (-((-Real.sin s : ℝ) : ℂ)))) s :=
        ((((hasDerivAt_const s (x : ℂ)).sub (Real.hasDerivAt_cos s).ofReal_comp).pow 2).const_mul
          (1 / 4 : ℂ)).congr_deriv (by dsimp only [q]; simp only [Pi.sub_apply]; push_cast; ring)
      exact ((h1.add h2).sub h3).congr_deriv (by dsimp only [c₀, c₁, q]; push_cast; ring)
    rw [show (fun r ↦ ψ r x) = fun r ↦ (N : ℂ) * Complex.exp (Φ r x) from
      funext fun r ↦ hψ_eq r x]
    exact (hdΦ.cexp.const_mul (N : ℂ)).congr_deriv (by rw [hψ_dot_apply, hψ_eq s x]; ring)
  have hderiv_ψ_dot (s x : ℝ) : deriv (ψ_dot s) x =
      (c₁ s + (c₀ s + c₁ s * (x : ℂ)) * (a₀ s + a₁ * (x : ℂ))) * ψ s x := by
    have hd : HasDerivAt (fun y : ℝ ↦ (c₀ s + c₁ s * (y : ℂ)) * ψ s y)
        ((0 + c₁ s * 1) * ψ s x + (c₀ s + c₁ s * (x : ℂ)) * ((a₀ s + a₁ * (x : ℂ)) * ψ s x)) x :=
      ((hasDerivAt_const x (c₀ s)).add
        ((hasDerivAt_id' x).ofReal_comp.const_mul (c₁ s))).mul (hdψ_x s x)
    rw [show (⇑(ψ_dot s)) = fun y : ℝ ↦ (c₀ s + c₁ s * (y : ℂ)) * ψ s y from
      funext (hψ_dot_apply s), hd.deriv]
    ring
  have hderiv_tx (s x : ℝ) : HasDerivAt (fun r ↦ deriv (ψ r) x) (deriv (ψ_dot s) x) s := by
    have ha₀d : HasDerivAt a₀ (c₁ s) s :=
      ((((Real.hasDerivAt_cos s).div_const 2).ofReal_comp).add
        ((((Real.hasDerivAt_sin s).neg.div_const 2).ofReal_comp).const_mul Complex.I)).congr_deriv
        (by dsimp only [c₁])
    rw [show (fun r ↦ deriv (ψ r) x) = fun r ↦ (a₀ r + a₁ * (x : ℂ)) * ψ r x from
      funext fun r ↦ hderiv_ψ r x]
    exact ((ha₀d.add_const (a₁ * (x : ℂ))).mul (hderiv_t s x)).congr_deriv
      (by rw [hderiv_ψ_dot, hψ_dot_apply]; ring)
  let K : ℝ := N * Real.exp (1 / 4)
  have hK : 0 ≤ K := by positivity
  let M : ℝ → ℝ := fun x ↦ 7 * K * (1 + x ^ 2) * Real.exp (-(1 / 8 : ℝ) * x ^ 2)
  have hψ_bound (s x : ℝ) : ‖ψ s x‖ ≤ K * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by
    have hre : (Φ s x).re = -(1 / 4 : ℝ) * (x - q s) ^ 2 := by
      have hΦ : Φ s x = Complex.I * ((γ s + x * p s / 2 : ℝ) : ℂ) +
          ((-(1 / 4 : ℝ) * (x - q s) ^ 2 : ℝ) : ℂ) := by
        dsimp only [Φ]; push_cast; ring
      rw [hΦ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hexp_le : -(1 / 4 : ℝ) * (x - q s) ^ 2 ≤ 1 / 4 + -(1 / 8 : ℝ) * x ^ 2 := by
      have hcs : q s ^ 2 ≤ 1 := Real.cos_sq_le_one s
      nlinarith [sq_nonneg (x - 2 * q s), hcs]
    rw [hψ_eq s x, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN,
      Complex.norm_exp, hre]
    calc N * Real.exp (-(1 / 4 : ℝ) * (x - q s) ^ 2)
        ≤ N * Real.exp (1 / 4 + -(1 / 8 : ℝ) * x ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hN
      _ = K * Real.exp (-(1 / 8 : ℝ) * x ^ 2) := by rw [Real.exp_add]; ring
  have ha₀_b (s : ℝ) : ‖a₀ s‖ ≤ 1 := by
    have h1 := Real.abs_cos_le_one s
    have h2 := Real.abs_sin_le_one s
    dsimp only [a₀, q, p]
    calc ‖((Real.cos s / 2 : ℝ) : ℂ) + Complex.I * ((-Real.sin s / 2 : ℝ) : ℂ)‖
        ≤ ‖((Real.cos s / 2 : ℝ) : ℂ)‖ + ‖Complex.I * ((-Real.sin s / 2 : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |Real.cos s| / 2 + |Real.sin s| / 2 := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 := by linarith
  have ha₁_b : ‖a₁‖ ≤ 1 := by
    dsimp only [a₁]; rw [norm_neg, norm_div, norm_one, Complex.norm_ofNat]; norm_num
  have hc₀_b (s : ℝ) : ‖c₀ s‖ ≤ 2 := by
    have h1 := Real.abs_cos_le_one (2 * s)
    have h2 := Real.abs_cos_le_one s
    have h3 := Real.abs_sin_le_one s
    dsimp only [c₀, q]
    calc ‖Complex.I * (((1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2 : ℝ) : ℂ) +
            ((Real.cos s * Real.sin s / 2 : ℝ) : ℂ)‖
        ≤ |(1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2| + |Real.cos s * Real.sin s / 2| := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 := by
          have ht1 : |(1 / 4 : ℝ) * Real.cos (2 * s) - 1 / 2| ≤ 3 / 4 := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
          have ht2 : |Real.cos s * Real.sin s / 2| ≤ 1 / 2 := by
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith [abs_nonneg (Real.cos s), abs_nonneg (Real.sin s)]
          linarith
  have hc₁_b (s : ℝ) : ‖c₁ s‖ ≤ 1 := by
    have h1 := Real.abs_sin_le_one s
    have h2 := Real.abs_cos_le_one s
    dsimp only [c₁]
    calc ‖((-Real.sin s / 2 : ℝ) : ℂ) + Complex.I * ((-Real.cos s / 2 : ℝ) : ℂ)‖
        ≤ ‖((-Real.sin s / 2 : ℝ) : ℂ)‖ + ‖Complex.I * ((-Real.cos s / 2 : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = |Real.sin s| / 2 + |Real.cos s| / 2 := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_neg, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 := by linarith
  have hM_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * (M x) ^ 2) := by
    have hpow (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
      have hg := (SchwartzMap.gaussian (V := ℝ) (b := ((1 / 4 : ℝ) : ℂ))
        (by norm_num)).integrable_pow_mul volume (2 * k)
      refine hg.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, pow_mul, sq_abs, ← pow_mul, SchwartzMap.gaussian_apply,
        Complex.norm_exp, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum : Integrable (fun x : ℝ ↦
        (7 * K) ^ 2 * (x ^ (2 * 0) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) +
          3 * (x ^ (2 * 1) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) +
          3 * (x ^ (2 * 2) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) +
          x ^ (2 * 3) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))) :=
      ((((hpow 0).add ((hpow 1).const_mul 3)).add ((hpow 2).const_mul 3)).add (hpow 3)).const_mul
        ((7 * K) ^ 2)
    refine hsum.congr (ae_of_all _ fun x ↦ ?_)
    have hexp2 : Real.exp (-(1 / 8 : ℝ) * x ^ 2) ^ 2 = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hMsq : (M x) ^ 2 = (7 * K) ^ 2 * (1 + x ^ 2) ^ 2 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      dsimp only [M]; rw [mul_pow, hexp2]; ring
    dsimp only; rw [hMsq]; ring
  refine ⟨ψ_dot, Set.Ioo (-1 : ℝ) 1, M, Ioo_mem_nhds (by norm_num) (by norm_num), hM_int,
    fun s _ x ↦ ?_, fun s _ x ↦ hderiv_t s x, fun s _ x ↦ hderiv_tx s x,
    erratum_moment_eom_counterexample.1⟩
  set E : ℝ := K * Real.exp (-(1 / 8 : ℝ) * x ^ 2)
  have hE : 0 ≤ E := by positivity
  have hM_eq : M x = 7 * (1 + x ^ 2) * E := by dsimp only [M, E]; ring
  have hx_le : |x| ≤ 1 + x ^ 2 := abs_le_one_add_sq x
  have ha_lin : ‖a₀ s + a₁ * (x : ℂ)‖ ≤ 1 + |x| := by
    calc ‖a₀ s + a₁ * (x : ℂ)‖ ≤ ‖a₀ s‖ + ‖a₁‖ * ‖(x : ℂ)‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 1 + 1 * |x| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            gcongr; exact ha₀_b s
      _ = 1 + |x| := by ring
  have hc_lin : ‖c₀ s + c₁ s * (x : ℂ)‖ ≤ 2 + |x| := by
    calc ‖c₀ s + c₁ s * (x : ℂ)‖ ≤ ‖c₀ s‖ + ‖c₁ s‖ * ‖(x : ℂ)‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 + 1 * |x| := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (hc₀_b s) (mul_le_mul_of_nonneg_right (hc₁_b s) (abs_nonneg x))
      _ = 2 + |x| := by ring
  have hψx : ‖ψ s x‖ ≤ E := hψ_bound s x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM_eq]; nlinarith [sq_nonneg x]
  · rw [hderiv_ψ, norm_mul, hM_eq]
    calc ‖a₀ s + a₁ * (x : ℂ)‖ * ‖ψ s x‖ ≤ (1 + |x|) * E :=
          mul_le_mul ha_lin hψx (norm_nonneg _) (by positivity)
      _ ≤ 7 * (1 + x ^ 2) * E := by nlinarith [abs_nonneg x, sq_nonneg x]
  · rw [hψ_dot_apply, norm_mul, hM_eq]
    calc ‖c₀ s + c₁ s * (x : ℂ)‖ * ‖ψ s x‖ ≤ (2 + |x|) * E :=
          mul_le_mul hc_lin hψx (norm_nonneg _) (by positivity)
      _ ≤ 7 * (1 + x ^ 2) * E := by nlinarith [abs_nonneg x, sq_nonneg x]
  · rw [hderiv_ψ_dot, norm_mul, hM_eq]
    have hcoeff : ‖c₁ s + (c₀ s + c₁ s * (x : ℂ)) * (a₀ s + a₁ * (x : ℂ))‖ ≤
        7 * (1 + x ^ 2) := by
      calc ‖c₁ s + (c₀ s + c₁ s * (x : ℂ)) * (a₀ s + a₁ * (x : ℂ))‖
          ≤ ‖c₁ s‖ + ‖c₀ s + c₁ s * (x : ℂ)‖ * ‖a₀ s + a₁ * (x : ℂ)‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ 1 + (2 + |x|) * (1 + |x|) := by
            gcongr; exact hc₁_b s
        _ ≤ 7 * (1 + x ^ 2) := by nlinarith [sq_abs x, abs_nonneg x, sq_nonneg x]
    exact mul_le_mul hcoeff hψx (norm_nonneg _) (by positivity)

/-! ### 3. Uncertainty Casimir, Lower Bound, Ermakov Match, and Intrinsic Clock Bridge -/

private lemma schrodingerPoisson_uncertaintyCasimir_left {ħ : ℝ} (hħ : ħ ≠ 0)
    {G : 𝓢(ℝ, ℂ) → ℝ} {XG ψ : 𝓢(ℝ, ℂ)} (hG : IsSchrodingerHamVFAt ħ hħ G XG ψ) :
    schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) G ψ =
      expP2 ħ ψ * schrodingerPoisson ħ hħ expX2 G ψ +
        expX2 ψ * schrodingerPoisson ħ hħ (expP2 ħ) G ψ -
        2 * expD ħ ψ * schrodingerPoisson ħ hħ (expD ħ) G ψ := by
  have hx2 := isSchrodingerHamVFAt_expX2 hħ ψ
  have hp2 := isSchrodingerHamVFAt_expP2 hħ ψ
  have hd := isSchrodingerHamVFAt_expD hħ ψ
  have hcas : (fun η ↦ expX2 η * expP2 ħ η - expD ħ η ^ 2) = uncertaintyCasimir ħ :=
    funext fun η ↦ (uncertaintyCasimir_apply ħ η).symm
  rw [← hcas, schrodingerPoisson_sub_left hħ (hx2.mul hħ hp2)
      (hd.comp_real hħ (hasDerivAt_pow 2 (expD ħ ψ))) hG,
    schrodingerPoisson_mul_left hħ hx2 hp2 hG,
    schrodingerPoisson_comp_left hħ (hasDerivAt_pow 2 (expD ħ ψ)) hd hG]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring

/-- Poisson bracket `{uncertaintyCasimir ħ, expX2} = 0`. -/
theorem schrodingerPoisson_uncertaintyCasimir_expX2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) expX2 ψ = 0 := by
  rw [schrodingerPoisson_uncertaintyCasimir_left hħ (isSchrodingerHamVFAt_expX2 hħ ψ),
    schrodingerPoisson_self, ← schrodingerPoisson_neg_symm, schrodingerPoisson_expX2_expP2,
    schrodingerPoisson_expD_expX2]
  ring

/-- Poisson bracket `{uncertaintyCasimir ħ, expP2 ħ} = 0`. -/
theorem schrodingerPoisson_uncertaintyCasimir_expP2 {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) (expP2 ħ) ψ = 0 := by
  rw [schrodingerPoisson_uncertaintyCasimir_left hħ (isSchrodingerHamVFAt_expP2 hħ ψ),
    schrodingerPoisson_self, schrodingerPoisson_expX2_expP2, schrodingerPoisson_expD_expP2]
  ring

/-- Poisson bracket `{uncertaintyCasimir ħ, expD ħ} = 0`. -/
theorem schrodingerPoisson_uncertaintyCasimir_expD {ħ : ℝ} (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) (expD ħ) ψ = 0 := by
  rw [schrodingerPoisson_uncertaintyCasimir_left hħ (isSchrodingerHamVFAt_expD hħ ψ),
    schrodingerPoisson_self, ← schrodingerPoisson_neg_symm hħ expX2 (expD ħ),
    ← schrodingerPoisson_neg_symm hħ (expP2 ħ) (expD ħ), schrodingerPoisson_expD_expX2,
    schrodingerPoisson_expD_expP2]
  ring

/-- The uncertainty Casimir `uncertaintyCasimir ħ` Poisson-commutes with every element of the
`sl₂(ℝ)` uncertainty Lie algebra `QuadSchwartzObs ħ hħ` (`QuantumUncertainty-reboot.tex:876`).
-/
theorem schrodingerPoisson_uncertaintyCasimir_quadObs {ħ : ℝ} (hħ : ħ ≠ 0)
    (F : QuadSchwartzObs ħ hħ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) F ψ = 0 := by
  obtain ⟨a, b, c, hF⟩ := F.exists_coeffs
  change schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) F.toFun ψ = 0
  rw [hF]
  have hx2 := isSchrodingerHamVFAt_expX2 hħ ψ
  have hp2 := isSchrodingerHamVFAt_expP2 hħ ψ
  have hd := isSchrodingerHamVFAt_expD hħ ψ
  have hcas := (hx2.mul hħ hp2).sub hħ (hd.comp_real hħ (hasDerivAt_pow 2 (expD ħ ψ)))
  rw [show (fun η ↦ expX2 η * expP2 ħ η - expD ħ η ^ 2) = uncertaintyCasimir ħ from
    funext fun η ↦ (uncertaintyCasimir_apply ħ η).symm] at hcas
  rw [schrodingerPoisson_add_right hħ hcas ((hx2.const_mul hħ a).add hħ (hp2.const_mul hħ b))
      (hd.const_mul hħ c),
    schrodingerPoisson_add_right hħ hcas (hx2.const_mul hħ a) (hp2.const_mul hħ b),
    schrodingerPoisson_const_mul_right hħ a hcas hx2,
    schrodingerPoisson_const_mul_right hħ b hcas hp2,
    schrodingerPoisson_const_mul_right hħ c hcas hd,
    schrodingerPoisson_uncertaintyCasimir_expX2,
    schrodingerPoisson_uncertaintyCasimir_expP2,
    schrodingerPoisson_uncertaintyCasimir_expD]
  ring

/-- Poisson bracket `{uncertaintyCasimir ħ, schrodingerFieldHam ħ m ω_t} = 0`. -/
theorem schrodingerPoisson_uncertaintyCasimir_schrodingerFieldHam {ħ m : ℝ} (hħ : ħ ≠ 0)
    (ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerPoisson ħ hħ (uncertaintyCasimir ħ) (schrodingerFieldHam ħ m ω_t) ψ = 0 := by
  simpa only [show (⇑(schrodingerFieldHamQuad hħ m ω_t) : 𝓢(ℝ, ℂ) → ℝ) =
      schrodingerFieldHam ħ m ω_t from funext (schrodingerFieldHamQuad_apply hħ m ω_t)] using
    schrodingerPoisson_uncertaintyCasimir_quadObs hħ (schrodingerFieldHamQuad hħ m ω_t) ψ

/-- Conservation of `uncertaintyCasimir ħ` (`d/dt C[ψ(t)] = 0`) along any regular `𝓢(ℝ, ℂ)`
Schrödinger solution. -/
theorem hasDerivAt_uncertaintyCasimir_zero_of_sol {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    {ω : ℝ → ℝ} {ψ ψ_dot : ℝ → 𝓢(ℝ, ℂ)} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    {U : Set ℝ} {M : ℝ → ℝ} (hU : U ∈ 𝓝 t)
    (hM_int : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * (M x) ^ 2))
    (hM_bound : ∀ s ∈ U, ∀ x : ℝ,
      ‖ψ s x‖ ≤ M x ∧ ‖deriv (ψ s) x‖ ≤ M x ∧ ‖ψ_dot s x‖ ≤ M x ∧ ‖deriv (ψ_dot s) x‖ ≤ M x)
    (hderiv : ∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ ψ r x) (ψ_dot s x) s)
    (hderiv_x : ∀ s ∈ U, ∀ x : ℝ, HasDerivAt (fun r ↦ deriv (ψ r) x) (deriv (ψ_dot s) x) s)
    (hsol : IsSchrodingerSolOn ħ m ω (fun s x ↦ ψ s x) I) :
    HasDerivAt (fun s ↦ uncertaintyCasimir ħ (ψ s)) 0 t := by
  obtain ⟨h1, h2, h3⟩ :=
    hasDerivAt_moments_of_sol hħ hm ht hU hM_int hM_bound hderiv hderiv_x hsol
  rw [show (fun s ↦ uncertaintyCasimir ħ (ψ s)) =
      fun s ↦ expX2 (ψ s) * expP2 ħ (ψ s) - (expD ħ (ψ s)) ^ 2 from
    funext fun s ↦ uncertaintyCasimir_apply ħ (ψ s)]
  exact ((h1.mul h2).sub (h3.fun_pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

/-- Conservation of `uncertaintyCasimir ħ` (`d/dt C[ψ(t)] = 0`) along any Gaussian Schrödinger
solution. -/
theorem hasDerivAt_uncertaintyCasimir_zero_of_gaussian {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hα : ∀ t : ℝ, 0 < α t)
    (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hp : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t) (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t)
    (hsol : IsSchrodingerSolOn ħ m ω (fun t x ↦ gaussianWavepacket ħ (gaussianNormFactor (α t))
      (γ t) (q t) (p t) (α t) (β t) (hα t) x) I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ uncertaintyCasimir ħ (gaussianWavepacket ħ (gaussianNormFactor (α s))
      (γ s) (q s) (p s) (α s) (β s) (hα s))) 0 t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_moments_of_gaussian hħ hm hα hq hp hαd hβ hγ hsol ht
  dsimp only at h1 h2 h3
  rw [show (fun s ↦ uncertaintyCasimir ħ (gaussianWavepacket ħ (gaussianNormFactor (α s))
      (γ s) (q s) (p s) (α s) (β s) (hα s))) = fun s ↦
      expX2 (gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s)
        (hα s)) *
      expP2 ħ (gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s)
        (hα s)) -
      (expD ħ (gaussianWavepacket ħ (gaussianNormFactor (α s)) (γ s) (q s) (p s) (α s) (β s)
        (hα s))) ^ 2 from funext fun s ↦ uncertaintyCasimir_apply ħ _]
  exact ((h1.mul h2).sub (h3.fun_pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

/-- Local-interval conservation of `uncertaintyCasimir ħ` (`d/dt C[ψ(t)] = 0`) along a Gaussian
Schrödinger solution on an open set `I`, requiring `0 < α t` only on `I`. -/
theorem hasDerivAt_uncertaintyCasimir_zero_of_gaussian_of_eqOn {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hα : ∀ t ∈ I, 0 < α t)
    (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hp : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t) (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) {ψ : ℝ → 𝓢(ℝ, ℂ)}
    (hψ : ∀ t (ht : t ∈ I), ψ t =
      gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t) (α t) (β t)
        (hα t ht))
    (hsol : IsSchrodingerSolOn ħ m ω (fun t x ↦ ψ t x) I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ uncertaintyCasimir ħ (ψ s)) 0 t := by
  obtain ⟨h1, h2, h3⟩ :=
    hasDerivAt_moments_of_gaussian_of_eqOn hħ hm hI hα hq hp hαd hβ hγ hψ hsol ht
  rw [show (fun s ↦ uncertaintyCasimir ħ (ψ s)) =
      fun s ↦ expX2 (ψ s) * expP2 ħ (ψ s) - (expD ħ (ψ s)) ^ 2 from
    funext fun s ↦ uncertaintyCasimir_apply ħ (ψ s)]
  exact ((h1.mul h2).sub (h3.fun_pow 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

/-- Universal Robertson–Schrödinger lower bound `ħ² / 4 ≤ uncertaintyCasimir ħ ψ` for every
normalized Schwartz wavepacket `ψ : 𝓢(ℝ, ℂ)`. -/
theorem uncertaintyCasimir_ge_hbar_sq_div_four (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ))
    (hnorm : normSqIntegral ψ = 1) : ħ ^ 2 / 4 ≤ uncertaintyCasimir ħ ψ := by
  set q := expX ψ; set p := expP ħ ψ
  set A := expVarX ψ; set B := expVarP ħ ψ; set C := expD ħ ψ - q * p
  have hA : 0 ≤ A := by
    have h0 : 0 ≤ ∫ x : ℝ, (x - q) ^ 2 * ‖ψ x‖ ^ 2 := integral_nonneg fun _ ↦ by positivity
    have hint : ∫ x : ℝ, (x - q) ^ 2 * ‖ψ x‖ ^ 2 = A := by
      have hx0 := (su_xPow_normSq_int' 0 ψ).const_mul (q ^ 2)
      have hx1 := (su_xPow_normSq_int' 1 ψ).const_mul (2 * q)
      have hx2 := su_xPow_normSq_int' 2 ψ
      rw [show (fun x : ℝ ↦ (x - q) ^ 2 * ‖ψ x‖ ^ 2) = fun x : ℝ ↦
          (x ^ 2 * ‖ψ x‖ ^ 2 - 2 * q * (x ^ 1 * ‖ψ x‖ ^ 2)) + q ^ 2 * (x ^ 0 * ‖ψ x‖ ^ 2)
          from funext fun x ↦ by ring,
        integral_add (f := fun x : ℝ ↦ x ^ 2 * ‖ψ x‖ ^ 2 - 2 * q * (x ^ 1 * ‖ψ x‖ ^ 2))
          (g := fun x : ℝ ↦ q ^ 2 * (x ^ 0 * ‖ψ x‖ ^ 2)) (hx2.sub hx1) hx0,
        integral_sub hx2 hx1, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        ← expX2_apply, ← show expX ψ = ∫ x : ℝ, x ^ 1 * ‖ψ x‖ ^ 2 by simp [expX_apply],
        ← show normSqIntegral ψ = ∫ x : ℝ, x ^ 0 * ‖ψ x‖ ^ 2 by simp [normSqIntegral_apply],
        hnorm]
      dsimp only [A]; rw [expVarX_apply]; dsimp only [q]; ring
    linarith
  have hunc := robertsonSchrodinger_uncertainty ħ ψ hnorm
  have hB : 0 ≤ B := by
    by_cases hA0 : A = 0
    · have hheis := heisenberg_uncertainty ħ ψ hnorm
      rw [show expVarX ψ = 0 from hA0, Real.sqrt_zero, zero_mul] at hheis
      have hħ0 : ħ = 0 := abs_nonpos_iff.mp (by linarith)
      have hP20 : expP2 ħ ψ = 0 := by rw [hħ0, expP2_apply]; simp
      have hP0 : expP ħ ψ = 0 := by rw [hħ0, expP_apply]; simp
      change 0 ≤ expVarP ħ ψ; rw [expVarP_apply, hP20, hP0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      nlinarith [sq_nonneg C, sq_nonneg ħ]
  have hAB : C ^ 2 ≤ A * B := by nlinarith [sq_nonneg ħ]
  have hquad_sq : (2 * p * q * C) ^ 2 ≤ (p ^ 2 * A + q ^ 2 * B) ^ 2 := by
    have hdiff : (p ^ 2 * A + q ^ 2 * B) ^ 2 - (2 * p * q * C) ^ 2 =
        (p ^ 2 * A - q ^ 2 * B) ^ 2 + 4 * p ^ 2 * q ^ 2 * (A * B - C ^ 2) := by ring
    nlinarith [sq_nonneg (p ^ 2 * A - q ^ 2 * B), sq_nonneg (p * q), sub_nonneg.mpr hAB]
  have hquad_nonneg : 0 ≤ p ^ 2 * A + q ^ 2 * B - 2 * p * q * C := by
    have hsum : 0 ≤ p ^ 2 * A + q ^ 2 * B := by positivity
    have hle := abs_le_of_sq_le_sq' hquad_sq hsum
    linarith [hle.2]
  have hid : uncertaintyCasimir ħ ψ =
      (A * B - C ^ 2) + (p ^ 2 * A + q ^ 2 * B - 2 * p * q * C) := by
    rw [uncertaintyCasimir_apply]; dsimp only [A, B, C, q, p]
    rw [expVarX_apply, expVarP_apply]; ring
  linarith

/-- Exact evaluation of `uncertaintyCasimir` on a normalized Gaussian wavepacket (`L886`):
`C[ψ_G] = (α p - β q)² + ħ² q² / (4 α²) + ħ² / 4`. -/
theorem uncertaintyCasimir_gaussianWavepacket {ħ : ℝ} (hħ : ħ ≠ 0) (γ q p : ℝ) {α : ℝ}
    (hα : 0 < α) (β : ℝ) :
    uncertaintyCasimir ħ (gaussianWavepacket ħ (gaussianNormFactor α) γ q p α β hα) =
      (α * p - β * q) ^ 2 + ħ ^ 2 * q ^ 2 / (4 * α ^ 2) + ħ ^ 2 / 4 := by
  rw [uncertaintyCasimir_apply, expX2_gaussianWavepacket, expP2_gaussianWavepacket hħ,
    expD_gaussianWavepacket hħ]
  field_simp [hα.ne']; ring

/-- Exact equivalence (`L890-896`) between the quantum uncertainty Casimir and the classical
Ermakov–Lewis invariant along Gaussian parameters satisfying `q' = p / m` and `α' = β / m`:
`(1 / (2 m²)) * (C[ψ_G] - ħ² / 4) = (1 / 2) * ODE.ermakovInvariant ((ħ / (2 m))²) q q' α α' t`.
-/
theorem uncertaintyCasimir_eq_ermakovInvariant_gaussian {ħ m : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0)
    {q p α β γ : ℝ → ℝ} {t : ℝ} (hα : 0 < α t) (hdq : deriv q t = p t / m)
    (hdα : deriv α t = β t / m) :
    (1 / (2 * m ^ 2)) *
        (uncertaintyCasimir ħ (gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t)
          (α t) (β t) hα) - ħ ^ 2 / 4) =
      (1 / 2 : ℝ) * ODE.ermakovInvariant ((ħ / (2 * m)) ^ 2) q (deriv q) α (deriv α) t := by
  rw [uncertaintyCasimir_gaussianWavepacket hħ, ODE.ermakovInvariant_apply, hdq, hdα]
  field_simp [hm, hα.ne']; ring

/-- **End-to-end intrinsic clock synthesis (`Sections 1–5`)**: if a wavepacket trajectory
`ψ : ℝ → 𝓢(ℝ, ℂ)` coincides on an open convex interval `I` (`t₀ ∈ I`, continuous `ω`, `ħ > 0`,
`m > 0`, `0 < α t` for `t ∈ I`) with a normalized Gaussian wavepacket and solves the 1D
time-dependent harmonic Schrödinger PDE on `I`, then:
1. `(q, p, α, β)` solves the Hamiltonian flow of `doubledEffHam` on `((ℝ × ℝ) × (ℝ × ℝ), Ω_eff)`,
   matching `schrodingerFieldHam`;
2. `q` solves the classical Hill ODE `q'' + ω² q = 0` and `α` solves the Ermakov–Pinney ODE
   `α'' + ω² α = (ħ / (2 m))² α⁻³`;
3. `τ := synchroClock α t₀ = fun t ↦ ∫ s in t₀..t, 4 * Re(A(s))` is a `C^3` strictly monotone
   diffeomorphism onto open convex `J = τ '' I` satisfying
   `ω² = (τ')² (ħ / (2 m))² + (1 / 2) Schw[τ]` and transforming `q` via
   `ermakovGaugeScale α q ∘ τ_inv` into a solution of the constant-frequency harmonic oscillator
   `Q'' + (ħ / (2 m))² Q = 0` on `J`;
4. `uncertaintyCasimir ħ (ψ t)` is conserved on `I`, satisfies `ħ² / 4 ≤ C`, and matches the
   classical Ermakov–Lewis invariant and synchronized harmonic oscillator energy. -/
theorem quantum_uncertainty_intrinsic_clock_bridge {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m)
    {ω q p α β γ : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hω : ContinuousOn ω I) (hα : ∀ t ∈ I, 0 < α t)
    (hq : ∀ t ∈ I, DifferentiableAt ℝ q t) (hp : ∀ t ∈ I, DifferentiableAt ℝ p t)
    (hαd : ∀ t ∈ I, DifferentiableAt ℝ α t) (hβ : ∀ t ∈ I, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ I, DifferentiableAt ℝ γ t) {ψ : ℝ → 𝓢(ℝ, ℂ)}
    (hψ : ∀ t (ht : t ∈ I), ψ t =
      gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t) (α t) (β t)
        (hα t ht))
    (hsol : IsSchrodingerSolOn ħ m ω (fun t x ↦ ψ t x) I) :
    let τ : ℝ → ℝ := synchroClock α t₀
    let J : Set ℝ := τ '' I
    let Ω₀ : ℝ := ħ / (2 * m)
    (∀ t ∈ I, schrodingerFieldHam ħ m (ω t) (ψ t) =
        doubledEffHam ħ m (ω t) ((q t, p t), (α t, β t)) ∧
      HasDerivAt (fun s ↦ ((q s, p s), (α s, β s)))
        (doubledSymplecticForm.hamiltonianVectorField (doubledEffHam ħ m (ω t))
          ((q t, p t), (α t, β t))) t) ∧
    ODE.IsHillLinearSolOn (fun t ↦ ω t ^ 2) q I ∧
    ODE.IsErmakovSolOn (fun t ↦ ω t ^ 2) (Ω₀ ^ 2) α I ∧
    (∀ t : ℝ, τ t = ∫ s in t₀..t, 4 * (gaussianWidthA ħ (α s) (β s)).re) ∧
    (IsOpen J ∧ Convex ℝ J ∧ StrictMonoOn τ I ∧ ContDiffOn ℝ 3 τ I ∧
      (∀ t ∈ I, deriv τ t = (α t) ^ (-2 : ℤ)) ∧
      (∀ t ∈ I, ω t ^ 2 = (deriv τ t) ^ 2 * Ω₀ ^ 2 + (1 / 2 : ℝ) * Dynamics.schwarzian τ t) ∧
      ∃ τ_inv : ℝ → ℝ,
        Set.BijOn τ I J ∧ Set.LeftInvOn τ_inv τ I ∧ Set.RightInvOn τ_inv τ J ∧
          ODE.IsHillLinearSolOn (fun _ ↦ Ω₀ ^ 2) (ODE.ermakovGaugeScale α q ∘ τ_inv) J) ∧
    (∀ t ∈ I, ħ ^ 2 / 4 ≤ uncertaintyCasimir ħ (ψ t) ∧
      uncertaintyCasimir ħ (ψ t) = uncertaintyCasimir ħ (ψ t₀) ∧
      (1 / (2 * m ^ 2)) * (uncertaintyCasimir ħ (ψ t) - ħ ^ 2 / 4) =
        (1 / 2 : ℝ) * ODE.ermakovInvariant (Ω₀ ^ 2) q (deriv q) α (deriv α) t) := by
  intro τ J Ω₀
  have hode := (isSchrodingerSolOn_gaussianWavepacket_iff_of_eqOn hħ hm hI_open hq hp hαd hβ hγ hα
    (fun s hs x ↦ by rw [hψ s hs])).mp hsol
  have hdq : ∀ t ∈ I, deriv q t = p t / m := fun t ht ↦ (hode t ht).1
  have hdp : ∀ t ∈ I, deriv p t = -m * (ω t) ^ 2 * q t := fun t ht ↦ (hode t ht).2.1
  have hdα : ∀ t ∈ I, deriv α t = β t / m := fun t ht ↦ (hode t ht).2.2.1
  have hdβ : ∀ t ∈ I, deriv β t = -m * (ω t) ^ 2 * α t + ħ ^ 2 / (4 * m * (α t) ^ 3) :=
    fun t ht ↦ (hode t ht).2.2.2.1
  have hhill := isHillLinearSolOn_of_gaussianODE hm.ne' hI_open hq hp hdq hdp
  have herm := isErmakovSolOn_of_gaussianODE hm.ne' hI_open (fun t ht ↦ (hα t ht).ne')
    hαd hβ hdα hdβ
  have hα_c2 : ContDiffOn ℝ 2 α I := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
    refine ⟨fun t ht ↦ (hαd t ht).differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
    refine ⟨fun t ht ↦ ?_, by simp, ?_⟩
    · have hd : HasDerivAt (deriv α) (-ω t ^ 2 * α t + ħ ^ 2 / (4 * m ^ 2 * α t ^ 3)) t := by
        have hev : deriv α =ᶠ[𝓝 t] fun s ↦ β s / m :=
          Eventually.mono (hI_open.mem_nhds ht) fun s hs ↦ hdα s hs
        refine ((hβ t ht).hasDerivAt.div_const m |>.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [hdβ t ht]; field_simp [hm.ne', (hα t ht).ne']
      exact hd.differentiableAt.differentiableWithinAt
    · rw [contDiffOn_zero]
      have hα_cont : ContinuousOn α I := fun t ht ↦ (hαd t ht).continuousAt.continuousWithinAt
      have heq : Set.EqOn (deriv (deriv α))
          (fun t ↦ -(ω t ^ 2 * α t) + ħ ^ 2 / (4 * m ^ 2 * α t ^ 3)) I := fun t ht ↦ by
        have h := (herm t ht).2.2.2; dsimp only at h
        have h' : deriv (deriv α) t =
            -(ω t ^ 2 * α t) + (ħ / (2 * m)) ^ 2 * α t ^ (-3 : ℤ) := by linarith
        rw [h', zpow_neg, zpow_ofNat]; field_simp [hm.ne', (hα t ht).ne']; ring
      refine ContinuousOn.congr ((((hω.fun_pow 2).fun_mul hα_cont).neg).fun_add
        (((continuousOn_const (c := ħ ^ 2)).fun_mul
          (((hα_cont.fun_pow 3).const_mul (4 * m ^ 2)).inv₀ fun t ht ↦ by
            have := hα t ht; positivity)).congr fun t _ ↦ by
          simp only [Pi.inv_apply, div_eq_mul_inv])) fun t ht ↦ heq ht
  obtain ⟨hJ_open, hJ_conv, hτ_mono, hτ_c3, hdτ, hω_τ, τ_inv, hbij, hleft, hright, hequiv⟩ :=
    synchroClock_autonomisation hI_open hI_conv ht₀ hα_c2 hα herm
  refine ⟨fun t ht ↦ ⟨by
      rw [hψ t ht]
      exact schrodingerFieldHam_gaussianWavepacket hħ.ne' m (ω t) (γ t) (q t) (p t)
        (hα t ht) (β t),
      (hasDerivAt_doubledTrajectory_iff_gaussianODE hm.ne' ω q p α β (hα t ht).ne'
        (hq t ht) (hp t ht) (hαd t ht) (hβ t ht)).mpr ⟨hdq t ht, hdp t ht, hdα t ht, hdβ t ht⟩⟩,
    hhill, herm, fun t ↦ synchroClock_eq_integral_gaussianWidthA_re ħ α β t₀ t,
    ⟨hJ_open, hJ_conv, hτ_mono, hτ_c3, hdτ, hω_τ, τ_inv, hbij, hleft, hright,
      (hequiv q).mpr hhill⟩,
    fun t ht ↦ ?_⟩
  · refine ⟨by
        rw [hψ t ht]
        exact uncertaintyCasimir_ge_hbar_sq_div_four ħ _
          (normSqIntegral_gaussianWavepacket_normalized ħ (γ t) (q t) (p t) (α t) (β t)
            (hα t ht)),
      ?_, by
        rw [hψ t ht]
        exact uncertaintyCasimir_eq_ermakovInvariant_gaussian hħ.ne' hm.ne' (hα t ht) (hdq t ht)
          (hdα t ht)⟩
    have hconst : ∀ s ∈ I, HasDerivAt (fun r ↦ uncertaintyCasimir ħ (ψ r)) 0 s :=
      fun s hs ↦ hasDerivAt_uncertaintyCasimir_zero_of_gaussian_of_eqOn hħ hm hI_open hα hq hp
        hαd hβ hγ hψ hsol hs
    exact hI_open.is_const_of_deriv_eq_zero hI_conv.isPreconnected
      (fun s hs ↦ (hconst s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hconst s hs).deriv) ht ht₀

/-- Non-vacuous expanding free-particle witness (`ħ = 2, m = 1, ω = 0, q = 1, α(t) = √(1 + t²)`)
satisfying all hypotheses of `quantum_uncertainty_intrinsic_clock_bridge` globally on `ℝ`, with
synchronizing clock `synchroClock α 0 = Real.arctan` and constant Casimir `uncertaintyCasimir = 2`.
-/
theorem quantum_uncertainty_intrinsic_clock_witness :
    let ħ : ℝ := 2; let m : ℝ := 1; let ω : ℝ → ℝ := fun _ ↦ 0
    let q : ℝ → ℝ := fun _ ↦ 1; let p : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t ^ 2)
    let β : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
    let γ : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.arctan t
    let hα : ∀ t : ℝ, 0 < α t := fun t ↦ Real.sqrt_pos.mpr (by positivity)
    let ψ : ℝ → 𝓢(ℝ, ℂ) := fun t ↦
      gaussianWavepacket ħ (gaussianNormFactor (α t)) (γ t) (q t) (p t) (α t) (β t) (hα t)
    IsSchrodingerSolOn ħ m ω (fun t x ↦ ψ t x) Set.univ ∧
      (∀ t : ℝ, synchroClock α 0 t = Real.arctan t) ∧
      (∀ t : ℝ, uncertaintyCasimir ħ (ψ t) = 2) ∧
      (∀ t : ℝ, ODE.ermakovInvariant ((ħ / (2 * m)) ^ 2) q (deriv q) α (deriv α) t = 1) := by
  intro ħ m ω q p α β γ hα ψ
  have hα_pos_sq (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have hαd (t : ℝ) : HasDerivAt α (t / α t) t := by
    have hsq := ((hasDerivAt_id' t).fun_pow 2 |>.const_add 1).sqrt (hα_pos_sq t).ne'
    refine hsq.congr_deriv ?_; dsimp only [α]; ring
  have hβd (t : ℝ) : HasDerivAt β ((α t) ^ (-3 : ℤ)) t := by
    have hnum := hasDerivAt_id' t
    have hden := hαd t
    have hdiv := hnum.div hden (hα t).ne'
    refine hdiv.congr_deriv ?_
    have hsq : α t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hα_pos_sq t).le
    rw [zpow_neg, zpow_ofNat]
    field_simp [(hα t).ne']; linear_combination hsq
  have hγd (t : ℝ) : HasDerivAt γ (-(1 / (2 * (1 + t ^ 2)))) t := by
    refine ((Real.hasDerivAt_arctan t).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
    have : 1 + t ^ 2 ≠ 0 := (hα_pos_sq t).ne'
    field_simp
  have hsol : IsSchrodingerSolOn ħ m ω (fun t x ↦ ψ t x) Set.univ := by
    rw [isSchrodingerSolOn_gaussianWavepacket_iff (by norm_num) (by norm_num)
      (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
      (fun t _ ↦ (hαd t).differentiableAt) (fun t _ ↦ (hβd t).differentiableAt)
      (fun t _ ↦ (hγd t).differentiableAt) hα]
    intro t _
    have hsq : α t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hα_pos_sq t).le
    refine ⟨by simp [deriv_const'],
      by dsimp only [ω, m]; simp [deriv_const'],
      by rw [(hαd t).deriv]; dsimp only [β, m]; ring, ?_, ?_⟩
    · rw [(hβd t).deriv, zpow_neg, zpow_ofNat]; dsimp only [m, ω, ħ]
      field_simp [(hα t).ne']; ring
    · rw [(hγd t).deriv, ← hsq]; dsimp only [p, q, m, ω, ħ]; field_simp [(hα t).ne']; ring
  have harctan : ∀ t : ℝ, synchroClock α 0 t = Real.arctan t := by
    have hsub := synchroClock_sqrt_one_add_sq_witness
    exact hsub.2.1
  have hcas (t : ℝ) : uncertaintyCasimir ħ (ψ t) = 2 := by
    rw [uncertaintyCasimir_gaussianWavepacket (by norm_num : ħ ≠ 0)]
    have hsq : α t ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hα_pos_sq t).le
    dsimp only [q, p, β, ħ]
    calc (α t * 0 - t / α t * 1) ^ 2 + 2 ^ 2 * 1 ^ 2 / (4 * α t ^ 2) + 2 ^ 2 / 4
        = (t ^ 2 + 1) / α t ^ 2 + 1 := by field_simp [(hα t).ne']; ring
      _ = α t ^ 2 / α t ^ 2 + 1 := by rw [add_comm (t ^ 2) 1, ← hsq]
      _ = 2 := by rw [div_self (pow_ne_zero 2 (hα t).ne')]; norm_num
  have herm (t : ℝ) : ODE.ermakovInvariant ((ħ / (2 * m)) ^ 2) q (deriv q) α (deriv α) t = 1 := by
    have hq' : deriv q t = p t / m := by dsimp only [q, p]; simp [deriv_const']
    have hα' : deriv α t = β t / m := by rw [(hαd t).deriv]; dsimp only [β, m]; ring
    have heq := uncertaintyCasimir_eq_ermakovInvariant_gaussian (by norm_num : ħ ≠ 0)
      (by norm_num : m ≠ 0) (γ := γ) (hα t) hq' hα'
    dsimp only [ψ] at hcas
    rw [hcas t] at heq; dsimp only [ħ, m] at heq ⊢; linarith
  exact ⟨hsol, harctan, hcas, herm⟩

end Papers.arxiv_2212_09442
