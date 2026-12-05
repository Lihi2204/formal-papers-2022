module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_09386.BosonicMode
public import Papers.arxiv_2208_09386.FisherInfo

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optical Displacement Estimation: Photon-Number Bound, Coherent States, and Fock States

This module formalizes the first part of Section 2 of Górecki–Riccardi–Maccone, *Quantum metrology
of noisy spreading channels* (`arXiv:2208.09386`, `main.tex`), on
top of the single-mode bosonic oscillator (`BosonicMode`):

* Pure-state displacement QFI `dispPureQFI ψ φ = 4 (⟨G(φ)²⟩ - ⟨G(φ)⟩²)`, its invariance under
  `D(α, φ)` (`dispPureQFI_displacementOp`; `main.tex:352–353`), and the universal photon-number
  bound `F̄_Q(ψ) ≤ 8 (⟨a† a⟩ + 1/2)` (`dispAvgQFI_le_photonBound`; `main.tex:354–362`).
* Exact coherent-state overlap `|⟨β | D(α, φ) | β⟩|² = |⟨0 | D(α, φ) | 0⟩|² = e^{-α²}`
  (`coherent_displacement_overlap_sq`; `main.tex:440–443`), mean photon number `‖β‖²`, and
  constant QFI `4` independent of energy (`dispPureQFI_coherent`, `dispAvgQFI_coherent`;
  `main.tex:450–465`).
* Standard Laguerre polynomial `laguerrePoly N`, exact Fock-state overlap
  `|⟨N | D(α, φ) | N⟩|² = e^{-α²} (L_N(α²))²` (`fock_displacement_overlap_sq`; `main.tex:394–397`),
  saturation of the photon-number bound `F̄_Q(|N⟩) = 8(N + 1/2)` (`dispAvgQFI_fock`;
  `main.tex:364–366`), asymptotic self-projection optimality (`fock_selfProjection_isBigO`), and
  existence of zero-overlap points and non-monotonicity for every `N ≥ 1`
  (`fock_overlap_has_zero_and_not_antitone`; `main.tex:401–408`).
-/

public section

namespace Papers.arxiv_2208_09386

open MeasureTheory SchwartzMap ContinuousLinearMap Polynomial Complex Filter Asymptotics
open scoped SchwartzMap Real Topology

/-! ### Bosonic expectations, displacement QFI, and photon-number bound (`main.tex:350–362`) -/

/-- Expectation value `Re ⟨ψ | A | ψ⟩` of a continuous linear operator `A` on `𝓢(ℝ, ℂ)`. -/
noncomputable def bosonicExpect (A : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  (schwartzInner ψ (A ψ)).re

/-- Real-part inner-product formula for `bosonicExpect`. -/
theorem bosonicExpect_eq_re (A : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (ψ : 𝓢(ℝ, ℂ)) :
    bosonicExpect A ψ = (schwartzInner ψ (A ψ)).re := by rfl

/-- Mean photon number `⟨ψ | a† a | ψ⟩` of a Schwartz state `ψ`. -/
noncomputable def bosonicMeanPhoton (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  bosonicExpect numberCLM ψ

/-- Expectation formula for `bosonicMeanPhoton`. -/
theorem bosonicMeanPhoton_eq_expect (ψ : 𝓢(ℝ, ℂ)) :
    bosonicMeanPhoton ψ = bosonicExpect numberCLM ψ := by rfl

/-- Mean photon number is always nonnegative (`⟨ψ | a† a | ψ⟩ = ‖a ψ‖² ≥ 0`). -/
theorem bosonicMeanPhoton_nonneg (ψ : 𝓢(ℝ, ℂ)) : 0 ≤ bosonicMeanPhoton ψ := by
  unfold bosonicMeanPhoton bosonicExpect
  rw [schwartzInner_numberCLM]
  exact schwartzInner_self_nonneg _

/-- Pure-state QFI for displacement in direction `φ`:
`F_Q(|ψ_α^φ⟩) = 4 (⟨ψ | G(φ)² | ψ⟩ - ⟨ψ | G(φ) | ψ⟩²)` (`main.tex:352–353`). -/
noncomputable def dispPureQFI (ψ : 𝓢(ℝ, ℂ)) (φ : ℝ) : ℝ :=
  4 * (bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ -
    (bosonicExpect (dispGenerator φ) ψ) ^ 2)

/-- Variance formula for `dispPureQFI`. -/
theorem dispPureQFI_eq_four_mul_var (ψ : 𝓢(ℝ, ℂ)) (φ : ℝ) :
    dispPureQFI ψ φ = 4 * (bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ -
      (bosonicExpect (dispGenerator φ) ψ) ^ 2) := by rfl

/-- Phase-averaged displacement QFI `F̄_Q(ψ) = (2π)⁻¹ ∫_0^{2π} F_Q(|ψ_α^φ⟩) dφ`
(`main.tex:361`). -/
noncomputable def dispAvgQFI (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), dispPureQFI ψ φ

/-- Integral formula for `dispAvgQFI`. -/
theorem dispAvgQFI_eq_integral (ψ : 𝓢(ℝ, ℂ)) :
    dispAvgQFI ψ = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), dispPureQFI ψ φ := by rfl

/-- **Invariance of displacement QFI under `D(α, φ)`** (`main.tex:352–353`):
acting with `D(α, φ)` does not change the variance of `G(φ)`. -/
theorem dispPureQFI_displacementOp (α φ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    dispPureQFI (displacementOp α φ ψ) φ = dispPureQFI ψ φ := by
  unfold dispPureQFI bosonicExpect
  have h1 : schwartzInner (displacementOp α φ ψ) (dispGenerator φ (displacementOp α φ ψ)) =
      schwartzInner ψ (dispGenerator φ ψ) := by
    rw [dispGenerator_displacementOp]
    exact schwartzInner_displacementOp α φ _ _
  have h2 : schwartzInner (displacementOp α φ ψ)
        (((dispGenerator φ).comp (dispGenerator φ)) (displacementOp α φ ψ)) =
      schwartzInner ψ (((dispGenerator φ).comp (dispGenerator φ)) ψ) := by
    simp only [comp_apply, dispGenerator_displacementOp]
    exact schwartzInner_displacementOp α φ _ _
  rw [h1, h2]

/-- Explicit expansion of `4 ⟨ψ | G(φ)² | ψ⟩` (`main.tex:355–356`). -/
theorem four_mul_bosonicExpect_dispGenerator_sq (ψ : 𝓢(ℝ, ℂ)) (φ : ℝ) :
    4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ =
      4 * (-(Complex.exp (2 * Complex.I * φ) *
            schwartzInner ψ (creationCLM (creationCLM ψ))).re -
          (Complex.exp (-(2 * Complex.I * φ)) *
            schwartzInner ψ (annihilationCLM (annihilationCLM ψ))).re +
          2 * bosonicMeanPhoton ψ + (schwartzInner ψ ψ).re) := by
  unfold bosonicMeanPhoton bosonicExpect
  rw [dispGenerator_sq]
  simp only [add_apply, sub_apply, smul_apply, id_apply, comp_apply,
    schwartzInner_add_right, schwartzInner_sub_right, schwartzInner_smul_right]
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, zero_mul, sub_zero]
  ring

/-- Upper bound `F_Q(|ψ_α^φ⟩) ≤ 4 ⟨ψ | G(φ)² | ψ⟩` (`main.tex:354`). -/
theorem dispPureQFI_le_four_mul_expect_sq (ψ : 𝓢(ℝ, ℂ)) (φ : ℝ) :
    dispPureQFI ψ φ ≤ 4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ := by
  unfold dispPureQFI
  nlinarith [sq_nonneg (bosonicExpect (dispGenerator φ) ψ)]

/-- Helper: `∫_0^{2π} (e^{± 2 i φ} * c).re dφ = 0` for any `c : ℂ`. -/
private lemma integral_exp_two_mul_I_mul_re (s : ℝ) (hs : s = 2 ∨ s = -2) (c : ℂ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), (Complex.exp ((s : ℂ) * Complex.I * φ) * c).re = 0 := by
  have h4sin : Real.sin (2 * (2 * Real.pi)) = 0 := by
    simpa [show (2 : ℝ) * (2 * Real.pi) = (4 : ℕ) * Real.pi by ring] using Real.sin_nat_mul_pi 4
  have h4cos : Real.cos (2 * (2 * Real.pi)) = 1 := by
    simp [show (2 : ℝ) * (2 * Real.pi) = (2 : ℕ) * (2 * Real.pi) by ring]
  have hcos : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (s * φ) = 0 := by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have h := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hs0
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [h, mul_zero, integral_cos, Real.sin_zero, sub_zero]
    rcases hs with rfl | rfl
    · simp [h4sin]
    · rw [neg_mul, Real.sin_neg, h4sin]; simp
  have hsin : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin (s * φ) = 0 := by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have h := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u) hs0
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [h, mul_zero, integral_sin, Real.cos_zero]
    rcases hs with rfl | rfl
    · simp [h4cos]
    · rw [neg_mul, Real.cos_neg, h4cos]; simp
  have hpt (φ : ℝ) :
      (Complex.exp ((s : ℂ) * Complex.I * φ) * c).re =
        Real.cos (s * φ) * c.re - Real.sin (s * φ) * c.im := by
    have he : Complex.exp ((s : ℂ) * Complex.I * φ) =
        (Real.cos (s * φ) : ℂ) + (Real.sin (s * φ) : ℂ) * Complex.I := by
      rw [show (s : ℂ) * Complex.I * (φ : ℂ) = ((s * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [he]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hcos, hsin]
  ring

/-- Helper: `φ ↦ dispPureQFI ψ φ` is continuous. -/
theorem continuous_dispPureQFI (ψ : 𝓢(ℝ, ℂ)) : Continuous (dispPureQFI ψ) := by
  have h1 : Continuous (fun φ ↦ bosonicExpect (dispGenerator φ) ψ) := by
    have heq : (fun φ : ℝ ↦ bosonicExpect (dispGenerator φ) ψ) = fun φ : ℝ ↦
        ((-Complex.I) * (Complex.exp (Complex.I * φ) * schwartzInner ψ (creationCLM ψ) -
          Complex.exp (-Complex.I * φ) * schwartzInner ψ (annihilationCLM ψ))).re := by
      funext φ
      unfold bosonicExpect
      rw [dispGenerator_eq, schwartzInner_smul_right, schwartzInner_sub_right,
        schwartzInner_smul_right, schwartzInner_smul_right]
    rw [heq]
    fun_prop
  have h2 :
      Continuous (fun φ ↦ 4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ) := by
    simp_rw [four_mul_bosonicExpect_dispGenerator_sq]
    fun_prop
  have hfun : dispPureQFI ψ = fun φ ↦
      4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ -
        4 * (bosonicExpect (dispGenerator φ) ψ) ^ 2 := by
    funext φ; unfold dispPureQFI; ring
  rw [hfun]
  exact h2.sub (continuous_const.mul (h1.pow 2))

/-- **Universal photon-number upper bound on phase-averaged QFI** (`main.tex:359–362`):
for any normalized Schwartz state `ψ` (`⟪ψ | ψ⟫ = 1`),
`F̄_Q(ψ) = (2π)⁻¹ ∫_0^{2π} F_Q(|ψ_α^φ⟩) dφ ≤ 8 (⟨ψ | a† a | ψ⟩ + 1/2)`. -/
theorem dispAvgQFI_le_photonBound {ψ : 𝓢(ℝ, ℂ)} (hψ : schwartzInner ψ ψ = 1) :
    dispAvgQFI ψ ≤ 8 * (bosonicMeanPhoton ψ + 1 / 2) := by
  unfold dispAvgQFI
  have hint_l : IntervalIntegrable (dispPureQFI ψ) volume 0 (2 * Real.pi) :=
    (continuous_dispPureQFI ψ).intervalIntegrable _ _
  have hcont_r :
      Continuous (fun φ ↦ 4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ) := by
    simp_rw [four_mul_bosonicExpect_dispGenerator_sq]; fun_prop
  have hint_r : IntervalIntegrable
      (fun φ ↦ 4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ)
      volume 0 (2 * Real.pi) := hcont_r.intervalIntegrable _ _
  have hmono : ∫ φ in (0 : ℝ)..(2 * Real.pi), dispPureQFI ψ φ ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ :=
    intervalIntegral.integral_mono_on (by positivity) hint_l hint_r fun φ _ ↦
      dispPureQFI_le_four_mul_expect_sq ψ φ
  have hval : ∫ φ in (0 : ℝ)..(2 * Real.pi),
      4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) ψ =
      (2 * Real.pi) * (8 * (bosonicMeanPhoton ψ + 1 / 2)) := by
    simp_rw [four_mul_bosonicExpect_dispGenerator_sq, hψ, Complex.one_re]
    rw [intervalIntegral.integral_const_mul]
    set c₁ := schwartzInner ψ (creationCLM (creationCLM ψ))
    set c₂ := schwartzInner ψ (annihilationCLM (annihilationCLM ψ))
    have hi1 : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (2 * Complex.I * φ) * c₁).re = 0 := by
      simpa using integral_exp_two_mul_I_mul_re 2 (Or.inl rfl) c₁
    have hi2 : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-(2 * Complex.I * φ)) * c₂).re = 0 := by
      have heq : (fun φ : ℝ ↦ (Complex.exp (-(2 * Complex.I * φ)) * c₂).re) =
          fun φ : ℝ ↦ (Complex.exp (((-2 : ℝ) : ℂ) * Complex.I * φ) * c₂).re := by
        funext φ
        congr 1; congr 1; congr 1
        push_cast; ring
      rw [heq]
      exact integral_exp_two_mul_I_mul_re (-2) (Or.inr rfl) c₂
    have hc1 : IntervalIntegrable (fun φ : ℝ ↦ -(Complex.exp (2 * Complex.I * φ) * c₁).re)
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun φ : ℝ ↦ (Complex.exp (-(2 * Complex.I * φ)) * c₂).re)
        volume 0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hc3 : IntervalIntegrable (fun _ : ℝ ↦ 2 * bosonicMeanPhoton ψ)
        volume 0 (2 * Real.pi) := intervalIntegrable_const
    have hc4 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_add ((hc1.sub hc2).add hc3) hc4,
      intervalIntegral.integral_add (hc1.sub hc2) hc3,
      intervalIntegral.integral_sub hc1 hc2,
      intervalIntegral.integral_neg, hi1, hi2]
    simp only [neg_zero, sub_zero, zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  rw [hval] at hmono
  have hpi : 0 < 2 * Real.pi := by positivity
  calc
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), dispPureQFI ψ φ
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (8 * (bosonicMeanPhoton ψ + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = 8 * (bosonicMeanPhoton ψ + 1 / 2) := inv_mul_cancel_left₀ hpi.ne' _

/-! ### Coherent state overlaps and QFI (`main.tex:437–465`) -/

/-- Exact vacuum-to-coherent overlap `⟨0 | z⟩ = e^{-‖z‖² / 2}` (`main.tex:441`). -/
theorem schwartzInner_vacuum_coherent (z : ℂ) :
    schwartzInner (fockSchwartz 0) (coherentSchwartz z) =
      Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) := by
  rw [schwartzInner_eq_integral]
  set u := z.re
  set v := z.im
  have hnorm_sq : ‖z‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [u, v, sq]
  -- Simplify the integrand `star (ψ_0 x) * (D(z) ψ_0 x)`.
  have hint_pt (x : ℝ) :
      star (fockSchwartz 0 x) * coherentSchwartz z x =
        ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2 / 2)) : ℝ) *
          Complex.exp (-((x - u / Real.sqrt 2 : ℝ) : ℂ) ^ 2 +
            Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * ((x - u / Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [coherentSchwartz_eq]
    simp only [displacementSchwartz_apply, fockSchwartz_apply,
      TauCeti.hermiteFunction_zero, Complex.star_def, Complex.conj_ofReal]
    have hsqrt_pi : (Real.sqrt (Real.sqrt Real.pi) : ℂ) * (Real.sqrt (Real.sqrt Real.pi) : ℂ) =
        (Real.sqrt Real.pi : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg Real.pi)
    have hsqrt_pi_ne : (Real.sqrt (Real.sqrt Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    have hsqrt2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_ne : (Real.sqrt 2 : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hre_exp :
        -(x ^ 2 / 2) + -((x - Real.sqrt 2 * u) ^ 2 / 2) =
          -(u ^ 2 / 2) + -(x - u / Real.sqrt 2) ^ 2 := by
      have h1 : (x - Real.sqrt 2 * u) ^ 2 = x ^ 2 - 2 * Real.sqrt 2 * u * x + 2 * u ^ 2 := by
        linear_combination u ^ 2 * hsqrt2
      have h2 : (x - u / Real.sqrt 2) ^ 2 = x ^ 2 - Real.sqrt 2 * u * x + u ^ 2 / 2 := by
        have hdiv : 2 * (u / Real.sqrt 2) = Real.sqrt 2 * u := by
          field_simp [hsqrt2_ne]
          linear_combination -u * hsqrt2
        have hsq : (u / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := by rw [div_pow, hsqrt2]
        linear_combination -x * hdiv + hsq
      rw [h1, h2]
      ring
    have him_exp :
        -Complex.I * ((u * v : ℝ) : ℂ) +
          Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (x : ℂ) =
        Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * ((x - u / Real.sqrt 2 : ℝ) : ℂ) := by
      push_cast
      have hs2c : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hsqrt2_ne
      field_simp [hs2c]
      ring
    calc
      ((Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ((u * v : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (x : ℂ)) *
            ((Real.exp (-((x - Real.sqrt 2 * u) ^ 2 / 2)) /
              Real.sqrt (Real.sqrt Real.pi) : ℝ) : ℂ))
        = ((Real.sqrt Real.pi : ℂ)⁻¹) *
            (Complex.exp ((-(x ^ 2 / 2) : ℝ) : ℂ) *
              Complex.exp ((-((x - Real.sqrt 2 * u) ^ 2 / 2) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * ((u * v : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (x : ℂ))) := by
            simp only [Complex.ofReal_div, Complex.ofReal_exp]
            field_simp [hsqrt_pi_ne]
            rw [← hsqrt_pi]
            ring
      _ = ((Real.sqrt Real.pi : ℂ)⁻¹) *
            Complex.exp ((-(u ^ 2 / 2) + -(x - u / Real.sqrt 2) ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) *
              ((x - u / Real.sqrt 2 : ℝ) : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.ofReal_add, hre_exp, ← Complex.exp_add, him_exp]
      _ = _ := by
            push_cast
            rw [Complex.exp_add, Complex.exp_add]
            ring
  simp_rw [hint_pt]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2 +
      Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (y : ℂ))) (u / Real.sqrt 2)]
  -- Evaluate the Gaussian Fourier integral directly via `fourierIntegral_gaussian`.
  have hgauss :
      ∫ y : ℝ, Complex.exp (-(y : ℂ) ^ 2 + Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (y : ℂ)) =
        (Real.sqrt Real.pi : ℂ) * Complex.exp (-(v ^ 2 / 2 : ℝ)) := by
    have hfg := fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) ((Real.sqrt 2 * v : ℝ) : ℂ)
    have hmatch : (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2 +
        Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (y : ℂ))) =
        fun y : ℝ ↦ Complex.exp (Complex.I * ((Real.sqrt 2 * v : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2) := by
      funext y
      rw [← Complex.exp_add]
      congr 1; ring
    have hconst : ((Real.pi : ℂ) / (1 : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt Real.pi : ℂ) := by
      rw [div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      push_cast; rfl
    have hexp : -(((Real.sqrt 2 * v : ℝ) : ℂ) ^ 2) / (4 * (1 : ℂ)) = ((-(v ^ 2 / 2 : ℝ)) : ℂ) := by
      have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      push_cast
      rw [mul_pow, hs2]
      ring
    rw [hmatch, hfg, hconst, hexp]
  rw [hgauss, hnorm_sq]
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast
  have hrearr : (Real.sqrt Real.pi : ℂ)⁻¹ * Complex.exp (-((u : ℂ) ^ 2 / 2)) *
      ((Real.sqrt Real.pi : ℂ) * Complex.exp (-((v : ℂ) ^ 2 / 2))) =
      ((Real.sqrt Real.pi : ℂ)⁻¹ * (Real.sqrt Real.pi : ℂ)) *
        (Complex.exp (-((u : ℂ) ^ 2 / 2)) * Complex.exp (-((v : ℂ) ^ 2 / 2))) := by ring
  rw [hrearr, inv_mul_cancel₀ hsp, one_mul, ← Complex.exp_add]
  congr 1
  ring

/-- **Coherent-state overlap invariance** (`main.tex:440–443`):
`|⟨β | D(α, φ) | β⟩|² = |⟨0 | D(α, φ) | 0⟩|² = e^{-α²}` for every coherent state `|β⟩`. -/
theorem coherent_displacement_overlap_sq (β : ℂ) (α φ : ℝ) :
    ‖schwartzInner (coherentSchwartz β) (displacementOp α φ (coherentSchwartz β))‖ ^ 2 =
      Real.exp (-α ^ 2) := by
  let z : ℂ := (α : ℂ) * Complex.exp (Complex.I * φ)
  have hz_norm : ‖z‖ ^ 2 = α ^ 2 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  rw [coherentSchwartz_eq, displacementOp_eq]
  rw [schwartzInner_displacement_left, displacementSchwartz_comp, schwartzInner_smul_right,
    displacementSchwartz_comp, schwartzInner_smul_right]
  have hsum : (-β + z) + β = z := by ring
  rw [hsum, ← coherentSchwartz_eq z, schwartzInner_vacuum_coherent, hz_norm]
  have hunit (a b : ℂ) : ‖Complex.exp ((a * star b - star a * b) / 2)‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : ((a * star b - star a * b) / 2).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [norm_mul, norm_mul, hunit, hunit, one_mul, one_mul, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Coherent-state overlap equals vacuum overlap (`main.tex:441`). -/
theorem coherent_overlap_eq_vacuum_overlap (β : ℂ) (α φ : ℝ) :
    ‖schwartzInner (coherentSchwartz β) (displacementOp α φ (coherentSchwartz β))‖ ^ 2 =
      ‖schwartzInner (fockSchwartz 0) (displacementOp α φ (fockSchwartz 0))‖ ^ 2 := by
  have h0 : coherentSchwartz 0 = fockSchwartz 0 := by
    rw [coherentSchwartz_eq, displacementSchwartz_zero, id_apply]
  rw [coherent_displacement_overlap_sq β α φ, ← h0, coherent_displacement_overlap_sq 0 α φ]

/-- Mean photon number of a coherent state `|β⟩`: `⟨β | a† a | β⟩ = ‖β‖²` (`main.tex:438`). -/
theorem bosonicMeanPhoton_coherent (β : ℂ) :
    bosonicMeanPhoton (coherentSchwartz β) = ‖β‖ ^ 2 := by
  unfold bosonicMeanPhoton bosonicExpect
  rw [schwartzInner_numberCLM, annihilationCLM_coherentSchwartz, schwartzInner_smul_left,
    schwartzInner_smul_right, schwartzInner_coherent_self, mul_one, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **Coherent-state QFI is constant `4` regardless of energy `‖β‖²`** (`main.tex:450–453`):
`F_Q(D(α, φ) |β⟩) = 4` for all `β ∈ ℂ` and `φ ∈ ℝ`. -/
theorem dispPureQFI_coherent (β : ℂ) (φ : ℝ) :
    dispPureQFI (coherentSchwartz β) φ = 4 := by
  have ha : schwartzInner (coherentSchwartz β) (annihilationCLM (coherentSchwartz β)) = β := by
    rw [annihilationCLM_coherentSchwartz, schwartzInner_smul_right, schwartzInner_coherent_self,
      mul_one]
  have ha_dag :
      schwartzInner (coherentSchwartz β) (creationCLM (coherentSchwartz β)) = star β := by
    rw [← schwartzInner_annihilation_left, annihilationCLM_coherentSchwartz,
      schwartzInner_smul_left, schwartzInner_coherent_self, mul_one]
  have ha2 : schwartzInner (coherentSchwartz β)
      (annihilationCLM (annihilationCLM (coherentSchwartz β))) = β ^ 2 := by
    rw [annihilationCLM_coherentSchwartz, map_smul, annihilationCLM_coherentSchwartz,
      smul_smul, schwartzInner_smul_right, schwartzInner_coherent_self, mul_one, sq]
  have ha_dag2 : schwartzInner (coherentSchwartz β)
      (creationCLM (creationCLM (coherentSchwartz β))) = (star β) ^ 2 := by
    rw [← schwartzInner_annihilation_left, ← schwartzInner_annihilation_left,
      annihilationCLM_coherentSchwartz, map_smul, annihilationCLM_coherentSchwartz,
      smul_smul, schwartzInner_smul_left, schwartzInner_coherent_self, mul_one, star_mul', sq]
  have hG : bosonicExpect (dispGenerator φ) (coherentSchwartz β) =
      ((-Complex.I) * (Complex.exp (Complex.I * φ) * star β -
        Complex.exp (-Complex.I * φ) * β)).re := by
    unfold bosonicExpect
    rw [dispGenerator_eq, schwartzInner_smul_right, schwartzInner_sub_right,
      schwartzInner_smul_right, schwartzInner_smul_right, ha, ha_dag]
  set w : ℂ := Complex.exp (Complex.I * φ) * star β
  have hstar_w : star w = Complex.exp (-Complex.I * φ) * β := by
    dsimp only [w]
    rw [star_mul', star_star, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, mul_comm]
  have hG_simp : bosonicExpect (dispGenerator φ) (coherentSchwartz β) = 2 * w.im := by
    rw [hG, ← hstar_w]
    simp [Complex.mul_re, Complex.sub_im]
    ring
  have hG2_simp :
      4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) (coherentSchwartz β) =
      4 * (-(w ^ 2).re - (star w ^ 2).re + 2 * ‖w‖ ^ 2 + 1) := by
    rw [four_mul_bosonicExpect_dispGenerator_sq, ha2, ha_dag2, bosonicMeanPhoton_coherent,
      schwartzInner_coherent_self, Complex.one_re]
    have hw2 : w ^ 2 = Complex.exp (2 * Complex.I * φ) * (star β) ^ 2 := by
      dsimp only [w]; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hsw2 : (star w) ^ 2 = Complex.exp (-(2 * Complex.I * φ)) * β ^ 2 := by
      rw [hstar_w, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hwn : ‖w‖ ^ 2 = ‖β‖ ^ 2 := by
      dsimp only [w]
      rw [norm_mul, norm_star, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hw2, hsw2, hwn]
  have hre_sq : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re]
  have hre_star_sq : (star w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
    simp [sq, Complex.mul_re]
  have hwn_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsplit : dispPureQFI (coherentSchwartz β) φ =
      4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) (coherentSchwartz β) -
        4 * (bosonicExpect (dispGenerator φ) (coherentSchwartz β)) ^ 2 := by
    unfold dispPureQFI; ring
  rw [hsplit, hG2_simp, hG_simp, hre_sq, hre_star_sq, hwn_sq]
  ring

/-- Phase-averaged QFI of any coherent state `|β⟩` is `4` (`main.tex:456–460`). -/
theorem dispAvgQFI_coherent (β : ℂ) : dispAvgQFI (coherentSchwartz β) = 4 := by
  unfold dispAvgQFI
  simp_rw [dispPureQFI_coherent]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)]

/-! ### Fock states and Laguerre polynomials (`main.tex:364–366, 394–408`) -/

/-- The `n`-th standard Laguerre polynomial `L_n(X) = ∑_{k=0}^n \binom{n}{k} (-X)^k / k!`
(`main.tex:395–398`). -/
noncomputable def laguerrePoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k

/-- Evaluation formula for `laguerrePoly n`. -/
theorem laguerrePoly_eval (n : ℕ) (x : ℝ) :
    (laguerrePoly n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-x) ^ k / (k.factorial : ℝ) := by
  unfold laguerrePoly
  change (Polynomial.evalRingHom x) (∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [show (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; ring]
  ring

/-- `L_n(0) = 1`. -/
@[simp]
theorem laguerrePoly_eval_zero (n : ℕ) : (laguerrePoly n).eval 0 = 1 := by
  rw [laguerrePoly_eval, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

/-- `L_0(x) = 1`. -/
@[simp]
theorem laguerrePoly_zero_eval (x : ℝ) : (laguerrePoly 0).eval x = 1 := by
  simp [laguerrePoly_eval]

/-- `L_1(x) = 1 - x`. -/
theorem laguerrePoly_one_eval (x : ℝ) : (laguerrePoly 1).eval x = 1 - x := by
  simp [laguerrePoly_eval, Finset.sum_range_succ]
  ring

/-- Coherent-Fock overlap `⟨n | z⟩ = e^{-‖z‖²/2} z^n / √(n!)`. -/
theorem schwartzInner_fock_coherent (n : ℕ) (z : ℂ) :
    schwartzInner (fockSchwartz n) (coherentSchwartz z) =
      Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) * z ^ n / (Real.sqrt (n.factorial : ℝ) : ℂ) := by
  induction n with
  | zero =>
      simpa using schwartzInner_vacuum_coherent z
  | succ n ih =>
      have hcre : fockSchwartz (n + 1) =
          ((Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹) • creationCLM (fockSchwartz n) := by
        rw [creationCLM_fockSchwartz, smul_smul]
        have hs : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne'
        rw [inv_mul_cancel₀ hs, one_smul]
      rw [hcre, schwartzInner_smul_left, schwartzInner_creation_left,
        annihilationCLM_coherentSchwartz, schwartzInner_smul_right, ih]
      have hstar : star ((Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹) = (Real.sqrt ((n : ℝ) + 1) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hfac : (Real.sqrt (((n + 1).factorial : ℝ)) : ℂ) =
          (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt (n.factorial : ℝ) : ℂ) := by
        have h : Real.sqrt (((n + 1).factorial : ℝ)) =
            Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n.factorial : ℝ) := by
          rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]
          congr 1; push_cast; ring
        exact_mod_cast h
      rw [hstar, hfac, pow_succ]
      ring

/-- Iterated creation operator on vacuum: `(a†)^n |0⟩ = √(n!) |n⟩`. -/
private lemma iterate_creationCLM_vacuum (n : ℕ) :
    (creationCLM^[n]) (fockSchwartz 0) = (Real.sqrt (n.factorial : ℝ) : ℂ) • fockSchwartz n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, creationCLM_fockSchwartz, smul_smul]
      congr 1
      have h : Real.sqrt (n.factorial : ℝ) * Real.sqrt ((n : ℝ) + 1) =
          Real.sqrt (((n + 1).factorial : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), Nat.factorial_succ]
        congr 1; push_cast; ring
      exact_mod_cast h

/-- Binomial commutation of `D(z)` with `(a†)^n`:
`D(z) ((a†)^n f) = ∑_{k=0}^n \binom{n}{k} (-z̄)^{n-k} (a†)^k (D(z) f)`. -/
private lemma displacement_iterate_creationCLM (n : ℕ) (z : ℂ) (f : 𝓢(ℝ, ℂ)) :
    displacementSchwartz z ((creationCLM^[n]) f) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * (-star z) ^ (n - k)) •
          (creationCLM^[k]) (displacementSchwartz z f) := by
  have hstep (g : 𝓢(ℝ, ℂ)) :
      displacementSchwartz z (creationCLM g) =
        creationCLM (displacementSchwartz z g) + (-star z) • displacementSchwartz z g := by
    have h := creationCLM_displacement z g
    rw [map_add, map_smul] at h
    calc
      displacementSchwartz z (creationCLM g)
        = (displacementSchwartz z (creationCLM g) + star z • displacementSchwartz z g) +
            (-star z) • displacementSchwartz z g := by
            rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      _ = creationCLM (displacementSchwartz z g) + (-star z) • displacementSchwartz z g := by
            rw [← h]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih, map_sum, Finset.smul_sum]
      simp_rw [map_smul, smul_smul, ← Function.iterate_succ_apply' creationCLM]
      -- Pascal's identity shift:
      have h1 :
          ∑ k ∈ Finset.range (n + 1),
              ((n.choose k : ℂ) * (-star z) ^ (n - k)) •
                (creationCLM^[k + 1]) (displacementSchwartz z f) =
            ∑ k ∈ Finset.range (n + 2),
              (if k = 0 then (0 : ℂ) else (n.choose (k - 1) : ℂ) * (-star z) ^ (n + 1 - k)) •
                (creationCLM^[k]) (displacementSchwartz z f) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [ite_true, zero_smul, add_zero, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.add_sub_add_right]
      have h2 :
          ∑ k ∈ Finset.range (n + 1),
              ((-star z) * ((n.choose k : ℂ) * (-star z) ^ (n - k))) •
                (creationCLM^[k]) (displacementSchwartz z f) =
            ∑ k ∈ Finset.range (n + 2),
              (if k = n + 1 then (0 : ℂ) else (n.choose k : ℂ) * (-star z) ^ (n + 1 - k)) •
                (creationCLM^[k]) (displacementSchwartz z f) := by
        symm
        rw [Finset.sum_range_succ]
        simp only [ite_true, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne : k ≠ n + 1 := by omega
        simp only [hne, ite_false]
        congr 1
        have hsub : n + 1 - k = (n - k) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← add_smul]
      congr 1
      have hk_le : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rcases k with _ | k
      · simp
      · by_cases hkn : k = n
        · subst hkn; simp
        · have hklt : k < n := by omega
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
            show k + 1 ≠ n + 1 by omega, Nat.choose_succ_succ]
          push_cast
          ring

/-- Inner product with `(a†)^k` on the right shifts Fock index down by `k`:
`⟪fockSchwartz n, (a†)^k g⟫ = √(n! / (n - k)!) ⟪fockSchwartz (n - k), g⟫` for `k ≤ n`. -/
private lemma schwartzInner_fock_iterate_creationCLM {n k : ℕ} (hk : k ≤ n) (g : 𝓢(ℝ, ℂ)) :
    schwartzInner (fockSchwartz n) ((creationCLM^[k]) g) =
      (Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) : ℂ) *
        schwartzInner (fockSchwartz (n - k)) g := by
  induction k generalizing n with
  | zero =>
      simp only [Nat.sub_zero, Function.iterate_zero, id_eq]
      have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [div_self hne, Real.sqrt_one, Complex.ofReal_one, one_mul]
  | succ k ih =>
      have hn1 : 1 ≤ n := by omega
      have hkn : k ≤ n - 1 := by omega
      rw [Function.iterate_succ_apply', ← schwartzInner_annihilation_left,
        annihilationCLM_fockSchwartz, schwartzInner_smul_left, ih hkn]
      have hstar : star (Real.sqrt (n : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hstar, ← mul_assoc, Nat.sub_sub, add_comm 1 k]
      congr 1
      have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
        rw [add_comm 1 m, Nat.factorial_succ, Nat.add_sub_cancel]
        push_cast; ring
      have hsqrt : Real.sqrt (n : ℝ) *
          Real.sqrt (((n - 1).factorial : ℝ) / ((n - (k + 1)).factorial : ℝ)) =
          Real.sqrt ((n.factorial : ℝ) / ((n - (k + 1)).factorial : ℝ)) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg n), mul_div_assoc', ← hfac]
      exact_mod_cast hsqrt

/-- **Fock-state displacement amplitude**:
`⟨n | D(z) | n⟩ = e^{-‖z‖² / 2} L_n(‖z‖²)` (`main.tex:395`). -/
theorem schwartzInner_fock_displacement (n : ℕ) (z : ℂ) :
    schwartzInner (fockSchwartz n) (displacementSchwartz z (fockSchwartz n)) =
      Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) * (((laguerrePoly n).eval (‖z‖ ^ 2) : ℝ) : ℂ) := by
  have hfn : fockSchwartz n = ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹) •
      (creationCLM^[n]) (fockSchwartz 0) := by
    rw [iterate_creationCLM_vacuum, smul_smul]
    have hs : (Real.sqrt (n.factorial : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    rw [inv_mul_cancel₀ hs, one_smul]
  conv_lhs => arg 2; arg 2; rw [hfn]
  rw [map_smul, displacement_iterate_creationCLM, schwartzInner_smul_right,
    schwartzInner_sum_right]
  rw [Finset.mul_sum, laguerrePoly_eval, Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect
    (fun m ↦ Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) *
      (((n.choose m : ℝ) * (-(‖z‖ ^ 2)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have href : n + 1 - 1 - k = n - k := by omega
  rw [href, schwartzInner_smul_right, schwartzInner_fock_iterate_creationCLM hkn,
    ← coherentSchwartz_eq z, schwartzInner_fock_coherent]
  have hprod_z : (-star z) ^ (n - k) * z ^ (n - k) = ((-(‖z‖ ^ 2) : ℝ) : ℂ) ^ (n - k) := by
    rw [← mul_pow]
    congr 1
    rw [neg_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_neg, Complex.ofReal_pow]
  have hchoose : n.choose (n - k) = n.choose k := Nat.choose_symm hkn
  have hsqrt_cancel :
      (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
        (Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) : ℂ) *
        (Real.sqrt (((n - k).factorial : ℝ)) : ℂ)⁻¹ =
      (((n - k).factorial : ℝ) : ℂ)⁻¹ := by
    have h1 : Real.sqrt (n.factorial : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne'
    have h2 : Real.sqrt (((n - k).factorial : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (n - k)))).ne'
    have hdiv : Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) =
        Real.sqrt (n.factorial : ℝ) / Real.sqrt (((n - k).factorial : ℝ)) :=
      Real.sqrt_div (Nat.cast_nonneg _) _
    have hsq : Real.sqrt (((n - k).factorial : ℝ)) ^ 2 =
        ((n - k).factorial : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hreal : (Real.sqrt (n.factorial : ℝ))⁻¹ *
        Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) *
        (Real.sqrt (((n - k).factorial : ℝ)))⁻¹ =
        (((n - k).factorial : ℝ))⁻¹ := by
      rw [hdiv]
      field_simp [h1, h2]
      exact hsq.symm
    exact_mod_cast hreal
  rw [hchoose]
  calc
    (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
        ((n.choose k : ℂ) * (-star z) ^ (n - k) *
          ((Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) : ℂ) *
            (Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) * z ^ (n - k) /
              (Real.sqrt (((n - k).factorial : ℝ)) : ℂ))))
      = Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) * (n.choose k : ℂ) *
          ((-star z) ^ (n - k) * z ^ (n - k)) *
          ((Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ *
            (Real.sqrt ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) : ℂ) *
            (Real.sqrt (((n - k).factorial : ℝ)) : ℂ)⁻¹) := by ring
    _ = Complex.exp (-(‖z‖ ^ 2 / 2 : ℝ)) *
          (((n.choose k : ℝ) * (-(‖z‖ ^ 2)) ^ (n - k) / ((n - k).factorial : ℝ) : ℝ) : ℂ) := by
          rw [hprod_z, hsqrt_cancel]
          push_cast
          ring

/-- **Fock-state overlap formula** (`main.tex:394–397`):
`|⟨N | D(α, φ) | N⟩|² = e^{-α²} (L_N(α²))²`, independent of `φ`. -/
theorem fock_displacement_overlap_sq (N : ℕ) (α φ : ℝ) :
    ‖schwartzInner (fockSchwartz N) (displacementOp α φ (fockSchwartz N))‖ ^ 2 =
      Real.exp (-α ^ 2) * ((laguerrePoly N).eval (α ^ 2)) ^ 2 := by
  rw [displacementOp_eq, schwartzInner_fock_displacement]
  have hz_norm : ‖(α : ℂ) * Complex.exp (Complex.I * φ)‖ ^ 2 = α ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  rw [hz_norm, norm_mul, mul_pow, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Complex.neg_re, Complex.ofReal_re]
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- Mean photon number of Fock state `|N⟩` is `N`. -/
theorem bosonicMeanPhoton_fock (N : ℕ) : bosonicMeanPhoton (fockSchwartz N) = N := by
  unfold bosonicMeanPhoton bosonicExpect
  rw [numberCLM_fockSchwartz, schwartzInner_smul_right, schwartzInner_fockSchwartz]
  simp

/-- **Fock state fixed-`φ` QFI**: `F_Q(D(α, φ) |N⟩) = 8 (N + 1/2)` for all `φ`
(`main.tex:364–366`). -/
theorem dispPureQFI_fock (N : ℕ) (φ : ℝ) :
    dispPureQFI (fockSchwartz N) φ = 8 * ((N : ℝ) + 1 / 2) := by
  have ha : schwartzInner (fockSchwartz N) (annihilationCLM (fockSchwartz N)) = 0 := by
    rw [annihilationCLM_fockSchwartz, schwartzInner_smul_right, schwartzInner_fockSchwartz]
    rcases N with _ | m
    · simp
    · simp
  have ha_dag : schwartzInner (fockSchwartz N) (creationCLM (fockSchwartz N)) = 0 := by
    rw [creationCLM_fockSchwartz, schwartzInner_smul_right, schwartzInner_fockSchwartz]
    simp
  have ha2 :
      schwartzInner (fockSchwartz N) (annihilationCLM (annihilationCLM (fockSchwartz N))) = 0 := by
    rw [annihilationCLM_fockSchwartz, map_smul, annihilationCLM_fockSchwartz, smul_smul,
      schwartzInner_smul_right, schwartzInner_fockSchwartz]
    rcases N with _ | _ | m
    · simp
    · simp
    · simp [show m + 1 + 1 ≠ m by omega]
  have ha_dag2 :
      schwartzInner (fockSchwartz N) (creationCLM (creationCLM (fockSchwartz N))) = 0 := by
    rw [creationCLM_fockSchwartz, map_smul, creationCLM_fockSchwartz, smul_smul,
      schwartzInner_smul_right, schwartzInner_fockSchwartz]
    simp [show N ≠ N + 1 + 1 by omega]
  have hG : bosonicExpect (dispGenerator φ) (fockSchwartz N) = 0 := by
    unfold bosonicExpect
    rw [dispGenerator_eq, schwartzInner_smul_right, schwartzInner_sub_right,
      schwartzInner_smul_right, schwartzInner_smul_right, ha, ha_dag]
    simp
  have hsplit : dispPureQFI (fockSchwartz N) φ =
      4 * bosonicExpect ((dispGenerator φ).comp (dispGenerator φ)) (fockSchwartz N) -
        4 * (bosonicExpect (dispGenerator φ) (fockSchwartz N)) ^ 2 := by
    unfold dispPureQFI; ring
  rw [hsplit, four_mul_bosonicExpect_dispGenerator_sq, ha2, ha_dag2, bosonicMeanPhoton_fock,
    schwartzInner_fockSchwartz, hG]
  simp
  ring

/-- **Fock states saturate the photon-number bound** (`main.tex:364–366`):
`F̄_Q(|N⟩) = 8 (N + 1/2)`. -/
theorem dispAvgQFI_fock (N : ℕ) : dispAvgQFI (fockSchwartz N) = 8 * ((N : ℝ) + 1 / 2) := by
  unfold dispAvgQFI
  simp_rw [dispPureQFI_fock]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)]

/-- Fock self-projection survival probability `p_{Fock, N}(α) = e^{-α²} (L_N(α²))²`. -/
noncomputable def fockOverlap (N : ℕ) (α : ℝ) : ℝ :=
  Real.exp (-α ^ 2) * ((laguerrePoly N).eval (α ^ 2)) ^ 2

/-- Smoothness of `x ↦ (laguerrePoly N).eval x`. -/
private lemma contDiff_laguerrePoly (N : ℕ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ (laguerrePoly N).eval x) := by
  have hfun : (fun x : ℝ ↦ (laguerrePoly N).eval x) =
      fun x ↦ ∑ k ∈ Finset.range (N + 1),
        ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k := by
    funext x
    rw [laguerrePoly_eval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; ring]
    ring
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)

/-- **Non-monotonicity and zero-overlap points of Fock states** (`main.tex:401–408`):
for every `N ≥ 1`, there exists `α₀ > 0` where `fockOverlap N α₀ = 0` and `α₁ > α₀` with
`fockOverlap N α₀ < fockOverlap N α₁` (so `fockOverlap N` is NOT monotone decreasing on
`[0, ∞)`). -/
theorem fock_overlap_has_zero_and_not_antitone {N : ℕ} (hN : 1 ≤ N) :
    ∃ α₀ > 0, fockOverlap N α₀ = 0 ∧ ∃ α₁ > α₀, fockOverlap N α₀ < fockOverlap N α₁ := by
  have hGamma (k : ℕ) : ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) = (k.factorial : ℝ) := by
    have h := Real.Gamma_eq_integral (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    rw [Real.Gamma_nat_eq_factorial] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast, mul_comm]
  have hint_term (k : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x)) (Set.Ioi 0) volume := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast, mul_comm]
  have hint_lag : ∫ x in Set.Ioi (0 : ℝ), (laguerrePoly N).eval x * Real.exp (-x) = 0 := by
    have hpt (x : ℝ) : (laguerrePoly N).eval x * Real.exp (-x) =
        ∑ k ∈ Finset.range (N + 1),
          ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * (x ^ k * Real.exp (-x)) := by
      rw [laguerrePoly_eval, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; ring]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun k _ ↦ (hint_term k).const_mul _]
    have hterm_eq (k : ℕ) :
        ∫ x in Set.Ioi (0 : ℝ),
            ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * (x ^ k * Real.exp (-x)) =
          (N.choose k : ℝ) * (-1 : ℝ) ^ k := by
      rw [integral_const_mul, hGamma k]
      have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hf]
    simp_rw [hterm_eq]
    have hbin := add_pow (-1 : ℝ) (1 : ℝ) N
    rw [neg_add_cancel, zero_pow (by omega : N ≠ 0)] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hex_neg : ∃ x₁ > 0, (laguerrePoly N).eval x₁ < 0 := by
    by_contra h
    push Not at h
    have hcont : Continuous (fun x : ℝ ↦ (laguerrePoly N).eval x * Real.exp (-x)) :=
      (laguerrePoly N).continuous.mul (Real.continuous_exp.comp continuous_neg)
    have hpos0 : (1 / 2 : ℝ) < (laguerrePoly N).eval 0 * Real.exp (-0) := by
      simp; norm_num
    have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < (laguerrePoly N).eval x * Real.exp (-x) :=
      hcont.continuousAt.eventually (Ioi_mem_nhds hpos0)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioi 0 := fun x hx ↦ hx.1
    have hint_all : IntegrableOn (fun x : ℝ ↦ (laguerrePoly N).eval x * Real.exp (-x))
        (Set.Ioi 0) volume := by
      have hpt (x : ℝ) : (laguerrePoly N).eval x * Real.exp (-x) =
          ∑ k ∈ Finset.range (N + 1),
            ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * (x ^ k * Real.exp (-x)) := by
        rw [laguerrePoly_eval, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; ring]
        ring
      simp_rw [hpt]
      have hsum (s : Finset ℕ) : IntegrableOn (fun x : ℝ ↦ ∑ k ∈ s,
          ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * (x ^ k * Real.exp (-x)))
          (Set.Ioi 0) volume := by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            have : (fun x : ℝ ↦ ∑ k ∈ insert a s,
                ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * (x ^ k * Real.exp (-x))) =
                fun x ↦ ((N.choose a : ℝ) * (-1 : ℝ) ^ a / (a.factorial : ℝ)) *
                    (x ^ a * Real.exp (-x)) +
                  ∑ k ∈ s, ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) *
                    (x ^ k * Real.exp (-x)) := by
              funext x; exact Finset.sum_insert ha
            rw [this]
            exact ((hint_term a).const_mul _).add ih
      exact hsum (Finset.range (N + 1))
    have hge_sub : ∫ x in Set.Ioo (0 : ℝ) δ, (laguerrePoly N).eval x * Real.exp (-x) ≤
        ∫ x in Set.Ioi (0 : ℝ), (laguerrePoly N).eval x * Real.exp (-x) :=
      setIntegral_mono_set hint_all
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          mul_nonneg (h x hx) (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun x hx ↦ hsub hx)
    have hge_pos : (1 / 2 : ℝ) * δ ≤
        ∫ x in Set.Ioo (0 : ℝ) δ, (laguerrePoly N).eval x * Real.exp (-x) := by
      have hconst : ∫ _x in Set.Ioo (0 : ℝ) δ, (1 / 2 : ℝ) = (1 / 2 : ℝ) * δ := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hδ_pos.le, sub_zero, smul_eq_mul,
          mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_all.mono_set hsub)
        measurableSet_Ioo fun x hx ↦ ?_
      have hdist : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2
      exact (hδ hdist).le
    linarith
  obtain ⟨x₁, hx₁_pos, hx₁_neg⟩ := hex_neg
  have hmem : (0 : ℝ) ∈ Set.Icc ((laguerrePoly N).eval x₁) ((laguerrePoly N).eval 0) := by
    rw [laguerrePoly_eval_zero]; exact ⟨hx₁_neg.le, zero_le_one⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc' hx₁_pos.le
    (laguerrePoly N).continuous.continuousOn hmem
  dsimp only at hx₀_zero
  have hx₀_pos : 0 < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hlt
    · simp at hx₀_zero
    · exact hlt
  have hx₀_lt : x₀ < x₁ := by
    rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨Real.sqrt x₀, Real.sqrt_pos.mpr hx₀_pos, ?_, Real.sqrt x₁,
    Real.sqrt_lt_sqrt hx₀_pos.le hx₀_lt, ?_⟩
  · unfold fockOverlap
    rw [Real.sq_sqrt hx₀_pos.le, hx₀_zero, zero_pow two_ne_zero, mul_zero]
  · unfold fockOverlap
    rw [Real.sq_sqrt hx₀_pos.le, Real.sq_sqrt hx₁_pos.le, hx₀_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hx₁_neg.ne)

/-- **Fock-state small-`α` self-projection optimality** (`main.tex:398–399`):
`binaryFisherInfo (fockOverlap N) α = 8 (N + 1/2) + O(α)` as `α → 0⁺`. -/
theorem fock_selfProjection_isBigO (N : ℕ) :
    (fun α ↦ binaryFisherInfo (fockOverlap N) α - 8 * ((N : ℝ) + 1 / 2)) =O[𝓝[>] (0 : ℝ)] id := by
  have hF_pos : (0 : ℝ) < 8 * ((N : ℝ) + 1 / 2) := by positivity
  have hsmooth : ContDiffAt ℝ 3 (fockOverlap N) 0 := by
    have hc : ContDiff ℝ ⊤ (fockOverlap N) := by
      unfold fockOverlap
      exact (Real.contDiff_exp.comp (contDiff_id.pow 2).neg).mul
        (((contDiff_laguerrePoly N).comp (contDiff_id.pow 2)).pow 2)
    exact (hc.of_le le_top).contDiffAt
  have h0 : fockOverlap N 0 = 1 := by simp [fockOverlap]
  have hL_deriv0 : deriv (fun x ↦ (laguerrePoly N).eval x) 0 = -(N : ℝ) := by
    have hfun : (fun x ↦ (laguerrePoly N).eval x) =
        fun x ↦ ∑ k ∈ Finset.range (N + 1),
          ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k := by
      funext x
      rw [laguerrePoly_eval]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (-x : ℝ) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; ring]
      ring
    rw [hfun]
    have hd : HasDerivAt
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (N + 1),
          ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * x ^ k)
        (∑ k ∈ Finset.range (N + 1),
          ((N.choose k : ℝ) * (-1 : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) * (0 : ℝ) ^ (k - 1)))
        0 :=
      HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k (0 : ℝ)).const_mul _
    rw [hd.deriv]
    rcases N with _ | m
    · simp
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk
        rcases k with _ | _ | k
        · simp
        · exact absurd rfl hk
        · simp [zero_pow (by omega : k + 1 ≠ 0)]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u) * ((laguerrePoly N).eval u) ^ 2
  have hg_diff (u : ℝ) : DifferentiableAt ℝ g u := by
    dsimp only [g]
    exact (Real.differentiableAt_exp.comp u differentiableAt_id.neg).mul
      (((laguerrePoly N).differentiableAt).pow 2)
  have hg_deriv0 : deriv g 0 = -(2 * (N : ℝ) + 1) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg).exp
    have h2 : HasDerivAt (fun u : ℝ ↦ ((laguerrePoly N).eval u) ^ 2) (-2 * (N : ℝ)) 0 := by
      have hL : HasDerivAt (fun u ↦ (laguerrePoly N).eval u) (-(N : ℝ)) 0 := by
        rw [← hL_deriv0]; exact (laguerrePoly N).differentiableAt.hasDerivAt
      have hsq := hL.pow 2
      rw [laguerrePoly_eval_zero] at hsq
      convert hsq using 1; ring
    have hp := h1.fun_mul h2
    rw [neg_zero, Real.exp_zero, laguerrePoly_eval_zero] at hp
    rw [hp.deriv]
    ring
  have hf_deriv (α : ℝ) : deriv (fockOverlap N) α = 2 * α * deriv g (α ^ 2) := by
    have hcomp : HasDerivAt (fun t : ℝ ↦ g (t ^ 2)) (deriv g (α ^ 2) * (2 * α)) α := by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * α) α := by
        simpa using hasDerivAt_pow 2 α
      exact (hg_diff (α ^ 2)).hasDerivAt.comp α hsq
    change deriv (fun t : ℝ ↦ g (t ^ 2)) α = _
    rw [hcomp.deriv, mul_comm]
  have h1 : deriv (fockOverlap N) 0 = 0 := by
    rw [hf_deriv 0]; simp
  have h2 : deriv (deriv (fockOverlap N)) 0 = -(8 * ((N : ℝ) + 1 / 2) / 2) := by
    have hfun : deriv (fockOverlap N) = fun α ↦ 2 * α * deriv g (α ^ 2) := funext hf_deriv
    rw [hfun]
    have hg_smooth : ContDiff ℝ ⊤ g :=
      (Real.contDiff_exp.comp contDiff_id.neg).mul ((contDiff_laguerrePoly N).pow 2)
    have hdg_diff : DifferentiableAt ℝ (fun α ↦ deriv g (α ^ 2)) 0 := by
      have hdg : ContDiff ℝ 1 (deriv g) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp (hg_smooth.of_le le_top)).2.2
      exact (hdg.comp (contDiff_id.pow 2)).differentiable (by decide) 0
    have hprod := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).fun_mul hdg_diff.hasDerivAt
    rw [hprod.deriv, zero_pow two_ne_zero, hg_deriv0]
    ring
  exact binaryFisherInfo_sub_isBigO_of_contDiff hF_pos hsmooth h0 h1 h2

end Papers.arxiv_2208_09386
