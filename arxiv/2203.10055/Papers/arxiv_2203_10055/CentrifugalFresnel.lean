module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2203_10055.CentrifugalKernel
import PaperLib.Analysis.SpecialFunctions.ComplexErfc
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fresnel Error-Function Integration by Parts for Centrifugal Cosine Asymptotics

This module establishes the `t → 0⁺` Fresnel error-function limit and integration-by-parts
theorem for the leading cosine asymptotic kernel of `Complex.besselJ` in Proposition 5.2
(`main.tex:996-1012`) of Peter Schlosser, *Time evolution of superoscillations for the Schrödinger
equation in `ℝ \ {0}`*, `arXiv:2203.10055v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2203.10055».centrifugal_tendsto_cos_approx_integral`: Fresnel `erf` integration
  by parts proving the `t → 0⁺` test-function limit for the leading cosine asymptotic kernel in
  Proposition 5.2 (`main.tex:996-1012`).

## Source correspondence

* `main.tex:996-1012` (Proof of Proposition 5.2, step `(ii)`) — contour-shifted error-function
  asymptotics `erf(w / √i) → ±1` and integration by parts reducing the cosine kernel integral to
  `φ(x)`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real Interval

namespace Papers.arxiv_2203_10055

/-! ### Fresnel `erf(w / √i)` limits and cosine-to-`erf` integration by parts -/

private lemma norm_erf_div_sqrt_I_sub_erf_ofReal_le {R : ℝ} (hR : 0 < R) :
    ‖Complex.erf ((R : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)) - Complex.erf (R : ℂ)‖ ≤
      Real.sqrt Real.pi / (2 * R) := by
  let γ : ℝ → ℂ := fun θ ↦ (R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  let γ' : ℝ → ℂ := fun θ ↦ -Complex.I * (R : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt γ (γ' θ) θ := fun θ _ ↦ by
    have hinner : HasDerivAt (fun u : ℝ ↦ -Complex.I * (u : ℂ)) (-Complex.I) θ := by
      simpa using ((hasDerivAt_id' θ).ofReal_comp).const_mul (-Complex.I)
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (u : ℂ)))
        ((-Complex.I) * Complex.exp (-Complex.I * (θ : ℂ))) θ := by
      simpa [Function.comp_def, smul_eq_mul] using
        (Complex.hasDerivAt_exp (-Complex.I * (θ : ℂ))).scomp θ hinner
    exact (hexp.const_mul (R : ℂ)).congr_deriv (by dsimp only [γ']; ring)
  have hpath := Complex.erf_sub_erf_eq_integral_of_hasDerivAt hpi4
    (by dsimp only [γ]; fun_prop) hderiv
    ((by dsimp only [γ, γ']; fun_prop : Continuous _).intervalIntegrable 0 (Real.pi / 4))
  have hγ1 : γ (Real.pi / 4) = (R : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) := by
    dsimp only [γ]
    rw [centrifugal_sqrt_I_eq_exp, eq_div_iff (Complex.exp_ne_zero _), mul_assoc, ← Complex.exp_add,
      show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * (Real.pi / 4 : ℂ) = 0 by
        push_cast; ring, Complex.exp_zero, mul_one]
  rw [show γ 0 = (R : ℂ) by simp [γ], hγ1] at hpath
  have hpt_bound : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 4),
      ‖γ' θ * Complex.exp (-γ θ ^ 2)‖ ≤
        R * Real.exp (-(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ)) := fun θ hθ ↦ by
    have hnorm_γ' : ‖γ' θ‖ = R := by
      dsimp only [γ']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_of_nonneg hR.le,
        show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : (-γ θ ^ 2).re = -R ^ 2 * Real.cos (2 * θ) := by
      have hsq : -γ θ ^ 2 = -(R ^ 2 : ℂ) * Complex.exp (((-2 * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [γ]; rw [mul_pow, ← Complex.exp_nat_mul, ← neg_mul]; congr 2; push_cast; ring
      rw [hsq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, neg_mul,
        Complex.neg_re, ← Complex.ofReal_pow, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
        Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
      rw [show (-2 * θ : ℝ) = -(2 * θ) by ring, Real.cos_neg]; ring
    have hcos : 2 / Real.pi * (Real.pi / 2 - 2 * θ) ≤ Real.cos (2 * θ) := by
      rw [← Real.sin_pi_div_two_sub]
      exact Real.mul_le_sin (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [norm_mul, hnorm_γ', Complex.norm_exp, hre]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR.le
    linarith [mul_le_mul_of_nonneg_left hcos (sq_nonneg R),
      show -(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ) =
        -(R ^ 2 * (2 / Real.pi * (Real.pi / 2 - 2 * θ))) by ring]
  let Φ : ℝ → ℝ := fun θ ↦
    (Real.pi / (4 * R)) * Real.exp (-(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ))
  let φ : ℝ → ℝ := fun θ ↦ R * Real.exp (-(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - θ))
  have hΦ_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 4), HasDerivAt Φ (φ θ) θ := fun θ _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -(4 / Real.pi) * R ^ 2 * (Real.pi / 4 - u))
        ((4 / Real.pi) * R ^ 2) θ :=
      (((hasDerivAt_id θ).const_sub (Real.pi / 4)).const_mul
        (-(4 / Real.pi) * R ^ 2)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp θ hlin |>.const_mul (Real.pi / (4 * R))).congr_deriv
      (by dsimp only [φ]; field_simp [Real.pi_pos.ne', hR.ne'])
  have hΦ_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi4
    (by dsimp only [Φ]; fun_prop) hΦ_deriv
    ((by dsimp only [φ]; fun_prop : Continuous φ).intervalIntegrable 0 (Real.pi / 4))
  have hnorm_int : ‖∫ θ in (0 : ℝ)..(Real.pi / 4), γ' θ * Complex.exp (-γ θ ^ 2)‖ ≤
      Real.pi / (4 * R) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hpi4
      (Filter.Eventually.of_forall fun θ hθ ↦ hpt_bound θ ⟨hθ.1.le, hθ.2⟩)
      ((by dsimp only [φ]; fun_prop : Continuous φ).intervalIntegrable 0 (Real.pi / 4))).trans ?_
    rw [hΦ_int]
    linarith [show Φ (Real.pi / 4) = Real.pi / (4 * R) by dsimp only [Φ]; simp,
      show 0 ≤ Φ 0 by dsimp only [Φ]; positivity]
  have hpref : ‖(2 / Real.sqrt Real.pi : ℂ)‖ = 2 / Real.sqrt Real.pi := by
    rw [show (2 / Real.sqrt Real.pi : ℂ) = ((2 / Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
  rw [hpath, norm_mul, hpref]
  refine (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq ?_
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hR.ne']
  rw [Real.sq_sqrt Real.pi_pos.le]; ring

private lemma centrifugal_tendsto_erf_div_sqrt_I_atTop :
    Tendsto (fun w : ℝ ↦ Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))) atTop (𝓝 1) := by
  have hmaj : Tendsto (fun R : ℝ ↦ Real.sqrt Real.pi / (2 * R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2) tendsto_id)
  have hdiff : Tendsto (fun w : ℝ ↦
      Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)) - Complex.erf (w : ℂ)) atTop (𝓝 0) :=
    squeeze_zero_norm'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hR ↦ norm_erf_div_sqrt_I_sub_erf_ofReal_le hR) hmaj
  have hreal : Tendsto (fun w : ℝ ↦ Complex.erf (w : ℂ)) atTop (𝓝 1) := by
    simpa using (Complex.tendsto_erf_add_ofReal_atTop 0).congr fun w ↦ by simp
  simpa using hdiff.add hreal

private lemma centrifugal_tendsto_erf_div_sqrt_I_atBot :
    Tendsto (fun w : ℝ ↦ Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)))
      atBot (𝓝 (-1)) := by
  refine (centrifugal_tendsto_erf_div_sqrt_I_atTop.neg.comp tendsto_neg_atBot_atTop).congr
    fun w ↦ ?_
  simp only [Function.comp_def, Complex.ofReal_neg, neg_div, Complex.erf_neg, neg_neg]

private lemma centrifugal_exists_norm_erf_div_sqrt_I_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℝ,
      ‖Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))‖ ≤ M := by
  let f : ℝ → ℂ := fun w ↦ Complex.erf ((w : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))
  have hf_cont : Continuous f :=
    Complex.differentiable_erf.continuous.comp (Complex.continuous_ofReal.div_const _)
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp <|
    centrifugal_tendsto_erf_div_sqrt_I_atTop.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(1 : ℂ)‖ < 2))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atBot.mp <|
    centrifugal_tendsto_erf_div_sqrt_I_atBot.norm.eventually
      (gt_mem_nhds (by norm_num : ‖(-1 : ℂ)‖ < 2))
  let R : ℝ := max (|R₁| + 1) (|R₂| + 1)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hf_cont.continuousOn
  refine ⟨max 2 (max C 0), by positivity, fun w ↦ ?_⟩
  by_cases hw1 : R₁ ≤ w
  · exact (hR₁ w hw1).le.trans (le_max_left _ _)
  · by_cases hw2 : w ≤ R₂
    · exact (hR₂ w hw2).le.trans (le_max_left _ _)
    · push Not at hw1 hw2
      have hw_mem : w ∈ Icc (-R) R := by
        constructor <;> linarith [le_max_left (|R₁| + 1) (|R₂| + 1),
          le_max_right (|R₁| + 1) (|R₂| + 1), neg_abs_le R₁, le_abs_self R₁,
          neg_abs_le R₂, le_abs_self R₂]
      exact (hC w hw_mem).trans ((le_max_left C 0).trans (le_max_right 2 _))

private lemma tendsto_div_two_sqrt_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ c / (2 * Real.sqrt t)) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using ((by fun_prop : Continuous fun t : ℝ ↦ 2 * Real.sqrt t).tendsto 0).mono_left
        nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using
        mul_pos two_pos (Real.sqrt_pos.mpr ht)⟩
  exact (Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hsqrt)).congr
    fun t ↦ by simp [div_eq_mul_inv]

private lemma tendsto_erf_scaled_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦
      Complex.erf (((c / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)))
      (𝓝[>] 0) (𝓝 1) :=
  centrifugal_tendsto_erf_div_sqrt_I_atTop.comp (tendsto_div_two_sqrt_atTop hc)

private lemma tendsto_erf_scaled_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t : ℝ ↦
      Complex.erf (((c / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ)))
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hbot : Tendsto (fun t : ℝ ↦ c / (2 * Real.sqrt t)) (𝓝[>] 0) atBot := by
    refine (tendsto_neg_atTop_atBot.comp (tendsto_div_two_sqrt_atTop (neg_pos.mpr hc))).congr ?_
    intro t; simp [neg_div]
  exact centrifugal_tendsto_erf_div_sqrt_I_atBot.comp hbot

/-- Fresnel error-function integration-by-parts limit (`main.tex:996-1012`) for the leading cosine
asymptotic kernel of `Complex.besselJ`. -/
theorem centrifugal_tendsto_cos_approx_integral {x x₀ : ℝ} (hx : 0 < x) (hxx₀ : x < x₀)
    (ν : ℂ) {φ : ℝ → ℂ} (hφ : ContDiffOn ℝ ⊤ φ (Icc (-x₀) x₀)) :
    Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x₀,
      ((1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ))) *
        Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
        Complex.cos ((((x * y / (2 * t) : ℝ) : ℂ) -
          (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))) * φ y)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  have hx₀_pos : 0 < x₀ := hx.trans hxx₀
  have hud : UniqueDiffOn ℝ (Icc (-x₀) x₀) := uniqueDiffOn_Icc (by linarith)
  let φ' : ℝ → ℂ := derivWithin φ (Icc (-x₀) x₀)
  have hsub_0x₀ : Icc 0 x₀ ⊆ Icc (-x₀) x₀ := fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hφ_cont : ContinuousOn φ (Icc 0 x₀) := hφ.continuousOn.mono hsub_0x₀
  have hφ'_cont : ContinuousOn φ' (Icc 0 x₀) :=
    (hφ.continuousOn_derivWithin hud le_top).mono hsub_0x₀
  have hφ_deriv : ∀ y ∈ Ioo (0 : ℝ) x₀, HasDerivAt φ (φ' y) y := by
    intro y hy
    have hy_mem : y ∈ Icc (-x₀) x₀ := ⟨by linarith [hy.1], hy.2.le⟩
    have hd_within : HasDerivWithinAt φ (φ' y) (Icc (-x₀) x₀) y :=
      (hφ.differentiableOn (by simp) y hy_mem).hasDerivWithinAt
    exact hd_within.hasDerivAt (Icc_mem_nhds (by linarith [hy.1]) hy.2)
  have hftc_0x₀ : ∫ y in (0 : ℝ)..x₀, φ' y = φ x₀ - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_pos.le hφ_cont hφ_deriv
      (hφ'_cont.intervalIntegrable_of_Icc hx₀_pos.le)
  have hftc_0x : ∫ y in (0 : ℝ)..x, φ' y = φ x - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
      (hφ_cont.mono (Icc_subset_Icc_right hxx₀.le))
      (fun y hy ↦ hφ_deriv y ⟨hy.1, hy.2.trans hxx₀⟩)
      ((hφ'_cont.mono (Icc_subset_Icc_right hxx₀.le)).intervalIntegrable_of_Icc hx.le)
  have hftc_xx₀ : ∫ y in x..x₀, φ' y = φ x₀ - φ x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxx₀.le
      (hφ_cont.mono (Icc_subset_Icc_left hx.le))
      (fun y hy ↦ hφ_deriv y ⟨hx.trans hy.1, hy.2⟩)
      ((hφ'_cont.mono (Icc_subset_Icc_left hx.le)).intervalIntegrable_of_Icc hxx₀.le)
  -- Phase identity `exp(i π ν / 2 + i π / 4) * i^{1/2} = i^{ν + 1}`
  have hphase_neg :
      Complex.exp (Complex.I * (Real.pi : ℂ) * ν / 2 + Complex.I * (Real.pi : ℂ) / 4) *
        (Complex.I : ℂ) ^ (1 / 2 : ℂ) = Complex.I ^ (ν + 1) := by
    rw [centrifugal_sqrt_I_eq_exp, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
      ← Complex.exp_add]
    congr 1; ring
  let η : ℂ :=
    Complex.exp (-Complex.I * (Real.pi : ℂ) * ν / 2 - Complex.I * (Real.pi : ℂ) / 4) *
      (Complex.I : ℂ) ^ (1 / 2 : ℂ) / Complex.I ^ (ν + 1)
  let E_pos : ℝ → ℝ → ℂ := fun t y ↦
    Complex.erf ((((x + y) / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))
  let E_neg : ℝ → ℝ → ℂ := fun t y ↦
    Complex.erf ((((x - y) / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ))
  -- Integration by parts on `[0, x₀]` for every `t > 0`
  have hibp : ∀ t > (0 : ℝ),
      (∫ y in (0 : ℝ)..x₀,
        ((1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ))) *
          Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
          Complex.cos ((((x * y / (2 * t) : ℝ) : ℂ) -
            (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))) * φ y) =
      (η / 2) * (E_pos t x₀ * φ x₀ - E_pos t 0 * φ 0 - ∫ y in (0 : ℝ)..x₀, E_pos t y * φ' y) -
        (1 / 2 : ℂ) *
          (E_neg t x₀ * φ x₀ - E_neg t 0 * φ 0 - ∫ y in (0 : ℝ)..x₀, E_neg t y * φ' y) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hst0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst.ne'
    have hsqrt_pi0 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hInu0 : Complex.I ^ (ν + 1) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero]; exact Complex.exp_ne_zero _
    set σ : ℂ := (2 * (Real.sqrt t : ℂ)) * (Complex.I : ℂ) ^ (1 / 2 : ℂ)
    have hσ0 : σ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hst0) centrifugal_sqrt_I_ne_zero
    have hσ_sq : σ ^ 2 = 4 * Complex.I * (t : ℂ) := by
      dsimp only [σ]
      rw [mul_pow, mul_pow, centrifugal_sq_sqrt_I,
        show (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) by exact_mod_cast Real.sq_sqrt ht.le]
      ring
    let dE_pos : ℝ → ℂ := fun y ↦
      (2 / Real.sqrt Real.pi : ℂ) * (1 / σ) * Complex.exp (-(((x + y : ℝ) : ℂ) / σ) ^ 2)
    let dE_neg : ℝ → ℂ := fun y ↦
      -(2 / Real.sqrt Real.pi : ℂ) * (1 / σ) * Complex.exp (-(((x - y : ℝ) : ℂ) / σ) ^ 2)
    have hd_pos : ∀ y : ℝ, HasDerivAt (E_pos t) (dE_pos y) y := by
      intro y
      have harg_eq : ∀ u : ℝ,
          (((x + u) / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) =
          ((x + u : ℝ) : ℂ) / σ := fun u ↦ by
        dsimp only [σ]; push_cast; field_simp [hst0, centrifugal_sqrt_I_ne_zero]
      have hlin : HasDerivAt (fun u : ℝ ↦ ((x + u : ℝ) : ℂ) / σ) (1 / σ) y := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (x : ℂ) + (u : ℂ)) 1 y := by
          simpa using ((hasDerivAt_id' y).ofReal_comp).const_add (x : ℂ)
        exact (h1.div_const σ).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by push_cast; rfl)
      have hcomp := (Complex.hasDerivAt_erf (((x + y : ℝ) : ℂ) / σ)).scomp y hlin
      exact (hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          dsimp only [E_pos, Function.comp_def]; rw [harg_eq])).congr_deriv
        (by dsimp only [dE_pos]; simp [smul_eq_mul]; ring)
    have hd_neg : ∀ y : ℝ, HasDerivAt (E_neg t) (dE_neg y) y := by
      intro y
      have harg_eq : ∀ u : ℝ,
          (((x - u) / (2 * Real.sqrt t) : ℝ) : ℂ) / (Complex.I : ℂ) ^ (1 / 2 : ℂ) =
          ((x - u : ℝ) : ℂ) / σ := fun u ↦ by
        dsimp only [σ]; push_cast; field_simp [hst0, centrifugal_sqrt_I_ne_zero]
      have hlin : HasDerivAt (fun u : ℝ ↦ ((x - u : ℝ) : ℂ) / σ) (-(1 / σ)) y := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (x : ℂ) - (u : ℂ)) (-1) y := by
          simpa using ((hasDerivAt_id' y).ofReal_comp).const_sub (x : ℂ)
        exact (h1.div_const σ).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by push_cast; rfl) |>.congr_deriv (by ring)
      have hcomp := (Complex.hasDerivAt_erf (((x - y : ℝ) : ℂ) / σ)).scomp y hlin
      exact (hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by
          dsimp only [E_neg, Function.comp_def]; rw [harg_eq])).congr_deriv
        (by dsimp only [dE_neg]; simp [smul_eq_mul]; ring)
    have hkernel_eq : ∀ y : ℝ,
        (1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ))) *
          Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
          Complex.cos ((((x * y / (2 * t) : ℝ) : ℂ) -
            (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4)) =
        (η / 2) * dE_pos y - (1 / 2 : ℂ) * dE_neg y := by
      intro y
      set θ : ℂ := ((x * y / (2 * t) : ℝ) : ℂ) - (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4
      have hexp1 : -(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))) + θ * Complex.I =
          -(((x + y : ℝ) : ℂ) / σ) ^ 2 +
            (-Complex.I * (Real.pi : ℂ) * ν / 2 - Complex.I * (Real.pi : ℂ) / 4) := by
        rw [div_pow, hσ_sq]
        dsimp only [θ]
        push_cast
        field_simp [Complex.I_ne_zero, ht0]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hexp2 : -(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))) + (-θ * Complex.I) =
          -(((x - y : ℝ) : ℂ) / σ) ^ 2 +
            (Complex.I * (Real.pi : ℂ) * ν / 2 + Complex.I * (Real.pi : ℂ) / 4) := by
        rw [div_pow, hσ_sq]
        dsimp only [θ]
        push_cast
        field_simp [Complex.I_ne_zero, ht0]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [Complex.cos, mul_div_assoc', mul_add, mul_assoc, ← Complex.exp_add,
        mul_assoc (1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ))),
        ← Complex.exp_add, hexp1, hexp2, Complex.exp_add, Complex.exp_add,
        Real.sqrt_mul Real.pi_pos.le, Complex.ofReal_mul]
      dsimp only [dE_pos, dE_neg, η, σ]
      rw [← hphase_neg]
      field_simp [hInu0, hsqrt_pi0, hst0, centrifugal_sqrt_I_ne_zero]
      ring
    -- Apply FTC to `(E_pos t * φ)` and `(E_neg t * φ)` on `[0, x₀]`
    have hEpos_cont : Continuous (E_pos t) :=
      Complex.differentiable_erf.continuous.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.add continuous_id).div_const _)).div_const _)
    have hEneg_cont : Continuous (E_neg t) :=
      Complex.differentiable_erf.continuous.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_id).div_const _)).div_const _)
    have hdEpos_cont : Continuous dE_pos := by dsimp only [dE_pos]; fun_prop
    have hdEneg_cont : Continuous dE_neg := by dsimp only [dE_neg]; fun_prop
    have hibp_pos : ∫ y in (0 : ℝ)..x₀, dE_pos y * φ y =
        E_pos t x₀ * φ x₀ - E_pos t 0 * φ 0 - ∫ y in (0 : ℝ)..x₀, E_pos t y * φ' y := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_pos.le
        (hEpos_cont.continuousOn.mul hφ_cont)
        (fun y hy ↦ (hd_pos y).mul (hφ_deriv y hy))
        (((hdEpos_cont.continuousOn.mul hφ_cont).add
          (hEpos_cont.continuousOn.mul hφ'_cont)).intervalIntegrable_of_Icc hx₀_pos.le)
      have hadd := intervalIntegral.integral_add (μ := volume)
        ((hdEpos_cont.continuousOn.mul hφ_cont).intervalIntegrable_of_Icc hx₀_pos.le)
        ((hEpos_cont.continuousOn.mul hφ'_cont).intervalIntegrable_of_Icc hx₀_pos.le)
      dsimp only [Pi.mul_apply, Pi.add_apply] at hftc hadd
      rw [hadd] at hftc
      linear_combination hftc
    have hibp_neg : ∫ y in (0 : ℝ)..x₀, dE_neg y * φ y =
        E_neg t x₀ * φ x₀ - E_neg t 0 * φ 0 - ∫ y in (0 : ℝ)..x₀, E_neg t y * φ' y := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₀_pos.le
        (hEneg_cont.continuousOn.mul hφ_cont)
        (fun y hy ↦ (hd_neg y).mul (hφ_deriv y hy))
        (((hdEneg_cont.continuousOn.mul hφ_cont).add
          (hEneg_cont.continuousOn.mul hφ'_cont)).intervalIntegrable_of_Icc hx₀_pos.le)
      have hadd := intervalIntegral.integral_add (μ := volume)
        ((hdEneg_cont.continuousOn.mul hφ_cont).intervalIntegrable_of_Icc hx₀_pos.le)
        ((hEneg_cont.continuousOn.mul hφ'_cont).intervalIntegrable_of_Icc hx₀_pos.le)
      dsimp only [Pi.mul_apply, Pi.add_apply] at hftc hadd
      rw [hadd] at hftc
      linear_combination hftc
    have hcongr : ∫ y in (0 : ℝ)..x₀,
        ((1 / (Complex.I ^ (ν + 1) * (Real.sqrt (Real.pi * t) : ℂ))) *
          Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
          Complex.cos ((((x * y / (2 * t) : ℝ) : ℂ) -
            (Real.pi : ℂ) * ν / 2 - (Real.pi : ℂ) / 4))) * φ y =
        ∫ y in (0 : ℝ)..x₀, ((η / 2) * (dE_pos y * φ y) - (1 / 2 : ℂ) * (dE_neg y * φ y)) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [hkernel_eq y]; ring
    have hsub_int := intervalIntegral.integral_sub (μ := volume)
      (((hdEpos_cont.continuousOn.mul hφ_cont).intervalIntegrable_of_Icc hx₀_pos.le).const_mul
        (η / 2))
      (((hdEneg_cont.continuousOn.mul hφ_cont).intervalIntegrable_of_Icc hx₀_pos.le).const_mul
        (1 / 2 : ℂ))
    dsimp only [Pi.mul_apply] at hsub_int
    rw [hcongr, hsub_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp_pos, hibp_neg]
  -- Dominated convergence as `t → 0⁺`
  obtain ⟨M, _, hM⟩ := centrifugal_exists_norm_erf_div_sqrt_I_le
  have hint_norm_0x₀ : IntervalIntegrable (fun y ↦ M * ‖φ' y‖) volume 0 x₀ :=
    ((continuous_norm.comp_continuousOn hφ'_cont).intervalIntegrable_of_Icc hx₀_pos.le).const_mul M
  have hEpos_cont' : ∀ t : ℝ, Continuous (E_pos t) := fun t ↦
    Complex.differentiable_erf.continuous.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const.add continuous_id).div_const _)).div_const _)
  have hEneg_cont' : ∀ t : ℝ, Continuous (E_neg t) := fun t ↦
    Complex.differentiable_erf.continuous.comp
      ((Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_id).div_const _)).div_const _)
  have hlim_int_pos : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x₀, E_pos t y * φ' y)
      (𝓝[>] 0) (𝓝 (φ x₀ - φ 0)) := by
    rw [← hftc_0x₀]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * ‖φ' y‖)
      ?_ ?_ hint_norm_0x₀ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      rw [uIoc_of_le hx₀_pos.le]
      exact (((hEpos_cont' t).continuousOn.mul hφ'_cont).intervalIntegrable_of_Icc (μ := volume)
        hx₀_pos.le).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact Eventually.of_forall fun y _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · exact Eventually.of_forall fun y hy ↦ by
        rw [uIoc_of_le hx₀_pos.le] at hy
        simpa [E_pos] using
          (tendsto_erf_scaled_pos (by linarith [hy.1] : 0 < x + y)).mul_const (φ' y)
  have hlim_int_neg1 : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x, E_neg t y * φ' y)
      (𝓝[>] 0) (𝓝 (φ x - φ 0)) := by
    rw [← hftc_0x]
    have hae_ne : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff]; simp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * ‖φ' y‖)
      ?_ ?_ (hint_norm_0x₀.mono_set (by
        rw [uIcc_of_le hx.le, uIcc_of_le hx₀_pos.le]; exact Icc_subset_Icc_right hxx₀.le)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      rw [uIoc_of_le hx.le]
      exact (((hEneg_cont' t).continuousOn.mul
        (hφ'_cont.mono (Icc_subset_Icc_right hxx₀.le))).intervalIntegrable_of_Icc (μ := volume)
        hx.le).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact Eventually.of_forall fun y _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · filter_upwards [hae_ne] with y hyx hy
      rw [uIoc_of_le hx.le] at hy
      have hlt : y < x := lt_of_le_of_ne hy.2 hyx
      simpa [E_neg] using (tendsto_erf_scaled_pos (sub_pos.mpr hlt)).mul_const (φ' y)
  have hlim_int_neg2 : Tendsto (fun t : ℝ ↦ ∫ y in x..x₀, E_neg t y * φ' y)
      (𝓝[>] 0) (𝓝 (-(φ x₀ - φ x))) := by
    have heq_neg : -(φ x₀ - φ x) = ∫ y in x..x₀, (-1 : ℂ) * φ' y := by
      rw [intervalIntegral.integral_const_mul, hftc_xx₀]; ring
    rw [heq_neg]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y ↦ M * ‖φ' y‖)
      ?_ ?_ (hint_norm_0x₀.mono_set (by
        rw [uIcc_of_le hxx₀.le, uIcc_of_le hx₀_pos.le]; exact Icc_subset_Icc_left hx.le)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      rw [uIoc_of_le hxx₀.le]
      exact (((hEneg_cont' t).continuousOn.mul
        (hφ'_cont.mono (Icc_subset_Icc_left hx.le))).intervalIntegrable_of_Icc (μ := volume)
        hxx₀.le).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact Eventually.of_forall fun y _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · exact Eventually.of_forall fun y hy ↦ by
        rw [uIoc_of_le hxx₀.le] at hy
        exact (tendsto_erf_scaled_neg (sub_neg.mpr hy.1)).mul_const (φ' y)
  have hlim_int_neg : Tendsto (fun t : ℝ ↦ ∫ y in (0 : ℝ)..x₀, E_neg t y * φ' y)
      (𝓝[>] 0) (𝓝 ((φ x - φ 0) + -(φ x₀ - φ x))) := by
    refine (hlim_int_neg1.add hlim_int_neg2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hcont : ContinuousOn (fun y ↦ E_neg t y * φ' y) (Icc 0 x₀) :=
      (hEneg_cont' t).continuousOn.mul hφ'_cont
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Icc_subset_Icc_right hxx₀.le)).intervalIntegrable_of_Icc hx.le)
      ((hcont.mono (Icc_subset_Icc_left hx.le)).intervalIntegrable_of_Icc hxx₀.le)
  have hlim_pos_branch : Tendsto
      (fun t : ℝ ↦
        (η / 2) * (E_pos t x₀ * φ x₀ - E_pos t 0 * φ 0 - ∫ y in (0 : ℝ)..x₀, E_pos t y * φ' y))
      (𝓝[>] 0) (𝓝 ((η / 2) * ((1 : ℂ) * φ x₀ - (1 : ℂ) * φ 0 - (φ x₀ - φ 0)))) :=
    (((tendsto_erf_scaled_pos (by linarith : 0 < x + x₀)).mul_const (φ x₀)).sub
      ((tendsto_erf_scaled_pos (by simpa using hx : 0 < x + 0)).mul_const (φ 0)) |>.sub
      hlim_int_pos).const_mul (η / 2)
  have hlim_neg_branch : Tendsto
      (fun t : ℝ ↦
        (1 / 2 : ℂ) *
          (E_neg t x₀ * φ x₀ - E_neg t 0 * φ 0 - ∫ y in (0 : ℝ)..x₀, E_neg t y * φ' y))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * ((-1 : ℂ) * φ x₀ - (1 : ℂ) * φ 0 -
        ((φ x - φ 0) + -(φ x₀ - φ x))))) :=
    (((tendsto_erf_scaled_neg (sub_neg.mpr hxx₀)).mul_const (φ x₀)).sub
      ((tendsto_erf_scaled_pos (by simpa using hx : 0 < x - 0)).mul_const (φ 0)) |>.sub
      hlim_int_neg).const_mul (1 / 2 : ℂ)
  have hcomb := hlim_pos_branch.sub hlim_neg_branch
  have htarget :
      (η / 2) * ((1 : ℂ) * φ x₀ - (1 : ℂ) * φ 0 - (φ x₀ - φ 0)) -
        (1 / 2 : ℂ) * ((-1 : ℂ) * φ x₀ - (1 : ℂ) * φ 0 - ((φ x - φ 0) + -(φ x₀ - φ x))) =
      φ x := by ring
  rw [htarget] at hcomb
  exact hcomb.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (hibp t ht).symm)

end Papers.arxiv_2203_10055
