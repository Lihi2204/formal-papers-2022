module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09753.ErrorEstimates
public import Papers.arxiv_2208_09753.NonSingularity

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic

/-!
# Benchmark Test Functions, Coordinate Averaging, and Quadrature Constants

This module constructs and verifies the concrete benchmark test functions, radial symmetry
averaging identities, exact quadrature limit constants, and odd-coordinate asymptotics used in the
numerical experiments of the $n$-dimensional modified trapezoidal rule:

* Smooth radially symmetric Schwartz cutoff `radialBumpSchwartz` (`1 - Ψ`) and the stretched
  Gaussian Schwartz family `expNegNormEvenPow` (`x ↦ exp(-‖x‖^(2d))`, `1 ≤ d`), specializing at
  `d = 4` to `benchmarkSchwartzG` (`g(x) = exp(-‖x‖^8)`), with all partial derivatives of orders
  `1 ≤ |α|₁ ≤ 2d - 1` vanishing at the origin and positivity of `∫ g(x) s₁(x) dx`.
* The compactly supported `C^8` regular test function `benchmarkPhi` (`φ`) on `ℝ³` with support
  closure equal to the closed unit ball.
* Coordinate-averaging identity relating
  `n * (∫ g(x) (x₀² / ‖x‖²) dx - T_h^0[g · x₀² / ‖x‖²])` to `(∫ g - T_h[g]) + h^n g(0)`,
  yielding `quadratureConst kernelS2 ![1, 0, 0] = 1 / 3` (`ω_{1, 0, 0} = 1 / 6` for `p = 1`).
* Six-dimensional odd-`κ` weakly singular kernel `oddKappaKernel6D` (`x₁ / ‖x‖⁶`) and perturbed
  Schwartz test function `perturbedSchwartzG6D` (`(1 + ‖x‖⁴) exp(-‖x‖⁸)`), proving the exact
  subleading `(1 / 6) h⁴` correction term in its `O(h⁸)` asymptotic expansion.

## Main declarations

* `radialBumpSchwartz`, `expNegNormEvenPow`,
  `benchmarkSchwartzG`,
  `integral_benchmarkSchwartzG_mul_kernelS1_pos`.
* `benchmarkPhi`, `contDiff_benchmarkPhi`,
  `hasCompactSupport_benchmarkPhi`, `tsupport_benchmarkPhi`.
* `integral_sub_puncturedTrapezoidal_coord_sq_div_norm_sq`,
  `quadratureConst_kernelS2_e0`.
* `oddKappaKernel6D`, `perturbedSchwartzG6D`,
  `exists_perturbedSchwartzG6D_oddKappaKernel6D_asymptotic`.

## Source correspondence

* Section 5 (`\label{section:Num Res}`), equations `\label{eq:s_1}`, `\label{eq:s_2}`,
  `\label{eq:reg_part 2}`, `\label{eq:pract C_c}`, and Table `\label{table:correction_weights_2}`
  (`p = 1` entry `ω_{1,0,0} = 1/6`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Nat Real RealInnerProductSpace SchwartzMap

section SchwartzFamily

/-- Smooth radially symmetric compactly supported bump function `1 - radialCutoff n` as a Schwartz
map on `ℝⁿ`. -/
def radialBumpSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  (hasCompactSupport_one_sub_radialCutoff n).toSchwartzMap
    (contDiff_const.sub (contDiff_radialCutoff n))

/-- Definitional unfolding of `radialBumpSchwartz`. -/
theorem radialBumpSchwartz_def (n : ℕ) :
    radialBumpSchwartz n =
      (hasCompactSupport_one_sub_radialCutoff n).toSchwartzMap
        (contDiff_const.sub (contDiff_radialCutoff n)) := by
  rfl

@[simp]
theorem radialBumpSchwartz_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    radialBumpSchwartz n x = 1 - radialCutoff n x := by
  rfl

/-- `radialBumpSchwartz n` is radially symmetric on `ℝⁿ`. -/
theorem isRadiallySymmetric_radialBumpSchwartz (n : ℕ) :
    IsRadiallySymmetric (radialBumpSchwartz n) :=
  (isRadiallySymmetric_iff _).2 fun x y hxy ↦ by
    simp [(isRadiallySymmetric_iff _).1 (isRadiallySymmetric_radialCutoff n) x y hxy]

/-- `radialBumpSchwartz n` evaluates to `1` at the origin. -/
theorem radialBumpSchwartz_zero (n : ℕ) : radialBumpSchwartz n 0 = 1 := by
  simp

private lemma multiPartialDeriv_eq_zero_of_eventuallyEq_const {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hf : f =ᶠ[𝓝 x] fun _ ↦ c) (α : Fin n → ℕ) (hα : 1 ≤ ∑ i, α i) :
    multiPartialDeriv α f x = 0 := by
  rw [multiPartialDeriv_def]
  have heq : TauCeti.coordinateDeriv (multiIndexWord α) f =ᶠ[𝓝 x]
      TauCeti.coordinateDeriv (multiIndexWord α) (fun _ ↦ c) :=
    hf.coordinateDeriv (multiIndexWord α)
  have hne : multiIndexWord α ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, length_multiIndexWord]
    exact hα
  rw [heq.eq_of_nhds, TauCeti.coordinateDeriv_const c hne, Pi.zero_apply]

/-- Every positive-order multi-index partial derivative of `radialBumpSchwartz n` vanishes at
the origin. -/
theorem multiPartialDeriv_radialBumpSchwartz_zero {n : ℕ} (α : Fin n → ℕ)
    (hα : 1 ≤ ∑ i, α i) : multiPartialDeriv α (radialBumpSchwartz n) 0 = 0 := by
  have hev : (radialBumpSchwartz n : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
      Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (by norm_num)
    filter_upwards [hball] with y hy
    have hy_le : ‖y‖ ≤ 1 / 2 := (by simpa [Metric.mem_ball] using hy : ‖y‖ < 1 / 2).le
    simp [radialCutoff_eq_zero_of_norm_le hy_le]
  exact multiPartialDeriv_eq_zero_of_eventuallyEq_const hev α hα

private lemma iteratedFDeriv_norm_sq_pow_zero (n d : ℕ) (hd : 1 ≤ d) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 2 * d - 1 →
      iteratedFDeriv ℝ j (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ d) 0 = 0 := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro j hj1 hj2
    have hj : j = 1 := by omega
    subst hj
    rw [← norm_eq_zero, norm_iteratedFDeriv_one]
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ 1) = fun x ↦ ‖x‖ ^ 2 := by
      ext x; ring
    rw [hfun, fderiv_norm_sq_apply, map_zero, smul_zero, norm_zero]
  | succ d hd ih =>
    intro j hj1 hj2
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ (d + 1)) =
        (fun x ↦ (‖x‖ ^ 2) ^ d) * (fun x ↦ ‖x‖ ^ 2) := by
      ext x; rw [Pi.mul_apply, pow_succ]
    have hcd1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ d) :=
      (contDiff_norm_sq ℝ).pow d
    have hcd2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) :=
      contDiff_norm_sq ℝ
    rw [hfun]
    have hle := norm_iteratedFDeriv_mul_le (hcd1.of_le (mod_cast le_top))
      (hcd2.of_le (mod_cast le_top)) (0 : EuclideanSpace ℝ (Fin n)) (n := j) le_rfl
    refine hle.trans_eq ?_
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlj : l ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    by_cases hl0 : l = 0
    · subst hl0
      have hd0 : d ≠ 0 := by omega
      simp [norm_iteratedFDeriv_zero, hd0]
    · by_cases hjl0 : j - l = 0
      · rw [hjl0, norm_iteratedFDeriv_zero]
        simp
      · by_cases hjl1 : j - l = 1
        · have h1 : iteratedFDeriv ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) 0 = 0 := by
            rw [← norm_eq_zero, norm_iteratedFDeriv_one, fderiv_norm_sq_apply, map_zero, smul_zero,
              norm_zero]
          rw [hjl1, h1]
          simp
        · have hl_le : l ≤ 2 * d - 1 := by omega
          rw [ih l (Nat.pos_of_ne_zero hl0) hl_le]
          simp

private lemma norm_iteratedFDeriv_real_exp (i : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ i Real.exp y‖ = Real.exp y := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos y).le]

/-- Stretched Gaussian `x ↦ exp (-‖x‖ ^ (2 * d))` packaged as a real-valued Schwartz map on `ℝⁿ`
for every `1 ≤ d`. -/
def expNegNormEvenPow (n d : ℕ) (hd : 1 ≤ d) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) where
  toFun x := Real.exp (-‖x‖ ^ (2 * d))
  smooth' := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ (2 * d))) =
        fun x ↦ Real.exp (-((‖x‖ ^ 2) ^ d)) := by
      ext x; rw [← pow_mul]
    rw [heq]
    exact Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).pow d).neg)
  decay' k m := by
    set f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -((‖x‖ ^ 2) ^ d)
    have hf : f.HasTemperateGrowth :=
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))).pow d).neg
    have hcomp_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖x‖ ^ (2 * d))) =
        Real.exp ∘ f := by
      ext x; simp [f, ← pow_mul]
    obtain ⟨k₁, C₁, hC₁, h₁⟩ := hf.norm_iteratedFDeriv_le_uniform m
    set N : ℕ := k + k₁ * m
    set B_scalar : ℝ := max ((2 : ℝ) ^ N) ((N ! : ℝ) / (1 / 2 : ℝ) ^ N * Real.exp 1)
    refine ⟨m ! * (1 + C₁) ^ m * B_scalar, fun x ↦ ?_⟩
    have hfx : f x = -‖x‖ ^ (2 * d) := by simp [f, ← pow_mul]
    have hD : ∀ i, 1 ≤ i → i ≤ m →
        ‖iteratedFDeriv ℝ i f x‖ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i := by
      intro i hi him
      calc ‖iteratedFDeriv ℝ i f x‖ ≤ C₁ * (1 + ‖x‖) ^ k₁ := h₁ i him x
        _ ≤ (1 + C₁) * (1 + ‖x‖) ^ k₁ := by gcongr; simp
        _ ≤ ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ i :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
              (one_le_pow₀ (by linarith [norm_nonneg x]))) (by omega)
    have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hf.1 (mod_cast le_top) x
      (fun i _ ↦ (norm_iteratedFDeriv_real_exp i (f x)).le) hD
    rw [hfx] at hcomp
    have hscalar : (1 + ‖x‖) ^ N * Real.exp (-‖x‖ ^ (2 * d)) ≤ B_scalar := by
      by_cases hx : ‖x‖ ≤ 1
      · have h1 : (1 + ‖x‖) ^ N ≤ (2 : ℝ) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith) N
        have h2 : Real.exp (-‖x‖ ^ (2 * d)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact neg_nonpos.2 (pow_nonneg (norm_nonneg x) _)
        calc (1 + ‖x‖) ^ N * Real.exp (-‖x‖ ^ (2 * d))
            ≤ (2 : ℝ) ^ N * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
          _ = (2 : ℝ) ^ N := mul_one _
          _ ≤ B_scalar := le_max_left _ _
      · have hx1 : 1 ≤ ‖x‖ := (not_le.1 hx).le
        have hsq_ge : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx1
        have hpow_le : ‖x‖ ^ 2 ≤ ‖x‖ ^ (2 * d) := by
          rw [pow_mul]
          exact le_self_pow₀ hsq_ge (by omega)
        have hexp : Real.exp (-‖x‖ ^ (2 * d)) ≤ Real.exp (-1 * ‖x‖ ^ 2) := by
          gcongr; linarith
        calc (1 + ‖x‖) ^ N * Real.exp (-‖x‖ ^ (2 * d))
            ≤ (1 + ‖x‖) ^ N * Real.exp (-1 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ ≤ (N ! : ℝ) / (1 / 2 : ℝ) ^ N * Real.exp 1 :=
              TauCeti.one_add_pow_mul_exp_neg_mul_sq_le (a := (1 : ℝ)) zero_lt_one N
          _ ≤ B_scalar := le_max_right _ _
    rw [hcomp_eq]
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (Real.exp ∘ f) x‖
        ≤ (1 + ‖x‖) ^ k *
            (m ! * Real.exp (-‖x‖ ^ (2 * d)) * ((1 + C₁) * (1 + ‖x‖) ^ k₁) ^ m) := by
          gcongr
          linarith [norm_nonneg x]
      _ = m ! * (1 + C₁) ^ m * ((1 + ‖x‖) ^ N * Real.exp (-‖x‖ ^ (2 * d))) := by
          simp only [N, mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ m ! * (1 + C₁) ^ m * B_scalar := by gcongr

/-- Definitional unfolding of `expNegNormEvenPow`. -/
theorem expNegNormEvenPow_def (n d : ℕ) (hd : 1 ≤ d) :
    (expNegNormEvenPow n d hd : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun x ↦ Real.exp (-‖x‖ ^ (2 * d)) := by
  rfl

@[simp]
theorem expNegNormEvenPow_apply (n d : ℕ) (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin n)) :
    expNegNormEvenPow n d hd x = Real.exp (-‖x‖ ^ (2 * d)) := by
  rfl

/-- `expNegNormEvenPow n d hd` is radially symmetric on `ℝⁿ`. -/
theorem isRadiallySymmetric_expNegNormEvenPow (n d : ℕ) (hd : 1 ≤ d) :
    IsRadiallySymmetric (expNegNormEvenPow n d hd) :=
  (isRadiallySymmetric_iff _).2 fun x y hxy ↦ by simp [hxy]

/-- `expNegNormEvenPow n d hd` evaluates to `1` at the origin. -/
theorem expNegNormEvenPow_zero (n d : ℕ) (hd : 1 ≤ d) :
    expNegNormEvenPow n d hd 0 = 1 := by
  have h2d : 2 * d ≠ 0 := by omega
  simp [h2d]

private lemma iteratedFDeriv_expNegNormEvenPow_zero (n d : ℕ) (hd : 1 ≤ d)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * d - 1) :
    iteratedFDeriv ℝ k (expNegNormEvenPow n d hd : EuclideanSpace ℝ (Fin n) → ℝ) 0 = 0 := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -((‖x‖ ^ 2) ^ d)
  have hf_cd : ContDiff ℝ ∞ f := ((contDiff_norm_sq ℝ).pow d).neg
  have hcomp_eq : (expNegNormEvenPow n d hd : EuclideanSpace ℝ (Fin n) → ℝ) = Real.exp ∘ f := by
    ext x; simp [f, ← pow_mul]
  have hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f 0‖ ≤ (0 : ℝ) ^ i := by
    intro i hi hik
    have hi_pow : (0 : ℝ) ^ i = 0 := zero_pow (by omega)
    rw [hi_pow, norm_le_zero_iff]
    have hf_neg : f = -fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ d := rfl
    rw [hf_neg, iteratedFDeriv_neg, Pi.neg_apply,
      iteratedFDeriv_norm_sq_pow_zero n d hd i hi (hik.trans hk2), neg_zero]
  have hcomp := norm_iteratedFDeriv_comp_le Real.contDiff_exp hf_cd (mod_cast le_top)
    (0 : EuclideanSpace ℝ (Fin n)) (C := (1 : ℝ)) (D := 0)
    (fun i _ ↦ by rw [norm_iteratedFDeriv_real_exp]; simp [f, zero_pow (by omega : d ≠ 0)]) hD
  have hk_pow : (0 : ℝ) ^ k = 0 := zero_pow (by omega)
  rw [hk_pow, mul_zero, norm_le_zero_iff] at hcomp
  simpa [hcomp_eq] using hcomp

/-- Multi-index partial derivatives of `expNegNormEvenPow n d hd` of orders `1` through `2 * d - 1`
vanish at the origin. -/
theorem multiPartialDeriv_expNegNormEvenPow_zero {n : ℕ} (d : ℕ) (hd : 1 ≤ d)
    (α : Fin n → ℕ) (hα1 : 1 ≤ ∑ i, α i) (hα2 : ∑ i, α i ≤ 2 * d - 1) :
    multiPartialDeriv α (expNegNormEvenPow n d hd) 0 = 0 := by
  have h0 := iteratedFDeriv_expNegNormEvenPow_zero n d hd hα1 hα2
  set k : ℕ := ∑ i, α i
  exact (iteratedFDeriv_eq_zero_iff_multiPartialDeriv (k := k) (m := (k : ℕ)) le_rfl
    ((expNegNormEvenPow n d hd).smooth k)).2 h0 α rfl

/-- The benchmark Schwartz function `g(x) = exp (-‖x‖ ^ 8)` on `ℝⁿ`. -/
def benchmarkSchwartzG (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  expNegNormEvenPow n 4 (by omega)

/-- Definitional unfolding of `benchmarkSchwartzG`. -/
theorem benchmarkSchwartzG_def (n : ℕ) :
    benchmarkSchwartzG n = expNegNormEvenPow n 4 (by omega) := by
  rfl

@[simp]
theorem benchmarkSchwartzG_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    benchmarkSchwartzG n x = Real.exp (-‖x‖ ^ 8) := by
  rfl

/-- `benchmarkSchwartzG n` is radially symmetric on `ℝⁿ`. -/
theorem isRadiallySymmetric_benchmarkSchwartzG (n : ℕ) :
    IsRadiallySymmetric (benchmarkSchwartzG n) :=
  isRadiallySymmetric_expNegNormEvenPow n 4 (by omega)

/-- `benchmarkSchwartzG n` evaluates to `1` at the origin. -/
theorem benchmarkSchwartzG_zero (n : ℕ) : benchmarkSchwartzG n 0 = 1 := by
  simp [benchmarkSchwartzG_def]

/-- All multi-index partial derivatives of `benchmarkSchwartzG n` of orders `1` through `7` vanish
at the origin. -/
theorem multiPartialDeriv_benchmarkSchwartzG_zero {n : ℕ} (α : Fin n → ℕ)
    (hα1 : 1 ≤ ∑ i, α i) (hα2 : ∑ i, α i ≤ 7) :
    multiPartialDeriv α (benchmarkSchwartzG n) 0 = 0 :=
  multiPartialDeriv_expNegNormEvenPow_zero 4 (by omega) α hα1 (by omega)

/-- The benchmark integral `∫ g(x) s₁(x) dx` in 3D is strictly positive. -/
theorem integral_benchmarkSchwartzG_mul_kernelS1_pos :
    0 < ∫ x, benchmarkSchwartzG 3 x * kernelS1 x := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      benchmarkSchwartzG 3 x * kernelS1 x) volume := by
    simpa [monomial_zero] using
      integrable_mul_kernel_monomial_schwartz (benchmarkSchwartzG 3) kernelS1 0
  have hnn : (0 : EuclideanSpace ℝ (Fin 3) → ℝ) ≤
      fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x := by
    intro x
    simp only [Pi.zero_apply, benchmarkSchwartzG_apply, kernelS1_apply]
    positivity
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hsub : Metric.ball x₀ (1 / 2) ⊆
      Function.support
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ benchmarkSchwartzG 3 x * kernelS1 x) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hcoord : |x 0 - 1| < 1 / 2 := by
      have h1 : |(x - x₀) 0| ≤ ‖x - x₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) 0
      have h2 : (x - x₀) 0 = x 0 - 1 := by simp [x₀]
      rw [h2] at h1
      linarith
    have hx0_pos : 1 / 2 < x 0 := (abs_sub_lt_iff.1 hcoord).2 |> fun h ↦ by linarith
    have hnx_pos : 0 < ‖x‖ := by
      have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      have h2 : (1 / 2 : ℝ) < |x 0| := lt_of_lt_of_le hx0_pos (le_abs_self _)
      linarith
    rw [Function.mem_support, benchmarkSchwartzG_apply, kernelS1_apply]
    positivity
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by norm_num)) (measure_mono hsub)

end SchwartzFamily

section BenchmarkPhi

private lemma contDiff_posPart_pow : ∀ k : ℕ, ContDiff ℝ k (fun u : ℝ ↦ (max u 0) ^ (k + 1))
  | 0 => contDiff_zero.2 ((continuous_id.max continuous_const).pow 1)
  | k + 1 => by
    have ih := contDiff_posPart_pow k
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun y : ℝ ↦ (max y 0) ^ (k + 2))
          (((k + 2 : ℕ) : ℝ) * (max u 0) ^ (k + 1)) u := by
      intro u
      rcases lt_trichotomy u 0 with hu | rfl | hu
      · have hev : (fun y : ℝ ↦ (max y 0) ^ (k + 2)) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hu] with y hy
          simp [le_of_lt hy]
        have hz : ((k + 2 : ℕ) : ℝ) * (max u 0) ^ (k + 1) = 0 := by
          simp [le_of_lt hu]
        rw [hz]
        exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
      · have hz : ((k + 2 : ℕ) : ℝ) * (max (0 : ℝ) 0) ^ (k + 1) = 0 := by simp
        rw [hz, hasDerivAt_iff_tendsto_slope_zero]
        have hbound : ∀ y : ℝ, y ≠ 0 →
            ‖y⁻¹ • ((max (0 + y) 0) ^ (k + 2) - (max (0 : ℝ) 0) ^ (k + 2))‖ ≤ ‖y‖ ^ (k + 1) := by
          intro y hy
          simp only [zero_add, max_self, zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero, smul_eq_mul,
            norm_mul, norm_inv, Real.norm_eq_abs]
          by_cases hy0 : y ≤ 0
          · simp [max_eq_right hy0, abs_nonneg]
          · have hypos : 0 < y := not_le.1 hy0
            rw [max_eq_left hypos.le, abs_pow, abs_of_pos hypos, pow_succ',
              ← mul_assoc, inv_mul_cancel₀ hypos.ne', one_mul]
        have htend : Tendsto (fun y : ℝ ↦ ‖y‖ ^ (k + 1)) (𝓝[≠] 0) (𝓝 0) := by
          have hcont : Continuous (fun y : ℝ ↦ ‖y‖ ^ (k + 1)) := continuous_norm.pow (k + 1)
          have h0 : (‖(0 : ℝ)‖ ^ (k + 1) : ℝ) = 0 := by simp
          simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
        refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' ?_ ?_ htend)
        · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact hbound y hy
      · have hev : (fun y : ℝ ↦ (max y 0) ^ (k + 2)) =ᶠ[𝓝 u] fun y ↦ y ^ (k + 2) := by
          filter_upwards [isOpen_Ioi.mem_nhds hu] with y hy
          simp [le_of_lt hy]
        have hpow := (hasDerivAt_id u).pow (k + 2)
        have hval : ((k + 2 : ℕ) : ℝ) * (max u 0) ^ (k + 1) =
            ((k + 2 : ℕ) : ℝ) * u ^ (k + 1) * 1 := by
          simp [le_of_lt hu]
        rw [hval]
        exact hpow.congr_of_eventuallyEq hev
    have hdiff : Differentiable ℝ (fun u : ℝ ↦ (max u 0) ^ (k + 2)) :=
      fun u ↦ (hderiv u).differentiableAt
    have hderiv_eq : deriv (fun u : ℝ ↦ (max u 0) ^ (k + 2)) =
        fun u ↦ ((k + 2 : ℕ) : ℝ) * (max u 0) ^ (k + 1) :=
      funext fun u ↦ (hderiv u).deriv
    rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h ↦ absurd h (by simp), ?_⟩
    rw [hderiv_eq]
    exact contDiff_const.mul ih

/-- Benchmark regular test function
`φ(x) = (1 + x₀ + x₀²)(1 + x₁ + x₁²)(1 + x₂ + x₂²) max((1 - ‖x‖²)⁹, 0)` on `ℝ³`. -/
def benchmarkPhi : EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun x ↦ (1 + x 0 + x 0 ^ 2) * (1 + x 1 + x 1 ^ 2) * (1 + x 2 + x 2 ^ 2) *
    max ((1 - ‖x‖ ^ 2) ^ 9) 0

/-- Definitional unfolding of `benchmarkPhi`. -/
theorem benchmarkPhi_def :
    benchmarkPhi = fun x ↦ (1 + x 0 + x 0 ^ 2) * (1 + x 1 + x 1 ^ 2) * (1 + x 2 + x 2 ^ 2) *
      max ((1 - ‖x‖ ^ 2) ^ 9) 0 := by
  rfl

@[simp]
theorem benchmarkPhi_apply (x : EuclideanSpace ℝ (Fin 3)) :
    benchmarkPhi x = (1 + x 0 + x 0 ^ 2) * (1 + x 1 + x 1 ^ 2) * (1 + x 2 + x 2 ^ 2) *
      max ((1 - ‖x‖ ^ 2) ^ 9) 0 := by
  rfl

/-- `benchmarkPhi` is `8`-times continuously differentiable on `ℝ³`. -/
theorem contDiff_benchmarkPhi : ContDiff ℝ 8 benchmarkPhi := by
  have hmax_eq : (fun u : ℝ ↦ max (u ^ 9) 0) = fun u ↦ (max u 0) ^ 9 := by
    ext u
    by_cases hu : 0 ≤ u
    · simp [max_eq_left hu, pow_nonneg hu]
    · have hu_le : u ≤ 0 := (not_le.1 hu).le
      have hpow_le : u ^ 9 ≤ 0 := Odd.pow_nonpos (by decide) hu_le
      simp [max_eq_right hu_le, max_eq_right hpow_le]
  have hcutoff : ContDiff ℝ 8 (fun x : EuclideanSpace ℝ (Fin 3) ↦ max ((1 - ‖x‖ ^ 2) ^ 9) 0) := by
    change ContDiff ℝ 8
      ((fun u : ℝ ↦ max (u ^ 9) 0) ∘ (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 - ‖x‖ ^ 2))
    rw [hmax_eq]
    exact (contDiff_posPart_pow 8).comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).of_le (by simp : ((8 : ℕ) : WithTop ℕ∞) ≤ ∞))
  have hpoly : ∀ i : Fin 3,
      ContDiff ℝ 8 (fun x : EuclideanSpace ℝ (Fin 3) ↦ 1 + x i + x i ^ 2) := fun i ↦ by
    have hcoord : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    exact ((contDiff_const.add hcoord).add (hcoord.pow 2)).of_le (by simp)
  rw [benchmarkPhi_def]
  exact (((hpoly 0).mul (hpoly 1)).mul (hpoly 2)).mul hcutoff

/-- `benchmarkPhi` has compact support (contained in the closed unit ball). -/
theorem hasCompactSupport_benchmarkPhi : HasCompactSupport benchmarkPhi := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) fun x hx ↦ ?_
  rw [Function.mem_support, benchmarkPhi_apply] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  have h1 : 1 < ‖x‖ := not_le.1 hgt
  have hsq : 1 < ‖x‖ ^ 2 := one_lt_pow₀ h1 (by decide)
  have hpow : (1 - ‖x‖ ^ 2) ^ 9 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
  simp [max_eq_right hpow] at hx

/-- The topological support of `benchmarkPhi` equals the closed unit ball in `ℝ³`. -/
theorem tsupport_benchmarkPhi :
    tsupport benchmarkPhi = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hquad : ∀ t : ℝ, 0 < 1 + t + t ^ 2 := fun t ↦ by nlinarith [sq_nonneg (t + 1 / 2)]
  have hsupp : Function.support benchmarkPhi = Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext x
    rw [Function.mem_support, benchmarkPhi_apply, Metric.mem_ball, dist_zero_right]
    have hp : 0 < (1 + x 0 + x 0 ^ 2) * (1 + x 1 + x 1 ^ 2) * (1 + x 2 + x 2 ^ 2) :=
      mul_pos (mul_pos (hquad (x 0)) (hquad (x 1))) (hquad (x 2))
    constructor
    · intro hne
      by_contra hge
      have h1 : 1 ≤ ‖x‖ := not_lt.1 hge
      have hsq : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ h1
      have hpow : (1 - ‖x‖ ^ 2) ^ 9 ≤ 0 := Odd.pow_nonpos (by decide) (by linarith)
      simp [max_eq_right hpow] at hne
    · intro hlt
      have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      have hpow : 0 < (1 - ‖x‖ ^ 2) ^ 9 := pow_pos (by linarith) 9
      have hmax : max ((1 - ‖x‖ ^ 2) ^ 9) 0 = (1 - ‖x‖ ^ 2) ^ 9 := max_eq_left hpow.le
      rw [hmax]
      exact mul_ne_zero hp.ne' hpow.ne'
  rw [tsupport, hsupp, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num)]

end BenchmarkPhi

section AveragingAndKernels

private def swapCoordLIE {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun k ↦ x (Equiv.swap i j k))
  invFun x := WithLp.toLp 2 (fun k ↦ x (Equiv.swap i j k))
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' c x := by ext k; simp
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    exact Equiv.sum_comp (Equiv.swap i j) (fun k ↦ ‖x k‖ ^ 2)

@[simp]
private lemma swapCoordLIE_apply {n : ℕ} (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    swapCoordLIE i j x k = x (Equiv.swap i j k) := by
  rfl

private lemma summable_abs_schwartz_lattice {n : ℕ} (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    {h : ℝ} (hh : 0 < h) :
    Summable fun β : Fin n → ℤ ↦ |g (h • EuclideanSpace.intPoint β)| := by
  obtain ⟨B, _, hB⟩ := (HasPolyDecayDeriv.of_schwartz 0 g).decay (n + 1) 0 le_rfl
  let α : ℝ := max h⁻¹ 1
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbase := EuclideanSpace.summable_one_add_norm_rpow_neg n (ν := 1) zero_lt_one
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun β ↦ ?_)
    (hbase.mul_left (B * α ^ (n + 1)))
  have h1 : (1 + ‖h • EuclideanSpace.intPoint β‖) ^ (n + 1) * |g (h • EuclideanSpace.intPoint β)| ≤
      B := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB (h • EuclideanSpace.intPoint β)
  have hpeetre : 1 + ‖EuclideanSpace.intPoint β‖ ≤ α * (1 + ‖h • EuclideanSpace.intPoint β‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hle1 : 1 ≤ α := le_max_right _ _
    have hle2 : h⁻¹ ≤ α := le_max_left _ _
    have hle3 : ‖EuclideanSpace.intPoint β‖ ≤ α * (h * ‖EuclideanSpace.intPoint β‖) := by
      calc ‖EuclideanSpace.intPoint β‖ = h⁻¹ * (h * ‖EuclideanSpace.intPoint β‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
        _ ≤ α * (h * ‖EuclideanSpace.intPoint β‖) :=
            mul_le_mul_of_nonneg_right hle2 (by positivity)
    linarith
  have hpow : (1 + ‖EuclideanSpace.intPoint β‖) ^ (n + 1) ≤
      α ^ (n + 1) * (1 + ‖h • EuclideanSpace.intPoint β‖) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hpeetre (n + 1)
  have hpos_den : 0 < (1 + ‖EuclideanSpace.intPoint β‖) ^ (n + 1) := by positivity
  have hstep :
      |g (h • EuclideanSpace.intPoint β)| * (1 + ‖EuclideanSpace.intPoint β‖) ^ (n + 1) ≤
        B * α ^ (n + 1) := by
    calc |g (h • EuclideanSpace.intPoint β)| * (1 + ‖EuclideanSpace.intPoint β‖) ^ (n + 1)
        ≤ |g (h • EuclideanSpace.intPoint β)| *
            (α ^ (n + 1) * (1 + ‖h • EuclideanSpace.intPoint β‖) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = α ^ (n + 1) *
            ((1 + ‖h • EuclideanSpace.intPoint β‖) ^ (n + 1) *
              |g (h • EuclideanSpace.intPoint β)|) := by ring
      _ ≤ α ^ (n + 1) * B := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * α ^ (n + 1) := mul_comm _ _
  have hrpow : (1 + ‖EuclideanSpace.intPoint β‖) ^ (-((n : ℝ) + 1)) =
      ((1 + ‖EuclideanSpace.intPoint β‖) ^ (n + 1))⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
    push_cast
    rfl
  rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ hpos_den]
  exact hstep

private lemma tsum_ite_zero_eq_subtype {α G : Type*} [DecidableEq α] [AddCommMonoid G]
    [TopologicalSpace G] (f : α → G) (a : α) :
    (∑' x : α, if x = a then 0 else f x) = ∑' x : {x : α // x ≠ a}, f x.1 := by
  have hsupp : Function.support (fun x : α ↦ if x = a then 0 else f x) ⊆ {x : α | x ≠ a} :=
    fun x hx h0 ↦ by rw [Function.mem_support] at hx; exact hx (by simp [h0])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun x ↦ ?_
  rw [ite_eq_right]
  exact fun h ↦ absurd h x.2

private lemma fullTrapezoidal_eq_punctured_add_zero {n : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) {h : ℝ} (hh : 0 < h) :
    fullTrapezoidal h g = puncturedTrapezoidal h g + h ^ n * g 0 := by
  have hsum : Summable fun β : Fin n → ℤ ↦ g (h • EuclideanSpace.intPoint β) :=
    (summable_abs_schwartz_lattice g hh).of_abs
  rw [fullTrapezoidal_def, puncturedTrapezoidal_def, hsum.tsum_eq_add_tsum_ite (0 : Fin n → ℤ),
    tsum_ite_zero_eq_subtype (fun β ↦ g (h • EuclideanSpace.intPoint β)) 0]
  simp only [EuclideanSpace.intPoint_zero, smul_zero]
  ring

private lemma integrable_schwartz_mul_coord_sq_div_norm_sq {n : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ g x * ((x i) ^ 2 / ‖x‖ ^ 2)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ g x * ((x i) ^ 2 / ‖x‖ ^ 2)) volume := by
    have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ g x) := g.continuous.measurable
    have h2 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2 / ‖x‖ ^ 2) :=
      ((EuclideanSpace.proj i).continuous.measurable.pow_const 2).div
        (continuous_norm.measurable.pow_const 2)
    exact (h1.mul h2).aestronglyMeasurable
  refine g.integrable.norm.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  have hratio_nn : 0 ≤ (x i) ^ 2 / ‖x‖ ^ 2 := by positivity
  have hratio_le : (x i) ^ 2 / ‖x‖ ^ 2 ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
      rw [div_le_one hnx, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
  rw [norm_mul, Real.norm_of_nonneg hratio_nn]
  exact mul_le_of_le_one_right (norm_nonneg _) hratio_le

private lemma summable_punctured_schwartz_mul_coord_sq_div_norm_sq {n : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (i : Fin n) {h : ℝ} (hh : 0 < h) :
    Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
      g (h • EuclideanSpace.intPoint β.1) *
        (((h • EuclideanSpace.intPoint β.1) i) ^ 2 / ‖h • EuclideanSpace.intPoint β.1‖ ^ 2) := by
  have hbase :
      Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦ |g (h • EuclideanSpace.intPoint β.1)| :=
    (summable_abs_schwartz_lattice g hh).comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded hbase fun β ↦ ?_
  have hratio_nn :
      0 ≤ ((h • EuclideanSpace.intPoint β.1) i) ^ 2 / ‖h • EuclideanSpace.intPoint β.1‖ ^ 2 := by
    positivity
  have hratio_le :
      ((h • EuclideanSpace.intPoint β.1) i) ^ 2 / ‖h • EuclideanSpace.intPoint β.1‖ ^ 2 ≤ 1 := by
    have hβ0 : h • EuclideanSpace.intPoint β.1 ≠ 0 := smul_ne_zero hh.ne' (by simp [β.2])
    have hnx : 0 < ‖h • EuclideanSpace.intPoint β.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hβ0)
    rw [div_le_one hnx, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hratio_nn]
  exact mul_le_of_le_one_right (abs_nonneg _) hratio_le

/-- Coordinate-averaging identity on `ℝⁿ` (`0 < n`): for a radially symmetric Schwartz function `g`,
`n * (∫ g(x) (x₀² / ‖x‖²) dx - T_h^0[g · x₀² / ‖x‖²]) = (∫ g - T_h[g]) + hⁿ g(0)`. -/
theorem integral_sub_puncturedTrapezoidal_coord_sq_div_norm_sq {n : ℕ} (hn : 0 < n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg : IsRadiallySymmetric g)
    {h : ℝ} (hh : 0 < h) :
    (n : ℝ) * ((∫ x, g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2)) -
        puncturedTrapezoidal h (fun x ↦ g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2))) =
      ((∫ x, g x) - fullTrapezoidal h g) + h ^ n * g 0 := by
  let e₀ : Fin n := ⟨0, hn⟩
  have hint_eq : ∀ i : Fin n,
      (∫ x, g x * ((x i) ^ 2 / ‖x‖ ^ 2)) = ∫ x, g x * ((x e₀) ^ 2 / ‖x‖ ^ 2) := fun i ↦ by
    have hcov := MeasureTheory.integral_comp (swapCoordLIE e₀ i)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ g y * ((y i) ^ 2 / ‖y‖ ^ 2))
    rw [← hcov]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    have hnorm : ‖swapCoordLIE e₀ i x‖ = ‖x‖ := (swapCoordLIE e₀ i).norm_map x
    have hg_eq : g (swapCoordLIE e₀ i x) = g x :=
      (isRadiallySymmetric_iff g).1 hg _ _ hnorm
    have hcoord : (swapCoordLIE e₀ i x) i = x e₀ := by simp
    rw [hg_eq, hnorm, hcoord]
  have htrap_eq : ∀ i : Fin n,
      puncturedTrapezoidal h (fun x ↦ g x * ((x i) ^ 2 / ‖x‖ ^ 2)) =
        puncturedTrapezoidal h (fun x ↦ g x * ((x e₀) ^ 2 / ‖x‖ ^ 2)) := fun i ↦ by
    rw [puncturedTrapezoidal_def, puncturedTrapezoidal_def]
    congr 1
    let σ : {β : Fin n → ℤ // β ≠ 0} ≃ {β : Fin n → ℤ // β ≠ 0} :=
      { toFun := fun β ↦ ⟨fun k ↦ β.1 (Equiv.swap e₀ i k), fun h0 ↦ β.2 (funext fun k ↦ by
          have hk := congrFun h0 (Equiv.swap e₀ i k)
          simpa using hk)⟩
        invFun := fun β ↦ ⟨fun k ↦ β.1 (Equiv.swap e₀ i k), fun h0 ↦ β.2 (funext fun k ↦ by
          have hk := congrFun h0 (Equiv.swap e₀ i k)
          simpa using hk)⟩
        left_inv := fun β ↦ Subtype.ext (funext fun k ↦ by simp)
        right_inv := fun β ↦ Subtype.ext (funext fun k ↦ by simp) }
    rw [← σ.tsum_eq]
    refine tsum_congr fun β ↦ ?_
    have hvec :
        h • EuclideanSpace.intPoint (σ β).1 =
          swapCoordLIE e₀ i (h • EuclideanSpace.intPoint β.1) := by
      ext k; simp [σ, EuclideanSpace.intPoint_apply]
    have hnorm :
        ‖swapCoordLIE e₀ i (h • EuclideanSpace.intPoint β.1)‖ =
          ‖h • EuclideanSpace.intPoint β.1‖ :=
      (swapCoordLIE e₀ i).norm_map _
    have hg_eq :
        g (swapCoordLIE e₀ i (h • EuclideanSpace.intPoint β.1)) =
          g (h • EuclideanSpace.intPoint β.1) :=
      (isRadiallySymmetric_iff g).1 hg _ _ hnorm
    have hcoord :
        (swapCoordLIE e₀ i (h • EuclideanSpace.intPoint β.1)) i =
          (h • EuclideanSpace.intPoint β.1) e₀ := by simp
    rw [hvec, hg_eq, hnorm, hcoord]
  have hint_sum : (n : ℝ) * (∫ x, g x * ((x e₀) ^ 2 / ‖x‖ ^ 2)) = ∫ x, g x := by
    calc (n : ℝ) * (∫ x, g x * ((x e₀) ^ 2 / ‖x‖ ^ 2))
        = ∑ _i : Fin n, (∫ x, g x * ((x e₀) ^ 2 / ‖x‖ ^ 2)) := by simp
      _ = ∑ i : Fin n, ∫ x, g x * ((x i) ^ 2 / ‖x‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ (hint_eq i).symm
      _ = ∫ x, ∑ i : Fin n, g x * ((x i) ^ 2 / ‖x‖ ^ 2) :=
          (integral_finsetSum Finset.univ fun i _ ↦
            integrable_schwartz_mul_coord_sq_div_norm_sq g i).symm
      _ = ∫ x, g x := by
          have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
            Module.nontrivial_of_finrank_pos (R := ℝ)
              (by simpa [finrank_euclideanSpace_fin] using hn)
          refine integral_congr_ae ?_
          have hsing : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
            MeasureTheory.measure_singleton 0
          filter_upwards [compl_mem_ae_iff.2 hsing] with x hx
          have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.1 hx
          have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx0)
          rw [← Finset.mul_sum, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self hnx,
            mul_one]
  have htrap_sum :
      (n : ℝ) * puncturedTrapezoidal h (fun x ↦ g x * ((x e₀) ^ 2 / ‖x‖ ^ 2)) =
        puncturedTrapezoidal h g := by
    calc (n : ℝ) * puncturedTrapezoidal h (fun x ↦ g x * ((x e₀) ^ 2 / ‖x‖ ^ 2))
        = ∑ _i : Fin n, puncturedTrapezoidal h (fun x ↦ g x * ((x e₀) ^ 2 / ‖x‖ ^ 2)) := by simp
      _ = ∑ i : Fin n, puncturedTrapezoidal h (fun x ↦ g x * ((x i) ^ 2 / ‖x‖ ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ (htrap_eq i).symm
      _ = h ^ n * ∑ i : Fin n, ∑' β : {β : Fin n → ℤ // β ≠ 0},
            g (h • EuclideanSpace.intPoint β.1) *
              (((h • EuclideanSpace.intPoint β.1) i) ^ 2 /
                ‖h • EuclideanSpace.intPoint β.1‖ ^ 2) := by
          simp only [puncturedTrapezoidal_def, Finset.mul_sum]
      _ = h ^ n * ∑' β : {β : Fin n → ℤ // β ≠ 0}, ∑ i : Fin n,
            g (h • EuclideanSpace.intPoint β.1) *
              (((h • EuclideanSpace.intPoint β.1) i) ^ 2 /
                ‖h • EuclideanSpace.intPoint β.1‖ ^ 2) := by
          congr 1
          exact (Summable.tsum_finsetSum (s := Finset.univ) fun i _ ↦
            summable_punctured_schwartz_mul_coord_sq_div_norm_sq g i hh).symm
      _ = puncturedTrapezoidal h g := by
          rw [puncturedTrapezoidal_def]
          congr 1
          refine tsum_congr fun β ↦ ?_
          have hβ0 : h • EuclideanSpace.intPoint β.1 ≠ 0 := smul_ne_zero hh.ne' (by simp [β.2])
          have hnx : ‖h • EuclideanSpace.intPoint β.1‖ ^ 2 ≠ 0 :=
            pow_ne_zero 2 (norm_ne_zero_iff.2 hβ0)
          rw [← Finset.mul_sum, ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq, div_self hnx,
            mul_one]
  rw [mul_sub, hint_sum, htrap_sum, fullTrapezoidal_eq_punctured_add_zero g hh]
  ring

private lemma fullTrapezoidal_sub_integral_schwartz_bound {n : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (M : ℕ) (hM : n < M) :
    ∃ C > 0, ∀ h : ℝ, 0 < h → |(∫ x, g x) - fullTrapezoidal h g| ≤ C * h ^ M := by
  let gC : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := g.postcompCLM Complex.ofRealCLM
  obtain ⟨B, hB⟩ := (𝓕 gC).decay' M 0
  have hν : (0 : ℝ) < (M : ℝ) - (n : ℝ) := by
    have : (n : ℝ) < (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlat := EuclideanSpace.summable_norm_rpow_neg_compl_zero n hν
  set S : ℝ := ∑' m : {m : Fin n → ℤ // m ≠ 0}, ‖EuclideanSpace.intPoint m.1‖ ^ (-(M : ℝ))
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨max B 0 * S + 1, by positivity, fun h hh ↦ ?_⟩
  have hpoiss := EuclideanSpace.tsum_smul_eq_tsum_fourier_inv_smul_schwartz gC hh
  have hsum_F := EuclideanSpace.summable_norm_fourier_inv_smul_schwartz gC hh
  have hLHS : ((fullTrapezoidal h g : ℝ) : ℂ) =
      ((h : ℂ) ^ n) * ∑' k : Fin n → ℤ, gC (h • EuclideanSpace.intPoint k) := by
    rw [fullTrapezoidal_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_tsum]
    rfl
  have hsplit := hsum_F.of_norm.tsum_eq_add_tsum_ite (0 : Fin n → ℤ)
  have hzero : 𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint 0) =
      ((∫ x, g x : ℝ) : ℂ) := by
    rw [EuclideanSpace.intPoint_zero, smul_zero, Real.fourier_eq]
    have hint : (∫ v : EuclideanSpace ℝ (Fin n),
        𝐞 (-⟪v, (0 : EuclideanSpace ℝ (Fin n))⟫) • (gC v : ℂ)) =
        ∫ v : EuclideanSpace ℝ (Fin n), (g v : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      simp [gC, SchwartzMap.postcompCLM_apply]
    rw [hint]
    exact integral_ofReal (𝕜 := ℂ) (f := (g : EuclideanSpace ℝ (Fin n) → ℝ))
  have hsub_tsum := tsum_ite_zero_eq_subtype
    (fun m : Fin n → ℤ ↦ 𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m)) 0
  have hdiff_eq :
      (((∫ x, g x) - fullTrapezoidal h g : ℝ) : ℂ) =
        -(∑' m : {m : Fin n → ℤ // m ≠ 0},
          𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)) := by
    rw [Complex.ofReal_sub, hLHS, hpoiss, hsplit, hzero, hsub_tsum]
    ring
  have hnorm_eq : |(∫ x, g x) - fullTrapezoidal h g| =
      ‖∑' m : {m : Fin n → ℤ // m ≠ 0},
        𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_eq, norm_neg]
  rw [hnorm_eq]
  have hbd : ∀ m : {m : Fin n → ℤ // m ≠ 0},
      ‖𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)‖ ≤
        max B 0 * h ^ M * ‖EuclideanSpace.intPoint m.1‖ ^ (-(M : ℝ)) := by
    intro m
    have hm0 : EuclideanSpace.intPoint m.1 ≠ 0 := by simpa using m.2
    have hnm : 0 < ‖EuclideanSpace.intPoint m.1‖ := norm_pos_iff.2 hm0
    have hw := hB (h⁻¹ • EuclideanSpace.intPoint m.1)
    rw [norm_iteratedFDeriv_zero] at hw
    change ‖h⁻¹ • EuclideanSpace.intPoint m.1‖ ^ M *
        ‖(𝓕 gC) (h⁻¹ • EuclideanSpace.intPoint m.1)‖ ≤ B at hw
    rw [SchwartzMap.fourier_coe] at hw
    have hw_norm : ‖h⁻¹ • EuclideanSpace.intPoint m.1‖ ^ M =
        (h ^ M)⁻¹ * ‖EuclideanSpace.intPoint m.1‖ ^ M := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh, mul_pow, inv_pow]
    rw [hw_norm] at hw
    have hpos_m : 0 < (h ^ M)⁻¹ * ‖EuclideanSpace.intPoint m.1‖ ^ M := by positivity
    calc ‖𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)‖
        ≤ B / ((h ^ M)⁻¹ * ‖EuclideanSpace.intPoint m.1‖ ^ M) := (le_div_iff₀' hpos_m).2 hw
      _ ≤ max B 0 / ((h ^ M)⁻¹ * ‖EuclideanSpace.intPoint m.1‖ ^ M) :=
          div_le_div_of_nonneg_right (le_max_left B 0) hpos_m.le
      _ = max B 0 * h ^ M * ‖EuclideanSpace.intPoint m.1‖ ^ (-(M : ℝ)) := by
          rw [Real.rpow_neg hnm.le, Real.rpow_natCast]
          field_simp [pow_ne_zero M hh.ne', pow_ne_zero M hnm.ne']
  have hmaj : Summable fun m : {m : Fin n → ℤ // m ≠ 0} ↦
      max B 0 * h ^ M * ‖EuclideanSpace.intPoint m.1‖ ^ (-(M : ℝ)) := by
    simpa [add_sub_cancel] using hlat.mul_left (max B 0 * h ^ M)
  have hsum_norm : Summable fun m : {m : Fin n → ℤ // m ≠ 0} ↦
      ‖𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
  calc ‖∑' m : {m : Fin n → ℤ // m ≠ 0},
          𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)‖
      ≤ ∑' m : {m : Fin n → ℤ // m ≠ 0},
          ‖𝓕 (gC : EuclideanSpace ℝ (Fin n) → ℂ) (h⁻¹ • EuclideanSpace.intPoint m.1)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' m : {m : Fin n → ℤ // m ≠ 0},
          max B 0 * h ^ M * ‖EuclideanSpace.intPoint m.1‖ ^ (-(M : ℝ)) :=
        hsum_norm.tsum_le_tsum hbd hmaj
    _ = (max B 0 * S) * h ^ M := by
        rw [tsum_mul_left]
        ring
    _ ≤ (max B 0 * S + 1) * h ^ M := by
        have hpow : 0 ≤ h ^ M := pow_nonneg hh.le M
        nlinarith

private lemma monomialKernel_delta {n : ℕ} (hn : 0 < n) (α : Fin n → ℕ) (r : ℝ) (κ : ℕ)
    (hκ : κ ≤ n) (hr_gt : (∑ i : Fin n, α i : ℝ) < r)
    (hr_lt : r < (∑ i : Fin n, α i : ℝ) + n) (hparity : ∀ j : Fin n, Odd (α j) ↔ j.val < κ) :
    (monomialKernel α r κ hκ hr_gt hr_lt hparity).δ = (∑ i : Fin n, α i : ℝ) + n - r := by
  let s := monomialKernel α r κ hκ hr_gt hr_lt hparity
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h0
    simp [x] at h1
  have hmon : monomial α x = 1 := by
    simp [monomial_def, x]
  have hsx : s x = (‖x‖ ^ r)⁻¹ := by
    change monomialKernel α r κ hκ hr_gt hr_lt hparity x = (‖x‖ ^ r)⁻¹
    rw [monomialKernel_apply, hmon, one_div]
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hdil := s.dilation hx0 (h := 2) zero_lt_two
  have hs2x : s ((2 : ℝ) • x) = (2 : ℝ) ^ ((∑ i : Fin n, α i : ℝ) - r) * s x := by
    change monomialKernel α r κ hκ hr_gt hr_lt hparity ((2 : ℝ) • x) = _
    rw [monomialKernel_apply, monomial_smul, hmon, mul_one, norm_smul, Real.norm_eq_abs,
      abs_of_pos zero_lt_two, Real.mul_rpow zero_le_two hnx.le, hsx, div_eq_mul_inv, mul_inv,
      ← Real.rpow_natCast (2 : ℝ) (∑ i : Fin n, α i), ← Real.rpow_neg zero_le_two,
      ← mul_assoc, ← Real.rpow_add zero_lt_two]
    push_cast
    ring_nf
  change s ((2 : ℝ) • x) = (2 : ℝ) ^ (s.δ - n) * s x at hdil
  rw [hs2x] at hdil
  have hsx_ne : s x ≠ 0 := by
    rw [hsx]
    exact inv_ne_zero (Real.rpow_pos_of_pos hnx r).ne'
  have hrpow_eq : (2 : ℝ) ^ (s.δ - n) = (2 : ℝ) ^ ((∑ i : Fin n, α i : ℝ) - r) :=
    mul_right_cancel₀ hsx_ne hdil.symm
  have hexp_eq := Real.rpow_right_inj zero_lt_two (by norm_num) |>.1 hrpow_eq
  linarith

private lemma coord_sq_div_norm_sq_sub_pow_bound {n : ℕ} (hn : 0 < n)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (hg : IsRadiallySymmetric g) (hg0 : g 0 = 1)
    (M : ℕ) (hM : n < M) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |((∫ x, g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2)) -
          puncturedTrapezoidal h (fun x ↦ g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2))) -
        (1 / (n : ℝ)) * h ^ n| ≤ C * h ^ M := by
  obtain ⟨C, hCpos, hC⟩ := fullTrapezoidal_sub_integral_schwartz_bound g M hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine ⟨C / n, div_pos hCpos hn_pos, fun h hh ↦ ?_⟩
  have havg := integral_sub_puncturedTrapezoidal_coord_sq_div_norm_sq hn g hg hh
  rw [hg0, mul_one] at havg
  have hdiv :
      ((∫ x, g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2)) -
          puncturedTrapezoidal h (fun x ↦ g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2))) -
        (1 / (n : ℝ)) * h ^ n =
      (1 / (n : ℝ)) * ((∫ x, g x) - fullTrapezoidal h g) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsplit :
        ((∫ x, g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2)) -
            puncturedTrapezoidal h (fun x ↦ g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2))) -
          (1 / (n : ℝ)) * h ^ n =
        (1 / (n : ℝ)) * ((n : ℝ) * ((∫ x, g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2)) -
            puncturedTrapezoidal h (fun x ↦ g x * ((x ⟨0, hn⟩) ^ 2 / ‖x‖ ^ 2))) - h ^ n) := by
      field_simp [hn_ne]
    rw [hsplit, havg]
    ring
  rw [hdiv, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (n : ℝ)) * |(∫ x, g x) - fullTrapezoidal h g|
      ≤ (1 / (n : ℝ)) * (C * h ^ M) := by gcongr; exact hC h hh
    _ = (C / n) * h ^ M := by ring

private lemma kernelS2_delta : kernelS2.δ = 2 := by
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hx0 : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp [x] at h1
  have hdil := kernelS2.dilation hx0 (h := 2) zero_lt_two
  have hsx : kernelS2 x = 1 := by simp [kernelS2_apply, x]
  have hs2x : kernelS2 ((2 : ℝ) • x) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [kernelS2_apply, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have hx0_val : x 0 = 1 := by simp [x]
    have hxnorm : ‖x‖ = 1 := by simp [x]
    rw [PiLp.smul_apply, smul_eq_mul, hx0_val, hxnorm]
    norm_num
  change kernelS2 ((2 : ℝ) • x) = (2 : ℝ) ^ (kernelS2.δ - (3 : ℕ)) * kernelS2 x at hdil
  rw [hsx, hs2x, mul_one] at hdil
  have hexp := Real.rpow_right_inj zero_lt_two (by norm_num) |>.1 hdil.symm
  norm_num at hexp
  linarith

/-- Exact quadrature limit constant for `kernelS2` and `ξ = ![1, 0, 0]`:
`quadratureConst kernelS2 ![1, 0, 0] = 1 / 3`. -/
theorem quadratureConst_kernelS2_e0 : quadratureConst kernelS2 ![1, 0, 0] = 1 / 3 := by
  let g := benchmarkSchwartzG 3
  let ξ : Fin 3 → ℕ := ![1, 0, 0]
  have hδ : kernelS2.δ = 2 := kernelS2_delta
  have hξ_sum : ∑ i : Fin 3, ξ i = 1 := by simp [ξ, Fin.sum_univ_three]
  have hmon : ∀ x : EuclideanSpace ℝ (Fin 3),
      kernelS2 x * monomial ξ x = (x 0) ^ 2 / ‖x‖ ^ 2 := fun x ↦ by
    rw [kernelS2_apply, monomial_def, Fin.prod_univ_three]
    have h0 : ξ 0 = 1 := rfl
    have h1 : ξ 1 = 0 := rfl
    have h2 : ξ 2 = 0 := rfl
    rw [h0, h1, h2, pow_one, pow_zero, pow_zero, mul_one, mul_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := secondMainTheorem_schwartz (p := 1) g kernelS2 ξ
    (fun α hα1 _ ↦ multiPartialDeriv_benchmarkSchwartzG_zero α hα1 (by omega))
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := coord_sq_div_norm_sq_sub_pow_bound (by omega : 0 < 3) g
    (isRadiallySymmetric_benchmarkSchwartzG 3) (benchmarkSchwartzG_zero 3) 4 (by omega)
  have hzero_eps : ∀ ε : ℝ, 0 < ε → |quadratureConst kernelS2 ξ - 1 / 3| ≤ ε := by
    intro ε hε
    let K : ℝ := C₁ + C₂
    have hK_pos : 0 < K := by positivity
    let h : ℝ := min 1 (ε / K)
    have hh : 0 < h := lt_min zero_lt_one (div_pos hε hK_pos)
    have hh1 : h ≤ 1 := min_le_left _ _
    have hsmt := hC₁ h hh
    have havg := hC₂ h hh
    change |((∫ x, g x * (x 0 ^ 2 / ‖x‖ ^ 2)) -
        puncturedTrapezoidal h (fun x ↦ g x * (x 0 ^ 2 / ‖x‖ ^ 2))) -
      (1 / 3 : ℝ) * h ^ 3| ≤ C₂ * h ^ 4 at havg
    have heq_fn : (fun x : EuclideanSpace ℝ (Fin 3) ↦ g x * kernelS2 x * monomial ξ x) =
        fun x ↦ g x * ((x 0) ^ 2 / ‖x‖ ^ 2) := by
      ext x; rw [mul_assoc, hmon x]
    rw [← heq_fn] at havg
    have hpow5 : h ^ (((1 : ℕ) : ℝ) + 1 + kernelS2.δ + (∑ i : Fin 3, ξ i : ℕ)) = h ^ 5 := by
      rw [hδ, hξ_sum, ← Real.rpow_natCast h 5]; congr 1; norm_num
    have hpow3 : g 0 * h ^ ((∑ i : Fin 3, ξ i : ℕ) + kernelS2.δ) = h ^ 3 := by
      rw [benchmarkSchwartzG_zero 3, one_mul, hξ_sum, hδ, ← Real.rpow_natCast h 3]
      congr 1; norm_num
    rw [hpow5] at hsmt
    rw [hpow3] at hsmt
    have htri : h ^ 3 * |quadratureConst kernelS2 ξ - 1 / 3| ≤ C₂ * h ^ 4 + C₁ * h ^ 5 := by
      have hsub : h ^ 3 * (quadratureConst kernelS2 ξ - 1 / 3) =
          (((∫ x, g x * kernelS2 x * monomial ξ x) -
              puncturedTrapezoidal h (fun x ↦ g x * kernelS2 x * monomial ξ x)) -
            (1 / 3 : ℝ) * h ^ 3) -
          ((∫ x, g x * kernelS2 x * monomial ξ x) -
            puncturedTrapezoidal h (fun x ↦ g x * kernelS2 x * monomial ξ x) -
            h ^ 3 * quadratureConst kernelS2 ξ) := by ring
      rw [← abs_of_nonneg (pow_nonneg hh.le 3), ← abs_mul, hsub]
      exact (abs_sub _ _).trans (add_le_add havg hsmt)
    have h5_le : h ^ 5 ≤ h ^ 4 := pow_le_pow_of_le_one hh.le hh1 (by omega)
    have hfin : h ^ 3 * |quadratureConst kernelS2 ξ - 1 / 3| ≤ h ^ 3 * (K * h) := by
      calc h ^ 3 * |quadratureConst kernelS2 ξ - 1 / 3|
          ≤ C₂ * h ^ 4 + C₁ * h ^ 5 := htri
        _ ≤ C₂ * h ^ 4 + C₁ * h ^ 4 := by gcongr
        _ = h ^ 3 * (K * h) := by simp only [K]; ring
    exact (le_of_mul_le_mul_left hfin (pow_pos hh 3)).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans
        (le_of_eq (mul_div_cancel₀ ε hK_pos.ne')))
  have habs0 : |quadratureConst kernelS2 ξ - 1 / 3| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hpos
    have := hzero_eps (|quadratureConst kernelS2 ξ - 1 / 3| / 2) (half_pos (not_le.1 hpos))
    linarith
  exact sub_eq_zero.1 (abs_eq_zero.1 habs0)

/-- Six-dimensional odd-coordinate weakly singular kernel `s(x) = x₀ / ‖x‖⁶` (`δ = 1`, `κ = 1`). -/
def oddKappaKernel6D : WeaklySingularKernel 6 :=
  monomialKernel ![1, 0, 0, 0, 0, 0] 6 1 (by omega)
    (by simp [Fin.sum_univ_six])
    (by simp [Fin.sum_univ_six])
    (fun j ↦ by fin_cases j <;> simp)

@[simp]
theorem oddKappaKernel6D_apply (x : EuclideanSpace ℝ (Fin 6)) :
    oddKappaKernel6D x = x 0 / ‖x‖ ^ (6 : ℝ) := by
  simp [oddKappaKernel6D, monomial_def, Fin.prod_univ_six]

/-- Perturbed 6D radially symmetric Schwartz test function
`x ↦ (1 + ‖x‖⁴) * exp (-‖x‖⁸)` whose derivatives vanish at `0` up to order `3`. -/
def perturbedSchwartzG6D : 𝓢(EuclideanSpace ℝ (Fin 6), ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ 1 + (‖x‖ ^ 2) ^ 2)
    (benchmarkSchwartzG 6)

/-- Definitional unfolding of `perturbedSchwartzG6D`. -/
theorem perturbedSchwartzG6D_def :
    perturbedSchwartzG6D =
      SchwartzMap.smulLeftCLM ℝ (fun x : EuclideanSpace ℝ (Fin 6) ↦ 1 + (‖x‖ ^ 2) ^ 2)
        (benchmarkSchwartzG 6) := by
  rfl

@[simp]
theorem perturbedSchwartzG6D_apply (x : EuclideanSpace ℝ (Fin 6)) :
    perturbedSchwartzG6D x = (1 + ‖x‖ ^ 4) * Real.exp (-‖x‖ ^ 8) := by
  have htemp : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin 6) ↦ 1 + (‖x‖ ^ 2) ^ 2) :=
    (Function.HasTemperateGrowth.const 1).add
      ((Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin 6))).pow 2)
  rw [perturbedSchwartzG6D_def, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul,
    benchmarkSchwartzG_apply, ← pow_mul]

/-- `perturbedSchwartzG6D` is radially symmetric on `ℝ⁶`. -/
theorem isRadiallySymmetric_perturbedSchwartzG6D :
    IsRadiallySymmetric perturbedSchwartzG6D :=
  (isRadiallySymmetric_iff _).2 fun x y hxy ↦ by simp [hxy]

/-- `perturbedSchwartzG6D` evaluates to `1` at the origin. -/
theorem perturbedSchwartzG6D_zero : perturbedSchwartzG6D 0 = 1 := by
  simp

/-- Multi-index partial derivatives of `perturbedSchwartzG6D` of orders `1` through `3` vanish at
the origin. -/
theorem multiPartialDeriv_perturbedSchwartzG6D_zero (α : Fin 6 → ℕ)
    (hα1 : 1 ≤ ∑ i, α i) (hα2 : ∑ i, α i ≤ 3) :
    multiPartialDeriv α perturbedSchwartzG6D 0 = 0 := by
  let u : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ 1 + (‖x‖ ^ 2) ^ 2
  have hu_cd : ContDiff ℝ ∞ u := contDiff_const.add ((contDiff_norm_sq ℝ).pow 2)
  have hu_deriv : ∀ l : ℕ, 1 ≤ l → l ≤ 3 → iteratedFDeriv ℝ l u 0 = 0 := by
    intro l hl1 hl2
    have heq : u = (fun _ ↦ (1 : ℝ)) + fun x ↦ (‖x‖ ^ 2) ^ 2 := rfl
    rw [heq, iteratedFDeriv_add_apply (contDiff_const.contDiffAt)
      (((contDiff_norm_sq ℝ).pow 2).contDiffAt)]
    rw [iteratedFDeriv_const_of_ne (by omega : l ≠ 0),
      iteratedFDeriv_norm_sq_pow_zero 6 2 (by omega) l hl1 hl2]
    simp
  have hfun : (perturbedSchwartzG6D : EuclideanSpace ℝ (Fin 6) → ℝ) =
      u * (benchmarkSchwartzG 6 : EuclideanSpace ℝ (Fin 6) → ℝ) := by
    ext x
    rw [Pi.mul_apply, perturbedSchwartzG6D_apply, benchmarkSchwartzG_apply]
    simp only [u, ← pow_mul]
  have hprod0 : iteratedFDeriv ℝ (∑ i, α i)
      (perturbedSchwartzG6D : EuclideanSpace ℝ (Fin 6) → ℝ) 0 = 0 := by
    rw [← norm_eq_zero, hfun]
    refine le_antisymm ?_ (norm_nonneg _)
    set k : ℕ := ∑ i, α i
    have hle := norm_iteratedFDeriv_mul_le (hu_cd.of_le (mod_cast le_top))
      (((benchmarkSchwartzG 6).smooth k).of_le le_rfl)
      (0 : EuclideanSpace ℝ (Fin 6)) (n := k) le_rfl
    refine hle.trans_eq ?_
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlsum : l ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    by_cases hl0 : l = 0
    · subst hl0
      have hv0 := iteratedFDeriv_expNegNormEvenPow_zero 6 4 (by omega) hα1 (by omega)
      change (k.choose 0 : ℝ) * ‖iteratedFDeriv ℝ 0 u 0‖ *
          ‖iteratedFDeriv ℝ (k - 0) (expNegNormEvenPow 6 4 (by omega) :
            EuclideanSpace ℝ (Fin 6) → ℝ) 0‖ = 0
      simp [hv0]
    · have hu0 := hu_deriv l (Nat.pos_of_ne_zero hl0) (hlsum.trans hα2)
      simp [hu0]
  set k : ℕ := ∑ i, α i
  exact (iteratedFDeriv_eq_zero_iff_multiPartialDeriv (k := k) (m := (k : ℕ))
    le_rfl (perturbedSchwartzG6D.smooth k)).2 hprod0 α rfl

/-- Asymptotic expansion for `perturbedSchwartzG6D` with `oddKappaKernel6D` exhibiting the exact
subleading `(1 / 6) * h ^ 4` term up to `O(h ^ 8)`. -/
theorem exists_perturbedSchwartzG6D_oddKappaKernel6D_asymptotic :
    ∃ C > 0, ∀ h : ℝ, 0 < h → h ≤ 1 →
      |((1 / h ^ (2 : ℝ)) *
          ((∫ x, perturbedSchwartzG6D x * oddKappaKernel6D x *
              monomial ![1, 0, 0, 0, 0, 0] x) -
            puncturedTrapezoidal h
              (fun x ↦ perturbedSchwartzG6D x * oddKappaKernel6D x *
                monomial ![1, 0, 0, 0, 0, 0] x))) -
        (quadratureConst oddKappaKernel6D ![1, 0, 0, 0, 0, 0] + (1 / 6 : ℝ) * h ^ 4)| ≤
        C * h ^ 8 := by
  let g₆ := benchmarkSchwartzG 6
  let ξ : Fin 6 → ℕ := ![1, 0, 0, 0, 0, 0]
  have hδ : oddKappaKernel6D.δ = 1 := by
    have heq := monomialKernel_delta (by omega : 0 < 6) ξ 6 1 (by omega)
      (by simp [ξ, Fin.sum_univ_six]) (by simp [ξ, Fin.sum_univ_six])
      (fun j ↦ by fin_cases j <;> simp [ξ])
    simpa [oddKappaKernel6D, ξ, Fin.sum_univ_six] using heq
  have hξ_sum : ∑ i : Fin 6, ξ i = 1 := by simp [ξ, Fin.sum_univ_six]
  have hmon : ∀ x : EuclideanSpace ℝ (Fin 6), monomial ξ x = x 0 := fun x ↦ by
    simp [ξ, monomial_def, Fin.prod_univ_six]
  let f₁ : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ g₆ x * oddKappaKernel6D x * monomial ξ x
  let f₂ : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ g₆ x * ((x 0) ^ 2 / ‖x‖ ^ 2)
  have hsplit_fn : (fun x : EuclideanSpace ℝ (Fin 6) ↦
        perturbedSchwartzG6D x * oddKappaKernel6D x * monomial ξ x) =
      fun x ↦ f₁ x + f₂ x := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [f₁, f₂, hmon]
    · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      simp only [f₁, f₂, perturbedSchwartzG6D_apply, g₆, benchmarkSchwartzG_apply,
        oddKappaKernel6D_apply, hmon]
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hnx]
  have hf₁_int : Integrable f₁ volume :=
    integrable_mul_kernel_monomial_schwartz g₆ oddKappaKernel6D ξ
  have hf₂_int : Integrable f₂ volume :=
    integrable_schwartz_mul_coord_sq_div_norm_sq g₆ 0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := secondMainTheorem_schwartz (p := 7) g₆ oddKappaKernel6D ξ
    (fun α hα1 hα2 ↦ multiPartialDeriv_benchmarkSchwartzG_zero α hα1 hα2)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := coord_sq_div_norm_sq_sub_pow_bound (by omega : 0 < 6) g₆
    (isRadiallySymmetric_benchmarkSchwartzG 6) (benchmarkSchwartzG_zero 6) 10 (by omega)
  refine ⟨C₁ + C₂, by positivity, fun h hh _ ↦ ?_⟩
  have hf₁_sum : Summable fun β : {β : Fin 6 → ℤ // β ≠ 0} ↦ f₁ (h • EuclideanSpace.intPoint β.1) :=
    summable_puncturedTrapezoidal_schwartz g₆ oddKappaKernel6D ξ hh
  have hf₂_sum : Summable fun β : {β : Fin 6 → ℤ // β ≠ 0} ↦ f₂ (h • EuclideanSpace.intPoint β.1) :=
    summable_punctured_schwartz_mul_coord_sq_div_norm_sq g₆ 0 hh
  have hint_split :
      (∫ x, perturbedSchwartzG6D x * oddKappaKernel6D x * monomial ξ x) =
        (∫ x, f₁ x) + ∫ x, f₂ x := by
    rw [hsplit_fn, integral_add hf₁_int hf₂_int]
  have htrap_split :
      puncturedTrapezoidal h (fun x ↦ perturbedSchwartzG6D x * oddKappaKernel6D x * monomial ξ x) =
        puncturedTrapezoidal h f₁ + puncturedTrapezoidal h f₂ := by
    rw [hsplit_fn, puncturedTrapezoidal_def, puncturedTrapezoidal_def, puncturedTrapezoidal_def,
      hf₁_sum.tsum_add hf₂_sum]
    ring
  have hsmt := hC₁ h hh
  have havg := hC₂ h hh
  change |((∫ x, f₂ x) - puncturedTrapezoidal h f₂) - (1 / 6 : ℝ) * h ^ 6| ≤ C₂ * h ^ 10 at havg
  have hrpow2 : h ^ (2 : ℝ) = h ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hrpow2_pos : 0 < h ^ (2 : ℝ) := Real.rpow_pos_of_pos hh 2
  have hpow10 :
      h ^ (((7 : ℕ) : ℝ) + 1 + oddKappaKernel6D.δ + (∑ i : Fin 6, ξ i : ℕ)) = h ^ 10 := by
    rw [hδ, hξ_sum, ← Real.rpow_natCast h 10]; congr 1; norm_num
  have hpow2 : g₆ 0 * h ^ ((∑ i : Fin 6, ξ i : ℕ) + oddKappaKernel6D.δ) = h ^ (2 : ℝ) := by
    rw [benchmarkSchwartzG_zero 6, one_mul, hξ_sum, hδ]; norm_num
  rw [hpow10, hpow2] at hsmt
  have hterm1 : |(1 / h ^ (2 : ℝ)) * ((∫ x, f₁ x) - puncturedTrapezoidal h f₁) -
        quadratureConst oddKappaKernel6D ξ| ≤ C₁ * h ^ 8 := by
    have heq1 : (1 / h ^ (2 : ℝ)) * ((∫ x, f₁ x) - puncturedTrapezoidal h f₁) -
          quadratureConst oddKappaKernel6D ξ =
        (1 / h ^ (2 : ℝ)) * ((∫ x, f₁ x) - puncturedTrapezoidal h f₁ -
          h ^ (2 : ℝ) * quadratureConst oddKappaKernel6D ξ) := by
      field_simp [hrpow2_pos.ne']
    rw [heq1, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / h ^ (2 : ℝ)) * |(∫ x, f₁ x) - puncturedTrapezoidal h f₁ -
            h ^ (2 : ℝ) * quadratureConst oddKappaKernel6D ξ|
        ≤ (1 / h ^ (2 : ℝ)) * (C₁ * h ^ 10) := by gcongr
      _ = C₁ * h ^ 8 := by rw [hrpow2]; field_simp [hh.ne']
  have hterm2 : |(1 / h ^ (2 : ℝ)) * ((∫ x, f₂ x) - puncturedTrapezoidal h f₂) -
        (1 / 6 : ℝ) * h ^ 4| ≤ C₂ * h ^ 8 := by
    have heq2 : (1 / h ^ (2 : ℝ)) * ((∫ x, f₂ x) - puncturedTrapezoidal h f₂) -
          (1 / 6 : ℝ) * h ^ 4 =
        (1 / h ^ (2 : ℝ)) * (((∫ x, f₂ x) - puncturedTrapezoidal h f₂) - (1 / 6 : ℝ) * h ^ 6) := by
      rw [hrpow2]; field_simp [hh.ne']
    rw [heq2, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / h ^ (2 : ℝ)) * |((∫ x, f₂ x) - puncturedTrapezoidal h f₂) - (1 / 6 : ℝ) * h ^ 6|
        ≤ (1 / h ^ (2 : ℝ)) * (C₂ * h ^ 10) := by gcongr
      _ = C₂ * h ^ 8 := by rw [hrpow2]; field_simp [hh.ne']
  have halg : (1 / h ^ (2 : ℝ)) *
        ((∫ x, perturbedSchwartzG6D x * oddKappaKernel6D x * monomial ξ x) -
          puncturedTrapezoidal h (fun x ↦ perturbedSchwartzG6D x * oddKappaKernel6D x *
            monomial ξ x)) -
        (quadratureConst oddKappaKernel6D ξ + (1 / 6 : ℝ) * h ^ 4) =
      ((1 / h ^ (2 : ℝ)) * ((∫ x, f₁ x) - puncturedTrapezoidal h f₁) -
        quadratureConst oddKappaKernel6D ξ) +
      ((1 / h ^ (2 : ℝ)) * ((∫ x, f₂ x) - puncturedTrapezoidal h f₂) - (1 / 6 : ℝ) * h ^ 4) := by
    rw [hint_split, htrap_split]; ring
  rw [halg]
  calc _ ≤ |(1 / h ^ (2 : ℝ)) * ((∫ x, f₁ x) - puncturedTrapezoidal h f₁) -
            quadratureConst oddKappaKernel6D ξ| +
          |(1 / h ^ (2 : ℝ)) * ((∫ x, f₂ x) - puncturedTrapezoidal h f₂) - (1 / 6 : ℝ) * h ^ 4| :=
        abs_add_le _ _
    _ ≤ C₁ * h ^ 8 + C₂ * h ^ 8 := add_le_add hterm1 hterm2
    _ = (C₁ + C₂) * h ^ 8 := by ring

end AveragingAndKernels

end Papers.arxiv_2208_09753

end
