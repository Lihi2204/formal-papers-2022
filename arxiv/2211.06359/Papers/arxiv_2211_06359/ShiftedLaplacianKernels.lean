module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Perturbed Laplacian Heat, Poisson, and Fractional Subordination Kernels

Kernel theory for the shifted (perturbed) Laplacian `L = -Δ + R` with `R > 0` on
`EuclideanSpace ℝ (Fin d)`.

This module formalizes:
1. The shifted Laplacian heat kernel `h_t(x, y) = e^{-t R} W_t(x - y)` built on
   `TauCeti.heatKernel`, together with its positivity, radiality, joint measurability, uniform
   small/large-time domination, and action on the constant eigenfunction `ψ ≡ 1`.
2. The optimal integrability weight
   `Φ^L_σ(y) = exp(-√(R (1 + ‖y‖²))) / (1 + ‖y‖)^((d + 1)/2 + σ)`, together with its positivity,
   measurability, and global integrability on `ℝ^d`.
3. The special function `F_ν(z) = ∫_0^∞ e^{-s} e^{-z²/(4 s)} s^{ν - 1} ds`, its exact identity
   `F_ν(z) = 2 (z / 2)^ν K_ν(z)` in terms of Macdonald's modified Bessel function `Real.besselK`,
   and its two-sided asymptotic bound `F_ν(z) ≍ (1 + z)^{ν - 1/2} e^{-z}` for all `z > 0`.
4. The two-sided optimal Poisson kernel estimate `p^{σ,L}_t(x, y) ≍ Φ^L_σ(y)` for `R > 0`,
   `σ ∈ (0, 1)`, and `t > 0`.
5. The global subordination kernel `K(x, y) = ∫_0^∞ h_t(x, y) t^{-(1 + σ)} dt`, its off-diagonal
   size estimate `K(x, y) ≤ c / ‖x - y‖^{d + 2 σ}`, and its far-field domination
   `K(x, y) ≤ c(x) Φ^L_σ(y)` for `‖y‖ ≥ 2 max(‖x‖, 1)`.

## Main declarations

* `Papers.«arxiv-2211.06359».shiftedLaplacianHeatKernel`,
  `Papers.«arxiv-2211.06359».shiftedLaplacianWeight`,
  `Papers.«arxiv-2211.06359».shiftedLaplacianKernel`, `Papers.«arxiv-2211.06359».besselSubordFn`:
  core definitions
  and `_def` unfolding lemmas.
* `Papers.«arxiv-2211.06359».shiftedLaplacianWeight_pos`,
  `Papers.«arxiv-2211.06359».integrable_shiftedLaplacianWeight`,
  `Papers.«arxiv-2211.06359».shiftedLaplacianHeatKernel_pos`,
  `Papers.«arxiv-2211.06359».shiftedLaplacianHeatKernel_radial`,
  `Papers.«arxiv-2211.06359».measurable_shiftedLaplacianHeatKernel_uncurry`,
  `Papers.«arxiv-2211.06359».exists_shiftedLaplacianHeatKernel_le`,
  `Papers.«arxiv-2211.06359».shiftedLaplacianOp_const_one`,
  `Papers.«arxiv-2211.06359».integral_shiftedLaplacianHeatKernel_const_one`: basic kernel, weight,
  and
  eigenfunction properties.
* `Papers.«arxiv-2211.06359».integrableOn_besselSubordFn_integrand`,
  `Papers.«arxiv-2211.06359».besselSubordFn_eq_besselK`,
  `Papers.«arxiv-2211.06359».exists_bounds_besselSubordFn`: Bessel subordination integral identity
  and
  two-sided global bounds.
* `Papers.«arxiv-2211.06359».exists_bounds_shiftedLaplacianPoissonIntegral`: two-sided optimal
  Poisson
  kernel estimate against `shiftedLaplacianWeight`.
* `Papers.«arxiv-2211.06359».exists_shiftedLaplacianKernel_le_rpow`,
  `Papers.«arxiv-2211.06359».exists_shiftedLaplacianKernel_le_weight`: off-diagonal size estimate
  and
  far-field domination by `shiftedLaplacianWeight`.

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`, `\label{S_other}`):
  - `\eqref{hR}`: `Papers.«arxiv-2211.06359».shiftedLaplacianHeatKernel`.
  - `\eqref{PhiR}`: `Papers.«arxiv-2211.06359».shiftedLaplacianWeight`.
  - `\eqref{cKR}`: `Papers.«arxiv-2211.06359».shiftedLaplacianKernel`.
  - `\eqref{pkL}`: `Papers.«arxiv-2211.06359».exists_bounds_shiftedLaplacianPoissonIntegral`.
  - `\label{L_KR}`: `Papers.«arxiv-2211.06359».exists_shiftedLaplacianKernel_le_weight`.
  - `\label{R_Wt}` (with `A = ∞`):
  `Papers.«arxiv-2211.06359».exists_shiftedLaplacianKernel_le_rpow`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2211_06359

/-! ### Core definitions -/

/-- The heat kernel `h_t(x, y) = exp(-(t * R)) * W_t(x - y)` of the shifted Laplacian
`L = -Δ + R` on `EuclideanSpace ℝ (Fin d)`. -/
def shiftedLaplacianHeatKernel (d : ℕ) (R t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(t * R)) * TauCeti.heatKernel t (x - y)

/-- Unfolds `shiftedLaplacianHeatKernel` to its defining formula. -/
theorem shiftedLaplacianHeatKernel_def (d : ℕ) (R t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    shiftedLaplacianHeatKernel d R t x y =
      Real.exp (-(t * R)) * TauCeti.heatKernel t (x - y) := by rfl

/-- The optimal integrability weight
`Φ^L_σ(y) = exp(-√(R * (1 + ‖y‖²))) / (1 + ‖y‖)^((d + 1)/2 + σ)` for `L = -Δ + R`. -/
def shiftedLaplacianWeight (d : ℕ) (R σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) / (1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ)

/-- Unfolds `shiftedLaplacianWeight` to its defining formula. -/
theorem shiftedLaplacianWeight_def (d : ℕ) (R σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    shiftedLaplacianWeight d R σ y =
      Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) / (1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ) := by rfl

/-- The global subordination kernel `K(x, y) = ∫_{t > 0} h_t(x, y) / t^{1 + σ} dt` associated with
the shifted Laplacian `L = -Δ + R`. -/
def shiftedLaplacianKernel (d : ℕ) (R σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), shiftedLaplacianHeatKernel d R t x y / t ^ (1 + σ)

/-- Unfolds `shiftedLaplacianKernel` to its defining integral over `(0, ∞)`. -/
theorem shiftedLaplacianKernel_def (d : ℕ) (R σ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    shiftedLaplacianKernel d R σ x y =
      ∫ t in Set.Ioi (0 : ℝ), shiftedLaplacianHeatKernel d R t x y / t ^ (1 + σ) := by rfl

/-- The Bessel subordination special function
`F_ν(z) = ∫_{s > 0} exp(-s) * exp(-(z² / (4 s))) * s^{ν - 1} ds`. -/
def besselSubordFn (ν z : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s))) * s ^ (ν - 1)

/-- Unfolds `besselSubordFn` to its defining integral over `(0, ∞)`. -/
theorem besselSubordFn_def (ν z : ℝ) :
    besselSubordFn ν z =
      ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s))) * s ^ (ν - 1) := by rfl

/-! ### Basic properties of the weight, heat kernel, and constant eigenfunction -/

/-- `shiftedLaplacianWeight` is strictly positive everywhere. -/
theorem shiftedLaplacianWeight_pos (d : ℕ) (R σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 < shiftedLaplacianWeight d R σ y := by
  rw [shiftedLaplacianWeight_def]
  have h1 : (0 : ℝ) < 1 + ‖y‖ := by positivity
  exact div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos h1 _)

/-- `shiftedLaplacianWeight` is nonnegative everywhere. -/
theorem shiftedLaplacianWeight_nonneg (d : ℕ) (R σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ shiftedLaplacianWeight d R σ y :=
  (shiftedLaplacianWeight_pos d R σ y).le

/-- `shiftedLaplacianWeight` is continuous. -/
theorem continuous_shiftedLaplacianWeight (d : ℕ) (R σ : ℝ) :
    Continuous (shiftedLaplacianWeight d R σ) := by
  unfold shiftedLaplacianWeight
  refine Continuous.div ?_ ?_ fun y ↦
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)) _).ne'
  · exact Real.continuous_exp.comp (Continuous.neg (Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))))
  · exact (continuous_const.add continuous_norm).rpow_const fun y ↦
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg y)).ne'

/-- `shiftedLaplacianWeight` is measurable. -/
theorem measurable_shiftedLaplacianWeight (d : ℕ) (R σ : ℝ) :
    Measurable (shiftedLaplacianWeight d R σ) :=
  (continuous_shiftedLaplacianWeight d R σ).measurable

/-- For `R > 0` and any `σ : ℝ`, `shiftedLaplacianWeight d R σ` is globally integrable on `ℝ^d`. -/
theorem integrable_shiftedLaplacianWeight (d : ℕ) {R : ℝ} (hR : 0 < R) (σ : ℝ) :
    Integrable (shiftedLaplacianWeight d R σ) := by
  let p : ℝ := ((d : ℝ) + 1) / 2 + σ
  let m : ℕ := Nat.ceil (max (-(p) + (d : ℝ) + 1) 0)
  have hm_ge : (d : ℝ) + 1 ≤ (m : ℝ) + p := by
    have h1 : max (-p + (d : ℝ) + 1) 0 ≤ (m : ℝ) := Nat.le_ceil _
    linarith [le_max_left (-p + (d : ℝ) + 1) 0]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖y‖) ^ (-((d : ℝ) + 1))) :=
    integrable_one_add_norm hfin
  let a : ℝ := Real.sqrt R
  have ha : 0 < a := Real.sqrt_pos.mpr hR
  let C : ℝ := Real.exp a * (m.factorial : ℝ) / a ^ m
  refine (hbase.const_mul C).mono' (continuous_shiftedLaplacianWeight d R σ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (shiftedLaplacianWeight_pos d R σ y), shiftedLaplacianWeight_def]
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have h1y : 0 < 1 + ‖y‖ := by linarith
  have hsqrt : a * ‖y‖ ≤ Real.sqrt (R * (1 + ‖y‖ ^ 2)) := by
    rw [Real.sqrt_mul hR.le]
    have hnorm : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    exact mul_le_mul_of_nonneg_left hnorm ha.le
  have hexp1 : Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) ≤ Real.exp (-(a * ‖y‖)) :=
    Real.exp_le_exp.mpr (neg_le_neg hsqrt)
  have hexp2 : Real.exp (-(a * ‖y‖)) ≤ C * (1 + ‖y‖) ^ (-(m : ℝ)) := by
    have hpos : 0 < a * (1 + ‖y‖) := mul_pos ha h1y
    have hpow := Real.pow_div_factorial_le_exp (a * (1 + ‖y‖)) hpos.le m
    have hinv : Real.exp (-(a * (1 + ‖y‖))) ≤ (m.factorial : ℝ) / (a * (1 + ‖y‖)) ^ m := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hpos m), inv_mul_le_iff₀ (Real.exp_pos _)]
      have hfac : (0 : ℝ) < m.factorial := by positivity
      rw [div_le_iff₀ hfac] at hpow
      linarith
    have hsplit : Real.exp (-(a * ‖y‖)) = Real.exp a * Real.exp (-(a * (1 + ‖y‖))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc Real.exp a * Real.exp (-(a * (1 + ‖y‖)))
        ≤ Real.exp a * ((m.factorial : ℝ) / (a * (1 + ‖y‖)) ^ m) :=
          mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
      _ = C * (1 + ‖y‖) ^ (-(m : ℝ)) := by
          rw [mul_pow, Real.rpow_neg h1y.le, Real.rpow_natCast]
          dsimp only [C]
          field_simp [pow_ne_zero m ha.ne', pow_ne_zero m h1y.ne']
  have hrpow : (1 + ‖y‖) ^ (-(m : ℝ)) / (1 + ‖y‖) ^ p ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 1)) := by
    rw [← Real.rpow_sub h1y]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) / (1 + ‖y‖) ^ p
      ≤ (C * (1 + ‖y‖) ^ (-(m : ℝ))) / (1 + ‖y‖) ^ p :=
        div_le_div_of_nonneg_right (hexp1.trans hexp2) (Real.rpow_pos_of_pos h1y _).le
    _ = C * ((1 + ‖y‖) ^ (-(m : ℝ)) / (1 + ‖y‖) ^ p) := by ring
    _ ≤ C * (1 + ‖y‖) ^ (-((d : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- `shiftedLaplacianHeatKernel` is strictly positive for `t > 0`. -/
theorem shiftedLaplacianHeatKernel_pos (d : ℕ) (R : ℝ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 < shiftedLaplacianHeatKernel d R t x y := by
  rw [shiftedLaplacianHeatKernel_def]
  exact mul_pos (Real.exp_pos _) (TauCeti.heatKernel_pos ht (x - y))

/-- `shiftedLaplacianHeatKernel` is nonnegative for `t > 0`. -/
theorem shiftedLaplacianHeatKernel_nonneg (d : ℕ) (R : ℝ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : 0 ≤ shiftedLaplacianHeatKernel d R t x y :=
  (shiftedLaplacianHeatKernel_pos d R ht x y).le

/-- Radial symmetry of the shifted Laplacian heat kernel around `x`:
`h_t(x, x + z) = h_t(x, x - z)`. -/
@[simp]
theorem shiftedLaplacianHeatKernel_radial (d : ℕ) (R t : ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    shiftedLaplacianHeatKernel d R t x (x + z) =
      shiftedLaplacianHeatKernel d R t x (x - z) := by
  rw [shiftedLaplacianHeatKernel_def, shiftedLaplacianHeatKernel_def,
    sub_add_cancel_left, sub_sub_cancel, TauCeti.heatKernel_neg]

/-- Joint measurability of `(t, y) ↦ h_t(x, y)`. -/
theorem measurable_shiftedLaplacianHeatKernel_uncurry (d : ℕ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (Function.uncurry fun t y ↦ shiftedLaplacianHeatKernel d R t x y) := by
  have h1 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(p.1 * R))) :=
    (Real.continuous_exp.comp (Continuous.neg (continuous_fst.mul continuous_const))).measurable
  have h2 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2)) :=
    ((measurable_const.mul measurable_fst).pow_const _)
  have h3 : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1))) := by
    refine Real.measurable_exp.comp ?_
    refine Measurable.div ?_ (measurable_const.mul measurable_fst)
    exact ((continuous_const.sub continuous_snd).norm.pow 2).neg.measurable
  have hfun : (Function.uncurry fun t y ↦ shiftedLaplacianHeatKernel d R t x y) =
      fun p ↦ Real.exp (-(p.1 * R)) *
        ((4 * Real.pi * p.1) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
          Real.exp (-‖x - p.2‖ ^ 2 / (4 * p.1))) := by
    ext ⟨t, y⟩
    simp only [Function.uncurry, shiftedLaplacianHeatKernel_def, TauCeti.heatKernel_apply]
  rw [hfun]
  exact h1.mul (h2.mul h3)

/-- Uniform small/large-time upper bound `h_t(x, y) ≤ C (1 + t^{-d/2})` for `R > 0` and `t > 0`. -/
theorem exists_shiftedLaplacianHeatKernel_le (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ t > 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      shiftedLaplacianHeatKernel d R t x y ≤ C * (1 + t ^ (-(d : ℝ) / 2)) := by
  let C : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2)
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC, fun t ht x y ↦ ?_⟩
  rw [shiftedLaplacianHeatKernel_def]
  have hexp : Real.exp (-(t * R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ht hR).le)
  have hhk : TauCeti.heatKernel t (x - y) ≤ C * t ^ (-(d : ℝ) / 2) := by
    have hle := TauCeti.heatKernel_le ht (x - y)
    rw [finrank_euclideanSpace_fin, Real.mul_rpow (by positivity) ht.le] at hle
    exact hle
  have htpow : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht.le _
  calc Real.exp (-(t * R)) * TauCeti.heatKernel t (x - y)
      ≤ 1 * (C * t ^ (-(d : ℝ) / 2)) :=
        mul_le_mul hexp hhk (TauCeti.heatKernel_pos ht (x - y)).le zero_le_one
    _ = C * t ^ (-(d : ℝ) / 2) := one_mul _
    _ ≤ C * (1 + t ^ (-(d : ℝ) / 2)) := by nlinarith

/-- The constant function `ψ ≡ 1` is an eigenfunction of `L = -Δ + R` with eigenvalue `R`. -/
theorem shiftedLaplacianOp_const_one (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    -(Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x) + R * 1 = R * 1 := by
  have hlap : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hfderiv : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 := by
      ext y v; simp
    rw [hfderiv]
    simp
  rw [hlap, neg_zero, zero_add]

/-- Action of the shifted Laplacian heat semigroup on the constant function `ψ ≡ 1`:
`∫ y, h_t(x, y) * 1 = exp(-t * R) * 1` for `t > 0`. -/
theorem integral_shiftedLaplacianHeatKernel_const_one (d : ℕ) (R : ℝ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), shiftedLaplacianHeatKernel d R t x y * 1 =
      Real.exp (-t * R) * 1 := by
  simp_rw [mul_one, shiftedLaplacianHeatKernel_def, integral_const_mul,
    integral_sub_left_eq_self (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel t y) volume x,
    TauCeti.integral_heatKernel ht, mul_one, neg_mul]

/-! ### Bessel subordination function `F_ν(z)` and its two-sided asymptotic bounds -/

private lemma besselSubordFn_subst_eq {ν z : ℝ} (hz : 0 < z) (u : ℝ) :
    ((z / 2) * Real.exp u) *
        (Real.exp (-((z / 2) * Real.exp u)) *
          Real.exp (-(z ^ 2 / (4 * ((z / 2) * Real.exp u)))) *
          ((z / 2) * Real.exp u) ^ (ν - 1)) =
      (z / 2) ^ ν * Real.exp (-z * Real.cosh u + ν * u) := by
  have hz2 : 0 < z / 2 := half_pos hz
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have harg : -((z / 2) * Real.exp u) + -(z ^ 2 / (4 * ((z / 2) * Real.exp u))) =
      -z * Real.cosh u := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp [hz.ne', hexp_pos.ne']
    ring
  have hpow : ((z / 2) * Real.exp u) * ((z / 2) * Real.exp u) ^ (ν - 1) =
      (z / 2) ^ ν * Real.exp (ν * u) := by
    have hmul : 0 < (z / 2) * Real.exp u := mul_pos hz2 hexp_pos
    rw [mul_comm ((z / 2) * Real.exp u), ← Real.rpow_add_one hmul.ne', sub_add_cancel,
      Real.mul_rpow hz2.le hexp_pos.le, ← Real.exp_mul, mul_comm u ν]
  calc ((z / 2) * Real.exp u) *
          (Real.exp (-((z / 2) * Real.exp u)) *
            Real.exp (-(z ^ 2 / (4 * ((z / 2) * Real.exp u)))) *
            ((z / 2) * Real.exp u) ^ (ν - 1))
      = (Real.exp (-((z / 2) * Real.exp u)) *
          Real.exp (-(z ^ 2 / (4 * ((z / 2) * Real.exp u))))) *
          (((z / 2) * Real.exp u) * ((z / 2) * Real.exp u) ^ (ν - 1)) := by ring
    _ = Real.exp (-z * Real.cosh u) * ((z / 2) ^ ν * Real.exp (ν * u)) := by
        rw [← Real.exp_add, harg, hpow]
    _ = (z / 2) ^ ν * Real.exp (-z * Real.cosh u + ν * u) := by
        rw [Real.exp_add]; ring

private lemma integrable_exp_neg_mul_cosh_add_mul' (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    Integrable (fun u : ℝ ↦ Real.exp (-z * Real.cosh u + ν * u)) := by
  have hIoi_aux : ∀ μ : ℝ,
      IntegrableOn (fun u : ℝ ↦ Real.exp (-z * Real.cosh u + μ * u)) (Set.Ioi 0) := by
    intro μ
    have hpos := Real.integrableOn_exp_neg_mul_cosh_mul_cosh μ hz
    refine (hpos.const_mul 2).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_add]
    have h1 : Real.exp (μ * u) ≤ 2 * Real.cosh (μ * u) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(μ * u))]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-z * Real.cosh u)).le
    linarith
  have hIoi := hIoi_aux ν
  have hneg := hIoi_aux (-ν)
  have hIic : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * Real.cosh u + ν * u)) (Set.Iic 0) := by
    have hIci : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * Real.cosh u + (-ν) * u)) (Set.Ici 0) :=
      hneg.congr_set_ae Ioi_ae_eq_Ici.symm
    have himg : (fun u : ℝ ↦ -u) '' Set.Ici (0 : ℝ) = Set.Iic 0 := by
      ext y; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
      constructor
      · rintro ⟨u, hu, rfl⟩; linarith
      · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici
      (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt) (fun _ _ _ _ h ↦ neg_injective h)]
    refine IntegrableOn.congr_fun hIci (fun u _ ↦ ?_) measurableSet_Ici
    simp only [abs_neg, abs_one, one_smul, Real.cosh_neg]
    congr 1; ring
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- The integrand defining `besselSubordFn ν z` is integrable on `(0, ∞)` for `z > 0`. -/
theorem integrableOn_besselSubordFn_integrand (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s))) * s ^ (ν - 1))
      (Set.Ioi 0) volume := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s))) * s ^ (ν - 1)
  have h1 : Integrable (fun u : ℝ ↦ Real.exp u • g ((z / 2) * Real.exp u)) := by
    have hint := (integrable_exp_neg_mul_cosh_add_mul' ν hz).const_mul ((z / 2) ^ ν / (z / 2))
    refine hint.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    have hz2 : (z / 2) ≠ 0 := (half_pos hz).ne'
    have hsub := besselSubordFn_subst_eq (ν := ν) hz u
    dsimp only [g, smul_eq_mul]
    have hmul : (z / 2) * (Real.exp u *
        (Real.exp (-((z / 2) * Real.exp u)) *
          Real.exp (-(z ^ 2 / (4 * ((z / 2) * Real.exp u)))) *
          ((z / 2) * Real.exp u) ^ (ν - 1))) =
        (z / 2) ^ ν * Real.exp (-z * Real.cosh u + ν * u) := by
      simpa [mul_assoc] using hsub
    calc (z / 2) ^ ν / (z / 2) * Real.exp (-z * Real.cosh u + ν * u)
        = ((z / 2) ^ ν * Real.exp (-z * Real.cosh u + ν * u)) / (z / 2) := by ring
      _ = ((z / 2) * (Real.exp u *
            (Real.exp (-((z / 2) * Real.exp u)) *
              Real.exp (-(z ^ 2 / (4 * ((z / 2) * Real.exp u)))) *
              ((z / 2) * Real.exp u) ^ (ν - 1)))) / (z / 2) := by rw [hmul]
      _ = Real.exp u *
            (Real.exp (-((z / 2) * Real.exp u)) *
              Real.exp (-(z ^ 2 / (4 * ((z / 2) * Real.exp u)))) *
              ((z / 2) * Real.exp u) ^ (ν - 1)) := mul_div_cancel_left₀ _ hz2
  have h2 : IntegrableOn (fun s : ℝ ↦ g ((z / 2) * s)) (Set.Ioi 0) :=
    (integrable_comp_exp (fun s ↦ g ((z / 2) * s))).mp h1
  have hz2 : 0 < z / 2 := half_pos hz
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun s : ℝ ↦ (z / 2) * s) (z / 2) (Set.Ioi 0) s := by
    intro s _
    exact (((hasDerivAt_id s).const_mul (z / 2)).congr_deriv (mul_one _)).hasDerivWithinAt
  have h3 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
    (fun s₁ _ s₂ _ h ↦ mul_left_cancel₀ hz2.ne' h) g
  have himg : (fun s : ℝ ↦ (z / 2) * s) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact mul_pos hz2 hs
    · intro hy; exact ⟨y / (z / 2), div_pos hy hz2, mul_div_cancel₀ y hz2.ne'⟩
  rw [himg] at h3
  rw [h3]
  have h4 : IntegrableOn (fun x : ℝ ↦ (z / 2) * g ((z / 2) * x)) (Set.Ioi 0) := h2.const_mul (z / 2)
  refine IntegrableOn.congr_fun h4 (fun s _ ↦ ?_) measurableSet_Ioi
  simp [abs_of_pos hz2, smul_eq_mul]

/-- Exact Bessel representation `F_ν(z) = 2 * (z / 2) ^ ν * K_ν(z)` for `z > 0`. -/
theorem besselSubordFn_eq_besselK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    besselSubordFn ν z = 2 * (z / 2) ^ ν * Real.besselK ν z := by
  have hz2 : 0 < z / 2 := half_pos hz
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * Real.exp (-(z ^ 2 / (4 * s))) * s ^ (ν - 1)
  have hscale : ∫ s in Set.Ioi (0 : ℝ), g s =
      (z / 2) * ∫ s in Set.Ioi (0 : ℝ), g ((z / 2) * s) := by
    have h := integral_comp_mul_left_Ioi g 0 hz2
    simp only [mul_zero, smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hz2.ne', one_mul]
  have hexp_sub : ∫ s in Set.Ioi (0 : ℝ), g ((z / 2) * s) =
      ∫ u : ℝ, Real.exp u * g ((z / 2) * Real.exp u) := by
    simpa [smul_eq_mul] using (integral_comp_exp (fun s ↦ g ((z / 2) * s))).symm
  have hline : besselSubordFn ν z =
      (z / 2) ^ ν * ∫ u : ℝ, Real.exp (-z * Real.cosh u + ν * u) := by
    rw [besselSubordFn_def]
    change ∫ s in Set.Ioi (0 : ℝ), g s = _
    rw [hscale, hexp_sub, ← integral_const_mul, ← integral_const_mul]
    congr 1
    ext u
    have hsub := besselSubordFn_subst_eq (ν := ν) hz u
    dsimp only [g]
    simpa [mul_assoc] using hsub
  have hint_all := integrable_exp_neg_mul_cosh_add_mul' ν hz
  have hsplit : ∫ u : ℝ, Real.exp (-z * Real.cosh u + ν * u) =
      (∫ u in Set.Iic (0 : ℝ), Real.exp (-z * Real.cosh u + ν * u)) +
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u + ν * u) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn]
  have hneg_eq : ∫ u in Set.Iic (0 : ℝ), Real.exp (-z * Real.cosh u + ν * u) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-z * Real.cosh u + -(ν * u)) := by
    have h1 : ∫ u in Set.Iic (0 : ℝ), Real.exp (-z * Real.cosh u + ν * u) =
        ∫ u in Set.Ici (0 : ℝ), Real.exp (-z * Real.cosh u + -(ν * u)) := by
      have himg : (fun u : ℝ ↦ -u) '' Set.Ici (0 : ℝ) = Set.Iic 0 := by
        ext y; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
        constructor
        · rintro ⟨u, hu, rfl⟩; linarith
        · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
      rw [← himg]
      have hsub := integral_image_eq_integral_abs_deriv_smul (measurableSet_Ici (a := (0 : ℝ)))
        (f := fun u : ℝ ↦ -u) (f' := fun _ ↦ (-1 : ℝ))
        (fun u _ ↦ (hasDerivAt_neg u).hasDerivWithinAt)
        (fun u₁ _ u₂ _ h ↦ neg_injective h)
        (fun u ↦ Real.exp (-z * Real.cosh u + ν * u))
      rw [hsub]
      refine setIntegral_congr_fun (measurableSet_Ici (a := (0 : ℝ))) fun u _ ↦ ?_
      simp only [abs_neg, abs_one, one_smul, Real.cosh_neg, mul_neg]
    rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hcomb : ∫ u : ℝ, Real.exp (-z * Real.cosh u + ν * u) = 2 * Real.besselK ν z := by
    rw [hsplit, hneg_eq]
    have hI1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * Real.cosh u + -(ν * u))) (Set.Ioi 0) := by
      simpa [neg_mul] using (integrable_exp_neg_mul_cosh_add_mul' (-ν) hz).integrableOn
    have hI2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-z * Real.cosh u + ν * u)) (Set.Ioi 0) :=
      hint_all.integrableOn
    rw [← integral_add hI1 hI2, Real.besselK_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.exp_add, Real.exp_add, Real.cosh_eq (ν * u)]
    ring
  rw [hline, hcomb]
  ring

private lemma besselSubordFn_anti_right {ν : ℝ} {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (h12 : z₁ ≤ z₂) :
    besselSubordFn ν z₂ ≤ besselSubordFn ν z₁ := by
  have hz₂ : 0 < z₂ := hz₁.trans_le h12
  rw [besselSubordFn_def, besselSubordFn_def]
  refine setIntegral_mono_on (integrableOn_besselSubordFn_integrand ν hz₂)
    (integrableOn_besselSubordFn_integrand ν hz₁) measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hsq : z₁ ^ 2 ≤ z₂ ^ 2 := sq_le_sq' (by linarith) h12
  have hexp : Real.exp (-(z₂ ^ 2 / (4 * s))) ≤ Real.exp (-(z₁ ^ 2 / (4 * s))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))
  have hspos : 0 ≤ s ^ (ν - 1) := Real.rpow_nonneg hs.le _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le) hspos

private lemma besselSubordFn_pos {ν z : ℝ} (hz : 0 < z) : 0 < besselSubordFn ν z := by
  rw [besselSubordFn_eq_besselK ν hz]
  exact mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos (half_pos hz) ν))
    (Real.besselK_pos ν hz)

private lemma besselSubordFn_le_Gamma {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) :
    besselSubordFn ν z ≤ Real.Gamma ν := by
  rw [besselSubordFn_def, Real.Gamma_eq_integral hν]
  refine setIntegral_mono_on (integrableOn_besselSubordFn_integrand ν hz)
    (Real.GammaIntegral_convergent hν) measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hexp : Real.exp (-(z ^ 2 / (4 * s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg z) (by positivity)))
  have hspos : 0 ≤ s ^ (ν - 1) := Real.rpow_nonneg hs.le _
  have h1 := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-s)).le
  rw [mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 hspos

private lemma rpow_ratio_bounds {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    {m M : ℝ} (hm : 0 < m) (hlo : m * b ≤ a) (hhi : a ≤ M * b) :
    min (m ^ α) (M ^ α) * b ^ α ≤ a ^ α ∧ a ^ α ≤ max (m ^ α) (M ^ α) * b ^ α := by
  have hM : 0 < M := by
    have : m * b ≤ M * b := hlo.trans hhi
    nlinarith
  rcases le_or_gt 0 α with hα | hα
  · constructor
    · calc min (m ^ α) (M ^ α) * b ^ α
          ≤ m ^ α * b ^ α := by gcongr; exact min_le_left _ _
        _ = (m * b) ^ α := (Real.mul_rpow hm.le hb.le).symm
        _ ≤ a ^ α := Real.rpow_le_rpow (by positivity) hlo hα
    · calc a ^ α
          ≤ (M * b) ^ α := Real.rpow_le_rpow ha.le hhi hα
        _ = M ^ α * b ^ α := Real.mul_rpow hM.le hb.le
        _ ≤ max (m ^ α) (M ^ α) * b ^ α := by gcongr; exact le_max_right _ _
  · constructor
    · calc min (m ^ α) (M ^ α) * b ^ α
          ≤ M ^ α * b ^ α := by gcongr; exact min_le_right _ _
        _ = (M * b) ^ α := (Real.mul_rpow hM.le hb.le).symm
        _ ≤ a ^ α := Real.rpow_le_rpow_of_nonpos ha hhi hα.le
    · calc a ^ α
          ≤ (m * b) ^ α := Real.rpow_le_rpow_of_nonpos (by positivity) hlo hα.le
        _ = m ^ α * b ^ α := Real.mul_rpow hm.le hb.le
        _ ≤ max (m ^ α) (M ^ α) * b ^ α := by gcongr; exact le_max_left _ _

/-- Global two-sided asymptotic bound for `besselSubordFn ν z` when `ν > 0`:
there exist `c₁, c₂ > 0` such that for all `z > 0`,
`c₁ * (1 + z)^(ν - 1/2) * exp(-z) ≤ F_ν(z) ≤ c₂ * (1 + z)^(ν - 1/2) * exp(-z)`. -/
theorem exists_bounds_besselSubordFn {ν : ℝ} (hν : 0 < ν) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ z > 0,
      c₁ * (1 + z) ^ (ν - 1 / 2) * Real.exp (-z) ≤ besselSubordFn ν z ∧
      besselSubordFn ν z ≤ c₂ * (1 + z) ^ (ν - 1 / 2) * Real.exp (-z) := by
  obtain ⟨C, hC, hasymp⟩ := Real.exists_abs_besselK_sub_leading_le ν
  let A : ℝ := Real.sqrt (Real.pi / 2)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  let Z : ℝ := max 1 (2 * C / A)
  have hZ1 : 1 ≤ Z := le_max_left _ _
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ1
  have hCZ : C / Z ≤ A / 2 := by
    have h2 : 2 * C / A ≤ Z := le_max_right _ _
    rw [div_le_iff₀ hZpos]
    rw [div_le_iff₀ hA] at h2
    linarith
  have hlarge : ∀ z ≥ Z,
      (A / 2) * z ^ (-(1 : ℝ) / 2) * Real.exp (-z) ≤ Real.besselK ν z ∧
      Real.besselK ν z ≤ (3 * A / 2) * z ^ (-(1 : ℝ) / 2) * Real.exp (-z) := by
    intro z hzZ
    have hz1 : 1 ≤ z := hZ1.trans hzZ
    have hz : 0 < z := zero_lt_one.trans_le hz1
    have hbd := hasymp z hz1
    have hlead : Real.sqrt (Real.pi / (2 * z)) = A * z ^ (-(1 : ℝ) / 2) := by
      rw [show Real.pi / (2 * z) = (Real.pi / 2) / z by ring,
        Real.sqrt_div (by positivity), Real.sqrt_eq_rpow z, div_eq_mul_inv,
        ← Real.rpow_neg hz.le, neg_div]
    have herr : C * z ^ (-(3 : ℝ) / 2) ≤ (A / 2) * z ^ (-(1 : ℝ) / 2) := by
      have hzpow : z ^ (-(3 : ℝ) / 2) = z⁻¹ * z ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_neg_one z, ← Real.rpow_add hz]
        congr 1; norm_num
      rw [hzpow, ← mul_assoc]
      have hCz : C * z⁻¹ ≤ A / 2 := by
        rw [← div_eq_mul_inv]
        exact (div_le_div_of_nonneg_left hC.le hZpos hzZ).trans hCZ
      exact mul_le_mul_of_nonneg_right hCz (Real.rpow_nonneg hz.le _)
    rw [hlead, abs_le] at hbd
    have herr' : C * z ^ (-(3 : ℝ) / 2) * Real.exp (-z) ≤
        (A / 2) * z ^ (-(1 : ℝ) / 2) * Real.exp (-z) :=
      mul_le_mul_of_nonneg_right herr (Real.exp_pos _).le
    constructor <;> linarith
  let α : ℝ := ν - 1 / 2
  let p_lo : ℝ := min ((1 / 2 : ℝ) ^ α) ((1 : ℝ) ^ α)
  let p_hi : ℝ := max ((1 / 2 : ℝ) ^ α) ((1 : ℝ) ^ α)
  have hp_lo : 0 < p_lo := lt_min (by positivity) (by positivity)
  have hp_hi : 0 < p_hi := lt_max_of_lt_left (by positivity)
  let K_lo_large : ℝ := 2 * (2 : ℝ) ^ (-ν) * (A / 2) * p_lo
  let K_hi_large : ℝ := 2 * (2 : ℝ) ^ (-ν) * (3 * A / 2) * p_hi
  let M_pow_hi : ℝ := (1 + Z) ^ |α|
  let M_pow_lo : ℝ := (1 + Z) ^ (-|α|)
  have hF_Z_pos : 0 < besselSubordFn ν Z := besselSubordFn_pos hZpos
  have hG_pos : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  let K_lo_small : ℝ := besselSubordFn ν Z / M_pow_hi
  let K_hi_small : ℝ := Real.Gamma ν * Real.exp Z / M_pow_lo
  let c₁ : ℝ := min K_lo_large K_lo_small
  let c₂ : ℝ := max K_hi_large K_hi_small
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂ : 0 < c₂ := lt_max_of_lt_left (by positivity)
  refine ⟨c₁, hc₁, c₂, hc₂, fun z hz ↦ ?_⟩
  have h1z_pos : 0 < 1 + z := by linarith
  rcases le_or_gt Z z with hzZ | hzZ
  · have hz1 : 1 ≤ z := hZ1.trans hzZ
    have hK := hlarge z hzZ
    have hp := rpow_ratio_bounds (α := α) (m := 1 / 2) (M := 1) hz h1z_pos
      (by positivity) (by linarith) (by linarith)
    have hF_eq : besselSubordFn ν z = 2 * (2 : ℝ) ^ (-ν) * z ^ ν * Real.besselK ν z := by
      rw [besselSubordFn_eq_besselK ν hz, Real.div_rpow hz.le zero_le_two,
        div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
      ring
    have hz_comb : z ^ ν * z ^ (-(1 : ℝ) / 2) = z ^ α := by
      rw [← Real.rpow_add hz]; congr 1; dsimp only [α]; ring
    constructor
    · calc c₁ * (1 + z) ^ α * Real.exp (-z)
          ≤ K_lo_large * (1 + z) ^ α * Real.exp (-z) := by
            gcongr; exact min_le_left _ _
        _ = (2 * (2 : ℝ) ^ (-ν) * (A / 2)) * (p_lo * (1 + z) ^ α) * Real.exp (-z) := by
            dsimp only [K_lo_large]; ring
        _ ≤ (2 * (2 : ℝ) ^ (-ν) * (A / 2)) * z ^ α * Real.exp (-z) := by
            gcongr; exact hp.1
        _ = 2 * (2 : ℝ) ^ (-ν) * z ^ ν * ((A / 2) * z ^ (-(1 : ℝ) / 2) * Real.exp (-z)) := by
            rw [← hz_comb]; ring
        _ ≤ 2 * (2 : ℝ) ^ (-ν) * z ^ ν * Real.besselK ν z := by
            gcongr; exact hK.1
        _ = besselSubordFn ν z := hF_eq.symm
    · calc besselSubordFn ν z
          = 2 * (2 : ℝ) ^ (-ν) * z ^ ν * Real.besselK ν z := hF_eq
        _ ≤ 2 * (2 : ℝ) ^ (-ν) * z ^ ν *
              ((3 * A / 2) * z ^ (-(1 : ℝ) / 2) * Real.exp (-z)) := by
            gcongr; exact hK.2
        _ = (2 * (2 : ℝ) ^ (-ν) * (3 * A / 2)) * z ^ α * Real.exp (-z) := by
            rw [← hz_comb]; ring
        _ ≤ (2 * (2 : ℝ) ^ (-ν) * (3 * A / 2)) * (p_hi * (1 + z) ^ α) * Real.exp (-z) := by
            gcongr; exact hp.2
        _ = K_hi_large * (1 + z) ^ α * Real.exp (-z) := by
            dsimp only [K_hi_large]; ring
        _ ≤ c₂ * (1 + z) ^ α * Real.exp (-z) := by
            gcongr; exact le_max_left _ _
  · have h1z_ge : 1 ≤ 1 + z := by linarith
    have h1z_le : 1 + z ≤ 1 + Z := by linarith
    have hpow_hi : (1 + z) ^ α ≤ M_pow_hi := by
      dsimp only [M_pow_hi]
      calc (1 + z) ^ α
          ≤ (1 + z) ^ |α| := Real.rpow_le_rpow_of_exponent_le h1z_ge (le_abs_self _)
        _ ≤ (1 + Z) ^ |α| := Real.rpow_le_rpow h1z_pos.le h1z_le (abs_nonneg _)
    have hpow_lo : M_pow_lo ≤ (1 + z) ^ α := by
      dsimp only [M_pow_lo]
      calc (1 + Z) ^ (-|α|)
          ≤ (1 + z) ^ (-|α|) :=
            Real.rpow_le_rpow_of_nonpos h1z_pos h1z_le (neg_nonpos.mpr (abs_nonneg _))
        _ ≤ (1 + z) ^ α :=
            Real.rpow_le_rpow_of_exponent_le h1z_ge (neg_abs_le _)
    have hexp_le1 : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_geZ : Real.exp (-Z) ≤ Real.exp (-z) := Real.exp_le_exp.mpr (by linarith)
    constructor
    · calc c₁ * (1 + z) ^ α * Real.exp (-z)
          ≤ K_lo_small * (1 + z) ^ α * Real.exp (-z) := by
            gcongr; exact min_le_right _ _
        _ ≤ K_lo_small * M_pow_hi * 1 := by
            gcongr
        _ = besselSubordFn ν Z := by
            dsimp only [K_lo_small]
            rw [mul_one, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne']
        _ ≤ besselSubordFn ν z := besselSubordFn_anti_right hz hzZ.le
    · calc besselSubordFn ν z
          ≤ Real.Gamma ν := besselSubordFn_le_Gamma hν hz
        _ = (Real.Gamma ν * Real.exp Z / M_pow_lo) * M_pow_lo * Real.exp (-Z) := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne',
              mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ K_hi_small * (1 + z) ^ α * Real.exp (-z) := by
            dsimp only [K_hi_small]; gcongr
        _ ≤ c₂ * (1 + z) ^ α * Real.exp (-z) := by
            gcongr; exact le_max_right _ _

/-! ### Change-of-variables bridge from heat-kernel subordination to `besselSubordFn` -/

private lemma integral_exp_neg_subord_eq_besselSubordFn {R A ν : ℝ}
    (hR : 0 < R) (hA : 0 < A) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(s * R)) * Real.exp (-(A / (4 * s))) / s ^ (1 + ν))
      (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(s * R)) * Real.exp (-(A / (4 * s))) / s ^ (1 + ν) =
      (4 / A) ^ ν * besselSubordFn ν (Real.sqrt (R * A)) := by
  let a : ℝ := A / 4
  have ha : 0 < a := by positivity
  let f : ℝ → ℝ := fun s ↦ Real.exp (-(s * R)) * Real.exp (-(A / (4 * s))) / s ^ (1 + ν)
  let g : ℝ → ℝ := fun u ↦
    Real.exp (-u) * Real.exp (-((Real.sqrt (R * A)) ^ 2 / (4 * u))) * u ^ (ν - 1)
  have hsqrt_sq : (Real.sqrt (R * A)) ^ 2 = R * A := Real.sq_sqrt (mul_pos hR hA).le
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun u : ℝ ↦ a / u) (-(a / u ^ 2)) (Set.Ioi 0) u := by
    intro u (hu : 0 < u)
    have h1 := ((hasDerivAt_inv hu.ne').const_mul a).hasDerivWithinAt (s := Set.Ioi 0)
    exact (h1.congr (fun v _ ↦ by simp [div_eq_mul_inv])
      (by simp [div_eq_mul_inv])).congr_deriv (by ring)
  have hinj : Set.InjOn (fun u : ℝ ↦ a / u) (Set.Ioi 0) := by
    intro u₁ (hu₁ : 0 < u₁) u₂ (hu₂ : 0 < u₂) heq
    have h1 : a * u₂ = a * u₁ := (div_eq_div_iff hu₁.ne' hu₂.ne').mp heq
    exact (mul_left_cancel₀ ha.ne' h1).symm
  have himg : (fun u : ℝ ↦ a / u) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos ha hu
    · intro hs; exact ⟨a / s, div_pos ha hs, div_div_cancel₀ ha.ne'⟩
  have hpoint : ∀ u ∈ Set.Ioi (0 : ℝ),
      |-(a / u ^ 2)| * f (a / u) = (4 / A) ^ ν * g u := by
    intro u (hu : 0 < u)
    rw [abs_neg, abs_of_pos (div_pos ha (pow_pos hu 2))]
    dsimp only [f, g]
    have h1 : -((a / u) * R) = -((Real.sqrt (R * A)) ^ 2 / (4 * u)) := by
      rw [hsqrt_sq]; dsimp only [a]; field_simp [hu.ne']
    have h2 : -(A / (4 * (a / u))) = -u := by
      dsimp only [a]; field_simp [hA.ne', hu.ne']
    have h3 : (a / u) ^ (1 + ν) = a ^ (1 + ν) / u ^ (1 + ν) :=
      Real.div_rpow ha.le hu.le _
    have h4 : a / u ^ 2 / (a ^ (1 + ν) / u ^ (1 + ν)) = (4 / A) ^ ν * u ^ (ν - 1) := by
      have ha_pow : a / a ^ (1 + ν) = (4 / A) ^ ν := by
        rw [Real.rpow_add ha, Real.rpow_one, div_mul_eq_div_div, div_self ha.ne', one_div,
          ← Real.inv_rpow ha.le]
        dsimp only [a]
        rw [inv_div]
      have hu_pow : u ^ (1 + ν) / u ^ 2 = u ^ (ν - 1) := by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_sub hu]
        congr 1; push_cast; ring
      calc a / u ^ 2 / (a ^ (1 + ν) / u ^ (1 + ν))
          = (a / a ^ (1 + ν)) * (u ^ (1 + ν) / u ^ 2) := by
            field_simp [ha.ne', hu.ne', (Real.rpow_pos_of_pos ha _).ne',
              (Real.rpow_pos_of_pos hu _).ne']
        _ = (4 / A) ^ ν * u ^ (ν - 1) := by rw [ha_pow, hu_pow]
    rw [h1, h2, h3]
    calc a / u ^ 2 * (Real.exp (-((Real.sqrt (R * A)) ^ 2 / (4 * u))) * Real.exp (-u) /
            (a ^ (1 + ν) / u ^ (1 + ν)))
        = (a / u ^ 2 / (a ^ (1 + ν) / u ^ (1 + ν))) *
            (Real.exp (-u) * Real.exp (-((Real.sqrt (R * A)) ^ 2 / (4 * u)))) := by ring
      _ = (4 / A) ^ ν * u ^ (ν - 1) *
            (Real.exp (-u) * Real.exp (-((Real.sqrt (R * A)) ^ 2 / (4 * u)))) := by rw [h4]
      _ = (4 / A) ^ ν * (Real.exp (-u) * Real.exp (-((Real.sqrt (R * A)) ^ 2 / (4 * u))) *
            u ^ (ν - 1)) := by ring
  have hg_int : IntegrableOn g (Set.Ioi 0) volume :=
    integrableOn_besselSubordFn_integrand ν (Real.sqrt_pos.mpr (mul_pos hR hA))
  have hint_f : IntegrableOn f (Set.Ioi 0) volume := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hg_mul : IntegrableOn (fun u : ℝ ↦ (4 / A) ^ ν * g u) (Set.Ioi 0) volume :=
      hg_int.const_mul ((4 / A) ^ ν)
    refine IntegrableOn.congr_fun hg_mul (fun u hu ↦ ?_) measurableSet_Ioi
    simpa [smul_eq_mul] using (hpoint u hu).symm
  have heq_f : ∫ s in Set.Ioi (0 : ℝ), f s =
      (4 / A) ^ ν * besselSubordFn ν (Real.sqrt (R * A)) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
      besselSubordFn_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simpa [smul_eq_mul] using hpoint u hu
  exact ⟨hint_f, heq_f⟩

private lemma heatKernel_subord_eq_besselSubordFn (d : ℕ) {R A σ : ℝ}
    (hR : 0 < R) (hA : 0 < A) (x y : EuclideanSpace ℝ (Fin d))
    (hA_eq : A = (A - ‖x - y‖ ^ 2) + ‖x - y‖ ^ 2) :
    let B := A - ‖x - y‖ ^ 2
    IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(B / (4 * s))) * shiftedLaplacianHeatKernel d R s x y / s ^ (1 + σ))
      (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(B / (4 * s))) * shiftedLaplacianHeatKernel d R s x y / s ^ (1 + σ) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 / A) ^ (σ + (d : ℝ) / 2) *
        besselSubordFn (σ + (d : ℝ) / 2) (Real.sqrt (R * A)) := by
  intro B
  have hsub := integral_exp_neg_subord_eq_besselSubordFn (ν := σ + (d : ℝ) / 2) hR hA
  have hpoint : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(B / (4 * s))) * shiftedLaplacianHeatKernel d R s x y / s ^ (1 + σ) =
        (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(s * R)) * Real.exp (-(A / (4 * s))) / s ^ (1 + (σ + (d : ℝ) / 2))) := by
    intro s (hs : 0 < s)
    rw [shiftedLaplacianHeatKernel_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
      Real.mul_rpow (by positivity) hs.le]
    have hexp : Real.exp (-(B / (4 * s))) * Real.exp (-‖x - y‖ ^ 2 / (4 * s)) =
        Real.exp (-(A / (4 * s))) := by
      rw [← Real.exp_add]
      congr 1
      have hB : B + ‖x - y‖ ^ 2 = A := hA_eq.symm
      rw [show -(B / (4 * s)) + -‖x - y‖ ^ 2 / (4 * s) = -((B + ‖x - y‖ ^ 2) / (4 * s)) by ring, hB]
    have hspow : s ^ (-(d : ℝ) / 2) / s ^ (1 + σ) = 1 / s ^ (1 + (σ + (d : ℝ) / 2)) := by
      rw [one_div, ← Real.rpow_neg hs.le, ← Real.rpow_sub hs]
      congr 1; ring
    calc Real.exp (-(B / (4 * s))) *
            (Real.exp (-(s * R)) *
              ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
                Real.exp (-‖x - y‖ ^ 2 / (4 * s)))) / s ^ (1 + σ)
        = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            (Real.exp (-(s * R)) *
              (Real.exp (-(B / (4 * s))) * Real.exp (-‖x - y‖ ^ 2 / (4 * s))) *
              (s ^ (-(d : ℝ) / 2) / s ^ (1 + σ))) := by ring
      _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) *
            (Real.exp (-(s * R)) * Real.exp (-(A / (4 * s))) /
              s ^ (1 + (σ + (d : ℝ) / 2))) := by
          rw [hexp, hspow]; ring
  constructor
  · have hmul : IntegrableOn
        (fun s : ℝ ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          (Real.exp (-(s * R)) * Real.exp (-(A / (4 * s))) / s ^ (1 + (σ + (d : ℝ) / 2))))
        (Set.Ioi 0) volume := hsub.1.const_mul _
    exact IntegrableOn.congr_fun hmul (fun s hs ↦ (hpoint s hs).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul, hsub.2, mul_assoc]

/-! ### Optimal Poisson kernel two-sided bound (`\eqref{pkL}`) -/

private lemma abs_sqrt_add_norm_sub_le (d : ℕ) (t : ℝ) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)| ≤ |t - 1| + ‖x‖ := by
  have hsq : (Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 ≤
      (|t - 1| + ‖x‖) ^ 2 := by
    have hnorm_diff : |‖x - y‖ - ‖y‖| ≤ |‖x‖| := by
      rw [abs_of_nonneg (norm_nonneg x), show ‖y‖ = ‖-y‖ from (norm_neg y).symm]
      exact (abs_norm_sub_norm_le (x - y) (-y)).trans_eq (by rw [sub_neg_eq_add, sub_add_cancel])
    have hsq_diff : (‖x - y‖ - ‖y‖) ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq.mpr hnorm_diff
    have hcs : t * 1 + ‖x - y‖ * ‖y‖ ≤
        Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by
      have hnn : 0 ≤ t * 1 + ‖x - y‖ * ‖y‖ := by positivity
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (t * ‖y‖ - ‖x - y‖)])
    have hsq1 : Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) ^ 2 = t ^ 2 + ‖x - y‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h1 : (Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 ≤
        (t - 1) ^ 2 + (‖x - y‖ - ‖y‖) ^ 2 := by
      nlinarith [hsq1, hsq2, hcs]
    have h2 : (t - 1) ^ 2 + (‖x - y‖ - ‖y‖) ^ 2 ≤ (|t - 1| + ‖x‖) ^ 2 := by
      rw [add_sq, sq_abs]
      nlinarith [abs_nonneg (t - 1), norm_nonneg x, hsq_diff]
    exact h1.trans h2
  have hrhs : 0 ≤ |t - 1| + ‖x‖ := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hrhs] at this

private lemma sqrt_add_norm_sub_sq_bounds (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    min (t / (2 * (1 + ‖x‖))) (1 / 2) * (1 + ‖y‖) ≤ Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) ∧
      Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) ≤ (t + 1 + ‖x‖) * (1 + ‖y‖) := by
  let r : ℝ := Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2)
  let m_r : ℝ := min (t / (2 * (1 + ‖x‖))) (1 / 2)
  constructor
  · have hrt : t ≤ r :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x - y‖])
    have hrxy : ‖x - y‖ ≤ r :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t])
    rcases le_or_gt (1 + ‖y‖) (2 * (1 + ‖x‖)) with hy | hy
    · have hm1 : m_r ≤ t / (2 * (1 + ‖x‖)) := min_le_left _ _
      have hpos : (0 : ℝ) < 2 * (1 + ‖x‖) := by positivity
      calc m_r * (1 + ‖y‖)
          ≤ (t / (2 * (1 + ‖x‖))) * (2 * (1 + ‖x‖)) :=
            mul_le_mul hm1 hy (by positivity) (by positivity)
        _ = t := div_mul_cancel₀ t hpos.ne'
        _ ≤ r := hrt
    · have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        have h := norm_add_le x (y - x)
        rw [add_sub_cancel, norm_sub_rev] at h
        exact h
      have h1y_le : 1 + ‖y‖ ≤ 2 * ‖x - y‖ := by linarith
      have hm2 : m_r ≤ 1 / 2 := min_le_right _ _
      have hmul : m_r * (1 + ‖y‖) ≤ (1 / 2) * (2 * ‖x - y‖) :=
        mul_le_mul hm2 h1y_le (by positivity) (by positivity)
      linarith
  · have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have h1 : r ≤ t + ‖x - y‖ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ t + ‖x - y‖)]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x - y)])
    nlinarith [norm_nonneg x, norm_nonneg y]

private lemma shiftedLaplacianPoissonIntegral_eq_besselSubordFn (d : ℕ) {R σ t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    (t / 2) ^ (2 * σ) / Real.Gamma σ *
        (∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(t ^ 2 / (4 * s))) *
            shiftedLaplacianHeatKernel d R s x y / s ^ (1 + σ)) =
      ((t / 2) ^ (2 * σ) / Real.Gamma σ * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        (4 : ℝ) ^ (σ + (d : ℝ) / 2)) *
        (Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2)) ^ (-(2 * (σ + (d : ℝ) / 2))) *
        besselSubordFn (σ + (d : ℝ) / 2)
          (Real.sqrt R * Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2)) := by
  let A : ℝ := t ^ 2 + ‖x - y‖ ^ 2
  have hA : 0 < A := by dsimp only [A]; positivity
  let r : ℝ := Real.sqrt A
  have hr : 0 < r := Real.sqrt_pos.mpr hA
  have hA_eq : A = (A - ‖x - y‖ ^ 2) + ‖x - y‖ ^ 2 := by ring
  have hB : A - ‖x - y‖ ^ 2 = t ^ 2 := by dsimp only [A]; ring
  have hsub := (heatKernel_subord_eq_besselSubordFn d (σ := σ) hR hA x y hA_eq).2
  rw [hB] at hsub
  rw [hsub]
  have hsqrt_RA : Real.sqrt (R * A) = Real.sqrt R * r := Real.sqrt_mul hR.le A
  have hA_pow : (4 / A) ^ (σ + (d : ℝ) / 2) =
      (4 : ℝ) ^ (σ + (d : ℝ) / 2) * r ^ (-(2 * (σ + (d : ℝ) / 2))) := by
    rw [Real.div_rpow (by positivity) hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le]
    congr 1
    have hsq : A = r ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact (Real.sq_sqrt hA.le).symm
    rw [hsq, ← Real.rpow_mul hr.le]
    congr 1; ring
  rw [hsqrt_RA, hA_pow]
  dsimp only [r, A]; ring

/-- **Optimal Poisson kernel estimate (`\eqref{pkL}`)** for the shifted Laplacian `L = -Δ + R`:
for `R > 0`, `σ ∈ (0, 1)`, `t > 0`, and `x ∈ ℝ^d`, there exist constants `c₁, c₂ > 0`
(depending on `d, R, σ, t, x`) such that for all `y ∈ ℝ^d`,
`c₁ * Φ^L_σ(y) ≤ p^{σ,L}_t(x, y) ≤ c₂ * Φ^L_σ(y)`. -/
theorem exists_bounds_shiftedLaplacianPoissonIntegral (d : ℕ) {R σ t : ℝ}
    (hR : 0 < R) (hσ0 : 0 < σ) (hσ1 : σ < 1) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      c₁ * shiftedLaplacianWeight d R σ y ≤
        (t / 2) ^ (2 * σ) / Real.Gamma σ *
          (∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-(t ^ 2 / (4 * s))) *
              shiftedLaplacianHeatKernel d R s x y / s ^ (1 + σ)) ∧
      (t / 2) ^ (2 * σ) / Real.Gamma σ *
          (∫ s in Set.Ioi (0 : ℝ),
            Real.exp (-(t ^ 2 / (4 * s))) *
              shiftedLaplacianHeatKernel d R s x y / s ^ (1 + σ)) ≤
        c₂ * shiftedLaplacianWeight d R σ y := by
  have hν : 0 < σ + (d : ℝ) / 2 := by positivity
  obtain ⟨b₁, hb₁, b₂, hb₂, hF⟩ := exists_bounds_besselSubordFn hν
  have hC_pre : 0 < (t / 2) ^ (2 * σ) / Real.Gamma σ *
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (σ + (d : ℝ) / 2) := by
    have hsin : 0 < Real.sin (Real.pi * σ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hσ0)
        (by nlinarith [Real.pi_pos, hσ1])
    have hG1 : 0 < Real.Gamma (1 - σ) := Real.Gamma_pos_of_pos (sub_pos.mpr hσ1)
    have hG : 0 < Real.Gamma σ := by
      have hprod : 0 < Real.Gamma σ * Real.Gamma (1 - σ) := by
        rw [Real.Gamma_mul_Gamma_one_sub σ]; exact div_pos Real.pi_pos hsin
      exact (pos_iff_pos_of_mul_pos hprod).mpr hG1
    positivity
  set C_pre : ℝ := (t / 2) ^ (2 * σ) / Real.Gamma σ *
    (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (σ + (d : ℝ) / 2)
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  set sR : ℝ := Real.sqrt R
  set δ : ℝ := |t - 1| + ‖x‖
  have hm_r : 0 < min (t / (2 * (1 + ‖x‖))) (1 / 2) := lt_min (by positivity) (by positivity)
  set m_r : ℝ := min (t / (2 * (1 + ‖x‖))) (1 / 2)
  have hM_r : 0 < t + 1 + ‖x‖ := by positivity
  set M_r : ℝ := t + 1 + ‖x‖
  have hm_z : 0 < min 1 (sR * m_r) := lt_min zero_lt_one (mul_pos hsR hm_r)
  set m_z : ℝ := min 1 (sR * m_r)
  have hM_z : 0 < 1 + sR * M_r := by positivity
  set M_z : ℝ := 1 + sR * M_r
  set ν : ℝ := σ + (d : ℝ) / 2
  set α : ℝ := ν - 1 / 2
  have hk_z_lo : 0 < min (m_z ^ α) (M_z ^ α) :=
    lt_min (Real.rpow_pos_of_pos hm_z _) (Real.rpow_pos_of_pos hM_z _)
  set k_z_lo : ℝ := min (m_z ^ α) (M_z ^ α)
  have hk_z_hi : 0 < max (m_z ^ α) (M_z ^ α) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos hm_z _)
  set k_z_hi : ℝ := max (m_z ^ α) (M_z ^ α)
  have hk_r_lo : 0 < M_r ^ (-(2 * ν)) := Real.rpow_pos_of_pos hM_r _
  set k_r_lo : ℝ := M_r ^ (-(2 * ν))
  have hk_r_hi : 0 < m_r ^ (-(2 * ν)) := Real.rpow_pos_of_pos hm_r _
  set k_r_hi : ℝ := m_r ^ (-(2 * ν))
  have hc₁ : 0 < C_pre * b₁ * k_r_lo * k_z_lo * Real.exp (-(sR * δ)) := by positivity
  have hc₂ : 0 < C_pre * b₂ * k_r_hi * k_z_hi * Real.exp (sR * δ) := by positivity
  refine ⟨C_pre * b₁ * k_r_lo * k_z_lo * Real.exp (-(sR * δ)), hc₁,
    C_pre * b₂ * k_r_hi * k_z_hi * Real.exp (sR * δ), hc₂, fun y ↦ ?_⟩
  rw [shiftedLaplacianPoissonIntegral_eq_besselSubordFn d hR ht x y]
  have hr : 0 < Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set r : ℝ := Real.sqrt (t ^ 2 + ‖x - y‖ ^ 2)
  change _ ≤ C_pre * r ^ (-(2 * ν)) * besselSubordFn ν (sR * r) ∧
    C_pre * r ^ (-(2 * ν)) * besselSubordFn ν (sR * r) ≤ _
  obtain ⟨hr_lo, hr_hi⟩ := sqrt_add_norm_sub_sq_bounds d ht x y
  have h1y : 0 < 1 + ‖y‖ := by positivity
  have hz_lo : m_z * (1 + ‖y‖) ≤ 1 + sR * r := by
    have hm1 : m_z ≤ sR * m_r := min_le_right _ _
    have h1 : m_z * (1 + ‖y‖) ≤ (sR * m_r) * (1 + ‖y‖) :=
      mul_le_mul_of_nonneg_right hm1 h1y.le
    have h2 : (sR * m_r) * (1 + ‖y‖) ≤ sR * r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hr_lo hsR.le
    linarith
  have hz_hi : 1 + sR * r ≤ M_z * (1 + ‖y‖) := by
    have h1 : sR * r ≤ sR * (M_r * (1 + ‖y‖)) :=
      mul_le_mul_of_nonneg_left hr_hi hsR.le
    have h2 : (1 : ℝ) ≤ 1 * (1 + ‖y‖) := by linarith [norm_nonneg y]
    change 1 + sR * r ≤ (1 + sR * M_r) * (1 + ‖y‖)
    linarith
  have hrpow_lo : k_r_lo * (1 + ‖y‖) ^ (-(2 * ν)) ≤ r ^ (-(2 * ν)) := by
    rw [show k_r_lo = M_r ^ (-(2 * ν)) from rfl, ← Real.mul_rpow hM_r.le h1y.le]
    exact Real.rpow_le_rpow_of_nonpos hr hr_hi (by linarith)
  have hrpow_hi : r ^ (-(2 * ν)) ≤ k_r_hi * (1 + ‖y‖) ^ (-(2 * ν)) := by
    rw [show k_r_hi = m_r ^ (-(2 * ν)) from rfl, ← Real.mul_rpow hm_r.le h1y.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hm_r h1y) hr_lo (by linarith)
  have hzpow := rpow_ratio_bounds (α := α) (by positivity : 0 < 1 + sR * r) h1y hm_z hz_lo hz_hi
  have hexp_diff := abs_sqrt_add_norm_sub_le d t ht x y
  have hsqrt_Ry : Real.sqrt (R * (1 + ‖y‖ ^ 2)) = sR * Real.sqrt (1 + ‖y‖ ^ 2) :=
    Real.sqrt_mul hR.le _
  have hexp_lo : Real.exp (-(sR * δ)) * Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) ≤
      Real.exp (-(sR * r)) := by
    rw [← Real.exp_add, hsqrt_Ry]
    refine Real.exp_le_exp.mpr ?_
    have h1 : r - Real.sqrt (1 + ‖y‖ ^ 2) ≤ δ := (le_abs_self _).trans hexp_diff
    have h2 := mul_le_mul_of_nonneg_left h1 hsR.le
    linarith
  have hexp_hi : Real.exp (-(sR * r)) ≤
      Real.exp (sR * δ) * Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) := by
    rw [← Real.exp_add, hsqrt_Ry]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(r - Real.sqrt (1 + ‖y‖ ^ 2)) ≤ δ := (neg_le_abs _).trans hexp_diff
    have h2 := mul_le_mul_of_nonneg_left h1 hsR.le
    linarith
  have hexp_comb : (1 + ‖y‖) ^ (-(2 * ν)) * (1 + ‖y‖) ^ α =
      ((1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ))⁻¹ := by
    rw [← Real.rpow_add h1y, ← Real.rpow_neg h1y.le]
    congr 1; dsimp only [α, ν]; ring
  have hFy := hF (sR * r) (mul_pos hsR hr)
  constructor
  · rw [shiftedLaplacianWeight_def,
      div_eq_mul_inv (Real.exp _) ((1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ)), ← hexp_comb]
    calc C_pre * b₁ * k_r_lo * k_z_lo * Real.exp (-(sR * δ)) *
            (Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) *
              ((1 + ‖y‖) ^ (-(2 * ν)) * (1 + ‖y‖) ^ α))
        = C_pre * (k_r_lo * (1 + ‖y‖) ^ (-(2 * ν))) *
            (b₁ * (k_z_lo * (1 + ‖y‖) ^ α) *
              (Real.exp (-(sR * δ)) * Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))))) := by ring
      _ ≤ C_pre * r ^ (-(2 * ν)) *
            (b₁ * (1 + sR * r) ^ α * Real.exp (-(sR * r))) := by
          gcongr
          exact hzpow.1
      _ ≤ C_pre * r ^ (-(2 * ν)) * besselSubordFn ν (sR * r) := by
          gcongr; exact hFy.1
  · rw [shiftedLaplacianWeight_def,
      div_eq_mul_inv (Real.exp _) ((1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ)), ← hexp_comb]
    calc C_pre * r ^ (-(2 * ν)) * besselSubordFn ν (sR * r)
        ≤ C_pre * r ^ (-(2 * ν)) *
            (b₂ * (1 + sR * r) ^ α * Real.exp (-(sR * r))) := by
          gcongr; exact hFy.2
      _ ≤ C_pre * (k_r_hi * (1 + ‖y‖) ^ (-(2 * ν))) *
            (b₂ * (k_z_hi * (1 + ‖y‖) ^ α) *
              (Real.exp (sR * δ) * Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))))) := by
          gcongr
          exact hzpow.2
      _ = C_pre * b₂ * k_r_hi * k_z_hi * Real.exp (sR * δ) *
            (Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) *
              ((1 + ‖y‖) ^ (-(2 * ν)) * (1 + ‖y‖) ^ α)) := by ring

/-! ### Off-diagonal size estimate and far-field weight domination (`\label{L_KR}`) -/

private lemma shiftedLaplacianKernel_eq_besselSubordFn (d : ℕ) {R σ : ℝ}
    (hR : 0 < R) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    IntegrableOn (fun t : ℝ ↦ shiftedLaplacianHeatKernel d R t x y / t ^ (1 + σ))
      (Set.Ioi 0) volume ∧
    shiftedLaplacianKernel d R σ x y =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ (σ + (d : ℝ) / 2) *
        besselSubordFn (σ + (d : ℝ) / 2) (Real.sqrt R * ‖x - y‖) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let A : ℝ := ‖x - y‖ ^ 2
  have hA : 0 < A := sq_pos_of_pos hnorm
  have hsub := heatKernel_subord_eq_besselSubordFn d (σ := σ) hR hA x y (by dsimp only [A]; ring)
  have hB : A - ‖x - y‖ ^ 2 = 0 := by dsimp only [A]; ring
  simp only [hB, zero_div, neg_zero, Real.exp_zero, one_mul] at hsub
  refine ⟨hsub.1, ?_⟩
  rw [shiftedLaplacianKernel_def, hsub.2]
  have hsqrt : Real.sqrt (R * A) = Real.sqrt R * ‖x - y‖ := by
    rw [Real.sqrt_mul hR.le, Real.sqrt_sq hnorm.le]
  have hpow : (4 / A) ^ (σ + (d : ℝ) / 2) =
      (4 : ℝ) ^ (σ + (d : ℝ) / 2) / ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by
    rw [Real.div_rpow (by positivity) hA.le]
    congr 1
    dsimp only [A]
    rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hnorm.le]
    congr 1; push_cast; ring
  rw [hsqrt, hpow]
  ring

/-- Off-diagonal size estimate for the global subordination kernel `K(x, y)`
(Remark `R_Wt` with `A = ∞`): for `R > 0` and `σ > 0`, there exists `c > 0` such that for all
`x ≠ y`, the defining integral converges and `K(x, y) ≤ c / ‖x - y‖^{d + 2 σ}`. -/
theorem exists_shiftedLaplacianKernel_le_rpow (d : ℕ) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) :
    ∃ c > 0, ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      IntegrableOn (fun t : ℝ ↦ shiftedLaplacianHeatKernel d R t x y / t ^ (1 + σ))
        (Set.Ioi 0) volume ∧
      shiftedLaplacianKernel d R σ x y ≤ c / ‖x - y‖ ^ ((d : ℝ) + 2 * σ) := by
  have hν : 0 < σ + (d : ℝ) / 2 := by positivity
  set ν : ℝ := σ + (d : ℝ) / 2
  have hc : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν * Real.Gamma ν := by
    have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
    positivity
  refine ⟨(4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν * Real.Gamma ν, hc, fun x y hxy ↦ ?_⟩
  have hrepr := shiftedLaplacianKernel_eq_besselSubordFn d (σ := σ) hR hxy
  refine ⟨hrepr.1, ?_⟩
  rw [hrepr.2]
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hF : besselSubordFn ν (Real.sqrt R * ‖x - y‖) ≤ Real.Gamma ν :=
    besselSubordFn_le_Gamma hν (mul_pos (Real.sqrt_pos.mpr hR) hnorm)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hF (by positivity))
    (Real.rpow_pos_of_pos hnorm _).le

/-- **Far-field domination of `shiftedLaplacianKernel` by `shiftedLaplacianWeight`**
(`\label{L_KR}`): for `R > 0`, `σ > 0`, and `x ∈ ℝ^d`, there exists `c > 0` such that for every
`y ∈ ℝ^d` with `2 * max ‖x‖ 1 ≤ ‖y‖`, the defining integral converges and
`K(x, y) ≤ c * Φ^L_σ(y)`. -/
theorem exists_shiftedLaplacianKernel_le_weight (d : ℕ) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ c > 0, ∀ y : EuclideanSpace ℝ (Fin d), 2 * max ‖x‖ 1 ≤ ‖y‖ →
      IntegrableOn (fun t : ℝ ↦ shiftedLaplacianHeatKernel d R t x y / t ^ (1 + σ))
        (Set.Ioi 0) volume ∧
      shiftedLaplacianKernel d R σ x y ≤ c * shiftedLaplacianWeight d R σ y := by
  have hν : 0 < σ + (d : ℝ) / 2 := by positivity
  set ν : ℝ := σ + (d : ℝ) / 2
  obtain ⟨_, _, b₂, hb₂, hF⟩ := exists_bounds_besselSubordFn hν
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  set sR : ℝ := Real.sqrt R
  set α : ℝ := ν - 1 / 2
  have hm_z : 0 < min 1 (sR / 4) := lt_min zero_lt_one (by positivity)
  set m_z : ℝ := min 1 (sR / 4)
  have hM_z : 0 < 1 + 2 * sR := by positivity
  set M_z : ℝ := 1 + 2 * sR
  have hk_z : 0 < max (m_z ^ α) (M_z ^ α) := lt_max_of_lt_left (Real.rpow_pos_of_pos hm_z _)
  set k_z : ℝ := max (m_z ^ α) (M_z ^ α)
  have hc : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν * b₂ * k_z *
      (4 : ℝ) ^ ((d : ℝ) + 2 * σ) * Real.exp (sR * (‖x‖ + 1)) := by positivity
  set c : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν * b₂ * k_z *
    (4 : ℝ) ^ ((d : ℝ) + 2 * σ) * Real.exp (sR * (‖x‖ + 1))
  refine ⟨c, hc, fun y hy ↦ ?_⟩
  have hy_ge2 : 2 ≤ ‖y‖ := by linarith [le_max_right ‖x‖ 1]
  have hy_ge2x : 2 * ‖x‖ ≤ ‖y‖ := by linarith [le_max_left ‖x‖ 1]
  have htri_y : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
    have h := norm_add_le x (y - x)
    rw [add_sub_cancel, norm_sub_rev] at h
    exact h
  have hxy_lo : ‖y‖ / 2 ≤ ‖x - y‖ := by linarith
  have hxy_hi : ‖x - y‖ ≤ 2 * ‖y‖ := by
    have htri := norm_sub_le x y
    linarith
  have hnorm_xy : 0 < ‖x - y‖ := by linarith
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hnorm_xy)
  have hrepr := shiftedLaplacianKernel_eq_besselSubordFn d (σ := σ) hR hxy
  refine ⟨hrepr.1, ?_⟩
  rw [hrepr.2]
  have h1y : 0 < 1 + ‖y‖ := by positivity
  have hxy_1y_lo : (1 + ‖y‖) / 4 ≤ ‖x - y‖ := by linarith
  have hxy_1y_hi : ‖x - y‖ ≤ 2 * (1 + ‖y‖) := by linarith
  have hz_lo : m_z * (1 + ‖y‖) ≤ 1 + sR * ‖x - y‖ := by
    have hm : m_z ≤ sR / 4 := min_le_right _ _
    have h1 : m_z * (1 + ‖y‖) ≤ (sR / 4) * (1 + ‖y‖) :=
      mul_le_mul_of_nonneg_right hm h1y.le
    have h2 : (sR / 4) * (1 + ‖y‖) ≤ sR * ‖x - y‖ := by
      have := mul_le_mul_of_nonneg_left hxy_1y_lo hsR.le
      linarith
    linarith
  have hz_hi : 1 + sR * ‖x - y‖ ≤ M_z * (1 + ‖y‖) := by
    have h1 : sR * ‖x - y‖ ≤ 2 * sR * (1 + ‖y‖) := by
      have := mul_le_mul_of_nonneg_left hxy_1y_hi hsR.le
      linarith
    have h2 : (1 : ℝ) ≤ 1 * (1 + ‖y‖) := by linarith [norm_nonneg y]
    change 1 + sR * ‖x - y‖ ≤ (1 + 2 * sR) * (1 + ‖y‖)
    linarith
  have hzpow : (1 + sR * ‖x - y‖) ^ α ≤ k_z * (1 + ‖y‖) ^ α :=
    (rpow_ratio_bounds (α := α) (by positivity) h1y hm_z hz_lo hz_hi).2
  have hden : ((1 + ‖y‖) / 4) ^ ((d : ℝ) + 2 * σ) ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * σ) :=
    Real.rpow_le_rpow (by positivity) hxy_1y_lo (by positivity)
  have hden_inv : (‖x - y‖ ^ ((d : ℝ) + 2 * σ))⁻¹ ≤
      (4 : ℝ) ^ ((d : ℝ) + 2 * σ) * ((1 + ‖y‖) ^ ((d : ℝ) + 2 * σ))⁻¹ := by
    rw [Real.div_rpow h1y.le (by positivity)] at hden
    have h1 := inv_anti₀ (by positivity) hden
    rw [inv_div, div_eq_mul_inv] at h1
    exact h1
  have hsqrt_le : Real.sqrt (1 + ‖y‖ ^ 2) ≤ ‖x - y‖ + (‖x‖ + 1) := by
    have h1 : Real.sqrt (1 + ‖y‖ ^ 2) ≤ 1 + ‖y‖ := by
      rw [← Real.sqrt_sq h1y.le]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y])
    linarith
  have hexp : Real.exp (-(sR * ‖x - y‖)) ≤
      Real.exp (sR * (‖x‖ + 1)) * Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) := by
    rw [← Real.exp_add, Real.sqrt_mul hR.le]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hsR.le
    linarith
  have hF_bd := (hF (sR * ‖x - y‖) (mul_pos hsR hnorm_xy)).2
  have hexp_comb : (1 + ‖y‖) ^ α * ((1 + ‖y‖) ^ ((d : ℝ) + 2 * σ))⁻¹ =
      ((1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ))⁻¹ := by
    rw [← Real.rpow_neg h1y.le, ← Real.rpow_neg h1y.le, ← Real.rpow_add h1y]
    congr 1; dsimp only [α, ν]; ring
  rw [shiftedLaplacianWeight_def]
  rw [div_eq_mul_inv (_ * _ * _),
    div_eq_mul_inv (Real.exp _) ((1 + ‖y‖) ^ (((d : ℝ) + 1) / 2 + σ)), ← hexp_comb]
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν *
          besselSubordFn ν (sR * ‖x - y‖) * (‖x - y‖ ^ ((d : ℝ) + 2 * σ))⁻¹
      ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν *
          (b₂ * (1 + sR * ‖x - y‖) ^ α * Real.exp (-(sR * ‖x - y‖))) *
          ((4 : ℝ) ^ ((d : ℝ) + 2 * σ) * ((1 + ‖y‖) ^ ((d : ℝ) + 2 * σ))⁻¹) := by
        gcongr
    _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (4 : ℝ) ^ ν *
          (b₂ * (k_z * (1 + ‖y‖) ^ α) *
            (Real.exp (sR * (‖x‖ + 1)) * Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))))) *
          ((4 : ℝ) ^ ((d : ℝ) + 2 * σ) * ((1 + ‖y‖) ^ ((d : ℝ) + 2 * σ))⁻¹) := by
        gcongr
    _ = c * (Real.exp (-Real.sqrt (R * (1 + ‖y‖ ^ 2))) *
          ((1 + ‖y‖) ^ α * ((1 + ‖y‖) ^ ((d : ℝ) + 2 * σ))⁻¹)) := by
        dsimp only [c]; ring

end Papers.arxiv_2211_06359

end
