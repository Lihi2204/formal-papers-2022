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

public import Papers.arxiv_2203_10055.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Analytic Kernel Machinery for Centrifugal Schrödinger Green's Functions

This module develops the unified special-function, PDE, and sector-growth machinery underlying
Propositions 5.1 and 5.2 (Subsection 5.1, *Centrifugal potential*, `main.tex:849-1029`) of
Peter Schlosser, *Time evolution of superoscillations for the Schrödinger equation in `ℝ \ {0}`*,
`arXiv:2203.10055v1`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2203.10055».centrifugal_sqrt_I_eq_exp`, `centrifugal_sq_sqrt_I`,
  `centrifugal_sqrt_I_ne_zero`, `centrifugal_ofReal_mul_cpow_half`,
  `centrifugal_ofReal_cpow_half`, `centrifugal_norm_cpow_half`: complex half-power helpers.
* `Papers.«arxiv-2203.10055».centrifugal_extendedSector_subset_re_ne_zero`,
  `centrifugal_doubleSector_subset_re_ne_zero`,
  `centrifugal_mul_im_nonneg_of_mem_doubleSector`: sector-geometry bounds on `D_{α,h}` and `S_α`.
* `Papers.«arxiv-2203.10055».centrifugalCylGreen`,
  `Papers.«arxiv-2203.10055».centrifugalCylExt`: unified cylinder-function Green's kernel on `ℝ`
  and its holomorphic right/left-half-plane extension to `{z ∈ ℂ | z.re ≠ 0}`.
* `Papers.«arxiv-2203.10055».centrifugal_satisfiesGreensCoreOn`: master verification of
  `SatisfiesGreensCoreOn` (`a(t) = 1 / (4 t)`, `M = 1`, `N = 0`) for any cylinder function solving
  Bessel's differential equation on `Complex.slitPlane` with right-half-plane origin vanishing and
  modulus/derivative bounds.

## Source correspondence

* `main.tex:873-933` (Proof of Proposition 5.1) — holomorphic extension on `{z | z.re ≠ 0}`,
  Liouville–Bessel derivatives (`Eq_Gtilde_centrifugal_derivatives_Hankel`), Schrödinger PDE,
  Dirichlet origin transmission, and reduced-kernel bounds.
* `main.tex:935-1028` (Proof of Proposition 5.2) — unified cylinder PDE and bounds on `S_α`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal Real Interval Matrix

namespace Papers.arxiv_2203_10055

/-! ### Complex half-powers, positive-real scaling, and sector geometry -/

theorem centrifugal_sqrt_I_eq_exp :
    (Complex.I : ℂ) ^ (1 / 2 : ℂ) = Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
  congr 1
  ring

theorem centrifugal_sq_sqrt_I : ((Complex.I : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = Complex.I := by
  rw [centrifugal_sqrt_I_eq_exp, ← Complex.exp_nat_mul]
  have h : (2 : ℕ) * (Complex.I * (Real.pi / 4 : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

theorem centrifugal_sqrt_I_ne_zero : (Complex.I : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [centrifugal_sqrt_I_eq_exp]
  exact Complex.exp_ne_zero _

theorem centrifugal_ofReal_mul_cpow_half {r : ℝ} (hr : 0 ≤ r) (w : ℂ) :
    ((r : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) * w ^ (1 / 2 : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · by_cases hw : w = 0
    · subst hw; simp
    · have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hlog : Complex.log ((r : ℂ) * w) = (Real.log r : ℂ) + Complex.log w := by
        apply Complex.ext
        · simp only [Complex.log_re, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr_pos, Complex.add_re, Complex.ofReal_re]
          exact Real.log_mul hr_pos.ne' (norm_ne_zero_iff.mpr hw)
        · simp [Complex.log_im, Complex.arg_real_mul w hr_pos]
      have hsqrt : Real.sqrt r = Real.exp (Real.log r / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos]
        ring_nf
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hw), Complex.cpow_def_of_ne_zero hw,
        hlog, add_mul, Complex.exp_add, hsqrt, Complex.ofReal_exp]
      congr 2
      push_cast
      ring

theorem centrifugal_ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
  simpa using centrifugal_ofReal_mul_cpow_half hr 1

theorem centrifugal_norm_cpow_half (w : ℂ) : ‖w ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖w‖ := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [Complex.norm_cpow_of_ne_zero hw]
    have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [hre, him, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow]

private lemma re_pos_of_ne_zero_of_arg_mem {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {w : ℂ} (hw : w ≠ 0) (harg : w.arg ∈ Icc (-α) α) : 0 < w.re := by
  rw [← Complex.norm_mul_cos_arg w]
  refine mul_pos (norm_pos_iff.mpr hw) (Real.cos_pos_of_mem_Ioo ?_)
  exact ⟨by linarith [hα.2, harg.1], by linarith [hα.2, harg.2]⟩

theorem centrifugal_extendedSector_subset_re_ne_zero {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (h : ℝ) : extendedSector α h ⊆ {z : ℂ | z.re ≠ 0} := by
  intro z hz
  rw [mem_extendedSector_iff] at hz
  rcases hz with ⟨hz0, harg, _⟩ | ⟨hnz0, harg, _⟩
  · exact (re_pos_of_ne_zero_of_arg_mem hα hz0 harg).ne'
  · have hneg : 0 < (-z).re := re_pos_of_ne_zero_of_arg_mem hα hnz0 harg
    simp only [Complex.neg_re] at hneg
    exact (neg_pos.mp hneg).ne

theorem centrifugal_doubleSector_subset_re_ne_zero {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    doubleSector α ⊆ {z : ℂ | z.re ≠ 0} :=
  (doubleSector_subset_extendedSector hα.1.le le_rfl).trans
    (centrifugal_extendedSector_subset_re_ne_zero hα 0)

theorem centrifugal_mul_im_nonneg_of_mem_doubleSector {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {x : ℝ} {z : ℂ} (hz : z ∈ doubleSector α) (hx : 0 < x * z.re) : 0 ≤ x * z.im := by
  simp only [mem_doubleSector_iff, mem_sectorPos_iff] at hz
  rcases hz with ⟨hz0, h0, hle⟩ | ⟨hnz0, h0, hle⟩
  · have hre : 0 < z.re := re_pos_of_ne_zero_of_arg_mem hα hz0 ⟨by linarith [hα.1], hle⟩
    have him : 0 ≤ z.im := Complex.arg_nonneg_iff.mp h0
    have hx_pos : 0 < x := pos_of_mul_pos_left hx hre.le
    exact mul_nonneg hx_pos.le him
  · have hre_neg : 0 < (-z).re :=
      re_pos_of_ne_zero_of_arg_mem hα hnz0 ⟨by linarith [hα.1], hle⟩
    simp only [Complex.neg_re] at hre_neg
    have hre : z.re < 0 := neg_pos.mp hre_neg
    have him_neg : 0 ≤ (-z).im := Complex.arg_nonneg_iff.mp h0
    simp only [Complex.neg_im] at him_neg
    have hx_neg : x < 0 := neg_of_mul_pos_left hx hre.le
    nlinarith

/-! ### Liouville–Bessel differential identities on `Complex.slitPlane` -/

private lemma hasDerivAt_cpow_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) ((1 / (2 * w)) * w ^ (1 / 2 : ℂ)) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  refine ((hasDerivAt_id w).cpow_const hw).congr_deriv ?_
  have hpow : w ^ ((1 / 2 : ℂ) - 1) = w ^ (1 / 2 : ℂ) / w := by
    rw [eq_div_iff hw0]
    calc
      w ^ ((1 / 2 : ℂ) - 1) * w = w ^ ((1 / 2 : ℂ) - 1) * w ^ (1 : ℂ) := by simp
      _ = w ^ (((1 / 2 : ℂ) - 1) + 1) := (Complex.cpow_add _ _ hw0).symm
      _ = w ^ (1 / 2 : ℂ) := by ring_nf
  dsimp only [id]
  rw [hpow]
  field_simp [hw0]

private def liouvilleProfile (Z : ℂ → ℂ) (w : ℂ) : ℂ :=
  w ^ (1 / 2 : ℂ) * Z w

private def reducedCylProfile (Z : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.I * w) * liouvilleProfile Z w

private lemma hasDerivAt_liouvilleProfile {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (liouvilleProfile Z)
      ((1 / (2 * w)) * liouvilleProfile Z w + w ^ (1 / 2 : ℂ) * deriv Z w) w := by
  refine ((hasDerivAt_cpow_half hw).mul (hZ w hw).differentiableAt.hasDerivAt).congr_deriv ?_
  dsimp only [liouvilleProfile]
  ring

private lemma hasDerivAt_deriv_liouvilleProfile {Z : ℂ → ℂ} {ν : ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane)
    (hode : ∀ z ∈ Complex.slitPlane,
      z ^ 2 * deriv (deriv Z) z + z * deriv Z z + (z ^ 2 - ν ^ 2) * Z z = 0)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (deriv (liouvilleProfile Z))
      (((ν ^ 2 - 1 / 4) / w ^ 2 - 1) * liouvilleProfile Z w) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  let u₁ : ℂ → ℂ := fun z ↦
    (1 / (2 * z)) * (z ^ (1 / 2 : ℂ) * Z z) + z ^ (1 / 2 : ℂ) * deriv Z z
  have hev : deriv (liouvilleProfile Z) =ᶠ[𝓝 w] u₁ := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with z hz
    exact (hasDerivAt_liouvilleProfile hZ hz).deriv
  have hinv : HasDerivAt (fun z : ℂ ↦ 1 / (2 * z)) (-(1 / (2 * w ^ 2))) w := by
    have h1 := ((hasDerivAt_id' w).inv hw0).const_mul (1 / 2 : ℂ)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      dsimp only [Pi.inv_apply]; ring)).congr_deriv ?_
    field_simp [hw0]
  have hdZ : HasDerivAt Z (deriv Z w) w := (hZ w hw).differentiableAt.hasDerivAt
  have hddZ : HasDerivAt (deriv Z) (deriv (deriv Z) w) w :=
    (hZ w hw).deriv.differentiableAt.hasDerivAt
  have hu : HasDerivAt (fun z : ℂ ↦ z ^ (1 / 2 : ℂ) * Z z)
      ((1 / (2 * w)) * w ^ (1 / 2 : ℂ) * Z w + w ^ (1 / 2 : ℂ) * deriv Z w) w :=
    (hasDerivAt_cpow_half hw).mul hdZ
  have hu₁ : HasDerivAt u₁
      (((ν ^ 2 - 1 / 4) / w ^ 2 - 1) * liouvilleProfile Z w) w := by
    refine ((hinv.mul hu).add ((hasDerivAt_cpow_half hw).mul hddZ)).congr_deriv ?_
    have hdd : deriv (deriv Z) w = -(w * deriv Z w + (w ^ 2 - ν ^ 2) * Z w) / w ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hw0)]
      linear_combination hode w hw
    dsimp only [liouvilleProfile]
    rw [hdd]
    field_simp [hw0]
    ring
  exact hu₁.congr_of_eventuallyEq hev

private lemma hasDerivAt_reducedCylProfile {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (reducedCylProfile Z)
      ((1 / (2 * w) + Complex.I) * reducedCylProfile Z w +
        Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w) w := by
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z))
      (Complex.exp (Complex.I * w) * Complex.I) w := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (Complex.I * w)).comp w ((hasDerivAt_id w).const_mul Complex.I)
  refine (hexp.mul (hasDerivAt_liouvilleProfile hZ hw)).congr_deriv ?_
  dsimp only [reducedCylProfile, liouvilleProfile]
  ring

private lemma hasDerivAt_deriv_reducedCylProfile {Z : ℂ → ℂ} {ν : ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane)
    (hode : ∀ z ∈ Complex.slitPlane,
      z ^ 2 * deriv (deriv Z) z + z * deriv Z z + (z ^ 2 - ν ^ 2) * Z z = 0)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (deriv (reducedCylProfile Z))
      (((ν ^ 2 - 1 / 4) / w ^ 2 - 2 + Complex.I / w) * reducedCylProfile Z w +
        2 * Complex.I * Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w) w := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  let F₁ : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * z) * (Complex.I * liouvilleProfile Z z + deriv (liouvilleProfile Z) z)
  have hev : deriv (reducedCylProfile Z) =ᶠ[𝓝 w] F₁ := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with z hz
    rw [(hasDerivAt_reducedCylProfile hZ hz).deriv]
    dsimp only [F₁, reducedCylProfile]
    rw [(hasDerivAt_liouvilleProfile hZ hz).deriv]
    ring
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.I * z))
      (Complex.exp (Complex.I * w) * Complex.I) w := by
    simpa [Function.comp_def] using
      (Complex.hasDerivAt_exp (Complex.I * w)).comp w ((hasDerivAt_id w).const_mul Complex.I)
  have hdu := hasDerivAt_liouvilleProfile hZ hw
  have hddu := hasDerivAt_deriv_liouvilleProfile hZ hode hw
  have hF₁ : HasDerivAt F₁
      (((ν ^ 2 - 1 / 4) / w ^ 2 - 2 + Complex.I / w) * reducedCylProfile Z w +
        2 * Complex.I * Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w) w := by
    refine (hexp.mul ((hdu.const_mul Complex.I).add hddu)).congr_deriv ?_
    simp only [Pi.add_apply, hdu.deriv, reducedCylProfile]
    field_simp [hw0]
    ring_nf
    simp only [Complex.I_sq]
    ring
  exact hF₁.congr_of_eventuallyEq hev

/-! ### Unified cylinder-function Green's kernel and holomorphic extension -/

/-- Unified centrifugal Green's kernel on `ℝ`:
`((Θ(x y) √(x y)) / (c t)) * exp(-(x^2 + y^2) / (4 i t)) * Z(x y / (2 t))`. -/
def centrifugalCylGreen (c : ℂ) (Z : ℂ → ℂ) (t x y : ℝ) : ℂ :=
  (((heavisideStep (x * y) * Real.sqrt (x * y) : ℝ) : ℂ) / (c * (t : ℂ))) *
    Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
    Z (((x * y / (2 * t) : ℝ) : ℂ))

theorem centrifugalCylGreen_def (c : ℂ) (Z : ℂ → ℂ) (t x y : ℝ) :
    centrifugalCylGreen c Z t x y =
      (((heavisideStep (x * y) * Real.sqrt (x * y) : ℝ) : ℂ) / (c * (t : ℂ))) *
        Complex.exp (-(((x ^ 2 + y ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ)))) *
        Z (((x * y / (2 * t) : ℝ) : ℂ)) := by rfl

/-- Holomorphic right/left-half-plane extension of `centrifugalCylGreen` to `{z ∈ ℂ | z.re ≠ 0}`. -/
def centrifugalCylExt (c : ℂ) (Z : ℂ → ℂ) (t x : ℝ) (z : ℂ) : ℂ :=
  if 0 < x * z.re then
    (((x : ℂ) * z) ^ (1 / 2 : ℂ) / (c * (t : ℂ))) *
      Complex.exp (-(((x : ℂ) ^ 2 + z ^ 2) / (4 * Complex.I * (t : ℂ)))) *
      Z (((x : ℂ) * z) / (2 * (t : ℂ)))
  else 0

theorem centrifugalCylExt_def (c : ℂ) (Z : ℂ → ℂ) (t x : ℝ) (z : ℂ) :
    centrifugalCylExt c Z t x z =
      if 0 < x * z.re then
        (((x : ℂ) * z) ^ (1 / 2 : ℂ) / (c * (t : ℂ))) *
          Complex.exp (-(((x : ℂ) ^ 2 + z ^ 2) / (4 * Complex.I * (t : ℂ)))) *
          Z (((x : ℂ) * z) / (2 * (t : ℂ)))
      else 0 := by rfl

theorem centrifugalCylExt_ofReal (c : ℂ) (Z : ℂ → ℂ) (t x y : ℝ) :
    centrifugalCylExt c Z t x (y : ℂ) = centrifugalCylGreen c Z t x y := by
  dsimp only [centrifugalCylExt, centrifugalCylGreen]
  simp only [Complex.ofReal_re]
  split_ifs with hxy
  · rw [heavisideStep_of_pos hxy, one_mul,
      show (x : ℂ) * (y : ℂ) = ((x * y : ℝ) : ℂ) by push_cast; rfl,
      centrifugal_ofReal_cpow_half hxy.le]
    push_cast
    rfl
  · rw [heavisideStep_of_nonpos (not_lt.mp hxy), zero_mul, Complex.ofReal_zero, zero_div,
      zero_mul, zero_mul]

private lemma arg_div_two_t_mem_slitPlane {t x : ℝ} {z : ℂ} (ht : 0 < t) (hxz : 0 < x * z.re) :
    ((x : ℂ) * z) / (2 * (t : ℂ)) ∈ Complex.slitPlane := by
  left
  have h : (((x : ℂ) * z) / (2 * (t : ℂ))).re = (x * z.re) / (2 * t) := by
    rw [show ((x : ℂ) * z) / (2 * (t : ℂ)) = ((x / (2 * t) : ℝ) : ℂ) * z by
      push_cast; ring, Complex.re_ofReal_mul]
    ring
  rw [h]
  exact div_pos hxz (by positivity)

private lemma differentiableOn_centrifugalCylExt {c : ℂ} {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane) {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    DifferentiableOn ℂ (centrifugalCylExt c Z t x) {z : ℂ | z.re ≠ 0} := by
  intro z hz
  have hxz_ne : x * z.re ≠ 0 := mul_ne_zero hx hz
  rcases lt_or_gt_of_ne hxz_ne with hneg | hpos
  · have hopen : IsOpen {w : ℂ | x * w.re < 0} :=
      isOpen_lt (continuous_const.mul Complex.continuous_re) continuous_const
    have hev : centrifugalCylExt c Z t x =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hneg] with w hw
      simp [centrifugalCylExt, not_lt.mpr hw.le]
    exact ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq hev).differentiableWithinAt
  · have hopen : IsOpen {w : ℂ | 0 < x * w.re} :=
      isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
    have hmul_slit : (x : ℂ) * z ∈ Complex.slitPlane := by
      left; simpa using hpos
    have hw_slit : ((x : ℂ) * z) / (2 * (t : ℂ)) ∈ Complex.slitPlane :=
      arg_div_two_t_mem_slitPlane ht hpos
    have hd1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ (((x : ℂ) * w) ^ (1 / 2 : ℂ) / (c * (t : ℂ)))) z :=
      (((differentiableAt_id.const_mul (x : ℂ)).cpow_const hmul_slit).div_const (c * (t : ℂ)))
    have hd2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-(((x : ℂ) ^ 2 + w ^ 2) / (4 * Complex.I * (t : ℂ))))) z :=
      (((differentiableAt_const ((x : ℂ) ^ 2)).add (differentiableAt_id.pow 2)).div_const
        (4 * Complex.I * (t : ℂ))).neg.cexp
    have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ Z (((x : ℂ) * w) / (2 * (t : ℂ)))) z :=
      (hZ _ hw_slit).differentiableAt.comp z
        ((differentiableAt_id.const_mul (x : ℂ)).div_const (2 * (t : ℂ)))
    have hev : centrifugalCylExt c Z t x =ᶠ[𝓝 z] fun w ↦
        (((x : ℂ) * w) ^ (1 / 2 : ℂ) / (c * (t : ℂ))) *
          Complex.exp (-(((x : ℂ) ^ 2 + w ^ 2) / (4 * Complex.I * (t : ℂ)))) *
          Z (((x : ℂ) * w) / (2 * (t : ℂ))) := by
      filter_upwards [hopen.mem_nhds hpos] with w hw
      simp [centrifugalCylExt, hw]
    exact (((hd1.mul hd2).mul hd3).congr_of_eventuallyEq hev).differentiableWithinAt

/-! ### Active-branch reduced kernel, derivatives, PDE, and `MemAC12` -/

private def reducedActive (c : ℂ) (Z : ℂ → ℂ) (t x : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ *
    reducedCylProfile Z (((x : ℂ) * z) / (2 * (t : ℂ)))

private lemma reducedGreensKernel_eq_reducedActive {c : ℂ} {Z : ℂ → ℂ} {t x : ℝ} {z : ℂ}
    (ht : 0 < t) (hxz : 0 < x * z.re) :
    reducedGreensKernel (fun s ↦ 1 / (4 * s)) (centrifugalCylExt c Z) t x z =
      reducedActive c Z t x z := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hst0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by
    exact_mod_cast Real.sq_sqrt ht.le
  set w : ℂ := ((x : ℂ) * z) / (2 * (t : ℂ))
  have h2t_mul : ((2 * t : ℝ) : ℂ) * w = (x : ℂ) * z := by
    dsimp only [w]; push_cast; field_simp [ht0]
  have hcpow : ((x : ℂ) * z) ^ (1 / 2 : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.sqrt t : ℂ) * w ^ (1 / 2 : ℂ) := by
    rw [← h2t_mul, centrifugal_ofReal_mul_cpow_half (by positivity),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), Complex.ofReal_mul, mul_assoc]
  have hexp_sum :
      -Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2 +
        (-(((x : ℂ) ^ 2 + z ^ 2) / (4 * Complex.I * (t : ℂ)))) = Complex.I * w := by
    dsimp only [w]
    push_cast
    field_simp [Complex.I_ne_zero, ht0]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [reducedGreensKernel_def]
  simp only [centrifugalCylExt, hxz, ↓reduceIte]
  dsimp only [reducedActive, reducedCylProfile, liouvilleProfile]
  rw [hcpow]
  have hexp_mul :
      Complex.exp (-Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
        Complex.exp (-(((x : ℂ) ^ 2 + z ^ 2) / (4 * Complex.I * (t : ℂ)))) =
        Complex.exp (Complex.I * w) := by
    rw [← Complex.exp_add, hexp_sum]
  calc
    Complex.exp (-Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
        ((Real.sqrt 2 : ℂ) * (Real.sqrt t : ℂ) * w ^ (1 / 2 : ℂ) / (c * (t : ℂ)) *
          Complex.exp (-(((x : ℂ) ^ 2 + z ^ 2) / (4 * Complex.I * (t : ℂ)))) * Z w)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt t : ℂ) / (c * (t : ℂ))) *
          (Complex.exp (-Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
            Complex.exp (-(((x : ℂ) ^ 2 + z ^ 2) / (4 * Complex.I * (t : ℂ))))) *
          (w ^ (1 / 2 : ℂ) * Z w) := by ring
    _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt t : ℂ) / (c * (t : ℂ))) *
          (Complex.exp (Complex.I * w) * (w ^ (1 / 2 : ℂ) * Z w)) := by rw [hexp_mul]; ring
    _ = (Real.sqrt 2 : ℂ) / c * (Real.sqrt t : ℂ)⁻¹ *
          (Complex.exp (Complex.I * w) * (w ^ (1 / 2 : ℂ) * Z w)) := by
          congr 1
          rw [← hst_sq]
          by_cases hc : c = 0
          · subst hc; simp
          · field_simp [hc, hst0]

private lemma centrifugalCylExt_eq_osc_mul_reducedActive {c : ℂ} {Z : ℂ → ℂ} {t x : ℝ} {z : ℂ}
    (ht : 0 < t) (hxz : 0 < x * z.re) :
    centrifugalCylExt c Z t x z =
      Complex.exp (Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ))) * reducedActive c Z t x z := by
  rw [← reducedGreensKernel_eq_reducedActive ht hxz, reducedGreensKernel_def, ← mul_assoc,
    ← Complex.exp_add]
  have h0 : Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ)) +
      -Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2 = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

private lemma hasDerivAt_inv_sqrt_ofReal {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ)⁻¹)
      (-(1 / (2 * (t : ℂ))) * (Real.sqrt t : ℂ)⁻¹) t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hst0 : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hst.ne'
  have hst_sq : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ))
      ((1 / (2 * Real.sqrt t) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_sqrt ht.ne').ofReal_comp.congr_deriv (by push_cast; rw [one_div])
  refine (hd_sqrt.inv hst0).congr_deriv ?_
  push_cast
  rw [hst_sq]
  field_simp [hst0, Complex.ofReal_ne_zero.mpr ht.ne']

private lemma hasDerivAt_reducedActive_x {c : ℂ} {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane) {t x : ℝ} {z : ℂ}
    (ht : 0 < t) (hxz : 0 < x * z.re) :
    let w := ((x : ℂ) * z) / (2 * (t : ℂ))
    HasDerivAt (fun s : ℝ ↦ reducedActive c Z t s z)
      ((1 / (2 * (x : ℂ)) + Complex.I * z / (2 * (t : ℂ))) * reducedActive c Z t x z +
        ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))) *
          (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)) x := by
  intro w
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ by simp [h] at hxz)
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hxz
  have hw : w ∈ Complex.slitPlane := arg_div_two_t_mem_slitPlane ht hxz
  have hinner : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * z) / (2 * (t : ℂ)))
      (z / (2 * (t : ℂ))) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp).mul_const z).div_const (2 * (t : ℂ))
  have hcomp := (hasDerivAt_reducedCylProfile hZ hw).scomp x hinner
  refine (hcomp.const_mul (((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹)).congr_deriv ?_
  simp only [smul_eq_mul, reducedActive]
  dsimp only [w]
  field_simp [ht0, hx0, hz0]

private lemma hasDerivAt_reducedActive_xx {c ν : ℂ} {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane)
    (hode : ∀ w ∈ Complex.slitPlane,
      w ^ 2 * deriv (deriv Z) w + w * deriv Z w + (w ^ 2 - ν ^ 2) * Z w = 0)
    {t x : ℝ} {z : ℂ} (ht : 0 < t) (hxz : 0 < x * z.re) :
    let w := ((x : ℂ) * z) / (2 * (t : ℂ))
    HasDerivAt (deriv (fun s : ℝ ↦ reducedActive c Z t s z))
      (((ν ^ 2 - 1 / 4) / (x : ℂ) ^ 2 - z ^ 2 / (2 * (t : ℂ) ^ 2) +
          Complex.I * z / (2 * (t : ℂ) * (x : ℂ))) * reducedActive c Z t x z +
        ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ *
          (Complex.I * z ^ 2 / (2 * (t : ℂ) ^ 2)) *
          (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)) x := by
  intro w
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ by simp [h] at hxz)
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hxz
  have hw : w ∈ Complex.slitPlane := arg_div_two_t_mem_slitPlane ht hxz
  let g₁ : ℝ → ℂ := fun s ↦
    ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))) *
      deriv (reducedCylProfile Z) (((s : ℂ) * z) / (2 * (t : ℂ)))
  have hopen : IsOpen {s : ℝ | 0 < s * z.re} :=
    isOpen_lt continuous_const (continuous_id.mul continuous_const)
  have hev : deriv (fun s : ℝ ↦ reducedActive c Z t s z) =ᶠ[𝓝 x] g₁ := by
    filter_upwards [hopen.mem_nhds hxz] with s hs
    have hws : ((s : ℂ) * z) / (2 * (t : ℂ)) ∈ Complex.slitPlane :=
      arg_div_two_t_mem_slitPlane ht hs
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ by simp [h] at hs)
    rw [(hasDerivAt_reducedActive_x hZ ht hs).deriv]
    dsimp only [g₁, reducedActive]
    rw [(hasDerivAt_reducedCylProfile hZ hws).deriv]
    field_simp [ht0, hs0, hz0]
  have hinner : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * z) / (2 * (t : ℂ)))
      (z / (2 * (t : ℂ))) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp).mul_const z).div_const (2 * (t : ℂ))
  have hcomp := (hasDerivAt_deriv_reducedCylProfile hZ hode hw).scomp x hinner
  refine ((hcomp.const_mul
    (((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))))).congr_deriv
      ?_).congr_of_eventuallyEq hev
  simp only [smul_eq_mul, reducedActive]
  dsimp only [w]
  field_simp [ht0, hx0, hz0]

private lemma hasDerivAt_reducedActive_t {c : ℂ} {Z : ℂ → ℂ}
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane) {t x : ℝ} {z : ℂ}
    (ht : 0 < t) (hxz : 0 < x * z.re) :
    let w := ((x : ℂ) * z) / (2 * (t : ℂ))
    HasDerivAt (fun s : ℝ ↦ reducedActive c Z s x z)
      ((-(1 / (t : ℂ)) - Complex.I * (x : ℂ) * z / (2 * (t : ℂ) ^ 2)) * reducedActive c Z t x z -
        ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (1 / (t : ℂ)) *
          (w * (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w))) t := by
  intro w
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ by simp [h] at hxz)
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hxz
  have hw : w ∈ Complex.slitPlane := arg_div_two_t_mem_slitPlane ht hxz
  have hinner : HasDerivAt (fun s : ℝ ↦ ((x : ℂ) * z) / (2 * (s : ℂ)))
      (-(((x : ℂ) * z) / (2 * (t : ℂ) ^ 2))) t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul (2 : ℂ)
    have hinv := (hmul.inv (mul_ne_zero two_ne_zero ht0)).const_mul ((x : ℂ) * z)
    refine hinv.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Pi.inv_apply]; ring) |>.congr_deriv ?_
    field_simp [ht0]
  have hcomp := (hasDerivAt_reducedCylProfile hZ hw).scomp t hinner
  have hprod := ((hasDerivAt_inv_sqrt_ofReal ht).const_mul ((Real.sqrt 2 : ℂ) / c)).mul hcomp
  refine hprod.congr_deriv ?_
  simp only [Function.comp_def, smul_eq_mul, reducedActive]
  dsimp only [w]
  field_simp [ht0, hx0, hz0]
  ring

private lemma isLocallyACOn_of_hasDerivAt {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : I.OrdConnected) (hI_ne : I.Nonempty) {f f' : ℝ → ℂ}
    (hdf : ∀ s ∈ I, HasDerivAt f (f' s) s) (hcont : ContinuousOn f' I) :
    IsLocallyACOn I f := by
  rw [isLocallyACOn_iff_exists_locallyIntegrableOn hI_open hI_conn hI_ne]
  refine ⟨f', hcont.locallyIntegrableOn hI_open.measurableSet, fun x hx y hy ↦ ?_⟩
  have hsub : uIcc x y ⊆ I := hI_conn.uIcc_subset hx hy
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hdf s (hsub hs))
    (hcont.mono hsub).intervalIntegrable).symm

private lemma hasDerivAt_oscFactor_x {t x : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (z - (s : ℂ)) ^ 2 / (4 * (t : ℂ))))
      ((-Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) *
        Complex.exp (Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ)))) x := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1) x := by
    simpa using ((hasDerivAt_id' x).ofReal_comp).const_sub z
  have hsq : HasDerivAt (fun s : ℝ ↦ (z - (s : ℂ)) ^ 2) (-2 * (z - (x : ℂ))) x :=
    ((hsub.pow 2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (z - (s : ℂ)) ^ 2 / (4 * (t : ℂ)))
      (-Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) x :=
    ((hsq.const_mul Complex.I).div_const (4 * (t : ℂ))).congr_deriv (by field_simp [ht0]; ring)
  exact (Complex.hasDerivAt_exp _ |>.scomp x harg).congr_deriv (by simp [smul_eq_mul, mul_comm])

private lemma hasDerivAt_oscFactor_t {t x : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (s : ℂ))))
      ((-Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) *
        Complex.exp (Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ)))) t := by
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hmul : HasDerivAt (fun s : ℝ ↦ 4 * (s : ℂ)) 4 t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp).const_mul (4 : ℂ)
  have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (s : ℂ)))
      (-Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) t := by
    refine ((hmul.inv (mul_ne_zero (by norm_num) ht0)).const_mul
      (Complex.I * (z - (x : ℂ)) ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only [Pi.inv_apply]; ring) |>.congr_deriv ?_
    field_simp [ht0]
  exact (Complex.hasDerivAt_exp _ |>.scomp t harg).congr_deriv (by simp [smul_eq_mul, mul_comm])

private lemma pde_and_ac12_centrifugalCylExt {lam : ℝ} {c ν : ℂ} {Z : ℂ → ℂ}
    (hν : ν ^ 2 = ((1 / 4 + lam : ℝ) : ℂ))
    (hZ : AnalyticOnNhd ℂ Z Complex.slitPlane)
    (hode : ∀ w ∈ Complex.slitPlane,
      w ^ 2 * deriv (deriv Z) w + w * deriv Z w + (w ^ 2 - ν ^ 2) * Z w = 0)
    {z : ℂ} (hz : z.re ≠ 0) :
    MemAC12 ⊤ (fun t x ↦ centrifugalCylExt c Z t x z) ∧
      ∀ t > (0 : ℝ), ∀ x : ℝ, x ≠ 0 →
        Complex.I * deriv (fun s ↦ centrifugalCylExt c Z s x z) t =
          -deriv (deriv (fun s ↦ centrifugalCylExt c Z t s z)) x +
            ((lam : ℂ) / (x : ℂ) ^ 2) * centrifugalCylExt c Z t x z := by
  have hnu_sub : ν ^ 2 - 1 / 4 = (lam : ℂ) := by rw [hν]; push_cast; ring
  let E : ℝ → ℝ → ℂ := fun t x ↦ Complex.exp (Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ)))
  let gX : ℝ → ℝ → ℂ := fun t x ↦
    let w := ((x : ℂ) * z) / (2 * (t : ℂ))
    (1 / (2 * (x : ℂ)) + Complex.I * z / (2 * (t : ℂ))) * reducedActive c Z t x z +
      ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))) *
        (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)
  let gXX : ℝ → ℝ → ℂ := fun t x ↦
    let w := ((x : ℂ) * z) / (2 * (t : ℂ))
    (((lam : ℂ) / (x : ℂ) ^ 2 - z ^ 2 / (2 * (t : ℂ) ^ 2) +
        Complex.I * z / (2 * (t : ℂ) * (x : ℂ))) * reducedActive c Z t x z +
      ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ *
        (Complex.I * z ^ 2 / (2 * (t : ℂ) ^ 2)) *
        (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w))
  let gT : ℝ → ℝ → ℂ := fun t x ↦
    let w := ((x : ℂ) * z) / (2 * (t : ℂ))
    (-(1 / (t : ℂ)) - Complex.I * (x : ℂ) * z / (2 * (t : ℂ) ^ 2)) * reducedActive c Z t x z -
      ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (1 / (t : ℂ)) *
        (w * (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w))
  let extX : ℝ → ℝ → ℂ := fun t x ↦
    (-Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * E t x * reducedActive c Z t x z +
      E t x * gX t x
  let extXX : ℝ → ℝ → ℂ := fun t x ↦
    (Complex.I / (2 * (t : ℂ)) - (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) *
      E t x * reducedActive c Z t x z +
      2 * ((-Complex.I * (z - (x : ℂ)) / (2 * (t : ℂ))) * E t x) * gX t x +
      E t x * gXX t x
  let extT : ℝ → ℝ → ℂ := fun t x ↦
    (-Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) * E t x * reducedActive c Z t x z +
      E t x * gT t x
  have hact_t : ∀ x : ℝ, 0 < x * z.re →
      (∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s ↦ centrifugalCylExt c Z s x z) (extT t x) t) ∧
        ContinuousOn (fun t ↦ extT t x) (Ioi 0) := by
    intro x hxz
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · have hev : (fun s ↦ centrifugalCylExt c Z s x z) =ᶠ[𝓝 t]
          fun s ↦ E s x * reducedActive c Z s x z := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact centrifugalCylExt_eq_osc_mul_reducedActive hs hxz
      exact (((hasDerivAt_oscFactor_t ht z).mul
        (hasDerivAt_reducedActive_t hZ ht hxz)).congr_deriv (by
          dsimp only [extT, E, gT])).congr_of_eventuallyEq hev
    · intro t ht
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
      have hst0 : (Real.sqrt t : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
      have hw : ((x : ℂ) * z) / (2 * (t : ℂ)) ∈ Complex.slitPlane :=
        arg_div_two_t_mem_slitPlane ht hxz
      have hc_w : ContinuousAt (fun s : ℝ ↦ ((x : ℂ) * z) / (2 * (s : ℂ))) t :=
        continuousAt_const.div (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
          (mul_ne_zero two_ne_zero ht0)
      have hc_Z : ContinuousAt (fun s : ℝ ↦ Z (((x : ℂ) * z) / (2 * (s : ℂ)))) t :=
        (hZ _ hw).continuousAt.comp (f := fun s : ℝ ↦ ((x : ℂ) * z) / (2 * (s : ℂ))) hc_w
      have hc_dZ : ContinuousAt (fun s : ℝ ↦ deriv Z (((x : ℂ) * z) / (2 * (s : ℂ)))) t :=
        (hZ _ hw).deriv.continuousAt.comp (f := fun s : ℝ ↦ ((x : ℂ) * z) / (2 * (s : ℂ))) hc_w
      have hc_cpow : ContinuousAt
          (fun s : ℝ ↦ (((x : ℂ) * z) / (2 * (s : ℂ))) ^ (1 / 2 : ℂ)) t :=
        hc_w.cpow continuousAt_const (Complex.mem_slitPlane_iff.mp hw)
      have hc_inv_sqrt : ContinuousAt (fun s : ℝ ↦ (Real.sqrt s : ℂ)⁻¹) t :=
        (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.inv₀ hst0
      have hc_E : ContinuousAt (fun s : ℝ ↦ E s x) t :=
        (hasDerivAt_oscFactor_t ht z).continuousAt
      have hc_red : ContinuousAt (fun s : ℝ ↦ reducedActive c Z s x z) t :=
        (hasDerivAt_reducedActive_t hZ ht hxz).continuousAt
      have hc_inv_t : ContinuousAt (fun s : ℝ ↦ (1 / (s : ℂ))) t :=
        continuousAt_const.div Complex.continuous_ofReal.continuousAt ht0
      have hc_inv_t2 :
          ContinuousAt (fun s : ℝ ↦ (-Complex.I * (z - (x : ℂ)) ^ 2 / (4 * (s : ℂ) ^ 2))) t :=
        continuousAt_const.div (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.pow 2))
          (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
      have hc_coef : ContinuousAt
          (fun s : ℝ ↦ -(1 / (s : ℂ)) - Complex.I * (x : ℂ) * z / (2 * (s : ℂ) ^ 2)) t :=
        hc_inv_t.neg.sub (continuousAt_const.div (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.pow 2))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)))
      have hc_exp_w : ContinuousAt
          (fun s : ℝ ↦ Complex.exp (Complex.I * (((x : ℂ) * z) / (2 * (s : ℂ))))) t :=
        Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hc_w)
      have hc_gT : ContinuousAt (fun s : ℝ ↦ gT s x) t := by
        dsimp only [gT]
        exact (hc_coef.mul hc_red).sub
          (((continuousAt_const.mul hc_inv_sqrt).mul hc_inv_t).mul
            (hc_w.mul ((hc_exp_w.mul hc_cpow).mul hc_dZ)))
      exact (((hc_inv_t2.mul hc_E).mul hc_red).add (hc_E.mul hc_gT)).continuousWithinAt
  have hact_x : ∀ t > (0 : ℝ), ∀ x : ℝ, 0 < x * z.re →
      HasDerivAt (fun s ↦ centrifugalCylExt c Z t s z) (extX t x) x ∧
        HasDerivAt (deriv (fun s ↦ centrifugalCylExt c Z t s z)) (extXX t x) x ∧
        ContinuousAt (fun s ↦ extX t s) x ∧
        ContinuousAt (fun s ↦ extXX t s) x := by
    intro t ht x hxz
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hopen : IsOpen {s : ℝ | 0 < s * z.re} :=
      isOpen_lt continuous_const (continuous_id.mul continuous_const)
    have hdx_point : ∀ s : ℝ, 0 < s * z.re →
        HasDerivAt (fun u ↦ centrifugalCylExt c Z t u z) (extX t s) s := by
      intro s hs
      have hev : (fun u ↦ centrifugalCylExt c Z t u z) =ᶠ[𝓝 s]
          fun u ↦ E t u * reducedActive c Z t u z := by
        filter_upwards [hopen.mem_nhds hs] with u hu
        exact centrifugalCylExt_eq_osc_mul_reducedActive ht hu
      exact (((hasDerivAt_oscFactor_x ht z).mul
        (hasDerivAt_reducedActive_x hZ ht hs)).congr_deriv (by
          dsimp only [extX, E, gX])).congr_of_eventuallyEq hev
    have hev_dx : deriv (fun u ↦ centrifugalCylExt c Z t u z) =ᶠ[𝓝 x] fun s ↦ extX t s := by
      filter_upwards [hopen.mem_nhds hxz] with s hs using (hdx_point s hs).deriv
    have hd_lin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (z - (s : ℂ)) / (2 * (t : ℂ)))
        (Complex.I / (2 * (t : ℂ))) x := by
      have hsub : HasDerivAt (fun s : ℝ ↦ z - (s : ℂ)) (-1) x := by
        simpa using ((hasDerivAt_id' x).ofReal_comp).const_sub z
      exact ((hsub.const_mul (-Complex.I)).div_const (2 * (t : ℂ))).congr_deriv (by ring)
    have hd_gX : HasDerivAt (fun s : ℝ ↦ gX t s) (gXX t x) x := by
      have hev_gX : (fun s : ℝ ↦ gX t s) =ᶠ[𝓝 x]
          deriv (fun s : ℝ ↦ reducedActive c Z t s z) := by
        filter_upwards [hopen.mem_nhds hxz] with s hs
        exact (hasDerivAt_reducedActive_x hZ ht hs).deriv.symm
      have hxx := hasDerivAt_reducedActive_xx (c := c) hZ hode ht hxz
      rw [hnu_sub] at hxx
      exact hxx.congr_of_eventuallyEq hev_gX
    have hd_extX : HasDerivAt (fun s : ℝ ↦ extX t s) (extXX t x) x := by
      have hE := hasDerivAt_oscFactor_x (x := x) ht z
      have hR := hasDerivAt_reducedActive_x (c := c) hZ ht hxz
      have h1 := ((hd_lin.mul hE).mul hR)
      have h2 := hE.mul hd_gX
      refine (h1.add h2).congr_deriv ?_
      dsimp only [extXX, E, gX, Pi.mul_apply]
      field_simp [ht0]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun h ↦ by simp [h] at hxz)
    have hw : ((x : ℂ) * z) / (2 * (t : ℂ)) ∈ Complex.slitPlane :=
      arg_div_two_t_mem_slitPlane ht hxz
    have hc_w : ContinuousAt (fun s : ℝ ↦ ((s : ℂ) * z) / (2 * (t : ℂ))) x :=
      (Complex.continuous_ofReal.continuousAt.mul continuousAt_const).div_const _
    have hc_dZ : ContinuousAt (fun s : ℝ ↦ deriv Z (((s : ℂ) * z) / (2 * (t : ℂ)))) x :=
      (hZ _ hw).deriv.continuousAt.comp (f := fun s : ℝ ↦ ((s : ℂ) * z) / (2 * (t : ℂ))) hc_w
    have hc_cpow : ContinuousAt
        (fun s : ℝ ↦ (((s : ℂ) * z) / (2 * (t : ℂ))) ^ (1 / 2 : ℂ)) x :=
      hc_w.cpow continuousAt_const (Complex.mem_slitPlane_iff.mp hw)
    have hc_exp_w : ContinuousAt
        (fun s : ℝ ↦ Complex.exp (Complex.I * (((s : ℂ) * z) / (2 * (t : ℂ))))) x :=
      Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hc_w)
    have hc_E : ContinuousAt (fun s : ℝ ↦ E t s) x :=
      (hasDerivAt_oscFactor_x (x := x) ht z).continuousAt
    have hc_red : ContinuousAt (fun s : ℝ ↦ reducedActive c Z t s z) x :=
      (hasDerivAt_reducedActive_x hZ ht hxz).continuousAt
    have hc_inv_x : ContinuousAt (fun s : ℝ ↦ (x : ℂ)⁻¹) x := continuousAt_const
    have hc_s_inv : ContinuousAt (fun s : ℝ ↦ (s : ℂ)⁻¹) x :=
      Complex.continuous_ofReal.continuousAt.inv₀ hx0
    have hc_gXX : ContinuousAt (fun s : ℝ ↦ gXX t s) x := by
      dsimp only [gXX]
      have hc1 : ContinuousAt (fun s : ℝ ↦ (lam : ℂ) / (s : ℂ) ^ 2 -
          z ^ 2 / (2 * (t : ℂ) ^ 2) + Complex.I * z / (2 * (t : ℂ) * (s : ℂ))) x :=
        ((continuousAt_const.div (Complex.continuous_ofReal.continuousAt.pow 2)
          (pow_ne_zero 2 hx0)).sub continuousAt_const).add
          (continuousAt_const.div (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
            (mul_ne_zero (mul_ne_zero two_ne_zero ht0) hx0))
      exact (hc1.mul hc_red).add
        (continuousAt_const.mul ((hc_exp_w.mul hc_cpow).mul hc_dZ))
    have hc_extXX : ContinuousAt (fun s : ℝ ↦ extXX t s) x := by
      have hc_p1 : ContinuousAt (fun s : ℝ ↦
          (Complex.I / (2 * (t : ℂ)) - (z - (s : ℂ)) ^ 2 / (4 * (t : ℂ) ^ 2)) *
            E t s * reducedActive c Z t s z) x :=
        (((continuousAt_const.sub (((continuousAt_const.sub
          Complex.continuous_ofReal.continuousAt).pow 2).div_const _)).mul hc_E).mul hc_red)
      have hc_p2 : ContinuousAt (fun s : ℝ ↦
          2 * ((-Complex.I * (z - (s : ℂ)) / (2 * (t : ℂ))) * E t s) * gX t s) x :=
        ((continuousAt_const.mul (((continuousAt_const.mul
          (continuousAt_const.sub Complex.continuous_ofReal.continuousAt)).div_const
            _).mul hc_E)).mul hd_gX.continuousAt)
      exact (hc_p1.add hc_p2).add (hc_E.mul hc_gXX)
    exact ⟨hdx_point x hxz, hd_extX.congr_of_eventuallyEq hev_dx,
      hd_extX.continuousAt, hc_extXX⟩
  refine ⟨?_, ?_⟩
  · rw [memAC12_def, timeInterval_top]
    refine ⟨fun x hx ↦ ?_, fun t ht ↦ ?_⟩
    · have hxz_ne : x * z.re ≠ 0 := mul_ne_zero hx hz
      rcases lt_or_gt_of_ne hxz_ne with hneg | hpos
      · have heq : (fun s : ℝ ↦ centrifugalCylExt c Z s x z) = fun _ ↦ 0 := by
          ext s; simp [centrifugalCylExt, not_lt.mpr hneg.le]
        rw [heq]
        exact isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
          (fun s _ ↦ hasDerivAt_const s 0) continuousOn_const
      · obtain ⟨hdt, hct⟩ := hact_t x hpos
        exact isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩ hdt hct
    · rw [isLocallyACPunctured_def, isLocallyACPunctured_def]
      rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
      · -- `z.re < 0`: active on `Iio 0`, zero on `Ioi 0`
        have hpos_on_Iio : ∀ x ∈ Iio (0 : ℝ), 0 < x * z.re :=
          fun x hx ↦ mul_pos_of_neg_of_neg hx hz_neg
        have hzero_Ioi : EqOn (fun s ↦ centrifugalCylExt c Z t s z) 0 (Ioi 0) :=
          fun s hs ↦ by
            simp [centrifugalCylExt, not_lt.mpr (mul_neg_of_pos_of_neg hs hz_neg).le]
        have hdzero_Ioi : EqOn (deriv (fun s ↦ centrifugalCylExt c Z t s z)) 0 (Ioi 0) :=
          fun s hs ↦ by
            have hev : (fun u ↦ centrifugalCylExt c Z t u z) =ᶠ[𝓝 s] 0 := by
              filter_upwards [Ioi_mem_nhds hs] with u hu using hzero_Ioi hu
            exact ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev).deriv
        refine ⟨⟨isLocallyACOn_of_hasDerivAt isOpen_Iio ordConnected_Iio ⟨-1, by norm_num⟩
            (fun x hx ↦ (hact_x t ht x (hpos_on_Iio x hx)).1)
            (fun x hx ↦ (hact_x t ht x (hpos_on_Iio x hx)).2.2.1.continuousWithinAt),
          isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
            (fun x hx ↦ (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
              (by filter_upwards [Ioi_mem_nhds hx] with u hu using hzero_Ioi hu))
            continuousOn_const⟩,
          ⟨isLocallyACOn_of_hasDerivAt isOpen_Iio ordConnected_Iio ⟨-1, by norm_num⟩
            (fun x hx ↦ (hact_x t ht x (hpos_on_Iio x hx)).2.1)
            (fun x hx ↦ (hact_x t ht x (hpos_on_Iio x hx)).2.2.2.continuousWithinAt),
          isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
            (fun x hx ↦ (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
              (by filter_upwards [Ioi_mem_nhds hx] with u hu using hdzero_Ioi hu))
            continuousOn_const⟩⟩
      · -- `0 < z.re`: zero on `Iio 0`, active on `Ioi 0`
        have hpos_on_Ioi : ∀ x ∈ Ioi (0 : ℝ), 0 < x * z.re :=
          fun x hx ↦ mul_pos hx hz_pos
        have hzero_Iio : EqOn (fun s ↦ centrifugalCylExt c Z t s z) 0 (Iio 0) :=
          fun s hs ↦ by
            simp [centrifugalCylExt, not_lt.mpr (mul_neg_of_neg_of_pos hs hz_pos).le]
        have hdzero_Iio : EqOn (deriv (fun s ↦ centrifugalCylExt c Z t s z)) 0 (Iio 0) :=
          fun s hs ↦ by
            have hev : (fun u ↦ centrifugalCylExt c Z t u z) =ᶠ[𝓝 s] 0 := by
              filter_upwards [Iio_mem_nhds hs] with u hu using hzero_Iio hu
            exact ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev).deriv
        refine ⟨⟨isLocallyACOn_of_hasDerivAt isOpen_Iio ordConnected_Iio ⟨-1, by norm_num⟩
            (fun x hx ↦ (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
              (by filter_upwards [Iio_mem_nhds hx] with u hu using hzero_Iio hu))
            continuousOn_const,
          isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
            (fun x hx ↦ (hact_x t ht x (hpos_on_Ioi x hx)).1)
            (fun x hx ↦ (hact_x t ht x (hpos_on_Ioi x hx)).2.2.1.continuousWithinAt)⟩,
          ⟨isLocallyACOn_of_hasDerivAt isOpen_Iio ordConnected_Iio ⟨-1, by norm_num⟩
            (fun x hx ↦ (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq
              (by filter_upwards [Iio_mem_nhds hx] with u hu using hdzero_Iio hu))
            continuousOn_const,
          isLocallyACOn_of_hasDerivAt isOpen_Ioi ordConnected_Ioi ⟨1, zero_lt_one⟩
            (fun x hx ↦ (hact_x t ht x (hpos_on_Ioi x hx)).2.1)
            (fun x hx ↦ (hact_x t ht x (hpos_on_Ioi x hx)).2.2.2.continuousWithinAt)⟩⟩
  · intro t ht x hx
    have hxz_ne : x * z.re ≠ 0 := mul_ne_zero hx hz
    rcases lt_or_gt_of_ne hxz_ne with hneg | hpos
    · have hopen_x : IsOpen {s : ℝ | s * z.re < 0} :=
        isOpen_lt (continuous_id.mul continuous_const) continuous_const
      have hzero_t : deriv (fun s ↦ centrifugalCylExt c Z s x z) t = 0 := by
        have heq : (fun s ↦ centrifugalCylExt c Z s x z) = fun _ ↦ 0 := by
          ext s; simp [centrifugalCylExt, not_lt.mpr hneg.le]
        rw [heq]; simp
      have hzero_xx : deriv (deriv (fun s ↦ centrifugalCylExt c Z t s z)) x = 0 := by
        have hev1 : deriv (fun s ↦ centrifugalCylExt c Z t s z) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen_x.mem_nhds hneg] with s hs
          have hev0 : (fun u ↦ centrifugalCylExt c Z t u z) =ᶠ[𝓝 s] 0 := by
            filter_upwards [hopen_x.mem_nhds hs] with u hu
            simp [centrifugalCylExt, not_lt.mpr hu.le]
          exact ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev0).deriv
        exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev1).deriv
      rw [hzero_t, hzero_xx,
        show centrifugalCylExt c Z t x z = 0 by simp [centrifugalCylExt, not_lt.mpr hneg.le] ]
      simp
    · have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
      rw [((hact_t x hpos).1 t ht).deriv, (hact_x t ht x hpos).2.1.deriv,
        centrifugalCylExt_eq_osc_mul_reducedActive ht hpos]
      dsimp only [extT, extXX, gT, gX, gXX, E]
      field_simp [ht0, hx0]
      ring_nf
      simp only [Complex.I_sq]
      ring

/-! ### Transmission at `x = 0±`, reduced-kernel bounds, and `SatisfiesGreensCoreOn` -/

private lemma satisfiesTransmission_centrifugalCylGreen {c : ℂ} {Z : ℂ → ℂ}
    (hZ_zero : Tendsto (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * Z w)
      (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0))
    {y : ℝ} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    SatisfiesTransmission 1 0 (fun x ↦ centrifugalCylGreen c Z t x y) := by
  have hlim_pos : ∀ {y' : ℝ}, y' ≠ 0 →
      Tendsto (fun x ↦ centrifugalCylGreen c Z t x y') (𝓝[>] 0) (𝓝 0) := by
    intro y' hy'
    rcases lt_or_gt_of_ne hy' with hyn | hyp
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [centrifugalCylGreen, heavisideStep_of_nonpos (mul_neg_of_pos_of_neg hx hyn).le]
    · let w : ℝ → ℂ := fun x ↦ ((x * y' / (2 * t) : ℝ) : ℂ)
      have hw_tendsto : Tendsto w (𝓝[>] 0) (𝓝[{z : ℂ | 0 < z.re}] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous w := by
            dsimp only [w]; fun_prop
          simpa [w] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          simp only [w, Complex.ofReal_re]
          positivity
      let pref : ℝ → ℂ := fun x ↦
        ((Real.sqrt (2 * t) : ℂ) / (c * (t : ℂ))) *
          Complex.exp (-(((x ^ 2 + y' ^ 2 : ℝ) : ℂ) / (4 * Complex.I * (t : ℂ))))
      have hpref_cont : Continuous pref := by dsimp only [pref]; fun_prop
      have hprod := (hpref_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds).mul
        (hZ_zero.comp hw_tendsto)
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have hxy : 0 < x * y' := mul_pos hx hyp
      have hsqrt_eq : (Real.sqrt (x * y') : ℂ) =
          (Real.sqrt (2 * t) : ℂ) * (w x) ^ (1 / 2 : ℂ) := by
        have h1 : ((x * y' : ℝ) : ℂ) = ((2 * t : ℝ) : ℂ) * w x := by
          dsimp only [w]; push_cast; field_simp [ht.ne']
        rw [← centrifugal_ofReal_cpow_half hxy.le, h1,
          centrifugal_ofReal_mul_cpow_half (by positivity)]
      dsimp only [Function.comp_def, pref, centrifugalCylGreen]
      rw [heavisideStep_of_pos hxy, one_mul, hsqrt_eq]
      ring
  have hlim_neg : Tendsto (fun x ↦ centrifugalCylGreen c Z t x y) (𝓝[<] 0) (𝓝 0) := by
    have hneg_nhds : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using tendsto_neg (0 : ℝ) |>.mono_left nhdsWithin_le_nhds,
         by filter_upwards [self_mem_nhdsWithin] with x hx using neg_pos.mpr hx⟩
    refine ((hlim_pos (neg_ne_zero.mpr hy)).comp hneg_nhds).congr fun x ↦ ?_
    simp [centrifugalCylGreen]
  rw [satisfiesTransmission_def]
  right; left
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  exact ⟨h10, rfl, 0, 0, hlim_pos hy, hlim_neg, by simp⟩

private lemma norm_le_exp_norm (z : ℂ) : ‖z‖ ≤ Real.exp ‖z‖ :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ‖z‖)

private lemma sq_norm_le_two_mul_exp_norm (z : ℂ) : ‖z‖ ^ 2 ≤ 2 * Real.exp ‖z‖ := by
  have h := Real.sum_le_exp_of_nonneg (norm_nonneg z) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  linarith [norm_nonneg z]

/-- Master verification of `SatisfiesGreensCoreOn` for centrifugal cylinder kernels. -/
theorem centrifugal_satisfiesGreensCoreOn {lam : ℝ} {c ν : ℂ} (hc : c ≠ 0)
    (hν : ν ^ 2 = ((1 / 4 + lam : ℝ) : ℂ)) {Z : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : Ω ⊆ {z : ℂ | z.re ≠ 0})
    (hZ_anal : AnalyticOnNhd ℂ Z Complex.slitPlane)
    (hZ_ode : ∀ w ∈ Complex.slitPlane,
      w ^ 2 * deriv (deriv Z) w + w * deriv Z w + (w ^ 2 - ν ^ 2) * Z w = 0)
    (hZ_zero : Tendsto (fun w : ℂ ↦ w ^ (1 / 2 : ℂ) * Z w)
      (𝓝[{w : ℂ | 0 < w.re}] 0) (𝓝 0))
    {K₀ K₁ K₂ : ℝ} (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hbd_F : ∀ t > (0 : ℝ), ∀ x : ℝ, ∀ z ∈ Ω, 0 < x * z.re →
      let w := ((x : ℂ) * z) / (2 * (t : ℂ))
      ‖w ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * w) * Z w‖ ≤ K₀)
    (hbd_dZ : ∀ t > (0 : ℝ), ∀ x : ℝ, ∀ z ∈ Ω, 0 < x * z.re →
      let w := ((x : ℂ) * z) / (2 * (t : ℂ))
      ‖Complex.exp (Complex.I * w) * deriv Z w‖ ≤
        K₁ / Real.sqrt ‖w‖ + K₂ / ‖w‖ ^ (3 / 2 : ℝ)) :
    SatisfiesGreensCoreOn Ω ⊤ (fun _ x ↦ (lam : ℂ) / (x : ℂ) ^ 2) 1 0
      (centrifugalCylGreen c Z) (centrifugalCylExt c Z) (fun t ↦ 1 / (4 * t)) := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [satisfiesGreensCoreOn_def]
  refine ⟨ENNReal.zero_lt_top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ x _ y _
    exact centrifugalCylExt_ofReal c Z t x y
  · intro t ht x hx
    rw [timeInterval_top] at ht
    have hd := differentiableOn_centrifugalCylExt (c := c) hZ_anal ht hx
    exact ⟨hd.continuousOn.mono hΩ, hd.mono (interior_subset.trans hΩ)⟩
  · intro z hz
    obtain ⟨hac, hpde⟩ := pde_and_ac12_centrifugalCylExt hν hZ_anal hZ_ode (hΩ hz)
    refine ⟨hac, Eventually.of_forall fun p hp₁ hp₂ ↦ ?_⟩
    rw [timeInterval_top] at hp₁
    exact hpde p.1 hp₁ p.2 hp₂
  · intro y hy t ht
    rw [timeInterval_top] at ht
    exact satisfiesTransmission_centrifugalCylGreen hZ_zero hy ht
  · rw [isLocallyACOnReal_def, timeInterval_top]
    intro x hx y hy hsub
    have hcd : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 / (4 * t)) (uIcc x y) := by
      intro s hs
      have hs0 : s ≠ 0 := (mem_Ioi.mp (hsub hs)).ne'
      exact (contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id)
        (mul_ne_zero (by norm_num) hs0)).contDiffWithinAt
    exact hcd.absolutelyContinuousOnInterval
  · intro t ht
    rw [timeInterval_top] at ht
    have ht' : 0 < t := ht
    positivity
  · have hmul : Tendsto (fun t : ℝ ↦ 4 * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ 4 * t).tendsto 0).mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using mul_pos (by norm_num) ht⟩
    exact (tendsto_inv_nhdsGT_zero.comp hmul).congr fun t ↦ by simp [one_div]
  · -- Growth bounds with `p = 1`
    let γ : ℝ → ℝ := fun t ↦ (Real.sqrt 2 / ‖c‖) / Real.sqrt t
    let A₀ : ℝ → ℝ → ℝ := fun t _ ↦ γ t * K₀
    let A₁ : ℝ → ℝ → ℝ := fun t x ↦
      (1 / (2 * |x|) + 1 / (2 * t)) * A₀ t x + γ t * (K₁ / (2 * t) + K₂ / |x|)
    let A₂ : ℝ → ℝ → ℝ := fun t x ↦
      ((|lam| / x ^ 2 + 1 / (2 * t * |x|) + 1 / t ^ 2) * A₀ t x +
        γ t * (K₁ / t ^ 2 + K₂ / (t * |x|))) +
      ((1 / t + |x| / (2 * t ^ 2)) * A₀ t x + (γ t / t) * (|x| * K₁ / (2 * t) + K₂))
    let B₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let B₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let B₂ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    refine ⟨1, ⟨by norm_num, by norm_num⟩, A₀, A₁, A₂, B₀, B₁, B₂, ?_, ?_, ?_, ?_⟩
    · -- Continuity and nonnegativity of `A₀, A₁, A₂, B₀, B₁, B₂`
      intro F hF
      have hcont_γ : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1) (timeInterval ⊤ ×ˢ puncturedReal) := by
        intro p hp
        have ht : 0 < p.1 := by simpa [timeInterval_top] using hp.1
        exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp continuousAt_fst)
          (Real.sqrt_pos.mpr ht).ne').continuousWithinAt
      have hcont_A₀ : ContinuousOn (Function.uncurry A₀) (timeInterval ⊤ ×ˢ puncturedReal) :=
        hcont_γ.mul continuousOn_const
      have hcont_abs : ContinuousOn (fun p : ℝ × ℝ ↦ |p.2|) (timeInterval ⊤ ×ˢ puncturedReal) :=
        (continuous_abs.comp continuous_snd).continuousOn
      have hcont_t : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (timeInterval ⊤ ×ˢ puncturedReal) :=
        continuous_fst.continuousOn
      simp only [mem_insert_iff, mem_singleton_iff] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨hcont_A₀, fun t ht x _ ↦ ?_⟩
        rw [timeInterval_top] at ht; dsimp only [A₀, γ]; positivity
      · refine ⟨?_, fun t ht x hx ↦ ?_⟩
        · intro p hp
          have ht : 0 < p.1 := by simpa [timeInterval_top] using hp.1
          have hx : p.2 ≠ 0 := mem_puncturedReal_iff.mp hp.2
          have hc1 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ 1 / (2 * |q.2|) + 1 / (2 * q.1))
              (timeInterval ⊤ ×ˢ puncturedReal) p :=
            ((continuousAt_const.div
              (continuousAt_const.mul (continuous_abs.comp continuous_snd).continuousAt)
              (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hx))).add
              (continuousAt_const.div (continuousAt_const.mul continuous_fst.continuousAt)
                (mul_ne_zero two_ne_zero ht.ne'))).continuousWithinAt
          have hc2 : ContinuousWithinAt (fun q : ℝ × ℝ ↦ K₁ / (2 * q.1) + K₂ / |q.2|)
              (timeInterval ⊤ ×ˢ puncturedReal) p :=
            ((continuousAt_const.div (continuousAt_const.mul continuous_fst.continuousAt)
              (mul_ne_zero two_ne_zero ht.ne')).add
              (continuousAt_const.div (continuous_abs.comp continuous_snd).continuousAt
                (abs_ne_zero.mpr hx))).continuousWithinAt
          exact (hc1.mul (hcont_A₀ p hp)).add ((hcont_γ p hp).mul hc2)
        · rw [timeInterval_top] at ht; have ht' : 0 < t := ht; dsimp only [A₁, A₀, γ]; positivity
      · refine ⟨?_, fun t ht x hx ↦ ?_⟩
        · intro p hp
          have ht : 0 < p.1 := by simpa [timeInterval_top] using hp.1
          have hx : p.2 ≠ 0 := mem_puncturedReal_iff.mp hp.2
          have habs0 : |p.2| ≠ 0 := abs_ne_zero.mpr hx
          have hc_xx1 : ContinuousAt
              (fun q : ℝ × ℝ ↦ |lam| / q.2 ^ 2 + 1 / (2 * q.1 * |q.2|) + 1 / q.1 ^ 2) p :=
            (((continuousAt_const.div (continuous_snd.continuousAt.pow 2) (pow_ne_zero 2 hx)).add
              (continuousAt_const.div ((continuousAt_const.mul continuous_fst.continuousAt).mul
                (continuous_abs.comp continuous_snd).continuousAt)
                (mul_ne_zero (mul_ne_zero two_ne_zero ht.ne') habs0))).add
              (continuousAt_const.div (continuous_fst.continuousAt.pow 2) (pow_ne_zero 2 ht.ne')))
          have hc_xx2 : ContinuousAt
              (fun q : ℝ × ℝ ↦ K₁ / q.1 ^ 2 + K₂ / (q.1 * |q.2|)) p :=
            (continuousAt_const.div (continuous_fst.continuousAt.pow 2) (pow_ne_zero 2 ht.ne')).add
              (continuousAt_const.div (continuous_fst.continuousAt.mul
                (continuous_abs.comp continuous_snd).continuousAt) (mul_ne_zero ht.ne' habs0))
          have hc_t1 : ContinuousAt (fun q : ℝ × ℝ ↦ 1 / q.1 + |q.2| / (2 * q.1 ^ 2)) p :=
            (continuousAt_const.div continuous_fst.continuousAt ht.ne').add
              ((continuous_abs.comp continuous_snd).continuousAt.div
                (continuousAt_const.mul (continuous_fst.continuousAt.pow 2))
                (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht.ne')))
          have hc_t2 : ContinuousAt (fun q : ℝ × ℝ ↦ |q.2| * K₁ / (2 * q.1) + K₂) p :=
            (((continuous_abs.comp continuous_snd).continuousAt.mul continuousAt_const).div
              (continuousAt_const.mul continuous_fst.continuousAt)
              (mul_ne_zero two_ne_zero ht.ne')).add continuousAt_const
          exact (((hc_xx1.continuousWithinAt.mul (hcont_A₀ p hp)).add
            ((hcont_γ p hp).mul hc_xx2.continuousWithinAt)).add
            ((hc_t1.continuousWithinAt.mul (hcont_A₀ p hp)).add
              (((hcont_γ p hp).div continuous_fst.continuousWithinAt ht.ne').mul
                hc_t2.continuousWithinAt)))
        · rw [timeInterval_top] at ht; have ht' : 0 < t := ht
          dsimp only [A₂, A₀, γ]; positivity
      · exact ⟨continuousOn_const, fun _ _ _ _ ↦ le_rfl⟩
      · exact ⟨continuousOn_const, fun _ _ _ _ ↦ zero_le_one⟩
      · exact ⟨continuousOn_const, fun _ _ _ _ ↦ zero_le_one⟩
    · -- Four norm bounds on `Ω`
      intro t ht x hx z hz
      rw [timeInterval_top] at ht
      have ht' : 0 < t := ht
      have hz_re : z.re ≠ 0 := hΩ hz
      have hxz_ne : x * z.re ≠ 0 := mul_ne_zero hx hz_re
      rcases lt_or_gt_of_ne hxz_ne with hneg | hpos
      · -- Inactive branch (`x * z.re < 0`): kernel and all derivatives vanish
        have hopen_x : IsOpen {s : ℝ | s * z.re < 0} :=
          isOpen_lt (continuous_id.mul continuous_const) continuous_const
        have hzero_val : reducedGreensKernel (fun s ↦ 1 / (4 * s))
            (centrifugalCylExt c Z) t x z = 0 := by
          simp [reducedGreensKernel_def, centrifugalCylExt, not_lt.mpr hneg.le]
        have hzero_x : deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) t s z) x = 0 := by
          have hev : (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
              (centrifugalCylExt c Z) t s z) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hopen_x.mem_nhds hneg] with s hs
            simp [reducedGreensKernel_def, centrifugalCylExt, not_lt.mpr hs.le]
          exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev).deriv
        have hzero_xx : deriv (deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) t s z)) x = 0 := by
          have hev : deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
              (centrifugalCylExt c Z) t s z) =ᶠ[𝓝 x] 0 := by
            filter_upwards [hopen_x.mem_nhds hneg] with s hs
            have hev0 : (fun v ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
                (centrifugalCylExt c Z) t v z) =ᶠ[𝓝 s] 0 := by
              filter_upwards [hopen_x.mem_nhds hs] with v hv
              simp [reducedGreensKernel_def, centrifugalCylExt, not_lt.mpr hv.le]
            exact ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev0).deriv
          exact ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev).deriv
        have hzero_t : deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) s x z) t = 0 := by
          have heq : (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
              (centrifugalCylExt c Z) s x z) = fun _ ↦ 0 := by
            ext s; simp [reducedGreensKernel_def, centrifugalCylExt, not_lt.mpr hneg.le]
          rw [heq]; simp
        rw [hzero_val, hzero_x, hzero_xx, hzero_t]
        simp only [norm_zero]
        refine ⟨by dsimp [A₀, B₀, γ]; positivity, by dsimp [A₁, B₁, A₀, γ]; positivity,
          by dsimp [A₂, B₂, A₀, γ]; positivity, by dsimp [A₂, B₂, A₀, γ]; positivity⟩
      · -- Active branch (`0 < x * z.re`)
        set w : ℂ := ((x : ℂ) * z) / (2 * (t : ℂ))
        have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hpos
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hx_pos : 0 < |x| := abs_pos.mpr hx
        have hw_norm : ‖w‖ = |x| * ‖z‖ / (2 * t) := by
          dsimp only [w]
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_of_nonneg ht'.le]
        have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; positivity
        have hγ_norm : ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹‖ = γ t := by
          dsimp only [γ]
          rw [norm_mul, norm_div, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg 2),
            Complex.norm_of_nonneg (Real.sqrt_nonneg t), div_eq_mul_inv]
          ring
        have hγ_pos : 0 < γ t := by dsimp only [γ]; positivity
        have hF_le : ‖reducedCylProfile Z w‖ ≤ K₀ := by
          calc ‖reducedCylProfile Z w‖
              = ‖w ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * w) * Z w‖ := by
                dsimp only [reducedCylProfile, liouvilleProfile]; congr 1; ring
            _ ≤ K₀ := hbd_F t ht x z hz hpos
        have hG0 : ‖reducedActive c Z t x z‖ ≤ A₀ t x := by
          dsimp only [reducedActive, A₀]
          rw [norm_mul, hγ_norm]
          exact mul_le_mul_of_nonneg_left hF_le hγ_pos.le
        have hdZ_prod : ‖Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w‖ ≤
            K₁ + K₂ / ‖w‖ := by
          have hdZ := hbd_dZ t ht x z hz hpos
          have hrpow : ‖w‖ ^ (3 / 2 : ℝ) = Real.sqrt ‖w‖ * ‖w‖ := by
            rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_one_add' hw_pos.le (by norm_num)]
            norm_num
          have hsqrt_pos : 0 < Real.sqrt ‖w‖ := Real.sqrt_pos.mpr hw_pos
          calc
            ‖Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w‖
              = Real.sqrt ‖w‖ * ‖Complex.exp (Complex.I * w) * deriv Z w‖ := by
                rw [show Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w =
                  w ^ (1 / 2 : ℂ) * (Complex.exp (Complex.I * w) * deriv Z w) by ring,
                  norm_mul, centrifugal_norm_cpow_half]
            _ ≤ Real.sqrt ‖w‖ * (K₁ / Real.sqrt ‖w‖ + K₂ / ‖w‖ ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hdZ hsqrt_pos.le
            _ = K₁ + K₂ / ‖w‖ := by
                rw [hrpow]
                field_simp [hsqrt_pos.ne', hw_pos.ne']
        have hexp_1 : 1 ≤ Real.exp ‖z‖ := Real.one_le_exp (norm_nonneg z)
        have hexp_z : ‖z‖ ≤ Real.exp ‖z‖ := norm_le_exp_norm z
        have hexp_z2 : ‖z‖ ^ 2 ≤ 2 * Real.exp ‖z‖ := sq_norm_le_two_mul_exp_norm z
        have hopen_x : IsOpen {s : ℝ | 0 < s * z.re} :=
          isOpen_lt continuous_const (continuous_id.mul continuous_const)
        have hev_x : (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) t s z) =ᶠ[𝓝 x] fun s ↦ reducedActive c Z t s z := by
          filter_upwards [hopen_x.mem_nhds hpos] with s hs
          exact reducedGreensKernel_eq_reducedActive ht hs
        have hdx_eq : deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) t s z) x =
            deriv (fun s ↦ reducedActive c Z t s z) x :=
          hev_x.deriv_eq
        have hdxx_eq : deriv (deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) t s z)) x =
            deriv (deriv (fun s ↦ reducedActive c Z t s z)) x := by
          have hev_dx : deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
              (centrifugalCylExt c Z) t s z) =ᶠ[𝓝 x]
              deriv (fun s ↦ reducedActive c Z t s z) := by
            filter_upwards [hopen_x.mem_nhds hpos] with s hs
            have hev_s : (fun v ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
                (centrifugalCylExt c Z) t v z) =ᶠ[𝓝 s] fun v ↦ reducedActive c Z t v z := by
              filter_upwards [hopen_x.mem_nhds hs] with v hv
              exact reducedGreensKernel_eq_reducedActive ht hv
            exact hev_s.deriv_eq
          exact hev_dx.deriv_eq
        have hdt_eq : deriv (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
            (centrifugalCylExt c Z) s x z) t =
            deriv (fun s ↦ reducedActive c Z s x z) t := by
          have hev_t : (fun s ↦ reducedGreensKernel (fun u ↦ 1 / (4 * u))
              (centrifugalCylExt c Z) s x z) =ᶠ[𝓝 t] fun s ↦ reducedActive c Z s x z := by
            filter_upwards [Ioi_mem_nhds ht] with s hs
            exact reducedGreensKernel_eq_reducedActive hs hpos
          exact hev_t.deriv_eq
        have hnu_sub : ν ^ 2 - 1 / 4 = (lam : ℂ) := by rw [hν]; push_cast; ring
        have hA₀_nn : 0 ≤ A₀ t x := by dsimp only [A₀, γ]; positivity
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- Bound 0: `‖G̃‖`
          rw [reducedGreensKernel_eq_reducedActive ht hpos]
          dsimp only [B₀]
          rw [zero_mul, Real.exp_zero, mul_one]
          exact hG0
        · -- Bound 1: `‖∂_x G̃‖`
          rw [hdx_eq, (hasDerivAt_reducedActive_x hZ_anal ht hpos).deriv]
          dsimp only [B₁]
          rw [Real.rpow_one, one_mul]
          have hcoef1 : ‖1 / (2 * (x : ℂ)) + Complex.I * z / (2 * (t : ℂ))‖ ≤
              1 / (2 * |x|) + ‖z‖ / (2 * t) := by
            calc
              ‖1 / (2 * (x : ℂ)) + Complex.I * z / (2 * (t : ℂ))‖
                ≤ ‖1 / (2 * (x : ℂ))‖ + ‖Complex.I * z / (2 * (t : ℂ))‖ := norm_add_le _ _
              _ = 1 / (2 * |x|) + ‖z‖ / (2 * t) := by
                simp [abs_of_pos ht']
          have hterm2 : ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))) *
              (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)‖ ≤
              γ t * (K₁ / (2 * t) * ‖z‖ + K₂ / |x|) := by
            rw [norm_mul, norm_mul, hγ_norm, norm_div, norm_mul, Complex.norm_ofNat,
              Complex.norm_of_nonneg ht'.le]
            calc
              γ t * (‖z‖ / (2 * t)) * ‖Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w‖
                ≤ γ t * (‖z‖ / (2 * t)) * (K₁ + K₂ / ‖w‖) :=
                  mul_le_mul_of_nonneg_left hdZ_prod (by positivity)
              _ = γ t * (K₁ / (2 * t) * ‖z‖ + K₂ / |x|) := by
                  rw [hw_norm]
                  field_simp [ht'.ne', hx_pos.ne', hz_pos.ne']
          calc
            ‖(1 / (2 * (x : ℂ)) + Complex.I * z / (2 * (t : ℂ))) * reducedActive c Z t x z +
                ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))) *
                  (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)‖
              ≤ ‖1 / (2 * (x : ℂ)) + Complex.I * z / (2 * (t : ℂ))‖ *
                  ‖reducedActive c Z t x z‖ +
                ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (z / (2 * (t : ℂ))) *
                  (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)‖ := by
                refine (norm_add_le _ _).trans ?_; rw [norm_mul]
            _ ≤ (1 / (2 * |x|) + ‖z‖ / (2 * t)) * A₀ t x +
                  γ t * (K₁ / (2 * t) * ‖z‖ + K₂ / |x|) :=
                add_le_add (mul_le_mul hcoef1 hG0 (norm_nonneg _) (by positivity)) hterm2
            _ = (1 / (2 * |x|) * A₀ t x + γ t * (K₂ / |x|)) * 1 +
                  (1 / (2 * t) * A₀ t x + γ t * (K₁ / (2 * t))) * ‖z‖ := by ring
            _ ≤ (1 / (2 * |x|) * A₀ t x + γ t * (K₂ / |x|)) * Real.exp ‖z‖ +
                  (1 / (2 * t) * A₀ t x + γ t * (K₁ / (2 * t))) * Real.exp ‖z‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hexp_1 (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_z (by positivity))
            _ = A₁ t x * Real.exp ‖z‖ := by dsimp only [A₁]; ring
        · -- Bound 2a: `‖∂_x^2 G̃‖`
          rw [hdxx_eq, (hasDerivAt_reducedActive_xx hZ_anal hZ_ode ht hpos).deriv, hnu_sub]
          dsimp only [B₂]
          rw [Real.rpow_one, one_mul]
          have hcoef2 : ‖(lam : ℂ) / (x : ℂ) ^ 2 - z ^ 2 / (2 * (t : ℂ) ^ 2) +
              Complex.I * z / (2 * (t : ℂ) * (x : ℂ))‖ ≤
              |lam| / x ^ 2 + ‖z‖ ^ 2 / (2 * t ^ 2) + ‖z‖ / (2 * t * |x|) := by
            calc
              ‖(lam : ℂ) / (x : ℂ) ^ 2 - z ^ 2 / (2 * (t : ℂ) ^ 2) +
                  Complex.I * z / (2 * (t : ℂ) * (x : ℂ))‖
                ≤ ‖(lam : ℂ) / (x : ℂ) ^ 2 - z ^ 2 / (2 * (t : ℂ) ^ 2)‖ +
                    ‖Complex.I * z / (2 * (t : ℂ) * (x : ℂ))‖ := norm_add_le _ _
              _ ≤ ‖(lam : ℂ) / (x : ℂ) ^ 2‖ + ‖z ^ 2 / (2 * (t : ℂ) ^ 2)‖ +
                    ‖Complex.I * z / (2 * (t : ℂ) * (x : ℂ))‖ := by
                gcongr; exact norm_sub_le _ _
              _ = |lam| / x ^ 2 + ‖z‖ ^ 2 / (2 * t ^ 2) + ‖z‖ / (2 * t * |x|) := by
                simp [norm_pow, sq_abs, abs_of_pos ht']
          have hterm2 : ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ *
              (Complex.I * z ^ 2 / (2 * (t : ℂ) ^ 2)) *
              (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)‖ ≤
              γ t * (K₁ / (2 * t ^ 2) * ‖z‖ ^ 2 + K₂ / (t * |x|) * ‖z‖) := by
            rw [norm_mul, norm_mul, hγ_norm]
            have hfac : ‖Complex.I * z ^ 2 / (2 * (t : ℂ) ^ 2)‖ = ‖z‖ ^ 2 / (2 * t ^ 2) := by
              simp [norm_pow]
            rw [hfac]
            calc
              γ t * (‖z‖ ^ 2 / (2 * t ^ 2)) *
                  ‖Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w‖
                ≤ γ t * (‖z‖ ^ 2 / (2 * t ^ 2)) * (K₁ + K₂ / ‖w‖) :=
                  mul_le_mul_of_nonneg_left hdZ_prod (by positivity)
              _ = γ t * (K₁ / (2 * t ^ 2) * ‖z‖ ^ 2 + K₂ / (t * |x|) * ‖z‖) := by
                  rw [hw_norm]
                  field_simp [ht'.ne', hx_pos.ne', hz_pos.ne']
          have hA2t_nn : 0 ≤ (1 / t + |x| / (2 * t ^ 2)) * A₀ t x +
              (γ t / t) * (|x| * K₁ / (2 * t) + K₂) := by positivity
          calc
            ‖((lam : ℂ) / (x : ℂ) ^ 2 - z ^ 2 / (2 * (t : ℂ) ^ 2) +
                  Complex.I * z / (2 * (t : ℂ) * (x : ℂ))) * reducedActive c Z t x z +
                ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ *
                  (Complex.I * z ^ 2 / (2 * (t : ℂ) ^ 2)) *
                  (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w)‖
              ≤ (|lam| / x ^ 2 + ‖z‖ ^ 2 / (2 * t ^ 2) + ‖z‖ / (2 * t * |x|)) * A₀ t x +
                  γ t * (K₁ / (2 * t ^ 2) * ‖z‖ ^ 2 + K₂ / (t * |x|) * ‖z‖) := by
                refine (norm_add_le _ _).trans (add_le_add ?_ hterm2)
                rw [norm_mul]
                exact mul_le_mul hcoef2 hG0 (norm_nonneg _) (by positivity)
            _ = (|lam| / x ^ 2 * A₀ t x) * 1 +
                  (1 / (2 * t * |x|) * A₀ t x + γ t * (K₂ / (t * |x|))) * ‖z‖ +
                  (1 / (2 * t ^ 2) * A₀ t x + γ t * (K₁ / (2 * t ^ 2))) * ‖z‖ ^ 2 := by ring
            _ ≤ (|lam| / x ^ 2 * A₀ t x) * Real.exp ‖z‖ +
                  (1 / (2 * t * |x|) * A₀ t x + γ t * (K₂ / (t * |x|))) * Real.exp ‖z‖ +
                  (1 / (2 * t ^ 2) * A₀ t x + γ t * (K₁ / (2 * t ^ 2))) * (2 * Real.exp ‖z‖) :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left hexp_1 (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_z (by positivity)))
                  (mul_le_mul_of_nonneg_left hexp_z2 (by positivity))
            _ = ((|lam| / x ^ 2 + 1 / (2 * t * |x|) + 1 / t ^ 2) * A₀ t x +
                  γ t * (K₁ / t ^ 2 + K₂ / (t * |x|))) * Real.exp ‖z‖ := by ring
            _ ≤ A₂ t x * Real.exp ‖z‖ := by
                gcongr; dsimp only [A₂]; exact le_add_of_nonneg_right hA2t_nn
        · -- Bound 2b: `‖∂_t G̃‖`
          rw [hdt_eq, (hasDerivAt_reducedActive_t hZ_anal ht hpos).deriv]
          dsimp only [B₂]
          rw [Real.rpow_one, one_mul]
          have hcoef_t : ‖-(1 / (t : ℂ)) - Complex.I * (x : ℂ) * z / (2 * (t : ℂ) ^ 2)‖ ≤
              1 / t + |x| * ‖z‖ / (2 * t ^ 2) := by
            calc
              ‖-(1 / (t : ℂ)) - Complex.I * (x : ℂ) * z / (2 * (t : ℂ) ^ 2)‖
                ≤ ‖-(1 / (t : ℂ))‖ + ‖Complex.I * (x : ℂ) * z / (2 * (t : ℂ) ^ 2)‖ :=
                  norm_sub_le _ _
              _ = 1 / t + |x| * ‖z‖ / (2 * t ^ 2) := by
                  simp [norm_pow, abs_of_pos ht']
          have hterm2_t : ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (1 / (t : ℂ)) *
              (w * (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w))‖ ≤
              (γ t / t) * (|x| * K₁ / (2 * t) * ‖z‖ + K₂) := by
            calc
              ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (1 / (t : ℂ)) *
                  (w * (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w))‖
                = ‖((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹‖ * ‖1 / (t : ℂ)‖ *
                    (‖w‖ * ‖Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w‖) := by
                  rw [norm_mul, norm_mul, norm_mul, norm_mul]
              _ = γ t * (1 / t) *
                    (‖w‖ * ‖Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w‖) := by
                  rw [hγ_norm, norm_div, norm_one, Complex.norm_of_nonneg ht'.le]
              _ ≤ γ t * (1 / t) * (‖w‖ * (K₁ + K₂ / ‖w‖)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdZ_prod hw_pos.le)
                    (by positivity)
              _ = (γ t / t) * (|x| * K₁ / (2 * t) * ‖z‖ + K₂) := by
                  have h1 : ‖w‖ * (K₁ + K₂ / ‖w‖) = ‖w‖ * K₁ + K₂ := by
                    field_simp [hw_pos.ne']
                  rw [h1, hw_norm]; ring
          have hA2xx_nn : 0 ≤ (|lam| / x ^ 2 + 1 / (2 * t * |x|) + 1 / t ^ 2) * A₀ t x +
              γ t * (K₁ / t ^ 2 + K₂ / (t * |x|)) := by positivity
          calc
            ‖(-(1 / (t : ℂ)) - Complex.I * (x : ℂ) * z / (2 * (t : ℂ) ^ 2)) *
                  reducedActive c Z t x z -
                ((Real.sqrt 2 : ℂ) / c) * (Real.sqrt t : ℂ)⁻¹ * (1 / (t : ℂ)) *
                  (w * (Complex.exp (Complex.I * w) * w ^ (1 / 2 : ℂ) * deriv Z w))‖
              ≤ (1 / t + |x| * ‖z‖ / (2 * t ^ 2)) * A₀ t x +
                  (γ t / t) * (|x| * K₁ / (2 * t) * ‖z‖ + K₂) := by
                refine (norm_sub_le _ _).trans (add_le_add ?_ hterm2_t)
                rw [norm_mul]
                exact mul_le_mul hcoef_t hG0 (norm_nonneg _) (by positivity)
            _ = (1 / t * A₀ t x + (γ t / t) * K₂) * 1 +
                  (|x| / (2 * t ^ 2) * A₀ t x + (γ t / t) * (|x| * K₁ / (2 * t))) * ‖z‖ := by ring
            _ ≤ (1 / t * A₀ t x + (γ t / t) * K₂) * Real.exp ‖z‖ +
                  (|x| / (2 * t ^ 2) * A₀ t x + (γ t / t) * (|x| * K₁ / (2 * t))) *
                    Real.exp ‖z‖ :=
                add_le_add (mul_le_mul_of_nonneg_left hexp_1 (by positivity))
                  (mul_le_mul_of_nonneg_left hexp_z (by positivity))
            _ = ((1 / t + |x| / (2 * t ^ 2)) * A₀ t x +
                  (γ t / t) * (|x| * K₁ / (2 * t) + K₂)) * Real.exp ‖z‖ := by ring
            _ ≤ A₂ t x * Real.exp ‖z‖ := by
                gcongr; dsimp only [A₂]; exact le_add_of_nonneg_left hA2xx_nn
    · -- `t → 0⁺` boundedness of `A₀ / √a` and `B₀`
      intro x _
      refine ⟨⟨2 * (Real.sqrt 2 / ‖c‖) * K₀, ?_⟩, ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have hsqrt_a : Real.sqrt (1 / (4 * t)) = 1 / (2 * Real.sqrt t) := by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
      dsimp only [A₀, γ]
      rw [hsqrt_a]
      apply le_of_eq
      field_simp [hc_pos.ne', hst.ne']
    · -- Boundary coefficient boundedness near `x = 0` (`M = 1, N = 0`)
      intro t _
      rw [hasBoundaryCoeffBounds_def]
      right; left
      have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := by
        intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00
      exact ⟨h10, rfl, ⟨γ t * K₀, Eventually.of_forall fun _ ↦ le_rfl⟩,
        ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩⟩

end Papers.arxiv_2203_10055
