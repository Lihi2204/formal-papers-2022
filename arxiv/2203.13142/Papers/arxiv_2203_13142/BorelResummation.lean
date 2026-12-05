module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carlet, Francisco Hernández Iglesias,
   "Infinite-dimensional Dubrovin-Frobenius manifolds and the Stokes phenomenon",
   arXiv:2203.13142 (v1), https://arxiv.org/abs/2203.13142. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13142.BorelLaplace
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Scalar Borel–Laplace Resummation and Bessel Evaluation

This module formalizes the branch conventions and directional/universal-cover Borel–Laplace
resummations from Section 7.4 (`Stokes2DToda-20220324f.tex`, lines 1421–1500) and the Laplace
transform evaluation of `symmGaussSlit` from Appendix B.2 (Eq. (B.16)) of Carlet–Hernández Iglesias
(`arXiv:2203.13142v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2203_13142.thetaSt`, `Papers.arxiv_2203_13142.theta0`,
  `Papers.arxiv_2203_13142.besselArgUniv`, `Papers.arxiv_2203_13142.sqrtExpDivP`,
  `Papers.arxiv_2203_13142.sqrtPDivExp`, `Papers.arxiv_2203_13142.borelSumPhiDir`,
  `Papers.arxiv_2203_13142.borelSumPhiUniv`: branch conventions, directional Borel–Laplace
  resummation `s_θ(φ_p^m)(ζ)` (Eq. (7.29)), and its closed-form universal-cover modified Bessel
  representation (Eq. (7.46)).
* `Papers.arxiv_2203_13142.integral_symmGaussSlit_mul_exp_neg_real`: Laplace transform of
  `symmGaussSlit` (Eq. (B.16) at `c = 1`, `a = 1/2 - m`).
-/

public noncomputable section

namespace Papers.arxiv_2203_13142

open Complex Filter Metric Set Topology MeasureTheory
open scoped Real

/-! ### 1. Branch Conventions and Borel Resummation Definitions -/

/-- Stokes ray angle `θ_St = Im u - θ_p` for `χ_p = 4 e^u / p` with `p = exp (i θ_p)`. -/
def thetaSt (u : ℂ) (θ_p : ℝ) : ℝ :=
  u.im - θ_p

/-- Unapplied definitional equation for `thetaSt`. -/
theorem thetaSt_def : thetaSt = fun (u : ℂ) (θ_p : ℝ) ↦ u.im - θ_p := by rfl

/-- Pointwise evaluation formula for `thetaSt`. -/
@[simp] theorem thetaSt_apply (u : ℂ) (θ_p : ℝ) : thetaSt u θ_p = u.im - θ_p := by rfl

/-- Central anti-Stokes direction `θ₀ = π + Im u - θ_p = π + θ_St`. -/
def theta0 (u : ℂ) (θ_p : ℝ) : ℝ :=
  Real.pi + u.im - θ_p

/-- Unapplied definitional equation for `theta0`. -/
theorem theta0_def : theta0 = fun (u : ℂ) (θ_p : ℝ) ↦ Real.pi + u.im - θ_p := by rfl

/-- Pointwise evaluation formula for `theta0`. -/
@[simp] theorem theta0_apply (u : ℂ) (θ_p : ℝ) : theta0 u θ_p = Real.pi + u.im - θ_p := by rfl

/-- Relation `theta0 u θ_p = Real.pi + thetaSt u θ_p`. -/
theorem theta0_eq_pi_add_thetaSt (u : ℂ) (θ_p : ℝ) :
    theta0 u θ_p = Real.pi + thetaSt u θ_p := by
  simp only [theta0_apply, thetaSt_apply]
  ring

/-- Universal-cover logarithm of the Bessel argument `-ζ (2 e^u / p)` for `ζ = exp η` and
`p = exp (i θ_p)`. -/
def besselArgUniv (u : ℂ) (θ_p : ℝ) (η : ℂ) : ℂ :=
  η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ)

/-- Unapplied definitional equation for `besselArgUniv`. -/
theorem besselArgUniv_def :
    besselArgUniv = fun (u : ℂ) (θ_p : ℝ) (η : ℂ) ↦
      η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) := by
  rfl

/-- Pointwise evaluation formula for `besselArgUniv`. -/
@[simp] theorem besselArgUniv_apply (u : ℂ) (θ_p : ℝ) (η : ℂ) :
    besselArgUniv u θ_p η =
      η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I + (Real.log 2 : ℂ) := by
  rfl

/-- Exponential of `besselArgUniv u θ_p η` equals `-exp η * (2 * exp u / exp (θ_p * I))`. -/
theorem exp_besselArgUniv (u : ℂ) (θ_p : ℝ) (η : ℂ) :
    Complex.exp (besselArgUniv u θ_p η) =
      -Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I)) := by
  rw [besselArgUniv_apply, show η + (Real.pi : ℂ) * Complex.I + u - (θ_p : ℂ) * Complex.I +
      (Real.log 2 : ℂ) = η + (Real.pi : ℂ) * Complex.I + u + (-((θ_p : ℂ) * Complex.I)) +
      (Real.log 2 : ℂ) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log two_pos]
  push_cast
  ring

/-- Imaginary part of `besselArgUniv u θ_p η` equals `η.im + theta0 u θ_p`. -/
theorem im_besselArgUniv (u : ℂ) (θ_p : ℝ) (η : ℂ) :
    (besselArgUniv u θ_p η).im = η.im + theta0 u θ_p := by
  simp only [besselArgUniv_apply, theta0_apply, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero]
  ring

/-- Chosen square-root branch `√(e^u / p) = -exp ((u - i θ_p) / 2)`. -/
def sqrtExpDivP (u : ℂ) (θ_p : ℝ) : ℂ :=
  -Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2)

/-- Unapplied definitional equation for `sqrtExpDivP`. -/
theorem sqrtExpDivP_def :
    sqrtExpDivP = fun (u : ℂ) (θ_p : ℝ) ↦ -Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2) := by
  rfl

/-- Pointwise evaluation formula for `sqrtExpDivP`. -/
@[simp] theorem sqrtExpDivP_apply (u : ℂ) (θ_p : ℝ) :
    sqrtExpDivP u θ_p = -Complex.exp ((u - (θ_p : ℂ) * Complex.I) / 2) := by
  rfl

/-- Chosen square-root branch `√(p / e^u) = -exp ((i θ_p - u) / 2)`. -/
def sqrtPDivExp (u : ℂ) (θ_p : ℝ) : ℂ :=
  -Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2)

/-- Unapplied definitional equation for `sqrtPDivExp`. -/
theorem sqrtPDivExp_def :
    sqrtPDivExp = fun (u : ℂ) (θ_p : ℝ) ↦ -Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2) := by
  rfl

/-- Pointwise evaluation formula for `sqrtPDivExp`. -/
@[simp] theorem sqrtPDivExp_apply (u : ℂ) (θ_p : ℝ) :
    sqrtPDivExp u θ_p = -Complex.exp (((θ_p : ℂ) * Complex.I - u) / 2) := by
  rfl

/-- Product relation `sqrtExpDivP u θ_p * sqrtPDivExp u θ_p = 1`. -/
theorem sqrtExpDivP_mul_sqrtPDivExp (u : ℂ) (θ_p : ℝ) :
    sqrtExpDivP u θ_p * sqrtPDivExp u θ_p = 1 := by
  simp only [sqrtExpDivP_apply, sqrtPDivExp_apply, neg_mul_neg, ← Complex.exp_add]
  rw [show (u - (θ_p : ℂ) * Complex.I) / 2 + ((θ_p : ℂ) * Complex.I - u) / 2 = 0 by ring,
    Complex.exp_zero]

/-- Product relation `sqrtPDivExp u θ_p * sqrtExpDivP u θ_p = 1`. -/
theorem sqrtPDivExp_mul_sqrtExpDivP (u : ℂ) (θ_p : ℝ) :
    sqrtPDivExp u θ_p * sqrtExpDivP u θ_p = 1 := by
  rw [mul_comm, sqrtExpDivP_mul_sqrtPDivExp]

/-- Square relation `(sqrtExpDivP u θ_p) ^ 2 = exp u / exp (θ_p * I)`. -/
theorem sqrtExpDivP_sq (u : ℂ) (θ_p : ℝ) :
    sqrtExpDivP u θ_p ^ 2 = Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I) := by
  rw [sqrtExpDivP_apply, sq, neg_mul_neg, ← Complex.exp_add,
    show (u - (θ_p : ℂ) * Complex.I) / 2 + (u - (θ_p : ℂ) * Complex.I) / 2 =
      u - (θ_p : ℂ) * Complex.I by ring,
    Complex.exp_sub]

/-- Square relation `(sqrtPDivExp u θ_p) ^ 2 = exp (θ_p * I) / exp u`. -/
theorem sqrtPDivExp_sq (u : ℂ) (θ_p : ℝ) :
    sqrtPDivExp u θ_p ^ 2 = Complex.exp ((θ_p : ℂ) * Complex.I) / Complex.exp u := by
  rw [sqrtPDivExp_apply, sq, neg_mul_neg, ← Complex.exp_add,
    show ((θ_p : ℂ) * Complex.I - u) / 2 + ((θ_p : ℂ) * Complex.I - u) / 2 =
      (θ_p : ℂ) * Complex.I - u by ring,
    Complex.exp_sub]

/-- Directional Borel–Laplace resummation `s_θ(φ_p^m)(ζ)` in direction `θ` (Eq. (7.29)). -/
def borelSumPhiDir (u p : ℂ) (m : ℤ) (θ : ℝ) (ζ : ℂ) : ℂ :=
  Asymptotics.directionalBorelSum (borelPhi u p m) θ ζ⁻¹

/-- Unapplied definitional equation for `borelSumPhiDir`. -/
theorem borelSumPhiDir_def :
    borelSumPhiDir = fun (u p : ℂ) (m : ℤ) (θ : ℝ) (ζ : ℂ) ↦
      Asymptotics.directionalBorelSum (borelPhi u p m) θ ζ⁻¹ := by
  rfl

/-- Pointwise evaluation formula for `borelSumPhiDir`. -/
@[simp] theorem borelSumPhiDir_apply (u p : ℂ) (m : ℤ) (θ : ℝ) (ζ : ℂ) :
    borelSumPhiDir u p m θ ζ = Asymptotics.directionalBorelSum (borelPhi u p m) θ ζ⁻¹ := by
  rfl

/-- Explicit Laplace-integral expression for `borelSumPhiDir` matching Eq. (7.29). -/
theorem borelSumPhiDir_eq_integral (u p : ℂ) (m : ℤ) (θ : ℝ) {ζ : ℂ} (_hζ : ζ ≠ 0) :
    borelSumPhiDir u p m θ ζ =
      ζ * Complex.exp ((θ : ℂ) * Complex.I) *
        ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * ζ) *
            borelPhi u p m ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [borelSumPhiDir_apply, Asymptotics.directionalBorelSum_apply]
  simp only [smul_eq_mul]
  rw [div_inv_eq_mul, mul_comm (Complex.exp ((θ : ℂ) * Complex.I)) ζ]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [div_inv_eq_mul, neg_mul, neg_mul]

/-- Universal-cover Bessel representation `s(φ_p^m)(e^η)` (Eq. (7.46)). -/
def borelSumPhiUniv (u : ℂ) (θ_p : ℝ) (m : ℤ) (η : ℂ) : ℂ :=
  (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
    Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
    Complex.exp (η / 2) * Complex.besselKUniv m (besselArgUniv u θ_p η)

/-- Unapplied definitional equation for `borelSumPhiUniv`. -/
theorem borelSumPhiUniv_def :
    borelSumPhiUniv = fun (u : ℂ) (θ_p : ℝ) (m : ℤ) (η : ℂ) ↦
      (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        Complex.exp (η / 2) * Complex.besselKUniv m (besselArgUniv u θ_p η) := by
  rfl

/-- Pointwise evaluation formula for `borelSumPhiUniv`. -/
@[simp] theorem borelSumPhiUniv_apply (u : ℂ) (θ_p : ℝ) (m : ℤ) (η : ℂ) :
    borelSumPhiUniv u θ_p m η =
      (2 / (Complex.I * (Real.pi : ℂ))) * sqrtExpDivP u θ_p *
        Complex.exp (-Complex.exp η * (2 * Complex.exp u / Complex.exp ((θ_p : ℂ) * Complex.I))) *
        Complex.exp (η / 2) * Complex.besselKUniv m (besselArgUniv u θ_p η) := by
  rfl

/-! ### 2. Uniform Bounds and Laplace Transform of `symmGaussSlit` (Appendix B.2, Eq. (B.16)) -/

private lemma integrableOn_betaHalfWeight :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
  (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by norm_num, by norm_num⟩ :
    IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1))
      (Ioo 0 1) volume).congr_fun (fun _ _ ↦ by norm_num) measurableSet_Ioo

private lemma norm_cpow_ofReal_of_ne_zero {u : ℂ} (hu : u ≠ 0) (r : ℝ) :
    ‖u ^ (r : ℂ)‖ = ‖u‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hu, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hu)]

/-- Stability of slit-plane avoidance `1 - u ∈ slitPlane` on a closed ball around `w`. -/
theorem mem_slitPlane_of_ball_slit {w : ℂ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - (s : ℂ) * w‖) :
    ∀ u ∈ closedBall w (δ / 2),
      1 - u ∈ Complex.slitPlane ∧ ∀ s ∈ Icc (0 : ℝ) 1, δ / 2 ≤ ‖1 - (s : ℂ) * u‖ := by
  intro u hu
  rw [mem_closedBall, dist_eq_norm] at hu
  have hdist : ∀ s ∈ Icc (0 : ℝ) 1, δ / 2 ≤ ‖1 - (s : ℂ) * u‖ := fun s hs ↦ by
    have htri := norm_add_le (1 - (s : ℂ) * u) ((s : ℂ) * (u - w))
    rw [show (1 - (s : ℂ) * u) + (s : ℂ) * (u - w) = 1 - (s : ℂ) * w by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] at htri
    have hsm : s * ‖u - w‖ ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left hu hs.1).trans (by nlinarith [hs.2, hδ0])
    linarith [hδ s hs, htri, hsm]
  refine ⟨?_, hdist⟩
  by_contra hnot
  rw [Complex.mem_slitPlane_iff] at hnot; push Not at hnot
  have hure : 1 ≤ u.re := by simp only [Complex.sub_re, Complex.one_re] at hnot; linarith
  have huim : u.im = 0 := by simp only [Complex.sub_im, Complex.one_im] at hnot; linarith
  have h0 : 1 - (u.re : ℂ)⁻¹ * u = 0 := by
    apply Complex.ext <;> simp [huim, inv_mul_cancel₀ (by linarith : u.re ≠ 0)]
  have hle := hdist u.re⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hure⟩
  simp only [Complex.ofReal_inv] at hle
  rw [h0, norm_zero] at hle; linarith

private lemma norm_symmGaussZero_le_of_slit_dist {u : ℂ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - (s : ℂ) * u‖) :
    ‖Hypergeometric.symmGaussZero u‖ ≤ (1 / Real.pi) * δ ^ (-1 / 2 : ℝ) *
      ∫ t in Ioo (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ) := by
  rw [Hypergeometric.symmGaussZero_apply, norm_mul, one_div, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← one_div, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_of_norm_le
    (integrableOn_betaHalfWeight.const_mul (δ ^ (-1 / 2 : ℝ))) ?_).trans_eq
    (integral_const_mul _ _)) (by positivity)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hnorm := hδ t ⟨ht.1.le, ht.2.le⟩
  have hu_ne : 1 - (t : ℂ) * u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [norm_mul, norm_mul, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num,
    norm_cpow_ofReal_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.1.ne'),
    norm_cpow_ofReal_of_ne_zero (Complex.ofReal_ne_zero.mpr h1t.ne'),
    norm_cpow_ofReal_of_ne_zero hu_ne, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_pos h1t]
  have hpow := Real.rpow_le_rpow_of_nonpos hδ0 hnorm (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  nlinarith [mul_nonneg (Real.rpow_nonneg ht.1.le (-1 / 2)) (Real.rpow_nonneg h1t.le (-1 / 2))]

private lemma norm_deriv_le_of_closedBall {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / R := by
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h1 : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), (1 / (z - c) ^ 2) • f z =
    deriv f c := by
    rw [hf.deriv_eq_smul_circleIntegral hR, smul_smul, inv_mul_cancel₀ hpi, one_smul]
  rw [← h1]
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le
    (C := M / R ^ 2) fun z hz ↦ ?_).trans_eq (by field_simp [hR.ne'])
  rw [mem_sphere_iff_norm] at hz
  rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, hz, div_eq_mul_inv, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hb z (mem_sphere_iff_norm.mpr hz)) (by positivity)

private lemma exists_norm_symmGaussNat_le_of_slit_dist {δ : ℝ} (hδ0 : 0 < δ) :
    ∀ M : ℕ, ∃ C > 0, ∀ w : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - (s : ℂ) * w‖) →
      ‖Hypergeometric.symmGaussNat M w‖ ≤ C * (1 + ‖w‖) ^ (M + 1) := by
  let I₀ : ℝ := ∫ t in Ioo (0 : ℝ) 1, t ^ (-1 / 2 : ℝ) * (1 - t) ^ (-1 / 2 : ℝ)
  let M₀ : ℝ := (1 / Real.pi) * (δ / 2) ^ (-1 / 2 : ℝ) * I₀ + 1
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ (δ / 2) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (half_pos hδ0).le _; positivity
  let M₁ : ℝ := M₀ / (δ / 2)
  have hM₁_pos : 0 < M₁ := div_pos hM₀_pos (half_pos hδ0)
  have h0_bd : ∀ w : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - (s : ℂ) * w‖) →
      ‖Hypergeometric.symmGaussZero w‖ ≤ M₀ ∧ ‖deriv Hypergeometric.symmGaussZero w‖ ≤ M₁ := by
    intro w hw
    have hball := mem_slitPlane_of_ball_slit hδ0 hw
    have hw_bd : ∀ u ∈ closedBall w (δ / 2), ‖Hypergeometric.symmGaussZero u‖ ≤ M₀ := fun u hu ↦ by
      have h1 := norm_symmGaussZero_le_of_slit_dist (half_pos hδ0) (hball u hu).2
      change _ ≤ (1 / Real.pi) * (δ / 2) ^ (-1 / 2 : ℝ) * I₀ at h1; dsimp only [M₀]; linarith
    have hdiff : DifferentiableOn ℂ Hypergeometric.symmGaussZero (closedBall w (δ / 2)) := by
      rw [show Hypergeometric.symmGaussZero = Hypergeometric.symmGaussSlit 0 from
        funext fun z ↦ (Hypergeometric.symmGaussSlit_zero_left z).symm]
      exact (Hypergeometric.differentiableOn_symmGaussSlit 0).mono fun u hu ↦ (hball u hu).1
    exact ⟨hw_bd w (mem_closedBall_self (half_pos hδ0).le),
      norm_deriv_le_of_closedBall (half_pos hδ0) hdiff fun u hu ↦
        hw_bd u (sphere_subset_closedBall hu)⟩
  have h12_bd : ∀ w : ℂ, ‖1 - 2 * w‖ ≤ 2 * (1 + ‖w‖) := fun w ↦ by
    have h := norm_sub_le (1 : ℂ) (2 * w)
    rw [norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at h; linarith [norm_nonneg w]
  let Q (M : ℕ) : Prop := ∃ C > 0, ∀ w : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - (s : ℂ) * w‖) →
    ‖Hypergeometric.symmGaussNat M w‖ ≤ C * (1 + ‖w‖) ^ (M + 1)
  have hind : ∀ M : ℕ, Q M ∧ Q (M + 1) := fun M ↦ by
    induction M with
    | zero =>
      refine ⟨⟨M₀, hM₀_pos, fun w hw ↦ ?_⟩, ⟨2 * M₀ + 4 * M₁, by positivity, fun w hw ↦ ?_⟩⟩
      · rw [Hypergeometric.symmGaussNat_zero, pow_one]
        exact (h0_bd w hw).1.trans (le_mul_of_one_le_right hM₀_pos.le (by linarith [norm_nonneg w]))
      · rw [Hypergeometric.symmGaussNat_one]
        obtain ⟨hb0, hb1⟩ := h0_bd w hw
        have h12 := h12_bd w; have h1w : ‖1 - w‖ ≤ 1 + ‖w‖ := by
          simpa [norm_one] using norm_sub_le (1 : ℂ) w
        have hw1 : ‖w‖ ≤ 1 + ‖w‖ := by linarith
        have hsq : 1 + ‖w‖ ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
        have hcalc : ‖1 - 2 * w‖ * ‖Hypergeometric.symmGaussZero w‖ +
              4 * ‖w‖ * ‖1 - w‖ * ‖deriv Hypergeometric.symmGaussZero w‖ ≤
            2 * M₀ * (1 + ‖w‖) + 4 * M₁ * (1 + ‖w‖) ^ 2 := by
          calc ‖1 - 2 * w‖ * ‖Hypergeometric.symmGaussZero w‖ +
                4 * ‖w‖ * ‖1 - w‖ * ‖deriv Hypergeometric.symmGaussZero w‖
              ≤ 2 * (1 + ‖w‖) * M₀ + 4 * (1 + ‖w‖) * (1 + ‖w‖) * M₁ := by gcongr
            _ = _ := by ring
        have h2M : 2 * M₀ * (1 + ‖w‖) ≤ 2 * M₀ * (1 + ‖w‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        rw [show (1 + 1 : ℕ) = 2 by rfl]; nlinarith
    | succ M ih =>
      obtain ⟨⟨CM, _, hCM⟩, ⟨CM1, hCM1_pos, hCM1⟩⟩ := ih
      refine ⟨⟨CM1, hCM1_pos, hCM1⟩,
        ⟨(4 * ((M : ℝ) + 1) * CM1 + ((M : ℝ) + 1 / 2) * CM) / ((M : ℝ) + 3 / 2),
          by positivity, fun w hw ↦ ?_⟩⟩
      have hnormR : ∀ x : ℝ, 0 < x → ‖(x : ℂ)‖ = x := fun x hx ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      rw [Hypergeometric.symmGaussNat_add_two, norm_div,
        show ((M : ℂ) + 3 / 2) = (((M : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
        hnormR _ (by positivity), div_le_iff₀ (by positivity)]
      have hw_pow : (1 + ‖w‖) ^ (M + 1) ≤ (1 + ‖w‖) ^ (M + 3) :=
        pow_le_pow_right₀ (by linarith [norm_nonneg w]) (by omega)
      have h12 := h12_bd w; have hM1w := hCM1 w hw; have hMw := hCM w hw
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul (a := ((M : ℂ) + 1 / 2)),
        show 2 * ((M : ℂ) + 1) = ((2 * ((M : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
        show ((M : ℂ) + 1 / 2) = (((M : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        hnormR _ (by positivity), hnormR _ (by positivity)]
      calc 2 * ((M : ℝ) + 1) * ‖1 - 2 * w‖ * ‖Hypergeometric.symmGaussNat (M + 1) w‖ +
              ((M : ℝ) + 1 / 2) * ‖Hypergeometric.symmGaussNat M w‖
          ≤ 2 * ((M : ℝ) + 1) * (2 * (1 + ‖w‖)) * (CM1 * (1 + ‖w‖) ^ (M + 2)) +
              ((M : ℝ) + 1 / 2) * (CM * (1 + ‖w‖) ^ (M + 3)) :=
            add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h12 (by positivity)) hM1w
              (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left
              (hMw.trans (mul_le_mul_of_nonneg_left hw_pow (by positivity))) (by positivity))
        _ = (4 * ((M : ℝ) + 1) * CM1 + ((M : ℝ) + 1 / 2) * CM) / ((M : ℝ) + 3 / 2) *
              (1 + ‖w‖) ^ (M + 1 + 1 + 1) * ((M : ℝ) + 3 / 2) := by
            rw [show M + 1 + 1 + 1 = M + 3 by omega,
              show (1 + ‖w‖) ^ (M + 3) = (1 + ‖w‖) ^ (M + 2) * (1 + ‖w‖) by
                rw [show M + 3 = (M + 2) + 1 by omega, pow_succ],
              mul_right_comm _ ((1 + ‖w‖) ^ (M + 2) * (1 + ‖w‖)) ((M : ℝ) + 3 / 2),
              div_mul_cancel₀ _ (by positivity)]; ring
  exact fun M ↦ (hind M).1

/-- Polynomial growth bound for `Hypergeometric.symmGaussSlit` away from the slit `[1, ∞)`. -/
theorem exists_norm_symmGaussSlit_le_of_slit_dist (m : ℤ) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ C > 0, ∀ w : ℂ, (∀ s ∈ Icc (0 : ℝ) 1, δ ≤ ‖1 - (s : ℂ) * w‖) →
      ‖Hypergeometric.symmGaussSlit m w‖ ≤ C * (1 + ‖w‖) ^ (m.natAbs + 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_symmGaussNat_le_of_slit_dist hδ0 m.natAbs
  exact ⟨C, hC, fun w hw ↦ by simpa [Hypergeometric.symmGaussSlit_apply] using hbd w hw⟩

private lemma exists_norm_symmGaussSlit_neg_half_le (m : ℤ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2)‖ ≤ C * (1 + t) ^ (m.natAbs + 1) ∧
      ‖deriv (Hypergeometric.symmGaussSlit m) (-(t : ℂ) / 2)‖ ≤ C * (1 + t) ^ (m.natAbs + 1) := by
  obtain ⟨C₀, _, hbd⟩ := exists_norm_symmGaussSlit_le_of_slit_dist m (δ := 1 / 4) (by norm_num)
  let C : ℝ := 4 * C₀ * (2 : ℝ) ^ (m.natAbs + 1)
  refine ⟨C, by positivity, fun t ht ↦ ?_⟩
  have hdist0 : ∀ s ∈ Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖1 - (s : ℂ) * (-(t : ℂ) / 2)‖ :=
    fun s hs ↦ (by simp; nlinarith [hs.1, ht] : (1 / 2 : ℝ) ≤
      (1 - (s : ℂ) * (-(t : ℂ) / 2)).re).trans (Complex.re_le_norm _)
  have hball := mem_slitPlane_of_ball_slit (by norm_num : (0 : ℝ) < 1 / 2) hdist0
  have h14 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have hcb_bd : ∀ u ∈ closedBall (-(t : ℂ) / 2) (1 / 4),
      ‖Hypergeometric.symmGaussSlit m u‖ ≤
        (C₀ * (2 : ℝ) ^ (m.natAbs + 1)) * (1 + t) ^ (m.natAbs + 1) := fun u hu ↦ by
    have hnt : ‖-(t : ℂ) / 2‖ = t / 2 := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hle := norm_add_le (u - (-(t : ℂ) / 2)) (-(t : ℂ) / 2)
    rw [sub_add_cancel, hnt] at hle
    have hu1 : 1 + ‖u‖ ≤ 2 * (1 + t) := by rw [mem_closedBall, dist_eq_norm] at hu; linarith
    have hdist_u : ∀ s ∈ Icc (0 : ℝ) 1, (1 / 4 : ℝ) ≤ ‖1 - (s : ℂ) * u‖ := fun s hs ↦ by
      have := (hball u (h14.symm ▸ hu)).2 s hs
      linarith
    refine (hbd u hdist_u).trans ?_
    calc C₀ * (1 + ‖u‖) ^ (m.natAbs + 1) ≤ C₀ * (2 * (1 + t)) ^ (m.natAbs + 1) := by gcongr
      _ = (C₀ * (2 : ℝ) ^ (m.natAbs + 1)) * (1 + t) ^ (m.natAbs + 1) := by rw [mul_pow]; ring
  have hdiff : DifferentiableOn ℂ (Hypergeometric.symmGaussSlit m)
      (closedBall (-(t : ℂ) / 2) (1 / 4)) :=
    (Hypergeometric.differentiableOn_symmGaussSlit m).mono fun u hu ↦ (hball u (h14.symm ▸ hu)).1
  exact ⟨(hcb_bd _ (mem_closedBall_self (by norm_num))).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (m.natAbs + 1)])
      (by positivity)),
    (norm_deriv_le_of_closedBall (by norm_num : (0 : ℝ) < 1 / 4) hdiff fun u hu ↦
      hcb_bd u (sphere_subset_closedBall hu)).trans_eq (by dsimp only [C]; ring)⟩

/-- Polynomial growth `(1 + t)^K` is dominated by `M * exp (σ * t)` on `[0, ∞)` for any `σ > 0`. -/
theorem exists_pow_le_mul_exp (K : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M > 0, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ K ≤ M * Real.exp (σ * t) := by
  refine ⟨(K.factorial : ℝ) * Real.exp σ / σ ^ K, by positivity, fun t ht ↦ ?_⟩
  have hpow := Real.pow_div_factorial_le_exp (σ * (1 + t)) (by positivity) K
  rw [mul_pow, div_le_iff₀ (by positivity), show Real.exp (σ * (1 + t)) =
    Real.exp σ * Real.exp (σ * t) by rw [← Real.exp_add]; congr 1; ring] at hpow
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hσ K), mul_comm ((1 + t) ^ K)]; linarith

private lemma exists_norm_symmGauss_exp_le (m : ℤ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M > 0, ∀ t : ℝ, 0 ≤ t →
      ‖Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2)‖ ≤ M * Real.exp (σ * t) ∧
      ‖deriv (Hypergeometric.symmGaussSlit m) (-(t : ℂ) / 2)‖ ≤ M * Real.exp (σ * t) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_symmGaussSlit_neg_half_le m
  obtain ⟨M₀, hM₀, hM₀_bd⟩ := exists_pow_le_mul_exp (m.natAbs + 1) hσ
  refine ⟨C * M₀, by positivity, fun t ht ↦ ⟨?_, ?_⟩⟩
  · exact (hbd t ht).1.trans ((mul_le_mul_of_nonneg_left (hM₀_bd t ht) hC.le).trans_eq (by ring))
  · exact (hbd t ht).2.trans ((mul_le_mul_of_nonneg_left (hM₀_bd t ht) hC.le).trans_eq (by ring))

private def laplaceSymm (m : ℤ) (k : ℕ) (w : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (t : ℂ) ^ k * Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2) *
      Complex.exp (-(w : ℂ) * (t : ℂ))

private lemma norm_cexp_neg_real_mul (w t : ℝ) :
    ‖Complex.exp (-(w : ℂ) * (t : ℂ))‖ = Real.exp (-(w * t)) := by
  rw [Complex.norm_exp, show (-(w : ℂ) * (t : ℂ)).re = -(w * t) by simp]

private lemma aestronglyMeasurable_symmGaussSlit_neg_half (m : ℤ) :
    AEStronglyMeasurable (fun t : ℝ ↦ Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2))
      (volume.restrict (Ioi 0)) :=
  ((Hypergeometric.differentiableOn_symmGaussSlit m).continuousOn.comp
    (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ) / 2).continuousOn
    fun t ht ↦ Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp; linarith [Set.mem_Ioi.mp ht]))).aestronglyMeasurable measurableSet_Ioi

private lemma integrableOn_laplaceSymm (m : ℤ) (k : ℕ) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2) *
      Complex.exp (-(z : ℂ) * (t : ℂ))) (Ioi 0) volume := by
  obtain ⟨M, _, hM⟩ := exists_norm_symmGauss_exp_le m (half_pos hz)
  have hdom : IntegrableOn (fun t : ℝ ↦ M * (t ^ ((k : ℝ) + 1 - 1) *
      Real.exp (-((z / 2) * t)))) (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := z / 2)
      (by positivity) (half_pos hz)).const_mul M
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ k *
      Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2) * Complex.exp (-(z : ℂ) * (t : ℂ)))
      (volume.restrict (Ioi 0)) :=
    ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ k).aestronglyMeasurable.mul
      (aestronglyMeasurable_symmGaussSlit_neg_half m)).mul
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z : ℂ) * (t : ℂ))).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
    norm_cexp_neg_real_mul, show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]
  calc t ^ k * ‖Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2)‖ * Real.exp (-(z * t))
      ≤ t ^ k * (M * Real.exp ((z / 2) * t)) * Real.exp (-(z * t)) := by
        gcongr; exact (hM t ht.le).1
    _ = M * (t ^ k * (Real.exp ((z / 2) * t) * Real.exp (-(z * t)))) := by ring
    _ = M * (t ^ k * Real.exp (-(z / 2 * t))) := by rw [← Real.exp_add]; congr 3; ring

private lemma hasDerivAt_laplaceSymm (m : ℤ) (k : ℕ) {z₀ : ℝ} (hz₀ : 0 < z₀) :
    HasDerivAt (laplaceSymm m k) (-laplaceSymm m (k + 1) z₀) z₀ := by
  let f : ℝ → ℂ := fun t ↦ Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2)
  let F : ℝ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ k * f t * Complex.exp (-(z : ℂ) * (t : ℂ))
  let F' : ℝ → ℝ → ℂ := fun z t ↦ -((t : ℂ) ^ (k + 1) * f t * Complex.exp (-(z : ℂ) * (t : ℂ)))
  obtain ⟨M, _, hM⟩ := exists_norm_symmGauss_exp_le m (show (0 : ℝ) < z₀ / 4 by positivity)
  have hbound_int : IntegrableOn (fun t : ℝ ↦ M * (t ^ (((k + 1 : ℕ) : ℝ) + 1 - 1) *
      Real.exp (-((z₀ / 4) * t)))) (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ((k + 1 : ℕ) : ℝ) + 1) (r := z₀ / 4)
      (by positivity) (by positivity)).const_mul M
  have hf_meas := aestronglyMeasurable_symmGaussSlit_neg_half m
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun z ↦
      ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ k).aestronglyMeasurable.mul hf_meas).mul
        (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(z : ℂ) * (t : ℂ))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) :=
    (((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) ^ (k + 1)).aestronglyMeasurable.mul
      hf_meas).mul (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(z₀ : ℂ) * (t : ℂ))).aestronglyMeasurable).neg
  have h_bound : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball z₀ (z₀ / 2),
      ‖F' z t‖ ≤ M * (t ^ (((k + 1 : ℕ) : ℝ) + 1 - 1) * Real.exp (-((z₀ / 4) * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) z hz
    have hz_ge : z₀ / 2 ≤ z := by linarith [(abs_lt.mp (Real.dist_eq z z₀ ▸ mem_ball.mp hz)).1]
    dsimp only [F']
    rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      norm_cexp_neg_real_mul, show ((k + 1 : ℕ) : ℝ) + 1 - 1 = ((k + 1 : ℕ) : ℝ) by ring,
      Real.rpow_natCast]
    calc t ^ (k + 1) * ‖f t‖ * Real.exp (-(z * t))
        ≤ t ^ (k + 1) * (M * Real.exp ((z₀ / 4) * t)) * Real.exp (-((z₀ / 2) * t)) := by
          gcongr; exact (hM t ht.le).1
      _ = M * (t ^ (k + 1) * (Real.exp ((z₀ / 4) * t) * Real.exp (-((z₀ / 2) * t)))) := by ring
      _ = M * (t ^ (k + 1) * Real.exp (-(z₀ / 4 * t))) := by rw [← Real.exp_add]; congr 3; ring
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ z ∈ Metric.ball z₀ (z₀ / 2),
      HasDerivAt (F · t) (F' z t) z := Eventually.of_forall fun t z _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x : ℂ) * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).neg.mul_const (t : ℂ)
    exact (h1.cexp.const_mul ((t : ℂ) ^ k * f t)).congr_deriv
      (by dsimp only [F']; rw [pow_succ']; ring)
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z₀ (half_pos hz₀))
    hF_meas (integrableOn_laplaceSymm m k hz₀) hF'_meas h_bound hbound_int h_diff).2).congr_deriv
    (integral_neg _)

private lemma symmGaussSlit_neg_half_ode (m : ℤ) {t : ℝ} (ht : -2 < t) :
    let f : ℝ → ℂ := fun s ↦ Hypergeometric.symmGaussSlit m (-(s : ℂ) / 2)
    let f1 : ℝ → ℂ := fun s ↦ -(1 / 2 : ℂ) * deriv (Hypergeometric.symmGaussSlit m) (-(s : ℂ) / 2)
    let f2 : ℝ → ℂ := fun s ↦
      (1 / 4 : ℂ) * deriv (deriv (Hypergeometric.symmGaussSlit m)) (-(s : ℂ) / 2)
    HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧
      ((t : ℂ) * ((t : ℂ) + 2)) * f2 t + (2 * (t : ℂ) + 2) * f1 t =
        ((m : ℂ) ^ 2 - 1 / 4) * f t := by
  intro f f1 f2
  let U : Set ℂ := {w : ℂ | 1 - w ∈ Complex.slitPlane}
  have hU_open : IsOpen U := Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
  have htU : -(t : ℂ) / 2 ∈ U := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hdiff0 := (Hypergeometric.analyticOnNhd_symmGaussSlit m).differentiableOn
  have hdiff1 := ((hdiff0.deriv hU_open).analyticOnNhd hU_open).differentiableOn
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) / 2) (-(1 / 2 : ℂ)) t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).neg.div_const 2).ofReal_comp
  refine ⟨((hdiff0.differentiableAt (hU_open.mem_nhds htU)).hasDerivAt.comp t hlin).congr_deriv
      (by dsimp only [f1]; ring),
    (((hdiff1.differentiableAt (hU_open.mem_nhds htU)).hasDerivAt.comp t hlin).const_mul
      (-(1 / 2 : ℂ))).congr_deriv (by dsimp only [f2]; ring), ?_⟩
  have hode := Hypergeometric.symmGaussSlit_ode m htU
  rw [show deriv (Hypergeometric.symmGaussSlit m) (-(t : ℂ) / 2) =
    -2 * f1 t by dsimp only [f1]; ring,
    show deriv (deriv (Hypergeometric.symmGaussSlit m)) (-(t : ℂ) / 2) = 4 * f2 t by
      dsimp only [f2]; ring] at hode
  dsimp only [f]; linear_combination -hode

private lemma laplaceSymm_ode (m : ℤ) {z : ℝ} (hz : 0 < z) :
    (z : ℂ) ^ 2 * laplaceSymm m 2 z - 2 * (z : ℂ) * (1 - (z : ℂ)) * laplaceSymm m 1 z +
      (1 / 4 - (m : ℂ) ^ 2 - 2 * (z : ℂ)) * laplaceSymm m 0 z = 0 := by
  let f : ℝ → ℂ := fun t ↦ Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2)
  let f1 : ℝ → ℂ := fun t ↦ -(1 / 2 : ℂ) * deriv (Hypergeometric.symmGaussSlit m) (-(t : ℂ) / 2)
  let f2 : ℝ → ℂ := fun t ↦
    (1 / 4 : ℂ) * deriv (deriv (Hypergeometric.symmGaussSlit m)) (-(t : ℂ) / 2)
  let ez : ℝ → ℂ := fun t ↦ Complex.exp (-(z : ℂ) * (t : ℂ))
  let g : ℝ → ℂ := fun t ↦ (t : ℂ) * ((t : ℂ) + 2) * f1 t
  let h : ℝ → ℂ := fun t ↦ ez t * ((t : ℂ) * ((t : ℂ) + 2))
  let h' : ℝ → ℂ := fun t ↦ ez t * (-(z : ℂ) * (t : ℂ) * ((t : ℂ) + 2) + (2 * (t : ℂ) + 2))
  let gTerm : ℕ → ℝ → ℂ := fun k t ↦ (t : ℂ) ^ k * f t * ez t
  let P : ℝ → ℂ := fun t ↦ (z : ℂ) ^ 2 * (t : ℂ) ^ 2 -
    2 * (z : ℂ) * (1 - (z : ℂ)) * (t : ℂ) + (1 / 4 - (m : ℂ) ^ 2 - 2 * (z : ℂ))
  have hez_d : ∀ t : ℝ, HasDerivAt ez (-(z : ℂ) * ez t) t := fun t ↦
    (show HasDerivAt (fun s : ℝ ↦ -(z : ℂ) * (s : ℂ)) (-(z : ℂ)) t from by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(z : ℂ))).cexp.congr_deriv
      (by dsimp only [ez]; ring)
  have hpoly_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ((s : ℂ) + 2)) (2 * (t : ℂ) + 2) t :=
    fun t ↦ ((Complex.ofRealCLM.hasDerivAt (x := t)).mul
      ((Complex.ofRealCLM.hasDerivAt (x := t)).add_const 2)).congr_deriv (by dsimp; ring)
  have h_ode : ∀ t ≥ (0 : ℝ), HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t ∧
      ((t : ℂ) * ((t : ℂ) + 2)) * f2 t + (2 * (t : ℂ) + 2) * f1 t =
        ((m : ℂ) ^ 2 - 1 / 4) * f t := fun t _ ↦ symmGaussSlit_neg_half_ode m (by linarith)
  have hg_d : ∀ t ≥ (0 : ℝ), HasDerivAt g (((m : ℂ) ^ 2 - 1 / 4) * f t) t := fun t ht ↦
    ((hpoly_d t).mul (h_ode t ht).2.1).congr_deriv (by linear_combination (h_ode t ht).2.2)
  have hh_d : ∀ t : ℝ, HasDerivAt h (h' t) t :=
    fun t ↦ ((hez_d t).mul (hpoly_d t)).congr_deriv (by dsimp only [h']; ring)
  have hf_cont : ContinuousOn f (Ici 0) :=
    (Hypergeometric.differentiableOn_symmGaussSlit m).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ) / 2).continuousOn
      fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ici.mp ht]))
  have hf1_cont : ContinuousOn f1 (Ici 0) := continuousOn_const.mul
    (((Hypergeometric.analyticOnNhd_symmGaussSlit m).differentiableOn.deriv
      (Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id))).continuousOn.comp
      (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ) / 2).continuousOn
      fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith [Set.mem_Ici.mp ht])))
  have hibp : ∀ R ≥ (0 : ℝ),
      ∫ t in (0 : ℝ)..R, P t * f t * ez t = -(ez R * g R) - (z : ℂ) * (h R * f R) := fun R hR ↦ by
    have hIcc : Icc (0 : ℝ) R ⊆ Ici (0 : ℝ) := fun _ hx ↦ hx.1
    have hc_ezg : ContinuousOn (fun t ↦ -(z : ℂ) * ez t * g t +
        ez t * (((m : ℂ) ^ 2 - 1 / 4) * f t)) (Icc 0 R) :=
      ((continuousOn_const.mul (by fun_prop : Continuous ez).continuousOn).mul
        ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * ((t : ℂ) + 2)).continuousOn.mul
          (hf1_cont.mono hIcc))).add ((by fun_prop : Continuous ez).continuousOn.mul
        (continuousOn_const.mul (hf_cont.mono hIcc)))
    have hc_hf : ContinuousOn (fun t ↦ h' t * f t + h t * f1 t) (Icc 0 R) :=
      ((by fun_prop : Continuous h').continuousOn.mul (hf_cont.mono hIcc)).add
        ((by fun_prop : Continuous h).continuousOn.mul (hf1_cont.mono hIcc))
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ ((hez_d t).mul (hg_d t (uIcc_of_le hR ▸ ht).1)).congr_deriv rfl)
      ((uIcc_of_le hR).symm ▸ hc_ezg).intervalIntegrable
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ ((hh_d t).mul (h_ode t (uIcc_of_le hR ▸ ht).1).1).congr_deriv rfl)
      ((uIcc_of_le hR).symm ▸ hc_hf).intervalIntegrable
    change _ = ez R * g R - ez 0 * g 0 at h1; change _ = h R * f R - h 0 * f 0 at h2
    rw [show g 0 = 0 by simp [g], mul_zero, sub_zero] at h1
    rw [show h 0 = 0 by simp [h], zero_mul, sub_zero] at h2
    have hcomb : (∫ t in (0 : ℝ)..R, P t * f t * ez t) = (∫ t in (0 : ℝ)..R,
        -(-(z : ℂ) * ez t * g t + ez t * (((m : ℂ) ^ 2 - 1 / 4) * f t))) -
        ∫ t in (0 : ℝ)..R, (z : ℂ) * (h' t * f t + h t * f1 t) := by
      rw [← intervalIntegral.integral_sub ((uIcc_of_le hR).symm ▸ hc_ezg).intervalIntegrable.neg
        (((uIcc_of_le hR).symm ▸ hc_hf).intervalIntegrable.const_mul (z : ℂ))]
      exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [P, g, h, h']; ring
    rw [hcomb, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, h1, h2]
  have i0 := integrableOn_laplaceSymm m 0 hz; have i1 := integrableOn_laplaceSymm m 1 hz
  have i2 := integrableOn_laplaceSymm m 2 hz
  have i01 : IntegrableOn (fun t : ℝ ↦ (z : ℂ) ^ 2 * gTerm 2 t -
      2 * (z : ℂ) * (1 - (z : ℂ)) * gTerm 1 t) (Ioi 0) volume :=
    ((i2.const_mul _).sub (i1.const_mul _)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hint_all : IntegrableOn (fun t : ℝ ↦ P t * f t * ez t) (Ioi 0) volume :=
    (i01.add (i0.const_mul (1 / 4 - (m : ℂ) ^ 2 -
      2 * (z : ℂ)))).congr (Eventually.of_forall fun t ↦ by
      dsimp only [Pi.add_apply, P, gTerm]; simp only [pow_zero, one_mul, pow_one]; ring)
  have heval : ∫ t in Ioi (0 : ℝ), P t * f t * ez t = (z : ℂ) ^ 2 * laplaceSymm m 2 z -
      2 * (z : ℂ) * (1 - (z : ℂ)) * laplaceSymm m 1 z +
      (1 / 4 - (m : ℂ) ^ 2 - 2 * (z : ℂ)) * laplaceSymm m 0 z := by
    have hcongr : ∫ t in Ioi (0 : ℝ), P t * f t * ez t = ∫ t in Ioi (0 : ℝ),
        ((z : ℂ) ^ 2 * gTerm 2 t - 2 * (z : ℂ) * (1 - (z : ℂ)) * gTerm 1 t) +
          (1 / 4 - (m : ℂ) ^ 2 - 2 * (z : ℂ)) * gTerm 0 t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [P, gTerm]; simp only [pow_zero, one_mul, pow_one]; ring
    rw [hcongr, integral_add i01 (i0.const_mul _), integral_sub (i2.const_mul _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]; rfl
  have hLHS_lim := heval ▸ intervalIntegral_tendsto_integral_Ioi 0 hint_all tendsto_id
  have hRHS_lim : Tendsto (fun R : ℝ ↦ -(ez R * g R) - (z : ℂ) * (h R * f R)) atTop (𝓝 0) := by
    obtain ⟨M₁, _, hM₁⟩ := exists_norm_symmGauss_exp_le m (show (0 : ℝ) < z / 4 by positivity)
    obtain ⟨M₂, _, hM₂⟩ := exists_pow_le_mul_exp 2 (show (0 : ℝ) < z / 4 by positivity)
    have hbound : ∀ᶠ R : ℝ in atTop, ‖-(ez R * g R) - (z : ℂ) * (h R * f R)‖ ≤
        (M₁ * M₂ * (1 + 2 * z)) * Real.exp (-(z / 2) * R) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hfac : -(ez R * g R) - (z : ℂ) * (h R * f R) =
          ez R * ((R : ℂ) * ((R : ℂ) + 2)) * (-f1 R - (z : ℂ) * f R) := by dsimp only [g, h]; ring
      have hpoly : ‖(R : ℂ) * ((R : ℂ) + 2)‖ ≤ 2 * M₂ * Real.exp ((z / 4) * R) := by
        have h1 : ‖(R : ℂ)‖ ≤ 1 + R := by simp [abs_of_nonneg hR]
        have h2 : ‖(R : ℂ) + 2‖ ≤ 2 * (1 + R) := by
          have := norm_add_le (R : ℂ) 2
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR,
            show ‖(2 : ℂ)‖ = 2 by norm_num] at this; linarith
        have hRR2 : ‖(R : ℂ) * ((R : ℂ) + 2)‖ ≤ 2 * (1 + R) ^ 2 := by
          rw [norm_mul]; nlinarith [norm_nonneg (R : ℂ), norm_nonneg ((R : ℂ) + 2)]
        exact hRR2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM₂ R hR) two_pos.le)
      have hff1 : ‖-f1 R - (z : ℂ) * f R‖ ≤ (1 / 2 + z) * M₁ * Real.exp ((z / 4) * R) := by
        have hf1_n : ‖f1 R‖ ≤ (1 / 2) * (M₁ * Real.exp ((z / 4) * R)) := by
          dsimp only [f1]; rw [norm_mul, norm_neg, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          exact mul_le_mul_of_nonneg_left (hM₁ R hR).2 (by positivity)
        have hzf_n : ‖(z : ℂ) * f R‖ ≤ z * (M₁ * Real.exp ((z / 4) * R)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
          exact mul_le_mul_of_nonneg_left (hM₁ R hR).1 hz.le
        refine (norm_sub_le _ _).trans ?_; rw [norm_neg]; linarith [hf1_n, hzf_n]
      have hezR : ‖ez R‖ = Real.exp (-z * R) := by
        simpa [ez, neg_mul] using norm_cexp_neg_real_mul z R
      have hexp_eq : Real.exp (-z * R) * Real.exp ((z / 4) * R) * Real.exp ((z / 4) * R) =
          Real.exp (-(z / 2) * R) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hfac, norm_mul, norm_mul, hezR]
      calc Real.exp (-z * R) * ‖(R : ℂ) * ((R : ℂ) + 2)‖ * ‖-f1 R - (z : ℂ) * f R‖
          ≤ Real.exp (-z * R) * (2 * M₂ * Real.exp ((z / 4) * R)) *
              ((1 / 2 + z) * M₁ * Real.exp ((z / 4) * R)) := by gcongr
        _ = M₁ * M₂ * (1 + 2 * z) *
              (Real.exp (-z * R) * Real.exp ((z / 4) * R) * Real.exp ((z / 4) * R)) := by ring
        _ = _ := by rw [hexp_eq]
    exact squeeze_zero_norm' hbound (by
      simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (half_pos hz))).const_mul (M₁ * M₂ * (1 + 2 * z)))
  exact tendsto_nhds_unique (hLHS_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono hibp)) hRHS_lim

private lemma sq_div_two_le_cosh_sub_one (u : ℝ) : u ^ 2 / 2 ≤ Real.cosh u - 1 := by
  have hsinh : ∀ v : ℝ, 0 ≤ v → v ≤ Real.sinh v := fun v hv ↦ by
    have hone : 1 + v + v ^ 2 / 2 ≤ Real.exp v := by
      have h := Real.sum_le_exp_of_nonneg hv 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero,
        pow_one] at h
      norm_num at h; linarith
    have hinv : Real.exp (-v) ≤ (1 + v + v ^ 2 / 2)⁻¹ :=
      Real.exp_neg v ▸ inv_anti₀ (by positivity) hone
    have hbal : (1 + v + v ^ 2 / 2) - (1 + v + v ^ 2 / 2)⁻¹ - 2 * v =
        v ^ 4 / (4 * (1 + v + v ^ 2 / 2)) := by field_simp; ring
    rw [Real.sinh_eq]
    linarith [show 0 ≤ v ^ 4 / (4 * (1 + v + v ^ 2 / 2)) by positivity]
  have habs : |u / 2| ≤ |Real.sinh (u / 2)| := by
    rcases le_total 0 (u / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (h.trans (hsinh _ h))]; exact hsinh _ h
    · rw [abs_of_nonpos h, ← abs_neg, ← Real.sinh_neg,
        abs_of_nonneg ((neg_nonneg.mpr h).trans (hsinh _ (neg_nonneg.mpr h)))]
      exact hsinh _ (neg_nonneg.mpr h)
  have h2 : Real.cosh u = 2 * Real.sinh (u / 2) ^ 2 + 1 := by
    rw [show Real.cosh u = Real.cosh (2 * (u / 2)) by congr 1; ring,
      Real.cosh_two_mul, Real.cosh_sq]; ring
  linarith [sq_le_sq.mpr habs]

private lemma cosh_le_exp_abs_real (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_le_exp.mpr (show -u ≤ u by linarith)]
  · rw [abs_of_neg hu]; linarith [Real.exp_le_exp.mpr (show u ≤ -u by linarith)]

private lemma tendsto_besselK_asymptotic (ν : ℝ) :
    Tendsto (fun x : ℝ ↦ Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK ν x)
      atTop (nhds 1) := by
  have hev : (fun x : ℝ ↦ Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK ν x) =ᶠ[atTop]
      fun x : ℝ ↦ Real.sqrt (2 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        Real.exp (-x * (Real.cosh (t / Real.sqrt x) - 1)) * Real.cosh (ν * (t / Real.sqrt x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ Real.exp (-x * (Real.cosh u - 1)) * Real.cosh (ν * u)) 0
      (inv_pos.mpr (Real.sqrt_pos.mpr hx))
    rw [mul_zero, inv_inv, smul_eq_mul] at hsub
    have hexp_in : Real.exp x * Real.besselK ν x =
        ∫ u in Ioi (0 : ℝ), Real.exp (-x * (Real.cosh u - 1)) * Real.cosh (ν * u) := by
      rw [Real.besselK_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [mul_assoc, hexp_in, show Real.sqrt (2 * x / Real.pi) =
        Real.sqrt (2 / Real.pi) * Real.sqrt x by
      rw [show 2 * x / Real.pi = (2 / Real.pi) * x by ring, Real.sqrt_mul (by positivity)],
      mul_assoc, ← hsub]
    simp only [div_eq_inv_mul]
  refine Tendsto.congr' hev.symm ?_
  have hdom_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 + |ν| * t)) (Ioi 0) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (Real.exp (ν ^ 2))).integrableOn).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_of_nonneg (by positivity), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t / 2 - |ν|), sq_abs ν])
  have hlim_int : Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ),
        Real.exp (-x * (Real.cosh (t / Real.sqrt x) - 1)) * Real.cosh (ν * (t / Real.sqrt x)))
      atTop (nhds (∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2) * t ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 + |ν| * t))
      (Eventually.of_forall fun _ ↦ by fun_prop) ?_ hdom_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hsq_ge : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : -x * (Real.cosh (t / Real.sqrt x) - 1) ≤ -t ^ 2 / 2 := by
        have h1 : x * ((t / Real.sqrt x) ^ 2 / 2) = t ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt (zero_lt_one.trans_le hx).le]; field_simp
        nlinarith [sq_div_two_le_cosh_sub_one (t / Real.sqrt x)]
      have hcosh_ub : Real.cosh (ν * (t / Real.sqrt x)) ≤ Real.exp (|ν| * t) := by
        refine (cosh_le_exp_abs_real _).trans (Real.exp_le_exp.mpr ?_)
        rw [abs_mul, abs_div, abs_of_pos ht, abs_of_pos (zero_lt_one.trans_le hsq_ge)]
        exact mul_le_mul_of_nonneg_left (div_le_self ht.le hsq_ge) (abs_nonneg ν)
      exact (mul_le_mul (Real.exp_le_exp.mpr hexp1) hcosh_ub (Real.cosh_pos _).le
        (by positivity)).trans_eq (Real.exp_add _ _).symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hu0 : Tendsto (fun x : ℝ ↦ t / Real.sqrt x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
          fun x ↦ (Real.sqrt_eq_rpow x).symm)
      have hsinh_slope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        simpa [slope, Real.sinh_zero, Real.cosh_zero, div_eq_inv_mul] using
          hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)
      have hu2_0 : Tendsto (fun x : ℝ ↦ t / (2 * Real.sqrt x)) atTop (nhdsWithin 0 {0}ᶜ) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by have h := hu0.div_const 2; rw [zero_div] at h; exact h.congr fun _ ↦ by ring) ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        exact Set.mem_compl_singleton_iff.mpr
          (div_ne_zero ht.ne' (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hx).ne'))
      have hexp_lim : Tendsto (fun x : ℝ ↦ -x * (Real.cosh (t / Real.sqrt x) - 1)) atTop
          (nhds (-(1 / 2) * t ^ 2)) := by
        have hlim := ((hsinh_slope.comp hu2_0).pow 2).const_mul (-(1 / 2) * t ^ 2)
        rw [one_pow, mul_one] at hlim
        refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
        dsimp [Function.comp]
        rw [show t / Real.sqrt x = 2 * (t / (2 * Real.sqrt x)) by ring, Real.cosh_two_mul,
          Real.cosh_sq]
        have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
        have ht0 : t ≠ 0 := ht.ne'; have hsq0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp; nlinarith
      have hcosh_lim : Tendsto (fun x : ℝ ↦ Real.cosh (ν * (t / Real.sqrt x))) atTop (nhds 1) := by
        simpa only [Real.cosh_zero, Function.comp_def] using (Real.continuous_cosh.tendsto 0).comp
          (by simpa using hu0.const_mul ν)
      simpa using ((Real.continuous_exp.tendsto _).comp hexp_lim).mul hcosh_lim
  rw [integral_gaussian_Ioi (1 / 2)] at hlim_int
  have hprod : Real.sqrt (2 / Real.pi) * (Real.sqrt (Real.pi / (1 / 2)) / 2) = 1 := by
    rw [← mul_div_assoc, ← Real.sqrt_mul (by positivity), show 2 / Real.pi * (Real.pi / (1 / 2)) =
      2 ^ 2 by have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp, Real.sqrt_sq (by norm_num)]
    norm_num
  have hfinal := hlim_int.const_mul (Real.sqrt (2 / Real.pi))
  rwa [hprod] at hfinal

private noncomputable def laplaceSymmK (m : ℤ) (w : ℝ) : ℂ :=
  (Real.sqrt w : ℂ) * Complex.exp (-(w : ℂ)) * laplaceSymm m 0 w

private lemma laplaceSymmK_deriv_and_ode (m : ℤ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (laplaceSymmK m)
      (((1 / (2 * Real.sqrt w) - Real.sqrt w : ℝ) : ℂ) * Complex.exp (-(w : ℂ)) *
          laplaceSymm m 0 w -
        (Real.sqrt w : ℂ) * Complex.exp (-(w : ℂ)) * laplaceSymm m 1 w) w ∧
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) * deriv (laplaceSymmK m) y)
      ((((w : ℂ) ^ 2 + (m : ℂ) ^ 2) / (w : ℂ)) * laplaceSymmK m w) w := by
  have hKd : ∀ y > (0 : ℝ), HasDerivAt (laplaceSymmK m)
      (((1 / (2 * Real.sqrt y) - Real.sqrt y : ℝ) : ℂ) * Complex.exp (-(y : ℂ)) *
          laplaceSymm m 0 y -
        (Real.sqrt y : ℂ) * Complex.exp (-(y : ℂ)) * laplaceSymm m 1 y) y := fun y hy ↦ by
    have hsqy : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ)) ((1 / (2 * Real.sqrt y) : ℝ) : ℂ) y :=
      (Real.hasDerivAt_sqrt hy.ne').ofReal_comp
    have hexy : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) (-Complex.exp (-(y : ℂ))) y := by
      simpa using (hasDerivAt_id y).neg.ofReal_comp.cexp
    refine ((hsqy.mul hexy).mul (hasDerivAt_laplaceSymm m 0 hy)).congr_deriv ?_
    dsimp only [Pi.mul_apply]; push_cast; ring
  refine ⟨hKd w hw, ?_⟩
  have hev : (fun y : ℝ ↦ (y : ℂ) * deriv (laplaceSymmK m) y) =ᶠ[𝓝 w] fun y ↦
      (Real.sqrt y : ℂ) * Complex.exp (-(y : ℂ)) *
        ((1 / 2 - (y : ℂ)) * laplaceSymm m 0 y - (y : ℂ) * laplaceSymm m 1 y) := by
    filter_upwards [eventually_gt_nhds hw] with y hy
    rw [(hKd y hy).deriv]
    have hsq2 : (Real.sqrt y : ℂ) ^ 2 = (y : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hy.le]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hy).ne']; rw [hsq2]; ring
  have hc := Complex.ofRealCLM.hasDerivAt (x := w)
  have h12 : HasDerivAt (fun y : ℝ ↦ (1 / 2 - (y : ℂ))) (-1) w := by
    simpa using hc.const_sub (1 / 2 : ℂ)
  have hbr : HasDerivAt
      (fun y : ℝ ↦ (1 / 2 - (y : ℂ)) * laplaceSymm m 0 y - (y : ℂ) * laplaceSymm m 1 y)
      ((-1) * laplaceSymm m 0 w + (1 / 2 - (w : ℂ)) * (-laplaceSymm m 1 w) -
        (1 * laplaceSymm m 1 w + (w : ℂ) * (-laplaceSymm m 2 w))) w :=
    (h12.mul (hasDerivAt_laplaceSymm m 0 hw)).sub (hc.mul (hasDerivAt_laplaceSymm m 1 hw))
  have hpre : HasDerivAt (fun y : ℝ ↦ (Real.sqrt y : ℂ) * Complex.exp (-(y : ℂ)))
      (((1 / (2 * Real.sqrt w) - Real.sqrt w : ℝ) : ℂ) * Complex.exp (-(w : ℂ))) w :=
    (((Real.hasDerivAt_sqrt hw.ne').ofReal_comp).mul
      (by simpa using (hasDerivAt_id w).neg.ofReal_comp.cexp)).congr_deriv (by push_cast; ring)
  refine ((hpre.mul hbr).congr_of_eventuallyEq hev).congr_deriv ?_
  have hode := laplaceSymm_ode m hw
  have hsq2 : (Real.sqrt w : ℂ) ^ 2 = (w : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hw.le]
  dsimp only [laplaceSymmK]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne',
    Complex.ofReal_ne_zero.mpr hw.ne']
  rw [hsq2]; linear_combination 4 * (w : ℂ) * hode

private lemma tendsto_laplaceSymm_bounds (m : ℤ) :
    ∃ C > 0, ∀ w : ℝ, 1 ≤ w →
      ‖laplaceSymm m 0 w‖ ≤ C / w ∧ ‖laplaceSymm m 1 w‖ ≤ C / w ^ 2 := by
  obtain ⟨M, _, hM_bd⟩ := exists_norm_symmGauss_exp_le m (by norm_num : (0 : ℝ) < 1 / 2)
  have hgen : ∀ k : ℕ, ∀ w : ℝ, 1 ≤ w →
      ‖laplaceSymm m k w‖ ≤ M * Real.Gamma ((k : ℝ) + 1) / (w - 1 / 2) ^ (k + 1) := by
    intro k w hw
    have hw12 : 0 < w - 1 / 2 := by linarith
    have hle : ‖laplaceSymm m k w‖ ≤
        ∫ t in Ioi (0 : ℝ), M * (t ^ (((k : ℝ) + 1) - 1) * Real.exp (-((w - 1 / 2) * t))) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (integrableOn_laplaceSymm m k (by linarith)).norm
        ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := w - 1 / 2)
          (by positivity) hw12).const_mul M) measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
        norm_cexp_neg_real_mul, show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast]
      calc t ^ k * ‖Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2)‖ * Real.exp (-(w * t))
          ≤ t ^ k * (M * Real.exp ((1 / 2) * t)) * Real.exp (-(w * t)) := by
            gcongr; exact (hM_bd t ht.le).1
        _ = M * (t ^ k * (Real.exp ((1 / 2) * t) * Real.exp (-(w * t)))) := by ring
        _ = M * (t ^ k * Real.exp (-((w - 1 / 2) * t))) := by rw [← Real.exp_add]; congr 3; ring
    have hpow : (1 / (w - 1 / 2)) ^ ((k : ℝ) + 1) = (w - 1 / 2)⁻¹ ^ (k + 1) := by
      rw [one_div, ← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1)
      (r := w - 1 / 2) (by positivity) hw12, hpow] at hle
    exact hle.trans_eq (by rw [inv_pow]; ring)
  refine ⟨4 * M, by positivity, fun w hw ↦ ⟨?_, ?_⟩⟩
  · have hw12 : 0 < w - 1 / 2 := by linarith
    have h0 := hgen 0 w hw
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, mul_one, pow_one] at h0
    exact h0.trans (by rw [div_le_div_iff₀ hw12 (by linarith)]; nlinarith)
  · have hw12 : 0 < w - 1 / 2 := by linarith
    have h1 := hgen 1 w hw
    simp only [Nat.cast_one, one_add_one_eq_two, Real.Gamma_two, mul_one] at h1
    exact h1.trans (by
      rw [div_le_div_iff₀ (sq_pos_of_pos hw12) (sq_pos_of_pos (by linarith))]
      nlinarith [mul_nonneg (show 0 ≤ 3 * w - 1 by linarith) (show 0 ≤ w - 1 by linarith)])

private lemma tendsto_mul_laplaceSymm_atTop (m : ℤ) :
    Tendsto (fun w : ℝ ↦ (w : ℂ) * laplaceSymm m 0 w) atTop (𝓝 1) := by
  have hev : (fun w : ℝ ↦ (w : ℂ) * laplaceSymm m 0 w) =ᶠ[atTop] fun w : ℝ ↦
      ∫ s in Ioi (0 : ℝ),
        Hypergeometric.symmGaussSlit m (-(s / w : ℝ) / 2) * Complex.exp (-(s : ℂ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ ↦ Hypergeometric.symmGaussSlit m (-(s / w : ℝ) / 2) * Complex.exp (-(s : ℂ)))
      0 hw
    rw [mul_zero] at hsub
    have hcongr : (fun t : ℝ ↦ Hypergeometric.symmGaussSlit m (-((w * t / w : ℝ) : ℂ) / 2) *
        Complex.exp (-((w * t : ℝ) : ℂ))) =
        fun t : ℝ ↦ (t : ℂ) ^ 0 * Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2) *
          Complex.exp (-(w : ℂ) * (t : ℂ)) := by ext t; simp [mul_div_cancel_left₀ t hw.ne']
    simp only [laplaceSymm]
    rw [← hcongr, ← Complex.real_smul, hsub, smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
  refine Tendsto.congr' hev.symm ?_
  obtain ⟨M, _, hM⟩ := exists_norm_symmGauss_exp_le m (by norm_num : (0 : ℝ) < 1 / 2)
  have hlim_int : Tendsto (fun w : ℝ ↦ ∫ s in Ioi (0 : ℝ),
        Hypergeometric.symmGaussSlit m (-(s / w : ℝ) / 2) * Complex.exp (-(s : ℂ)))
      atTop (𝓝 (∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun s : ℝ ↦ M * Real.exp (-(1 / 2) * s))
      ?_ ?_ ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul M) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      exact (((Hypergeometric.differentiableOn_symmGaussSlit m).continuousOn.comp
        ((by fun_prop : Continuous fun s : ℝ ↦ -((s / w : ℝ) : ℂ) / 2).continuousOn (s := Ioi 0))
        fun s (hs : 0 < s) ↦ Complex.mem_slitPlane_iff.mpr
          (Or.inl (by simp; linarith [div_pos hs hw]))).mul
        (by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (-(s : ℂ))).continuousOn
        ).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      rw [norm_mul, Complex.norm_exp, show (-(s : ℂ)).re = -s by simp]
      calc ‖Hypergeometric.symmGaussSlit m (-((s / w : ℝ) : ℂ) / 2)‖ * Real.exp (-s)
          ≤ (M * Real.exp ((1 / 2) * (s / w))) * Real.exp (-s) := by
            gcongr; exact (hM (s / w) (by positivity)).1
        _ ≤ (M * Real.exp ((1 / 2) * s)) * Real.exp (-s) := by gcongr; exact div_le_self hs.le hw
        _ = M * Real.exp (-(1 / 2) * s) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
      have hs0 : Tendsto (fun w : ℝ ↦ -((s / w : ℝ) : ℂ) / 2) atTop (𝓝 0) := by
        simpa [Function.comp_def, id_eq] using ((Complex.continuous_ofReal.tendsto 0).comp
          ((tendsto_const_nhds (x := s)).div_atTop tendsto_id)).neg.div_const 2
      have hcont0 : ContinuousAt (Hypergeometric.symmGaussSlit m) 0 :=
        (Hypergeometric.differentiableOn_symmGaussSlit m).continuousOn.continuousAt
          ((Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)).mem_nhds
            (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))))
      simpa [Hypergeometric.symmGaussSlit_zero_right] using
        (hcont0.tendsto.comp hs0).mul_const (Complex.exp (-(s : ℂ)))
  have hint_exp : ∫ s in Ioi (0 : ℝ), Complex.exp (-(s : ℂ)) = 1 := by
    have hint_re : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : -(1 : ℝ) < 0) 0).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioi
    rw [show (fun s : ℝ ↦ Complex.exp (-(s : ℂ))) = fun s : ℝ ↦ Complex.ofRealCLM (Real.exp (-s))
        from funext fun _ ↦ by simp, Complex.ofRealCLM.integral_comp_comm hint_re,
      Complex.ofRealCLM_apply, integral_exp_neg_Ioi_zero, Complex.ofReal_one]
  rwa [hint_exp] at hlim_int

/-- **Appendix B.2 (Eq. (B.16) at `c = 1, a = 1/2 - m`)**: Laplace transform of
`Hypergeometric.symmGaussSlit m (-t / 2)` for real `z > 0`. -/
theorem integral_symmGaussSlit_mul_exp_neg_real (m : ℤ) {z : ℝ} (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ),
        Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2) * Complex.exp (-((z * t : ℝ) : ℂ)) =
      ((Real.sqrt (2 / (Real.pi * z)) * Real.exp z * Real.besselK (m : ℝ) z : ℝ) : ℂ) := by
  let W : ℝ → ℂ := fun w ↦
    laplaceSymmK m w * ((w : ℂ) * ((deriv (Real.besselK (m : ℝ)) w : ℝ) : ℂ)) -
      ((w : ℂ) * deriv (laplaceSymmK m) w) * (Real.besselK (m : ℝ) w : ℂ)
  have hbK_d1 : ∀ w > (0 : ℝ), HasDerivAt (fun y : ℝ ↦ (Real.besselK (m : ℝ) y : ℂ))
      ((deriv (Real.besselK (m : ℝ)) w : ℝ) : ℂ) w := fun w hw ↦
    (Real.hasDerivAt_besselK (m : ℝ) hw).differentiableAt.hasDerivAt.ofReal_comp
  have hbK_d2 : ∀ w > (0 : ℝ), HasDerivAt
      (fun y : ℝ ↦ (y : ℂ) * ((deriv (Real.besselK (m : ℝ)) y : ℝ) : ℂ))
      ((((w : ℂ) ^ 2 + (m : ℂ) ^ 2) / (w : ℂ)) * (Real.besselK (m : ℝ) w : ℂ)) w := fun w hw ↦ by
    have hd_r : DifferentiableAt ℝ (deriv (Real.besselK (m : ℝ))) w := by
      have hev : deriv (Real.besselK (m : ℝ)) =ᶠ[𝓝 w]
          fun y ↦ -(Real.besselK ((m : ℝ) - 1) y + Real.besselK ((m : ℝ) + 1) y) / 2 :=
        (eventually_gt_nhds hw).mono fun y hy ↦ Real.deriv_besselK_eq_neg_add_div (m : ℝ) hy
      exact ((((Real.hasDerivAt_besselK ((m : ℝ) - 1) hw).add
        (Real.hasDerivAt_besselK ((m : ℝ) + 1) hw)).neg).div_const 2).congr_of_eventuallyEq
          hev |>.differentiableAt
    refine ((Complex.ofRealCLM.hasDerivAt (x := w)).mul hd_r.hasDerivAt.ofReal_comp).congr_deriv ?_
    have hbK_ode : (w : ℂ) ^ 2 * ((deriv (deriv (Real.besselK (m : ℝ))) w : ℝ) : ℂ) +
        (w : ℂ) * ((deriv (Real.besselK (m : ℝ)) w : ℝ) : ℂ) -
        ((w : ℂ) ^ 2 + (m : ℂ) ^ 2) * (Real.besselK (m : ℝ) w : ℂ) = 0 := by
      exact_mod_cast Real.sq_mul_deriv_deriv_besselK_sub (m : ℝ) hw
    dsimp only [Complex.ofRealCLM_apply]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hw.ne']; linear_combination hbK_ode
  have hW_d : ∀ w > (0 : ℝ), HasDerivAt W 0 w := fun w hw ↦ by
    obtain ⟨hKd, hK2d⟩ := laplaceSymmK_deriv_and_ode m hw
    exact ((hKd.differentiableAt.hasDerivAt.mul (hbK_d2 w hw)).sub
      (hK2d.mul (hbK_d1 w hw))).congr_deriv (by ring)
  obtain ⟨w₀, hw₀⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun w hw ↦ (hW_d w hw).differentiableAt.differentiableWithinAt) fun w hw ↦ (hW_d w hw).deriv
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    obtain ⟨CF, _, hF_bd⟩ := tendsto_laplaceSymm_bounds m
    let CK : ℝ := 2 * CF
    let Cb : ℝ := Real.sqrt (2 * Real.pi) * Real.exp ((|(m : ℝ)| + 1) ^ 2 / 2)
    have hbK_ub : ∀ ν : ℝ, |ν| ≤ |(m : ℝ)| + 1 → ∀ w : ℝ, 1 ≤ w →
        |Real.besselK ν w| ≤ Cb * Real.sqrt w⁻¹ * Real.exp (-w) := fun ν hν w hw ↦ by
      rw [abs_of_pos (Real.besselK_pos ν (by linarith))]
      have hνsq : ν ^ 2 ≤ (|(m : ℝ)| + 1) ^ 2 := by
        simpa [abs_of_nonneg (show 0 ≤ |(m : ℝ)| + 1 by positivity)] using
          sq_le_sq.mpr (hν.trans (le_abs_self (|(m : ℝ)| + 1)))
      have hexp : -w + ν ^ 2 / (2 * w) ≤ -w + (|(m : ℝ)| + 1) ^ 2 / 2 := by
        have : ν ^ 2 / (2 * w) ≤ (|(m : ℝ)| + 1) ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (|(m : ℝ)| + 1)]
        linarith
      calc Real.besselK ν w ≤ Real.sqrt (2 * Real.pi / w) * Real.exp (-w + ν ^ 2 / (2 * w)) :=
            Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν (by linarith)
        _ ≤ Real.sqrt (2 * Real.pi / w) * Real.exp (-w + (|(m : ℝ)| + 1) ^ 2 / 2) := by gcongr
        _ = Cb * Real.sqrt w⁻¹ * Real.exp (-w) := by
            rw [show 2 * Real.pi / w = (2 * Real.pi) * w⁻¹ by ring, Real.sqrt_mul (by positivity),
              show -w + (|(m : ℝ)| + 1) ^ 2 / 2 = (|(m : ℝ)| + 1) ^ 2 / 2 + (-w) by ring,
              Real.exp_add]; dsimp only [Cb]; ring
    have hW_bound : ∀ᶠ w : ℝ in atTop, ‖W w‖ ≤ (2 * CK * Cb) * Real.exp (-2 * w) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
      have hw0 : 0 < w := by linarith
      have hsq_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
      have hsqinv : Real.sqrt w / w = Real.sqrt w⁻¹ := by
        calc Real.sqrt w / w = Real.sqrt w / (Real.sqrt w * Real.sqrt w) := by
              rw [Real.mul_self_sqrt hw0.le]
          _ = (Real.sqrt w)⁻¹ := by field_simp [hsq_pos.ne']
          _ = Real.sqrt w⁻¹ := (Real.sqrt_inv w).symm
      have hK_le : ‖laplaceSymmK m w‖ ≤ CK * (Real.sqrt w⁻¹ * Real.exp (-w)) := by
        dsimp only [laplaceSymmK]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
          Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
        calc Real.sqrt w * Real.exp (-w) * ‖laplaceSymm m 0 w‖
            ≤ Real.sqrt w * Real.exp (-w) * (CF / w) := by gcongr; exact (hF_bd w hw).1
          _ = CF * (Real.sqrt w / w * Real.exp (-w)) := by ring
          _ ≤ CK * (Real.sqrt w⁻¹ * Real.exp (-w)) := by
            rw [hsqinv]; gcongr; dsimp only [CK]; linarith
      have hKd_le : ‖deriv (laplaceSymmK m) w‖ ≤ CK * (Real.sqrt w⁻¹ * Real.exp (-w)) := by
        rw [(laplaceSymmK_deriv_and_ode m hw0).1.deriv]
        have hab : |1 / (2 * Real.sqrt w) - Real.sqrt w| ≤ Real.sqrt w := by
          have hle1 : 1 / (2 * Real.sqrt w) ≤ Real.sqrt w := by
            have hsq1 : 1 ≤ Real.sqrt w := by simpa using Real.sqrt_le_sqrt hw
            rw [div_le_iff₀ (by positivity)]; nlinarith
          rw [abs_le]; constructor <;> linarith [show 0 < 1 / (2 * Real.sqrt w) by positivity]
        have h1 : ‖((1 / (2 * Real.sqrt w) - Real.sqrt w : ℝ) : ℂ) * Complex.exp (-(w : ℂ)) *
            laplaceSymm m 0 w‖ ≤ Real.sqrt w * Real.exp (-w) * (CF / w) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            Complex.neg_re, Complex.ofReal_re]
          gcongr; exact (hF_bd w hw).1
        have h2 : ‖(Real.sqrt w : ℂ) * Complex.exp (-(w : ℂ)) * laplaceSymm m 1 w‖ ≤
            Real.sqrt w * Real.exp (-w) * (CF / w ^ 2) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
            Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
          gcongr; exact (hF_bd w hw).2
        have hww : CF / w ^ 2 ≤ CF / w := by gcongr; nlinarith
        refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
        calc Real.sqrt w * Real.exp (-w) * (CF / w) + Real.sqrt w * Real.exp (-w) * (CF / w ^ 2)
            ≤ Real.sqrt w * Real.exp (-w) * (CF / w) + Real.sqrt w * Real.exp (-w) * (CF / w) := by
              gcongr
          _ = CK * (Real.sqrt w⁻¹ * Real.exp (-w)) := by rw [← hsqinv]; dsimp only [CK]; ring
      have hb0 := hbK_ub (m : ℝ) (by linarith) w hw
      have hbm := hbK_ub ((m : ℝ) - 1) (by simpa using abs_sub (m : ℝ) 1) w hw
      have hbp := hbK_ub ((m : ℝ) + 1) (by simpa using abs_add_le (m : ℝ) 1) w hw
      have hbd_le : |deriv (Real.besselK (m : ℝ)) w| ≤ Cb * Real.sqrt w⁻¹ * Real.exp (-w) := by
        rw [Real.deriv_besselK_eq_neg_add_div (m : ℝ) hw0, abs_div, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hbm hbp))
          two_pos.le).trans_eq (by ring)
      have hwsq : w * (Real.sqrt w⁻¹ * Real.sqrt w⁻¹) = 1 := by
        rw [Real.mul_self_sqrt (by positivity), mul_inv_cancel₀ hw0.ne']
      dsimp only [W]; refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
      calc ‖laplaceSymmK m w‖ * (w * |deriv (Real.besselK (m : ℝ)) w|) +
            w * ‖deriv (laplaceSymmK m) w‖ * |Real.besselK (m : ℝ) w|
          ≤ (CK * (Real.sqrt w⁻¹ * Real.exp (-w))) * (w * (Cb * Real.sqrt w⁻¹ * Real.exp (-w))) +
              w * (CK * (Real.sqrt w⁻¹ * Real.exp (-w))) * (Cb * Real.sqrt w⁻¹ * Real.exp (-w))
                := by
                gcongr
        _ = 2 * CK * Cb * (w * (Real.sqrt w⁻¹ * Real.sqrt w⁻¹)) * (Real.exp (-w) * Real.exp (-w))
          := by
              ring
        _ = (2 * CK * Cb) * Real.exp (-2 * w) := by
          rw [hwsq, mul_one, ← Real.exp_add]; congr 2; ring
    exact squeeze_zero_norm' hW_bound (by
      simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul (2 * CK * Cb))
  have hW_zero : ∀ w > (0 : ℝ), W w = 0 := fun w hw ↦ by
    have hw₀_eq : w₀ = 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ (hw₀ y hy).symm))
      hW_lim
    rw [hw₀ w hw, hw₀_eq]
  let Q : ℝ → ℂ := fun w ↦ laplaceSymmK m w / (Real.besselK (m : ℝ) w : ℂ)
  have hQ_d : ∀ w > (0 : ℝ), HasDerivAt Q 0 w := fun w hw ↦ by
    have hb_ne : (Real.besselK (m : ℝ) w : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.besselK_pos (m : ℝ) hw).ne'
    refine ((laplaceSymmK_deriv_and_ode m hw).1.div (hbK_d1 w hw) hb_ne).congr_deriv ?_
    have hfact : (w : ℂ) * (deriv (laplaceSymmK m) w * (Real.besselK (m : ℝ) w : ℂ) -
        laplaceSymmK m w * ((deriv (Real.besselK (m : ℝ)) w : ℝ) : ℂ)) = 0 := by
      dsimp only [W] at hW_zero; linear_combination -(hW_zero w hw)
    have hnum := (mul_eq_zero.mp hfact).resolve_left (Complex.ofReal_ne_zero.mpr hw.ne')
    rw [(laplaceSymmK_deriv_and_ode m hw).1.deriv] at hnum; rw [hnum, zero_div]
  obtain ⟨c₀, hc₀⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun w hw ↦ (hQ_d w hw).differentiableAt.differentiableWithinAt) fun w hw ↦ (hQ_d w hw).deriv
  have hc₀_val : c₀ = (Real.sqrt (2 / Real.pi) : ℂ) := by
    have hlim1 : Tendsto (fun w : ℝ ↦ (Real.sqrt (2 / Real.pi) : ℂ) * ((w : ℂ) * laplaceSymm m 0 w))
        atTop (𝓝 (Real.sqrt (2 / Real.pi) : ℂ)) := by
      simpa using (tendsto_mul_laplaceSymm_atTop m).const_mul (Real.sqrt (2 / Real.pi) : ℂ)
    have hlim2 : Tendsto (fun w : ℝ ↦ c₀ * ((Real.sqrt (2 * w / Real.pi) * Real.exp w *
          Real.besselK (m : ℝ) w : ℝ) : ℂ)) atTop (𝓝 c₀) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp
        (tendsto_besselK_asymptotic (m : ℝ))).const_mul c₀
    refine tendsto_nhds_unique hlim2
      (hlim1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun w hw ↦ ?_))
    have hKw : laplaceSymmK m w = c₀ * (Real.besselK (m : ℝ) w : ℂ) := (div_eq_iff
      (Complex.ofReal_ne_zero.mpr (Real.besselK_pos (m : ℝ) hw).ne')).mp (hc₀ w hw)
    have hex_w : Complex.exp (w : ℂ) * Complex.exp (-(w : ℂ)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsq_eq : (Real.sqrt (2 * w / Real.pi) : ℂ) * (Real.sqrt w : ℂ) =
        (Real.sqrt (2 / Real.pi) : ℂ) * (w : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show 2 * w / Real.pi =
        (2 / Real.pi) * w by ring, Real.sqrt_mul (by positivity), mul_assoc,
          Real.mul_self_sqrt hw.le]
    calc (Real.sqrt (2 / Real.pi) : ℂ) * ((w : ℂ) * laplaceSymm m 0 w)
        = (Real.sqrt (2 * w / Real.pi) : ℂ) * (Real.sqrt w : ℂ) *
            (Complex.exp (w : ℂ) * Complex.exp (-(w : ℂ))) * laplaceSymm m 0 w := by
          rw [hsq_eq, hex_w, mul_one, mul_assoc]
      _ = (Real.sqrt (2 * w / Real.pi) : ℂ) * Complex.exp (w : ℂ) * laplaceSymmK m w := by
          dsimp only [laplaceSymmK]; ring
      _ = c₀ * ((Real.sqrt (2 * w / Real.pi) * Real.exp w * Real.besselK (m : ℝ) w : ℝ) : ℂ) := by
          rw [hKw]; push_cast; ring
  have hKz : laplaceSymmK m z = (Real.sqrt (2 / Real.pi) : ℂ) * (Real.besselK (m : ℝ) z : ℂ) := by
    simpa [hc₀_val] using (div_eq_iff
      (Complex.ofReal_ne_zero.mpr (Real.besselK_pos (m : ℝ) hz).ne')).mp (hc₀ z hz)
  have heq_int : ∫ t in Ioi (0 : ℝ),
      Hypergeometric.symmGaussSlit m (-(t : ℂ) / 2) * Complex.exp (-((z * t : ℝ) : ℂ)) =
      laplaceSymm m 0 z :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp [Complex.ofReal_mul]
  have hex : Complex.exp (z : ℂ) * Complex.exp (-(z : ℂ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsq : (Real.sqrt z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hz).ne'
  have hFz : laplaceSymm m 0 z = (Real.sqrt z : ℂ)⁻¹ * Complex.exp (z : ℂ) * laplaceSymmK m z := by
    dsimp only [laplaceSymmK]
    calc laplaceSymm m 0 z = ((Real.sqrt z : ℂ)⁻¹ * (Real.sqrt z : ℂ)) *
          (Complex.exp (z : ℂ) * Complex.exp (-(z : ℂ))) * laplaceSymm m 0 z := by
          rw [inv_mul_cancel₀ hsq, hex, one_mul, one_mul]
      _ = _ := by ring
  rw [heq_int, hFz, hKz, show 2 / (Real.pi * z) = (2 / Real.pi) * z⁻¹ by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_inv]
  push_cast; ring

end Papers.arxiv_2203_13142

end
