module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Holroyd, Nalini Joshi, "On the
   Perturbed Second Painlev\'{e} Equation", arXiv:2209.01523, https://arxiv.org/abs/2209.01523,
   DOI: https://doi.org/10.1088/1751-8121/acb115. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2209_01523.Defs
public import PaperLib.Analysis.ODE.IrregularSingularSector
public import PaperLib.Analysis.ODE.IrregularSingularSharpness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boutroux Transformation, Formal Series, and Electro-Diffusion System

Sectorial pullback equivalence for the Boutroux transformation, formal asymptotic series
cancellation and shifted irregular-singular ODE formulation, negative-real-axis Boutroux formal
series bounds, and Appendix A electro-diffusion reduction for Holroyd and Joshi
(`arXiv:2209.01523v1`), *On the Perturbed Second Painlevé Equation*, under standard Lean axioms
(Definition 3.1, Proposition 3.2, Eqs. (3.1)–(3.3), Appendix A, `main.tex:173-239, 471-515`).
-/

public section

open Filter Finset Set
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2209_01523

/-! ### 1. Boutroux Sector Pullback and ODE Equivalence -/

section BoutrouxPullback

/-- Inverse Boutroux coordinate $x(z) = \left(\frac{\mu + 2}{2} z\right)^{2 / (\mu + 2)}$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxXFromZ (θ₀ : ℝ) (μ : ℕ) (z : ℂ) : ℂ :=
  sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2)) ((((μ : ℂ) + 2) / 2) * z)

theorem boutrouxXFromZ_def (θ₀ : ℝ) (μ : ℕ) : boutrouxXFromZ θ₀ μ = fun z ↦
    sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2)) ((((μ : ℂ) + 2) / 2) * z) := by
  rfl

@[simp]
theorem boutrouxXFromZ_apply (θ₀ : ℝ) (μ : ℕ) (z : ℂ) : boutrouxXFromZ θ₀ μ z =
    sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2)) ((((μ : ℂ) + 2) / 2) * z) := by
  rfl

theorem boutrouxUFromY_eq (θ₀ : ℝ) (μ : ℕ) (y : ℂ → ℂ) (z : ℂ) : boutrouxUFromY θ₀ μ y z =
    y (boutrouxXFromZ θ₀ μ z) / sectorBranchPow θ₀ ((μ : ℝ) / 2) (boutrouxXFromZ θ₀ μ z) := by
  rw [boutrouxUFromY_apply, boutrouxXFromZ_apply]

private lemma norm_exp_neg_ofReal_mul_I (θ : ℝ) :
    ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ = 1 := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma mul_sectorBranchPow_of_ne_zero (θ₀ α : ℝ) {x : ℂ} (hx : x ≠ 0) :
    x * sectorBranchPow θ₀ α x = sectorBranchPow θ₀ (α + 1) x := by
  set w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
  have hw : w ≠ 0 := mul_ne_zero hx (Complex.exp_ne_zero _)
  have hx_eq : x = w * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
    dsimp only [w]; rw [mul_assoc, ← Complex.exp_add]; simp
  have hexp : Complex.exp ((θ₀ : ℂ) * Complex.I) *
      Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((α + 1) * θ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hpow : w * w ^ (α : ℂ) = w ^ ((α + 1 : ℝ) : ℂ) := by
    rw [show ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 by push_cast; ring,
      Complex.cpow_add _ _ hw, Complex.cpow_one, mul_comm]
  rw [sectorBranchPow_apply, sectorBranchPow_apply]
  calc x * (Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) * w ^ (α : ℂ))
      = (w * Complex.exp ((θ₀ : ℂ) * Complex.I)) *
          (Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I) * w ^ (α : ℂ)) := by rw [← hx_eq]
    _ = (Complex.exp ((θ₀ : ℂ) * Complex.I) * Complex.exp (((α * θ₀ : ℝ) : ℂ) * Complex.I)) *
          (w * w ^ (α : ℂ)) := by ring
    _ = Complex.exp ((((α + 1) * θ₀ : ℝ) : ℂ) * Complex.I) * w ^ ((α + 1 : ℝ) : ℂ) := by
        rw [hexp, hpow]

theorem mul_sectorBranchPow {θ₀ : ℝ} (α : ℝ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    x * sectorBranchPow θ₀ α x = sectorBranchPow θ₀ (α + 1) x :=
  mul_sectorBranchPow_of_ne_zero θ₀ α (Complex.ne_zero_of_mem_rotatedOpenSector hx)

theorem boutrouxZ_eq_mul (θ₀ : ℝ) (μ : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    boutrouxZ θ₀ μ x = (2 / ((μ : ℂ) + 2)) * x * sectorBranchPow θ₀ ((μ : ℝ) / 2) x := by
  rw [boutrouxZ_apply, mul_assoc, mul_sectorBranchPow ((μ : ℝ) / 2) hx,
    show (μ : ℝ) / 2 + 1 = ((μ : ℝ) + 2) / 2 by ring]

theorem boutrouxZ_ne_zero (θ₀ : ℝ) (μ : ℕ) {x : ℂ} (hx : x ≠ 0) : boutrouxZ θ₀ μ x ≠ 0 := by
  have hden : (2 : ℂ) / ((μ : ℂ) + 2) ≠ 0 :=
    div_ne_zero two_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne')
  rw [boutrouxZ_apply]
  exact mul_ne_zero hden (sectorBranchPow_ne_zero θ₀ (((μ : ℝ) + 2) / 2) hx)

theorem boutrouxXFromZ_ne_zero (θ₀ : ℝ) (μ : ℕ) {z : ℂ} (hz : z ≠ 0) :
    boutrouxXFromZ θ₀ μ z ≠ 0 := by
  have hden : (((μ : ℂ) + 2) / 2) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne') two_ne_zero
  rw [boutrouxXFromZ_apply]
  exact sectorBranchPow_ne_zero _ _ (mul_ne_zero hden hz)

theorem norm_boutrouxZ (θ₀ : ℝ) (μ : ℕ) {x : ℂ} (hx : x ≠ 0) :
    ‖boutrouxZ θ₀ μ x‖ = (2 / ((μ : ℝ) + 2)) * ‖x‖ ^ (((μ : ℝ) + 2) / 2) := by
  have hpos : (0 : ℝ) ≤ 2 / ((μ : ℝ) + 2) := by positivity
  rw [boutrouxZ_apply, norm_mul, norm_sectorBranchPow_of_ne_zero θ₀ _ hx,
    show (2 : ℂ) / ((μ : ℂ) + 2) = ((2 / ((μ : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg hpos]

private lemma sectorBranchPow_rot_eq (θ₀ α : ℝ) {x : ℂ} (hx : x ≠ 0) :
    sectorBranchPow θ₀ α x * Complex.exp (-(((α * θ₀ : ℝ) : ℂ) * Complex.I)) =
      ((‖x‖ ^ α : ℝ) : ℂ) *
        Complex.exp (((α * (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg : ℝ) : ℂ) *
          Complex.I) := by
  set w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
  have hw : w ≠ 0 := mul_ne_zero hx (Complex.exp_ne_zero _)
  have hw_norm : ‖w‖ = ‖x‖ := by
    dsimp only [w]; rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  have hlog : Complex.log w * (α : ℂ) =
      ((Real.log ‖w‖ * α : ℝ) : ℂ) + ((α * w.arg : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
    push_cast; ring
  have hcpow : w ^ (α : ℂ) = ((‖x‖ ^ α : ℝ) : ℂ) *
      Complex.exp (((α * w.arg : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero hw, hlog, Complex.exp_add, ← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr hw) α, hw_norm]
  rw [sectorBranchPow_apply, mul_assoc, mul_comm (w ^ (α : ℂ)), ← mul_assoc, ← Complex.exp_add,
    show (((α * θ₀ : ℝ) : ℂ) * Complex.I) + -(((α * θ₀ : ℝ) : ℂ) * Complex.I) = 0 by ring,
    Complex.exp_zero, one_mul]
  exact hcpow

private lemma arg_ofReal_mul_exp_mul_I {r ang : ℝ} (hr : 0 < r) (h1 : -Real.pi < ang)
    (h2 : ang ≤ Real.pi) :
    (((r : ℝ) : ℂ) * Complex.exp ((ang : ℂ) * Complex.I)).arg = ang := by
  rw [Complex.arg_real_mul _ hr, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

private lemma exp_mul_I_mem_closedSector {ω s : ℝ} (hs : |s| ≤ ω) :
    Complex.exp ((s : ℂ) * Complex.I) ∈ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff]; right
  rcases lt_or_ge ω Real.pi with hω | hω
  · have h := abs_lt.mp (hs.trans_lt hω)
    rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩]
    exact hs
  · exact (Complex.abs_arg_le_pi _).trans hω

private lemma ofReal_mul_mem_closedSector {ω t : ℝ} (ht : 0 ≤ t) {z : ℂ}
    (hz : z ∈ Complex.closedSector ω) : (t : ℂ) * z ∈ Complex.closedSector ω := by
  rw [Complex.mem_closedSector_iff] at hz ⊢
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · left; simp
  · rcases hz with rfl | harg
    · left; simp
    · right; rwa [Complex.arg_real_mul z ht_pos]

private lemma sectorBranchPow_mem_rotatedOpenSector {θ₀ δ α : ℝ} (hα : 0 < α) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ δ) :
    sectorBranchPow θ₀ α x ∈ Complex.rotatedOpenSector (α * θ₀) (α * δ) := by
  have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx
  have harg : |(x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg| < δ := by
    simpa only [neg_mul] using (Complex.mem_rotatedOpenSector_iff.mp hx).2
  have hmul_arg : |α * (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg| < α * δ := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_lt_mul_of_pos_left harg hα
  rw [← Complex.mul_exp_neg_mem_openSector_iff, neg_mul, sectorBranchPow_rot_eq θ₀ α hx0]
  exact (Complex.ofReal_mul_mem_openSector_iff
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) α)).mpr
      (Complex.exp_mul_I_mem_openSector hmul_arg)

theorem boutrouxZ_mem_rotatedOpenSector {θ₀ δ : ℝ} (μ : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ δ) :
    boutrouxZ θ₀ μ x ∈
      Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ) := by
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hc : (0 : ℝ) < 2 / ((μ : ℝ) + 2) := by positivity
  have hsec := sectorBranchPow_mem_rotatedOpenSector hα hx
  rw [← Complex.mul_exp_neg_mem_openSector_iff, boutrouxZ_apply,
    show (2 : ℂ) / ((μ : ℂ) + 2) = ((2 / ((μ : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring,
    mul_assoc, Complex.ofReal_mul_mem_openSector_iff hc]
  exact Complex.mul_exp_neg_mem_openSector_iff.mpr hsec

theorem boutrouxZ_mem_rotatedClosedSector {θ₀ δ : ℝ} (μ : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedClosedSector θ₀ δ) (hx0 : x ≠ 0) :
    boutrouxZ θ₀ μ x ∈
      Complex.rotatedClosedSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ) := by
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hc : (0 : ℝ) < 2 / ((μ : ℝ) + 2) := by positivity
  have harg : |(x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg| ≤ δ := by
    simpa only [neg_mul] using (Complex.mem_rotatedClosedSector_iff.mp hx).resolve_left hx0
  have hmul_arg : |(((μ : ℝ) + 2) / 2) * (x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg| ≤
      ((μ : ℝ) + 2) / 2 * δ := by
    rw [abs_mul, abs_of_pos hα]
    exact mul_le_mul_of_nonneg_left harg hα.le
  rw [← Complex.mul_exp_neg_mem_closedSector_iff, boutrouxZ_apply,
    show (2 : ℂ) / ((μ : ℂ) + 2) = ((2 / ((μ : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring,
    mul_assoc, neg_mul, sectorBranchPow_rot_eq θ₀ _ hx0]
  exact ofReal_mul_mem_closedSector hc.le (ofReal_mul_mem_closedSector
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) _).le (exp_mul_I_mem_closedSector hmul_arg))

theorem boutrouxXFromZ_mem_rotatedOpenSector {θ₀ δ : ℝ} (μ : ℕ) {z : ℂ}
    (hz : z ∈ Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ)) :
    boutrouxXFromZ θ₀ μ z ∈ Complex.rotatedOpenSector θ₀ δ := by
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hc : (0 : ℝ) < 2 / ((μ : ℝ) + 2) := by positivity
  have hz' : ((((μ : ℂ) + 2) / 2) * z) ∈
      Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ) := by
    rw [← Complex.mul_exp_neg_mem_openSector_iff,
      show ((((μ : ℂ) + 2) / 2) * z) = ((((μ : ℝ) + 2) / 2 : ℝ) : ℂ) * z by push_cast; ring,
      mul_assoc, Complex.ofReal_mul_mem_openSector_iff hα]
    exact Complex.mul_exp_neg_mem_openSector_iff.mpr hz
  have hsec := sectorBranchPow_mem_rotatedOpenSector hc hz'
  rw [show (2 / ((μ : ℝ) + 2)) * (((μ : ℝ) + 2) / 2 * θ₀) = θ₀ by field_simp [hα.ne'],
    show (2 / ((μ : ℝ) + 2)) * (((μ : ℝ) + 2) / 2 * δ) = δ by field_simp [hα.ne']] at hsec
  exact hsec

private lemma sectorBranchPow_inv_sectorBranchPow {θ₀ α : ℝ} (hα : 0 < α) {x : ℂ} (hx0 : x ≠ 0)
    (harg : α * |(x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg| < Real.pi) :
    sectorBranchPow (α * θ₀) α⁻¹ (sectorBranchPow θ₀ α x) = x := by
  set w : ℂ := x * Complex.exp (-((θ₀ : ℂ) * Complex.I))
  have hw : w ≠ 0 := mul_ne_zero hx0 (Complex.exp_ne_zero _)
  set y : ℂ := sectorBranchPow θ₀ α x
  have hy0 : y ≠ 0 := sectorBranchPow_ne_zero θ₀ α hx0
  have hy_rot : y * Complex.exp (-(((α * θ₀ : ℝ) : ℂ) * Complex.I)) =
      ((‖x‖ ^ α : ℝ) : ℂ) * Complex.exp (((α * w.arg : ℝ) : ℂ) * Complex.I) :=
    sectorBranchPow_rot_eq θ₀ α hx0
  have hr_pos : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.mpr hx0) α
  have hang : |α * w.arg| < Real.pi := by rwa [abs_mul, abs_of_pos hα]
  have hang_lt := abs_lt.mp hang
  have hy_arg : (y * Complex.exp (-(((α * θ₀ : ℝ) : ℂ) * Complex.I))).arg = α * w.arg := by
    rw [hy_rot]; exact arg_ofReal_mul_exp_mul_I hr_pos hang_lt.1 hang_lt.2.le
  have hw_norm : ‖w‖ = ‖x‖ := by
    dsimp only [w]; rw [norm_mul, norm_exp_neg_ofReal_mul_I, mul_one]
  have hy_norm : ‖y‖ = ‖x‖ ^ α := norm_sectorBranchPow_of_ne_zero θ₀ α hx0
  have hrot := sectorBranchPow_rot_eq (α * θ₀) α⁻¹ hy0
  rw [hy_arg, hy_norm, ← Real.rpow_mul (norm_nonneg x), mul_inv_cancel₀ hα.ne', Real.rpow_one,
    show α⁻¹ * (α * w.arg) = w.arg by field_simp [hα.ne'], ← hw_norm,
    Complex.norm_mul_exp_arg_mul_I w] at hrot
  have hrot2 : sectorBranchPow (α * θ₀) α⁻¹ y * Complex.exp (-((θ₀ : ℂ) * Complex.I)) = w := by
    rwa [show α⁻¹ * (α * θ₀) = θ₀ by field_simp [hα.ne']] at hrot
  calc sectorBranchPow (α * θ₀) α⁻¹ y
      = (sectorBranchPow (α * θ₀) α⁻¹ y * Complex.exp (-((θ₀ : ℂ) * Complex.I))) *
          Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          rw [mul_assoc, ← Complex.exp_add]; simp
    _ = w * Complex.exp ((θ₀ : ℂ) * Complex.I) := by rw [hrot2]
    _ = x := by dsimp only [w]; rw [mul_assoc, ← Complex.exp_add]; simp

theorem boutrouxXFromZ_boutrouxZ {θ₀ δ : ℝ} (μ : ℕ) (hδ : ((μ : ℝ) + 2) / 2 * δ ≤ Real.pi)
    {x : ℂ} (hx : x ∈ Complex.rotatedOpenSector θ₀ δ) :
    boutrouxXFromZ θ₀ μ (boutrouxZ θ₀ μ x) = x := by
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx
  have hmul : (((μ : ℂ) + 2) / 2) * boutrouxZ θ₀ μ x =
      sectorBranchPow θ₀ (((μ : ℝ) + 2) / 2) x := by
    rw [boutrouxZ_apply, ← mul_assoc,
      show (((μ : ℂ) + 2) / 2) * (2 / ((μ : ℂ) + 2)) = 1 by field_simp [hden], one_mul]
  have harg : ((μ : ℝ) + 2) / 2 * |(x * Complex.exp (-((θ₀ : ℂ) * Complex.I))).arg| < Real.pi :=
    (mul_lt_mul_of_pos_left
      (by simpa only [neg_mul] using (Complex.mem_rotatedOpenSector_iff.mp hx).2) hα).trans_le hδ
  rw [boutrouxXFromZ_apply, hmul,
    show 2 / ((μ : ℝ) + 2) = (((μ : ℝ) + 2) / 2)⁻¹ by field_simp [hα.ne']]
  exact sectorBranchPow_inv_sectorBranchPow hα hx0 harg

theorem boutrouxZ_boutrouxXFromZ {θ₀ δ : ℝ} (μ : ℕ) (hδ : ((μ : ℝ) + 2) / 2 * δ ≤ Real.pi)
    {z : ℂ}
    (hz : z ∈ Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ)) :
    boutrouxZ θ₀ μ (boutrouxXFromZ θ₀ μ z) = z := by
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hc : (0 : ℝ) < 2 / ((μ : ℝ) + 2) := by positivity
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  set w : ℂ := (((μ : ℂ) + 2) / 2) * z
  have hw_mem : w ∈ Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀)
      (((μ : ℝ) + 2) / 2 * δ) := by
    dsimp only [w]
    rw [← Complex.mul_exp_neg_mem_openSector_iff,
      show (((μ : ℂ) + 2) / 2) * z = ((((μ : ℝ) + 2) / 2 : ℝ) : ℂ) * z by push_cast; ring,
      mul_assoc, Complex.ofReal_mul_mem_openSector_iff hα]
    exact Complex.mul_exp_neg_mem_openSector_iff.mpr hz
  have hw0 := Complex.ne_zero_of_mem_rotatedOpenSector hw_mem
  have harg_w : |(w * Complex.exp (-(((((μ : ℝ) + 2) / 2 * θ₀ : ℝ) : ℂ) * Complex.I))).arg| <
      ((μ : ℝ) + 2) / 2 * δ := by
    simpa only [neg_mul] using (Complex.mem_rotatedOpenSector_iff.mp hw_mem).2
  have hδ0 : 0 < δ := by
    have hmul0 : 0 < ((μ : ℝ) + 2) / 2 * δ := (abs_nonneg _).trans_lt harg_w
    exact (mul_pos_iff_of_pos_left hα).mp hmul0
  have harg : (2 / ((μ : ℝ) + 2)) *
      |(w * Complex.exp (-(((((μ : ℝ) + 2) / 2 * θ₀ : ℝ) : ℂ) * Complex.I))).arg| < Real.pi := by
    have hlt := mul_lt_mul_of_pos_left harg_w hc
    rw [show 2 / ((μ : ℝ) + 2) * (((μ : ℝ) + 2) / 2 * δ) = δ by field_simp [hα.ne']] at hlt
    exact hlt.trans_le (le_trans (le_mul_of_one_le_left hδ0.le
      (by linarith [Nat.cast_nonneg (α := ℝ) μ])) hδ)
  have hinv := sectorBranchPow_inv_sectorBranchPow hc hw0 harg
  rw [show (2 / ((μ : ℝ) + 2)) * (((μ : ℝ) + 2) / 2 * θ₀) = θ₀ by field_simp [hα.ne'],
    show (2 / ((μ : ℝ) + 2))⁻¹ = ((μ : ℝ) + 2) / 2 by field_simp [hα.ne']] at hinv
  rw [boutrouxZ_apply, boutrouxXFromZ_apply]
  change 2 / ((μ : ℂ) + 2) * sectorBranchPow θ₀ (((μ : ℝ) + 2) / 2)
      (sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2)) w) = z
  rw [hinv]; dsimp only [w]; rw [← mul_assoc]; field_simp [hden]

theorem hasDerivAt_boutrouxXFromZ {θ₀ δ : ℝ} (μ : ℕ) (hδ : ((μ : ℝ) + 2) / 2 * δ ≤ Real.pi)
    {z : ℂ}
    (hz : z ∈ Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ)) :
    HasDerivAt (boutrouxXFromZ θ₀ μ)
      (sectorBranchPow θ₀ ((μ : ℝ) / 2) (boutrouxXFromZ θ₀ μ z))⁻¹ z := by
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hδ0 : 0 < δ := by
    have hmul0 : 0 < ((μ : ℝ) + 2) / 2 * δ :=
      (abs_nonneg _).trans_lt (Complex.mem_rotatedOpenSector_iff.mp hz).2
    exact (mul_pos_iff_of_pos_left hα).mp hmul0
  have hw_mem : (((μ : ℂ) + 2) / 2 * z) ∈
      Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) Real.pi := by
    refine Complex.rotatedOpenSector_mono hδ ?_
    rw [← Complex.mul_exp_neg_mem_openSector_iff,
      show (((μ : ℂ) + 2) / 2) * z = ((((μ : ℝ) + 2) / 2 : ℝ) : ℂ) * z by push_cast; ring,
      mul_assoc, Complex.ofReal_mul_mem_openSector_iff hα]
    exact Complex.mul_exp_neg_mem_openSector_iff.mpr hz
  have hlin : HasDerivAt (fun w : ℂ ↦ (((μ : ℂ) + 2) / 2) * w) (((μ : ℂ) + 2) / 2) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (((μ : ℂ) + 2) / 2)
  have hx_diff : DifferentiableAt ℂ (boutrouxXFromZ θ₀ μ) z := by
    change DifferentiableAt ℂ (fun w ↦
      sectorBranchPow (((μ : ℝ) + 2) / 2 * θ₀) (2 / ((μ : ℝ) + 2))
        ((((μ : ℂ) + 2) / 2) * w)) z
    exact ((hasDerivAt_sectorBranchPow (2 / ((μ : ℝ) + 2)) hw_mem).comp z hlin).differentiableAt
  set x : ℂ := boutrouxXFromZ θ₀ μ z
  have hx_mem : x ∈ Complex.rotatedOpenSector θ₀ δ := boutrouxXFromZ_mem_rotatedOpenSector μ hz
  have hδ_pi : δ ≤ Real.pi := by nlinarith [Nat.cast_nonneg (α := ℝ) μ]
  have hz_deriv : HasDerivAt (boutrouxZ θ₀ μ) (sectorBranchPow θ₀ ((μ : ℝ) / 2) x) x :=
    hasDerivAt_boutrouxZ μ (Complex.rotatedOpenSector_mono hδ_pi hx_mem)
  have hcomp : HasDerivAt (fun w ↦ boutrouxZ θ₀ μ (boutrouxXFromZ θ₀ μ w))
      (sectorBranchPow θ₀ ((μ : ℝ) / 2) x * deriv (boutrouxXFromZ θ₀ μ) z) z :=
    hz_deriv.comp z hx_diff.hasDerivAt
  have hev : (fun w ↦ boutrouxZ θ₀ μ (boutrouxXFromZ θ₀ μ w)) =ᶠ[𝓝 z] id := by
    filter_upwards [(Complex.isOpen_rotatedOpenSector _ _).mem_nhds hz] with w hw
    exact boutrouxZ_boutrouxXFromZ μ hδ hw
  have hid : HasDerivAt (fun w ↦ boutrouxZ θ₀ μ (boutrouxXFromZ θ₀ μ w)) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq hev
  have hmul1 : sectorBranchPow θ₀ ((μ : ℝ) / 2) x * deriv (boutrouxXFromZ θ₀ μ) z = 1 :=
    hcomp.unique hid
  have hd_eq : deriv (boutrouxXFromZ θ₀ μ) z = (sectorBranchPow θ₀ ((μ : ℝ) / 2) x)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul1
  exact hd_eq ▸ hx_diff.hasDerivAt

private lemma sectorBranchPow_half_sub_one {θ₀ : ℝ} (μ : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    sectorBranchPow θ₀ ((μ : ℝ) / 2 - 1) x = sectorBranchPow θ₀ ((μ : ℝ) / 2) x / x := by
  have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx
  have h := mul_sectorBranchPow ((μ : ℝ) / 2 - 1) hx
  rw [show (μ : ℝ) / 2 - 1 + 1 = (μ : ℝ) / 2 by ring] at h
  exact eq_div_of_mul_eq hx0 (by rw [mul_comm, h])

private lemma sectorBranchPow_half_sub_two {θ₀ : ℝ} (μ : ℕ) {x : ℂ}
    (hx : x ∈ Complex.rotatedOpenSector θ₀ Real.pi) :
    sectorBranchPow θ₀ ((μ : ℝ) / 2 - 2) x = sectorBranchPow θ₀ ((μ : ℝ) / 2) x / x ^ 2 := by
  have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx
  have h := mul_sectorBranchPow ((μ : ℝ) / 2 - 2) hx
  rw [show (μ : ℝ) / 2 - 2 + 1 = (μ : ℝ) / 2 - 1 by ring, sectorBranchPow_half_sub_one μ hx] at h
  have h1 : sectorBranchPow θ₀ ((μ : ℝ) / 2 - 2) x =
      (sectorBranchPow θ₀ ((μ : ℝ) / 2) x / x) / x :=
    eq_div_of_mul_eq hx0 (by rw [mul_comm, h])
  rw [h1, div_div, ← sq]

theorem isComplexPainleveIIMuOn_boutrouxYFromU {θ₀ : ℝ} {μ : ℕ} {u : ℂ → ℂ} {U V : Set ℂ}
    (hu : IsBoutrouxSolOn μ u V) (hU : IsOpen U) (hU_sub : U ⊆ Complex.rotatedOpenSector θ₀ Real.pi)
    (hmap : ∀ x ∈ U, boutrouxZ θ₀ μ x ∈ V) :
    IsComplexPainleveIIMuOn μ (boutrouxYFromU θ₀ μ u) U := by
  rw [isBoutrouxSolOn_iff] at hu
  rcases hu with ⟨hV, _, hu_diff, hu_ode⟩
  rw [isComplexPainleveIIMuOn_iff]
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  let P : ℂ → ℂ := sectorBranchPow θ₀ ((μ : ℝ) / 2)
  let Q : ℂ → ℂ := sectorBranchPow θ₀ ((μ : ℝ) / 2 - 1)
  have hP_deriv : ∀ x ∈ U, HasDerivAt P (((μ : ℂ) / 2) * Q x) x := fun x hx ↦ by
    simpa [P, Q] using hasDerivAt_sectorBranchPow ((μ : ℝ) / 2) (hU_sub hx)
  have hQ_deriv : ∀ x ∈ U, HasDerivAt Q (((μ : ℂ) / 2 - 1) *
      sectorBranchPow θ₀ ((μ : ℝ) / 2 - 2) x) x := fun x hx ↦ by
    rw [show (μ : ℝ) / 2 - 2 = (μ : ℝ) / 2 - 1 - 1 by ring]
    exact (hasDerivAt_sectorBranchPow ((μ : ℝ) / 2 - 1) (hU_sub hx)).congr_deriv
      (by push_cast; ring)
  have hz_deriv : ∀ x ∈ U, HasDerivAt (boutrouxZ θ₀ μ) (P x) x := fun x hx ↦
    hasDerivAt_boutrouxZ μ (hU_sub hx)
  have hy_deriv : ∀ x ∈ U, HasDerivAt (boutrouxYFromU θ₀ μ u)
      (((μ : ℂ) / 2) * Q x * u (boutrouxZ θ₀ μ x) +
        P x ^ 2 * deriv u (boutrouxZ θ₀ μ x)) x := fun x hx ↦ by
    have huz := ((hu_diff.differentiableAt (hV.mem_nhds (hmap x hx))).hasDerivAt).comp x
      (hz_deriv x hx)
    have hfun : boutrouxYFromU θ₀ μ u = fun w ↦ P w * u (boutrouxZ θ₀ μ w) :=
      funext (boutrouxYFromU_apply θ₀ μ u)
    rw [hfun]
    refine ((hP_deriv x hx).mul huz).congr_deriv ?_
    dsimp only [Function.comp_apply]
    ring
  refine ⟨hU, fun x hx ↦ (hy_deriv x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  have hx_sec := hU_sub hx
  have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx_sec
  have hp0 : P x ≠ 0 := sectorBranchPow_ne_zero θ₀ ((μ : ℝ) / 2) hx0
  have hQ_eq : Q x = P x / x := sectorBranchPow_half_sub_one μ hx_sec
  have hQ2_eq : sectorBranchPow θ₀ ((μ : ℝ) / 2 - 2) x = P x / x ^ 2 :=
    sectorBranchPow_half_sub_two μ hx_sec
  have hP2_eq : P x ^ 2 = x ^ μ := sq_sectorBranchPow_div_two θ₀ μ x
  have hz_eq : boutrouxZ θ₀ μ x = (2 / ((μ : ℂ) + 2)) * x * P x := boutrouxZ_eq_mul θ₀ μ hx_sec
  have hev : deriv (boutrouxYFromU θ₀ μ u) =ᶠ[𝓝 x]
      fun t ↦ ((μ : ℂ) / 2) * Q t * u (boutrouxZ θ₀ μ t) +
        P t ^ 2 * deriv u (boutrouxZ θ₀ μ t) := by
    filter_upwards [hU.mem_nhds hx] with t ht using (hy_deriv t ht).deriv
  have hd_u : HasDerivAt u (deriv u (boutrouxZ θ₀ μ x)) (boutrouxZ θ₀ μ x) :=
    (hu_diff.differentiableAt (hV.mem_nhds (hmap x hx))).hasDerivAt
  have hd_du : HasDerivAt (deriv u) (deriv (deriv u) (boutrouxZ θ₀ μ x))
      (boutrouxZ θ₀ μ x) :=
    ((hu_diff.deriv hV).differentiableAt (hV.mem_nhds (hmap x hx))).hasDerivAt
  have hd1 : HasDerivAt (fun t ↦ ((μ : ℂ) / 2) * Q t * u (boutrouxZ θ₀ μ t))
      (((μ : ℂ) / 2) * (((μ : ℂ) / 2 - 1) * sectorBranchPow θ₀ ((μ : ℝ) / 2 - 2) x) *
          u (boutrouxZ θ₀ μ x) +
        ((μ : ℂ) / 2) * Q x * (deriv u (boutrouxZ θ₀ μ x) * P x)) x :=
    (((hQ_deriv x hx).const_mul ((μ : ℂ) / 2)).mul (hd_u.comp x (hz_deriv x hx))).congr_deriv
      (by dsimp only [Function.comp_apply])
  have hd2 : HasDerivAt (fun t ↦ P t ^ 2 * deriv u (boutrouxZ θ₀ μ t))
      ((2 * P x * (((μ : ℂ) / 2) * Q x)) * deriv u (boutrouxZ θ₀ μ x) +
        P x ^ 2 * (deriv (deriv u) (boutrouxZ θ₀ μ x) * P x)) x :=
    (((hP_deriv x hx).pow 2).mul (hd_du.comp x (hz_deriv x hx))).congr_deriv
      (by dsimp only [Function.comp_apply, Pi.pow_apply]; ring)
  have hd12 : HasDerivAt (fun t ↦ ((μ : ℂ) / 2) * Q t * u (boutrouxZ θ₀ μ t) +
      P t ^ 2 * deriv u (boutrouxZ θ₀ μ t))
      ((((μ : ℂ) / 2) * (((μ : ℂ) / 2 - 1) * sectorBranchPow θ₀ ((μ : ℝ) / 2 - 2) x) *
          u (boutrouxZ θ₀ μ x) +
        ((μ : ℂ) / 2) * Q x * (deriv u (boutrouxZ θ₀ μ x) * P x)) +
        ((2 * P x * (((μ : ℂ) / 2) * Q x)) * deriv u (boutrouxZ θ₀ μ x) +
          P x ^ 2 * (deriv (deriv u) (boutrouxZ θ₀ μ x) * P x))) x :=
    hd1.add hd2
  rw [hev.deriv_eq, hd12.deriv, hu_ode (boutrouxZ θ₀ μ x) (hmap x hx),
    boutrouxYFromU_apply, hQ_eq, hQ2_eq, hz_eq, ← hP2_eq]
  field_simp [hden, hx0, hp0]
  ring

theorem isBoutrouxSolOn_boutrouxUFromY {θ₀ δ : ℝ} (μ : ℕ)
    (hδ : ((μ : ℝ) + 2) / 2 * δ ≤ Real.pi) {y : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V)
    (hV_sub : V ⊆ Complex.rotatedOpenSector (((μ : ℝ) + 2) / 2 * θ₀) (((μ : ℝ) + 2) / 2 * δ))
    (hy : IsComplexPainleveIIMuOn μ y U) (hmap : ∀ z ∈ V, boutrouxXFromZ θ₀ μ z ∈ U) :
    IsBoutrouxSolOn μ (boutrouxUFromY θ₀ μ y) V := by
  rw [isComplexPainleveIIMuOn_iff] at hy
  rcases hy with ⟨hU, hy_diff, hy_ode⟩
  rw [isBoutrouxSolOn_iff]
  have hα : (0 : ℝ) < ((μ : ℝ) + 2) / 2 := by positivity
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  let x : ℂ → ℂ := boutrouxXFromZ θ₀ μ
  let p : ℂ → ℂ := fun z ↦ sectorBranchPow θ₀ ((μ : ℝ) / 2) (x z)
  have hx_deriv : ∀ z ∈ V, HasDerivAt x (p z)⁻¹ z := fun z hz ↦
    hasDerivAt_boutrouxXFromZ μ hδ (hV_sub hz)
  have hp_deriv : ∀ z ∈ V, HasDerivAt p (((μ : ℂ) / ((μ : ℂ) + 2)) * (p z / z)) z := fun z hz ↦ by
    have hz_sec := hV_sub hz
    have hδ0 : 0 < δ := by
      have hmul0 : 0 < ((μ : ℝ) + 2) / 2 * δ :=
        (abs_nonneg _).trans_lt (Complex.mem_rotatedOpenSector_iff.mp hz_sec).2
      exact (mul_pos_iff_of_pos_left hα).mp hmul0
    have hδ_pi : δ ≤ Real.pi := by nlinarith [Nat.cast_nonneg (α := ℝ) μ]
    have hx_sec := boutrouxXFromZ_mem_rotatedOpenSector μ hz_sec
    have hx_pi := Complex.rotatedOpenSector_mono hδ_pi hx_sec
    have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx_sec
    have hp0 : p z ≠ 0 := sectorBranchPow_ne_zero θ₀ ((μ : ℝ) / 2) hx0
    have hP := hasDerivAt_sectorBranchPow ((μ : ℝ) / 2) hx_pi
    refine (hP.comp z (hx_deriv z hz)).congr_deriv ?_
    rw [sectorBranchPow_half_sub_one μ hx_pi]
    have hz_eq := boutrouxZ_boutrouxXFromZ μ hδ hz_sec
    rw [boutrouxZ_eq_mul θ₀ μ hx_pi] at hz_eq
    have hz_eq' : z = (2 / ((μ : ℂ) + 2)) * x z * p z := hz_eq.symm
    rw [show (((μ : ℝ) / 2 : ℝ) : ℂ) = (μ : ℂ) / 2 by push_cast; ring]
    change (((μ : ℂ) / 2) * (p z / x z)) * (p z)⁻¹ = ((μ : ℂ) / ((μ : ℂ) + 2)) * (p z / z)
    rw [show p z / z = p z / ((2 / ((μ : ℂ) + 2)) * x z * p z) from congrArg (p z / ·) hz_eq']
    field_simp [hden, hx0, hp0]
  have hu_eq : boutrouxUFromY θ₀ μ y = fun z ↦ y (x z) / p z := funext (boutrouxUFromY_eq θ₀ μ y)
  have hu_deriv : ∀ z ∈ V, HasDerivAt (boutrouxUFromY θ₀ μ y)
      (deriv y (x z) / p z ^ 2 - ((μ : ℂ) / ((μ : ℂ) + 2)) * (boutrouxUFromY θ₀ μ y z / z)) z :=
    fun z hz ↦ by
      have hz_sec := hV_sub hz
      have hx_sec := boutrouxXFromZ_mem_rotatedOpenSector μ hz_sec
      have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx_sec
      have hz0 := Complex.ne_zero_of_mem_rotatedOpenSector
        (Complex.rotatedOpenSector_mono hδ hz_sec)
      have hp0 : p z ≠ 0 := sectorBranchPow_ne_zero θ₀ ((μ : ℝ) / 2) hx0
      have hy_at := (hy_diff.differentiableAt (hU.mem_nhds (hmap z hz))).hasDerivAt
      have hyx := hy_at.comp z (hx_deriv z hz)
      rw [hu_eq]
      refine (hyx.div (hp_deriv z hz) hp0).congr_deriv ?_
      dsimp only [Function.comp_apply]
      field_simp [hden, hz0, hp0]
      ring
  refine ⟨hV, fun h0 ↦ Complex.ne_zero_of_mem_rotatedOpenSector
    (Complex.rotatedOpenSector_mono hδ (hV_sub h0)) rfl,
    fun z hz ↦ (hu_deriv z hz).differentiableAt.differentiableWithinAt, fun z hz ↦ ?_⟩
  have hz_sec := hV_sub hz
  have hx_sec := boutrouxXFromZ_mem_rotatedOpenSector μ hz_sec
  have hx0 := Complex.ne_zero_of_mem_rotatedOpenSector hx_sec
  have hz0 := Complex.ne_zero_of_mem_rotatedOpenSector
    (Complex.rotatedOpenSector_mono hδ hz_sec)
  have hp0 : p z ≠ 0 := sectorBranchPow_ne_zero θ₀ ((μ : ℝ) / 2) hx0
  have hp2 : p z ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have hev : deriv (boutrouxUFromY θ₀ μ y) =ᶠ[𝓝 z]
      fun w ↦ deriv y (x w) / p w ^ 2 -
        ((μ : ℂ) / ((μ : ℂ) + 2)) * (boutrouxUFromY θ₀ μ y w / w) := by
    filter_upwards [hV.mem_nhds hz] with w hw using (hu_deriv w hw).deriv
  have hdy_at := ((hy_diff.deriv hU).differentiableAt (hU.mem_nhds (hmap z hz))).hasDerivAt
  have hdyx := hdy_at.comp z (hx_deriv z hz)
  have hp2_deriv : HasDerivAt (fun w ↦ p w ^ 2)
      ((2 * (μ : ℂ) / ((μ : ℂ) + 2)) * (p z ^ 2 / z)) z := by
    refine ((hp_deriv z hz).pow 2).congr_deriv ?_
    ring
  have hd_term1 : HasDerivAt (fun w ↦ deriv y (x w) / p w ^ 2)
      ((deriv (deriv y) (x z) * (p z)⁻¹ * p z ^ 2 -
        deriv y (x z) * ((2 * (μ : ℂ) / ((μ : ℂ) + 2)) * (p z ^ 2 / z))) / (p z ^ 2) ^ 2) z :=
    hdyx.div hp2_deriv hp2
  have hd_term2 : HasDerivAt (fun w ↦ ((μ : ℂ) / ((μ : ℂ) + 2)) * (boutrouxUFromY θ₀ μ y w / w))
      (((μ : ℂ) / ((μ : ℂ) + 2)) *
        ((deriv (boutrouxUFromY θ₀ μ y) z * z - boutrouxUFromY θ₀ μ y z * 1) / z ^ 2)) z := by
    have hdu : HasDerivAt (boutrouxUFromY θ₀ μ y) (deriv (boutrouxUFromY θ₀ μ y) z) z :=
      (hu_deriv z hz).congr_deriv (hu_deriv z hz).deriv.symm
    simpa only [Pi.div_apply, id_eq] using
      (hdu.div (hasDerivAt_id z) hz0).const_mul ((μ : ℂ) / ((μ : ℂ) + 2))
  have hy_x : y (x z) = p z * boutrouxUFromY θ₀ μ y z := by
    rw [boutrouxUFromY_eq]; exact (mul_div_cancel₀ _ hp0).symm
  have hx_mu : x z ^ μ = p z ^ 2 := (sq_sectorBranchPow_div_two θ₀ μ (x z)).symm
  have hdy_eq : deriv y (x z) = p z ^ 2 *
      (deriv (boutrouxUFromY θ₀ μ y) z +
        ((μ : ℂ) / ((μ : ℂ) + 2)) * (boutrouxUFromY θ₀ μ y z / z)) := by
    have h := (hu_deriv z hz).deriv
    rw [h]
    field_simp [hden, hz0, hp0]
    ring
  have hd12 : HasDerivAt (fun w ↦ deriv y (x w) / p w ^ 2 -
      ((μ : ℂ) / ((μ : ℂ) + 2)) * (boutrouxUFromY θ₀ μ y w / w))
      ((deriv (deriv y) (x z) * (p z)⁻¹ * p z ^ 2 -
          deriv y (x z) * ((2 * (μ : ℂ) / ((μ : ℂ) + 2)) * (p z ^ 2 / z))) / (p z ^ 2) ^ 2 -
        ((μ : ℂ) / ((μ : ℂ) + 2)) *
          ((deriv (boutrouxUFromY θ₀ μ y) z * z - boutrouxUFromY θ₀ μ y z * 1) / z ^ 2)) z :=
    hd_term1.sub hd_term2
  rw [hev.deriv_eq, hd12.deriv, hy_ode (x z) (hmap z hz), hy_x, hx_mu, hdy_eq]
  field_simp [hden, hz0, hp0]
  ring

end BoutrouxPullback

/-! ### 2. Formal Boutroux Series, Shifted ODE, and Negative-Real-Axis Variant -/

section FormalBoutrouxSeries

/-- Truncated formal Boutroux partial sum $u_N(z) = \sum_{n=0}^{N-1} a_n z^{-2n}$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxPartialSum (μ N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, boutrouxCoeff μ n * (z ^ (2 * n))⁻¹

theorem boutrouxPartialSum_def (μ N : ℕ) : boutrouxPartialSum μ N = fun z ↦
    ∑ n ∈ Finset.range N, boutrouxCoeff μ n * (z ^ (2 * n))⁻¹ := by
  rfl

@[simp]
theorem boutrouxPartialSum_apply (μ N : ℕ) (z : ℂ) : boutrouxPartialSum μ N z =
    ∑ n ∈ Finset.range N, boutrouxCoeff μ n * (z ^ (2 * n))⁻¹ := by
  rfl

private lemma hasDerivAt_inv_pow_complex {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    HasDerivAt (fun w : ℂ ↦ (w ^ m)⁻¹) (-(m : ℂ) * (z ^ (m + 1))⁻¹) z := by
  rcases m with _ | k
  · simpa using hasDerivAt_const z (1 : ℂ)
  · refine ((hasDerivAt_pow (k + 1) z).inv (pow_ne_zero (k + 1) hz)).congr_deriv ?_
    have h1 : z ^ (k + 1 + 1) = z * z ^ (k + 1) := by ring
    have h2 : (z ^ (k + 1)) ^ 2 = z ^ (k + 1) * z ^ (k + 1) := by ring
    rw [h1, h2]
    field_simp [hz]
    rw [show k + 1 - 1 = k by omega]
    ring

theorem hasDerivAt_boutrouxPartialSum {μ N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (boutrouxPartialSum μ N)
      (-∑ n ∈ Finset.range N, (2 * (n : ℂ)) * boutrouxCoeff μ n * (z ^ (2 * n + 1))⁻¹) z := by
  rw [boutrouxPartialSum_def, ← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun n _ ↦
    (hasDerivAt_inv_pow_complex hz (2 * n)).const_mul (boutrouxCoeff μ n)).congr_deriv ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; ring

theorem boutrouxPartialSum_deriv {μ N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    deriv (boutrouxPartialSum μ N) z =
      -∑ n ∈ Finset.range N, (2 * (n : ℂ)) * boutrouxCoeff μ n * (z ^ (2 * n + 1))⁻¹ :=
  (hasDerivAt_boutrouxPartialSum hz).deriv

theorem hasDerivAt_deriv_boutrouxPartialSum {μ N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (deriv (boutrouxPartialSum μ N))
      (∑ n ∈ Finset.range N,
        (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * boutrouxCoeff μ n * (z ^ (2 * n + 2))⁻¹) z := by
  have hev : deriv (boutrouxPartialSum μ N) =ᶠ[𝓝 z]
      fun w ↦ -∑ n ∈ Finset.range N, (2 * (n : ℂ)) * boutrouxCoeff μ n * (w ^ (2 * n + 1))⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using boutrouxPartialSum_deriv hw
  have hsum : HasDerivAt (fun w : ℂ ↦
        -∑ n ∈ Finset.range N, (2 * (n : ℂ)) * boutrouxCoeff μ n * (w ^ (2 * n + 1))⁻¹)
      (-(∑ n ∈ Finset.range N,
        (2 * (n : ℂ)) * boutrouxCoeff μ n * (-(((2 * n + 1 : ℕ) : ℂ)) * (z ^ (2 * n + 1 + 1))⁻¹)))
      z :=
    (HasDerivAt.fun_sum fun n _ ↦
      (hasDerivAt_inv_pow_complex hz (2 * n + 1)).const_mul ((2 * (n : ℂ)) * boutrouxCoeff μ n)).neg
  refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; ring

theorem boutrouxPartialSum_deriv2 {μ N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    deriv (deriv (boutrouxPartialSum μ N)) z =
      ∑ n ∈ Finset.range N,
        (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * boutrouxCoeff μ n * (z ^ (2 * n + 2))⁻¹ :=
  (hasDerivAt_deriv_boutrouxPartialSum hz).deriv

/-- Boutroux ODE residual $u'' - (2u^3 + u - \frac{3\mu}{\mu+2} \frac{u'}{z} -
\frac{\mu(\mu-2)}{(\mu+2)^2} \frac{u}{z^2})$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxResidual (μ : ℕ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv u) z - (2 * u z ^ 3 + u z -
    (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv u z / z) -
    ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (u z / z ^ 2))

theorem boutrouxResidual_def (μ : ℕ) (u : ℂ → ℂ) : boutrouxResidual μ u = fun z ↦
    deriv (deriv u) z - (2 * u z ^ 3 + u z -
      (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv u z / z) -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (u z / z ^ 2)) := by
  rfl

@[simp]
theorem boutrouxResidual_apply (μ : ℕ) (u : ℂ → ℂ) (z : ℂ) : boutrouxResidual μ u z =
    deriv (deriv u) z - (2 * u z ^ 3 + u z -
      (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv u z / z) -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (u z / z ^ 2)) := by
  rfl

private lemma boutrouxCoeff_zero_sq (μ : ℕ) : boutrouxCoeff μ 0 ^ 2 = -(1 / 2 : ℂ) := by
  rw [boutrouxCoeff_zero, div_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private lemma boutroux_cubic_coeff_eq (μ : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
        (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
      boutrouxCoeff μ p.1 * boutrouxCoeff μ p.2.1 * boutrouxCoeff μ p.2.2) =
    -(3 / 2 : ℂ) * boutrouxCoeff μ m +
      boutrouxCoeff μ 0 *
        (∑ k ∈ Finset.Icc 1 (m - 1), boutrouxCoeff μ k * boutrouxCoeff μ (m - k)) +
      ∑ j ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.range (m - j + 1),
        boutrouxCoeff μ j * boutrouxCoeff μ k * boutrouxCoeff μ (m - j - k) := by
  let a := boutrouxCoeff μ
  let T := (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m)
  have hT_mem : ∀ p : ℕ × ℕ × ℕ, p ∈ T ↔ p.1 + p.2.1 + p.2.2 = m := fun p ↦ by
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not T (fun p : ℕ × ℕ × ℕ ↦ p.1 = 0)]
  have h0_sum : (∑ p ∈ T.filter (fun p ↦ p.1 = 0), a p.1 * a p.2.1 * a p.2.2) =
      a 0 ^ 2 * a m + a 0 ^ 2 * a m +
        a 0 * ∑ k ∈ Finset.Icc 1 (m - 1), a k * a (m - k) := by
    have hbij : (∑ p ∈ T.filter (fun p ↦ p.1 = 0), a p.1 * a p.2.1 * a p.2.2) =
        ∑ k ∈ Finset.range (m + 1), a 0 * a k * a (m - k) := by
      refine Finset.sum_bij (fun p _ ↦ p.2.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun k hk ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, hT_mem] at hp
        exact Finset.mem_range.mpr (by omega)
      · simp only [Finset.mem_filter, hT_mem] at hp₁ hp₂
        exact Prod.ext (by omega) (Prod.ext h (by omega))
      · rw [Finset.mem_range] at hk
        exact ⟨(0, k, m - k),
          Finset.mem_filter.mpr ⟨(hT_mem (0, k, m - k)).mpr (by dsimp only; omega), rfl⟩, rfl⟩
      · simp only [Finset.mem_filter, hT_mem] at hp
        rw [hp.2, show p.2.2 = m - p.2.1 by omega]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hIcc : (∑ k ∈ Finset.range (m - 1), a 0 * a (k + 1) * a ((m - 1 + 1) - (k + 1))) =
        ∑ k ∈ Finset.Icc 1 (m - 1), a 0 * (a k * a ((m - 1 + 1) - k)) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega), by
          rw [Finset.mem_Icc] at hk; omega⟩)
        (fun k _ ↦ by ring)
    conv_lhs =>
      rw [hbij, Finset.sum_range_succ, Nat.sub_self, hm_eq, Finset.sum_range_succ', Nat.sub_zero,
        hIcc, ← Finset.mul_sum, ← hm_eq]
    ring
  have hpos_split : (∑ p ∈ T.filter (fun p ↦ p.1 ≠ 0), a p.1 * a p.2.1 * a p.2.2) =
      a m * a 0 ^ 2 + ∑ j ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.range (m - j + 1),
        a j * a k * a (m - j - k) := by
    rw [← Finset.sum_filter_add_sum_filter_not (T.filter (fun p ↦ p.1 ≠ 0))
      (fun p : ℕ × ℕ × ℕ ↦ p.1 = m)]
    have hm_sum : (∑ p ∈ (T.filter (fun p ↦ p.1 ≠ 0)).filter (fun p ↦ p.1 = m),
        a p.1 * a p.2.1 * a p.2.2) = a m * a 0 ^ 2 := by
      have heq : (T.filter (fun p ↦ p.1 ≠ 0)).filter (fun p ↦ p.1 = m) = {(m, 0, 0)} := by
        ext ⟨i, j, k⟩
        simp only [Finset.mem_filter, hT_mem, Finset.mem_singleton, Prod.mk.injEq]
        omega
      rw [heq, Finset.sum_singleton]; ring
    have hmid_sum : (∑ p ∈ (T.filter (fun p ↦ p.1 ≠ 0)).filter (fun p ↦ p.1 ≠ m),
        a p.1 * a p.2.1 * a p.2.2) = ∑ j ∈ Finset.Icc 1 (m - 1), ∑ k ∈ Finset.range (m - j + 1),
          a j * a k * a (m - j - k) := by
      have hmaps : ∀ p ∈ (T.filter (fun p ↦ p.1 ≠ 0)).filter (fun p ↦ p.1 ≠ m),
          p.1 ∈ Finset.Icc 1 (m - 1) := fun p hp ↦ by
        simp only [Finset.mem_filter, hT_mem, Finset.mem_Icc] at hp ⊢; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      symm
      refine Finset.sum_bij (fun k _ ↦ (j, k, m - j - k)) (fun k hk ↦ ?_)
        (fun k₁ _ k₂ _ h ↦ by injection h with _ h'; injection h') (fun p hp ↦ ?_) (fun k _ ↦ rfl)
      · rw [Finset.mem_range] at hk
        simp only [Finset.mem_filter, hT_mem]; exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, trivial⟩
      · simp only [Finset.mem_filter, hT_mem] at hp
        refine ⟨p.2.1, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext hp.2.symm (Prod.ext rfl (by dsimp only; omega))
    rw [hm_sum, hmid_sum]
  rw [h0_sum, hpos_split]
  have ha0sq : a 0 ^ 2 = -(1 / 2 : ℂ) := boutrouxCoeff_zero_sq μ
  linear_combination (3 * a m) * ha0sq

private lemma boutroux_sigma_coeff (μ n : ℕ) :
    (2 * (n : ℂ)) * (2 * (n : ℂ) + 1) - (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (2 * (n : ℂ)) +
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) = -2 * boutrouxSigma μ (n + 1) := by
  have hden : ((μ : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (μ : ℝ) + 2).ne'
  rw [boutrouxSigma_apply]; push_cast; field_simp [hden]; ring

theorem boutrouxResidual_boutrouxPartialSum_eq_sum (μ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ c : ℕ → ℂ, ∀ z : ℂ, z ≠ 0 →
      boutrouxResidual μ (boutrouxPartialSum μ N) z =
        ∑ m ∈ Finset.Icc N (3 * N), c m * (z ^ (2 * m))⁻¹ := by
  let a := boutrouxCoeff μ
  let S_hi := (Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
    (fun p : ℕ × ℕ × ℕ ↦ N ≤ p.1 + p.2.1 + p.2.2)
  let c : ℕ → ℂ := fun m ↦
    (if m = N then -2 * boutrouxSigma μ N * a (N - 1) else 0) -
      2 * ∑ p ∈ S_hi.filter (fun p ↦ p.1 + p.2.1 + p.2.2 = m), a p.1 * a p.2.1 * a p.2.2
  refine ⟨c, fun z hz ↦ ?_⟩
  let u₀ : ℂ := (z ^ 2)⁻¹
  have hpow_u : ∀ k : ℕ, (z ^ (2 * k))⁻¹ = u₀ ^ k := fun k ↦ by
    dsimp only [u₀]; rw [pow_mul, inv_pow]
  have hpow1_div : ∀ k : ℕ, (z ^ (2 * k + 1))⁻¹ / z = u₀ ^ (k + 1) := fun k ↦ by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact hpow_u (k + 1)
  have hpow0_div : ∀ k : ℕ, (z ^ (2 * k))⁻¹ / z ^ 2 = u₀ ^ (k + 1) := fun k ↦ by
    rw [div_eq_mul_inv, ← mul_inv, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
    exact hpow_u (k + 1)
  have hlin : deriv (deriv (boutrouxPartialSum μ N)) z +
      (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv (boutrouxPartialSum μ N) z / z) +
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (boutrouxPartialSum μ N z / z ^ 2) =
      (∑ n ∈ Finset.range (N - 1), -2 * boutrouxSigma μ (n + 1) * a n * u₀ ^ (n + 1)) +
        (-2 * boutrouxSigma μ N * a (N - 1)) * u₀ ^ N := by
    rw [boutrouxPartialSum_deriv2 hz, boutrouxPartialSum_deriv hz, boutrouxPartialSum_apply,
      neg_div, mul_neg, Finset.sum_div, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hterm : (∑ n ∈ Finset.range N,
        ((2 * (n : ℂ)) * (2 * (n : ℂ) + 1) * a n * (z ^ (2 * n + 2))⁻¹ -
          (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * ((2 * (n : ℂ)) * a n * (z ^ (2 * n + 1))⁻¹ / z) +
          ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (a n * (z ^ (2 * n))⁻¹ / z ^ 2))) =
        ∑ n ∈ Finset.range N, -2 * boutrouxSigma μ (n + 1) * a n * u₀ ^ (n + 1) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, hpow_u (n + 1),
        mul_div_assoc (2 * (n : ℂ) * a n), mul_div_assoc (a n), hpow1_div n, hpow0_div n]
      linear_combination (a n * u₀ ^ (n + 1)) * boutroux_sigma_coeff μ n
    rw [hterm, show N = (N - 1) + 1 by omega, Finset.sum_range_succ,
      show N - 1 + 1 = N by omega]
  have hcube : 2 * boutrouxPartialSum μ N z ^ 3 + boutrouxPartialSum μ N z =
      (∑ m ∈ Finset.range N, (2 * (∑ p ∈
        (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m), a p.1 * a p.2.1 * a p.2.2) + a m) *
          u₀ ^ m) +
        2 * ∑ p ∈ S_hi, (a p.1 * a p.2.1 * a p.2.2) * u₀ ^ (p.1 + p.2.1 + p.2.2) := by
    have hprod : boutrouxPartialSum μ N z ^ 3 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N,
          (a p.1 * a p.2.1 * a p.2.2) * u₀ ^ (p.1 + p.2.1 + p.2.2) := by
      have hs : boutrouxPartialSum μ N z = ∑ n ∈ Finset.range N, a n * u₀ ^ n := by
        rw [boutrouxPartialSum_apply]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hpow_u n]
      rw [hs, show (∑ n ∈ Finset.range N, a n * u₀ ^ n) ^ 3 =
          (∑ i ∈ Finset.range N, a i * u₀ ^ i) *
            ((∑ j ∈ Finset.range N, a j * u₀ ^ j) * (∑ k ∈ Finset.range N, a k * u₀ ^ k)) by
          ring]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add, pow_add]; ring
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N)
      (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 < N)]
    have hhi_eq : (Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ × ℕ ↦ ¬p.1 + p.2.1 + p.2.2 < N) = S_hi := by
      ext p; simp only [S_hi, Finset.mem_filter, not_lt]
    rw [hhi_eq, mul_add]
    have hmaps : ∀ p ∈ (Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
        (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 < N),
        p.1 + p.2.1 + p.2.2 ∈ Finset.range N := fun p hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, boutrouxPartialSum_apply,
      show (∑ n ∈ Finset.range N, a n * (z ^ (2 * n))⁻¹) = ∑ m ∈ Finset.range N, a m * u₀ ^ m from
        Finset.sum_congr rfl fun m _ ↦ by rw [hpow_u m],
      Finset.mul_sum]
    have hfib : (∑ m ∈ Finset.range N, 2 * ∑ p ∈ ((Finset.range N ×ˢ Finset.range N ×ˢ
        Finset.range N).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 < N)).filter
          (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
        (a p.1 * a p.2.1 * a p.2.2) * u₀ ^ (p.1 + p.2.1 + p.2.2)) =
        ∑ m ∈ Finset.range N, 2 * (∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ
          Finset.range (m + 1)).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
            a p.1 * a p.2.1 * a p.2.2) * u₀ ^ m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hset : ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).filter
          (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 < N)).filter
            (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m) =
          (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
            (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨fun h ↦ ⟨⟨by omega, by omega, by omega⟩, h.2⟩,
          fun h ↦ ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, h.2⟩⟩
      rw [hset]
      have hmul_u : ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ
            Finset.range (m + 1)).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
          (a p.1 * a p.2.1 * a p.2.2) * u₀ ^ (p.1 + p.2.1 + p.2.2) =
          (∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ
            Finset.range (m + 1)).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
            a p.1 * a p.2.1 * a p.2.2) * u₀ ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2]
      rw [hmul_u, ← mul_assoc]
    rw [hfib, add_assoc, add_comm (2 * ∑ p ∈ S_hi, _), ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hcancel : (∑ n ∈ Finset.range (N - 1), -2 * boutrouxSigma μ (n + 1) * a n * u₀ ^ (n + 1)) -
      (∑ m ∈ Finset.range N, (2 * (∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ
        Finset.range (m + 1)).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
          a p.1 * a p.2.1 * a p.2.2) + a m) * u₀ ^ m) = 0 := by
    have hS2 : ∑ m ∈ Finset.range N, (2 * (∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ
          Finset.range (m + 1)).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = m),
            a p.1 * a p.2.1 * a p.2.2) + a m) * u₀ ^ m =
        (2 * (∑ p ∈ (Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter
            (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = 0),
          a p.1 * a p.2.1 * a p.2.2) + a 0) * u₀ ^ 0 +
        ∑ k ∈ Finset.range (N - 1),
          (2 * (∑ p ∈ (Finset.range (k + 2) ×ˢ Finset.range (k + 2) ×ˢ
              Finset.range (k + 2)).filter (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = k + 1),
            a p.1 * a p.2.1 * a p.2.2) + a (k + 1)) * u₀ ^ (k + 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, Finset.sum_range_succ']
      simp only [zero_add, show ∀ k : ℕ, k + 1 + 1 = k + 2 by intro; omega]
      rw [add_comm]
    have hm0 : (2 * (∑ p ∈ (Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter
        (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = 0),
        a p.1 * a p.2.1 * a p.2.2) + a 0) * u₀ ^ 0 = 0 := by
      have h0set : (Finset.range 1 ×ˢ Finset.range 1 ×ˢ Finset.range 1).filter
          (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = 0) = {(0, 0, 0)} := by
        ext ⟨i, j, k⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
          Prod.mk.injEq]
        omega
      rw [h0set, Finset.sum_singleton, pow_zero, mul_one,
        show a 0 * a 0 * a 0 = a 0 * a 0 ^ 2 by ring, boutrouxCoeff_zero_sq]
      ring
    rw [hS2, hm0, zero_add, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rcases n with _ | k
    · have h1set : (Finset.range 2 ×ˢ Finset.range 2 ×ˢ Finset.range 2).filter
          (fun p : ℕ × ℕ × ℕ ↦ p.1 + p.2.1 + p.2.2 = 1) =
          {(1, 0, 0), (0, 1, 0), (0, 0, 1)} := by
        ext ⟨i, j, k⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        omega
      have hsum1 : (∑ p ∈ ({(1, 0, 0), (0, 1, 0), (0, 0, 1)} : Finset (ℕ × ℕ × ℕ)),
          a p.1 * a p.2.1 * a p.2.2) = 3 * a 0 ^ 2 * a 1 := by
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
        ring
      rw [h1set, hsum1]
      dsimp only [a]
      simp only [zero_add]
      rw [boutrouxCoeff_zero_sq, boutrouxSigma_apply, boutrouxCoeff_one]
      push_cast; ring
    · have hk2 : 2 ≤ k + 2 := by omega
      dsimp only [a]
      rw [show k + 1 + 1 = k + 2 by omega, boutroux_cubic_coeff_eq μ hk2,
        show ∀ x y z : ℂ, 2 * (-(3 / 2 : ℂ) * x + y + z) + x = -2 * x + 2 * y + 2 * z by
          intros; ring,
        boutrouxCoeff_of_two_le μ hk2, show k + 2 - 1 = k + 1 by omega]
      ring
  have hres : boutrouxResidual μ (boutrouxPartialSum μ N) z =
      (-2 * boutrouxSigma μ N * a (N - 1)) * u₀ ^ N -
        2 * ∑ p ∈ S_hi, (a p.1 * a p.2.1 * a p.2.2) * u₀ ^ (p.1 + p.2.1 + p.2.2) := by
    have hsplit : boutrouxResidual μ (boutrouxPartialSum μ N) z =
        (deriv (deriv (boutrouxPartialSum μ N)) z +
          (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (deriv (boutrouxPartialSum μ N) z / z) +
          ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * (boutrouxPartialSum μ N z / z ^ 2)) -
          (2 * boutrouxPartialSum μ N z ^ 3 + boutrouxPartialSum μ N z) := by
      rw [boutrouxResidual_apply]; ring
    rw [hsplit, hlin, hcube]
    linear_combination hcancel
  have hmaps_hi : ∀ p ∈ S_hi, p.1 + p.2.1 + p.2.2 ∈ Finset.Icc N (3 * N) := fun p hp ↦ by
    simp only [S_hi, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at hp ⊢
    omega
  have hN_mem : N ∈ Finset.Icc N (3 * N) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have htermN : (-2 * boutrouxSigma μ N * a (N - 1)) * u₀ ^ N =
      ∑ m ∈ Finset.Icc N (3 * N),
        (if m = N then -2 * boutrouxSigma μ N * a (N - 1) else 0) * u₀ ^ m := by
    rw [Finset.sum_eq_single N (fun m _ hm ↦ by simp [hm]) (fun h ↦ absurd hN_mem h)]
    simp
  have hfib_hi : 2 * ∑ p ∈ S_hi, (a p.1 * a p.2.1 * a p.2.2) * u₀ ^ (p.1 + p.2.1 + p.2.2) =
      ∑ m ∈ Finset.Icc N (3 * N),
        (2 * ∑ p ∈ S_hi.filter (fun p ↦ p.1 + p.2.1 + p.2.2 = m), a p.1 * a p.2.1 * a p.2.2) *
          u₀ ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hres, htermN, hfib_hi, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [c]; rw [← sub_mul, hpow_u m]

theorem prop_formal_boutroux_series (μ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖boutrouxResidual μ (boutrouxPartialSum μ N) z‖ ≤ C / ‖z‖ ^ (2 * N) := by
  obtain ⟨c, hc⟩ := boutrouxResidual_boutrouxPartialSum_eq_sum μ hN
  refine ⟨∑ m ∈ Finset.Icc N (3 * N), ‖c m‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  rw [hc z hz0, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [Finset.mem_Icc] at hm
  rw [norm_mul, norm_inv, norm_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos (zero_lt_one.trans_le hz) (2 * N))
    (pow_le_pow_right₀ hz (by omega))

/-- Shifted cubic perturbation $F_\mu(u, w_0, w_1)$ for Eq. (3.4) $w'' - (i\sqrt{2})^2 w =
F_\mu(z^{-1}, w, w')$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxShiftedRHS (μ : ℕ) : ℂ × ℂ × ℂ → ℂ := fun p ↦
  2 * p.2.1 ^ 3 + (3 * Complex.I * Real.sqrt 2) * p.2.1 ^ 2 -
    (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * p.1 * p.2.2 -
    ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * p.1 ^ 2 * p.2.1 -
    ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2 * (Complex.I / Real.sqrt 2)) * p.1 ^ 2

theorem boutrouxShiftedRHS_def (μ : ℕ) : boutrouxShiftedRHS μ = fun p ↦
    2 * p.2.1 ^ 3 + (3 * Complex.I * Real.sqrt 2) * p.2.1 ^ 2 -
      (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * p.1 * p.2.2 -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * p.1 ^ 2 * p.2.1 -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2 * (Complex.I / Real.sqrt 2)) * p.1 ^ 2 := by
  rfl

@[simp]
theorem boutrouxShiftedRHS_apply (μ : ℕ) (p : ℂ × ℂ × ℂ) : boutrouxShiftedRHS μ p =
    2 * p.2.1 ^ 3 + (3 * Complex.I * Real.sqrt 2) * p.2.1 ^ 2 -
      (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * p.1 * p.2.2 -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * p.1 ^ 2 * p.2.1 -
      ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2 * (Complex.I / Real.sqrt 2)) * p.1 ^ 2 := by
  rfl

/-- Formal coefficient sequence of $w_f(z) = \sum_{n=1}^\infty a_n z^{-2n}$ indexed by $m \in
\mathbb{N}$. -/
@[nolint defsWithUnderscore]
noncomputable def boutrouxShiftedSeq (μ : ℕ) : ℕ → ℂ := fun m ↦
  if m = 0 then 0 else if Even m then boutrouxCoeff μ (m / 2) else 0

theorem boutrouxShiftedSeq_def (μ : ℕ) : boutrouxShiftedSeq μ = fun m ↦
    if m = 0 then 0 else if Even m then boutrouxCoeff μ (m / 2) else 0 := by
  rfl

@[simp]
theorem boutrouxShiftedSeq_apply (μ m : ℕ) : boutrouxShiftedSeq μ m =
    if m = 0 then 0 else if Even m then boutrouxCoeff μ (m / 2) else 0 := by
  rfl

theorem isSuperlinearIrregularRHS_boutrouxShiftedRHS (μ : ℕ) :
    ODE.IsSuperlinearIrregularRHS (boutrouxShiftedRHS μ) := by
  have h := ODE.isSuperlinearIrregularRHS_boutroux_cubic 2 (3 * Complex.I * Real.sqrt 2)
    (-(3 * (μ : ℂ) / ((μ : ℂ) + 2))) (-((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2))
    (-((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2 * (Complex.I / Real.sqrt 2)))
  convert h using 1
  ext p
  rw [boutrouxShiftedRHS_apply]
  ring

theorem boutrouxPartialSum_eq_add_irregularPartialSum (μ : ℕ) {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    boutrouxPartialSum μ N z =
      boutrouxCoeff μ 0 + ODE.irregularPartialSum (boutrouxShiftedSeq μ) (2 * N) z := by
  have hlhs : boutrouxPartialSum μ N z = boutrouxCoeff μ 0 +
      ∑ n ∈ Finset.range (N - 1), boutrouxCoeff μ (n + 1) * (z ^ (2 * (n + 1)))⁻¹ := by
    conv_lhs =>
      rw [boutrouxPartialSum_apply, show N = (N - 1) + 1 by omega, Finset.sum_range_succ']
    rw [pow_zero, inv_one, mul_one, add_comm]
  rw [hlhs, ODE.irregularPartialSum_apply]
  congr 1
  have heven : ∀ k ∈ Finset.Ico 1 (2 * N),
      boutrouxShiftedSeq μ k * (z ^ k)⁻¹ =
        if Even k then boutrouxCoeff μ (k / 2) * (z ^ k)⁻¹ else 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := by rw [Finset.mem_Ico] at hk; omega
    rw [boutrouxShiftedSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl heven, ← Finset.sum_filter (p := Even)]
  refine Finset.sum_bij (fun n _ ↦ 2 * (n + 1)) (fun n hn ↦ ?_)
    (fun _ _ _ _ h ↦ by omega) (fun k hk ↦ ?_) (fun n _ ↦ by
      rw [show 2 * (n + 1) / 2 = n + 1 by omega])
  · rw [Finset.mem_range] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ⟨n + 1, by omega⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    rcases hk.2 with ⟨r, rfl⟩
    refine ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma irregularPartialSum_boutrouxShiftedSeq_eq_general (μ M : ℕ) (hM : 1 ≤ M) (z : ℂ) :
    ODE.irregularPartialSum (boutrouxShiftedSeq μ) M z =
      boutrouxPartialSum μ ((M + 1) / 2) z - boutrouxCoeff μ 0 := by
  have h1 : 1 ≤ (M + 1) / 2 := by omega
  have heq : ODE.irregularPartialSum (boutrouxShiftedSeq μ) M z =
      ODE.irregularPartialSum (boutrouxShiftedSeq μ) (2 * ((M + 1) / 2)) z := by
    rw [ODE.irregularPartialSum_apply, ODE.irregularPartialSum_apply]
    rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk1 : 1 ≤ k := by omega
      rw [show 2 * ((k + k + 1) / 2) = k + k by omega]
    · rw [show 2 * ((2 * k + 1 + 1) / 2) = 2 * k + 2 by omega,
        show 2 * k + 2 = (2 * k + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ 2 * k + 1)]
      have hodd : ¬ Even (2 * k + 1) := by rintro ⟨r, hr⟩; omega
      simp [boutrouxShiftedSeq_apply, hodd]
  rw [heq, boutrouxPartialSum_eq_add_irregularPartialSum μ h1 z, add_sub_cancel_left]

private lemma irregularPartialSumDeriv_boutrouxShiftedSeq_eq_general (μ M : ℕ) (hM : 1 ≤ M)
    {z : ℂ} (hz : z ≠ 0) :
    ODE.irregularPartialSumDeriv (boutrouxShiftedSeq μ) M z =
      deriv (boutrouxPartialSum μ ((M + 1) / 2)) z := by
  have hev : ODE.irregularPartialSum (boutrouxShiftedSeq μ) M =ᶠ[𝓝 z]
      fun w ↦ boutrouxPartialSum μ ((M + 1) / 2) w - boutrouxCoeff μ 0 :=
    Eventually.of_forall (irregularPartialSum_boutrouxShiftedSeq_eq_general μ M hM)
  have hd1 := (ODE.hasDerivAt_irregularPartialSum hz (boutrouxShiftedSeq μ) M).congr_of_eventuallyEq
    hev.symm
  have hd2 := (hasDerivAt_boutrouxPartialSum (μ := μ) (N := (M + 1) / 2) hz).sub_const
    (boutrouxCoeff μ 0)
  rw [hd1.unique hd2, boutrouxPartialSum_deriv hz]

private lemma irregularPartialSumDeriv2_boutrouxShiftedSeq_eq_general (μ M : ℕ) (hM : 1 ≤ M)
    {z : ℂ} (hz : z ≠ 0) :
    ODE.irregularPartialSumDeriv2 (boutrouxShiftedSeq μ) M z =
      deriv (deriv (boutrouxPartialSum μ ((M + 1) / 2))) z := by
  have hev : ODE.irregularPartialSumDeriv (boutrouxShiftedSeq μ) M =ᶠ[𝓝 z]
      deriv (boutrouxPartialSum μ ((M + 1) / 2)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact irregularPartialSumDeriv_boutrouxShiftedSeq_eq_general μ M hM hw
  have hd1 := (ODE.hasDerivAt_irregularPartialSumDeriv hz
    (boutrouxShiftedSeq μ) M).congr_of_eventuallyEq hev.symm
  exact hd1.unique
    ((hasDerivAt_deriv_boutrouxPartialSum hz).congr_deriv (boutrouxPartialSum_deriv2 hz).symm)

private lemma boutrouxShiftedRHS_residual_eq (μ : ℕ) (w w₁ w₂ z : ℂ) :
    w₂ - (Complex.I * Real.sqrt 2) ^ 2 * w - boutrouxShiftedRHS μ (z⁻¹, w, w₁) =
      w₂ - (2 * (w + boutrouxCoeff μ 0) ^ 3 + (w + boutrouxCoeff μ 0) -
        (3 * (μ : ℂ) / ((μ : ℂ) + 2)) * (w₁ / z) -
        ((μ : ℂ) * ((μ : ℂ) - 2) / ((μ : ℂ) + 2) ^ 2) * ((w + boutrouxCoeff μ 0) / z ^ 2)) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have ha0 : boutrouxCoeff μ 0 = Complex.I / Real.sqrt 2 := boutrouxCoeff_zero μ
  have ha0sq : boutrouxCoeff μ 0 ^ 2 = -(1 / 2 : ℂ) := boutrouxCoeff_zero_sq μ
  have h6a0 : 6 * boutrouxCoeff μ 0 = 3 * Complex.I * Real.sqrt 2 := by
    rw [ha0]; field_simp [hsqrt_ne]; rw [hsqrt2]; ring
  have hlam2 : (Complex.I * Real.sqrt 2) ^ 2 = -2 := by
    rw [mul_pow, Complex.I_sq, hsqrt2]; ring
  rw [boutrouxShiftedRHS_apply, hlam2, ← h6a0, ← ha0]
  linear_combination (6 * w + 2 * boutrouxCoeff μ 0) * ha0sq

theorem isFormalIrregularSol_boutrouxShiftedSeq (μ : ℕ) :
    ODE.IsFormalIrregularSol (Complex.I * Real.sqrt 2) (boutrouxShiftedRHS μ)
      (boutrouxShiftedSeq μ) := by
  rw [ODE.isFormalIrregularSol_iff]
  refine ⟨by simp [boutrouxShiftedSeq_apply], fun M hM ↦ ?_⟩
  let N := (M + 1) / 2
  have hN1 : 1 ≤ N := by omega
  have hMN : M ≤ 2 * N := by omega
  obtain ⟨C, hC0, hC⟩ := prop_formal_boutroux_series μ hN1
  refine ⟨1, zero_lt_one, C, hC0, fun z hz ↦ ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  have hw_eq := irregularPartialSum_boutrouxShiftedSeq_eq_general μ M hM z
  have hw1_eq := irregularPartialSumDeriv_boutrouxShiftedSeq_eq_general μ M hM hz0
  have hw2_eq := irregularPartialSumDeriv2_boutrouxShiftedSeq_eq_general μ M hM hz0
  have hres_eq : ODE.irregularPartialSumDeriv2 (boutrouxShiftedSeq μ) M z -
      (Complex.I * Real.sqrt 2) ^ 2 * ODE.irregularPartialSum (boutrouxShiftedSeq μ) M z -
      boutrouxShiftedRHS μ (z⁻¹, ODE.irregularPartialSum (boutrouxShiftedSeq μ) M z,
        ODE.irregularPartialSumDeriv (boutrouxShiftedSeq μ) M z) =
      boutrouxResidual μ (boutrouxPartialSum μ N) z := by
    rw [hw_eq, hw1_eq, hw2_eq, boutrouxResidual_apply]
    simpa [sub_add_cancel] using boutrouxShiftedRHS_residual_eq μ
      (boutrouxPartialSum μ N z - boutrouxCoeff μ 0)
      (deriv (boutrouxPartialSum μ N) z) (deriv (deriv (boutrouxPartialSum μ N)) z) z
  rw [hres_eq]
  refine (hC z hz).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos (zero_lt_one.trans_le hz) M) (pow_le_pow_right₀ hz hMN)) hC0

/-- Real negative-real-axis Boutroux coefficients $a_n^-(\mu) = \mathrm{Re}(-\mathrm{i}\, a_n)
(-1)^n$. -/
@[nolint defsWithUnderscore]
noncomputable def negAxisBoutrouxCoeff (μ n : ℕ) : ℝ :=
  (boutrouxCoeff μ n * (-Complex.I)).re * (-1 : ℝ) ^ n

theorem negAxisBoutrouxCoeff_def (μ : ℕ) : negAxisBoutrouxCoeff μ = fun n ↦
    (boutrouxCoeff μ n * (-Complex.I)).re * (-1 : ℝ) ^ n := by
  rfl

@[simp]
theorem negAxisBoutrouxCoeff_apply (μ n : ℕ) : negAxisBoutrouxCoeff μ n =
    (boutrouxCoeff μ n * (-Complex.I)).re * (-1 : ℝ) ^ n := by
  rfl

theorem negAxisBoutrouxCoeff_zero (μ : ℕ) : negAxisBoutrouxCoeff μ 0 = 1 / Real.sqrt 2 := by
  rw [negAxisBoutrouxCoeff_apply, boutrouxCoeff_zero]; simp [Complex.mul_re]

theorem realNegAxisTerm_eq_mul_negAxisBoutrouxCoeff (μ n : ℕ) :
    realNegAxisTerm μ n = (((μ : ℝ) + 2) / 2) ^ (2 * n) * negAxisBoutrouxCoeff μ n := by
  rw [realNegAxisTerm_apply, negAxisBoutrouxCoeff_apply, painleveFormalCoeff_apply,
    show (((μ : ℂ) + 2) / 2) ^ (2 * n) =
      (((((μ : ℝ) + 2) / 2) ^ (2 * n) : ℝ) : ℂ) by push_cast; ring,
    mul_assoc, Complex.re_ofReal_mul]
  ring

/-- Negative-real-axis Boutroux partial sum $\sum_{n=0}^{N-1} a_n^-(\mu) z^{-2n}$ for $z \in
\mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def negAxisBoutrouxPartialSum (μ N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, negAxisBoutrouxCoeff μ n * (z ^ (2 * n))⁻¹

theorem negAxisBoutrouxPartialSum_def (μ N : ℕ) : negAxisBoutrouxPartialSum μ N = fun z ↦
    ∑ n ∈ Finset.range N, negAxisBoutrouxCoeff μ n * (z ^ (2 * n))⁻¹ := by
  rfl

@[simp]
theorem negAxisBoutrouxPartialSum_apply (μ N : ℕ) (z : ℝ) : negAxisBoutrouxPartialSum μ N z =
    ∑ n ∈ Finset.range N, negAxisBoutrouxCoeff μ n * (z ^ (2 * n))⁻¹ := by
  rfl

theorem negAxisBoutrouxPartialSum_coe (μ N : ℕ) (z : ℝ) :
    (negAxisBoutrouxPartialSum μ N z : ℂ) =
      -Complex.I * boutrouxPartialSum μ N (Complex.I * z) := by
  rw [negAxisBoutrouxPartialSum_apply, boutrouxPartialSum_apply, Complex.ofReal_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hre : (boutrouxCoeff μ n).re = 0 := boutrouxCoeff_re μ n
  have ha_eq : boutrouxCoeff μ n = (((boutrouxCoeff μ n).im : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simp [hre]) (by simp)
  have hcoef : (negAxisBoutrouxCoeff μ n : ℂ) =
      -Complex.I * boutrouxCoeff μ n * (-1 : ℂ) ^ n := by
    rw [negAxisBoutrouxCoeff_apply, ha_eq]
    push_cast
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    ring_nf
    simp [Complex.I_sq]
  have hpow : ((Complex.I * (z : ℂ)) ^ (2 * n))⁻¹ =
      (-1 : ℂ) ^ n * (((z : ℂ) ^ (2 * n))⁻¹) := by
    rw [mul_pow, pow_mul, Complex.I_sq, mul_inv,
      show ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n by
        rw [inv_eq_of_mul_eq_one_left]; rw [← mul_pow]; norm_num]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, hcoef, hpow]
  ring

theorem negAxisBoutrouxPartialSum_ode_bound (μ : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C ≥ (0 : ℝ), ∀ z ≥ (1 : ℝ),
      |deriv (deriv (negAxisBoutrouxPartialSum μ N)) z -
        (2 * negAxisBoutrouxPartialSum μ N z ^ 3 - negAxisBoutrouxPartialSum μ N z -
          (3 * (μ : ℝ) / ((μ : ℝ) + 2)) * (deriv (negAxisBoutrouxPartialSum μ N) z / z) -
          ((μ : ℝ) * ((μ : ℝ) - 2) / ((μ : ℝ) + 2) ^ 2) *
            (negAxisBoutrouxPartialSum μ N z / z ^ 2))| ≤ C / z ^ (2 * N) := by
  obtain ⟨C, hC0, hC⟩ := prop_formal_boutroux_series μ hN
  refine ⟨C, hC0, fun z hz ↦ ?_⟩
  let u := boutrouxPartialSum μ N
  let v := negAxisBoutrouxPartialSum μ N
  have hu_diff : ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℂ u (Complex.I * t) := fun t ht ↦
    (hasDerivAt_boutrouxPartialSum (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr ht))).differentiableAt
  have hdu_diff : ∀ t : ℝ, t ≠ 0 → DifferentiableAt ℂ (deriv u) (Complex.I * t) := fun t ht ↦
    (hasDerivAt_deriv_boutrouxPartialSum (mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr ht))).differentiableAt
  have hray : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := fun t ↦ by
    simpa [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have hv_coe_deriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ (v s : ℂ)) (deriv u (Complex.I * t)) t := fun t ht ↦ by
    have hcomp : HasDerivAt (fun s : ℝ ↦ -Complex.I * u (Complex.I * (s : ℂ)))
        (-Complex.I * (Complex.I * deriv u (Complex.I * t))) t := by
      simpa only [Function.comp_def, smul_eq_mul] using
        ((hu_diff t ht).hasDerivAt.scomp t (hray t)).const_mul (-Complex.I)
    have hfun : (fun s : ℝ ↦ -Complex.I * u (Complex.I * (s : ℂ))) = fun s : ℝ ↦ (v s : ℂ) :=
      funext fun s ↦ (negAxisBoutrouxPartialSum_coe μ N s).symm
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    calc -Complex.I * (Complex.I * deriv u (Complex.I * t))
        = -(Complex.I ^ 2) * deriv u (Complex.I * t) := by ring
      _ = deriv u (Complex.I * t) := by rw [Complex.I_sq]; ring
  have hv_deriv_coe : ∀ t : ℝ, t ≠ 0 → ((deriv v t : ℝ) : ℂ) = deriv u (Complex.I * t) :=
    fun t ht ↦ by
      have hre : HasDerivAt v ((deriv u (Complex.I * t)).re) t := by
        simpa [Function.comp_def] using
          (Complex.reCLM.hasFDerivAt (x := (v t : ℂ))).comp_hasDerivAt t (hv_coe_deriv t ht)
      exact (congrArg Complex.ofReal hre.deriv).trans (hre.ofReal_comp.unique (hv_coe_deriv t ht))
  have hz0 : z ≠ 0 := by linarith
  have hv_d2_coe :
      ((deriv (deriv v) z : ℝ) : ℂ) = Complex.I * deriv (deriv u) (Complex.I * z) := by
    have hev : (fun t : ℝ ↦ ((deriv v t : ℝ) : ℂ)) =ᶠ[𝓝 z]
        fun t : ℝ ↦ deriv u (Complex.I * t) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with t ht using hv_deriv_coe t ht
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ deriv u (Complex.I * (t : ℂ)))
        (Complex.I * deriv (deriv u) (Complex.I * z)) z := by
      simpa only [Function.comp_def, smul_eq_mul] using
        (hdu_diff z hz0).hasDerivAt.scomp z (hray z)
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ ((deriv v t : ℝ) : ℂ))
        (Complex.I * deriv (deriv u) (Complex.I * z)) z :=
      hd_rhs.congr_of_eventuallyEq hev
    have hre : HasDerivAt (deriv v) ((Complex.I * deriv (deriv u) (Complex.I * z)).re) z := by
      simpa [Function.comp_def] using
        (Complex.reCLM.hasFDerivAt (x := ((deriv v z : ℝ) : ℂ))).comp_hasDerivAt z hd_lhs
    exact (congrArg Complex.ofReal hre.deriv).trans (hre.ofReal_comp.unique hd_lhs)
  have hIz_norm : 1 ≤ ‖Complex.I * (z : ℂ)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact hz
  have hbd := hC (Complex.I * (z : ℂ)) hIz_norm
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    at hbd
  have hres_eq : boutrouxResidual μ u (Complex.I * (z : ℂ)) = -Complex.I *
      ((deriv (deriv v) z - (2 * v z ^ 3 - v z -
        (3 * (μ : ℝ) / ((μ : ℝ) + 2)) * (deriv v z / z) -
        ((μ : ℝ) * ((μ : ℝ) - 2) / ((μ : ℝ) + 2) ^ 2) * (v z / z ^ 2)) : ℝ) : ℂ) := by
    have hu_val : u (Complex.I * (z : ℂ)) = Complex.I * (v z : ℂ) := by
      have h := negAxisBoutrouxPartialSum_coe μ N z
      calc u (Complex.I * z) = Complex.I * (-Complex.I * u (Complex.I * z)) := by
            rw [← mul_assoc, show Complex.I * -Complex.I = -(Complex.I ^ 2) by ring,
              Complex.I_sq]; ring
        _ = Complex.I * (v z : ℂ) := by rw [← h]
    have hdu_val : deriv u (Complex.I * (z : ℂ)) = ((deriv v z : ℝ) : ℂ) :=
      (hv_deriv_coe z hz0).symm
    have hd2u_val : deriv (deriv u) (Complex.I * (z : ℂ)) =
        -Complex.I * ((deriv (deriv v) z : ℝ) : ℂ) := by
      rw [hv_d2_coe, ← mul_assoc, show -Complex.I * Complex.I = -(Complex.I ^ 2) by ring,
        Complex.I_sq]; ring
    have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [boutrouxResidual_apply, hu_val, hdu_val, hd2u_val]
    push_cast
    field_simp [Complex.I_ne_zero, hz_c]
    rw [hI2]
    ring
  rw [hres_eq, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    at hbd
  exact hbd

end FormalBoutrouxSeries

/-! ### 3. Appendix A: Electro-Diffusion System (`eqn:ED1`–`eqn:EDFinal`) -/

section ElectroDiffusion

theorem electroDiffusion_sum_deriv {lam A₀ eps : ℝ} {cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam (fun x ↦ A₀ + eps * x) (fun x ↦ A₀ + eps * x)
      cpos cneg E) (x : ℝ) :
    deriv (fun t ↦ cpos t + cneg t) x =
      deriv (fun t ↦ (lam ^ 2 / 2) * E t ^ 2 + eps * t ^ 2 + 2 * A₀ * t) x := by
  rw [isElectroDiffusionSystem_iff] at hsys
  rcases hsys with ⟨hcpos, hcneg, hE, hcp, hcn, hE'⟩
  have hEdiff : Differentiable ℝ E := hE.differentiable (by decide)
  have h1d : HasDerivAt (fun t ↦ cpos t + cneg t)
      (E x * (cpos x - cneg x) + 2 * A₀ + 2 * eps * x) x := by
    refine (hcpos.differentiableAt.hasDerivAt.add hcneg.differentiableAt.hasDerivAt).congr_deriv ?_
    rw [hcp x, hcn x]; ring
  have h2d : HasDerivAt (fun t ↦ (lam ^ 2 / 2) * E t ^ 2 + eps * t ^ 2 + 2 * A₀ * t)
      (lam ^ 2 * deriv E x * E x + 2 * eps * x + 2 * A₀) x := by
    have hdE := ((hEdiff.differentiableAt.hasDerivAt.pow 2).const_mul (lam ^ 2 / 2)).add
      ((hasDerivAt_pow 2 x).const_mul eps) |>.add ((hasDerivAt_id x).const_mul (2 * A₀))
    refine hdE.congr_deriv ?_
    simp only [Nat.cast_ofNat, mul_one]; ring
  rw [h1d.deriv, h2d.deriv, hE' x]; ring

private lemma electroDiffusion_sum_diff_deriv {lam A₀ eps : ℝ} {cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam (fun x ↦ A₀ + eps * x) (fun x ↦ A₀ + eps * x)
      cpos cneg E) :
    Differentiable ℝ (fun x ↦ (cpos x + cneg x) -
      ((lam ^ 2 / 2) * E x ^ 2 + eps * x ^ 2 + 2 * A₀ * x)) ∧
    ∀ x : ℝ, deriv (fun t ↦ (cpos t + cneg t) -
      ((lam ^ 2 / 2) * E t ^ 2 + eps * t ^ 2 + 2 * A₀ * t)) x = 0 := by
  have hsys' := hsys
  rw [isElectroDiffusionSystem_iff] at hsys
  rcases hsys with ⟨hcpos, hcneg, hE, _, _, _⟩
  have hEdiff : Differentiable ℝ E := hE.differentiable (by decide)
  have h1 : Differentiable ℝ (fun x ↦ cpos x + cneg x) := hcpos.add hcneg
  have h2 : Differentiable ℝ (fun x ↦ (lam ^ 2 / 2) * E x ^ 2 + eps * x ^ 2 + 2 * A₀ * x) :=
    (((hEdiff.pow 2).const_mul (lam ^ 2 / 2)).add
      ((differentiable_id.pow 2).const_mul eps)).add (differentiable_id.const_mul (2 * A₀))
  refine ⟨h1.sub h2, fun x ↦ ?_⟩
  rw [deriv_fun_sub (h1 x) (h2 x), electroDiffusion_sum_deriv hsys' x, sub_self]

private lemma electroDiffusion_sum_eq_const_at_zero {lam A₀ eps : ℝ} {cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam (fun x ↦ A₀ + eps * x) (fun x ↦ A₀ + eps * x)
      cpos cneg E) (x : ℝ) :
    cpos x + cneg x = (lam ^ 2 / 2) * E x ^ 2 + eps * x ^ 2 + 2 * A₀ * x +
      (cpos 0 + cneg 0 - (lam ^ 2 / 2) * E 0 ^ 2) := by
  obtain ⟨hdiff, hderiv⟩ := electroDiffusion_sum_diff_deriv hsys
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv x 0
  linarith

theorem electroDiffusion_sum_integrated {lam A₀ eps : ℝ} {cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam (fun x ↦ A₀ + eps * x) (fun x ↦ A₀ + eps * x)
      cpos cneg E) :
    ∃ C : ℝ, ∀ x : ℝ, cpos x + cneg x = (lam ^ 2 / 2) * E x ^ 2 + eps * x ^ 2 + 2 * A₀ * x + C :=
  ⟨cpos 0 + cneg 0 - (lam ^ 2 / 2) * E 0 ^ 2, electroDiffusion_sum_eq_const_at_zero hsys⟩

theorem electroDiffusion_deriv_deriv {lam : ℝ} {A cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam A A cpos cneg E) (x : ℝ) :
    lam ^ 2 * deriv (deriv E) x = E x * (cpos x + cneg x) := by
  rw [isElectroDiffusionSystem_iff] at hsys
  rcases hsys with ⟨hcpos, hcneg, hE, hcp, hcn, hE'⟩
  have hd2 : Differentiable ℝ (deriv E) := hE.differentiable_deriv_two
  have hlhs : HasDerivAt (fun t ↦ lam ^ 2 * deriv E t) (lam ^ 2 * deriv (deriv E) x) x :=
    hd2.differentiableAt.hasDerivAt.const_mul (lam ^ 2)
  have hrhs : HasDerivAt (fun t ↦ cpos t - cneg t) (E x * (cpos x + cneg x)) x := by
    refine (hcpos.differentiableAt.hasDerivAt.sub hcneg.differentiableAt.hasDerivAt).congr_deriv ?_
    rw [hcp x, hcn x]; ring
  have heq : (fun t ↦ lam ^ 2 * deriv E t) = fun t ↦ cpos t - cneg t := funext hE'
  rw [heq] at hlhs
  exact hlhs.unique hrhs

theorem electroDiffusion_second_order_ode {lam A₀ eps : ℝ} {cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam (fun x ↦ A₀ + eps * x) (fun x ↦ A₀ + eps * x)
      cpos cneg E) :
    (∀ x : ℝ, lam ^ 2 * deriv (deriv E) x = E x * (cpos x + cneg x)) ∧
      ∃ C : ℝ, ∀ x : ℝ, lam ^ 2 * deriv (deriv E) x =
        (lam ^ 2 / 2) * E x ^ 3 + (eps * x ^ 2 + 2 * A₀ * x + C) * E x := by
  refine ⟨electroDiffusion_deriv_deriv hsys, ?_⟩
  obtain ⟨C, hC⟩ := electroDiffusion_sum_integrated hsys
  refine ⟨C, fun x ↦ ?_⟩
  rw [electroDiffusion_deriv_deriv hsys x, hC x]; ring

theorem electroDiffusion_second_order_ode_zero_const {lam A₀ eps : ℝ} {cpos cneg E : ℝ → ℝ}
    (hsys : IsElectroDiffusionSystem lam (fun x ↦ A₀ + eps * x) (fun x ↦ A₀ + eps * x)
      cpos cneg E)
    (h0 : cpos 0 + cneg 0 = (lam ^ 2 / 2) * E 0 ^ 2) (x : ℝ) :
    lam ^ 2 * deriv (deriv E) x = (lam ^ 2 / 2) * E x ^ 3 + (eps * x ^ 2 + 2 * A₀ * x) * E x := by
  have hsum := electroDiffusion_sum_eq_const_at_zero hsys x
  rw [h0, sub_self, add_zero] at hsum
  rw [electroDiffusion_deriv_deriv hsys x, hsum]; ring

end ElectroDiffusion

end Papers.arxiv_2209_01523
