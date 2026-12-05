module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Cole, Stuart J. Hall, Rachael
   Pirie, "Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian",
   arXiv:2201.04230 (v1), https://arxiv.org/abs/2201.04230. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_04230.RayleighRitzAndStiffness
public import Papers.arxiv_2201_04230.StereographicRotation

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Determinant
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# `PSU(2)` Action on Spherical Harmonics and Gram Matrix Integral Reduction

Formalization of Section 3 (`eqn:A_integral`, Step 1, Lemma 3.1, and Step 2) of
Daniel J. Cole, Stuart J. Hall, and Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I:
Spectrum of the Laplacian* (`arXiv:2201.04230v1`), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **`PSU(2)` action and Lemma 3.1**: Möbius map `psu2Map α β`, explicit representation matrices
   `psu2Mat1` (`3 × 3`) and `psu2Mat2` (`5 × 5`), invariance of `f₀`, equivariance of
   `⟨f₁, f₂, f₃⟩` and `⟨f₄, f₅, f₆, f₇, f₈⟩` (`lemma_3_1_psu2_action`), and a concrete
   non-vacuity witness (`α = 3/5`, `β = 4/5 * I`, `z = 1 + I`).
2. **Step 1 pullback of `gramEntryIntegral`**: pullback parameters `psu2PullbackDenomL`,
   `psu2PullbackA`, `psu2PullbackB`, `psu2PullbackC`, disc image theorem `image_closedBall_psu2Map`,
   complex-to-real Jacobian `psu2Map_abs_det_fderiv`, and `gramEntryIntegral_psu2_reduction`.
3. **Step 2 polar and contour integration**: angular integral `thetaIntegral`, polar conversion
   `gramEntryIntegral_closedBall_zero_eq_polar`, contour conversion
   `thetaIntegral_eq_circleIntegral`, quadratic denominator discriminant and poles
   (`thetaPoleDisc`, `thetaPoleIn`, `thetaPoleOut`) with radial separation `‖w_in‖ < 1 < ‖w_out‖`,
   and closed-form residue evaluation `thetaIntegral_const_one` for the constant numerator `P = 1`,
   plus full disc evaluation `gramEntryIntegral_closedBall_zero_const_one` and unit-sphere witness
   `gramEntryIntegral_unitSphere_factor_two_discrepancy`.
-/

public section

namespace Papers.arxiv_2201_04230

open Complex Matrix MeasureTheory Metric Set WeierstrassMinimalSurface
open scoped Real

noncomputable section

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma one_add_norm_sq_pos' (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity

/-! ### 1. `PSU(2)` Möbius action `γ` and Lemma 3.1 -/

section PSU2Action

/-- `PSU(2)` Möbius transformation `γ(z) = (α z + β) / (-star β z + α)` for `α : ℝ`, `β : ℂ`. -/
def psu2Map (α : ℝ) (β z : ℂ) : ℂ := ((α : ℂ) * z + β) / (-star β * z + (α : ℂ))

/-- Definitional unfolding of `psu2Map`. -/
theorem psu2Map_def (α : ℝ) (β z : ℂ) :
    psu2Map α β z = ((α : ℂ) * z + β) / (-star β * z + (α : ℂ)) := by rfl

/-- Evaluation formula for `psu2Map`. -/
@[simp, grind =]
theorem psu2Map_apply (α : ℝ) (β z : ℂ) :
    psu2Map α β z = ((α : ℂ) * z + β) / (-star β * z + (α : ℂ)) := by rfl

/-- `psu2Map α β` agrees with `WeierstrassMinimalSurface.su2Mobius (α : ℂ) (-star β)`. -/
theorem psu2Map_eq_su2Mobius (α : ℝ) (β z : ℂ) :
    psu2Map α β z = su2Mobius (α : ℂ) (-star β) z := by
  rw [psu2Map_apply, su2Mobius_apply, star_neg, star_star, sub_neg_eq_add, Complex.star_def,
    Complex.conj_ofReal]

/-- Compatibility with `rotMobius` from `StereographicRotation`. -/
theorem rotMobius_eq_psu2Map (v : EuclideanSpace ℝ (Fin 3)) (w : ℂ) :
    rotMobius v w = psu2Map (rotAlpha v) (rotBeta v) w := by
  rw [rotMobius_def, psu2Map_eq_su2Mobius]

/-- Three-dimensional `PSU(2)` representation matrix `M₁` on `⟨f₁, f₂, f₃⟩`. -/
def psu2Mat1 (α : ℝ) (β : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![((α : ℂ) ^ 2 - (star β) ^ 2).re, ((α : ℂ) ^ 2 + (star β) ^ 2).im,
        -(2 * (α : ℂ) * star β).re],
      ![-((α : ℂ) ^ 2 - (star β) ^ 2).im, ((α : ℂ) ^ 2 + (star β) ^ 2).re,
        2 * ((α : ℂ) * star β).im],
      ![((α : ℂ) * β + star ((α : ℂ) * β)).re, 2 * ((α : ℂ) * β).im, α ^ 2 - ‖β‖ ^ 2]]

/-- Definitional unfolding of `psu2Mat1`. -/
theorem psu2Mat1_def (α : ℝ) (β : ℂ) : psu2Mat1 α β =
    Matrix.of
      ![![((α : ℂ) ^ 2 - (star β) ^ 2).re, ((α : ℂ) ^ 2 + (star β) ^ 2).im,
          -(2 * (α : ℂ) * star β).re],
        ![-((α : ℂ) ^ 2 - (star β) ^ 2).im, ((α : ℂ) ^ 2 + (star β) ^ 2).re,
          2 * ((α : ℂ) * star β).im],
        ![((α : ℂ) * β + star ((α : ℂ) * β)).re, 2 * ((α : ℂ) * β).im,
          α ^ 2 - ‖β‖ ^ 2]] := by rfl

/-- Entry evaluation formula for `psu2Mat1`. -/
@[simp, grind =]
theorem psu2Mat1_apply (α : ℝ) (β : ℂ) (i j : Fin 3) : psu2Mat1 α β i j =
    ![![((α : ℂ) ^ 2 - (star β) ^ 2).re, ((α : ℂ) ^ 2 + (star β) ^ 2).im,
        -(2 * (α : ℂ) * star β).re],
      ![-((α : ℂ) ^ 2 - (star β) ^ 2).im, ((α : ℂ) ^ 2 + (star β) ^ 2).re,
        2 * ((α : ℂ) * star β).im],
      ![((α : ℂ) * β + star ((α : ℂ) * β)).re, 2 * ((α : ℂ) * β).im,
        α ^ 2 - ‖β‖ ^ 2]] i j := by rfl

/-- Five-dimensional `PSU(2)` representation matrix `M₂` on `⟨f₄, f₅, f₆, f₇, f₈⟩`. -/
def psu2Mat2 (α : ℝ) (β : ℂ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let m31 : ℝ := 4 * α * β.re * (1 - 2 * (β ^ 2).re)
  let m41 : ℝ := 4 * α * (star β).im * (1 + 2 * (β ^ 2).re)
  let m32 : ℝ := 2 * α * β.im * (α ^ 2 - 2 * (β ^ 2).re - ‖β‖ ^ 2)
  let m42 : ℝ := 2 * α * β.re * (α ^ 2 + 2 * (β ^ 2).re - ‖β‖ ^ 2)
  let m33 : ℝ := α ^ 4 - 6 * α ^ 2 * β.re ^ 2 + β.re ^ 4 - β.im ^ 4
  let m44 : ℝ := α ^ 4 - 6 * α ^ 2 * β.im ^ 2 + β.im ^ 4 - β.re ^ 4
  Matrix.of
    ![![((α : ℂ) ^ 4 + β ^ 4).re, (β ^ 2).re * (β ^ 2).im,
        α * β.re * (2 * (β ^ 2).re - 1), α * β.im * (2 * (β ^ 2).re + 1),
        6 * α ^ 2 * (β ^ 2).re],
      ![4 * (β ^ 2).re * (β ^ 2).im, ((α : ℂ) ^ 4 - β ^ 4).re, -m32, -m42,
        12 * α ^ 2 * (β ^ 2).im],
      ![m31, m32, m33, (β ^ 2).im * (‖β‖ ^ 2 - 3 * α ^ 2), 12 * β.re * (α - 2 * α ^ 3)],
      ![m41, m42, (β ^ 2).im * (‖β‖ ^ 2 - 3 * α ^ 2), m44, 12 * β.im * (α - 2 * α ^ 3)],
      ![2 * α ^ 2 * (β ^ 2).re, α ^ 2 * (β ^ 2).im, α * β.re * (α ^ 2 - ‖β‖ ^ 2),
        α * β.im * (α ^ 2 - ‖β‖ ^ 2), 1 - 6 * ‖(α : ℂ) * β‖ ^ 2]]

/-- Definitional unfolding of `psu2Mat2`. -/
theorem psu2Mat2_def (α : ℝ) (β : ℂ) : psu2Mat2 α β =
    let m31 : ℝ := 4 * α * β.re * (1 - 2 * (β ^ 2).re)
    let m41 : ℝ := 4 * α * (star β).im * (1 + 2 * (β ^ 2).re)
    let m32 : ℝ := 2 * α * β.im * (α ^ 2 - 2 * (β ^ 2).re - ‖β‖ ^ 2)
    let m42 : ℝ := 2 * α * β.re * (α ^ 2 + 2 * (β ^ 2).re - ‖β‖ ^ 2)
    let m33 : ℝ := α ^ 4 - 6 * α ^ 2 * β.re ^ 2 + β.re ^ 4 - β.im ^ 4
    let m44 : ℝ := α ^ 4 - 6 * α ^ 2 * β.im ^ 2 + β.im ^ 4 - β.re ^ 4
    Matrix.of
      ![![((α : ℂ) ^ 4 + β ^ 4).re, (β ^ 2).re * (β ^ 2).im,
          α * β.re * (2 * (β ^ 2).re - 1), α * β.im * (2 * (β ^ 2).re + 1),
          6 * α ^ 2 * (β ^ 2).re],
        ![4 * (β ^ 2).re * (β ^ 2).im, ((α : ℂ) ^ 4 - β ^ 4).re, -m32, -m42,
          12 * α ^ 2 * (β ^ 2).im],
        ![m31, m32, m33, (β ^ 2).im * (‖β‖ ^ 2 - 3 * α ^ 2), 12 * β.re * (α - 2 * α ^ 3)],
        ![m41, m42, (β ^ 2).im * (‖β‖ ^ 2 - 3 * α ^ 2), m44, 12 * β.im * (α - 2 * α ^ 3)],
        ![2 * α ^ 2 * (β ^ 2).re, α ^ 2 * (β ^ 2).im, α * β.re * (α ^ 2 - ‖β‖ ^ 2),
          α * β.im * (α ^ 2 - ‖β‖ ^ 2), 1 - 6 * ‖(α : ℂ) * β‖ ^ 2]] := by rfl

/-- Entry evaluation formula for `psu2Mat2`. -/
@[simp, grind =]
theorem psu2Mat2_apply (α : ℝ) (β : ℂ) (i j : Fin 5) : psu2Mat2 α β i j =
    (let m31 : ℝ := 4 * α * β.re * (1 - 2 * (β ^ 2).re)
    let m41 : ℝ := 4 * α * (star β).im * (1 + 2 * (β ^ 2).re)
    let m32 : ℝ := 2 * α * β.im * (α ^ 2 - 2 * (β ^ 2).re - ‖β‖ ^ 2)
    let m42 : ℝ := 2 * α * β.re * (α ^ 2 + 2 * (β ^ 2).re - ‖β‖ ^ 2)
    let m33 : ℝ := α ^ 4 - 6 * α ^ 2 * β.re ^ 2 + β.re ^ 4 - β.im ^ 4
    let m44 : ℝ := α ^ 4 - 6 * α ^ 2 * β.im ^ 2 + β.im ^ 4 - β.re ^ 4
    ![![((α : ℂ) ^ 4 + β ^ 4).re, (β ^ 2).re * (β ^ 2).im,
        α * β.re * (2 * (β ^ 2).re - 1), α * β.im * (2 * (β ^ 2).re + 1),
        6 * α ^ 2 * (β ^ 2).re],
      ![4 * (β ^ 2).re * (β ^ 2).im, ((α : ℂ) ^ 4 - β ^ 4).re, -m32, -m42,
        12 * α ^ 2 * (β ^ 2).im],
      ![m31, m32, m33, (β ^ 2).im * (‖β‖ ^ 2 - 3 * α ^ 2), 12 * β.re * (α - 2 * α ^ 3)],
      ![m41, m42, (β ^ 2).im * (‖β‖ ^ 2 - 3 * α ^ 2), m44, 12 * β.im * (α - 2 * α ^ 3)],
      ![2 * α ^ 2 * (β ^ 2).re, α ^ 2 * (β ^ 2).im, α * β.re * (α ^ 2 - ‖β‖ ^ 2),
        α * β.im * (α ^ 2 - ‖β‖ ^ 2), 1 - 6 * ‖(α : ℂ) * β‖ ^ 2]]) i j := by rfl

/-- The constant spherical harmonic `f₀ = 1` is invariant under `psu2Map α β`. -/
theorem psu2Map_f0 (α : ℝ) (β z : ℂ) :
    harmonicTestFun 0 (psu2Map α β z) = harmonicTestFun 0 z := by
  simp

private lemma su2_norm_param {α : ℝ} {β : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1) :
    ‖(α : ℂ)‖ ^ 2 + ‖-star β‖ ^ 2 = 1 := by
  simpa [Complex.norm_real, norm_neg, norm_star] using hsu

/-- Action of `psu2Map α β` on the stereographic coordinate vector `![X, Y, Z]`. -/
theorem psu2Map_coord_vec {α : ℝ} {β z : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : -star β * z + (α : ℂ) ≠ 0) :
    ![coordX (psu2Map α β z), coordY (psu2Map α β z), coordZ (psu2Map α β z)] =
      (psu2Mat1 α β)ᵀ *ᵥ ![coordX z, coordY z, coordZ z] := by
  set N : ℂ := (α : ℂ) * z + β
  set D : ℂ := -star β * z + (α : ℂ)
  have hD_ne : ‖D‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have h1z : 1 + ‖z‖ ^ 2 ≠ 0 := (one_add_norm_sq_pos' z).ne'
  have hsum : ‖D‖ ^ 2 + ‖N‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
    have hpy := norm_su2_denom_sq_add_num_sq (α : ℂ) (-star β) z
    rwa [su2_norm_param hsu, one_mul, star_neg, star_star, sub_neg_eq_add, Complex.star_def,
      Complex.conj_ofReal] at hpy
  have hden : 1 + ‖psu2Map α β z‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖D‖ ^ 2 := by
    rw [psu2Map_apply, norm_div, div_pow, one_add_div hD_ne, hsum]
  have hdiv : psu2Map α β z = (N * star D) / ((‖D‖ ^ 2 : ℝ) : ℂ) := by
    have hmap : psu2Map α β z = N / D := by rw [psu2Map_apply]
    rw [hmap, div_eq_mul_inv, Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.star_def,
      ← mul_assoc, Complex.ofReal_inv, ← div_eq_mul_inv]
  have hre : (N * star D).re =
      (α ^ 2 - (β.re ^ 2 - β.im ^ 2)) * z.re + (-2 * β.re * β.im) * z.im +
        α * β.re * (1 - (z.re ^ 2 + z.im ^ 2)) := by
    simp only [N, D, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : (N * star D).im =
      (-2 * β.re * β.im) * z.re + (α ^ 2 + (β.re ^ 2 - β.im ^ 2)) * z.im +
        α * β.im * (1 - (z.re ^ 2 + z.im ^ 2)) := by
    simp only [N, D, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hdiff : ‖D‖ ^ 2 - ‖N‖ ^ 2 =
      -4 * α * β.re * z.re - 4 * α * β.im * z.im +
        (α ^ 2 - (β.re ^ 2 + β.im ^ 2)) * (1 - (z.re ^ 2 + z.im ^ 2)) := by
    simp only [N, D, complex_norm_sq_eq, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hzsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq_eq z
  have hβsq : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := complex_norm_sq_eq β
  ext k; fin_cases k
  · dsimp
    rw [coordX_apply, hden, hdiv, Complex.div_ofReal_re, hre, coordX_apply, coordY_apply,
      coordZ_apply]
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, psu2Mat1_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq, hzsq]
    field_simp [hD_ne, h1z]
    ring
  · dsimp
    rw [coordY_apply, hden, hdiv, Complex.div_ofReal_im, him, coordX_apply, coordY_apply,
      coordZ_apply]
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, psu2Mat1_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq, hzsq]
    field_simp [hD_ne, h1z]
    ring
  · dsimp
    rw [coordZ_apply, hden, psu2Map_apply, norm_div, div_pow, one_sub_div hD_ne,
      div_div_div_cancel_right₀ hD_ne, hdiff, coordX_apply, coordY_apply, coordZ_apply]
    simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, psu2Mat1_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, hzsq, hβsq]
    field_simp [h1z]
    ring

/-- Action of `psu2Map α β` on the 3-dimensional spherical harmonic span `⟨f₁, f₂, f₃⟩`. -/
theorem psu2Map_lin_span_eq {α : ℝ} {β z : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : -star β * z + (α : ℂ) ≠ 0) (vF : Fin 3 → ℝ) :
    ∑ i : Fin 3, vF i * harmonicTestFun ⟨i.1 + 1, by omega⟩ (psu2Map α β z) =
      ∑ j : Fin 3, (psu2Mat1 α β *ᵥ vF) j * harmonicTestFun ⟨j.1 + 1, by omega⟩ z := by
  have hvec := psu2Map_coord_vec hsu hz
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have h2 := congrFun hvec 2
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [show (⟨(0 : Fin 3).1 + 1, by omega⟩ : Fin 9) = 1 from rfl,
    show (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 9) = 2 from rfl,
    show (⟨(2 : Fin 3).1 + 1, by omega⟩ : Fin 9) = 3 from rfl,
    harmonicTestFun_one, harmonicTestFun_two, harmonicTestFun_three]
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
  ring

private lemma mat1_coord_expand {α : ℝ} {β z : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : -star β * z + (α : ℂ) ≠ 0) :
    let X := coordX z; let Y := coordY z; let Z := coordZ z
    let b1 := β.re; let b2 := β.im
    coordX (psu2Map α β z) =
        (α ^ 2 - (b1 ^ 2 - b2 ^ 2)) * X + (-2 * b1 * b2) * Y + (2 * α * b1) * Z ∧
      coordY (psu2Map α β z) =
        (-2 * b1 * b2) * X + (α ^ 2 + (b1 ^ 2 - b2 ^ 2)) * Y + (2 * α * b2) * Z ∧
      coordZ (psu2Map α β z) =
        (-2 * α * b1) * X + (-2 * α * b2) * Y + (α ^ 2 - (b1 ^ 2 + b2 ^ 2)) * Z := by
  have hvec := psu2Map_coord_vec hsu hz
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have h2 := congrFun hvec 2
  have hβsq : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := complex_norm_sq_eq β
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, psu2Mat1_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq, hβsq] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Action of `psu2Map α β` on the 5-dimensional spherical harmonic vector
`![f₄, f₅, f₆, f₇, f₈]`. -/
theorem psu2Map_quad_vec {α : ℝ} {β z : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : -star β * z + (α : ℂ) ≠ 0) :
    ![harmonicTestFun 4 (psu2Map α β z), harmonicTestFun 5 (psu2Map α β z),
        harmonicTestFun 6 (psu2Map α β z), harmonicTestFun 7 (psu2Map α β z),
        harmonicTestFun 8 (psu2Map α β z)] =
      (psu2Mat2 α β)ᵀ *ᵥ
        ![harmonicTestFun 4 z, harmonicTestFun 5 z, harmonicTestFun 6 z,
          harmonicTestFun 7 z, harmonicTestFun 8 z] := by
  obtain ⟨hXp, hYp, hZp⟩ := mat1_coord_expand hsu hz
  have hs : coordX z ^ 2 + coordY z ^ 2 + coordZ z ^ 2 = 1 :=
    coordX_sq_add_coordY_sq_add_coordZ_sq z
  have hs' : coordX (psu2Map α β z) ^ 2 + coordY (psu2Map α β z) ^ 2 +
      coordZ (psu2Map α β z) ^ 2 = 1 :=
    coordX_sq_add_coordY_sq_add_coordZ_sq (psu2Map α β z)
  have hβsq : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := complex_norm_sq_eq β
  have hβ2_re : (β ^ 2).re = β.re ^ 2 - β.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  have hβ2_im : (β ^ 2).im = 2 * β.re * β.im := by rw [sq, Complex.mul_im]; ring
  have hβ4_re : (β ^ 4).re = (β.re ^ 2 - β.im ^ 2) ^ 2 - (2 * β.re * β.im) ^ 2 := by
    rw [show β ^ 4 = β ^ 2 * β ^ 2 by ring, Complex.mul_re, hβ2_re, hβ2_im]; ring
  have hα4_re : ((α : ℂ) ^ 4).re = α ^ 4 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hαβ : ‖(α : ℂ) * β‖ ^ 2 = α ^ 2 * (β.re ^ 2 + β.im ^ 2) := by
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, hβsq]
  have hα2 : α ^ 2 = 1 - β.re ^ 2 - β.im ^ 2 := by
    rw [hβsq] at hsu; linarith
  have hα3 : α ^ 3 = α * (1 - β.re ^ 2 - β.im ^ 2) := by
    rw [show α ^ 3 = α * α ^ 2 by ring, hα2]
  have hα4 : α ^ 4 = (1 - β.re ^ 2 - β.im ^ 2) ^ 2 := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hα2]
  have h8 : 3 * coordZ z ^ 2 - 1 = 2 * coordZ z ^ 2 - coordX z ^ 2 - coordY z ^ 2 := by
    linarith
  have h8' : 3 * coordZ (psu2Map α β z) ^ 2 - 1 =
      2 * coordZ (psu2Map α β z) ^ 2 - coordX (psu2Map α β z) ^ 2 -
        coordY (psu2Map α β z) ^ 2 := by
    linarith
  ext k; fin_cases k <;> dsimp <;>
    simp only [harmonicTestFun_four, harmonicTestFun_five, harmonicTestFun_six,
      harmonicTestFun_seven, harmonicTestFun_eight, Matrix.mulVec_apply_eq_sum,
      Matrix.transpose_apply, psu2Mat2_apply, Fin.sum_univ_five, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  · rw [hXp, hYp, h8]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_im, hβ2_re, hβ2_im, hβ4_re,
      hα4_re]
    ring_nf; simp only [hα4, hα3, hα2]; ring
  · rw [hXp, hYp, h8]
    simp only [Complex.sub_re, hβ2_re, hβ2_im, hβ4_re, hα4_re, hβsq]
    ring_nf
  · rw [hXp, hZp, h8]
    simp only [hβ2_re, hβ2_im, hβsq]
    ring_nf; simp only [hα4, hα3, hα2]; ring
  · rw [hYp, hZp, h8]
    simp only [hβ2_re, hβ2_im, hβsq]
    ring_nf; simp only [hα4, hα3, hα2]; ring
  · rw [h8', hXp, hYp, hZp, h8]
    simp only [hβ2_re, hβ2_im, hαβ]
    ring_nf; simp only [hα4, hα3, hα2]; ring

/-- Action of `psu2Map α β` on the 5-dimensional spherical harmonic span `⟨f₄, f₅, f₆, f₇, f₈⟩`. -/
theorem psu2Map_quad_span_eq {α : ℝ} {β z : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : -star β * z + (α : ℂ) ≠ 0) (wG : Fin 5 → ℝ) :
    ∑ i : Fin 5, wG i * harmonicTestFun ⟨i.1 + 4, by omega⟩ (psu2Map α β z) =
      ∑ j : Fin 5, (psu2Mat2 α β *ᵥ wG) j * harmonicTestFun ⟨j.1 + 4, by omega⟩ z := by
  have hvec := psu2Map_quad_vec hsu hz
  have h0 := congrFun hvec 0
  have h1 := congrFun hvec 1
  have h2 := congrFun hvec 2
  have h3 := congrFun hvec 3
  have h4 := congrFun hvec 4
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, harmonicTestFun_four,
    harmonicTestFun_five, harmonicTestFun_six, harmonicTestFun_seven,
    harmonicTestFun_eight] at h0 h1 h2 h3 h4
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [show (⟨(0 : Fin 5).1 + 4, by omega⟩ : Fin 9) = 4 from rfl,
    show (⟨(1 : Fin 5).1 + 4, by omega⟩ : Fin 9) = 5 from rfl,
    show (⟨(2 : Fin 5).1 + 4, by omega⟩ : Fin 9) = 6 from rfl,
    show (⟨(3 : Fin 5).1 + 4, by omega⟩ : Fin 9) = 7 from rfl,
    show (⟨(4 : Fin 5).1 + 4, by omega⟩ : Fin 9) = 8 from rfl,
    harmonicTestFun_four, harmonicTestFun_five, harmonicTestFun_six,
    harmonicTestFun_seven, harmonicTestFun_eight]
  rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
    Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_five,
    Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five, Fin.sum_univ_five,
    h0, h1, h2, h3, h4]
  ring

/-- **Lemma 3.1**: `PSU(2)` equivariance of the constant, linear (`3`-dim), and quadratic (`5`-dim)
spherical harmonic trial subspaces under `psu2Map α β`. -/
theorem lemma_3_1_psu2_action {α : ℝ} {β z : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hz : -star β * z + (α : ℂ) ≠ 0) :
    harmonicTestFun 0 (psu2Map α β z) = harmonicTestFun 0 z ∧
      (∀ vF : Fin 3 → ℝ,
        ∑ i : Fin 3, vF i * harmonicTestFun ⟨i.1 + 1, by omega⟩ (psu2Map α β z) =
          ∑ j : Fin 3, (psu2Mat1 α β *ᵥ vF) j * harmonicTestFun ⟨j.1 + 1, by omega⟩ z) ∧
      (∀ wG : Fin 5 → ℝ,
        ∑ i : Fin 5, wG i * harmonicTestFun ⟨i.1 + 4, by omega⟩ (psu2Map α β z) =
          ∑ j : Fin 5, (psu2Mat2 α β *ᵥ wG) j * harmonicTestFun ⟨j.1 + 4, by omega⟩ z) :=
  ⟨psu2Map_f0 α β z, psu2Map_lin_span_eq hsu hz, psu2Map_quad_span_eq hsu hz⟩

/-- Non-vacuity witness for Lemma 3.1 at `α = 3/5`, `β = 4/5 * I`, `z = 1 + I`. -/
theorem lemma_3_1_psu2_action_witness :
    let α : ℝ := 3 / 5
    let β : ℂ := ((4 / 5 : ℝ) : ℂ) * Complex.I
    let z : ℂ := 1 + Complex.I
    α ^ 2 + ‖β‖ ^ 2 = 1 ∧ -star β * z + (α : ℂ) ≠ 0 ∧
      ![coordX (psu2Map α β z), coordY (psu2Map α β z), coordZ (psu2Map α β z)] =
        (psu2Mat1 α β)ᵀ *ᵥ ![coordX z, coordY z, coordZ z] ∧
      ![harmonicTestFun 4 (psu2Map α β z), harmonicTestFun 5 (psu2Map α β z),
          harmonicTestFun 6 (psu2Map α β z), harmonicTestFun 7 (psu2Map α β z),
          harmonicTestFun 8 (psu2Map α β z)] =
        (psu2Mat2 α β)ᵀ *ᵥ
          ![harmonicTestFun 4 z, harmonicTestFun 5 z, harmonicTestFun 6 z,
            harmonicTestFun 7 z, harmonicTestFun 8 z] := by
  intro α β z
  have hsu : α ^ 2 + ‖β‖ ^ 2 = 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by norm_num)]
    norm_num [α]
  have hz : -star β * z + (α : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [α, β, z] at him
  exact ⟨hsu, hz, psu2Map_coord_vec hsu hz, psu2Map_quad_vec hsu hz⟩

end PSU2Action

/-! ### 2. Step 1: Reduction of `gramEntryIntegral` via `PSU(2)` Change of Variables -/

section Step1Reduction

/-- Gram matrix integral `I = ∫_D X^p Y^q Z^s * (2 C / (‖z - A‖^2 + B)^2) dz`. -/
def gramEntryIntegral (D : Set ℂ) (p q s : ℕ) (A : ℂ) (B C : ℝ) : ℝ :=
  ∫ z in D, coordX z ^ p * coordY z ^ q * coordZ z ^ s * (2 * C / (‖z - A‖ ^ 2 + B) ^ 2)

/-- Definitional unfolding of `gramEntryIntegral`. -/
theorem gramEntryIntegral_def (D : Set ℂ) (p q s : ℕ) (A : ℂ) (B C : ℝ) :
    gramEntryIntegral D p q s A B C =
      ∫ z in D, coordX z ^ p * coordY z ^ q * coordZ z ^ s *
        (2 * C / (‖z - A‖ ^ 2 + B) ^ 2) := by rfl

/-- Normalization denominator `L = ‖α + A * star β‖^2 + B * ‖β‖^2` in Step 1. -/
def psu2PullbackDenomL (α : ℝ) (β A : ℂ) (B : ℝ) : ℝ :=
  ‖(α : ℂ) + A * star β‖ ^ 2 + B * ‖β‖ ^ 2

/-- Definitional unfolding of `psu2PullbackDenomL`. -/
theorem psu2PullbackDenomL_def (α : ℝ) (β A : ℂ) (B : ℝ) :
    psu2PullbackDenomL α β A B = ‖(α : ℂ) + A * star β‖ ^ 2 + B * ‖β‖ ^ 2 := by rfl

/-- Pulled-back center parameter `A_tilde` in Step 1. -/
def psu2PullbackA (α : ℝ) (β A : ℂ) (B : ℝ) : ℂ :=
  -(star ((α : ℂ) + A * star β) * (β - (α : ℂ) * A) + (B : ℂ) * (-β) * (α : ℂ)) /
    (psu2PullbackDenomL α β A B : ℂ)

/-- Definitional unfolding of `psu2PullbackA`. -/
theorem psu2PullbackA_def (α : ℝ) (β A : ℂ) (B : ℝ) : psu2PullbackA α β A B =
    -(star ((α : ℂ) + A * star β) * (β - (α : ℂ) * A) + (B : ℂ) * (-β) * (α : ℂ)) /
      (psu2PullbackDenomL α β A B : ℂ) := by rfl

/-- Pulled-back positive shift parameter `B_tilde = B / L^2` in Step 1. -/
def psu2PullbackB (α : ℝ) (β A : ℂ) (B : ℝ) : ℝ := B / psu2PullbackDenomL α β A B ^ 2

/-- Definitional unfolding of `psu2PullbackB`. -/
theorem psu2PullbackB_def (α : ℝ) (β A : ℂ) (B : ℝ) :
    psu2PullbackB α β A B = B / psu2PullbackDenomL α β A B ^ 2 := by rfl

/-- Pulled-back scale parameter `C_tilde = C / L^2` in Step 1. -/
def psu2PullbackC (α : ℝ) (β A : ℂ) (B C : ℝ) : ℝ := C / psu2PullbackDenomL α β A B ^ 2

/-- Definitional unfolding of `psu2PullbackC`. -/
theorem psu2PullbackC_def (α : ℝ) (β A : ℂ) (B C : ℝ) :
    psu2PullbackC α β A B C = C / psu2PullbackDenomL α β A B ^ 2 := by rfl

/-- Strict positivity of `psu2PullbackDenomL` when `α^2 + ‖β‖^2 = 1` and `0 < B`. -/
theorem psu2PullbackDenomL_pos {α : ℝ} {β A : ℂ} {B : ℝ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hB : 0 < B) : 0 < psu2PullbackDenomL α β A B := by
  rw [psu2PullbackDenomL_def]
  by_cases hβ : β = 0
  · subst hβ
    simp only [star_zero, mul_zero, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsu ⊢
    linarith
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos hB (pow_pos (norm_pos_iff.mpr hβ) 2))

/-- Strict positivity of `psu2PullbackB` when `α^2 + ‖β‖^2 = 1` and `0 < B`. -/
theorem psu2PullbackB_pos {α : ℝ} {β A : ℂ} {B : ℝ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1) (hB : 0 < B) :
    0 < psu2PullbackB α β A B :=
  div_pos hB (pow_pos (psu2PullbackDenomL_pos hsu hB) 2)

/-- Strict positivity of `psu2PullbackC` when `α^2 + ‖β‖^2 = 1`, `0 < B`, and `0 < C`. -/
theorem psu2PullbackC_pos {α : ℝ} {β A : ℂ} {B C : ℝ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hB : 0 < B) (hC : 0 < C) : 0 < psu2PullbackC α β A B C :=
  div_pos hC (pow_pos (psu2PullbackDenomL_pos hsu hB) 2)

/-- Complex derivative of `psu2Map α β` when `α^2 + ‖β‖^2 = 1` and `-star β * w + α ≠ 0`. -/
theorem hasDerivAt_psu2Map {α : ℝ} {β w : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hw : -star β * w + (α : ℂ) ≠ 0) :
    HasDerivAt (psu2Map α β) (1 / (-star β * w + (α : ℂ)) ^ 2) w := by
  have h := hasDerivAt_su2Mobius (α : ℂ) (-star β) w (by simpa using hw)
  rw [su2_norm_param hsu, Complex.ofReal_one] at h
  rw [show psu2Map α β = su2Mobius (α : ℂ) (-star β) from funext (psu2Map_eq_su2Mobius α β)]
  simpa using h

/-- Pointwise real Jacobian determinant of `psu2Map α β` via
`ContinuousLinearMap.det_restrictScalars_smulRight_one`. -/
theorem psu2Map_abs_det_fderiv {α : ℝ} {β w : ℂ} :
    |(ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (1 / (-star β * w + (α : ℂ)) ^ 2)).restrictScalars ℝ |>.det| =
      1 / ‖-star β * w + (α : ℂ)‖ ^ 4 := by
  rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, abs_of_nonneg (sq_nonneg _),
    norm_div, norm_one, norm_pow, div_pow, one_pow, ← pow_mul]

private lemma psu2_avoid_pole_closedBall {α : ℝ} {β : ℂ} {R : ℝ}
    (hδ : 0 < α ^ 2 - R ^ 2 * ‖β‖ ^ 2) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) R) :
    -star β * w + (α : ℂ) ≠ 0 := by
  intro heq
  have hα : (α : ℂ) = star β * w := by linear_combination heq
  have hn := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hα
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, mul_pow, norm_star] at hn
  rw [mem_closedBall, dist_zero_right] at hw
  have hw2 : ‖w‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg w]
  have hle : ‖β‖ ^ 2 * ‖w‖ ^ 2 ≤ R ^ 2 * ‖β‖ ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg _)
  linarith

private lemma psu2_injOn_closedBall {α : ℝ} {β : ℂ} {R : ℝ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    (hδ : 0 < α ^ 2 - R ^ 2 * ‖β‖ ^ 2) :
    InjOn (psu2Map α β) (closedBall (0 : ℂ) R) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have h1 := (su2Mobius_inv_left (su2_norm_param hsu)
    (by simpa using psu2_avoid_pole_closedBall hδ hw₁)).2
  have h2 := (su2Mobius_inv_left (su2_norm_param hsu)
    (by simpa using psu2_avoid_pole_closedBall hδ hw₂)).2
  rw [← psu2Map_eq_su2Mobius] at h1 h2
  rw [← h1, ← h2, heq]

private lemma psu2_disc_sq_identity {α : ℝ} {β : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    {R δ : ℝ} (hδ_def : δ = α ^ 2 - R ^ 2 * ‖β‖ ^ 2) (hδ : δ ≠ 0) (z : ℂ) :
    let a : ℂ := (((1 + R ^ 2) * α : ℝ) : ℂ) * β / (δ : ℂ)
    δ ^ 2 * ‖z - a‖ ^ 2 - R ^ 2 =
      δ * (‖(α : ℂ) * z - β‖ ^ 2 - R ^ 2 * ‖star β * z + (α : ℂ)‖ ^ 2) := by
  intro a
  have h1 : α ^ 2 + (β.re ^ 2 + β.im ^ 2) = 1 := by
    rw [← complex_norm_sq_eq]; exact hsu
  have hmul : (δ : ℂ) * (z - a) =
      (δ : ℂ) * z - (((1 + R ^ 2) * α : ℝ) : ℂ) * β := by
    dsimp only [a]; rw [mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hδ)]
  rw [show δ ^ 2 * ‖z - a‖ ^ 2 = ‖(δ : ℂ) * (z - a)‖ ^ 2 by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs], hmul]
  simp only [complex_norm_sq_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hδ_def]
  linear_combination (R ^ 2 * (α ^ 2 + β.re ^ 2 + β.im ^ 2 + 1)) * h1

/-- Image of `closedBall 0 R` under `psu2Map α β` equals `closedBall a r` when
`δ = α^2 - R^2 * ‖β‖^2 > 0`. -/
theorem image_closedBall_psu2Map {α : ℝ} {β : ℂ} (hsu : α ^ 2 + ‖β‖ ^ 2 = 1)
    {R : ℝ} (hR : 0 ≤ R) (hδ : 0 < α ^ 2 - R ^ 2 * ‖β‖ ^ 2) :
    let δ : ℝ := α ^ 2 - R ^ 2 * ‖β‖ ^ 2
    let a : ℂ := (((1 + R ^ 2) * α : ℝ) : ℂ) * β / (δ : ℂ)
    let r : ℝ := R / δ
    psu2Map α β '' closedBall (0 : ℂ) R = closedBall a r := by
  intro δ a r
  have hr_nn : 0 ≤ r := div_nonneg hR hδ.le
  have hinv_norm : ‖(α : ℂ)‖ ^ 2 + ‖star β‖ ^ 2 = 1 := by
    simpa [Complex.norm_real, norm_star] using hsu
  ext z
  rw [mem_closedBall, dist_eq_norm]
  constructor
  · rintro ⟨w, hwR, rfl⟩
    have hwpole := psu2_avoid_pole_closedBall hδ hwR
    have hinv := su2Mobius_inv_left (su2_norm_param hsu) (by simpa using hwpole)
    have hzpole : star β * psu2Map α β w + (α : ℂ) ≠ 0 := by
      simpa [psu2Map_eq_su2Mobius] using hinv.1
    have hw_eq : su2Mobius (α : ℂ) (star β) (psu2Map α β w) = w := by
      simpa [psu2Map_eq_su2Mobius] using hinv.2
    have hnorm : ‖su2Mobius (α : ℂ) (star β) (psu2Map α β w)‖ ≤ R := by
      rw [hw_eq]; simpa [mem_closedBall, dist_zero_right] using hwR
    rw [su2Mobius_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_star,
      norm_div, div_le_iff₀ (norm_pos_iff.mpr hzpole)] at hnorm
    have hle : ‖(α : ℂ) * psu2Map α β w - β‖ ^ 2 ≤
        R ^ 2 * ‖star β * psu2Map α β w + (α : ℂ)‖ ^ 2 := by
      nlinarith [norm_nonneg ((α : ℂ) * psu2Map α β w - β),
        norm_nonneg (star β * psu2Map α β w + (α : ℂ))]
    have hid := psu2_disc_sq_identity hsu (R := R) rfl hδ.ne' (psu2Map α β w)
    have hsq : ‖psu2Map α β w - a‖ ^ 2 ≤ (R / δ) ^ 2 := by
      rw [div_pow, le_div_iff₀' (pow_pos hδ 2)]
      nlinarith [sub_nonpos.mpr hle]
    nlinarith [norm_nonneg (psu2Map α β w - a)]
  · intro hz
    have hsq : ‖z - a‖ ^ 2 ≤ (R / δ) ^ 2 := by
      nlinarith [norm_nonneg (z - a)]
    have hle : δ ^ 2 * ‖z - a‖ ^ 2 - R ^ 2 ≤ 0 := by
      rw [div_pow, le_div_iff₀' (pow_pos hδ 2)] at hsq; linarith
    have hid := psu2_disc_sq_identity hsu (R := R) rfl hδ.ne' z
    have hquad : ‖(α : ℂ) * z - β‖ ^ 2 - R ^ 2 * ‖star β * z + (α : ℂ)‖ ^ 2 ≤ 0 := by
      nlinarith
    have hzpole : star β * z + (α : ℂ) ≠ 0 := by
      intro hz0
      have hpy := norm_su2_denom_sq_add_num_sq (α : ℂ) (star β) z
      rw [hinv_norm, one_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_star,
        hz0, norm_zero, zero_pow two_ne_zero, zero_add] at hpy
      rw [hz0, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero, hpy] at hquad
      linarith [one_add_norm_sq_pos' z]
    have hinv := su2Mobius_inv_left hinv_norm (by simpa [Complex.star_def] using hzpole)
    refine ⟨su2Mobius (α : ℂ) (star β) z, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, su2Mobius_apply, Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, star_star, norm_div, div_le_iff₀ (norm_pos_iff.mpr hzpole)]
      nlinarith [norm_nonneg ((α : ℂ) * z - β),
        mul_nonneg hR (norm_nonneg (star β * z + (α : ℂ)))]
    · simpa [psu2Map_eq_su2Mobius] using hinv.2

private lemma psu2_denom_pullback_identity {α : ℝ} {β A : ℂ} {B : ℝ}
    (hsu : α ^ 2 + ‖β‖ ^ 2 = 1) (hB : 0 < B) {w : ℂ} (hw : -star β * w + (α : ℂ) ≠ 0) :
    (‖psu2Map α β w - A‖ ^ 2 + B) * ‖-star β * w + (α : ℂ)‖ ^ 2 =
      psu2PullbackDenomL α β A B * (‖w - psu2PullbackA α β A B‖ ^ 2 + psu2PullbackB α β A B) := by
  set D : ℂ := -star β * w + (α : ℂ)
  set u : ℂ := (α : ℂ) + A * star β
  set v : ℂ := β - (α : ℂ) * A
  set L : ℝ := psu2PullbackDenomL α β A B
  have hL_pos : 0 < L := psu2PullbackDenomL_pos hsu hB
  have hsub : psu2Map α β w - A = (u * w + v) / D := by
    rw [psu2Map_apply, div_sub' hw]; congr 1; simp [u, v, D]; ring
  have hD_ne : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  rw [hsub, norm_div, div_pow, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hD_ne)]
  have hA_mul : (L : ℂ) * (w - psu2PullbackA α β A B) =
      (L : ℂ) * w + (star u * v + (B : ℂ) * (-β) * (α : ℂ)) := by
    rw [psu2PullbackA_def, mul_sub, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hL_pos.ne')]
    simp only [L, u, v]; ring
  have hLag : L * (‖w - psu2PullbackA α β A B‖ ^ 2 + psu2PullbackB α β A B) =
      (‖(L : ℂ) * w + (star u * v + (B : ℂ) * (-β) * (α : ℂ))‖ ^ 2 + B) / L := by
    rw [psu2PullbackB_def, ← hA_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    change L * (‖w - psu2PullbackA α β A B‖ ^ 2 + B / L ^ 2) = _
    field_simp [hL_pos.ne']
  rw [hLag, eq_div_iff hL_pos.ne']
  have h1 : α ^ 2 + (β.re ^ 2 + β.im ^ 2) = 1 := by
    rw [← complex_norm_sq_eq]; exact hsu
  have hβsq : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := complex_norm_sq_eq β
  simp only [L, psu2PullbackDenomL_def, u, v, D, complex_norm_sq_eq, hβsq, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  linear_combination B * (α ^ 2 + β.re ^ 2 + β.im ^ 2 + 1) * h1

/-- **Step 1 Reduction (`eqn:A_integral`)**: pulling back `gramEntryIntegral` over the disc
`closedBall a r = psu2Map α β '' closedBall 0 R` gives an integral over `closedBall 0 R` with
transformed parameters `psu2PullbackA`, `psu2PullbackB`, `psu2PullbackC`. -/
theorem gramEntryIntegral_psu2_reduction {α : ℝ} {β A : ℂ} {B C R : ℝ}
    (hsu : α ^ 2 + ‖β‖ ^ 2 = 1) (hB : 0 < B) (hR : 0 ≤ R)
    (hδ : 0 < α ^ 2 - R ^ 2 * ‖β‖ ^ 2) (p q s : ℕ) :
    let δ : ℝ := α ^ 2 - R ^ 2 * ‖β‖ ^ 2
    let a : ℂ := (((1 + R ^ 2) * α : ℝ) : ℂ) * β / (δ : ℂ)
    let r : ℝ := R / δ
    gramEntryIntegral (closedBall a r) p q s A B C =
      ∫ w in closedBall (0 : ℂ) R,
        coordX (psu2Map α β w) ^ p * coordY (psu2Map α β w) ^ q *
          coordZ (psu2Map α β w) ^ s *
          (2 * psu2PullbackC α β A B C /
            (‖w - psu2PullbackA α β A B‖ ^ 2 + psu2PullbackB α β A B) ^ 2) := by
  intro δ a r
  rw [gramEntryIntegral_def, ← image_closedBall_psu2Map hsu hR hδ]
  have hf' : ∀ w ∈ closedBall (0 : ℂ) R, HasFDerivWithinAt (psu2Map α β)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (1 / (-star β * w + (α : ℂ)) ^ 2)).restrictScalars ℝ) (closedBall (0 : ℂ) R) w :=
    fun w hw ↦
      ((hasDerivAt_psu2Map hsu (psu2_avoid_pole_closedBall hδ hw)).hasFDerivAt.restrictScalars
        ℝ).hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
    hf' (psu2_injOn_closedBall hsu hδ)]
  refine setIntegral_congr_fun measurableSet_closedBall fun w hw ↦ ?_
  have hwpole := psu2_avoid_pole_closedBall hδ hw
  have hiden := psu2_denom_pullback_identity (A := A) hsu hB hwpole
  have hden_eq : (‖psu2Map α β w - A‖ ^ 2 + B) ^ 2 * ‖-star β * w + (α : ℂ)‖ ^ 4 =
      psu2PullbackDenomL α β A B ^ 2 *
        (‖w - psu2PullbackA α β A B‖ ^ 2 + psu2PullbackB α β A B) ^ 2 := by
    calc (‖psu2Map α β w - A‖ ^ 2 + B) ^ 2 * ‖-star β * w + (α : ℂ)‖ ^ 4
        = ((‖psu2Map α β w - A‖ ^ 2 + B) * ‖-star β * w + (α : ℂ)‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [hiden, mul_pow]
  rw [smul_eq_mul, psu2Map_abs_det_fderiv, psu2PullbackC_def]
  have h1 : 1 / ‖-star β * w + (α : ℂ)‖ ^ 4 * (2 * C / (‖psu2Map α β w - A‖ ^ 2 + B) ^ 2) =
      2 * (C / psu2PullbackDenomL α β A B ^ 2) /
        (‖w - psu2PullbackA α β A B‖ ^ 2 + psu2PullbackB α β A B) ^ 2 := by
    rw [div_mul_div_comm, one_mul,
      mul_comm (‖-star β * w + (α : ℂ)‖ ^ 4) ((‖psu2Map α β w - A‖ ^ 2 + B) ^ 2),
      hden_eq, ← div_div, mul_div_assoc']
  calc 1 / ‖-star β * w + (α : ℂ)‖ ^ 4 *
        (coordX (psu2Map α β w) ^ p * coordY (psu2Map α β w) ^ q *
          coordZ (psu2Map α β w) ^ s * (2 * C / (‖psu2Map α β w - A‖ ^ 2 + B) ^ 2))
      = coordX (psu2Map α β w) ^ p * coordY (psu2Map α β w) ^ q *
          coordZ (psu2Map α β w) ^ s *
          (1 / ‖-star β * w + (α : ℂ)‖ ^ 4 * (2 * C / (‖psu2Map α β w - A‖ ^ 2 + B) ^ 2)) := by
        ring
    _ = _ := by rw [h1]

end Step1Reduction

/-! ### 3. Step 2: Polar Reduction, Contour Integral `Θ(r)`, and Residue Evaluation -/

section Step2Contour

/-- Angular integral `Θ(r)` over `[0, 2π]` in Step 2 (`lines 600–603`). -/
def thetaIntegral (P : ℝ → ℝ → ℝ) (A : ℂ) (B r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, P (r * Real.cos θ) (r * Real.sin θ) /
    (r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ - 2 * A.im * r * Real.sin θ) ^ 2

/-- Definitional unfolding of `thetaIntegral`. -/
theorem thetaIntegral_def (P : ℝ → ℝ → ℝ) (A : ℂ) (B r : ℝ) :
    thetaIntegral P A B r =
      ∫ θ in (0 : ℝ)..2 * π, P (r * Real.cos θ) (r * Real.sin θ) /
        (r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ - 2 * A.im * r * Real.sin θ) ^ 2 := by
  rfl

private lemma norm_sq_circleMap_sub_add (A : ℂ) (B r θ : ℝ) :
    ‖circleMap 0 r θ - A‖ ^ 2 + B =
      r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ - 2 * A.im * r * Real.sin θ := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [circleMap, zero_add, Complex.exp_mul_I, complex_norm_sq_eq, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination r ^ 2 * htrig

/-- **Step 2 Polar Conversion (`lines 598, 619`)**: polar-coordinate reduction of
`gramEntryIntegral (closedBall 0 R)` as a radial integral of `(r / (1 + r^2)^(p+q+s)) * Θ(r)`. -/
theorem gramEntryIntegral_closedBall_zero_eq_polar {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B)
    (p q s : ℕ) (A : ℂ) (C : ℝ) :
    gramEntryIntegral (closedBall (0 : ℂ) R) p q s A B C =
      ∫ r in (0 : ℝ)..R, (r / (1 + r ^ 2) ^ (p + q + s)) *
        thetaIntegral
          (fun u v ↦ 2 * C * (2 * u) ^ p * (2 * v) ^ q * (1 - (u ^ 2 + v ^ 2)) ^ s)
          A B r := by
  let f : ℂ → ℝ := fun z ↦
    coordX z ^ p * coordY z ^ q * coordZ z ^ s * (2 * C / (‖z - A‖ ^ 2 + B) ^ 2)
  have hS : closedBall (0 : ℂ) R = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ R} := by
    ext z; simp [mem_closedBall, dist_zero_right, norm_nonneg]
  have hf_cont : Continuous f := by
    have hX : Continuous coordX := by
      simp_rw [funext coordX_apply]
      exact (continuous_const.mul Complex.continuous_re).div
        (continuous_const.add (continuous_norm.pow 2)) fun z ↦ (one_add_norm_sq_pos' z).ne'
    have hY : Continuous coordY := by
      simp_rw [funext coordY_apply]
      exact (continuous_const.mul Complex.continuous_im).div
        (continuous_const.add (continuous_norm.pow 2)) fun z ↦ (one_add_norm_sq_pos' z).ne'
    have hZ : Continuous coordZ := by
      simp_rw [funext coordZ_apply]
      exact (continuous_const.sub (continuous_norm.pow 2)).div
        (continuous_const.add (continuous_norm.pow 2)) fun z ↦ (one_add_norm_sq_pos' z).ne'
    refine (((hX.pow p).mul (hY.pow q)).mul (hZ.pow s)).mul ?_
    refine continuous_const.div ?_ fun z ↦ pow_ne_zero 2 (by positivity)
    exact ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2).add
      continuous_const |>.pow 2
  rw [gramEntryIntegral_def, hS,
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl hR hf_cont.continuousOn]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  dsimp only [smul_eq_mul]
  have hper : Function.Periodic (fun θ ↦ f (circleMap 0 r θ)) (2 * π) := fun θ ↦ by
    simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hexp : Complex.exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
      rw [Complex.exp_mul_I]; norm_cast; simp [Real.cos_two_pi, Real.sin_two_pi]
    rw [hexp, mul_one]
  have hint_shift :
      (∫ θ in -π..π, f (circleMap 0 r θ)) = ∫ θ in (0 : ℝ)..2 * π, f (circleMap 0 r θ) := by
    simpa [show (-π : ℝ) + 2 * π = π by ring, zero_add] using
      hper.intervalIntegral_add_eq (-π) 0
  rw [hint_shift, thetaIntegral_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [f]
  have hc_re : (circleMap 0 r θ).re = r * Real.cos θ := by
    rw [circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hc_im : (circleMap 0 r θ).im = r * Real.sin θ := by
    rw [circleMap, zero_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  have hc_norm : ‖circleMap 0 r θ‖ ^ 2 = r ^ 2 := by
    rw [norm_circleMap_zero, sq_abs]
  have htrig : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have h1r : 1 + r ^ 2 ≠ 0 := by positivity
  simp only [coordX_apply, coordY_apply, coordZ_apply, hc_re, hc_im, hc_norm,
    norm_sq_circleMap_sub_add, htrig, div_pow]
  rw [pow_add, pow_add]
  field_simp [h1r]

/-- **Step 2 Contour Conversion (`lines 606, 610`)**: expresses `thetaIntegral P A B r` as a unit
circle contour integral in `w = exp (I θ)`. -/
theorem thetaIntegral_eq_circleIntegral (P : ℝ → ℝ → ℝ) (P_C : ℂ → ℂ → ℂ)
    (hPC : ∀ u v : ℝ, P_C (u : ℂ) (v : ℂ) = ((P u v : ℝ) : ℂ)) (A : ℂ) {B : ℝ}
    (hB : 0 < B) {r : ℝ} (_hr : 0 ≤ r) :
    (thetaIntegral P A B r : ℂ) =
      -I * ∮ w in C(0, 1),
        w * P_C ((r : ℂ) / 2 * (w + w⁻¹)) ((r : ℂ) / (2 * I) * (w - w⁻¹)) /
          (((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) * w - (r : ℂ) * star A * w ^ 2 -
            (r : ℂ) * A) ^ 2 := by
  rw [thetaIntegral_def, ← intervalIntegral.integral_ofReal, circleIntegral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  set w : ℂ := circleMap 0 1 θ
  have hw_ne : w ≠ 0 := circleMap_ne_center one_ne_zero
  have hw_exp : w = Complex.exp (θ * I) := by simp [w, circleMap]
  have hwinv : w⁻¹ = Complex.exp (-(θ * I)) := by
    rw [hw_exp, ← Complex.exp_neg]
  have hadd : w + w⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [hwinv, hw_exp, ← neg_mul, ← Complex.two_cos, ← Complex.ofReal_cos]
    push_cast; rfl
  have hsub : w - w⁻¹ = 2 * I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [hwinv, hw_exp, ← neg_mul]
    have hts := Complex.two_sin (θ : ℂ)
    rw [← Complex.ofReal_sin] at hts
    calc Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I)
        = -(I * I) * (Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I)) := by
          rw [I_mul_I, neg_neg, one_mul]
      _ = I * ((Complex.exp (-(θ : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) * I) := by ring
      _ = I * (2 * ((Real.sin θ : ℝ) : ℂ)) := by rw [← hts]
      _ = _ := by ring
  have hx : (r : ℂ) / 2 * (w + w⁻¹) = ((r * Real.cos θ : ℝ) : ℂ) := by
    rw [hadd]; push_cast; ring
  have hy : (r : ℂ) / (2 * I) * (w - w⁻¹) = ((r * Real.sin θ : ℝ) : ℂ) := by
    rw [hsub]; field_simp; push_cast; ring
  have hconj : star A * w + A * w⁻¹ =
      ((2 * A.re * Real.cos θ + 2 * A.im * Real.sin θ : ℝ) : ℂ) := by
    rw [hwinv, hw_exp, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp_rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  have hden_eq :
      ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) * w - (r : ℂ) * star A * w ^ 2 - (r : ℂ) * A =
        w * ((r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ -
          2 * A.im * r * Real.sin θ : ℝ) : ℂ) := by
    have hww : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
    calc ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) * w - (r : ℂ) * star A * w ^ 2 - (r : ℂ) * A
        = w * (((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) - (r : ℂ) * (star A * w + A * w⁻¹)) := by
          linear_combination (r : ℂ) * A * hww
      _ = _ := by rw [hconj]; push_cast; ring
  have hden_real :
      r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ - 2 * A.im * r * Real.sin θ ≠ 0 := by
    rw [← norm_sq_circleMap_sub_add]; positivity
  have hden_c :
      ((r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ -
        2 * A.im * r * Real.sin θ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_real
  rw [deriv_circleMap, smul_eq_mul, show circleMap 0 1 θ = w from rfl, hx, hy, hPC, hden_eq,
    mul_pow]
  have hI : -I * (w * I * (w * ((P (r * Real.cos θ) (r * Real.sin θ) : ℝ) : ℂ))) =
      w ^ 2 * ((P (r * Real.cos θ) (r * Real.sin θ) : ℝ) : ℂ) := by
    calc -I * (w * I * (w * ((P (r * Real.cos θ) (r * Real.sin θ) : ℝ) : ℂ)))
        = -(I * I) * (w ^ 2 * ((P (r * Real.cos θ) (r * Real.sin θ) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [I_mul_I, neg_neg, one_mul]
  rw [Complex.ofReal_div, Complex.ofReal_pow, ← mul_assoc, mul_div_assoc',
    mul_assoc (-I) (w * I) _, hI, mul_div_mul_left _ _ (pow_ne_zero 2 hw_ne)]

/-- Discriminant `(r^2 + ‖A‖^2 + B)^2 - 4 ‖A‖^2 r^2` of the quadratic denominator in `Θ(r)`. -/
def thetaPoleDisc (r : ℝ) (A : ℂ) (B : ℝ) : ℝ :=
  (r ^ 2 + ‖A‖ ^ 2 + B) ^ 2 - 4 * ‖A‖ ^ 2 * r ^ 2

/-- Definitional unfolding of `thetaPoleDisc`. -/
theorem thetaPoleDisc_def (r : ℝ) (A : ℂ) (B : ℝ) :
    thetaPoleDisc r A B = (r ^ 2 + ‖A‖ ^ 2 + B) ^ 2 - 4 * ‖A‖ ^ 2 * r ^ 2 := by rfl

/-- Inner root `w_in` of the quadratic denominator in `Θ(r)` (strictly inside the unit circle). -/
def thetaPoleIn (r : ℝ) (A : ℂ) (B : ℝ) : ℂ :=
  (-((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) + (Real.sqrt (thetaPoleDisc r A B) : ℂ)) /
    (2 * (-(r : ℂ) * star A))

/-- Definitional unfolding of `thetaPoleIn`. -/
theorem thetaPoleIn_def (r : ℝ) (A : ℂ) (B : ℝ) : thetaPoleIn r A B =
    (-((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) + (Real.sqrt (thetaPoleDisc r A B) : ℂ)) /
      (2 * (-(r : ℂ) * star A)) := by rfl

/-- Outer root `w_out` of the quadratic denominator in `Θ(r)` (strictly outside the unit circle). -/
def thetaPoleOut (r : ℝ) (A : ℂ) (B : ℝ) : ℂ :=
  (-((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) - (Real.sqrt (thetaPoleDisc r A B) : ℂ)) /
    (2 * (-(r : ℂ) * star A))

/-- Definitional unfolding of `thetaPoleOut`. -/
theorem thetaPoleOut_def (r : ℝ) (A : ℂ) (B : ℝ) : thetaPoleOut r A B =
    (-((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) - (Real.sqrt (thetaPoleDisc r A B) : ℂ)) /
      (2 * (-(r : ℂ) * star A)) := by rfl

/-- Positivity of `thetaPoleDisc r A B` whenever `0 < B`. -/
theorem thetaPoleDisc_pos (r : ℝ) (A : ℂ) {B : ℝ} (hB : 0 < B) :
    0 < thetaPoleDisc r A B := by
  rw [thetaPoleDisc_def,
    show (r ^ 2 + ‖A‖ ^ 2 + B) ^ 2 - 4 * ‖A‖ ^ 2 * r ^ 2 =
        (r ^ 2 - ‖A‖ ^ 2) ^ 2 + 2 * B * (r ^ 2 + ‖A‖ ^ 2) + B ^ 2 by ring]
  positivity

/-- Factorization of the quadratic contour denominator into `-r * star A * (w - w_in) * (w - w_out)`
when `r ≠ 0` and `A ≠ 0`. -/
theorem thetaPole_factorization {r : ℝ} (hr : r ≠ 0) {A : ℂ} (hA : A ≠ 0) {B : ℝ} (hB : 0 < B)
    (w : ℂ) :
    -(r : ℂ) * star A * (w - thetaPoleIn r A B) * (w - thetaPoleOut r A B) =
      ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) * w - (r : ℂ) * star A * w ^ 2 - (r : ℂ) * A := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hstarA : star A ≠ 0 := star_ne_zero.mpr hA
  have hnormA : ((‖A‖ ^ 2 : ℝ) : ℂ) = A * star A := by
    simpa [Complex.star_def] using (Complex.mul_conj' A).symm
  have hdisc : (Real.sqrt (thetaPoleDisc r A B) : ℂ) ^ 2 =
      ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) ^ 2 - 4 * (A * star A) * (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (thetaPoleDisc_pos r A hB).le, thetaPoleDisc_def,
      ← hnormA]
    push_cast; ring
  rw [thetaPoleIn_def, thetaPoleOut_def]
  field_simp [hr_c, hstarA]
  ring_nf
  rw [hdisc]; ring

/-- The outer root `thetaPoleOut r A B` lies strictly outside the unit circle when `0 < r`,
`A ≠ 0`, `0 < B`. -/
theorem one_lt_norm_thetaPoleOut {r : ℝ} (hr : 0 < r) {A : ℂ} (hA : A ≠ 0) {B : ℝ}
    (hB : 0 < B) : 1 < ‖thetaPoleOut r A B‖ := by
  set S : ℝ := r ^ 2 + ‖A‖ ^ 2 + B
  set D : ℝ := Real.sqrt (thetaPoleDisc r A B)
  have hS : 2 * r * ‖A‖ < S := by
    have hsq : 0 ≤ (r - ‖A‖) ^ 2 := sq_nonneg _
    dsimp only [S]; linarith
  have hD : 0 < D := Real.sqrt_pos.mpr (thetaPoleDisc_pos r A hB)
  have hnum : (-((S : ℝ) : ℂ) - (D : ℂ)) = -(((S + D : ℝ) : ℂ)) := by push_cast; ring
  have hden_pos : 0 < 2 * r * ‖A‖ := mul_pos (mul_pos two_pos hr) (norm_pos_iff.mpr hA)
  rw [thetaPoleOut_def, hnum, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_ofNat, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg hr.le, norm_star, ← mul_assoc]
  exact (one_lt_div hden_pos).mpr (by linarith)

/-- The inner root `thetaPoleIn r A B` lies strictly inside the unit circle when `0 < r`,
`A ≠ 0`, `0 < B`. -/
theorem norm_thetaPoleIn_lt_one {r : ℝ} (hr : 0 < r) {A : ℂ} (hA : A ≠ 0) {B : ℝ}
    (hB : 0 < B) : ‖thetaPoleIn r A B‖ < 1 := by
  have hout := one_lt_norm_thetaPoleOut hr hA hB
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hstarA : star A ≠ 0 := star_ne_zero.mpr hA
  have hnormA : ((‖A‖ ^ 2 : ℝ) : ℂ) = A * star A := by
    simpa [Complex.star_def] using (Complex.mul_conj' A).symm
  have hdisc : (Real.sqrt (thetaPoleDisc r A B) : ℂ) ^ 2 =
      ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) ^ 2 - 4 * (A * star A) * (r : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (thetaPoleDisc_pos r A hB).le, thetaPoleDisc_def,
      ← hnormA]
    push_cast; ring
  have hprod : thetaPoleIn r A B * thetaPoleOut r A B = A / star A := by
    rw [thetaPoleIn_def, thetaPoleOut_def]
    field_simp [hr_c, hstarA]
    ring_nf
    rw [hdisc]; ring
  have hnorm_prod : ‖thetaPoleIn r A B‖ * ‖thetaPoleOut r A B‖ = 1 := by
    rw [← norm_mul, hprod, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hA)]
  have hnorm_eq : ‖thetaPoleIn r A B‖ = 1 / ‖thetaPoleOut r A B‖ :=
    eq_one_div_of_mul_eq_one_left hnorm_prod
  rw [hnorm_eq]
  exact div_lt_one (lt_trans zero_lt_one hout) |>.mpr hout

private lemma hasDerivAt_thetaRat (c wOut w : ℂ) (hc : c ≠ 0) (hw : w ≠ wOut) :
    HasDerivAt (fun z : ℂ ↦ z / (c ^ 2 * (z - wOut) ^ 2))
      (-(w + wOut) / (c ^ 2 * (w - wOut) ^ 3)) w := by
  have hnum : HasDerivAt (fun z : ℂ ↦ z) 1 w := hasDerivAt_id w
  have hsub : HasDerivAt (fun z : ℂ ↦ z - wOut) 1 w := (hasDerivAt_id w).sub_const wOut
  have hden : HasDerivAt (fun z : ℂ ↦ c ^ 2 * (z - wOut) ^ 2)
      (c ^ 2 * (2 * (w - wOut) ^ (2 - 1) * 1)) w :=
    (hsub.pow 2).const_mul (c ^ 2)
  have hne : c ^ 2 * (w - wOut) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero 2 (sub_ne_zero.mpr hw))
  convert hnum.div hden hne using 1
  field_simp [hc, sub_ne_zero.mpr hw]
  ring

/-- **Step 2 Closed-Form Residue Evaluation (`P = 1`)**: for any `A : ℂ`, `0 < B`, `0 ≤ r`,
`thetaIntegral (fun _ _ ↦ 1) A B r = 2 π (r^2 + ‖A‖^2 + B) / thetaPoleDisc r A B ^ (3 / 2)`. -/
theorem thetaIntegral_const_one (A : ℂ) {B : ℝ} (hB : 0 < B) {r : ℝ} (hr : 0 ≤ r) :
    thetaIntegral (fun _ _ ↦ 1) A B r =
      2 * π * (r ^ 2 + ‖A‖ ^ 2 + B) / thetaPoleDisc r A B ^ ((3 : ℝ) / 2) := by
  have hdisc_pos : 0 < thetaPoleDisc r A B := thetaPoleDisc_pos r A hB
  have hrpow : thetaPoleDisc r A B ^ ((3 : ℝ) / 2) = Real.sqrt (thetaPoleDisc r A B) ^ 3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdisc_pos.le]
    norm_num
  by_cases hzero : r = 0 ∨ A = 0
  · have htrig_zero : ∀ θ : ℝ, 2 * A.re * r * Real.cos θ = 0 ∧ 2 * A.im * r * Real.sin θ = 0 := by
      intro θ
      rcases hzero with rfl | rfl <;> simp
    rw [thetaIntegral_def]
    have hcongr :
        (∫ θ in (0 : ℝ)..2 * π, 1 /
          (r ^ 2 + ‖A‖ ^ 2 + B - 2 * A.re * r * Real.cos θ - 2 * A.im * r * Real.sin θ) ^ 2) =
          ∫ _ in (0 : ℝ)..2 * π, (1 : ℝ) / (r ^ 2 + ‖A‖ ^ 2 + B) ^ 2 := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [(htrig_zero θ).1, (htrig_zero θ).2, sub_zero, sub_zero]
    have hdisc_eq : thetaPoleDisc r A B = (r ^ 2 + ‖A‖ ^ 2 + B) ^ 2 := by
      rw [thetaPoleDisc_def]
      rcases hzero with rfl | rfl <;> simp
    have hS_pos : 0 < r ^ 2 + ‖A‖ ^ 2 + B := by positivity
    rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, hrpow, hdisc_eq,
      Real.sqrt_sq hS_pos.le]
    field_simp [hS_pos.ne']
  · push Not at hzero
    obtain ⟨hr0, hA0⟩ := hzero
    have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hstarA : star A ≠ 0 := star_ne_zero.mpr hA0
    set c : ℂ := -(r : ℂ) * star A
    set wIn : ℂ := thetaPoleIn r A B
    set wOut : ℂ := thetaPoleOut r A B
    have hc_ne : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr_c) hstarA
    have hwIn_lt : ‖wIn‖ < 1 := norm_thetaPoleIn_lt_one hr_pos hA0 hB
    have hwIn_ball : wIn ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hwIn_lt
    have hwOut_gt : 1 < ‖wOut‖ := one_lt_norm_thetaPoleOut hr_pos hA0 hB
    let g : ℂ → ℂ := fun w ↦ w / (c ^ 2 * (w - wOut) ^ 2)
    have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) := fun w hw ↦ by
      rw [mem_closedBall, dist_zero_right] at hw
      have hne : w ≠ wOut := fun heq ↦ by rw [heq] at hw; linarith
      exact (hasDerivAt_thetaRat c wOut w hc_ne hne).differentiableAt.differentiableWithinAt
    have hwIn_ne_wOut : wIn ≠ wOut := fun heq ↦ by rw [heq] at hwIn_lt; linarith
    have hg_deriv : deriv g wIn = -(wIn + wOut) / (c ^ 2 * (wIn - wOut) ^ 3) :=
      (hasDerivAt_thetaRat c wOut wIn hc_ne hwIn_ne_wOut).deriv
    have hsum : wIn + wOut = -((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) / c := by
      dsimp only [wIn, wOut, c]
      rw [thetaPoleIn_def, thetaPoleOut_def]
      field_simp [hr_c, hstarA]
      ring
    have hdiff : wIn - wOut = (Real.sqrt (thetaPoleDisc r A B) : ℂ) / c := by
      dsimp only [wIn, wOut, c]
      rw [thetaPoleIn_def, thetaPoleOut_def]
      field_simp [hr_c, hstarA]
      ring
    have hD_c : (Real.sqrt (thetaPoleDisc r A B) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdisc_pos).ne'
    have hg_val : deriv g wIn =
        ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) / (Real.sqrt (thetaPoleDisc r A B) : ℂ) ^ 3 := by
      rw [hg_deriv, hsum, hdiff]
      field_simp [hc_ne, hD_c]
    have hcircle_congr :
        (∮ w in C(0, 1),
            w * (1 : ℂ) /
              (((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) * w - (r : ℂ) * star A * w ^ 2 -
                (r : ℂ) * A) ^ 2) =
          ∮ w in C(0, 1), (1 / (w - wIn) ^ (1 + 1)) • g w := by
      refine circleIntegral.integral_congr zero_le_one fun w hw ↦ ?_
      rw [mem_sphere_zero_iff_norm] at hw
      have hw_in_ne : w - wIn ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [← h, hw] at hwIn_lt; linarith
      have hw_out_ne : w - wOut ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        rw [← h, hw] at hwOut_gt; linarith
      have hfac : c * (w - wIn) * (w - wOut) =
          ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) * w - (r : ℂ) * star A * w ^ 2 - (r : ℂ) * A :=
        thetaPole_factorization hr_pos.ne' hA0 hB w
      rw [← hfac, mul_one, smul_eq_mul]
      dsimp only [g]
      field_simp [hc_ne, hw_in_ne, hw_out_ne]
    have hCauchy := hg_diff.circleIntegral_one_div_sub_pow_smul 1 hwIn_ball
    rw [Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one, smul_eq_mul, hg_val] at hCauchy
    have htheta_c := thetaIntegral_eq_circleIntegral (fun _ _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ rfl) A hB hr
    rw [hcircle_congr, hCauchy] at htheta_c
    have hfinal_c : ((thetaIntegral (fun _ _ ↦ 1) A B r : ℝ) : ℂ) =
        ((2 * π * (r ^ 2 + ‖A‖ ^ 2 + B) / Real.sqrt (thetaPoleDisc r A B) ^ 3 : ℝ) : ℂ) := by
      rw [htheta_c, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_pow]
      calc -I * (2 * ↑π * I *
            (((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) / (Real.sqrt (thetaPoleDisc r A B) : ℂ) ^ 3))
          = -(I * I) * (2 * ↑π * ((r ^ 2 + ‖A‖ ^ 2 + B : ℝ) : ℂ) /
              (Real.sqrt (thetaPoleDisc r A B) : ℂ) ^ 3) := by ring
        _ = _ := by rw [I_mul_I, neg_neg, one_mul]
    rw [hrpow]
    exact Complex.ofReal_inj.mp hfinal_c

/-- **Step 2 Closed-Form Disc Integral (`p = q = s = 0`, `A = 0`)**: evaluates
`gramEntryIntegral (closedBall (0 : ℂ) R) 0 0 0 0 B C` in closed form as
`2 * π * C * R ^ 2 / (B * (R ^ 2 + B))` for `0 ≤ R` and `0 < B`. -/
theorem gramEntryIntegral_closedBall_zero_const_one {R B : ℝ} (hR : 0 ≤ R) (hB : 0 < B)
    (C : ℝ) :
    gramEntryIntegral (closedBall (0 : ℂ) R) 0 0 0 0 B C =
      2 * π * C * R ^ 2 / (B * (R ^ 2 + B)) := by
  rw [gramEntryIntegral_closedBall_zero_eq_polar hR hB 0 0 0 0 C]
  have hcongr :
      (∫ r in (0 : ℝ)..R, (r / (1 + r ^ 2) ^ (0 + 0 + 0)) *
        thetaIntegral
          (fun u v ↦ 2 * C * (2 * u) ^ 0 * (2 * v) ^ 0 * (1 - (u ^ 2 + v ^ 2)) ^ 0) 0 B r) =
        ∫ r in (0 : ℝ)..R, 4 * π * C * r / (r ^ 2 + B) ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr_nn : 0 ≤ r := by
      rw [Set.uIcc_of_le hR] at hr
      exact hr.1
    have htheta_scale :
        thetaIntegral
          (fun u v ↦ 2 * C * (2 * u) ^ 0 * (2 * v) ^ 0 * (1 - (u ^ 2 + v ^ 2)) ^ 0) 0 B r =
          (2 * C) * thetaIntegral (fun _ _ ↦ 1) 0 B r := by
      simp only [thetaIntegral_def, pow_zero, mul_one]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      ring
    have hden_pos : 0 < r ^ 2 + B := by positivity
    have hdisc_rpow : thetaPoleDisc r 0 B ^ ((3 : ℝ) / 2) = (r ^ 2 + B) ^ 3 := by
      rw [thetaPoleDisc_def, norm_zero, zero_pow two_ne_zero, add_zero, mul_zero, zero_mul,
        sub_zero, ← Real.rpow_natCast (r ^ 2 + B) 2, ← Real.rpow_mul hden_pos.le,
        show ((2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [add_zero, add_zero, pow_zero, div_one, htheta_scale, thetaIntegral_const_one 0 hB hr_nn,
      norm_zero, zero_pow two_ne_zero, add_zero, hdisc_rpow]
    field_simp [hden_pos.ne']
    ring
  rw [hcongr]
  let F : ℝ → ℝ := fun r ↦ -2 * π * C / (r ^ 2 + B)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (4 * π * C * r / (r ^ 2 + B) ^ 2) r := by
    intro r _
    have hden_ne : r ^ 2 + B ≠ 0 := by positivity
    have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + B) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const B
    convert (hasDerivAt_const r (-2 * π * C)).div hd hden_ne using 1
    field_simp [hden_ne]
    ring
  have hcont : Continuous (fun r : ℝ ↦ 4 * π * C * r / (r ^ 2 + B) ^ 2) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r ↦ pow_ne_zero 2 (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
  dsimp only [F]
  rw [zero_pow two_ne_zero, zero_add]
  field_simp [hB.ne', (show R ^ 2 + B ≠ 0 by positivity)]
  ring

/-- **Unit-Sphere Factor-of-Two Witness (`B = 1`, `C = 4`)**: evaluating `gramEntryIntegral`
with `2 * C / (‖z - A‖^2 + B)^2` at `p = q = s = 0`, `A = 0`, `B = 1`, `C = 4` over
`closedBall 0 R` gives `8 * π * R ^ 2 / (1 + R ^ 2)`, twice the unit-sphere area
`4 * π * R ^ 2 / (1 + R ^ 2)`. -/
theorem gramEntryIntegral_unitSphere_factor_two_discrepancy {R : ℝ} (hR : 0 ≤ R) :
    gramEntryIntegral (closedBall (0 : ℂ) R) 0 0 0 0 1 4 = 8 * π * R ^ 2 / (1 + R ^ 2) := by
  rw [gramEntryIntegral_closedBall_zero_const_one hR one_pos 4]
  ring

end Step2Contour

end
end Papers.arxiv_2201_04230
end
