module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A New Proof For
   The Transformation Laws of Theta Functions", arXiv:2207.12806,
   https://arxiv.org/abs/2207.12806. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12806.ThetaFunctions
public import Papers.arxiv_2207_12806.Multipliers

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Complex.UpperHalfPlane.Cpow
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Theorem 1: Transformation Law for $\theta_1$ under $\mathrm{SL}_2(\mathbb{Z})$

This module formalizes Theorem 1 of `arXiv:2207.12806`, proving the transformation law for the
first Jacobi theta function $\theta_1(z, \tau)$ under every matrix
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$,
via Basil Gordon's propagation method on the generators $S$ and $T^m$:

1. Base case $A = S$ (`theta1_SL_smul_S`) via the inversion formula `theta1_inv_tau`.
2. Right and left shift propagation (`theta1_SL_smul_mul_T_zpow`, `theta1_SL_smul_T_zpow_mul`)
   via `theta1_add_right_int` and Lemma 1 (`theta1Multiplier_mul_T_zpow`).
3. $S$-propagation for $d > 0$ and $d < 0$ (`theta1_SL_smul_mul_S`, `theta1_SL_smul_mul_neg_S`)
   via `theta1_inv_tau`, `theta1_neg_left`, upper-half-plane branch-cut identities, and Lemma 2
   (`theta1Multiplier_mul_S_of_d_pos`, `theta1Multiplier_mul_neg_S_of_d_neg`).
4. Euclidean descent on $c > 0$ (`theta1_SL_smul`, `theta1_SL_smul_eq_div`) and the odd-$c$ /
   odd-$d$ Jacobi-symbol forms (`theta1_SL_smul_of_odd_c`, `theta1_SL_smul_of_odd_d`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2207_12806

open Complex Matrix
open scoped Real UpperHalfPlane MatrixGroups

/-! ### Private Matrix, Möbius, and Branch-Cut Helpers -/

private lemma sl_det_eq_one (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using A.det_coe

private lemma mul_T_zpow_entries (A : SL(2, ℤ)) (m : ℤ) :
    (A * ModularGroup.T ^ m) 0 0 = A 0 0 ∧
      (A * ModularGroup.T ^ m) 0 1 = A 0 0 * m + A 0 1 ∧
      (A * ModularGroup.T ^ m) 1 0 = A 1 0 ∧
      (A * ModularGroup.T ^ m) 1 1 = A 1 0 * m + A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma T_zpow_mul_entries (k : ℤ) (A : SL(2, ℤ)) :
    (ModularGroup.T ^ k * A) 0 0 = A 0 0 + k * A 1 0 ∧
      (ModularGroup.T ^ k * A) 0 1 = A 0 1 + k * A 1 1 ∧
      (ModularGroup.T ^ k * A) 1 0 = A 1 0 ∧
      (ModularGroup.T ^ k * A) 1 1 = A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma mul_S_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.S) 0 0 = A 0 1 ∧ (A * ModularGroup.S) 0 1 = -A 0 0 ∧
      (A * ModularGroup.S) 1 0 = A 1 1 ∧ (A * ModularGroup.S) 1 1 = -A 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma neg_mul_S_entries (A : SL(2, ℤ)) :
    (-(A * ModularGroup.S)) 0 0 = -A 0 1 ∧ (-(A * ModularGroup.S)) 0 1 = A 0 0 ∧
      (-(A * ModularGroup.S)) 1 0 = -A 1 1 ∧ (-(A * ModularGroup.S)) 1 1 = A 1 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_S_entries A
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h00
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h01
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h10
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h11

private lemma coe_SL_smul_eq_div (A : SL(2, ℤ)) (τ : ℍ) :
    ((A • τ : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * τ + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ)) := by
  have hdet_pos : 0 < ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  rw [show A • τ = (A : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdet_pos]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

private lemma denom_im_pos_of_c_pos {A : SL(2, ℤ)} (hc : 0 < A 1 0) (τ : ℍ) :
    0 < ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)).im := by
  have hcR : (0 : ℝ) < (A 1 0 : ℝ) := Int.cast_pos.mpr hc
  simpa [Complex.add_im, Complex.mul_im] using mul_pos hcR τ.im_pos

private lemma theta1Multiplier_T_zpow_mul (k : ℤ) {A : SL(2, ℤ)} (hc : 0 < A 1 0) :
    theta1Multiplier (ModularGroup.T ^ k * A) =
      Complex.exp (Real.pi * Complex.I * k / 4) * theta1Multiplier A := by
  obtain ⟨h00, _, h10, h11⟩ := T_zpow_mul_entries k A
  have hc0 : (A 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  rw [theta1Multiplier_eq_neg_I_cexp, theta1Multiplier_eq_neg_I_cexp, h00, h10, h11,
    mul_left_comm _ (-Complex.I), ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

private lemma neg_I_mul_cpow_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    (-Complex.I * w) ^ (1 / 2 : ℂ) =
      Complex.exp (-(Real.pi * Complex.I / 4)) * w ^ (1 / 2 : ℂ) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hmiw0 : -Complex.I * w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw0
  have hdiv : -Complex.I * w = w / Complex.I := by
    rw [div_eq_mul_inv, Complex.inv_I]
    ring
  have harg : (-Complex.I * w).arg = w.arg - Real.pi / 2 := by
    rw [hdiv, Complex.arg_div_of_im_pos hw (by simp), Complex.arg_I]
  have hlog : Complex.log (-Complex.I * w) = Complex.log w - Real.pi / 2 * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · rw [Complex.log_im, Complex.sub_im, Complex.log_im, harg]
      simp
  rw [Complex.cpow_def_of_ne_zero hmiw0, Complex.cpow_def_of_ne_zero hw0, hlog, sub_mul,
    sub_eq_add_neg, Complex.exp_add, mul_comm]
  congr 2
  ring

private lemma branch_mul_S_d_pos {u v : ℂ} (τ : ℍ) (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : v = u / (τ : ℂ)) :
    (-Complex.I * v) ^ (1 / 2 : ℂ) * (-Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) =
      Complex.exp (-(3 * Real.pi * Complex.I / 4)) * (-Complex.I * u) ^ (1 / 2 : ℂ) := by
  have hτpow : (τ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl τ.ne_zero)
  have hmi : -Complex.I = Complex.exp (-(Real.pi * Complex.I / 2)) := by
    rw [show -(Real.pi * Complex.I / 2) = -(Real.pi / 2 * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have hmi_pow :
      -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) =
        Complex.exp (-(Real.pi * Complex.I / 2)) *
          (Complex.exp (-(Real.pi * Complex.I / 4)) * (τ : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [neg_I_mul_cpow_of_im_pos τ.im_pos]
    conv_lhs => lhs; rw [hmi]
  rw [neg_I_mul_cpow_of_im_pos hv, huv, TauCeti.div_cpow_of_im_pos hu τ.im_pos, hmi_pow,
    neg_I_mul_cpow_of_im_pos hu]
  calc
    Complex.exp (-(Real.pi * Complex.I / 4)) * (u ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ)) *
        (Complex.exp (-(Real.pi * Complex.I / 2)) *
          (Complex.exp (-(Real.pi * Complex.I / 4)) * (τ : ℂ) ^ (1 / 2 : ℂ)))
        = Complex.exp (-(Real.pi * Complex.I / 4)) * Complex.exp (-(Real.pi * Complex.I / 2)) *
            Complex.exp (-(Real.pi * Complex.I / 4)) *
            (u ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ (1 / 2 : ℂ)) := by ring
    _ = Complex.exp (-(Real.pi * Complex.I)) * u ^ (1 / 2 : ℂ) := by
          rw [div_mul_cancel₀ _ hτpow, ← Complex.exp_add, ← Complex.exp_add]
          congr 2
          ring
    _ = Complex.exp (-(3 * Real.pi * Complex.I / 4)) *
          (Complex.exp (-(Real.pi * Complex.I / 4)) * u ^ (1 / 2 : ℂ)) := by
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          ring

private lemma branch_mul_neg_S_d_neg {u v : ℂ} (τ : ℍ) (hu : 0 < u.im) (hv : 0 < v.im)
    (huv : v = -(u / (τ : ℂ))) :
    (-Complex.I * v) ^ (1 / 2 : ℂ) * (Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) =
      Complex.exp (3 * Real.pi * Complex.I / 4) * (-Complex.I * u) ^ (1 / 2 : ℂ) := by
  have hτpow : (τ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl τ.ne_zero)
  have hI : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hv_pow : v ^ (1 / 2 : ℂ) =
      Complex.exp (Real.pi * Complex.I / 2) * (u / (τ : ℂ)) ^ (1 / 2 : ℂ) := by
    have hv0 : v - ((0 : ℝ) : ℂ) = v := by simp
    have hneg : ((0 : ℝ) : ℂ) - v = u / (τ : ℂ) := by
      rw [Complex.ofReal_zero, zero_sub, huv, neg_neg]
    have hsub := TauCeti.sub_cpow_eq_exp_mul_sub_cpow_of_im_pos hv 0 (1 / 2 : ℂ)
    rw [hv0, hneg] at hsub
    rw [hsub]
    congr 2
    ring
  have hI_pow :
      Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) =
        Complex.exp (Real.pi * Complex.I / 2) *
          (Complex.exp (-(Real.pi * Complex.I / 4)) * (τ : ℂ) ^ (1 / 2 : ℂ)) := by
    rw [neg_I_mul_cpow_of_im_pos τ.im_pos]
    conv_lhs => lhs; rw [hI]
  rw [neg_I_mul_cpow_of_im_pos hv, hv_pow, TauCeti.div_cpow_of_im_pos hu τ.im_pos, hI_pow,
    neg_I_mul_cpow_of_im_pos hu]
  calc
    Complex.exp (-(Real.pi * Complex.I / 4)) *
        (Complex.exp (Real.pi * Complex.I / 2) * (u ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ))) *
        (Complex.exp (Real.pi * Complex.I / 2) *
          (Complex.exp (-(Real.pi * Complex.I / 4)) * (τ : ℂ) ^ (1 / 2 : ℂ)))
        = Complex.exp (-(Real.pi * Complex.I / 4)) * Complex.exp (Real.pi * Complex.I / 2) *
            Complex.exp (Real.pi * Complex.I / 2) * Complex.exp (-(Real.pi * Complex.I / 4)) *
            (u ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ (1 / 2 : ℂ)) := by ring
    _ = Complex.exp (Real.pi * Complex.I / 2) * u ^ (1 / 2 : ℂ) := by
          rw [div_mul_cancel₀ _ hτpow, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 2
          ring
    _ = Complex.exp (3 * Real.pi * Complex.I / 4) *
          (Complex.exp (-(Real.pi * Complex.I / 4)) * u ^ (1 / 2 : ℂ)) := by
          rw [← mul_assoc, ← Complex.exp_add]
          congr 2
          ring

/-! ### Gordon Propagation Lemmas (Equations (4)–(7)) -/

/-- Base case of Gordon's propagation for $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$,
deduced from the inversion formula `(2)` (`theta1_inv_tau`) and `theta1Multiplier_S`. -/
theorem theta1_SL_smul_S (z : ℂ) (τ : ℍ) :
    theta1 (z / ((ModularGroup.S 1 0 : ℂ) * τ + (ModularGroup.S 1 1 : ℂ)))
        ((ModularGroup.S • τ : ℍ) : ℂ) =
      theta1Multiplier ModularGroup.S *
        (-Complex.I * ((ModularGroup.S 1 0 : ℂ) * τ + (ModularGroup.S 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (ModularGroup.S 1 0 : ℂ) * z ^ 2 /
          ((ModularGroup.S 1 0 : ℂ) * τ + (ModularGroup.S 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  have h10 : ModularGroup.S 1 0 = 1 := by simp [ModularGroup.coe_S]
  have h11 : ModularGroup.S 1 1 = 0 := by simp [ModularGroup.coe_S]
  rw [h10, h11, ModularGroup.coe_S_smul, theta1Multiplier_S]
  simp only [Int.cast_one, Int.cast_zero, one_mul, mul_one, add_zero]
  exact theta1_inv_tau z τ

/-- Right-shift propagation (equation `(4)` of `arXiv:2207.12806`): if the transformation law `(3)`
holds for `A` at `(z, T^m • τ)`, then it holds for `A * T^m` at `(z, τ)`. -/
theorem theta1_SL_smul_mul_T_zpow {A : SL(2, ℤ)} (hc : 0 < A 1 0) (m : ℤ) (z : ℂ) (τ : ℍ)
    (h : theta1 (z / ((A 1 0 : ℂ) * ((ModularGroup.T ^ m • τ : ℍ) : ℂ) + (A 1 1 : ℂ)))
        ((A • (ModularGroup.T ^ m • τ) : ℍ) : ℂ) =
      theta1Multiplier A *
        (-Complex.I * ((A 1 0 : ℂ) * ((ModularGroup.T ^ m • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) ^
          (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * ((ModularGroup.T ^ m • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
        theta1 z ((ModularGroup.T ^ m • τ : ℍ) : ℂ)) :
    theta1 (z / (((A * ModularGroup.T ^ m) 1 0 : ℂ) * τ +
        ((A * ModularGroup.T ^ m) 1 1 : ℂ)))
        (((A * ModularGroup.T ^ m) • τ : ℍ) : ℂ) =
      theta1Multiplier (A * ModularGroup.T ^ m) *
        (-Complex.I * (((A * ModularGroup.T ^ m) 1 0 : ℂ) * τ +
          ((A * ModularGroup.T ^ m) 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((A * ModularGroup.T ^ m) 1 0 : ℂ) * z ^ 2 /
          (((A * ModularGroup.T ^ m) 1 0 : ℂ) * τ +
            ((A * ModularGroup.T ^ m) 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  obtain ⟨_, _, h10, h11⟩ := mul_T_zpow_entries A m
  have hden :
      ((A * ModularGroup.T ^ m) 1 0 : ℂ) * τ + ((A * ModularGroup.T ^ m) 1 1 : ℂ) =
        (A 1 0 : ℂ) * ((ModularGroup.T ^ m • τ : ℍ) : ℂ) + (A 1 1 : ℂ) := by
    rw [h10, h11, ModularGroup.coe_T_zpow_smul_eq]
    push_cast
    ring
  rw [mul_smul, hden, h10, h, ModularGroup.coe_T_zpow_smul_eq, theta1_add_right_int,
    theta1Multiplier_mul_T_zpow hc m]
  ring

/-- Left-shift propagation: if the transformation law `(3)` holds for `A` at `(z, τ)`, then it
holds for `T^k * A` at `(z, τ)`. -/
theorem theta1_SL_smul_T_zpow_mul (k : ℤ) {A : SL(2, ℤ)} (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ)
    (h : theta1 (z / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta1Multiplier A *
        (-Complex.I * ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) * theta1 z (τ : ℂ)) :
    theta1 (z / (((ModularGroup.T ^ k * A) 1 0 : ℂ) * τ +
        ((ModularGroup.T ^ k * A) 1 1 : ℂ)))
        (((ModularGroup.T ^ k * A) • τ : ℍ) : ℂ) =
      theta1Multiplier (ModularGroup.T ^ k * A) *
        (-Complex.I * (((ModularGroup.T ^ k * A) 1 0 : ℂ) * τ +
          ((ModularGroup.T ^ k * A) 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((ModularGroup.T ^ k * A) 1 0 : ℂ) * z ^ 2 /
          (((ModularGroup.T ^ k * A) 1 0 : ℂ) * τ +
            ((ModularGroup.T ^ k * A) 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  obtain ⟨_, _, h10, h11⟩ := T_zpow_mul_entries k A
  rw [h10, h11, mul_smul, ModularGroup.coe_T_zpow_smul_eq,
    theta1_add_right_int, h, theta1Multiplier_T_zpow_mul k hc]
  ring

/-- Right-$S$ propagation for $d > 0$ (equation `(5)` of `arXiv:2207.12806`): if `(3)` holds for
`A` at `(z / τ, S • τ)`, then it holds for `A * S` at `(z, τ)`. -/
theorem theta1_SL_smul_mul_S {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hd : 0 < A 1 1)
    (z : ℂ) (τ : ℍ)
    (h : theta1 ((z / (τ : ℂ)) / ((A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ)))
        ((A • (ModularGroup.S • τ) : ℍ) : ℂ) =
      theta1Multiplier A *
        (-Complex.I * ((A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) ^
          (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (τ : ℂ)) ^ 2 /
          ((A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
        theta1 (z / (τ : ℂ)) ((ModularGroup.S • τ : ℍ) : ℂ)) :
    theta1 (z / (((A * ModularGroup.S) 1 0 : ℂ) * τ + ((A * ModularGroup.S) 1 1 : ℂ)))
        (((A * ModularGroup.S) • τ : ℍ) : ℂ) =
      theta1Multiplier (A * ModularGroup.S) *
        (-Complex.I * (((A * ModularGroup.S) 1 0 : ℂ) * τ +
          ((A * ModularGroup.S) 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((A * ModularGroup.S) 1 0 : ℂ) * z ^ 2 /
          (((A * ModularGroup.S) 1 0 : ℂ) * τ +
            ((A * ModularGroup.S) 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  obtain ⟨_, _, h10, h11⟩ := mul_S_entries A
  set u : ℂ := ((A * ModularGroup.S) 1 0 : ℂ) * τ + ((A * ModularGroup.S) 1 1 : ℂ)
  set v : ℂ := (A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ)
  have hu_pos : 0 < u.im := by
    refine denom_im_pos_of_c_pos ?_ τ
    rw [h10]
    exact hd
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
  have hv_pos : 0 < v.im := denom_im_pos_of_c_pos hc (ModularGroup.S • τ)
  have hu_eq : u = (A 1 1 : ℂ) * (τ : ℂ) - (A 1 0 : ℂ) := by
    change ((A * ModularGroup.S) 1 0 : ℂ) * τ + ((A * ModularGroup.S) 1 1 : ℂ) = _
    rw [h10, h11]
    push_cast
    ring
  have huv : v = u / (τ : ℂ) := by
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    have hv_def : v = (A 1 0 : ℂ) * (-1 / (τ : ℂ)) + (A 1 1 : ℂ) := by
      change (A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ) = _
      rw [ModularGroup.coe_S_smul]
    rw [hv_def, hu_eq]
    field_simp
    ring
  have hzarg : z / u = (z / (τ : ℂ)) / v := by
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    rw [huv]
    field_simp
  have hthS :
      theta1 (z / (τ : ℂ)) ((ModularGroup.S • τ : ℍ) : ℂ) =
        -Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta1 z (τ : ℂ) := by
    rw [ModularGroup.coe_S_smul]
    exact theta1_inv_tau z τ
  have hbranch := branch_mul_S_d_pos τ hu_pos hv_pos huv
  have hexp :
      Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (τ : ℂ)) ^ 2 / v) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ((A * ModularGroup.S) 1 0 : ℂ) * z ^ 2 / u) := by
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    rw [← Complex.exp_add]
    congr 1
    rw [huv, h10]
    field_simp [hu0, hτ0]
    rw [hu_eq]
    ring
  change theta1 (z / u) (((A * ModularGroup.S) • τ : ℍ) : ℂ) =
    theta1Multiplier (A * ModularGroup.S) * (-Complex.I * u) ^ (1 / 2 : ℂ) *
      Complex.exp (Real.pi * Complex.I * ((A * ModularGroup.S) 1 0 : ℂ) * z ^ 2 / u) *
      theta1 z (τ : ℂ)
  change theta1 ((z / (τ : ℂ)) / v) ((A • (ModularGroup.S • τ) : ℍ) : ℂ) =
    theta1Multiplier A * (-Complex.I * v) ^ (1 / 2 : ℂ) *
      Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (τ : ℂ)) ^ 2 / v) *
      theta1 (z / (τ : ℂ)) ((ModularGroup.S • τ : ℍ) : ℂ) at h
  rw [mul_smul, hzarg, h, hthS, theta1Multiplier_mul_S_of_d_pos hc hd]
  calc
    theta1Multiplier A * (-Complex.I * v) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (τ : ℂ)) ^ 2 / v) *
        (-Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta1 z (τ : ℂ))
        = theta1Multiplier A *
            ((-Complex.I * v) ^ (1 / 2 : ℂ) * (-Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
            (Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (τ : ℂ)) ^ 2 / v) *
              Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ))) * theta1 z (τ : ℂ) := by ring
    _ = theta1Multiplier A *
          (Complex.exp (-(3 * Real.pi * Complex.I / 4)) * (-Complex.I * u) ^ (1 / 2 : ℂ)) *
          Complex.exp (Real.pi * Complex.I * ((A * ModularGroup.S) 1 0 : ℂ) * z ^ 2 / u) *
          theta1 z (τ : ℂ) := by rw [hbranch, hexp]
    _ = Complex.exp (-(3 * Real.pi * Complex.I / 4)) * theta1Multiplier A *
          (-Complex.I * u) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((A * ModularGroup.S) 1 0 : ℂ) * z ^ 2 / u) *
          theta1 z (τ : ℂ) := by ring

/-- Right-`-(· * S)` propagation for $d < 0$ (equations `(6)–(7)` of `arXiv:2207.12806`): if `(3)`
holds for `A` at `(-z / τ, S • τ)`, then it holds for `-(A * S)` at `(z, τ)`. -/
theorem theta1_SL_smul_mul_neg_S {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hd : A 1 1 < 0)
    (z : ℂ) (τ : ℍ)
    (h : theta1 ((-z / (τ : ℂ)) / ((A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ)))
        ((A • (ModularGroup.S • τ) : ℍ) : ℂ) =
      theta1Multiplier A *
        (-Complex.I * ((A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) ^
          (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (τ : ℂ)) ^ 2 /
          ((A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
        theta1 (-z / (τ : ℂ)) ((ModularGroup.S • τ : ℍ) : ℂ)) :
    theta1 (z / (((-(A * ModularGroup.S)) 1 0 : ℂ) * τ +
        ((-(A * ModularGroup.S)) 1 1 : ℂ)))
        (((-(A * ModularGroup.S)) • τ : ℍ) : ℂ) =
      theta1Multiplier (-(A * ModularGroup.S)) *
        (-Complex.I * (((-(A * ModularGroup.S)) 1 0 : ℂ) * τ +
          ((-(A * ModularGroup.S)) 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * ((-(A * ModularGroup.S)) 1 0 : ℂ) * z ^ 2 /
          (((-(A * ModularGroup.S)) 1 0 : ℂ) * τ +
            ((-(A * ModularGroup.S)) 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  obtain ⟨_, _, h10, h11⟩ := neg_mul_S_entries A
  set u : ℂ := ((-(A * ModularGroup.S)) 1 0 : ℂ) * τ + ((-(A * ModularGroup.S)) 1 1 : ℂ)
  set v : ℂ := (A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ)
  have hu_pos : 0 < u.im := by
    refine denom_im_pos_of_c_pos ?_ τ
    rw [h10]
    exact neg_pos.mpr hd
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
  have hv_pos : 0 < v.im := denom_im_pos_of_c_pos hc (ModularGroup.S • τ)
  have hu_eq : u = -(A 1 1 : ℂ) * (τ : ℂ) + (A 1 0 : ℂ) := by
    change ((-(A * ModularGroup.S)) 1 0 : ℂ) * τ + ((-(A * ModularGroup.S)) 1 1 : ℂ) = _
    rw [h10, h11]
    push_cast
    ring
  have huv : v = -(u / (τ : ℂ)) := by
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    have hv_def : v = (A 1 0 : ℂ) * (-1 / (τ : ℂ)) + (A 1 1 : ℂ) := by
      change (A 1 0 : ℂ) * ((ModularGroup.S • τ : ℍ) : ℂ) + (A 1 1 : ℂ) = _
      rw [ModularGroup.coe_S_smul]
    rw [hv_def, hu_eq]
    field_simp
    ring
  have hzarg : z / u = (-z / (τ : ℂ)) / v := by
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    rw [huv]
    field_simp
  have hsmul : (-(A * ModularGroup.S)) • τ = A • (ModularGroup.S • τ) := by
    rw [ModularGroup.smul_eq_smul_of_eq_or_eq_neg (Or.inr rfl), mul_smul]
  have hth_neg :
      theta1 (-z / (τ : ℂ)) ((ModularGroup.S • τ : ℍ) : ℂ) =
        Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta1 z (τ : ℂ) := by
    rw [ModularGroup.coe_S_smul, show -z / (τ : ℂ) = -(z / (τ : ℂ)) by ring, theta1_neg_left,
      theta1_inv_tau]
    ring
  have hbranch := branch_mul_neg_S_d_neg τ hu_pos hv_pos huv
  have hexp :
      Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (τ : ℂ)) ^ 2 / v) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) =
        Complex.exp (Real.pi * Complex.I * ((-(A * ModularGroup.S)) 1 0 : ℂ) * z ^ 2 / u) := by
    have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
    rw [← Complex.exp_add]
    congr 1
    rw [huv, h10]
    field_simp [hu0, hτ0]
    rw [hu_eq]
    push_cast
    ring
  change theta1 (z / u) (((-(A * ModularGroup.S)) • τ : ℍ) : ℂ) =
    theta1Multiplier (-(A * ModularGroup.S)) * (-Complex.I * u) ^ (1 / 2 : ℂ) *
      Complex.exp (Real.pi * Complex.I * ((-(A * ModularGroup.S)) 1 0 : ℂ) * z ^ 2 / u) *
      theta1 z (τ : ℂ)
  change theta1 ((-z / (τ : ℂ)) / v) ((A • (ModularGroup.S • τ) : ℍ) : ℂ) =
    theta1Multiplier A * (-Complex.I * v) ^ (1 / 2 : ℂ) *
      Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (τ : ℂ)) ^ 2 / v) *
      theta1 (-z / (τ : ℂ)) ((ModularGroup.S • τ : ℍ) : ℂ) at h
  rw [hsmul, hzarg, h, hth_neg, theta1Multiplier_mul_neg_S_of_d_neg hc hd]
  calc
    theta1Multiplier A * (-Complex.I * v) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (τ : ℂ)) ^ 2 / v) *
        (Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta1 z (τ : ℂ))
        = theta1Multiplier A *
            ((-Complex.I * v) ^ (1 / 2 : ℂ) * (Complex.I * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
            (Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (τ : ℂ)) ^ 2 / v) *
              Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ))) * theta1 z (τ : ℂ) := by ring
    _ = theta1Multiplier A *
          (Complex.exp (3 * Real.pi * Complex.I / 4) * (-Complex.I * u) ^ (1 / 2 : ℂ)) *
          Complex.exp (Real.pi * Complex.I * ((-(A * ModularGroup.S)) 1 0 : ℂ) * z ^ 2 / u) *
          theta1 z (τ : ℂ) := by rw [hbranch, hexp]
    _ = Complex.exp (3 * Real.pi * Complex.I / 4) * theta1Multiplier A *
          (-Complex.I * u) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * ((-(A * ModularGroup.S)) 1 0 : ℂ) * z ^ 2 / u) *
          theta1 z (τ : ℂ) := by ring

/-! ### Theorem 1: General Transformation Law and Jacobi-Symbol Corollaries -/

/-- **Theorem 1** (`arXiv:2207.12806`, equation `(3)`): for every
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$,
$z \in \mathbb{C}$, and $\tau \in \mathbb{H}$,
$$\theta_1\left(\frac{z}{c\tau + d}, A \cdot \tau\right) =
  \epsilon_1(A) \bigl(-i(c\tau + d)\bigr)^{1/2} e^{\frac{\pi i c z^2}{c\tau + d}}
  \theta_1(z, \tau).$$ -/
theorem theta1_SL_smul {A : SL(2, ℤ)} (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    theta1 (z / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta1Multiplier A * (-Complex.I * ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  induction hn : (A 1 0).natAbs using Nat.strong_induction_on generalizing A z τ with
  | _ n ih =>
    rcases (show A 1 0 = 1 ∨ 1 < A 1 0 by omega) with hc1 | hc_gt
    · have hdet : A 0 0 * A 1 1 - A 0 1 = 1 := by
        have h := sl_det_eq_one A
        rw [hc1, mul_one] at h
        exact h
      have hA : A = ModularGroup.T ^ (A 0 0) * (ModularGroup.S * ModularGroup.T ^ (A 1 1)) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, ModularGroup.coe_S,
            Matrix.mul_apply, Fin.sum_univ_two, hc1];
          linarith
      have hS10 : 0 < ModularGroup.S 1 0 := by simp [ModularGroup.coe_S]
      have hST10 : 0 < (ModularGroup.S * ModularGroup.T ^ (A 1 1)) 1 0 := by
        rw [(mul_T_zpow_entries ModularGroup.S (A 1 1)).2.2.1]
        exact hS10
      have hST := theta1_SL_smul_mul_T_zpow hS10 (A 1 1) z τ
        (theta1_SL_smul_S z (ModularGroup.T ^ (A 1 1) • τ))
      have hTST := theta1_SL_smul_T_zpow_mul (A 0 0) hST10 z τ hST
      simpa only [← hA] using hTST
    · let q : ℤ := A 1 1 / A 1 0
      let A' : SL(2, ℤ) := A * ModularGroup.T ^ (-q)
      obtain ⟨_, _, hA'10, hA'11⟩ := mul_T_zpow_entries A (-q)
      have hc' : 0 < A' 1 0 := by rw [hA'10]; exact hc
      have hd'_nn : 0 ≤ A' 1 1 := by
        rw [hA'11]
        have hdiv := Int.mul_ediv_add_emod (A 1 1) (A 1 0)
        have hmod := Int.emod_nonneg (A 1 1) hc.ne'
        dsimp [q]
        linarith
      have hd'_lt : A' 1 1 < A 1 0 := by
        rw [hA'11]
        have hdiv := Int.mul_ediv_add_emod (A 1 1) (A 1 0)
        have hmod := Int.emod_lt_of_pos (A 1 1) hc
        dsimp [q]
        linarith
      have hd'_ne : A' 1 1 ≠ 0 := by
        intro hd0
        have hdet' := sl_det_eq_one A'
        rw [hd0, mul_zero, zero_sub, hA'10] at hdet'
        have hu : IsUnit (A 1 0) := isUnit_of_dvd_one ⟨-A' 0 1, by linear_combination -hdet'⟩
        rcases Int.isUnit_iff.mp hu with h | h <;> omega
      have hd'_pos : 0 < A' 1 1 := lt_of_le_of_ne hd'_nn hd'_ne.symm
      let B : SL(2, ℤ) := A' * ModularGroup.S
      obtain ⟨_, _, hB10, hB11⟩ := mul_S_entries A'
      have hB_pos : 0 < B 1 0 := by rw [hB10]; exact hd'_pos
      have hB_neg : B 1 1 < 0 := by rw [hB11]; linarith
      have hlt : (B 1 0).natAbs < n := by
        rw [← hn, hB10]
        omega
      have hBS_eq : -(B * ModularGroup.S) = A' := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [B, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
            ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two]
      have hA_eq : A' * ModularGroup.T ^ q = A := by
        dsimp [A']
        group
      let τq : ℍ := ModularGroup.T ^ q • τ
      have hB_ih := ih (B 1 0).natAbs hlt hB_pos (-z / (τq : ℂ)) (ModularGroup.S • τq) rfl
      have hA' := theta1_SL_smul_mul_neg_S hB_pos hB_neg z τq hB_ih
      rw [hBS_eq] at hA'
      have hA := theta1_SL_smul_mul_T_zpow hc' q z τ hA'
      simpa only [hA_eq] using hA

/-- **Theorem 1** (`arXiv:2207.12806`, literal quotient form of equation `(3)`):
for every $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with
$c > 0$,
$$\theta_1\left(\frac{z}{c\tau + d}, \frac{a\tau + b}{c\tau + d}\right) =
  \epsilon_1(A) \bigl(-i(c\tau + d)\bigr)^{1/2} e^{\frac{\pi i c z^2}{c\tau + d}}
  \theta_1(z, \tau).$$ -/
theorem theta1_SL_smul_eq_div {A : SL(2, ℤ)} (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    theta1 (z / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * τ + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) =
      theta1Multiplier A * (-Complex.I * ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  rw [← coe_SL_smul_eq_div]
  exact theta1_SL_smul hc z τ

/-- **Theorem 1** (`arXiv:2207.12806`, odd-$c$ Jacobi-symbol form): for every
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$
odd,
$$\theta_1\left(\frac{z}{c\tau + d}, A \cdot \tau\right) =
  \left(\frac{d}{c}\right) i^{(c - 3)/2} e^{\frac{\pi i}{4} c (a + d)}
  \bigl(-i(c\tau + d)\bigr)^{1/2} e^{\frac{\pi i c z^2}{c\tau + d}} \theta_1(z, \tau).$$ -/
theorem theta1_SL_smul_of_odd_c {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hodd : Odd (A 1 0))
    (z : ℂ) (τ : ℍ) :
    theta1 (z / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      (jacobiSym (A 1 1) (A 1 0).natAbs : ℂ) * Complex.I ^ (((A 1 0) - 3) / 2) *
        Complex.exp (Real.pi * Complex.I / 4 * ((A 1 0 * (A 0 0 + A 1 1) : ℤ) : ℂ)) *
        (-Complex.I * ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  rw [theta1_SL_smul hc z τ, theta1Multiplier_eq_odd_c hc hodd]

/-- **Theorem 1** (`arXiv:2207.12806`, odd-$d$ Jacobi-symbol form): for every
$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$
and $d$ odd,
$$\theta_1\left(\frac{z}{c\tau + d}, A \cdot \tau\right) =
  \left(\frac{c}{d}\right) e^{\frac{\pi i}{4}} i^{(1 - d)/2} e^{\frac{\pi i}{4} d (b - c)}
  \bigl(-i(c\tau + d)\bigr)^{1/2} e^{\frac{\pi i c z^2}{c\tau + d}} \theta_1(z, \tau).$$ -/
theorem theta1_SL_smul_of_odd_d {A : SL(2, ℤ)} (hc : 0 < A 1 0) (hodd : Odd (A 1 1))
    (z : ℂ) (τ : ℍ) :
    theta1 (z / ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      (jacobiSym (A 1 0) (A 1 1).natAbs : ℂ) * Complex.exp (Real.pi * Complex.I / 4) *
        Complex.I ^ ((1 - (A 1 1)) / 2) *
        Complex.exp (Real.pi * Complex.I / 4 * ((A 1 1 * (A 0 1 - A 1 0) : ℤ) : ℂ)) *
        (-Complex.I * ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * τ + (A 1 1 : ℂ))) * theta1 z (τ : ℂ) := by
  rw [theta1_SL_smul hc z τ, theta1Multiplier_eq_odd_d hc hodd]

end Papers.arxiv_2207_12806
