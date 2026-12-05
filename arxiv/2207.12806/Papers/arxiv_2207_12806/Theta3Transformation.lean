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
# Transformation Law of $\theta_3$ under $\Gamma(2)$ (Lemma 5 and Theorem 2)

This module proves Lemma 5 (`theta3_lowerShearTwo`, `theta3_lowerShearTwo_eq`), the base
transformation law at `-ModularGroup.lowerShearTwo⁻¹` (`theta3_neg_lowerShearTwo_inv`), defines
the phase factor `theta3Alpha`, and proves Theorem 2 of `arXiv:2207.12806` for $\theta_3$
(`theta3_gamma2_smul`, `theta3_gamma2_smul_eq_div`) for every $A \in \Gamma(2)$ with $0 < A_{1,0}$
by strong induction on $A_{1,0}$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2207_12806

open scoped Real UpperHalfPlane MatrixGroups

/-! ### 1. Phase Factor `theta3Alpha` -/

/-- Phase factor $\alpha(A) = i^{(d - 1)(c/2 + 1) - (b/2) a + c/2}$ in Theorem 2 for $\theta_3$. -/
noncomputable def theta3Alpha (A : SL(2, ℤ)) : ℂ :=
  Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 + 1) - (A 0 1 / 2) * A 0 0 + A 1 0 / 2)

/-- Definitional unfolding of `theta3Alpha`. -/
theorem theta3Alpha_def (A : SL(2, ℤ)) :
    theta3Alpha A =
      Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 + 1) - (A 0 1 / 2) * A 0 0 + A 1 0 / 2) := by
  rw [theta3Alpha]

/-! ### 2. Private Branch-Cut, Matrix, and Phase-Factor Helpers -/

section PrivateHelpers

private lemma neg_I_mul_cpow_of_im_pos {w : ℂ} (hw : 0 < w.im) (r : ℂ) :
    (-Complex.I * w) ^ r = (-Complex.I) ^ r * w ^ r := by
  have hni0 : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg_ge : 0 ≤ w.arg := Complex.arg_nonneg_iff.mpr hw.le
  have harg_lt : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  have hmem : (-Complex.I).arg + w.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_neg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlog : Complex.log (-Complex.I * w) = Complex.log (-Complex.I) + Complex.log w :=
    (Complex.log_mul_eq_add_log_iff hni0 hw0).mpr hmem
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hni0 hw0),
    Complex.cpow_def_of_ne_zero hni0, Complex.cpow_def_of_ne_zero hw0,
    hlog, add_mul, Complex.exp_add]

private lemma neg_I_cpow_half_mul_self :
    (-Complex.I) ^ (1 / 2 : ℂ) * (-Complex.I) ^ (1 / 2 : ℂ) = -Complex.I := by
  rw [← Complex.cpow_add _ _ (neg_ne_zero.mpr Complex.I_ne_zero)]
  norm_num

private lemma I_mul_exp_neg_pi_I_div_two :
    Complex.I * Complex.exp (-(Real.pi * Complex.I / 2)) = 1 := by
  rw [show -(Real.pi * Complex.I / 2) = -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  ring_nf
  simp

private lemma exp_pi_I_div_two_mul_half :
    Complex.exp ((Real.pi : ℂ) * (1 / 2 : ℂ) * Complex.I) = Complex.I := by
  rw [show (Real.pi : ℂ) * (1 / 2 : ℂ) * Complex.I = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

private lemma linear_im_pos {c d : ℤ} (hc : 0 < c) (τ : ℍ) :
    0 < ((c : ℂ) * (τ : ℂ) + (d : ℂ)).im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    zero_mul, add_zero, UpperHalfPlane.coe_im]
  exact mul_pos (Int.cast_pos.mpr hc) τ.im_pos

private lemma ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : w ≠ 0 :=
  fun h ↦ by simp [h] at hw

private lemma coe_SL_smul (A : SL(2, ℤ)) (τ : ℍ) :
    ((A • τ : ℍ) : ℂ) =
      ((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [algebraMap_int_eq, eq_intCast]

private lemma coe_lowerShearTwo_smul (τ : ℍ) :
    ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) = (τ : ℂ) / (2 * (τ : ℂ) + 1) := by
  rw [coe_SL_smul]
  simp only [ModularGroup.coe_lowerShearTwo, Int.cast_one, one_mul, Int.cast_zero, add_zero,
    Int.cast_ofNat]

private lemma coe_neg_lowerShearTwo_inv_smul (τ : ℍ) :
    (((-ModularGroup.lowerShearTwo⁻¹) • τ : ℍ) : ℂ) = (-(τ : ℂ)) / (2 * (τ : ℂ) - 1) := by
  rw [coe_SL_smul]
  have h00 : (-ModularGroup.lowerShearTwo⁻¹) 0 0 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  have h01 : (-ModularGroup.lowerShearTwo⁻¹) 0 1 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  have h10 : (-ModularGroup.lowerShearTwo⁻¹) 1 0 = 2 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  have h11 : (-ModularGroup.lowerShearTwo⁻¹) 1 1 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  rw [h00, h01, h10, h11]
  push_cast
  ring_nf

private lemma sl_det_eq_one (A : SL(2, ℤ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using A.det_coe

private lemma gamma2_entries {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    Odd (A 0 0) ∧ 2 ∣ A 0 1 ∧ 2 ∣ A 1 0 ∧ Odd (A 1 1) := by
  rw [CongruenceSubgroup.Gamma_mem] at hA
  have hodd : ∀ x : ℤ, (x : ZMod 2) = 1 → Odd x := fun x hx ↦ by
    have hz : ((x - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hx, sub_self]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 1) 2).mp hz
    exact ⟨k, by omega⟩
  refine ⟨hodd _ hA.1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hA.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hA.2.2.1, hodd _ hA.2.2.2⟩

private lemma T_two_mul_mem_gamma2 (m : ℤ) :
    ModularGroup.T ^ (2 * m) ∈ CongruenceSubgroup.Gamma 2 := by
  simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma 2 (2 * m) (dvd_mul_right 2 m)

private lemma neg_mem_gamma2 {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    -A ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem] at hA ⊢
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg]
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, neg_zero, hneg1]
  exact ⟨rfl, rfl, rfl, rfl⟩

private lemma T_zpow_mul_entries (k : ℤ) (A : SL(2, ℤ)) :
    (ModularGroup.T ^ k * A) 0 0 = A 0 0 + k * A 1 0 ∧
      (ModularGroup.T ^ k * A) 0 1 = A 0 1 + k * A 1 1 ∧
      (ModularGroup.T ^ k * A) 1 0 = A 1 0 ∧
      (ModularGroup.T ^ k * A) 1 1 = A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]
  · simp
  · simp

private lemma mul_T_zpow_entries (A : SL(2, ℤ)) (m : ℤ) :
    (A * ModularGroup.T ^ m) 0 0 = A 0 0 ∧
      (A * ModularGroup.T ^ m) 0 1 = A 0 0 * m + A 0 1 ∧
      (A * ModularGroup.T ^ m) 1 0 = A 1 0 ∧
      (A * ModularGroup.T ^ m) 1 1 = A 1 0 * m + A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]

private lemma mul_lowerShearTwo_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.lowerShearTwo) 0 0 = A 0 0 + 2 * A 0 1 ∧
      (A * ModularGroup.lowerShearTwo) 0 1 = A 0 1 ∧
      (A * ModularGroup.lowerShearTwo) 1 0 = A 1 0 + 2 * A 1 1 ∧
      (A * ModularGroup.lowerShearTwo) 1 1 = A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_lowerShearTwo, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

private lemma neg_mul_lowerShearTwo_entries (A : SL(2, ℤ)) :
    (-(A * ModularGroup.lowerShearTwo)) 0 0 = -(A 0 0 + 2 * A 0 1) ∧
      (-(A * ModularGroup.lowerShearTwo)) 0 1 = -A 0 1 ∧
      (-(A * ModularGroup.lowerShearTwo)) 1 0 = -(A 1 0 + 2 * A 1 1) ∧
      (-(A * ModularGroup.lowerShearTwo)) 1 1 = -A 1 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_lowerShearTwo_entries A
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h00
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h01
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h10
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h11

private lemma mul_lowerShearTwo_inv_entries (A : SL(2, ℤ)) :
    (A * ModularGroup.lowerShearTwo⁻¹) 0 0 = A 0 0 - 2 * A 0 1 ∧
      (A * ModularGroup.lowerShearTwo⁻¹) 0 1 = A 0 1 ∧
      (A * ModularGroup.lowerShearTwo⁻¹) 1 0 = A 1 0 - 2 * A 1 1 ∧
      (A * ModularGroup.lowerShearTwo⁻¹) 1 1 = A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo, Matrix.mul_apply, Fin.sum_univ_two]

private lemma neg_mul_lowerShearTwo_inv_entries (A : SL(2, ℤ)) :
    (-(A * ModularGroup.lowerShearTwo⁻¹)) 0 0 = -(A 0 0 - 2 * A 0 1) ∧
      (-(A * ModularGroup.lowerShearTwo⁻¹)) 0 1 = -A 0 1 ∧
      (-(A * ModularGroup.lowerShearTwo⁻¹)) 1 0 = -(A 1 0 - 2 * A 1 1) ∧
      (-(A * ModularGroup.lowerShearTwo⁻¹)) 1 1 = -A 1 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := mul_lowerShearTwo_inv_entries A
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h00
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h01
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h10
  · simpa [Matrix.SpecialLinearGroup.coe_neg] using congrArg Neg.neg h11

private lemma I_zpow_eq_exp (n : ℤ) :
    Complex.I ^ n = Complex.exp ((n : ℂ) * (Real.pi * Complex.I / 2)) := by
  have hI : Complex.I = Complex.exp (Real.pi * Complex.I / 2) := by
    rw [show Real.pi * Complex.I / 2 = Real.pi / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  conv_lhs => rw [hI]
  rw [← Complex.exp_int_mul]

private lemma I_zpow_eq_of_four_dvd {m n : ℤ} (h : (4 : ℤ) ∣ m - n) :
    Complex.I ^ m = Complex.I ^ n := by
  obtain ⟨k, hk⟩ := h
  have hm : m = n + 4 * k := by omega
  rw [hm, zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have h4 : Complex.I ^ (4 : ℤ) = 1 := by
    calc Complex.I ^ (4 : ℤ) = (Complex.I ^ 2) ^ (2 : ℤ) := by norm_num
      _ = (-1 : ℂ) ^ (2 : ℤ) := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  rw [h4, one_zpow, mul_one]

private lemma theta3Alpha_lowerShearTwo :
    theta3Alpha ModularGroup.lowerShearTwo = Complex.I := by
  rw [theta3Alpha_def]
  norm_num [ModularGroup.coe_lowerShearTwo]

private lemma theta3Alpha_neg_lowerShearTwo_inv :
    theta3Alpha (-ModularGroup.lowerShearTwo⁻¹) = Complex.I := by
  have h00 : (-ModularGroup.lowerShearTwo⁻¹) 0 0 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo]
  have h01 : (-ModularGroup.lowerShearTwo⁻¹) 0 1 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo]
  have h10 : (-ModularGroup.lowerShearTwo⁻¹) 1 0 = 2 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo]
  have h11 : (-ModularGroup.lowerShearTwo⁻¹) 1 1 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.adjugate_fin_two,
      ModularGroup.coe_lowerShearTwo]
  rw [theta3Alpha_def, h00, h01, h10, h11]
  norm_num

private lemma theta3Alpha_T_two_mul_mul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (k : ℤ) :
    theta3Alpha (ModularGroup.T ^ (2 * k) * A) = Complex.I ^ (-k) * theta3Alpha A := by
  obtain ⟨_, ⟨b', hb'⟩, ⟨c', hc'⟩, _⟩ := gamma2_entries hA
  have hdet := sl_det_eq_one A
  obtain ⟨h00, h01, h10, h11⟩ := T_zpow_mul_entries (2 * k) A
  have h01_div : (ModularGroup.T ^ (2 * k) * A) 0 1 / 2 = b' + k * A 1 1 := by
    rw [h01, hb', show 2 * b' + 2 * k * A 1 1 = 2 * (b' + k * A 1 1) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have h10_div : (ModularGroup.T ^ (2 * k) * A) 1 0 / 2 = c' := by
    rw [h10, hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hb_div : A 0 1 / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hc_div : A 1 0 / 2 = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [theta3Alpha_def, theta3Alpha_def, ← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_four_dvd
  rw [h00, h01_div, h10_div, h11, hb_div, hc_div, hc']
  refine ⟨-2 * k * b' * c' - k ^ 2 * A 1 1 * c', ?_⟩
  have hdet' : A 0 0 * A 1 1 - 4 * b' * c' = 1 := by rw [hb', hc'] at hdet; linear_combination hdet
  linear_combination -k * hdet'

private lemma theta3Multiplier_T_two_mul_mul {A : SL(2, ℤ)} (hc : 0 < A 1 0) (k : ℤ) :
    theta3Multiplier (ModularGroup.T ^ (2 * k) * A) = Complex.I ^ k * theta3Multiplier A := by
  obtain ⟨h00, _, h10, h11⟩ := T_zpow_mul_entries (2 * k) A
  have hc0 : (A 1 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  rw [theta3Multiplier_def, theta3Multiplier_def, h00, h10, h11, I_zpow_eq_exp,
    mul_left_comm (Complex.exp ((k : ℂ) * (Real.pi * Complex.I / 2)))]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma theta3Alpha_mul_T_two_mul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (m : ℤ) :
    theta3Alpha (A * ModularGroup.T ^ (2 * m)) = Complex.I ^ (-m) * theta3Alpha A := by
  obtain ⟨⟨t, ht⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, _⟩ := gamma2_entries hA
  obtain ⟨h00, h01, h10, h11⟩ := mul_T_zpow_entries A (2 * m)
  have h01_div : (A * ModularGroup.T ^ (2 * m)) 0 1 / 2 = A 0 0 * m + b' := by
    rw [h01, hb', show A 0 0 * (2 * m) + 2 * b' = 2 * (A 0 0 * m + b') by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have h10_div : (A * ModularGroup.T ^ (2 * m)) 1 0 / 2 = c' := by
    rw [h10, hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hb_div : A 0 1 / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hc_div : A 1 0 / 2 = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [theta3Alpha_def, theta3Alpha_def, ← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_four_dvd
  rw [h00, h01_div, h10_div, h11, hb_div, hc_div]
  refine ⟨m * c' * (c' + 1) - m * (t ^ 2 + t), ?_⟩
  rw [hc', ht]
  ring

private lemma theta3Alpha_mul_lowerShearTwo {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    theta3Alpha (A * ModularGroup.lowerShearTwo) = Complex.I * theta3Alpha A := by
  obtain ⟨_, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨t, ht⟩⟩ := gamma2_entries hA
  obtain ⟨h00, h01, h10, h11⟩ := mul_lowerShearTwo_entries A
  have h01_div : (A * ModularGroup.lowerShearTwo) 0 1 / 2 = b' := by
    rw [h01, hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have h10_div : (A * ModularGroup.lowerShearTwo) 1 0 / 2 = c' + A 1 1 := by
    rw [h10, hc', show 2 * c' + 2 * A 1 1 = 2 * (c' + A 1 1) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hb_div : A 0 1 / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hc_div : A 1 0 / 2 = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [theta3Alpha_def, theta3Alpha_def,
    show Complex.I * Complex.I ^
        ((A 1 1 - 1) * (A 1 0 / 2 + 1) - (A 0 1 / 2) * A 0 0 + A 1 0 / 2) =
      Complex.I ^ (1 : ℤ) *
        Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 + 1) - (A 0 1 / 2) * A 0 0 + A 1 0 / 2) by simp,
    ← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_four_dvd
  rw [h00, h01_div, h10_div, h11, hb_div, hc_div]
  refine ⟨t ^ 2 + t - b' ^ 2, ?_⟩
  rw [hb', ht]
  ring

private lemma theta3Alpha_neg_mul_lowerShearTwo {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma 2) :
    theta3Alpha (-(A * ModularGroup.lowerShearTwo)) = -Complex.I * theta3Alpha A := by
  obtain ⟨_, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨t, ht⟩⟩ := gamma2_entries hA
  obtain ⟨h00, h01, h10, h11⟩ := neg_mul_lowerShearTwo_entries A
  have h01_div : (-(A * ModularGroup.lowerShearTwo)) 0 1 / 2 = -b' := by
    rw [h01, hb', show -(2 * b') = 2 * (-b') by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have h10_div : (-(A * ModularGroup.lowerShearTwo)) 1 0 / 2 = -(c' + A 1 1) := by
    rw [h10, hc', show -(2 * c' + 2 * A 1 1) = 2 * (-(c' + A 1 1)) by ring]
    exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hb_div : A 0 1 / 2 = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have hc_div : A 1 0 / 2 = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ (by norm_num)
  rw [theta3Alpha_def, theta3Alpha_def,
    show -Complex.I *
        Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 + 1) - (A 0 1 / 2) * A 0 0 + A 1 0 / 2) =
      Complex.I ^ (-1 : ℤ) *
        Complex.I ^ ((A 1 1 - 1) * (A 1 0 / 2 + 1) - (A 0 1 / 2) * A 0 0 + A 1 0 / 2) by
      norm_num,
    ← zpow_add₀ Complex.I_ne_zero]
  apply I_zpow_eq_of_four_dvd
  rw [h00, h01_div, h10_div, h11, hb_div, hc_div]
  refine ⟨t ^ 2 - b' ^ 2, ?_⟩
  rw [hb', ht]
  ring

end PrivateHelpers

/-! ### 3. Lemma 5 and Base `-lowerShearTwo⁻¹` Transformation Law -/

/-- **Lemma 5** (`arXiv:2207.12806`), raw phase-factor form:
$\theta_3\!\left(\frac{z}{2\tau+1}, \frac{\tau}{2\tau+1}\right)
  = i e^{-\pi i / 2} (2\tau + 1)^{1/2} e^{\frac{2\pi i z^2}{2\tau + 1}} \theta_3(z, \tau)$. -/
theorem theta3_lowerShearTwo (z : ℂ) (τ : ℍ) :
    theta3 (z / (2 * (τ : ℂ) + 1)) ((τ : ℂ) / (2 * (τ : ℂ) + 1)) =
      Complex.I * Complex.exp (-(Real.pi * Complex.I / 2)) * (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) *
        theta3 z (τ : ℂ) := by
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h2τ1_im : 0 < (2 * (τ : ℂ) + 1).im := by
    simpa [UpperHalfPlane.coe_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos
  have h2τ1_ne : 2 * (τ : ℂ) + 1 ≠ 0 := ne_zero_of_im_pos h2τ1_im
  have hτ'_im : 0 < (-(2 * (τ : ℂ) + 1) / (τ : ℂ)).im := by
    have hsplit : -(2 * (τ : ℂ) + 1) / (τ : ℂ) = -1 / (τ : ℂ) - 2 := by
      field_simp
      ring
    rw [hsplit]
    simpa [Complex.sub_im] using TauCeti.im_neg_one_div_pos τ.im_pos
  let τ' : ℍ := ⟨-(2 * (τ : ℂ) + 1) / (τ : ℂ), hτ'_im⟩
  have hτ'_coe : (τ' : ℂ) = -(2 * (τ : ℂ) + 1) / (τ : ℂ) := rfl
  have hτ'_ne : (τ' : ℂ) ≠ 0 := τ'.ne_zero
  have hleft : (-z / (τ : ℂ)) / (τ' : ℂ) = z / (2 * (τ : ℂ) + 1) := by
    rw [hτ'_coe]
    field_simp
  have hright : -1 / (τ' : ℂ) = (τ : ℂ) / (2 * (τ : ℂ) + 1) := by
    rw [hτ'_coe]
    field_simp
  have hinv1 := theta3_inv_tau (-z / (τ : ℂ)) τ'
  rw [hleft, hright] at hinv1
  have hshift : (τ' : ℂ) = -1 / (τ : ℂ) + 2 * ((-1 : ℤ) : ℂ) := by
    rw [hτ'_coe]
    push_cast
    field_simp
    ring
  have hθ : theta3 (-z / (τ : ℂ)) (τ' : ℂ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 z (τ : ℂ) := by
    rw [hshift, theta3_add_right_two_mul, show -z / (τ : ℂ) = -(z / (τ : ℂ)) by ring,
      theta3_neg_left, theta3_inv_tau]
  have hcpow_prod :
      (-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) =
        (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
    rw [neg_I_mul_cpow_of_im_pos hτ'_im, neg_I_mul_cpow_of_im_pos τ.im_pos]
    have hτ'_sub : (τ' : ℂ) ^ (1 / 2 : ℂ) =
        Complex.I * ((2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ)) := by
      have h1 := TauCeti.sub_cpow_eq_exp_mul_sub_cpow_of_im_pos hτ'_im 0 (1 / 2 : ℂ)
      simp only [Complex.ofReal_zero, sub_zero, zero_sub] at h1
      rw [h1, exp_pi_I_div_two_mul_half,
        show -(τ' : ℂ) = (2 * (τ : ℂ) + 1) / (τ : ℂ) by rw [hτ'_coe]; ring,
        TauCeti.div_cpow_of_im_pos h2τ1_im τ.im_pos]
    have hτ_pow_ne : (τ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hτ0)
    calc
      (-Complex.I) ^ (1 / 2 : ℂ) * (τ' : ℂ) ^ (1 / 2 : ℂ) *
          ((-Complex.I) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ (1 / 2 : ℂ))
          = ((-Complex.I) ^ (1 / 2 : ℂ) * (-Complex.I) ^ (1 / 2 : ℂ)) *
              ((τ' : ℂ) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = (-Complex.I) * (Complex.I *
            ((2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ)) *
            (τ : ℂ) ^ (1 / 2 : ℂ)) := by rw [neg_I_cpow_half_mul_self, hτ'_sub]
      _ = (-Complex.I * Complex.I) * (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
            ((τ : ℂ) ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) := by
          rw [div_self hτ_pow_ne]
          ring_nf
          simp
  have hexp_prod :
      Complex.exp (Real.pi * Complex.I * (-z / (τ : ℂ)) ^ 2 / (τ' : ℂ)) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hτ'_coe, eq_div_iff h2τ1_ne, add_mul]
    have h1 : Real.pi * Complex.I * (-z / (τ : ℂ)) ^ 2 / (-(2 * (τ : ℂ) + 1) / (τ : ℂ)) *
        (2 * (τ : ℂ) + 1) = -(Real.pi * Complex.I * z ^ 2) / (τ : ℂ) := by
      rw [show -(2 * (τ : ℂ) + 1) / (τ : ℂ) = -((2 * (τ : ℂ) + 1) / (τ : ℂ)) by ring,
        div_neg, div_div_eq_mul_div, neg_mul, div_mul_cancel₀ _ h2τ1_ne]
      field_simp
    rw [h1]
    field_simp
    ring
  rw [hinv1, hθ]
  calc
    (-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (-z / (τ : ℂ)) ^ 2 / (τ' : ℂ)) *
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 z (τ : ℂ))
        = ((-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
            (Complex.exp (Real.pi * Complex.I * (-z / (τ : ℂ)) ^ 2 / (τ' : ℂ)) *
              Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ))) * theta3 z (τ : ℂ) := by ring
    _ = 1 * (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) *
          theta3 z (τ : ℂ) := by rw [hcpow_prod, hexp_prod, one_mul]
    _ = Complex.I * Complex.exp (-(Real.pi * Complex.I / 2)) *
          (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) *
          theta3 z (τ : ℂ) := by rw [I_mul_exp_neg_pi_I_div_two]

/-- **Lemma 5** (`arXiv:2207.12806`), simplified form:
$\theta_3\!\left(\frac{z}{2\tau+1}, \frac{\tau}{2\tau+1}\right)
  = (2\tau + 1)^{1/2} e^{\frac{2\pi i z^2}{2\tau + 1}} \theta_3(z, \tau)$. -/
theorem theta3_lowerShearTwo_eq (z : ℂ) (τ : ℍ) :
    theta3 (z / (2 * (τ : ℂ) + 1)) ((τ : ℂ) / (2 * (τ : ℂ) + 1)) =
      (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) *
        theta3 z (τ : ℂ) := by
  rw [theta3_lowerShearTwo, I_mul_exp_neg_pi_I_div_two, one_mul]

/-- Base transformation law for `-ModularGroup.lowerShearTwo⁻¹`:
$\theta_3\!\left(\frac{z}{2\tau-1}, \frac{-\tau}{2\tau-1}\right)
  = -i (2\tau - 1)^{1/2} e^{\frac{2\pi i z^2}{2\tau - 1}} \theta_3(z, \tau)$. -/
theorem theta3_neg_lowerShearTwo_inv (z : ℂ) (τ : ℍ) :
    theta3 (z / (2 * (τ : ℂ) - 1)) ((-(τ : ℂ)) / (2 * (τ : ℂ) - 1)) =
      -Complex.I * (2 * (τ : ℂ) - 1) ^ (1 / 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) - 1)) *
        theta3 z (τ : ℂ) := by
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h2τ1_im : 0 < (2 * (τ : ℂ) - 1).im := by
    simpa [UpperHalfPlane.coe_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos
  have h2τ1_ne : 2 * (τ : ℂ) - 1 ≠ 0 := ne_zero_of_im_pos h2τ1_im
  have hτ'_im : 0 < ((2 * (τ : ℂ) - 1) / (τ : ℂ)).im := by
    have hsplit : (2 * (τ : ℂ) - 1) / (τ : ℂ) = -1 / (τ : ℂ) + 2 := by
      field_simp
      ring
    rw [hsplit]
    simpa [Complex.add_im] using TauCeti.im_neg_one_div_pos τ.im_pos
  let τ' : ℍ := ⟨(2 * (τ : ℂ) - 1) / (τ : ℂ), hτ'_im⟩
  have hτ'_coe : (τ' : ℂ) = (2 * (τ : ℂ) - 1) / (τ : ℂ) := rfl
  have hleft : (z / (τ : ℂ)) / (τ' : ℂ) = z / (2 * (τ : ℂ) - 1) := by
    rw [hτ'_coe]
    field_simp
  have hright : -1 / (τ' : ℂ) = (-(τ : ℂ)) / (2 * (τ : ℂ) - 1) := by
    rw [hτ'_coe]
    field_simp
  have hinv1 := theta3_inv_tau (z / (τ : ℂ)) τ'
  rw [hleft, hright] at hinv1
  have hshift : (τ' : ℂ) = -1 / (τ : ℂ) + 2 := by
    rw [hτ'_coe]
    field_simp
    ring
  have hθ : theta3 (z / (τ : ℂ)) (τ' : ℂ) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 z (τ : ℂ) := by
    rw [hshift, theta3_add_right_two, theta3_inv_tau]
  have hcpow_prod :
      (-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) =
        -Complex.I * (2 * (τ : ℂ) - 1) ^ (1 / 2 : ℂ) := by
    rw [neg_I_mul_cpow_of_im_pos hτ'_im, neg_I_mul_cpow_of_im_pos τ.im_pos,
      TauCeti.div_cpow_of_im_pos h2τ1_im τ.im_pos]
    have hτ_pow_ne : (τ : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hτ0)
    calc
      (-Complex.I) ^ (1 / 2 : ℂ) * ((2 * (τ : ℂ) - 1) ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ)) *
          ((-Complex.I) ^ (1 / 2 : ℂ) * (τ : ℂ) ^ (1 / 2 : ℂ))
          = ((-Complex.I) ^ (1 / 2 : ℂ) * (-Complex.I) ^ (1 / 2 : ℂ)) *
              (2 * (τ : ℂ) - 1) ^ (1 / 2 : ℂ) *
              ((τ : ℂ) ^ (1 / 2 : ℂ) / (τ : ℂ) ^ (1 / 2 : ℂ)) := by ring
      _ = -Complex.I * (2 * (τ : ℂ) - 1) ^ (1 / 2 : ℂ) := by
          rw [neg_I_cpow_half_mul_self, div_self hτ_pow_ne, mul_one]
  have hexp_prod :
      Complex.exp (Real.pi * Complex.I * (z / (τ : ℂ)) ^ 2 / (τ' : ℂ)) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) - 1)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [hτ'_coe, eq_div_iff h2τ1_ne, add_mul]
    have h1 : Real.pi * Complex.I * (z / (τ : ℂ)) ^ 2 / ((2 * (τ : ℂ) - 1) / (τ : ℂ)) *
        (2 * (τ : ℂ) - 1) = Real.pi * Complex.I * z ^ 2 / (τ : ℂ) := by
      rw [div_div_eq_mul_div, div_mul_cancel₀ _ h2τ1_ne, div_pow]
      field_simp
    rw [h1]
    field_simp
    ring
  rw [hinv1, hθ]
  calc
    (-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (z / (τ : ℂ)) ^ 2 / (τ' : ℂ)) *
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ)) * theta3 z (τ : ℂ))
        = ((-Complex.I * (τ' : ℂ)) ^ (1 / 2 : ℂ) * (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
            (Complex.exp (Real.pi * Complex.I * (z / (τ : ℂ)) ^ 2 / (τ' : ℂ)) *
              Complex.exp (Real.pi * Complex.I * z ^ 2 / (τ : ℂ))) * theta3 z (τ : ℂ) := by ring
    _ = -Complex.I * (2 * (τ : ℂ) - 1) ^ (1 / 2 : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) - 1)) *
          theta3 z (τ : ℂ) := by rw [hcpow_prod, hexp_prod]

/-! ### 4. Propagation Equivalences and Strong Induction for Theorem 2 -/

section Propagation

private def Theta3Law (A : SL(2, ℤ)) : Prop :=
  ∀ (z : ℂ) (τ : ℍ),
    theta3 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta3Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta3 z (τ : ℂ)

private lemma theta3Law_lowerShearTwo : Theta3Law ModularGroup.lowerShearTwo := by
  intro z τ
  rw [coe_lowerShearTwo_smul, theta3Alpha_lowerShearTwo, theta3Multiplier_lowerShearTwo]
  simp only [ModularGroup.coe_lowerShearTwo, Int.cast_ofNat, Int.cast_one]
  have hmul : Complex.I * (-Complex.I) = 1 := by ring_nf; simp
  rw [hmul, one_mul, show Real.pi * Complex.I * 2 * z ^ 2 / (2 * (τ : ℂ) + 1) =
    2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1) by ring]
  exact theta3_lowerShearTwo_eq z τ

private lemma theta3Law_neg_lowerShearTwo_inv : Theta3Law (-ModularGroup.lowerShearTwo⁻¹) := by
  intro z τ
  rw [coe_neg_lowerShearTwo_inv_smul, theta3Alpha_neg_lowerShearTwo_inv,
    theta3Multiplier_neg_lowerShearTwo_inv]
  have h10 : (-ModularGroup.lowerShearTwo⁻¹) 1 0 = 2 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  have h11 : (-ModularGroup.lowerShearTwo⁻¹) 1 1 = -1 := by
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
  rw [h10, h11]
  push_cast
  rw [show (2 : ℂ) * (τ : ℂ) + -1 = 2 * (τ : ℂ) - 1 by ring,
    show Complex.I * -1 = -Complex.I by ring,
    show Real.pi * Complex.I * 2 * z ^ 2 / (2 * (τ : ℂ) - 1) =
      2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) - 1) by ring]
  exact theta3_neg_lowerShearTwo_inv z τ

private lemma theta3Law_T_two_mul_mul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (k : ℤ) (h : Theta3Law A) :
    Theta3Law (ModularGroup.T ^ (2 * k) * A) := by
  intro z τ
  obtain ⟨_, _, h10, h11⟩ := T_zpow_mul_entries (2 * k) A
  rw [mul_smul, ModularGroup.coe_T_zpow_smul_eq,
    show (((A • τ : ℍ) : ℂ) + ((2 * k : ℤ) : ℂ)) =
      ((A • τ : ℍ) : ℂ) + 2 * (k : ℂ) by push_cast; ring,
    theta3_add_right_two_mul, theta3Alpha_T_two_mul_mul hA k,
    theta3Multiplier_T_two_mul_mul hc k, h10, h11]
  have hcanc : Complex.I ^ (-k) * theta3Alpha A * (Complex.I ^ k * theta3Multiplier A) =
      theta3Alpha A * theta3Multiplier A := by
    calc
      Complex.I ^ (-k) * theta3Alpha A * (Complex.I ^ k * theta3Multiplier A)
          = (Complex.I ^ (-k) * Complex.I ^ k) * (theta3Alpha A * theta3Multiplier A) := by ring
      _ = theta3Alpha A * theta3Multiplier A := by
          rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  rw [hcanc]
  exact h z τ

private lemma theta3Law_mul_T_two_mul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (m : ℤ) (h : Theta3Law A) :
    Theta3Law (A * ModularGroup.T ^ (2 * m)) := by
  intro z τ
  obtain ⟨_, _, h10, h11⟩ := mul_T_zpow_entries A (2 * m)
  let τ' : ℍ := ModularGroup.T ^ (2 * m) • τ
  have hτ' : (τ' : ℂ) = (τ : ℂ) + 2 * (m : ℂ) := by
    simp only [τ', ModularGroup.coe_T_zpow_smul_eq]
    push_cast
    ring
  have hsmul : ((A * ModularGroup.T ^ (2 * m)) • τ : ℍ) = A • τ' := by
    rw [mul_smul]
  have hden : ((A * ModularGroup.T ^ (2 * m)) 1 0 : ℂ) * (τ : ℂ) +
      ((A * ModularGroup.T ^ (2 * m)) 1 1 : ℂ) =
      (A 1 0 : ℂ) * (τ' : ℂ) + (A 1 1 : ℂ) := by
    rw [h10, h11, hτ']
    push_cast
    ring
  have htheta : theta3 z (τ' : ℂ) = theta3 z (τ : ℂ) := by
    rw [hτ', theta3_add_right_two_mul]
  have hpref : theta3Alpha (A * ModularGroup.T ^ (2 * m)) *
      theta3Multiplier (A * ModularGroup.T ^ (2 * m)) =
      theta3Alpha A * theta3Multiplier A := by
    rw [theta3Alpha_mul_T_two_mul hA m, theta3Multiplier_mul_T_two_mul hc m,
      show Complex.exp (Real.pi * Complex.I * (m : ℂ) / 2) = Complex.I ^ m by
        rw [I_zpow_eq_exp]
        congr 1
        ring]
    calc
      Complex.I ^ (-m) * theta3Alpha A * (theta3Multiplier A * Complex.I ^ m)
          = (Complex.I ^ (-m) * Complex.I ^ m) * (theta3Alpha A * theta3Multiplier A) := by ring
      _ = theta3Alpha A * theta3Multiplier A := by
          rw [← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  rw [hsmul, hden, h10, hpref, ← htheta]
  exact h z τ'

private lemma theta3Law_iff_mul_lowerShearTwo {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (hcd : 0 < A 1 0 + 2 * A 1 1) :
    Theta3Law A ↔ Theta3Law (A * ModularGroup.lowerShearTwo) := by
  let B : SL(2, ℤ) := A * ModularGroup.lowerShearTwo
  obtain ⟨_, _, hB10, hB11⟩ := mul_lowerShearTwo_entries A
  have hB10_pos : 0 < B 1 0 := by rw [hB10]; exact hcd
  have hpref : theta3Alpha B * theta3Multiplier B = theta3Alpha A * theta3Multiplier A := by
    rw [theta3Alpha_mul_lowerShearTwo hA, theta3Multiplier_mul_lowerShearTwo_of_pos hc hcd]
    calc
      Complex.I * theta3Alpha A *
          (theta3Multiplier A * Complex.exp (-(Real.pi * Complex.I / 2)))
          = (Complex.I * Complex.exp (-(Real.pi * Complex.I / 2))) *
              (theta3Alpha A * theta3Multiplier A) := by ring
      _ = theta3Alpha A * theta3Multiplier A := by
          rw [I_mul_exp_neg_pi_I_div_two, one_mul]
  have hstep : ∀ (z : ℂ) (τ : ℍ),
      (theta3 (z / (2 * (τ : ℂ) + 1) /
          ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)))
          ((A • (ModularGroup.lowerShearTwo • τ) : ℍ) : ℂ) =
        theta3Alpha A * theta3Multiplier A *
          ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^
            (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (2 * (τ : ℂ) + 1)) ^ 2 /
            ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
          theta3 (z / (2 * (τ : ℂ) + 1)) ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ)) ↔
      (theta3 (z / ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) ((B • τ : ℍ) : ℂ) =
        theta3Alpha B * theta3Multiplier B * ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
            ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
          theta3 z (τ : ℂ)) := by
    intro z τ
    have h2τ1_im : 0 < (2 * (τ : ℂ) + 1).im := by
      simpa [UpperHalfPlane.coe_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos
    have h2τ1_ne : 2 * (τ : ℂ) + 1 ≠ 0 := ne_zero_of_im_pos h2τ1_im
    have hW_im : 0 < ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)).im := linear_im_pos hB10_pos τ
    have hW_ne : (B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ) ≠ 0 := ne_zero_of_im_pos hW_im
    have h2τ1_pow_ne : (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h2τ1_ne)
    have hden : (A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ) =
        ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) / (2 * (τ : ℂ) + 1) := by
      rw [coe_lowerShearTwo_smul, hB10, hB11, eq_div_iff h2τ1_ne]
      push_cast
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h2τ1_ne]
      ring
    have hzarg : z / (2 * (τ : ℂ) + 1) /
        ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) =
        z / ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) := by
      rw [hden]
      field_simp
    have hsmul : ((A • (ModularGroup.lowerShearTwo • τ) : ℍ) : ℂ) = ((B • τ : ℍ) : ℂ) := by
      rw [← mul_smul]
    have hpow :
        ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
            (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) =
          ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) := by
      rw [hden, TauCeti.div_cpow_of_im_pos hW_im h2τ1_im, div_mul_cancel₀ _ h2τ1_pow_ne]
    have hexp :
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (2 * (τ : ℂ) + 1)) ^ 2 /
            ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) =
          Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
            ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hden, eq_div_iff hW_ne, add_mul]
      have h1 : Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (2 * (τ : ℂ) + 1)) ^ 2 /
          (((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) / (2 * (τ : ℂ) + 1)) *
          ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) =
          Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 / (2 * (τ : ℂ) + 1) := by
        rw [div_div_eq_mul_div, div_mul_cancel₀ _ hW_ne, div_pow, eq_div_iff h2τ1_ne]
        calc
          Real.pi * Complex.I * (A 1 0 : ℂ) * (z ^ 2 / (2 * (τ : ℂ) + 1) ^ 2) *
              (2 * (τ : ℂ) + 1) * (2 * (τ : ℂ) + 1)
              = Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 *
                  ((2 * (τ : ℂ) + 1) ^ 2 / (2 * (τ : ℂ) + 1) ^ 2) := by ring
          _ = Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 := by
              rw [div_self (pow_ne_zero 2 h2τ1_ne), mul_one]
      rw [h1, div_mul_eq_mul_div, ← add_div, div_eq_iff h2τ1_ne, hB10, hB11]
      push_cast
      ring
    have hrhs :
        theta3Alpha A * theta3Multiplier A *
            ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^
              (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (2 * (τ : ℂ) + 1)) ^ 2 /
              ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
            theta3 (z / (2 * (τ : ℂ) + 1)) ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) =
          theta3Alpha B * theta3Multiplier B *
            ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
              ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
            theta3 z (τ : ℂ) := by
      rw [coe_lowerShearTwo_smul, theta3_lowerShearTwo_eq]
      calc
        theta3Alpha A * theta3Multiplier A *
            ((A 1 0 : ℂ) * ((τ : ℂ) / (2 * (τ : ℂ) + 1)) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (2 * (τ : ℂ) + 1)) ^ 2 /
              ((A 1 0 : ℂ) * ((τ : ℂ) / (2 * (τ : ℂ) + 1)) + (A 1 1 : ℂ))) *
            ((2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) *
              theta3 z (τ : ℂ))
            = (theta3Alpha A * theta3Multiplier A) *
                (((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^
                    (1 / 2 : ℂ) *
                  (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
                (Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (z / (2 * (τ : ℂ) + 1)) ^ 2 /
                    ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
                  Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1))) *
                theta3 z (τ : ℂ) := by rw [coe_lowerShearTwo_smul]; ring
        _ = theta3Alpha B * theta3Multiplier B *
              ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
                ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
              theta3 z (τ : ℂ) := by rw [hpref, hpow, hexp]
    rw [hzarg, hsmul, hrhs]
  constructor
  · intro hA_law z τ
    exact (hstep z τ).mp (hA_law (z / (2 * (τ : ℂ) + 1)) (ModularGroup.lowerShearTwo • τ))
  · intro hB_law z τ
    let τ₀ : ℍ := ModularGroup.lowerShearTwo⁻¹ • τ
    have hτ₀_smul : ModularGroup.lowerShearTwo • τ₀ = τ := by
      simp [τ₀]
    have h2τ₀_im : 0 < (2 * (τ₀ : ℂ) + 1).im := by
      simpa [UpperHalfPlane.coe_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ₀.im_pos
    have h2τ₀_ne : 2 * (τ₀ : ℂ) + 1 ≠ 0 := ne_zero_of_im_pos h2τ₀_im
    let z₀ : ℂ := z * (2 * (τ₀ : ℂ) + 1)
    have hz₀_div : z₀ / (2 * (τ₀ : ℂ) + 1) = z := mul_div_cancel_right₀ z h2τ₀_ne
    have hinst := (hstep z₀ τ₀).mpr (hB_law z₀ τ₀)
    rwa [hz₀_div, hτ₀_smul] at hinst

private lemma theta3Law_iff_neg_mul_lowerShearTwo {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma 2) (hc : 0 < A 1 0) (hcd : A 1 0 + 2 * A 1 1 < 0) :
    Theta3Law A ↔ Theta3Law (-(A * ModularGroup.lowerShearTwo)) := by
  let B : SL(2, ℤ) := -(A * ModularGroup.lowerShearTwo)
  obtain ⟨_, _, hB10, hB11⟩ := neg_mul_lowerShearTwo_entries A
  have hB10_pos : 0 < B 1 0 := by rw [hB10]; omega
  have hpref : theta3Alpha A * theta3Multiplier A * Complex.I =
      theta3Alpha B * theta3Multiplier B := by
    have hα : theta3Alpha A = Complex.I * theta3Alpha B := by
      rw [theta3Alpha_neg_mul_lowerShearTwo hA]
      ring_nf
      simp
    have hμ : theta3Multiplier A = -theta3Multiplier B := by
      rw [theta3Multiplier_mul_neg_lowerShearTwo_of_neg hc hcd, neg_neg]
    rw [hα, hμ]
    calc
      Complex.I * theta3Alpha B * (-theta3Multiplier B) * Complex.I
          = -(Complex.I ^ 2) * (theta3Alpha B * theta3Multiplier B) := by ring
      _ = theta3Alpha B * theta3Multiplier B := by rw [Complex.I_sq]; ring
  have hstep : ∀ (z : ℂ) (τ : ℍ),
      (theta3 (-z / (2 * (τ : ℂ) + 1) /
          ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)))
          ((A • (ModularGroup.lowerShearTwo • τ) : ℍ) : ℂ) =
        theta3Alpha A * theta3Multiplier A *
          ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^
            (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (2 * (τ : ℂ) + 1)) ^ 2 /
            ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
          theta3 (-z / (2 * (τ : ℂ) + 1)) ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ)) ↔
      (theta3 (z / ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) ((B • τ : ℍ) : ℂ) =
        theta3Alpha B * theta3Multiplier B * ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
          Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
            ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
          theta3 z (τ : ℂ)) := by
    intro z τ
    have h2τ1_im : 0 < (2 * (τ : ℂ) + 1).im := by
      simpa [UpperHalfPlane.coe_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ.im_pos
    have h2τ1_ne : 2 * (τ : ℂ) + 1 ≠ 0 := ne_zero_of_im_pos h2τ1_im
    have hW_im : 0 < ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)).im := linear_im_pos hB10_pos τ
    have hW_ne : (B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ) ≠ 0 := ne_zero_of_im_pos hW_im
    have hD_im : 0 <
        ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)).im := by
      simpa [UpperHalfPlane.coe_im] using
        mul_pos (Int.cast_pos.mpr hc) (ModularGroup.lowerShearTwo • τ).im_pos
    have h2τ1_pow_ne : (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl h2τ1_ne)
    have hden : (A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ) =
        -(((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) / (2 * (τ : ℂ) + 1)) := by
      rw [coe_lowerShearTwo_smul, hB10, hB11, ← neg_div, eq_div_iff h2τ1_ne]
      push_cast
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h2τ1_ne]
      ring
    have hzarg : -z / (2 * (τ : ℂ) + 1) /
        ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) =
        z / ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) := by
      rw [hden]
      field_simp
    have hsmul : ((A • (ModularGroup.lowerShearTwo • τ) : ℍ) : ℂ) = ((B • τ : ℍ) : ℂ) := by
      rw [← mul_smul]
      change (((A * ModularGroup.lowerShearTwo) • τ : ℍ) : ℂ) =
        (((-(A * ModularGroup.lowerShearTwo)) • τ : ℍ) : ℂ)
      rw [ModularGroup.SL_neg_smul]
    have hpow :
        ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
            (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) =
          Complex.I * ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) := by
      have h1 := TauCeti.sub_cpow_eq_exp_mul_sub_cpow_of_im_pos hD_im 0 (1 / 2 : ℂ)
      simp only [Complex.ofReal_zero, sub_zero, zero_sub] at h1
      rw [h1, exp_pi_I_div_two_mul_half, hden, neg_neg,
        TauCeti.div_cpow_of_im_pos hW_im h2τ1_im, mul_assoc, div_mul_cancel₀ _ h2τ1_pow_ne]
    have hexp :
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (2 * (τ : ℂ) + 1)) ^ 2 /
            ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) =
          Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
            ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hden, eq_div_iff hW_ne, add_mul]
      have h1 : Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (2 * (τ : ℂ) + 1)) ^ 2 /
          (-(((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) / (2 * (τ : ℂ) + 1))) *
          ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) =
          -(Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2) / (2 * (τ : ℂ) + 1) := by
        rw [neg_div, neg_sq, div_pow, div_neg, neg_mul, div_div_eq_mul_div,
          div_mul_cancel₀ _ hW_ne, eq_div_iff h2τ1_ne]
        calc
          -(Real.pi * Complex.I * (A 1 0 : ℂ) * (z ^ 2 / (2 * (τ : ℂ) + 1) ^ 2) *
              (2 * (τ : ℂ) + 1)) * (2 * (τ : ℂ) + 1)
              = -(Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2) *
                  ((2 * (τ : ℂ) + 1) ^ 2 / (2 * (τ : ℂ) + 1) ^ 2) := by ring
          _ = -(Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2) := by
              rw [div_self (pow_ne_zero 2 h2τ1_ne), mul_one]
      rw [h1, div_mul_eq_mul_div, ← add_div, div_eq_iff h2τ1_ne, hB10, hB11]
      push_cast
      ring
    have hrhs :
        theta3Alpha A * theta3Multiplier A *
            ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^
              (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (2 * (τ : ℂ) + 1)) ^ 2 /
              ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
            theta3 (-z / (2 * (τ : ℂ) + 1)) ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) =
          theta3Alpha B * theta3Multiplier B *
            ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
              ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
            theta3 z (τ : ℂ) := by
      rw [show -z / (2 * (τ : ℂ) + 1) = -(z / (2 * (τ : ℂ) + 1)) by ring, theta3_neg_left,
        coe_lowerShearTwo_smul, theta3_lowerShearTwo_eq]
      calc
        theta3Alpha A * theta3Multiplier A *
            ((A 1 0 : ℂ) * ((τ : ℂ) / (2 * (τ : ℂ) + 1)) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
            Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-(z / (2 * (τ : ℂ) + 1))) ^ 2 /
              ((A 1 0 : ℂ) * ((τ : ℂ) / (2 * (τ : ℂ) + 1)) + (A 1 1 : ℂ))) *
            ((2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1)) *
              theta3 z (τ : ℂ))
            = (theta3Alpha A * theta3Multiplier A) *
                (((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ)) ^
                    (1 / 2 : ℂ) *
                  (2 * (τ : ℂ) + 1) ^ (1 / 2 : ℂ)) *
                (Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * (-z / (2 * (τ : ℂ) + 1)) ^ 2 /
                    ((A 1 0 : ℂ) * ((ModularGroup.lowerShearTwo • τ : ℍ) : ℂ) + (A 1 1 : ℂ))) *
                  Complex.exp (2 * Real.pi * Complex.I * z ^ 2 / (2 * (τ : ℂ) + 1))) *
                theta3 z (τ : ℂ) := by
              rw [coe_lowerShearTwo_smul, show -(z / (2 * (τ : ℂ) + 1)) = -z / (2 * (τ : ℂ) + 1) by
                ring]
              ring
        _ = (theta3Alpha A * theta3Multiplier A * Complex.I) *
              ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
                ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
              theta3 z (τ : ℂ) := by rw [hpow, hexp]; ring
        _ = theta3Alpha B * theta3Multiplier B *
              ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
              Complex.exp (Real.pi * Complex.I * (B 1 0 : ℂ) * z ^ 2 /
                ((B 1 0 : ℂ) * (τ : ℂ) + (B 1 1 : ℂ))) *
              theta3 z (τ : ℂ) := by rw [hpref]
    rw [hzarg, hsmul, hrhs]
  constructor
  · intro hA_law z τ
    exact (hstep z τ).mp (hA_law (-z / (2 * (τ : ℂ) + 1)) (ModularGroup.lowerShearTwo • τ))
  · intro hB_law z τ
    let τ₀ : ℍ := ModularGroup.lowerShearTwo⁻¹ • τ
    have hτ₀_smul : ModularGroup.lowerShearTwo • τ₀ = τ := by simp [τ₀]
    have h2τ₀_im : 0 < (2 * (τ₀ : ℂ) + 1).im := by
      simpa [UpperHalfPlane.coe_im] using mul_pos (by norm_num : (0 : ℝ) < 2) τ₀.im_pos
    have h2τ₀_ne : 2 * (τ₀ : ℂ) + 1 ≠ 0 := ne_zero_of_im_pos h2τ₀_im
    let z₀ : ℂ := -z * (2 * (τ₀ : ℂ) + 1)
    have hz₀_div : -z₀ / (2 * (τ₀ : ℂ) + 1) = z := by
      dsimp [z₀]
      rw [neg_mul, neg_neg, mul_div_cancel_right₀ z h2τ₀_ne]
    have hinst := (hstep z₀ τ₀).mpr (hB_law z₀ τ₀)
    rwa [hz₀_div, hτ₀_smul] at hinst

private lemma exists_shift_denom_bounds {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) :
    ∃ m : ℤ, -A 1 0 < (A * ModularGroup.T ^ (2 * m)) 1 1 ∧
      (A * ModularGroup.T ^ (2 * m)) 1 1 < A 1 0 := by
  obtain ⟨_, _, ⟨c', hc'⟩, ⟨t, ht⟩⟩ := gamma2_entries hA
  have hc2 : 0 < 2 * A 1 0 := by omega
  let q : ℤ := A 1 1 / (2 * A 1 0)
  let r : ℤ := A 1 1 % (2 * A 1 0)
  have hdiv : 2 * A 1 0 * q + r = A 1 1 := Int.mul_ediv_add_emod (A 1 1) (2 * A 1 0)
  have hr_nn : 0 ≤ r := Int.emod_nonneg (A 1 1) hc2.ne'
  have hr_lt : r < 2 * A 1 0 := Int.emod_lt_of_pos (A 1 1) hc2
  have hr_odd : Odd r := by
    refine ⟨t - A 1 0 * q, ?_⟩
    calc
      r = A 1 1 - 2 * A 1 0 * q := eq_sub_of_add_eq' hdiv
      _ = 2 * t + 1 - 2 * A 1 0 * q := by rw [ht]
      _ = 2 * (t - A 1 0 * q) + 1 := by ring
  obtain ⟨_, _, _, h11⟩ := mul_T_zpow_entries A (2 * (-q))
  obtain ⟨_, _, _, h11'⟩ := mul_T_zpow_entries A (2 * (-q - 1))
  by_cases hrc : r < A 1 0
  · refine ⟨-q, ?_, ?_⟩
    · rw [h11]; linarith
    · rw [h11]; linarith
  · have hcr : A 1 0 < r := by
      have : r ≠ A 1 0 := by
        obtain ⟨u, hu⟩ := hr_odd
        omega
      omega
    refine ⟨-q - 1, ?_, ?_⟩
    · rw [h11']; linarith
    · rw [h11']; linarith

private lemma theta3Law_of_gamma2 :
    ∀ {A : SL(2, ℤ)}, A ∈ CongruenceSubgroup.Gamma 2 → 0 < A 1 0 → Theta3Law A := by
  intro A hA hc
  induction hn : (A 1 0).natAbs using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_shift_denom_bounds hA hc
    let A' : SL(2, ℤ) := A * ModularGroup.T ^ (2 * m)
    have hA'_mem : A' ∈ CongruenceSubgroup.Gamma 2 := mul_mem hA (T_two_mul_mem_gamma2 m)
    obtain ⟨_, _, hA'10, hA'11⟩ := mul_T_zpow_entries A (2 * m)
    have hc' : 0 < A' 1 0 := by rw [hA'10]; exact hc
    have hA'n : (A' 1 0).natAbs = n := by rw [hA'10, hn]
    have hlo : -A' 1 0 < A' 1 1 := by rw [hA'10]; exact hm_lo
    have hhi : A' 1 1 < A' 1 0 := by rw [hA'10]; exact hm_hi
    obtain ⟨ha'odd, ⟨b', hb'⟩, ⟨c', hc'div⟩, hd'odd⟩ := gamma2_entries hA'_mem
    have hdet' := sl_det_eq_one A'
    have hd'_ne : A' 1 1 ≠ 0 := by obtain ⟨t, ht⟩ := hd'odd; omega
    have hA'_law : Theta3Law A' := by
      rcases lt_or_gt_of_ne hd'_ne with hd'_neg | hd'_pos
      · rcases lt_trichotomy (A' 1 0 + 2 * A' 1 1) 0 with hsum_neg | hsum_zero | hsum_pos
        · let B : SL(2, ℤ) := -(A' * ModularGroup.lowerShearTwo)
          have hB_mem : B ∈ CongruenceSubgroup.Gamma 2 :=
            neg_mem_gamma2 (mul_mem hA'_mem ModularGroup.lowerShearTwo_mem_Gamma_two)
          obtain ⟨_, _, hB10, _⟩ := neg_mul_lowerShearTwo_entries A'
          have hB10_pos : 0 < B 1 0 := by rw [hB10]; omega
          have hB10_lt : (B 1 0).natAbs < n := by rw [← hA'n, hB10]; omega
          have hB_law : Theta3Law B := ih (B 1 0).natAbs hB10_lt hB_mem hB10_pos rfl
          exact (theta3Law_iff_neg_mul_lowerShearTwo hA'_mem hc' hsum_neg).mpr hB_law
        · have hd1 : A' 1 1 = -1 := by
            have hfac : A' 1 1 * (A' 0 0 + 2 * A' 0 1) = 1 := by
              have hceq : A' 1 0 = -2 * A' 1 1 := by omega
              rw [hceq] at hdet'
              linear_combination hdet'
            have hu : IsUnit (A' 1 1) := isUnit_of_dvd_one ⟨A' 0 0 + 2 * A' 0 1, hfac.symm⟩
            rcases Int.isUnit_iff.mp hu with h | h <;> omega
          have hc2 : A' 1 0 = 2 := by omega
          have ha1 : A' 0 0 = -1 - 2 * A' 0 1 := by rw [hc2, hd1] at hdet'; omega
          have hA'_eq : A' = ModularGroup.T ^ (2 * (-b')) * (-ModularGroup.lowerShearTwo⁻¹) := by
            ext i j
            have hinv00 : (-ModularGroup.lowerShearTwo⁻¹) 0 0 = -1 := by
              simp [Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
            have hinv01 : (-ModularGroup.lowerShearTwo⁻¹) 0 1 = 0 := by
              simp [Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
            have hinv10 : (-ModularGroup.lowerShearTwo⁻¹) 1 0 = 2 := by
              simp [Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
            have hinv11 : (-ModularGroup.lowerShearTwo⁻¹) 1 1 = -1 := by
              simp [Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
            obtain ⟨t00, t01, t10, t11⟩ :=
              T_zpow_mul_entries (2 * (-b')) (-ModularGroup.lowerShearTwo⁻¹)
            fin_cases i <;> fin_cases j
            · change A' 0 0 = (ModularGroup.T ^ (2 * (-b')) * (-ModularGroup.lowerShearTwo⁻¹)) 0 0
              rw [t00, hinv00, hinv10, ha1, hb']; ring
            · change A' 0 1 = (ModularGroup.T ^ (2 * (-b')) * (-ModularGroup.lowerShearTwo⁻¹)) 0 1
              rw [t01, hinv01, hinv11, hb']; ring
            · change A' 1 0 = (ModularGroup.T ^ (2 * (-b')) * (-ModularGroup.lowerShearTwo⁻¹)) 1 0
              rw [t10, hinv10, hc2]
            · change A' 1 1 = (ModularGroup.T ^ (2 * (-b')) * (-ModularGroup.lowerShearTwo⁻¹)) 1 1
              rw [t11, hinv11, hd1]
          rw [hA'_eq]
          have hmem_base : -ModularGroup.lowerShearTwo⁻¹ ∈ CongruenceSubgroup.Gamma 2 :=
            neg_mem_gamma2 (inv_mem ModularGroup.lowerShearTwo_mem_Gamma_two)
          have hc_base : 0 < (-ModularGroup.lowerShearTwo⁻¹) 1 0 := by
            simp [Matrix.adjugate_fin_two, ModularGroup.coe_lowerShearTwo]
          exact theta3Law_T_two_mul_mul hmem_base hc_base (-b') theta3Law_neg_lowerShearTwo_inv
        · let B : SL(2, ℤ) := A' * ModularGroup.lowerShearTwo
          have hB_mem : B ∈ CongruenceSubgroup.Gamma 2 :=
            mul_mem hA'_mem ModularGroup.lowerShearTwo_mem_Gamma_two
          obtain ⟨_, _, hB10, _⟩ := mul_lowerShearTwo_entries A'
          have hB10_pos : 0 < B 1 0 := by rw [hB10]; exact hsum_pos
          have hB10_lt : (B 1 0).natAbs < n := by rw [← hA'n, hB10]; omega
          have hB_law : Theta3Law B := ih (B 1 0).natAbs hB10_lt hB_mem hB10_pos rfl
          exact (theta3Law_iff_mul_lowerShearTwo hA'_mem hc' hsum_pos).mpr hB_law
      · rcases lt_trichotomy (A' 1 0 - 2 * A' 1 1) 0 with hdiff_neg | hdiff_zero | hdiff_pos
        · let B : SL(2, ℤ) := -(A' * ModularGroup.lowerShearTwo⁻¹)
          have hB_mem : B ∈ CongruenceSubgroup.Gamma 2 :=
            neg_mem_gamma2 (mul_mem hA'_mem (inv_mem ModularGroup.lowerShearTwo_mem_Gamma_two))
          obtain ⟨_, _, hB10, hB11⟩ := neg_mul_lowerShearTwo_inv_entries A'
          have hB10_pos : 0 < B 1 0 := by rw [hB10]; omega
          have hB_sum_neg : B 1 0 + 2 * B 1 1 < 0 := by rw [hB10, hB11]; omega
          have hB10_lt : (B 1 0).natAbs < n := by rw [← hA'n, hB10]; omega
          have hB_law : Theta3Law B := ih (B 1 0).natAbs hB10_lt hB_mem hB10_pos rfl
          have hmulB : -(B * ModularGroup.lowerShearTwo) = A' := by
            simp [B, mul_assoc]
          rw [← hmulB]
          exact (theta3Law_iff_neg_mul_lowerShearTwo hB_mem hB10_pos hB_sum_neg).mp hB_law
        · have hd1 : A' 1 1 = 1 := by
            have hfac : A' 1 1 * (A' 0 0 - 2 * A' 0 1) = 1 := by
              have hceq : A' 1 0 = 2 * A' 1 1 := by omega
              rw [hceq] at hdet'
              linear_combination hdet'
            have hu : IsUnit (A' 1 1) := isUnit_of_dvd_one ⟨A' 0 0 - 2 * A' 0 1, hfac.symm⟩
            rcases Int.isUnit_iff.mp hu with h | h <;> omega
          have hc2 : A' 1 0 = 2 := by omega
          have ha1 : A' 0 0 = 1 + 2 * A' 0 1 := by rw [hc2, hd1] at hdet'; omega
          have hA'_eq : A' = ModularGroup.T ^ (2 * b') * ModularGroup.lowerShearTwo := by
            ext i j
            obtain ⟨t00, t01, t10, t11⟩ :=
              T_zpow_mul_entries (2 * b') ModularGroup.lowerShearTwo
            fin_cases i <;> fin_cases j
            · change A' 0 0 = (ModularGroup.T ^ (2 * b') * ModularGroup.lowerShearTwo) 0 0
              rw [t00, ha1, hb']; simp [ModularGroup.coe_lowerShearTwo]; ring
            · change A' 0 1 = (ModularGroup.T ^ (2 * b') * ModularGroup.lowerShearTwo) 0 1
              rw [t01, hb']; simp [ModularGroup.coe_lowerShearTwo]
            · change A' 1 0 = (ModularGroup.T ^ (2 * b') * ModularGroup.lowerShearTwo) 1 0
              rw [t10, hc2]; simp [ModularGroup.coe_lowerShearTwo]
            · change A' 1 1 = (ModularGroup.T ^ (2 * b') * ModularGroup.lowerShearTwo) 1 1
              rw [t11, hd1]; simp [ModularGroup.coe_lowerShearTwo]
          rw [hA'_eq]
          have hc_base : 0 < ModularGroup.lowerShearTwo 1 0 := by
            simp [ModularGroup.coe_lowerShearTwo]
          exact theta3Law_T_two_mul_mul ModularGroup.lowerShearTwo_mem_Gamma_two hc_base b'
            theta3Law_lowerShearTwo
        · let B : SL(2, ℤ) := A' * ModularGroup.lowerShearTwo⁻¹
          have hB_mem : B ∈ CongruenceSubgroup.Gamma 2 :=
            mul_mem hA'_mem (inv_mem ModularGroup.lowerShearTwo_mem_Gamma_two)
          obtain ⟨_, _, hB10, hB11⟩ := mul_lowerShearTwo_inv_entries A'
          have hB10_pos : 0 < B 1 0 := by rw [hB10]; omega
          have hB_sum_pos : 0 < B 1 0 + 2 * B 1 1 := by rw [hB10, hB11]; omega
          have hB10_lt : (B 1 0).natAbs < n := by rw [← hA'n, hB10]; omega
          have hB_law : Theta3Law B := ih (B 1 0).natAbs hB10_lt hB_mem hB10_pos rfl
          have hmulB : B * ModularGroup.lowerShearTwo = A' := by
            simp [B, mul_assoc]
          rw [← hmulB]
          exact (theta3Law_iff_mul_lowerShearTwo hB_mem hB10_pos hB_sum_pos).mp hB_law
    have hA_eq : A = A' * ModularGroup.T ^ (2 * (-m)) := by
      simp [A', mul_assoc]
    rw [hA_eq]
    exact theta3Law_mul_T_two_mul hA'_mem hc' (-m) hA'_law

end Propagation

/-! ### 5. Main Public Theorems (Theorem 2 for `theta3`) -/

/-- **Theorem 2** (`arXiv:2207.12806`), transformation law for $\theta_3$ under
$A \in \Gamma(2)$ with $0 < A_{1,0}$ (in `UpperHalfPlane` action form):
$\theta_3(z / (c\tau + d), A \cdot \tau) =
  \alpha(A)\,\epsilon_3(A)\,(c\tau + d)^{1/2} e^{\pi i c z^2 / (c\tau + d)} \theta_3(z, \tau)$. -/
theorem theta3_gamma2_smul {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2) (hc : 0 < A 1 0)
    (z : ℂ) (τ : ℍ) :
    theta3 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) ((A • τ : ℍ) : ℂ) =
      theta3Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta3 z (τ : ℂ) :=
  theta3Law_of_gamma2 hA hc z τ

/-- **Theorem 2** (`arXiv:2207.12806`), explicit fractional-linear form (eq. (8)) for
$\theta_3$ under $A \in \Gamma(2)$ with $0 < A_{1,0}$:
$\theta_3\!\left(\frac{z}{c\tau + d}, \frac{a\tau + b}{c\tau + d}\right) =
  \alpha(A)\,\epsilon_3(A)\,(c\tau + d)^{1/2} e^{\pi i c z^2 / (c\tau + d)} \theta_3(z, \tau)$. -/
theorem theta3_gamma2_smul_eq_div {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (hc : 0 < A 1 0) (z : ℂ) (τ : ℍ) :
    theta3 (z / ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)))
        (((A 0 0 : ℂ) * (τ : ℂ) + (A 0 1 : ℂ)) /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) =
      theta3Alpha A * theta3Multiplier A * ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (Real.pi * Complex.I * (A 1 0 : ℂ) * z ^ 2 /
          ((A 1 0 : ℂ) * (τ : ℂ) + (A 1 1 : ℂ))) *
        theta3 z (τ : ℂ) := by
  rw [← coe_SL_smul A τ]
  exact theta3_gamma2_smul hA hc z τ

end Papers.arxiv_2207_12806
