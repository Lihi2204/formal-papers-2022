module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Deb, A. Dutta, A. K. Das, "Computation
   of a new error bound for tensor complementarity problem with P tensor", arXiv:2209.14845,
   https://arxiv.org/abs/2209.14845. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14845.MainResults

/-!
# Numerical Example, Maximizer Counterexample, and Non-Diagonal Witness (`arXiv:2209.14845`)

Formalizes the numerical illustration in Section 3.0.1 of Deb–Dutta–Das (`exampleTensor`,
`exampleQ`, `exampleSol`, `exampleApprox`, discriminant positivity `D = 5/4 > 0`, and the strict
inequality chain `LB < LB_AKD < ‖z - u‖_∞ < UB_AKD < UB`), the index-maximizer counterexample
for Equation (3.11) (`errata_maximizer_index_discrepancy`), and a non-diagonal `P`-tensor
non-vacuity witness on `Complementarity.nonDiagPTensor4`.
-/

public section

namespace Papers.arxiv_2209_14845

open scoped Topology
open Complementarity

section Helpers

private lemma sup'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · refine max_le ?_ ?_
    · exact Finset.le_sup' f (Finset.mem_univ 0)
    · exact Finset.le_sup' f (Finset.mem_univ 1)

private lemma inf'_fin_two (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · exact Finset.inf'_le f (Finset.mem_univ 0)
    · exact Finset.inf'_le f (Finset.mem_univ 1)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma norm_fin_two (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    intro i; fin_cases i
    · exact le_max_left |v 0| |v 1|
    · exact le_max_right |v 0| |v 1|
  · refine max_le ?_ ?_
    · simpa using norm_le_pi_norm v 0
    · simpa using norm_le_pi_norm v 1

private lemma rpow_one_third_of_cube {a b : ℝ} (ha : 0 ≤ a) (hb : a ^ 3 = b) :
    b ^ ((1 : ℝ) / ((4 : ℕ) - 1)) = a := by
  have h13 : (1 : ℝ) / ((4 : ℕ) - 1) = (3 : ℝ)⁻¹ := by norm_num
  rw [h13, ← hb, ← Real.rpow_natCast a 3, ← Real.rpow_mul ha]
  norm_num

end Helpers

section NumericalExample301

/-- The `4`-th order `2`-dimensional positive diagonal tensor `A ∈ T_{4,2}` with `a_{1111} = 1`
and `a_{2222} = 8` from Section 3.0.1. -/
def exampleTensor : CubicTensor 4 2 ℝ := CubicTensor.diagonal ![1, 8]

/-- Right-hand side vector `q = (1, -1)^T` from Section 3.0.1. -/
def exampleQ : Fin 2 → ℝ := ![1, -1]

/-- Exact TCP solution `z = (0, 0.5)^T` from Section 3.0.1. -/
noncomputable def exampleSol : Fin 2 → ℝ := ![0, 1 / 2]

/-- Approximate point `u = (0.5, 0.4)^T` from Section 3.0.1. -/
noncomputable def exampleApprox : Fin 2 → ℝ := ![1 / 2, 2 / 5]

theorem isPosDiagTensor_exampleTensor : IsPosDiagTensor exampleTensor := by
  rw [isPosDiagTensor_def]
  refine ⟨CubicTensor.isDiagonal_diagonal _, fun i ↦ ?_⟩
  fin_cases i <;> simp [exampleTensor]

theorem isPTensor_exampleTensor : IsPTensor exampleTensor :=
  isPosDiagTensor_exampleTensor.isPTensor (by decide) (by decide)

theorem isTCPSolution_exampleSol : IsTCPSolution exampleTensor exampleQ exampleSol := by
  rw [isTCPSolution_iff]
  have hdiag : exampleTensor.IsDiagonal := CubicTensor.isDiagonal_diagonal _
  have hA0 : tensorMulVec exampleTensor exampleSol 0 = 0 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, exampleSol]
  have hA1 : tensorMulVec exampleTensor exampleSol 1 = 1 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, exampleSol]
    norm_num
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [exampleSol]
  · fin_cases i
    · simp [hA0, exampleQ]
    · simp [hA1, exampleQ]
  · fin_cases i
    · simp [exampleSol]
    · simp [hA1, exampleQ]

theorem tensorInfNorm_exampleTensor : tensorInfNorm exampleTensor = 8 := by
  rw [isPosDiagTensor_exampleTensor.tensorInfNorm_eq_sup' (by decide), sup'_fin_two]
  simp [exampleTensor]

theorem alphaF_exampleTensor : alphaF exampleTensor = 1 := by
  have h0 : exampleTensor (fun _ ↦ 0) = 1 := by simp [exampleTensor]
  have h1 : exampleTensor (fun _ ↦ 1) = 8 := by simp [exampleTensor]
  rw [alphaF_eq_min_diag_rpow (by decide) (by decide) isPosDiagTensor_exampleTensor, inf'_fin_two,
    h0, h1, Real.one_rpow]
  exact min_eq_left (Real.one_le_rpow (x := 8) (z := 1 / ((4 : ℝ) - 1)) (by norm_num) (by norm_num))

theorem opF_exampleApprox_sub_sol :
    opF exampleTensor (exampleApprox - exampleSol) = ![1 / 2, -1 / 5] := by
  have hdiag : exampleTensor.IsDiagonal := CubicTensor.isDiagonal_diagonal _
  have h0 : tensorMulVec exampleTensor (exampleApprox - exampleSol) 0 = 1 / 8 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, exampleApprox, exampleSol]
    norm_num
  have h1 : tensorMulVec exampleTensor (exampleApprox - exampleSol) 1 = -1 / 125 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, exampleApprox, exampleSol]
    norm_num
  ext i; fin_cases i
  · simp only [opF_apply, h0, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [signedRpow_of_nonneg (by norm_num) (by norm_num)]
    exact rpow_one_third_of_cube (by norm_num) (by norm_num)
  · simp only [opF_apply, h1, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [signedRpow_of_nonpos (by norm_num) (by norm_num)]
    have hpow := rpow_one_third_of_cube (a := (1 / 5 : ℝ)) (b := (1 / 125 : ℝ))
      (by norm_num) (by norm_num)
    linarith [show -(-1 / 125 : ℝ) = 1 / 125 by norm_num]

theorem akdResidual_example :
    akdResidual exampleTensor exampleQ exampleSol exampleApprox = ![1 / 2, -1 / 5] := by
  have hdiag : exampleTensor.IsDiagonal := CubicTensor.isDiagonal_diagonal _
  have hw0 : tensorMulVec exampleTensor exampleSol 0 + exampleQ 0 = 1 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, exampleSol, exampleQ]
  have hw1 : tensorMulVec exampleTensor exampleSol 1 + exampleQ 1 = 0 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, exampleSol, exampleQ]
    norm_num
  have hF := opF_exampleApprox_sub_sol
  ext i; rw [akdResidual_eq_min]; fin_cases i
  · have hFi : opF exampleTensor (exampleApprox - exampleSol) 0 = 1 / 2 := by
      simpa using congrFun hF 0
    rw [opF_apply] at hFi
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hFi, hw0]
    rw [signedRpow_of_nonneg (by norm_num) (by norm_num), Real.one_rpow]
    simp [exampleApprox]
  · have hFi : opF exampleTensor (exampleApprox - exampleSol) 1 = -1 / 5 := by
      simpa using congrFun hF 1
    rw [opF_apply] at hFi
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, hFi, hw1,
      signedRpow_zero, add_zero]
    simp [exampleApprox]; norm_num

/-- Verification that the discriminant `D` in Section 3.0.1 equals `5 / 4 > 0`. -/
theorem akdDiscriminant_example_eq :
    akdDiscriminant exampleTensor exampleQ exampleSol exampleApprox 0 = 5 / 4 := by
  have hv := akdResidual_example
  have hv_norm : ‖akdResidual exampleTensor exampleQ exampleSol exampleApprox‖ = 1 / 2 := by
    rw [hv, norm_fin_two]; norm_num
  have h8 : tensorInfNorm exampleTensor ^ ((1 : ℝ) / ((4 : ℕ) - 1)) = 2 := by
    rw [tensorInfNorm_exampleTensor]
    exact rpow_one_third_of_cube (by norm_num) (by norm_num)
  have hv0 : akdResidual exampleTensor exampleQ exampleSol exampleApprox 0 = 1 / 2 := by
    simpa using congrFun hv 0
  rw [akdDiscriminant_def, hv_norm, h8, alphaF_exampleTensor, hv0]
  norm_num

/-- **Section 3.0.1 numerical comparison**: verifies `0 < D` and the strict chain
`LB < LB_AKD < ‖z - u‖_∞ < UB_AKD < UB` on `exampleTensor`. -/
theorem example_bounds_strict_improvement :
    0 < akdDiscriminant exampleTensor exampleQ exampleSol exampleApprox 0 ∧
    zzhLowerBound exampleTensor (akdResidual exampleTensor exampleQ exampleSol exampleApprox) <
      akdLowerBound exampleTensor exampleQ exampleSol exampleApprox 0 ∧
    akdLowerBound exampleTensor exampleQ exampleSol exampleApprox 0 <
      ‖exampleSol - exampleApprox‖ ∧
    ‖exampleSol - exampleApprox‖ <
      akdUpperBound exampleTensor exampleQ exampleSol exampleApprox 0 ∧
    akdUpperBound exampleTensor exampleQ exampleSol exampleApprox 0 <
      zzhUpperBound exampleTensor
        (akdResidual exampleTensor exampleQ exampleSol exampleApprox) := by
  have hv := akdResidual_example
  have hv_norm : ‖akdResidual exampleTensor exampleQ exampleSol exampleApprox‖ = 1 / 2 := by
    rw [hv, norm_fin_two]; norm_num
  have h8 : tensorInfNorm exampleTensor ^ ((1 : ℝ) / ((4 : ℕ) - 1)) = 2 := by
    rw [tensorInfNorm_exampleTensor]
    exact rpow_one_third_of_cube (by norm_num) (by norm_num)
  have hD := akdDiscriminant_example_eq
  have hdist : ‖exampleSol - exampleApprox‖ = 1 / 2 := by
    rw [norm_fin_two]
    simp only [Pi.sub_apply, exampleSol, exampleApprox, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hzzh_lo :
      zzhLowerBound exampleTensor (akdResidual exampleTensor exampleQ exampleSol exampleApprox) =
        1 / 6 := by
    rw [zzhLowerBound_def, hv_norm, h8]; norm_num
  have hzzh_hi :
      zzhUpperBound exampleTensor (akdResidual exampleTensor exampleQ exampleSol exampleApprox) =
        3 / 2 := by
    rw [zzhUpperBound_def, hv_norm, h8, alphaF_exampleTensor]; norm_num
  have hakd_lo :
      akdLowerBound exampleTensor exampleQ exampleSol exampleApprox 0 =
        (3 / 2 - Real.sqrt (5 / 4)) / 2 := by
    rw [akdLowerBound_def, hv_norm, h8, alphaF_exampleTensor, hD]; norm_num
  have hakd_hi :
      akdUpperBound exampleTensor exampleQ exampleSol exampleApprox 0 =
        (3 / 2 + Real.sqrt (5 / 4)) / 2 := by
    rw [akdUpperBound_def, hv_norm, h8, alphaF_exampleTensor, hD]; norm_num
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt (5 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt (5 / 4) < 7 / 6 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hD, hzzh_lo, hzzh_hi, hakd_lo, hakd_hi, hdist]
  refine ⟨by norm_num, by linarith, by linarith, by linarith, by linarith⟩

/-- Counterexample on `exampleTensor` (`P`-tensor of order `4`) demonstrating that the
maximizer of `i ↦ d i * (A d^{m-1})_i` (`i = 1`) differs from the maximizer of
`i ↦ d i * (F_A d)_i` (`i = 0`) required by Equation (3.11) of `arXiv:2209.14845`. -/
theorem errata_maximizer_index_discrepancy :
    let d : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    d 0 * tensorMulVec exampleTensor d 0 < d 1 * tensorMulVec exampleTensor d 1 ∧
      d 1 * opF exampleTensor d 1 < d 0 * opF exampleTensor d 0 := by
  intro d
  have hdiag : exampleTensor.IsDiagonal := CubicTensor.isDiagonal_diagonal _
  have hT0 : tensorMulVec exampleTensor d 0 = 1 / 8 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, d]; norm_num
  have hT1 : tensorMulVec exampleTensor d 1 = 8 / 27 := by
    rw [tensorMulVec_of_isDiagonal (by decide) hdiag]
    simp [exampleTensor, d]; norm_num
  have hF0 : opF exampleTensor d 0 = 1 / 2 := by
    rw [opF_apply, hT0, signedRpow_of_nonneg (by norm_num) (by norm_num)]
    exact rpow_one_third_of_cube (by norm_num) (by norm_num)
  have hF1 : opF exampleTensor d 1 = 2 / 3 := by
    rw [opF_apply, hT1, signedRpow_of_nonneg (by norm_num) (by norm_num)]
    exact rpow_one_third_of_cube (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hT0, hT1]
    norm_num
  · simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hF0, hF1]
    norm_num

end NumericalExample301

section NonDiagPTensorWitness

/-- Right-hand side vector `q = (-5, -1)^T` for the non-diagonal `P`-tensor witness. -/
def nonDiagExampleQ : Fin 2 → ℝ := ![-5, -1]

/-- Exact TCP solution `z = (2, 1)^T` for `TCP(nonDiagExampleQ, nonDiagPTensor4)`. -/
def nonDiagExampleSol : Fin 2 → ℝ := ![2, 1]

/-- Approximate point `u = (3, 1)^T` for the non-diagonal `P`-tensor witness. -/
def nonDiagExampleApprox : Fin 2 → ℝ := ![3, 1]

private lemma tensorMulVec_nonDiagPTensor4 (x : Fin 2 → ℝ) :
    tensorMulVec nonDiagPTensor4 x 0 = x 0 ^ 3 - 3 * x 1 ^ 3 ∧
      tensorMulVec nonDiagPTensor4 x 1 = x 1 ^ 3 := by
  have hsplit : ∀ i : Fin 2,
      tensorMulVec nonDiagPTensor4 x i =
        x i ^ 3 + ∑ α : Fin 3 → Fin 2,
          (if (Fin.cons i α ∘ Fin.cast (rfl : 3 + 1 = 4)) 0 = 0 ∧
              (Fin.cons i α ∘ Fin.cast (rfl : 3 + 1 = 4)) 1 = 1 ∧
              (Fin.cons i α ∘ Fin.cast (rfl : 3 + 1 = 4)) 2 = 1 ∧
              (Fin.cons i α ∘ Fin.cast (rfl : 3 + 1 = 4)) 3 = 1 then (-3 : ℝ) else 0) *
            ∏ j : Fin 3, x (α j) := by
    intro i
    have hid := tensorMulVec_idTensor (m := 4) (ι := Fin 2) (by decide) x i
    rw [tensorMulVec_apply (by decide)] at hid ⊢
    simp only [nonDiagPTensor4_apply, add_mul, Finset.sum_add_distrib]
    rw [hid]
  refine ⟨?_, ?_⟩
  · rw [hsplit 0, Finset.sum_eq_single (![1, 1, 1] : Fin 3 → Fin 2)]
    · simp [Fin.prod_univ_three]
      ring
    · intro α _ hne
      have hcond : ¬ ((Fin.cons (0 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 0 = 0 ∧
          (Fin.cons (0 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 1 = 1 ∧
          (Fin.cons (0 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 2 = 1 ∧
          (Fin.cons (0 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 3 = 1) := by
        rintro ⟨_, h1, h2, h3⟩
        change α 0 = 1 at h1
        change α 1 = 1 at h2
        change α 2 = 1 at h3
        apply hne
        ext j; fin_cases j <;> simp [h1, h2, h3]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hsplit 1]
    have hzero : ∑ α : Fin 3 → Fin 2,
        (if (Fin.cons (1 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 0 = 0 ∧
            (Fin.cons (1 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 1 = 1 ∧
            (Fin.cons (1 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 2 = 1 ∧
            (Fin.cons (1 : Fin 2) α ∘ Fin.cast (rfl : 3 + 1 = 4)) 3 = 1 then (-3 : ℝ) else 0) *
          ∏ j : Fin 3, x (α j) = 0 :=
      Finset.sum_eq_zero fun α _ ↦ by simp
    rw [hzero, add_zero]

theorem isTCPSolution_nonDiagExampleSol :
    IsTCPSolution nonDiagPTensor4 nonDiagExampleQ nonDiagExampleSol := by
  rw [isTCPSolution_iff]
  obtain ⟨h0, h1⟩ := tensorMulVec_nonDiagPTensor4 nonDiagExampleSol
  have h0' : tensorMulVec nonDiagPTensor4 nonDiagExampleSol 0 = 5 := by
    rw [h0]; simp [nonDiagExampleSol]; norm_num
  have h1' : tensorMulVec nonDiagPTensor4 nonDiagExampleSol 1 = 1 := by
    rw [h1]; simp [nonDiagExampleSol]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> simp [nonDiagExampleSol]
  · fin_cases i
    · simp [h0', nonDiagExampleQ]
    · simp [h1', nonDiagExampleQ]
  · fin_cases i
    · simp [h0', nonDiagExampleQ]
    · simp [h1', nonDiagExampleQ]

/-- Non-degenerate joint-hypothesis witness on the non-diagonal `P`-tensor `nonDiagPTensor4`
(`m = 4`, `n = 2`), showing all hypotheses and conclusions of `global_error_bound_of_isPTensor`
and `relative_error_bound_of_isPTensor` are jointly satisfied on a non-diagonal `P`-tensor. -/
theorem nonDiagPTensor4_joint_witness :
    IsPTensor nonDiagPTensor4 ∧
      ¬ CubicTensor.IsDiagonal nonDiagPTensor4 ∧
      IsTCPSolution nonDiagPTensor4 nonDiagExampleQ nonDiagExampleSol ∧
      nonDiagExampleSol ≠ 0 ∧
      posPart (-nonDiagExampleQ) ≠ 0 ∧
      nonDiagExampleApprox ≠ nonDiagExampleSol ∧
      akdResidual nonDiagPTensor4 nonDiagExampleQ nonDiagExampleSol nonDiagExampleApprox 0 ≠ 0 ∧
      akdLowerBound nonDiagPTensor4 nonDiagExampleQ nonDiagExampleSol nonDiagExampleApprox 0 ≤
        ‖nonDiagExampleSol - nonDiagExampleApprox‖ ∧
      ‖nonDiagExampleSol - nonDiagExampleApprox‖ ≤
        akdUpperBound nonDiagPTensor4 nonDiagExampleQ nonDiagExampleSol nonDiagExampleApprox 0 := by
  have hP : IsPTensor nonDiagPTensor4 := isPTensor_nonDiagPTensor4
  have hnot_diag : ¬ CubicTensor.IsDiagonal nonDiagPTensor4 := fun hd ↦
    nonDiagPTensor4_not_diag (hd ![0, 1, 1, 1] ⟨0, 1, by decide⟩)
  have hz : IsTCPSolution nonDiagPTensor4 nonDiagExampleQ nonDiagExampleSol :=
    isTCPSolution_nonDiagExampleSol
  have hz_ne : nonDiagExampleSol ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; simp [nonDiagExampleSol] at this
  have hq_ne : posPart (-nonDiagExampleQ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; simp [posPart_apply, nonDiagExampleQ] at this
  have huz : nonDiagExampleApprox ≠ nonDiagExampleSol := fun h0 ↦ by
    have := congrFun h0 0; simp [nonDiagExampleApprox, nonDiagExampleSol] at this
  have hdiff : nonDiagExampleApprox - nonDiagExampleSol = ![1, 0] := by
    ext i; fin_cases i <;> simp [nonDiagExampleApprox, nonDiagExampleSol]; norm_num
  have hF0 : opF nonDiagPTensor4 (nonDiagExampleApprox - nonDiagExampleSol) 0 = 1 := by
    obtain ⟨h0, _⟩ := tensorMulVec_nonDiagPTensor4 (nonDiagExampleApprox - nonDiagExampleSol)
    rw [opF_apply, h0, hdiff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
    rw [signedRpow_of_nonneg (by norm_num) zero_le_one, Real.one_rpow]
  have hF1 : opF nonDiagPTensor4 (nonDiagExampleApprox - nonDiagExampleSol) 1 = 0 := by
    obtain ⟨_, h1⟩ := tensorMulVec_nonDiagPTensor4 (nonDiagExampleApprox - nonDiagExampleSol)
    rw [opF_apply, h1, hdiff]
    simp
  have ht :
      (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦
        (nonDiagExampleApprox - nonDiagExampleSol) i *
          opF nonDiagPTensor4 (nonDiagExampleApprox - nonDiagExampleSol) i) =
      (nonDiagExampleApprox - nonDiagExampleSol) 0 *
        opF nonDiagPTensor4 (nonDiagExampleApprox - nonDiagExampleSol) 0 := by
    rw [sup'_fin_two, hF0, hF1, hdiff]
    simp
  obtain ⟨hv_ne, _, hlo, hhi⟩ :=
    global_error_bound_of_isPTensor (by decide) hP hz nonDiagExampleApprox ht
  exact ⟨hP, hnot_diag, hz, hz_ne, hq_ne, huz, hv_ne huz, hlo, hhi⟩

end NonDiagPTensorWitness

end Papers.arxiv_2209_14845
