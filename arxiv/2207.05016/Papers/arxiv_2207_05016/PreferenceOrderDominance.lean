module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanyukta Deshpande, Lavanya Marla, Alan
   Scheller-Wolf, Siddharth Prakash Singh, "Capacity Management in a Pandemic with Endogenous
   Patient Choices and Flows", arXiv:2207.05016 (v1), https://arxiv.org/abs/2207.05016. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05016.ExtremeSet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominance, Marginal Costs, Slopes, and Thresholds (`arXiv:2207.05016`)

Formalizes the analytic backbone of Section 4.3 (`thm: preference order`) in Deshpande, Marla,
Scheller-Wolf, and Singh (`arXiv:2207.05016v1`):

1. Marginal cost vector `kappaVec`, strict ordering `0 < k3 < k2 < k0 < 1`, and exact capacity
   objective identity `objective_eq_kappa`.
2. Unconditional perturbation elimination of suboptimal bases (`b16b`, `b16c`, `b14b`, `b15b`) and
   permanent strict dominance of Combination `9`.
3. Clinic-flow identity `flowH2_clinic_mu_eq` and `P(covid) > 1/2` level dominances.
4. `Lemma A` (`objective_lt_extObj678_of_aE1_eq_one_aE3_lt_one`), Z-matrix derivative signs,
   and universal slope chain across Groups I–III.

## Source correspondence

Corresponds to `arxivsubmission.tex` (`arXiv:2207.05016v1`),
Section 4.3 (`sec: preferenceorder`, `thm: preference order`, `tab: preforder`).
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ### 1. Marginal Cost Vector `kappaVec` and Exact Objective Identity -/

/-- Marginal cost vector `kappa = (M_free^T)⁻¹ *ᵥ costWeights` (`Fin 4 → ℝ`). -/
noncomputable def kappaVec (P : HospitalParams) : Fin 4 → ℝ :=
  (repoMatrixFree P)ᵀ⁻¹ *ᵥ costWeights P

lemma kappaVec_def (P : HospitalParams) :
    kappaVec P = (repoMatrixFree P)ᵀ⁻¹ *ᵥ costWeights P := by rfl

/-- Zero-capacity baseline objective `kappa ⬝ᵥ [lam1, lam2*pc, lam2*(1-pc), lam3]`. -/
noncomputable def obj0 (P : HospitalParams) : ℝ :=
  kappaVec P ⬝ᵥ ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3]

lemma obj0_def (P : HospitalParams) :
    obj0 P = kappaVec P ⬝ᵥ ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3] := by rfl

lemma inv_nonneg_of_isZMatrix_colSum_pos {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hZ : A.IsZMatrix) (hcol : ∀ j : Fin 4, 0 < A 0 j + A 1 j + A 2 j + A 3 j) :
    IsUnit A.det ∧ A⁻¹.IsEntrywiseNonneg ∧ ∀ i, 0 < A⁻¹ i i := by
  have hZ' := Matrix.isZMatrix_iff.mp hZ
  have hoff (j : Fin 4) : A.offDiagColSum j = A j j - (A 0 j + A 1 j + A 2 j + A 3 j) := by
    rw [Matrix.offDiagColSum_def]
    have hsum : ∑ i ∈ Finset.univ.erase j, ‖A i j‖ = -∑ i ∈ Finset.univ.erase j, A i j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ Real.norm_of_nonpos (hZ' (Finset.mem_erase.mp hi).1)
    have hpart := Finset.add_sum_erase Finset.univ (fun i ↦ A i j) (Finset.mem_univ j)
    have hall : (∑ i : Fin 4, A i j) = A 0 j + A 1 j + A 2 j + A 3 j := Fin.sum_univ_four _
    linarith
  have hdiag : ∀ j, 0 < A j j := fun j ↦ by
    have hnn : 0 ≤ A.offDiagColSum j := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith [hoff j, hcol j]
  have hdom : A.IsStrictlyColDiagDominant := Matrix.isStrictlyColDiagDominant_iff.mpr fun j ↦ by
    rw [Real.norm_of_nonneg (hdiag j).le, hoff j]; linarith [hcol j]
  obtain ⟨hM, hinv⟩ := inv_isEntrywiseNonneg_of_colDiagDom hZ hdom hdiag
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  refine ⟨hdet, hinv, fun i ↦ ?_⟩
  have hrow := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i i) (Matrix.nonsing_inv_mul _ hdet)
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow
  have hle : ∑ k ∈ Finset.univ.erase i, A⁻¹ i k * A k i ≤ 0 := Finset.sum_nonpos fun k hk ↦
    mul_nonpos_of_nonneg_of_nonpos (hinv i k) (hZ' (Finset.mem_erase.mp hk).1)
  exact pos_of_mul_pos_left (by linarith) (hdiag i).le

private noncomputable def zMatGen (P : HospitalParams)
    (pc_dir d0 dC dN sC sN e12 e21 f10 f20 r30 r31 r32 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => P.sig1 + P.d12 + P.d10 + d0
    | 0, 1 => -(P.d21 + sC) | 0, 2 => -(P.d21 + sN) | 0, 3 => 0
    | 1, 0 => -(P.d12 * pc_dir + f10)
    | 1, 1 => P.sig2 + P.d23 + P.d21 + dC | 1, 2 => -e12 | 1, 3 => -(P.d32 * pc_dir)
    | 2, 0 => -(P.d12 * (1 - pc_dir) + f20)
    | 2, 1 => -e21 | 2, 2 => P.sig2 + P.d23 + P.d21 + dN | 2, 3 => -(P.d32 * (1 - pc_dir))
    | 3, 0 => -r30 | 3, 1 => -(P.d23 + r31)
    | 3, 2 => -(P.d23 + r32) | 3, 3 => P.d32 + P.d34 + P.sig3

private lemma zMatGen_inv_nonneg {P : HospitalParams} (hP : P.WellPosed)
    {pc_dir d0 dC dN sC sN e12 e21 f10 f20 r30 r31 r32 : ℝ}
    (hpc0 : 0 ≤ pc_dir) (hpc1 : pc_dir ≤ 1)
    (hsC : 0 ≤ sC) (hsN : 0 ≤ sN) (he12 : 0 ≤ e12) (he21 : 0 ≤ e21)
    (hf10 : 0 ≤ f10) (hf20 : 0 ≤ f20) (hr30 : 0 ≤ r30) (hr31 : 0 ≤ r31) (hr32 : 0 ≤ r32)
    (hc0 : f10 + f20 + r30 ≤ d0) (hc1 : sC + e21 + r31 ≤ dC) (hc2 : sN + e12 + r32 ≤ dN) :
    let M := zMatGen P pc_dir d0 dC dN sC sN e12 e21 f10 f20 r30 r31 r32
    IsUnit M.det ∧ M⁻¹.IsEntrywiseNonneg ∧ ∀ i, 0 < M⁻¹ i i := by
  intro M
  have := hP.d12_nonneg; have := hP.d21_nonneg; have := hP.d23_nonneg; have := hP.d32_nonneg
  have h1pc : 0 ≤ 1 - pc_dir := sub_nonneg.mpr hpc1
  have hZ : M.IsZMatrix := Matrix.isZMatrix_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [M, zMatGen, Matrix.of_apply] at hij ⊢ <;>
      first | exact False.elim (hij rfl) | exact le_rfl | (refine neg_nonpos.mpr ?_; positivity)
  refine inv_nonneg_of_isZMatrix_colSum_pos hZ fun j ↦ by
    fin_cases j <;> simp only [M, zMatGen, Matrix.of_apply] <;>
      linarith [hP.sig1_pos, hP.d10_nonneg, hP.sig2_pos, hP.sig3_pos, hP.d34_nonneg]

private lemma q_tau_mul_d21_eq (P : HospitalParams) (c : Combination) (v2 v3 : ℝ) :
    -(if c.isCFull then 0 else -(P.tauC * P.d21)) * v2 -
        (if c.isNFull then 0 else -(P.tauN * P.d21)) * v3 =
      P.d21 * ((if c.isCFull then 0 else P.tauC * v2) +
        (if c.isNFull then 0 else P.tauN * v3)) := by
  cases c.isCFull <;> cases c.isNFull <;> simp <;> ring

private lemma repoMatrixFree_transpose_mulVec_kappaVec {P : HospitalParams} (hP : P.WellPosed) :
    (repoMatrixFree P)ᵀ *ᵥ kappaVec P = costWeights P := by
  have hdet : IsUnit (repoMatrixFree P)ᵀ.det := by
    rw [Matrix.det_transpose]; exact repoMatrixFree_isUnit_det hP
  rw [kappaVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

private lemma repoMulVec_transpose_apply (P : HospitalParams) (x : Fin 4 → ℝ) :
    (repoMatrixFree P)ᵀ *ᵥ x =
      ![(P.sig1 + P.d12 + P.d10) * x 0 - P.d12 * P.pc * x 1 - P.d12 * (1 - P.pc) * x 2,
        -P.d21 * x 0 + (P.sig2 + P.d23 + P.d21) * x 1 - P.d23 * x 3,
        -P.d21 * x 0 + (P.sig2 + P.d23 + P.d21) * x 2 - P.d23 * x 3,
        -P.d32 * P.pc * x 1 - P.d32 * (1 - P.pc) * x 2 + (P.d32 + P.d34 + P.sig3) * x 3] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.transpose_apply] <;> ring

private lemma kappaVec_eqs {P : HospitalParams} (hP : P.WellPosed) :
    (P.sig1 + P.d12 + P.d10) * kappaVec P 0 - P.d12 * P.pc * kappaVec P 1 -
        P.d12 * (1 - P.pc) * kappaVec P 2 = P.d10 + P.s1 * P.sig1 ∧
      -P.d21 * kappaVec P 0 + (P.sig2 + P.d23 + P.d21) * kappaVec P 1 -
        P.d23 * kappaVec P 3 = P.s2 * P.sig2 ∧
      -P.d21 * kappaVec P 0 + (P.sig2 + P.d23 + P.d21) * kappaVec P 2 -
        P.d23 * kappaVec P 3 = P.s2 * P.sig2 ∧
      -P.d32 * P.pc * kappaVec P 1 - P.d32 * (1 - P.pc) * kappaVec P 2 +
        (P.d32 + P.d34 + P.sig3) * kappaVec P 3 = P.s3 * P.sig3 := by
  have hM := repoMatrixFree_transpose_mulVec_kappaVec hP
  rw [repoMulVec_transpose_apply] at hM
  exact ⟨by simpa using congrFun hM 0, by simpa using congrFun hM 1,
    by simpa using congrFun hM 2, by simpa using congrFun hM 3⟩

/-- By symmetry of `s_2` severity costs, `kappaVec P 1 = kappaVec P 2`. -/
lemma kappaVec_one_eq_two {P : HospitalParams} (hP : P.WellPosed) :
    kappaVec P 1 = kappaVec P 2 := by
  obtain ⟨_, h1, h2, _⟩ := kappaVec_eqs hP
  have hD2 : 0 < P.sig2 + P.d23 + P.d21 := by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    (P.sig2 + P.d23 + P.d21) * (kappaVec P 1 - kappaVec P 2) = 0)).resolve_left hD2.ne')

/-- Strict ordering of marginal costs: `0 < k3 < k2 < k0 < 1`. -/
theorem kappaVec_ordering {P : HospitalParams} (hP : P.WellPosed) :
    0 < kappaVec P 3 ∧ kappaVec P 3 < kappaVec P 2 ∧
      kappaVec P 2 < kappaVec P 0 ∧ kappaVec P 0 < 1 := by
  have hZT := Matrix.isZMatrix_transpose_iff.mpr (repoMatrixFree_isZMatrix hP)
  have hdomT := Matrix.isStrictlyColDiagDominant_iff_transpose.mp
    (repoMatrixFree_isStrictlyColDiagDominant hP)
  have hdiagT (i : Fin 4) : 0 < (repoMatrixFree P)ᵀ i i := repoMatrixFree_diag_pos hP i
  have hk_nn := mulVec_nonneg_of_isRowDiagDominant_isZMatrix hZT hdomT hdiagT
    (repoMatrixFree_transpose_mulVec_kappaVec hP) fun i ↦ by
      fin_cases i
      · exact add_nonneg hP.d10_nonneg (mul_nonneg hP.s1_pos.le hP.sig1_pos.le)
      · exact mul_nonneg hP.s2_pos.le hP.sig2_pos.le
      · exact mul_nonneg hP.s2_pos.le hP.sig2_pos.le
      · exact mul_nonneg hP.s3_pos.le hP.sig3_pos.le
  have h12 := kappaVec_one_eq_two hP; obtain ⟨e0, e1, e2, e3⟩ := kappaVec_eqs hP
  have hs2 : P.s2 < 1 := hP.s2_lt_s1.trans hP.s1_lt_one
  have hs3 : P.s3 < 1 := hP.s3_lt_s2.trans hs2
  have hsub_one : (repoMatrixFree P)ᵀ *ᵥ (fun i ↦ 1 - kappaVec P i) =
      ![(1 - P.s1) * P.sig1, (1 - P.s2) * P.sig2, (1 - P.s2) * P.sig2,
        P.d34 + (1 - P.s3) * P.sig3] := by
    rw [repoMulVec_transpose_apply]; ext i; fin_cases i <;> dsimp <;>
      [linear_combination -e0; linear_combination -e1;
       linear_combination -e2; linear_combination -e3]
  have hle_one := mulVec_nonneg_of_isRowDiagDominant_isZMatrix hZT hdomT hdiagT hsub_one fun i ↦ by
    fin_cases i <;> dsimp
    · exact mul_nonneg (sub_nonneg.mpr hP.s1_lt_one.le) hP.sig1_pos.le
    · exact mul_nonneg (sub_nonneg.mpr hs2.le) hP.sig2_pos.le
    · exact mul_nonneg (sub_nonneg.mpr hs2.le) hP.sig2_pos.le
    · exact add_nonneg hP.d34_nonneg (mul_nonneg (sub_nonneg.mpr hs3.le) hP.sig3_pos.le)
  rw [h12] at e0 e3
  have e0' : (P.sig1 + P.d12 + P.d10) * kappaVec P 0 =
      P.d12 * kappaVec P 2 + P.d10 + P.s1 * P.sig1 := by linear_combination e0
  have e2' : (P.sig2 + P.d23 + P.d21) * kappaVec P 2 =
      P.d21 * kappaVec P 0 + P.d23 * kappaVec P 3 + P.s2 * P.sig2 := by linear_combination e2
  have e3' : (P.d32 + P.d34 + P.sig3) * kappaVec P 3 =
      P.d32 * kappaVec P 2 + P.s3 * P.sig3 := by linear_combination e3
  have hk3_pos : 0 < kappaVec P 3 := pos_of_mul_pos_right
    (by have := mul_pos hP.s3_pos hP.sig3_pos; have := mul_nonneg hP.d32_nonneg (hk_nn 2)
        linarith : 0 < (P.d32 + P.d34 + P.sig3) * kappaVec P 3)
    (by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos])
  have hk0_lt : kappaVec P 0 < 1 := by
    have h1 : 0 < (P.sig1 + P.d12 + P.d10) * (1 - kappaVec P 0) := by
      have := mul_pos (sub_pos.mpr hP.s1_lt_one) hP.sig1_pos
      have := mul_nonneg hP.d12_nonneg (hle_one 2); linarith
    linarith [pos_of_mul_pos_right h1 (by linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg])]
  have hk2_lt_0 : kappaVec P 2 < kappaVec P 0 := by
    by_contra hle; push Not at hle
    have : P.d10 * kappaVec P 2 ≤ P.d10 := by nlinarith [hle_one 2, hP.d10_nonneg]
    have : P.s1 * P.sig1 ≤ kappaVec P 2 * P.sig1 := by
      nlinarith [mul_le_mul_of_nonneg_left hle
        (by linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d12 + P.d10)]
    have hk2_s2 : P.s2 < kappaVec P 2 := hP.s2_lt_s1.trans_le (by nlinarith [hP.sig1_pos])
    have hd23 : P.d23 * kappaVec P 2 < P.d23 * kappaVec P 3 := by
      have := mul_le_mul_of_nonneg_left hle hP.d21_nonneg
      have := mul_lt_mul_of_pos_right hk2_s2 hP.sig2_pos; linarith
    have h23 : kappaVec P 2 < kappaVec P 3 := by
      by_contra h32; exact absurd (mul_le_mul_of_nonneg_left (not_lt.mp h32) hP.d23_nonneg)
        hd23.not_ge
    have := mul_le_mul_of_nonneg_left h23.le hP.d32_nonneg
    have := mul_nonneg hP.d34_nonneg hk3_pos.le; nlinarith [hP.sig3_pos, hP.s3_lt_s2]
  have hk3_lt_2 : kappaVec P 3 < kappaVec P 2 := by
    by_contra hle; push Not at hle
    have := mul_le_mul_of_nonneg_left hle hP.d32_nonneg
    have := mul_nonneg hP.d34_nonneg hk3_pos.le
    have hk3_s3 : kappaVec P 3 ≤ P.s3 := by nlinarith [hP.sig3_pos]
    have := mul_le_mul_of_nonneg_left hk2_lt_0.le hP.d21_nonneg
    have := mul_le_mul_of_nonneg_left hle hP.d23_nonneg
    have := mul_lt_mul_of_pos_right ((hle.trans hk3_s3).trans_lt hP.s3_lt_s2) hP.sig2_pos
    linarith
  exact ⟨hk3_pos, hk3_lt_2, hk2_lt_0, hk0_lt⟩

/-- Exact marginal-cost objective decomposition for every `IsFeasible P Gam x`. -/
theorem objective_eq_kappa {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) :
    objective P x = obj0 P - kappaVec P 2 * x.totalCap -
      (kappaVec P 0 - kappaVec P 2) * x.muE1 +
      (kappaVec P 2 - kappaVec P 3) * served3 P x +
      kappaVec P 0 * P.d21 * (x.qC + x.qN) := by
  rw [objective_eq_dotProduct, (repoMatrixFree_transpose_mulVec_kappaVec hP).symm,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, repoMatrixFree_mulVec_repoVec hx]
  have hdot : kappaVec P ⬝ᵥ repoNetRhs P x =
      kappaVec P 0 * (P.lam1 + (x.qC + x.qN) * P.d21 - x.muE1) +
      kappaVec P 1 * (P.lam2 * P.pc - served2C P x) +
      kappaVec P 2 * (P.lam2 * (1 - P.pc) - served2N P x) +
      kappaVec P 3 * (P.lam3 - served3 P x) := by
    rw [dotProduct, Fin.sum_univ_four]
    simp only [repoNetRhs_zero, repoNetRhs_one, repoNetRhs_two, repoNetRhs_three]
  have h0 : obj0 P = kappaVec P 0 * P.lam1 + kappaVec P 1 * (P.lam2 * P.pc) +
      kappaVec P 2 * (P.lam2 * (1 - P.pc)) + kappaVec P 3 * P.lam3 := by
    rw [obj0_def, dotProduct, Fin.sum_univ_four]; simp
  rw [hdot, h0, kappaVec_one_eq_two hP]; linear_combination kappaVec P 2 * totalCap_eq_sum_served hx

private lemma objDual_eq_kappa_gen {P : HospitalParams} (hP : P.WellPosed) {l0 l1 l2 l3 Gam : ℝ}
    {c : Combination} {v : Fin 8 → ℝ}
    (he0 : v 0 + (if c.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if c.isNFull then 0 else -(P.tauN * P.d21)) * v 3 +
      (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 0 = l0)
    (he1 : v 2 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 1 = l1)
    (he2 : v 3 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 2 = l2)
    (he3 : v 1 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 3 = l3)
    (he4 : v 0 + v 1 + v 2 + v 3 = Gam) :
    objDual P v = kappaVec P ⬝ᵥ ![l0, l1, l2, l3] - kappaVec P 2 * Gam -
      (kappaVec P 0 - kappaVec P 2) * v 0 + (kappaVec P 2 - kappaVec P 3) * v 1 +
      kappaVec P 0 * P.d21 * ((if c.isCFull then 0 else P.tauC * v 2) +
        (if c.isNFull then 0 else P.tauN * v 3)) := by
  set H : Fin 4 → ℝ := ![v 4, v 5, v 6, v 7]
  have hobj : objDual P v = costWeights P ⬝ᵥ H := by
    rw [objDual_apply, dotProduct, Fin.sum_univ_four]; simp [H]
  rw [hobj, (repoMatrixFree_transpose_mulVec_kappaVec hP).symm, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec]
  have hMH : repoMatrixFree P *ᵥ H = ![l0 + P.d21 * ((if c.isCFull then 0 else P.tauC * v 2) +
      (if c.isNFull then 0 else P.tauN * v 3)) - v 0, l1 - v 2, l2 - v 3, l3 - v 1] := by
    have hq := q_tau_mul_d21_eq P c (v 2) (v 3)
    ext i; fin_cases i <;> dsimp [H] at he0 he1 he2 he3 ⊢ <;> linarith
  have h0 : kappaVec P ⬝ᵥ ![l0, l1, l2, l3] = kappaVec P 0 * l0 + kappaVec P 1 * l1 +
      kappaVec P 2 * l2 + kappaVec P 3 * l3 := by rw [dotProduct, Fin.sum_univ_four]; simp
  rw [hMH, dotProduct, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h0, kappaVec_one_eq_two hP]; linear_combination -kappaVec P 2 * he4

/-- Dual marginal-cost objective identity for any vector satisfying `combEqLin P c`. -/
lemma objDual_eq_kappa {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {c : Combination}
    {v : Fin 8 → ℝ} (heq : ∀ i : Fin 8, combEqLin P c i v = combEqRhs P Gam c i) :
    objDual P v = obj0 P - kappaVec P 2 * Gam -
      (kappaVec P 0 - kappaVec P 2) * v 0 + (kappaVec P 2 - kappaVec P 3) * v 1 +
      kappaVec P 0 * P.d21 * ((if c.isCFull then 0 else P.tauC * v 2) +
        (if c.isNFull then 0 else P.tauN * v 3)) :=
  objDual_eq_kappa_gen hP (by simpa [combEqLin_0] using heq 0)
    (by simpa [combEqLin_1] using heq 1) (by simpa [combEqLin_2] using heq 2)
    (by simpa [combEqLin_3] using heq 3) (by simpa [combEqLin_4] using heq 4)

/-! ### 2. Perturbation Elimination of Suboptimal Bases and Dominance of Combination `9` -/

private lemma objDual_ker_eq_kappa {P : HospitalParams} (hP : P.WellPosed) {c : Combination}
    {dv : Fin 8 → ℝ} (hdv : ∀ i : Fin 8, combEqLin P c i dv = 0) :
    objDual P dv = -(kappaVec P 0 - kappaVec P 2) * dv 0 +
      (kappaVec P 2 - kappaVec P 3) * dv 1 + kappaVec P 0 * P.d21 *
        ((if c.isCFull then 0 else P.tauC * dv 2) + (if c.isNFull then 0 else P.tauN * dv 3)) := by
  have h := objDual_eq_kappa_gen hP (l0 := 0) (l1 := 0) (l2 := 0) (l3 := 0) (Gam := 0)
    (by simpa [combEqLin_0] using hdv 0) (by simpa [combEqLin_1] using hdv 1)
    (by simpa [combEqLin_2] using hdv 2) (by simpa [combEqLin_3] using hdv 3)
    (by simpa [combEqLin_4] using hdv 4)
  simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero, sub_zero] at h; linarith [h]

private lemma h1_pos_of_aE1_lt {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hxF : IsFeasible P Gam x) (ha1 : x.aE1 < 1) : 0 < x.h1 := by
  have h := hxF.flowH1; rw [flowH1Eq_def] at h
  have := hP.lam1_pos; have := mul_nonneg hxF.h_nonneg.1 hP.b1_nonneg
  have := mul_nonneg (add_nonneg hxF.q_nonneg.2.2.1 hxF.q_nonneg.2.2.2) hP.d21_nonneg
  have := sub_pos.mpr ha1; have := mul_nonneg (add_nonneg hxF.h_nonneg.2.1 hxF.h_nonneg.2.2.1)
    hP.d21_nonneg; exact pos_of_mul_pos_left (by nlinarith) (den1_678_pos hP).le

private lemma h2_pos_of_aE2_zero {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hxF : IsFeasible P Gam x) (ha2 : x.aE2 = 0) :
    (x.aC < 1 → 0 < x.h2C) ∧ (x.aN < 1 → 0 < x.h2N) := by
  have h2C := hxF.flowH2C; have h2N := hxF.flowH2N
  rw [flowH2CEq_def, ha2, sub_zero, mul_one] at h2C
  rw [flowH2NEq_def, ha2, sub_zero, mul_one] at h2N
  have hdC := mul_nonneg (add_nonneg (mul_nonneg hxF.h_nonneg.2.2.2 hP.d32_nonneg)
    (mul_nonneg hxF.h_nonneg.1 hP.d12_nonneg)) hP.pc_pos.le
  have hdN := mul_nonneg (add_nonneg (mul_nonneg hxF.h_nonneg.2.2.2 hP.d32_nonneg)
    (mul_nonneg hxF.h_nonneg.1 hP.d12_nonneg)) (sub_nonneg.mpr hP.pc_lt_one.le)
  refine ⟨fun ha ↦ pos_of_mul_pos_left ?_ (den2_678_pos hP).le,
    fun ha ↦ pos_of_mul_pos_left ?_ (den2_678_pos hP).le⟩
  · have := mul_pos (add_pos_of_pos_of_nonneg (mul_pos hP.pc_pos hP.lam2_pos)
      (mul_nonneg hxF.h_nonneg.2.1 hP.b2_nonneg)) (sub_pos.mpr ha); linarith
  · have := mul_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hP.pc_lt_one) hP.lam2_pos)
      (mul_nonneg hxF.h_nonneg.2.2.1 hP.b2_nonneg)) (sub_pos.mpr ha); linarith

private lemma h3_pos_of_aE3_zero {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hxF : IsFeasible P Gam x) (ha3 : x.aE3 = 0) : 0 < x.h3 := by
  have h := hxF.flowH3; rw [flowH3Eq_def, ha3, sub_zero, mul_one] at h
  have := mul_nonneg hP.d23_nonneg (add_nonneg hxF.h_nonneg.2.1 hxF.h_nonneg.2.2.1)
  exact pos_of_mul_pos_left
    (by linarith [hP.lam3_pos, mul_nonneg hxF.h_nonneg.2.2.2 hP.b3_nonneg]) (den3_678_pos hP).le

private lemma h2_pos_of_h1_h3_pos {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hxF : IsFeasible P Gam x) (ha2 : x.aE2 = 0) (hh1 : 0 < x.h1)
    (hh3 : 0 < x.h3) (hd : 0 < P.d12 ∨ 0 < P.d32) : 0 < x.h2C ∧ 0 < x.h2N := by
  have hd_pos : 0 < x.h3 * P.d32 + x.h1 * P.d12 := hd.elim
    (fun h12 ↦ add_pos_of_nonneg_of_pos (mul_nonneg hh3.le hP.d32_nonneg) (mul_pos hh1 h12))
    (fun h32 ↦ add_pos_of_pos_of_nonneg (mul_pos hh3 h32) (mul_nonneg hh1.le hP.d12_nonneg))
  have h2C := hxF.flowH2C; have h2N := hxF.flowH2N
  rw [flowH2CEq_def, ha2] at h2C; rw [flowH2NEq_def, ha2] at h2N
  have := mul_pos hd_pos hP.pc_pos; have := mul_pos hd_pos (sub_pos.mpr hP.pc_lt_one)
  have := mul_nonneg (add_nonneg (mul_nonneg hP.pc_pos.le hP.lam2_pos.le)
    (mul_nonneg hxF.h_nonneg.2.1 hP.b2_nonneg)) (sub_nonneg.mpr hxF.aC_mem.2)
  have := mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hP.lam2_pos.le)
    (mul_nonneg hxF.h_nonneg.2.2.1 hP.b2_nonneg)) (sub_nonneg.mpr hxF.aN_mem.2)
  exact ⟨pos_of_mul_pos_left (by linarith) (den2_678_pos hP).le,
    pos_of_mul_pos_left (by linarith) (den2_678_pos hP).le⟩

private lemma contradict_opt_perturb {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} (hc : c.IsLinComb) {x : FluidState}
    (hx : Combination.IsFeasibleIn P Gam c x) (hxO : IsOptimal P Gam x) (hlt_lam : Gam < P.lam)
    {dv : Fin 8 → ℝ} (hdv_eq : ∀ i : Fin 8, combEqLin P c i dv = 0)
    (hcoord_ok : ∀ i : Fin 8, 0 < stateToVec x i ∨ 0 ≤ dv i) (hobj_lt : objDual P dv < 0) :
    False := by
  obtain ⟨heq, hnn, hlt⟩ := mem_combPolytope_iff.mp
    (stateToVec_mem_combPolytope hP hc hx (hxO.totalCap_eq_of_lt_lam hP hlt_lam))
  let ec (i : Fin 8) := if dv i < 0 then stateToVec x i / (2 * (-dv i)) else 1
  let es (k : Fin 3) := if combSlackLin P c k dv < 0 then
    (combSlackLin P c k (stateToVec x) - combSlackRhs P c k) / (2 * (-combSlackLin P c k dv))
    else 1
  set eps := min (Finset.univ.inf' Finset.univ_nonempty ec)
    (Finset.univ.inf' Finset.univ_nonempty es)
  have heps : 0 < eps := lt_min
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by
      dsimp [ec]; split_ifs with h
      · exact div_pos ((hcoord_ok i).resolve_right (not_le_of_gt h)) (by linarith)
      · exact zero_lt_one)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ by
      dsimp [es]; split_ifs with h
      · exact div_pos (sub_pos.mpr (hlt k)) (by linarith)
      · exact one_pos)
  let v' := stateToVec x + eps • dv
  have hv' : v' ∈ combPolytope P Gam c := mem_combPolytope_iff.mpr ⟨fun i ↦ by
    simp only [v', map_add, map_smul, smul_eq_mul, heq i, hdv_eq i, mul_zero, add_zero],
    fun i ↦ by
      dsimp [v']; by_cases h : dv i < 0
      · have hle : eps ≤ stateToVec x i / (2 * (-dv i)) := (min_le_left _ _).trans
          ((Finset.inf'_le ec (Finset.mem_univ i)).trans (by simp [ec, h]))
        have := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 2 * (-dv i))
        rw [div_mul_cancel₀ _ (by linarith)] at this; linarith [hnn i]
      · exact add_nonneg (hnn i) (mul_nonneg heps.le (not_lt.mp h)),
    fun k ↦ by
      simp only [v', map_add, map_smul, smul_eq_mul]; by_cases h : combSlackLin P c k dv < 0
      · have hle : eps ≤ (combSlackLin P c k (stateToVec x) - combSlackRhs P c k) /
            (2 * (-combSlackLin P c k dv)) := (min_le_right _ _).trans
          ((Finset.inf'_le es (Finset.mem_univ k)).trans (by simp [es, h]))
        have := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 2 * (-combSlackLin P c k dv))
        rw [div_mul_cancel₀ _ (by linarith)] at this; linarith [hlt k]
      · linarith [hlt k, mul_nonneg heps.le (not_lt.mp h)]⟩
  obtain ⟨hyF, _⟩ := vecToState_isFeasibleIn hP hc hv'
  have hy_lt : objective P (vecToState P c v') < objective P x := by
    rw [← objDual_vecToState, ← objDual_stateToVec P x]; simp only [v', map_add, map_smul,
      smul_eq_mul]; linarith [mul_neg_of_pos_of_neg heps hobj_lt]
  exact (hxO.2 (vecToState P c v') hyF.1).not_gt hy_lt

private lemma c16_perturb_elim {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c16 x)
    (hxO : IsOptimal P Gam x) (hlt : Gam < P.lam) : x.muC = 0 ∧ x.muN = 0 := by
  rcases hx.2 with ⟨⟨ha1, ha2, ha3⟩, haC, haN⟩
  have hh1 := h1_pos_of_aE1_lt hP hx.1 ha1.2; have hh2 := h2_pos_of_aE2_zero hP hx.1 ha2
  have hh3 := h3_pos_of_aE3_zero hP hx.1 ha3; obtain ⟨_, _, hk20, _⟩ := kappaVec_ordering hP
  have elim_dir (a b : ℝ) (ha : a = 0 ∨ a = -1) (hb : b = 0 ∨ b = -1) (hab : a + b = -1)
      (hpos : (a = -1 → 0 < x.muC) ∧ (b = -1 → 0 < x.muN)) : False := by
    let rhs : Fin 4 → ℝ := ![-(1 + (-a * P.tauC - b * P.tauN) * P.d21), -a, -b, 0]
    let dh := (repoMatrixFree P)⁻¹ *ᵥ rhs
    have hMdh : repoMatrixFree P *ᵥ dh = rhs := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (repoMatrixFree_isUnit_det hP),
        Matrix.one_mulVec]
    let dv : Fin 8 → ℝ := ![1, 0, a, b, dh 0, dh 1, dh 2, dh 3]
    have hdv_eq : ∀ i : Fin 8, combEqLin P .c16 i dv = 0 := fun i ↦ by
      have hm (j : Fin 4) : (repoMatrixFree P *ᵥ ![dv 4, dv 5, dv 6, dv 7]) j = rhs j := by
        simpa [dv, show ![dh 0, dh 1, dh 2, dh 3] = dh by ext k; fin_cases k <;> rfl] using
          congrFun hMdh j
      fin_cases i <;> dsimp <;> first
        | (rw [combEqLin_0, hm 0]; simp [dv, rhs, Combination.isCFull_def, Combination.isNFull_def]
           ring)
        | (rw [combEqLin_1, hm 1]; simp [dv, rhs]) | (rw [combEqLin_2, hm 2]; simp [dv, rhs])
        | (rw [combEqLin_3, hm 3]; simp [dv, rhs]) | (rw [combEqLin_4]; simp [dv]; linarith)
        | (rw [combEqLin_5]; simp [dv, Combination.isHpedFull_def])
        | (rw [combEqLin_6]; simp [Combination.isCFull_def])
        | (rw [combEqLin_7]; simp [Combination.isNFull_def])
    have hdv_obj : objDual P dv < 0 := by
      rw [objDual_ker_eq_kappa hP hdv_eq]
      simp only [Combination.isCFull_def, Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte,
        dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have := tauN_pos hP
      have hq : P.tauC * a + P.tauN * b ≤ 0 := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith [hP.tauC_pos]
      have := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith : 0 ≤ kappaVec P 0) hP.d21_nonneg) hq
      linarith
    refine contradict_opt_perturb hP (by simp) hx hxO hlt hdv_eq (fun i ↦ ?_) hdv_obj
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0,
      stateToVec_1, stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6,
      stateToVec_7, dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exacts [Or.inr zero_le_one, Or.inr le_rfl, ha.elim (Or.inr ·.ge) (Or.inl <| hpos.1 ·),
      hb.elim (Or.inr ·.ge) (Or.inl <| hpos.2 ·), Or.inl hh1, Or.inl (hh2.1 haC.2),
      Or.inl (hh2.2 haN.2), Or.inl hh3]
  exact ⟨by_contra fun hC ↦ elim_dir (-1) 0 (.inr rfl) (.inl rfl) (by norm_num)
      ⟨fun _ ↦ lt_of_le_of_ne hx.1.mu_nonneg.2.2.1 (Ne.symm hC), fun h ↦ by norm_num at h⟩,
    by_contra fun hN ↦ elim_dir 0 (-1) (.inl rfl) (.inr rfl) (by norm_num)
      ⟨fun h ↦ by norm_num at h, fun _ ↦ lt_of_le_of_ne hx.1.mu_nonneg.2.2.2 (Ne.symm hN)⟩⟩

private lemma zMat14_one_add_b2_pos {P : HospitalParams} (hP : P.WellPosed)
    {pc_dir tau_dir : ℝ} (hpc0 : 0 < pc_dir) (hpc1 : pc_dir < 1) (htau : 0 ≤ tau_dir) :
    let N := zMatGen P pc_dir 0 0 P.b2 0 P.b2 0 0 0 0 0 0 0
    IsUnit N.det ∧ 0 < 1 + P.b2 * (N⁻¹ *ᵥ ![1 + tau_dir * P.d21, -1, 0, 0]) 2 := by
  intro N; have hpc1_nn : 0 ≤ 1 - pc_dir := sub_nonneg.mpr hpc1.le
  have hdet := (zMatGen_inv_nonneg hP (d0 := 0) (dC := 0) (dN := P.b2) hpc0.le hpc1.le le_rfl
    hP.b2_nonneg le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num) (by norm_num)
    (by linarith [hP.b2_nonneg])).1
  refine ⟨hdet, ?_⟩; set z := N⁻¹ *ᵥ ![1 + tau_dir * P.d21, -1, 0, 0]
  have hNz : N *ᵥ z = ![1 + tau_dir * P.d21, -1, 0, 0] := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hn0 := congrFun hNz 0; have hn1 := congrFun hNz 1
  have hn2 := congrFun hNz 2; have hn3 := congrFun hNz 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, N, zMatGen, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero] at hn0 hn1 hn2 hn3
  by_contra hw2; push Not at hw2
  have hz2 : z 2 < 0 := by_contra fun h ↦ by nlinarith [mul_nonneg hP.b2_nonneg (not_lt.mp h)]
  have hD2 : 0 < P.sig2 + P.d23 + P.d21 := by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  have h12 : (P.sig2 + P.d23 + P.d21) * ((1 - pc_dir) * z 1 - pc_dir * z 2) =
      -(1 - pc_dir) - pc_dir * (-P.b2 * z 2) := by
    linear_combination (1 - pc_dir) * hn1 - pc_dir * hn2
  have h12_neg : (1 - pc_dir) * z 1 - pc_dir * z 2 < 0 := neg_of_mul_neg_right
    (by rw [h12]; linarith [mul_nonpos_of_nonneg_of_nonpos hpc0.le hw2]) hD2.le
  have hz1 : z 1 < 0 := neg_of_mul_neg_right (by nlinarith [mul_neg_of_pos_of_neg hpc0 hz2]) hpc1_nn
  have hz3 : z 3 ≤ 0 := by
    have : 0 < P.d32 + P.d34 + P.sig3 := by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]
    have : (P.d32 + P.d34 + P.sig3) * z 3 = P.d23 * (z 1 + z 2) := by linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hP.d23_nonneg (by linarith : z 1 + z 2 ≤ 0)]
  have hz0 : 0 < z 0 := by
    have hsum : (P.sig1 + P.d10) * z 0 + P.sig2 * (z 1 + z 2) + (P.d34 + P.sig3) * z 3 =
        tau_dir * P.d21 := by linear_combination hn0 + hn1 + hn2 + hn3
    by_contra hz0_le; push Not at hz0_le
    have := mul_nonpos_of_nonneg_of_nonpos
      (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10) hz0_le
    have := mul_neg_of_pos_of_neg hP.sig2_pos (by linarith : z 1 + z 2 < 0)
    have := mul_nonpos_of_nonneg_of_nonpos
      (by linarith [hP.d34_nonneg, hP.sig3_pos] : 0 ≤ P.d34 + P.sig3) hz3
    nlinarith [mul_nonneg htau hP.d21_nonneg]
  have hkill : (P.d32 + P.d34 + P.sig3) * (-(1 + P.b2 * z 2)) =
      -P.d12 * (P.d32 + P.d34 + P.sig3) * z 0 +
      ((P.sig2 + P.d21) * (P.d32 + P.d34 + P.sig3) + P.d23 * (P.d34 + P.sig3)) * (z 1 + z 2) := by
    linear_combination -((P.d32 + P.d34 + P.sig3) * (hn1 + hn2) + P.d32 * hn3)
  have hcpos : 0 < (P.sig2 + P.d21) * (P.d32 + P.d34 + P.sig3) + P.d23 * (P.d34 + P.sig3) :=
    add_pos_of_pos_of_nonneg (mul_pos (by linarith [hP.sig2_pos, hP.d21_nonneg])
      (by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]))
      (mul_nonneg hP.d23_nonneg (by linarith [hP.d34_nonneg, hP.sig3_pos]))
  have := mul_nonneg hP.d12_nonneg
    (by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos] : 0 ≤ P.d32 + P.d34 + P.sig3)
  have := mul_nonneg (by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos] :
    0 ≤ P.d32 + P.d34 + P.sig3) (by linarith : 0 ≤ -(1 + P.b2 * z 2))
  nlinarith [mul_neg_of_pos_of_neg hcpos (by linarith : z 1 + z 2 < 0)]

private lemma c14_c15_elim_core {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {c : Combination}
    (hc : c = .c14 ∨ c = .c15) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam c x)
    (hxO : IsOptimal P Gam x) (hlt : Gam < P.lam) :
    (c = .c14 → x.muC = 0) ∧ (c = .c15 → x.muN = 0) := by
  have hcLin : c.IsLinComb := by rcases hc with rfl | rfl <;> simp
  have ha1 : x.aE1 < 1 := by rcases hc with rfl | rfl <;> exact hx.2.1.1.2
  have ha2 : x.aE2 = 0 := by rcases hc with rfl | rfl <;> exact hx.2.1.2.1
  have ha3 : x.aE3 = 0 := by rcases hc with rfl | rfl <;> exact hx.2.1.2.2
  have hh1 := h1_pos_of_aE1_lt hP hx.1 ha1; have hh2 := h2_pos_of_aE2_zero hP hx.1 ha2
  have hh3 := h3_pos_of_aE3_zero hP hx.1 ha3; obtain ⟨_, _, hk20, _⟩ := kappaVec_ordering hP
  have hd_pos_or : ¬ (P.d12 = 0 ∧ P.d32 = 0) → 0 < P.d12 ∨ 0 < P.d32 := fun hd ↦ by
    by_contra h; push Not at h
    exact hd ⟨le_antisymm h.1 hP.d12_nonneg, le_antisymm h.2 hP.d32_nonneg⟩
  have elim145 (isC : Bool) (hc_eq : c = if isC then .c14 else .c15)
      (pc_dir tau_dir : ℝ) (hpc0 : 0 < pc_dir) (hpc1 : pc_dir < 1) (htau : 0 ≤ tau_dir)
      (hpc_eq : pc_dir = if isC then P.pc else 1 - P.pc)
      (htau_eq : tau_dir = if isC then P.tauC else P.tauN)
      (hmu_c : isC = true → 0 < x.muC) (hmu_n : isC = false → 0 < x.muN) : False := by
    obtain ⟨hdet, hw2⟩ := zMat14_one_add_b2_pos hP hpc0 hpc1 htau
    set z := (zMatGen P pc_dir 0 0 P.b2 0 P.b2 0 0 0 0 0 0 0)⁻¹ *ᵥ
      ![1 + tau_dir * P.d21, -1, 0, 0]
    have hNz : zMatGen P pc_dir 0 0 P.b2 0 P.b2 0 0 0 0 0 0 0 *ᵥ z =
        ![1 + tau_dir * P.d21, -1, 0, 0] := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hn0 := congrFun hNz 0; have hn1 := congrFun hNz 1
    have hn2 := congrFun hNz 2; have hn3 := congrFun hNz 3
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, zMatGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero] at hn0 hn1 hn2 hn3
    let dv : Fin 8 → ℝ := ![1 + P.b2 * z 2, 0, if isC then -1 else -(P.b2 * z 2),
      if isC then -(P.b2 * z 2) else -1, -z 0, if isC then -z 1 else -z 2,
      if isC then -z 2 else -z 1, -z 3]
    have hdv_eq : ∀ i : Fin 8, combEqLin P c i dv = 0 := fun i ↦ by
      subst hc_eq; cases isC <;> simp only [↓reduceIte, Bool.false_eq_true] at hpc_eq htau_eq ⊢ <;>
        rw [hpc_eq] at hn1 hn2 <;> rw [htau_eq] at hn0 <;>
        (fin_cases i <;> dsimp [dv] <;> first
          | (rw [combEqLin_0, repoMulVec_vec_0]
             simp [Combination.isCFull_def, Combination.isNFull_def]; linarith)
          | (rw [combEqLin_1, repoMulVec_vec_1]; simp; linarith)
          | (rw [combEqLin_2, repoMulVec_vec_2]; simp; linarith)
          | (rw [combEqLin_3, repoMulVec_vec_3]; simp; linarith) | (rw [combEqLin_4]; dsimp; ring)
          | (rw [combEqLin_5]; simp [Combination.isHpedFull_def])
          | (rw [combEqLin_6]; simp [Combination.isCFull_def])
          | (rw [combEqLin_7]; simp [Combination.isNFull_def]))
    have hdv_obj : objDual P dv < 0 := by
      rw [objDual_ker_eq_kappa hP hdv_eq]
      have ht_pos := mul_pos (sub_pos.mpr hk20) hw2
      have hkp : 0 ≤ kappaVec P 0 * P.d21 * tau_dir :=
        mul_nonneg (mul_nonneg (by linarith) hP.d21_nonneg) htau
      subst hc_eq; cases isC <;>
        (simp only [↓reduceIte, Bool.false_eq_true, Combination.isCFull_def,
          Combination.isNFull_def, dv, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at htau_eq ⊢; rw [← htau_eq]; linarith)
    have hz2_zero (hd : P.d12 = 0 ∧ P.d32 = 0) : z 2 = 0 := by
      rw [hd.1, hd.2] at hn2
      exact (mul_eq_zero.mp (by linarith : (P.sig2 + P.d23 + P.d21 + P.b2) * z 2 = 0)).resolve_left
        (by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg, hP.b2_nonneg])
    have hxmuC (h : c = .c15) : 0 < x.muC := by
      rw [h] at hx; have hfl := hx.1.flowC; rw [flowCEq_def, hx.2.2.1, ha2] at hfl
      linarith [mul_pos hP.lam2_pos hP.pc_pos, mul_nonneg hP.b2_nonneg hx.1.h_nonneg.2.1]
    have hxmuN (h : c = .c14) : 0 < x.muN := by
      rw [h] at hx; have hfl := hx.1.flowN; rw [flowNEq_def, hx.2.2.2, ha2] at hfl
      linarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one),
        mul_nonneg hP.b2_nonneg hx.1.h_nonneg.2.2.1]
    refine contradict_opt_perturb hP hcLin hx hxO hlt hdv_eq (fun i ↦ ?_) hdv_obj
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, stateToVec_0,
      stateToVec_1, stateToVec_2, stateToVec_3, stateToVec_4, stateToVec_5, stateToVec_6,
      stateToVec_7, dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact Or.inr (by linarith)
    · exact Or.inr le_rfl
    · cases isC
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc_eq; exact Or.inl (hxmuC hc_eq)
      · exact Or.inl (hmu_c rfl)
    · cases isC
      · exact Or.inl (hmu_n rfl)
      · simp only [↓reduceIte] at hc_eq; exact Or.inl (hxmuN hc_eq)
    · exact Or.inl hh1
    · cases isC
      · by_cases hd : P.d12 = 0 ∧ P.d32 = 0
        · exact Or.inr (by simp [hz2_zero hd])
        · exact Or.inl (h2_pos_of_h1_h3_pos hP hx.1 ha2 hh1 hh3 (hd_pos_or hd)).1
      · simp only [↓reduceIte] at hc_eq ⊢
        exact Or.inl (hh2.1 (by rw [hc_eq] at hx; exact hx.2.2.1.2))
    · cases isC
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc_eq ⊢
        exact Or.inl (hh2.2 (by rw [hc_eq] at hx; exact hx.2.2.2.2))
      · by_cases hd : P.d12 = 0 ∧ P.d32 = 0
        · exact Or.inr (by simp [hz2_zero hd])
        · exact Or.inl (h2_pos_of_h1_h3_pos hP hx.1 ha2 hh1 hh3 (hd_pos_or hd)).2
    · exact Or.inl hh3
  exact ⟨fun hc14 ↦ by_contra fun hC ↦ elim145 true (by simp [hc14]) P.pc P.tauC
      hP.pc_pos hP.pc_lt_one hP.tauC_pos.le rfl rfl
      (fun _ ↦ lt_of_le_of_ne hx.1.mu_nonneg.2.2.1 (Ne.symm hC)) (fun h ↦ by simp at h),
    fun hc15 ↦ by_contra fun hN ↦ elim145 false (by simp [hc15]) (1 - P.pc) P.tauN
      (sub_pos.mpr hP.pc_lt_one) (by linarith [hP.pc_pos]) (tauN_pos hP).le rfl rfl
      (fun h ↦ by simp at h) (fun _ ↦ lt_of_le_of_ne hx.1.mu_nonneg.2.2.2 (Ne.symm hN))⟩

private lemma eq_basisState_of_comb {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {b : LinBasis} {c : Combination} (hc : b.comb = c) {x : FluidState}
    (hx : Combination.IsFeasibleIn P Gam c x) (hcap : x.totalCap = Gam)
    (h6 : ∀ k : Fin 4, b.row6Coord = some k → stateToVec x (k.castAdd 4) = 0)
    (h7 : ∀ k : Fin 4, b.row7Coord = some k → stateToVec x (k.castAdd 4) = 0) :
    x = basisState P Gam b := by
  subst hc; have hlin := b.comb_isLinComb
  have hv := combPolytope_subset_closed P Gam b.comb (stateToVec_mem_combPolytope hP hlin hx hcap)
  rw [← vecToState_stateToVec hP hlin hx, basisVec_unique hP (mem_combClosedPolytope_iff.mp hv).1
    h6 h7, basisState_def]

/-- Every optimal state in `.c16` with `Gam < P.lam` equals `basisState P Gam .b16a`. -/
theorem isOptimal_c16_eq_b16a {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c16 x)
    (hxO : IsOptimal P Gam x) : x = basisState P Gam .b16a :=
  have ⟨hC, hN⟩ := c16_perturb_elim hP hx hxO hlt
  eq_basisState_of_comb hP (by rw [LinBasis.comb_def]) hx (hxO.totalCap_eq_of_lt_lam hP hlt)
    (fun _ hk ↦ by
      simp only [LinBasis.row6Coord_def] at hk; rcases Option.some.inj hk with rfl; simpa using hC)
    (fun _ hk ↦ by
      simp only [LinBasis.row7Coord_def] at hk; rcases Option.some.inj hk with rfl; simpa using hN)

/-- Every optimal state in `.c14` with `Gam < P.lam` equals `basisState P Gam .b14a`. -/
theorem isOptimal_c14_eq_b14a {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c14 x)
    (hxO : IsOptimal P Gam x) : x = basisState P Gam .b14a :=
  eq_basisState_of_comb hP (by rw [LinBasis.comb_def]) hx (hxO.totalCap_eq_of_lt_lam hP hlt)
    (fun _ hk ↦ by
      simp only [LinBasis.row6Coord_def] at hk; rcases Option.some.inj hk with rfl
      simpa using (c14_c15_elim_core hP (.inl rfl) hx hxO hlt).1 rfl)
    (fun _ hk ↦ by simp only [LinBasis.row7Coord_def] at hk; cases hk)

/-- Every optimal state in `.c15` with `Gam < P.lam` equals `basisState P Gam .b15a`. -/
theorem isOptimal_c15_eq_b15a {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c15 x)
    (hxO : IsOptimal P Gam x) : x = basisState P Gam .b15a :=
  eq_basisState_of_comb hP (by rw [LinBasis.comb_def]) hx (hxO.totalCap_eq_of_lt_lam hP hlt)
    (fun _ hk ↦ by simp only [LinBasis.row6Coord_def] at hk; cases hk)
    (fun _ hk ↦ by
      simp only [LinBasis.row7Coord_def] at hk; rcases Option.some.inj hk with rfl
      simpa using (c14_c15_elim_core hP (.inr rfl) hx hxO hlt).2 rfl)

/-- Every optimal state in `.c13` with `Gam < P.lam` equals `basisState P Gam .b13`. -/
theorem isOptimal_c13_eq_b13 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c13 x)
    (hxO : IsOptimal P Gam x) : x = basisState P Gam .b13 :=
  eq_basisState_of_comb hP (by rw [LinBasis.comb_def]) hx (hxO.totalCap_eq_of_lt_lam hP hlt)
    (fun _ hk ↦ by simp only [LinBasis.row6Coord_def] at hk; cases hk)
    (fun _ hk ↦ by simp only [LinBasis.row7Coord_def] at hk; cases hk)

/-- Every optimal state in `.c9` with `Gam < P.lam` equals `basisState P Gam .b9`. -/
theorem isOptimal_c9_eq_b9 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hlt : Gam < P.lam) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam .c9 x)
    (hxO : IsOptimal P Gam x) : x = basisState P Gam .b9 :=
  eq_basisState_of_comb hP (by rw [LinBasis.comb_def]) hx (hxO.totalCap_eq_of_lt_lam hP hlt)
    (fun _ hk ↦ by simp only [LinBasis.row6Coord_def] at hk; cases hk)
    (fun _ hk ↦ by simp only [LinBasis.row7Coord_def] at hk; cases hk)

private lemma eta9_aux {P : HospitalParams} (hP : P.WellPosed) :
    ∃ eta : Fin 4 → ℝ, 0 < eta 0 ∧ 0 < eta 1 ∧ eta 1 = eta 2 ∧ 0 < eta 3 ∧
      (P.sig1 + P.d12 + P.d10 + P.b1) * eta 0 - P.d12 * eta 2 +
        (P.sig1 + P.d10) * eta 3 = P.d10 + P.s1 * P.sig1 ∧
      -P.d21 * eta 0 + (P.sig2 + P.d23 + P.d21 + P.b2) * eta 1 +
        P.sig2 * eta 3 = P.s2 * P.sig2 ∧
      -P.d32 * eta 2 + (P.d34 + P.sig3) * eta 3 = P.s3 * P.sig3 := by
  let R := P.d34 + P.sig3
  have hR : 0 < R := by dsimp [R]; linarith [hP.d34_nonneg, hP.sig3_pos]
  let A22 := P.sig2 + P.d23 + P.d21 + P.b2 + P.sig2 * P.d32 / R
  have hA22_lt : P.d21 < A22 := by
    have := div_nonneg (mul_nonneg hP.sig2_pos.le hP.d32_nonneg) hR.le
    dsimp [A22]; linarith [hP.sig2_pos, hP.d23_nonneg, hP.b2_nonneg]
  have hA22 : 0 < A22 := lt_of_le_of_lt hP.d21_nonneg hA22_lt
  let r3 := P.s3 * P.sig3 / R
  have hr3_le : r3 ≤ P.s3 := by
    rw [div_le_iff₀ hR]; nlinarith [mul_nonneg hP.s3_pos.le hP.d34_nonneg]
  let c2 := P.sig2 * (P.s2 - r3)
  have hc2 : 0 < c2 := mul_pos hP.sig2_pos (by linarith [hP.s3_lt_s2])
  let c0 := P.d10 + P.s1 * P.sig1 - (P.sig1 + P.d10) * r3
  let D0 := (P.sig1 + P.d10 + P.b1) + (P.sig1 + P.d10) * P.d32 * P.d21 / (R * A22) +
    P.d12 * (1 - P.d21 / A22)
  have hD0 : 0 < D0 := by
    have := div_nonneg (mul_nonneg (mul_nonneg
      (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10) hP.d32_nonneg)
      hP.d21_nonneg) (mul_pos hR hA22).le
    have := mul_nonneg hP.d12_nonneg (sub_pos.mpr ((div_lt_one hA22).mpr hA22_lt)).le
    dsimp [D0]; linarith [hP.sig1_pos, hP.d10_nonneg, hP.b1_nonneg]
  let N0 := c0 - (P.sig1 + P.d10) * P.d32 * c2 / (R * A22) + P.d12 * c2 / A22
  have hN0 : 0 < N0 := by
    have hsig2_d32 : P.sig2 * P.d32 / R ≤ A22 := by
      dsimp [A22]; linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg, hP.b2_nonneg]
    have hc2_bd : P.d32 * c2 / (R * A22) ≤ P.s2 - r3 := by
      rw [div_le_iff₀ (mul_pos hR hA22)]
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀' hR).mp hsig2_d32)
        (by linarith [hP.s3_lt_s2] : 0 ≤ P.s2 - r3)
      dsimp [c2] at *; linarith
    have := mul_nonneg hP.d10_nonneg (sub_pos.mpr (hP.s2_lt_s1.trans hP.s1_lt_one)).le
    have := mul_pos hP.sig1_pos (sub_pos.mpr hP.s2_lt_s1)
    have := mul_le_mul_of_nonneg_left hc2_bd
      (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10)
    have := div_nonneg (mul_nonneg hP.d12_nonneg hc2.le) hA22.le
    dsimp [N0, c0]; rw [show (P.sig1 + P.d10) * P.d32 * c2 / (R * A22) =
      (P.sig1 + P.d10) * (P.d32 * c2 / (R * A22)) by ring]; linarith
  let e0 := N0 / D0; let e2 := (P.d21 * e0 + c2) / A22; let e3 := (P.s3 * P.sig3 + P.d32 * e2) / R
  have he0 : 0 < e0 := div_pos hN0 hD0
  have he2 : 0 < e2 := div_pos (by linarith [mul_nonneg hP.d21_nonneg he0.le]) hA22
  have he3 : 0 < e3 := div_pos (add_pos_of_pos_of_nonneg (mul_pos hP.s3_pos hP.sig3_pos)
    (mul_nonneg hP.d32_nonneg he2.le)) hR
  refine ⟨![e0, e2, e2, e3], he0, he2, rfl, he3, ?_, ?_, ?_⟩
  · have hD0_eq : D0 * e0 = N0 := mul_div_cancel₀ _ hD0.ne'
    have he2' : e2 = P.d21 / A22 * e0 + c2 / A22 := by dsimp [e2]; field_simp [hA22.ne']
    have he3' : e3 = r3 + P.d32 / R * e2 := by dsimp [e3, r3]; field_simp [hR.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val]; rw [he3', he2']
    dsimp [D0, N0, c0] at hD0_eq ⊢; field_simp [hR.ne', hA22.ne'] at hD0_eq ⊢
    linear_combination hD0_eq
  · have hA22_eq : A22 * e2 = P.d21 * e0 + c2 := mul_div_cancel₀ _ hA22.ne'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp [e3, A22, c2, r3] at hA22_eq ⊢; field_simp [hR.ne'] at hA22_eq ⊢; linarith
  · have hR_eq : R * e3 = P.s3 * P.sig3 + P.d32 * e2 := mul_div_cancel₀ _ hR.ne'
    dsimp [R] at hR_eq; simp only [Matrix.cons_val]; linarith

/-- Exact dual-multiplier objective identity for Combination `9` dominance: whenever `.c9` is
feasible with `y.totalCap = Gam < P.lam`, `.c9` strictly dominates every combination `c ≠ .c9`. -/
theorem c9_permanent_dominance_of_isFeasible {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x y : FluidState} (hx : IsFeasible P Gam x) (hy : Combination.IsFeasibleIn P Gam .c9 y)
    (hycap : y.totalCap = Gam) :
    objective P y ≤ objective P x ∧
      (∀ c : Combination, c ≠ .c9 → Combination.InComb c x → Gam < P.lam →
        objective P y < objective P x) := by
  obtain ⟨eta, he0, he1, he12, he3, hrow0, hrow1, hrow3⟩ := eta9_aux hP
  have hrow1' : -P.d21 * eta 0 + (P.sig2 + P.d23 + P.d21 + P.b2) * eta 2 +
      P.sig2 * eta 3 = P.s2 * P.sig2 := he12 ▸ hrow1
  have obj_eta (z : FluidState) (hz : IsFeasible P Gam z) :
      objective P z =
        eta 0 * ((P.lam1 + z.h1 * P.b1 + (z.qC + z.qN) * P.d21) * (1 - z.aE1)) +
        eta 2 * ((P.pc * P.lam2 + z.h2C * P.b2) * (1 - z.aE2) * (1 - z.aC)) +
        eta 2 * (((1 - P.pc) * P.lam2 + z.h2N * P.b2) * (1 - z.aE2) * (1 - z.aN)) +
        eta 3 * (P.lam + (z.qC + z.qN) * P.d21 - z.totalCap) := by
    have h1 := hz.flowH1; rw [flowH1Eq_def] at h1
    have h2C := hz.flowH2C; rw [flowH2CEq_def] at h2C
    have h2N := hz.flowH2N; rw [flowH2NEq_def] at h2N
    rw [objective_def]
    linear_combination -eta 0 * h1 - eta 2 * (h2C + h2N) + eta 3 * weighted_repo_conservation hz -
      z.h1 * hrow0 - (z.h2C + z.h2N) * hrow1' - z.h3 * hrow3
  have hy_obj : objective P y = eta 3 * (P.lam - Gam) := by
    rw [obj_eta y hy.1, hy.2.1.1, hy.2.2.1, hy.2.2.2, hy.1.qC_full hy.2.2.1,
      hy.1.qN_full hy.2.2.2, hycap]; ring
  have hx_obj := obj_eta x hx; have he2 : 0 < eta 2 := he12 ▸ he1
  have := hP.lam1_pos; have := hP.lam2_pos; have := hP.pc_pos; have := sub_pos.mpr hP.pc_lt_one
  have := hP.b1_nonneg; have := hP.b2_nonneg; have := hP.d21_nonneg
  have := hx.h_nonneg.1; have := hx.h_nonneg.2.1; have := hx.h_nonneg.2.2.1
  have := hx.q_nonneg.2.2.1; have := hx.q_nonneg.2.2.2
  have := sub_nonneg.mpr hx.aE1_mem.2; have := sub_nonneg.mpr hx.aE2_mem.2
  have := sub_nonneg.mpr hx.aC_mem.2; have := sub_nonneg.mpr hx.aN_mem.2
  have hge0 : 0 ≤ eta 0 * ((P.lam1 + x.h1 * P.b1 + (x.qC + x.qN) * P.d21) * (1 - x.aE1)) := by
    positivity
  have hge1 : 0 ≤ eta 2 * ((P.pc * P.lam2 + x.h2C * P.b2) * (1 - x.aE2) * (1 - x.aC)) := by
    positivity
  have hge2 : 0 ≤ eta 2 * (((1 - P.pc) * P.lam2 + x.h2N * P.b2) * (1 - x.aE2) * (1 - x.aN)) := by
    positivity
  have hqnn := mul_nonneg (add_nonneg hx.q_nonneg.2.2.1 hx.q_nonneg.2.2.2) hP.d21_nonneg
  have hge3 := mul_le_mul_of_nonneg_left
    (by linarith [hx.cap_le] : P.lam - Gam ≤ P.lam + (x.qC + x.qN) * P.d21 - x.totalCap) he3.le
  refine ⟨by linarith, fun c hcne hcin hlt ↦ ?_⟩
  have hnot15 : ¬ (c = .c1 ∨ c = .c2 ∨ c = .c3 ∨ c = .c4 ∨ c = .c5) := fun h15 ↦
    not_isFeasibleIn_one_to_five_of_lt_lam hP hlt h15 x ⟨hx, hcin⟩
  have ha2_lt : x.aE2 < 1 := lt_of_le_of_ne hx.aE2_mem.2 fun ha2 ↦ by
    apply hnot15; rw [Combination.inComb_def] at hcin; cases c <;> simp at hcin ⊢ <;> linarith
  have hstrict :
      0 < eta 0 * ((P.lam1 + x.h1 * P.b1 + (x.qC + x.qN) * P.d21) * (1 - x.aE1)) ∨
      0 < eta 2 * ((P.pc * P.lam2 + x.h2C * P.b2) * (1 - x.aE2) * (1 - x.aC)) ∨
      0 < eta 2 * (((1 - P.pc) * P.lam2 + x.h2N * P.b2) * (1 - x.aE2) * (1 - x.aN)) := by
    by_cases ha1 : x.aE1 = 1
    · by_cases haC : x.aC = 1
      · have haN : x.aN < 1 := lt_of_le_of_ne hx.aN_mem.2 fun haN1 ↦ by
          have ha3 : x.aE3 < 1 := by_contra fun ha3' ↦ by
            have ha31 : x.aE3 = 1 := le_antisymm hx.aE3_mem.2 (not_lt.mp ha3')
            rw [Combination.inComb_def] at hcin
            exact hnot15 (by cases c <;> simp at hcin ⊢ <;> linarith)
          exact hcne (Combination.mutuallyExclusive hcin ⟨⟨ha1, hx.lped_prio_aE ha3,
            hx.aE3_mem.1, ha3⟩, haC, haN1⟩)
        exact Or.inr (Or.inr (by have := sub_pos.mpr ha2_lt; have := sub_pos.mpr haN; positivity))
      · exact Or.inr (Or.inl (by
          have := sub_pos.mpr ha2_lt; have := sub_pos.mpr (lt_of_le_of_ne hx.aC_mem.2 haC)
          positivity))
    · exact Or.inl (by have := sub_pos.mpr (lt_of_le_of_ne hx.aE1_mem.2 ha1); positivity)
  rcases hstrict with h | h | h <;> linarith

/-! ### 3. Clinic-Flow Identity and `P(covid) > 1/2` Basis Dominances -/

private lemma clinic_mu_eq_vec {P : HospitalParams} {v2 v3 v4 v5 v6 v7 l2 : ℝ}
    (h1 : (P.sig2 + P.d23 + P.d21) * v5 - P.d12 * P.pc * v4 - P.d32 * P.pc * v7 =
      l2 * P.pc - v2)
    (h2 : (P.sig2 + P.d23 + P.d21) * v6 - P.d12 * (1 - P.pc) * v4 -
        P.d32 * (1 - P.pc) * v7 = l2 * (1 - P.pc) - v3) :
    ((v2 = l2 * P.pc + P.b2 * v5) →
      (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * v2 =
        P.pc * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (v5 + v6)) + P.pc * P.b2 * v3) ∧
    ((v3 = l2 * (1 - P.pc) + P.b2 * v6) →
      (P.sig2 + P.d23 + P.d21 + P.pc * P.b2) * v3 =
        (1 - P.pc) * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (v5 + v6)) +
          (1 - P.pc) * P.b2 * v2) := by
  have hdiff : (P.sig2 + P.d23 + P.d21) * ((1 - P.pc) * v5 - P.pc * v6) =
      -(1 - P.pc) * v2 + P.pc * v3 := by linear_combination (1 - P.pc) * h1 - P.pc * h2
  refine ⟨fun hv2 ↦ ?_, fun hv3 ↦ ?_⟩
  · linear_combination (P.sig2 + P.d23 + P.d21) * hv2 + P.b2 * hdiff
  · linear_combination (P.sig2 + P.d23 + P.d21) * hv3 - P.b2 * hdiff

/-- Exact clinic-flow identity (`flowH2_clinic_mu_eq`) when `aE2 = 0`. -/
theorem flowH2_clinic_mu_eq {P : HospitalParams} (_ : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) (ha2 : x.aE2 = 0) :
    ((x.aC = 1 ∧ x.muN = 0) →
      (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * x.muC =
        P.pc * (P.sig2 + P.d23 + P.d21) * (P.lam2 + P.b2 * (x.h2C + x.h2N))) ∧
    ((x.aN = 1 ∧ x.muC = 0) →
      (P.sig2 + P.d23 + P.d21 + P.pc * P.b2) * x.muN =
        (1 - P.pc) * (P.sig2 + P.d23 + P.d21) * (P.lam2 + P.b2 * (x.h2C + x.h2N))) := by
  have hC := hx.flowC; rw [flowCEq_def, ha2] at hC
  have hN := hx.flowN; rw [flowNEq_def, ha2] at hN
  have h2C := hx.flowH2C; rw [flowH2CEq_def, ha2] at h2C
  have h2N := hx.flowH2N; rw [flowH2NEq_def, ha2] at h2N
  have hcl := clinic_mu_eq_vec (P := P) (v2 := x.muC) (v3 := x.muN) (v4 := x.h1)
    (v5 := x.h2C) (v6 := x.h2N) (v7 := x.h3) (l2 := P.lam2)
    (by linarith [show x.muC = x.aC * (P.lam2 * P.pc + P.b2 * x.h2C) by linarith])
    (by linarith [show x.muN = x.aN * (P.lam2 * (1 - P.pc) + P.b2 * x.h2N) by linarith])
  exact ⟨fun ⟨haC, hmuN⟩ ↦ by simpa [hmuN] using hcl.1 (by rw [haC] at hC; linarith),
    fun ⟨haN, hmuC⟩ ↦ by simpa [hmuC] using hcl.2 (by rw [haN] at hN; linarith)⟩

private lemma clinic_compare_of_half_lt_pc {P : HospitalParams} (hP : P.WellPosed)
    (hpc : 1 / 2 < P.pc) {mC mN SC SN lam_opt : ℝ} (hlam : 0 ≤ lam_opt)
    (hS_nonneg : 0 ≤ SC ∨ 0 ≤ SN)
    (hmC : (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * mC =
      P.pc * (P.sig2 + P.d23 + P.d21) * (lam_opt + P.b2 * SC))
    (hmN : (P.sig2 + P.d23 + P.d21 + P.pc * P.b2) * mN =
      (1 - P.pc) * (P.sig2 + P.d23 + P.d21) * (lam_opt + P.b2 * SN))
    (hmono : mC ≤ mN → SN ≤ SC) :
    mN ≤ mC ∧ (0 < lam_opt ∨ 0 < P.b2 * SC → mN < mC) := by
  have hD2 : 0 < P.sig2 + P.d23 + P.d21 := by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  have hpc0 : 0 < 1 - P.pc := sub_pos.mpr hP.pc_lt_one
  have hdenC : 0 < P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2 := by
    linarith [mul_nonneg hpc0.le hP.b2_nonneg]
  have hdenN : 0 < P.sig2 + P.d23 + P.d21 + P.pc * P.b2 := by
    linarith [mul_nonneg hP.pc_pos.le hP.b2_nonneg]
  have hden_le : P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2 ≤
      P.sig2 + P.d23 + P.d21 + P.pc * P.b2 := by nlinarith [hP.b2_nonneg]
  have aux (hgt : 0 < lam_opt + P.b2 * SC) (hle : mC ≤ mN) : False := by
    have hS := hmono hle
    have hnum : (1 - P.pc) * (P.sig2 + P.d23 + P.d21) * (lam_opt + P.b2 * SN) <
        P.pc * (P.sig2 + P.d23 + P.d21) * (lam_opt + P.b2 * SC) :=
      (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hS hP.b2_nonneg])
        (mul_nonneg hpc0.le hD2.le)).trans_lt
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hD2) hgt)
    have hmC_pos : 0 < mC := pos_of_mul_pos_right
      (hmC ▸ mul_pos (mul_pos hP.pc_pos hD2) hgt) hdenC.le
    have := mul_le_mul hden_le hle hmC_pos.le hdenN.le; linarith
  have hmN_le : mN ≤ mC := by
    by_contra hlt; push Not at hlt; have hS := hmono hlt.le
    have hSC_nn : 0 ≤ lam_opt + P.b2 * SC := by
      rcases hS_nonneg with hC | hN
      · linarith [mul_nonneg hP.b2_nonneg hC]
      · linarith [mul_nonneg hP.b2_nonneg (hN.trans hS)]
    rcases eq_or_lt_of_le hSC_nn with h0 | hpos
    · have hSN_le : lam_opt + P.b2 * SN ≤ 0 := by
        linarith [mul_le_mul_of_nonneg_left hS hP.b2_nonneg]
      have hmC0 : mC = 0 := (mul_eq_zero.mp (by rw [hmC, ← h0, mul_zero])).resolve_left hdenC.ne'
      have hmN0 : mN ≤ 0 := nonpos_of_mul_nonpos_right
        (by rw [hmN]; exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hpc0.le hD2.le) hSN_le)
        hdenN
      linarith
    · exact aux hpos hlt.le
  refine ⟨hmN_le, fun hpos ↦ by_contra fun hle ↦ ?_⟩
  push Not at hle
  have hSC_pos : 0 < lam_opt + P.b2 * SC := by
    rcases hpos with hl | hb
    · have hS := hmono hle
      rcases hS_nonneg with hC | hN
      · linarith [mul_nonneg hP.b2_nonneg hC]
      · linarith [mul_nonneg hP.b2_nonneg (hN.trans hS)]
    · linarith
  exact aux hSC_pos hle

private lemma row6_isCFull {b : LinBasis} {k : Fin 4} (hk : b.row6Coord = some k) :
    b.comb.isCFull = false := by
  cases b <;> simp [LinBasis.row6Coord_def, LinBasis.comb_def, Combination.isCFull_def] at hk ⊢

private lemma isCFull_row6 {b : LinBasis} (hC : b.comb.isCFull = true) : b.row6Coord = none := by
  cases b <;> simp [LinBasis.comb_def, Combination.isCFull_def, LinBasis.row6Coord_def] at hC ⊢

private lemma row7_isNFull {b : LinBasis} {k : Fin 4} (hk : b.row7Coord = some k) :
    b.comb.isNFull = false := by
  cases b <;> simp [LinBasis.row7Coord_def, LinBasis.comb_def, Combination.isNFull_def] at hk ⊢

private lemma isNFull_row7 {b : LinBasis} (hN : b.comb.isNFull = true) : b.row7Coord = none := by
  cases b <;> simp [LinBasis.comb_def, Combination.isNFull_def, LinBasis.row7Coord_def] at hN ⊢

private lemma basisVecLinear_eqs {P : HospitalParams} (hP : P.WellPosed)
    (b : LinBasis) (l0 l1 l2 l3 Gam : ℝ) :
    let v := basisVecLinear P b ![l0, l1, l2, l3, Gam]
    (v 0 + (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 +
      (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 0 = l0) ∧
    (v 2 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 1 = l1) ∧
    (v 3 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 2 = l2) ∧
    (v 1 + (repoMatrixFree P *ᵥ ![v 4, v 5, v 6, v 7]) 3 = l3) ∧
    (v 0 + v 1 + v 2 + v 3 = Gam) ∧
    ((if b.comb.isHpedFull then v 0 + (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
        (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 - P.b1 * v 4 else v 1) =
      if b.comb.isHpedFull then l0 else 0) ∧
    (∀ k : Fin 4, b.row6Coord = some k → v (k.castAdd 4) = 0) ∧
    (b.comb.isCFull = true → v 2 - P.b2 * v 5 = l1) ∧
    (∀ k : Fin 4, b.row7Coord = some k → v (k.castAdd 4) = 0) ∧
    (b.comb.isNFull = true → v 3 - P.b2 * v 6 = l2) := by
  intro v; have h := basisSysMap_basisVecLinear hP b ![l0, l1, l2, l3, Gam]
  have hrow (i : Fin 8) := congrFun h i
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
  have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6; have h7 := hrow 7
  simp only [basisSysMap_apply, basisRhsMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4,
    combEqLin_5] at h0 h1 h2 h3 h4 h5 h6 h7
  exact ⟨h0, h1, h2, h3, h4, h5, fun k hk ↦ by simpa [hk, row6_isCFull hk] using h6,
    fun hC ↦ by simpa [isCFull_row6 hC, combEqLin_6, hC] using h6,
    fun k hk ↦ by simpa [hk, row7_isNFull hk] using h7,
    fun hN ↦ by simpa [isNFull_row7 hN, combEqLin_7, hN] using h7⟩

private lemma basis_clinic_mu_eq_lin {P : HospitalParams} (hP : P.WellPosed) (b : LinBasis)
    (l0 l2 l3 Gam : ℝ) :
    let v := basisVecLinear P b ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam]
    (b.comb.isCFull = true →
      (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * v 2 =
        P.pc * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (v 5 + v 6)) + P.pc * P.b2 * v 3) ∧
    (b.comb.isNFull = true →
      (P.sig2 + P.d23 + P.d21 + P.pc * P.b2) * v 3 =
        (1 - P.pc) * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (v 5 + v 6)) +
          (1 - P.pc) * P.b2 * v 2) := by
  intro v; obtain ⟨_, h1, h2, _, _, _, _, h6, _, h7⟩ :=
    basisVecLinear_eqs hP b l0 (l2 * P.pc) (l2 * (1 - P.pc)) l3 Gam
  rw [repoMulVec_vec_1] at h1; rw [repoMulVec_vec_2] at h2
  have hcl := clinic_mu_eq_vec (P := P) (v2 := v 2) (v3 := v 3) (v4 := v 4) (v5 := v 5)
    (v6 := v 6) (v7 := v 7) (l2 := l2) (by linarith) (by linarith)
  exact ⟨fun hC ↦ hcl.1 (by linarith [h6 hC]), fun hN ↦ hcl.2 (by linarith [h7 hN])⟩

private lemma h2_sum_mono_of_mu0_le {P : HospitalParams} (hP : P.WellPosed)
    (l1 l3 ctot : ℝ) {u w : Fin 8 → ℝ}
    (hu0 : (P.sig1 + P.d12 + P.d10) * u 4 - P.d21 * (u 5 + u 6) = l1 - u 0)
    (hw0 : (P.sig1 + P.d12 + P.d10) * w 4 - P.d21 * (w 5 + w 6) = l1 - w 0)
    (hu3 : -P.d23 * (u 5 + u 6) + (P.d32 + P.d34 + P.sig3) * u 7 = l3)
    (hw3 : -P.d23 * (w 5 + w 6) + (P.d32 + P.d34 + P.sig3) * w 7 = l3)
    (hcons_u : (P.sig1 + P.d10) * u 4 + P.sig2 * (u 5 + u 6) + (P.d34 + P.sig3) * u 7 = ctot)
    (hcons_w : (P.sig1 + P.d10) * w 4 + P.sig2 * (w 5 + w 6) + (P.d34 + P.sig3) * w 7 = ctot)
    (hle0 : u 0 ≤ w 0) : u 5 + u 6 ≤ w 5 + w 6 := by
  by_contra hlt; push Not at hlt
  have h4 : 0 ≤ u 4 - w 4 := by
    have : 0 < P.sig1 + P.d12 + P.d10 := by linarith [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg]
    have : 0 ≤ P.d21 * ((u 5 + u 6) - (w 5 + w 6)) + (w 0 - u 0) := by nlinarith [hP.d21_nonneg]
    nlinarith
  have h7 : 0 ≤ u 7 - w 7 := by
    have : 0 < P.d32 + P.d34 + P.sig3 := by linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]
    have : 0 ≤ P.d23 * ((u 5 + u 6) - (w 5 + w 6)) := by nlinarith [hP.d23_nonneg]
    nlinarith
  have := mul_nonneg (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10) h4
  have := mul_pos hP.sig2_pos (by linarith : 0 < (u 5 + u 6) - (w 5 + w 6))
  have := mul_nonneg (by linarith [hP.d34_nonneg, hP.sig3_pos] : 0 ≤ P.d34 + P.sig3) h7
  linarith

private lemma basisVecLinear_model (P : HospitalParams) (Gam : ℝ) (b : LinBasis) :
    basisVecLinear P b ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3, Gam] =
      basisVec P Gam b := by
  rw [← modelInputs_def]; exact basisVecLinear_apply P Gam b

private lemma groupI_lin_eqs {P : HospitalParams} (hP : P.WellPosed) {b : LinBasis}
    (hb : b = .b16a ∨ b = .b14a ∨ b = .b15a ∨ b = .b13) (l0 l2 l3 Gam : ℝ) :
    let v := basisVecLinear P b ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam]
    v 1 = 0 ∧ (P.sig1 + P.d12 + P.d10) * v 4 - P.d21 * (v 5 + v 6) = l0 - v 0 ∧
      -P.d23 * (v 5 + v 6) + (P.d32 + P.d34 + P.sig3) * v 7 = l3 ∧
      (P.sig1 + P.d10) * v 4 + P.sig2 * (v 5 + v 6) + (P.d34 + P.sig3) * v 7 =
        l0 + l2 + l3 - Gam ∧
      objDual P v = kappaVec P ⬝ᵥ ![l0, l2 * P.pc, l2 * (1 - P.pc), l3] -
        kappaVec P 2 * Gam - (kappaVec P 0 - kappaVec P 2) * v 0 := by
  intro v; obtain ⟨h0, h1, h2, h3, h4, h5, hr6, _, hr7, _⟩ :=
    basisVecLinear_eqs hP b l0 (l2 * P.pc) (l2 * (1 - P.pc)) l3 Gam
  have hv1 : v 1 = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isHpedFull_def, Bool.false_eq_true, ↓reduceIte]
        at h5 <;> exact h5
  have hq0' : (if b.comb.isCFull then 0 else P.tauC * v 2) +
      (if b.comb.isNFull then 0 else P.tauN * v 3) = 0 := by
    rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def,
        Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    · rw [show v 2 = 0 from hr6 2 (by rw [LinBasis.row6Coord_def]),
          show v 3 = 0 from hr7 3 (by rw [LinBasis.row7Coord_def])]; ring
    · rw [show v 2 = 0 from hr6 2 (by rw [LinBasis.row6Coord_def])]; ring
    · rw [show v 3 = 0 from hr7 3 (by rw [LinBasis.row7Coord_def])]; ring
  have hq0 : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 = 0 := by
    have h1' : P.d21 * ((if b.comb.isCFull then 0 else P.tauC * v 2) +
      (if b.comb.isNFull then 0 else P.tauN * v 3)) = 0 := by rw [hq0', mul_zero]
    linarith [q_tau_mul_d21_eq P b.comb (v 2) (v 3)]
  have hobj := objDual_eq_kappa_gen hP h0 h1 h2 h3 h4
  have hobj' : objDual P v = kappaVec P ⬝ᵥ ![l0, l2 * P.pc, l2 * (1 - P.pc), l3] -
      kappaVec P 2 * Gam - (kappaVec P 0 - kappaVec P 2) * v 0 := by
    dsimp only [v] at hv1 hq0' ⊢; rw [hv1, hq0'] at hobj; simpa using hobj
  rw [repoMulVec_vec_0] at h0; rw [repoMulVec_vec_1] at h1
  rw [repoMulVec_vec_2] at h2; rw [repoMulVec_vec_3] at h3
  exact ⟨hv1, by linarith, by linarith, by linarith, hobj'⟩

private lemma b14a_le_b15a_lin {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {l0 l2 l3 Gam : ℝ} (hl2 : 0 ≤ l2)
    (hS : 0 ≤ basisVecLinear P .b14a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 5 +
        basisVecLinear P .b14a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 6 ∨
      0 ≤ basisVecLinear P .b15a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 5 +
        basisVecLinear P .b15a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 6) :
    let u := basisVecLinear P .b14a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam]
    let w := basisVecLinear P .b15a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam]
    w 0 ≤ u 0 ∧ objDual P u ≤ objDual P w ∧ (0 < l2 → w 0 < u 0 ∧ objDual P u < objDual P w) := by
  intro u w
  obtain ⟨hu1, hu0, hu3, hcu, hu_obj⟩ := groupI_lin_eqs hP (.inr (.inl rfl)) l0 l2 l3 Gam
  obtain ⟨hw1, hw0, hw3, hcw, hw_obj⟩ :=
    groupI_lin_eqs hP (.inr (.inr (.inl rfl))) l0 l2 l3 Gam
  have huEq := basisVecLinear_eqs hP .b14a l0 (l2 * P.pc) (l2 * (1 - P.pc)) l3 Gam
  have hwEq := basisVecLinear_eqs hP .b15a l0 (l2 * P.pc) (l2 * (1 - P.pc)) l3 Gam
  have hu2 : u 2 = 0 := huEq.2.2.2.2.2.2.1 2 (by rw [LinBasis.row6Coord_def])
  have hw3' : w 3 = 0 := hwEq.2.2.2.2.2.2.2.2.1 3 (by rw [LinBasis.row7Coord_def])
  have hu4 := huEq.2.2.2.2.1; have hw4 := hwEq.2.2.2.2.1
  have hmC_w : (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * w 2 =
      P.pc * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (w 5 + w 6)) := by
    have h := (basis_clinic_mu_eq_lin hP .b15a l0 l2 l3 Gam).1
      (by rw [LinBasis.comb_def, Combination.isCFull_def])
    change _ = _ + P.pc * P.b2 * w 3 at h; rw [hw3'] at h; linarith only [h]
  have hmN_u : (P.sig2 + P.d23 + P.d21 + P.pc * P.b2) * u 3 =
      (1 - P.pc) * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (u 5 + u 6)) := by
    have h := (basis_clinic_mu_eq_lin hP .b14a l0 l2 l3 Gam).2
      (by rw [LinBasis.comb_def, Combination.isNFull_def])
    change _ = _ + (1 - P.pc) * P.b2 * u 2 at h; rw [hu2] at h; linarith only [h]
  have hcmp := clinic_compare_of_half_lt_pc hP hpc hl2 hS.symm hmC_w hmN_u fun hle ↦
    h2_sum_mono_of_mu0_le hP l0 l3 (l0 + l2 + l3 - Gam) hu0 hw0 hu3 hw3 hcu hcw
      (by linarith only [hu4, hw4, hu1, hu2, hw1, hw3', hle])
  obtain ⟨_, _, hk20, _⟩ := kappaVec_ordering hP
  refine ⟨by linarith only [hu4, hw4, hu1, hu2, hw1, hw3', hcmp.1],
    by nlinarith only [hk20, hu4, hw4, hu1, hu2, hw1, hw3', hcmp.1, hu_obj, hw_obj], fun hl2p ↦ ?_⟩
  have h0 : w 0 < u 0 := by linarith only [hu4, hw4, hu1, hu2, hw1, hw3', hcmp.2 (.inl hl2p)]
  exact ⟨h0, by nlinarith only [hk20, h0, hu_obj, hw_obj]⟩

/-- Comparing `b14a` vs `b15a` when `1/2 < P.pc` (`c14` dominates `c15` at same `Gam`). -/
theorem b14a_le_b15a {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc) {Gam : ℝ}
    (hS : 0 ≤ basisVec P Gam .b14a 5 + basisVec P Gam .b14a 6 ∨
      0 ≤ basisVec P Gam .b15a 5 + basisVec P Gam .b15a 6) :
    basisVec P Gam .b15a 0 < basisVec P Gam .b14a 0 ∧
      objDual P (basisVec P Gam .b14a) < objDual P (basisVec P Gam .b15a) := by
  have hm := basisVecLinear_model P Gam
  rw [← hm .b14a, ← hm .b15a] at hS ⊢
  exact (b14a_le_b15a_lin hP hpc hP.lam2_pos.le hS).2.2 hP.lam2_pos

private lemma b15a_le_b13_lin {P : HospitalParams} (hP : P.WellPosed) {l0 l2 l3 Gam : ℝ}
    (hl2 : 0 ≤ l2)
    (hS : 0 ≤ basisVecLinear P .b15a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 5 +
        basisVecLinear P .b15a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 6 ∨
      0 ≤ basisVecLinear P .b13 ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 5 +
        basisVecLinear P .b13 ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam] 6) :
    let u := basisVecLinear P .b15a ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam]
    let w := basisVecLinear P .b13 ![l0, l2 * P.pc, l2 * (1 - P.pc), l3, Gam]
    w 0 ≤ u 0 ∧ objDual P u ≤ objDual P w ∧ (0 < l2 → w 0 < u 0 ∧ objDual P u < objDual P w) := by
  intro u w
  obtain ⟨hu1, hu0, hu3, hcu, hu_obj⟩ :=
    groupI_lin_eqs hP (.inr (.inr (.inl rfl))) l0 l2 l3 Gam
  obtain ⟨hw1, hw0, hw3, hcw, hw_obj⟩ :=
    groupI_lin_eqs hP (.inr (.inr (.inr rfl))) l0 l2 l3 Gam
  have huEq := basisVecLinear_eqs hP .b15a l0 (l2 * P.pc) (l2 * (1 - P.pc)) l3 Gam
  have hwEq := basisVecLinear_eqs hP .b13 l0 (l2 * P.pc) (l2 * (1 - P.pc)) l3 Gam
  have hu3' : u 3 = 0 := huEq.2.2.2.2.2.2.2.2.1 3 (by rw [LinBasis.row7Coord_def])
  have hu4 := huEq.2.2.2.2.1; have hw4 := hwEq.2.2.2.2.1
  have hw6 := hwEq.2.2.2.2.2.2.2.1 (by rw [LinBasis.comb_def, Combination.isCFull_def])
  have hw7 := hwEq.2.2.2.2.2.2.2.2.2 (by rw [LinBasis.comb_def, Combination.isNFull_def])
  have hmC_u : (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * u 2 =
      P.pc * (P.sig2 + P.d23 + P.d21) * (l2 + P.b2 * (u 5 + u 6)) := by
    have h := (basis_clinic_mu_eq_lin hP .b15a l0 l2 l3 Gam).1
      (by rw [LinBasis.comb_def, Combination.isCFull_def])
    change _ = _ + P.pc * P.b2 * u 3 at h; rw [hu3'] at h; linarith only [h]
  have hw23 : w 2 + w 3 = l2 + P.b2 * (w 5 + w 6) := by linarith
  have hD2 : 0 < P.sig2 + P.d23 + P.d21 := by linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
  have hden : 0 < P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hP.b2_nonneg]
  have hpc_lt : P.pc * (P.sig2 + P.d23 + P.d21) <
      P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2 := by
    linarith [mul_lt_mul_of_pos_right hP.pc_lt_one hD2,
      mul_nonneg (sub_nonneg.mpr hP.pc_lt_one.le) hP.b2_nonneg]
  have aux (hgt : 0 < l2 + P.b2 * (w 5 + w 6)) (hle : w 2 + w 3 ≤ u 2) : False := by
    have hS_le := h2_sum_mono_of_mu0_le hP l0 l3 (l0 + l2 + l3 - Gam)
      hu0 hw0 hu3 hw3 hcu hcw (by linarith only [hu4, hw4, hu1, hu3', hw1, hle])
    have hmul_u : (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * u 2 ≤
        P.pc * (P.sig2 + P.d23 + P.d21) * (w 2 + w 3) := by
      have := mul_nonneg (mul_nonneg hP.pc_pos.le hD2.le)
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hS_le hP.b2_nonneg))
      dsimp only [u, w] at *
      linear_combination hmC_u - P.pc * (P.sig2 + P.d23 + P.d21) * hw23 + this
    have hmul_w := mul_lt_mul_of_pos_right hpc_lt (hw23 ▸ hgt)
    nlinarith only [hmul_u, hmul_w, hden, hle]
  have hu2_le : u 2 ≤ w 2 + w 3 := by
    by_contra hlt; push Not at hlt
    have hS_le := h2_sum_mono_of_mu0_le hP l0 l3 (l0 + l2 + l3 - Gam)
      hu0 hw0 hu3 hw3 hcu hcw (by linarith only [hu4, hw4, hu1, hu3', hw1, hlt.le])
    have hw_nn : 0 ≤ w 5 + w 6 := hS.elim (·.trans hS_le) id
    rcases eq_or_lt_of_le (by linarith [mul_nonneg hP.b2_nonneg hw_nn] :
        0 ≤ l2 + P.b2 * (w 5 + w 6)) with h0 | hpos
    · have hu_le : l2 + P.b2 * (u 5 + u 6) ≤ 0 := by
        linarith [mul_le_mul_of_nonneg_left hS_le hP.b2_nonneg]
      have hu2_le0 : u 2 ≤ 0 := nonpos_of_mul_nonpos_right
        (hmC_u ▸ mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP.pc_pos.le hD2.le) hu_le) hden
      linarith [hw23]
    · exact aux hpos hlt.le
  obtain ⟨_, _, hk20, _⟩ := kappaVec_ordering hP
  refine ⟨by linarith only [hu4, hw4, hu1, hu3', hw1, hu2_le],
    by nlinarith only [hk20, hu4, hw4, hu1, hu3', hw1, hu2_le, hu_obj, hw_obj], fun hl2p ↦ ?_⟩
  have hu2_lt : u 2 < w 2 + w 3 := by
    by_contra hle; push Not at hle
    have hS_le := h2_sum_mono_of_mu0_le hP l0 l3 (l0 + l2 + l3 - Gam)
      hu0 hw0 hu3 hw3 hcu hcw (by linarith only [hu4, hw4, hu1, hu3', hw1, hle])
    exact aux (by linarith [mul_nonneg hP.b2_nonneg (hS.elim (·.trans hS_le) id)]) hle
  have h0 : w 0 < u 0 := by linarith only [hu4, hw4, hu1, hu3', hw1, hu2_lt]
  exact ⟨h0, by nlinarith only [hk20, h0, hu_obj, hw_obj]⟩

/-- Unconditional dominance of `b15a` over `b13` at the same capacity (`0 < P.pc < 1`). -/
theorem b15a_le_b13 {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    (hS : 0 ≤ basisVec P Gam .b15a 5 + basisVec P Gam .b15a 6 ∨
      0 ≤ basisVec P Gam .b13 5 + basisVec P Gam .b13 6) :
    basisVec P Gam .b13 0 < basisVec P Gam .b15a 0 ∧
      objDual P (basisVec P Gam .b15a) < objDual P (basisVec P Gam .b13) := by
  have hm := basisVecLinear_model P Gam
  rw [← hm .b15a, ← hm .b13] at hS ⊢
  exact (b15a_le_b13_lin hP hP.lam2_pos.le hS).2.2 hP.lam2_pos

private lemma h2_linear_of_hped_full {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {c : Combination} (hc : c.isHpedFull = true) {v : Fin 8 → ℝ}
    (heq : ∀ i : Fin 8, combEqLin P c i v = combEqRhs P Gam c i)
    (hq0 : (if c.isCFull then 0 else P.tauC * v 2) +
      (if c.isNFull then 0 else P.tauN * v 3) = 0) :
    let D12 := (P.sig1 + P.d10) * c1Coeff P + P.sig2
    let A9 := P.sig2 + P.d23 + P.d21 - P.d12 * c1Coeff P + P.d32 * D12 / (P.d34 + P.sig3)
    let cH2 := (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 -
      P.s3 * P.sig3 * D12 / (P.d34 + P.sig3)
    0 < cH2 ∧ 0 < A9 ∧
      objDual P v = cH2 * (v 5 + v 6) + P.s3 * P.sig3 / (P.d34 + P.sig3) * (P.lam - Gam) ∧
      A9 * (v 5 + v 6) = P.lam2 + P.d32 * (P.lam - Gam) / (P.d34 + P.sig3) - (v 2 + v 3) := by
  intro D12 A9 cH2
  have hR : 0 < P.d34 + P.sig3 := by linarith [hP.d34_nonneg, hP.sig3_pos]
  have he0 := heq 0; rw [combEqLin_0, repoMulVec_vec_0, combEqRhs_0] at he0
  have he1 := heq 1; rw [combEqLin_1, repoMulVec_vec_1, combEqRhs_1] at he1
  have he2 := heq 2; rw [combEqLin_2, repoMulVec_vec_2, combEqRhs_2] at he2
  have he3 := heq 3; rw [combEqLin_3, repoMulVec_vec_3, combEqRhs_3] at he3
  have he4 := heq 4; rw [combEqLin_4, combEqRhs_4] at he4
  have he5 := heq 5; rw [combEqLin_5, combEqRhs_5, hc] at he5; simp only [↓reduceIte] at he5
  have hqC0 : (if c.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if c.isNFull then 0 else -(P.tauN * P.d21)) * v 3 = 0 := by
    have h1 : P.d21 * ((if c.isCFull then 0 else P.tauC * v 2) +
      (if c.isNFull then 0 else P.tauN * v 3)) = 0 := by rw [hq0, mul_zero]
    linarith [q_tau_mul_d21_eq P c (v 2) (v 3)]
  have hv4 : v 4 = c1Coeff P * (v 5 + v 6) := by
    rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff (den1_678_pos hP).ne']; linarith
  have hcons : (P.sig1 + P.d10) * v 4 + P.sig2 * (v 5 + v 6) + (P.d34 + P.sig3) * v 7 =
      P.lam - Gam := by rw [HospitalParams.lam_def]; linarith
  have hv7 : v 7 = (P.lam - Gam - D12 * (v 5 + v 6)) / (P.d34 + P.sig3) := by
    dsimp [D12]; rw [hv4] at hcons; rw [eq_div_iff hR.ne']; linarith
  have hcH2 : 0 < cH2 := by
    have hs3_le : P.s3 * P.sig3 / (P.d34 + P.sig3) ≤ P.s3 := by
      rw [div_le_iff₀ hR]; nlinarith [hP.s3_pos, hP.d34_nonneg]
    have ht1 : 0 < (P.s2 - P.s3 * P.sig3 / (P.d34 + P.sig3)) * P.sig2 :=
      mul_pos (by linarith [hP.s3_lt_s2]) hP.sig2_pos
    have ht2 : 0 ≤ ((P.d10 + P.s1 * P.sig1) -
        (P.sig1 + P.d10) * (P.s3 * P.sig3 / (P.d34 + P.sig3))) * c1Coeff P :=
      mul_nonneg (by
        have := mul_le_mul_of_nonneg_right hs3_le
          (by linarith [hP.sig1_pos, hP.d10_nonneg] : 0 ≤ P.sig1 + P.d10)
        nlinarith [hP.d10_nonneg, hP.sig1_pos, hP.s3_lt_s2, hP.s2_lt_s1, hP.s1_lt_one])
        (c1Coeff_nonneg hP)
    dsimp [cH2, D12]; ring_nf at ht1 ht2 ⊢; linarith
  have hA9 : 0 < A9 := by
    have hdiv : P.d12 / (P.sig1 + P.d12 + P.d10 + P.b1) ≤ 1 :=
      (div_le_one (den1_678_pos hP)).mpr (by linarith [hP.sig1_pos, hP.d10_nonneg, hP.b1_nonneg])
    have hd12 : P.d12 * c1Coeff P ≤ P.d21 := by
      have := mul_le_of_le_one_right hP.d21_nonneg hdiv; rw [c1Coeff_def]
      linarith [this, show P.d12 * (P.d21 / (P.sig1 + P.d12 + P.d10 + P.b1)) =
        P.d21 * (P.d12 / (P.sig1 + P.d12 + P.d10 + P.b1)) by ring]
    have hD12 := add_nonneg (mul_nonneg (by linarith [hP.sig1_pos, hP.d10_nonneg] :
      0 ≤ P.sig1 + P.d10) (c1Coeff_nonneg hP)) hP.sig2_pos.le
    have := div_nonneg (mul_nonneg hP.d32_nonneg hD12) hR.le
    dsimp [A9]; linarith [hP.sig2_pos, hP.d23_nonneg]
  refine ⟨hcH2, hA9, by rw [objDual_apply, hv4, hv7]; dsimp [cH2, D12]; field_simp [hR.ne']; ring,
    ?_⟩
  have hsum : (P.sig2 + P.d23 + P.d21) * (v 5 + v 6) - P.d12 * v 4 - P.d32 * v 7 =
      P.lam2 - (v 2 + v 3) := by linear_combination he1 + he2
  rw [hv4, hv7] at hsum; dsimp [A9, D12]; field_simp [hR.ne'] at hsum ⊢; linarith

/-- Comparing `b11a`, `b10a`, and `b12a` when `1/2 < P.pc`. -/
theorem b11a_le_b10a_le_b12a {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {Gam : ℝ} :
    ((0 ≤ basisVec P Gam .b11a 5 + basisVec P Gam .b11a 6 ∨
        0 ≤ basisVec P Gam .b10a 5 + basisVec P Gam .b10a 6) →
      basisVec P Gam .b10a 3 < basisVec P Gam .b11a 2 ∧
        objDual P (basisVec P Gam .b11a) < objDual P (basisVec P Gam .b10a)) ∧
    (0 ≤ basisVec P Gam .b10a 3 →
      objDual P (basisVec P Gam .b10a) ≤ objDual P (basisVec P Gam .b12a) ∧
      (0 < basisVec P Gam .b10a 3 →
        objDual P (basisVec P Gam .b10a) < objDual P (basisVec P Gam .b12a))) := by
  have hu3 : basisVec P Gam .b11a 3 = 0 :=
    basisVec_row7_eq_zero hP Gam (b := .b11a) (k := 3) (by rw [LinBasis.row7Coord_def])
  have hw2 : basisVec P Gam .b10a 2 = 0 :=
    basisVec_row6_eq_zero hP Gam (b := .b10a) (k := 2) (by rw [LinBasis.row6Coord_def])
  have hz2 : basisVec P Gam .b12a 2 = 0 :=
    basisVec_row6_eq_zero hP Gam (b := .b12a) (k := 2) (by rw [LinBasis.row6Coord_def])
  have hz3 : basisVec P Gam .b12a 3 = 0 :=
    basisVec_row7_eq_zero hP Gam (b := .b12a) (k := 3) (by rw [LinBasis.row7Coord_def])
  obtain ⟨hcH_pos, hA9_pos, hu_obj, hu_eq⟩ := h2_linear_of_hped_full hP (c := .c11)
    (by rw [Combination.isHpedFull_def])
    ((by rw [LinBasis.comb_def] : LinBasis.b11a.comb = Combination.c11) ▸
      basisVec_combEqLin hP Gam .b11a)
    (by simp [Combination.isCFull_def, Combination.isNFull_def, hu3])
  obtain ⟨_, _, hw_obj, hw_eq⟩ := h2_linear_of_hped_full hP (c := .c10)
    (by rw [Combination.isHpedFull_def])
    ((by rw [LinBasis.comb_def] : LinBasis.b10a.comb = Combination.c10) ▸
      basisVec_combEqLin hP Gam .b10a)
    (by simp [Combination.isCFull_def, Combination.isNFull_def, hw2])
  obtain ⟨_, _, hz_obj, hz_eq⟩ := h2_linear_of_hped_full hP (c := .c12)
    (by rw [Combination.isHpedFull_def])
    ((by rw [LinBasis.comb_def] : LinBasis.b12a.comb = Combination.c12) ▸
      basisVec_combEqLin hP Gam .b12a)
    (by simp [Combination.isCFull_def, Combination.isNFull_def, hz2, hz3])
  rw [hu3, add_zero] at hu_eq; rw [hw2, zero_add] at hw_eq
  rw [hz2, hz3, add_zero, sub_zero] at hz_eq
  set A9 := P.sig2 + P.d23 + P.d21 - P.d12 * c1Coeff P +
    P.d32 * ((P.sig1 + P.d10) * c1Coeff P + P.sig2) / (P.d34 + P.sig3)
  constructor
  · intro hS
    have hmC_u : (P.sig2 + P.d23 + P.d21 + (1 - P.pc) * P.b2) * basisVec P Gam .b11a 2 =
        P.pc * (P.sig2 + P.d23 + P.d21) *
          (P.lam2 + P.b2 * (basisVec P Gam .b11a 5 + basisVec P Gam .b11a 6)) := by
      have h := (basis_clinic_mu_eq_lin hP .b11a P.lam1 P.lam2 P.lam3 Gam).1
        (by rw [LinBasis.comb_def, Combination.isCFull_def])
      rw [basisVecLinear_model, hu3] at h; linarith only [h]
    have hmN_w : (P.sig2 + P.d23 + P.d21 + P.pc * P.b2) * basisVec P Gam .b10a 3 =
        (1 - P.pc) * (P.sig2 + P.d23 + P.d21) *
          (P.lam2 + P.b2 * (basisVec P Gam .b10a 5 + basisVec P Gam .b10a 6)) := by
      have h := (basis_clinic_mu_eq_lin hP .b10a P.lam1 P.lam2 P.lam3 Gam).2
        (by rw [LinBasis.comb_def, Combination.isNFull_def])
      rw [basisVecLinear_model, hw2] at h; linarith only [h]
    have hlt := (clinic_compare_of_half_lt_pc hP hpc hP.lam2_pos.le hS hmC_u hmN_w fun hle ↦
      le_of_mul_le_mul_left (by linarith : A9 * (basisVec P Gam .b10a 5 +
        basisVec P Gam .b10a 6) ≤ A9 * (basisVec P Gam .b11a 5 + basisVec P Gam .b11a 6))
        hA9_pos).2 (.inl hP.lam2_pos)
    have hS_lt := lt_of_mul_lt_mul_left (by linarith : A9 * (basisVec P Gam .b11a 5 +
      basisVec P Gam .b11a 6) < A9 * (basisVec P Gam .b10a 5 + basisVec P Gam .b10a 6)) hA9_pos.le
    exact ⟨hlt, by rw [hu_obj, hw_obj]; linarith [mul_lt_mul_of_pos_left hS_lt hcH_pos]⟩
  · intro hw3_nn
    have hS_le := le_of_mul_le_mul_left (by linarith : A9 * (basisVec P Gam .b10a 5 +
      basisVec P Gam .b10a 6) ≤ A9 * (basisVec P Gam .b12a 5 + basisVec P Gam .b12a 6)) hA9_pos
    refine ⟨by rw [hw_obj, hz_obj]; linarith [mul_le_mul_of_nonneg_left hS_le hcH_pos.le],
      fun hw3_pos ↦ ?_⟩
    have hS_lt := lt_of_mul_lt_mul_left (by linarith : A9 * (basisVec P Gam .b10a 5 +
      basisVec P Gam .b10a 6) < A9 * (basisVec P Gam .b12a 5 + basisVec P Gam .b12a 6)) hA9_pos.le
    rw [hw_obj, hz_obj]; linarith [mul_lt_mul_of_pos_left hS_lt hcH_pos]

private lemma h2_linear_of_mu23_zero_lin {P : HospitalParams} (hP : P.WellPosed)
    {b : LinBasis} (hcH : b.comb.isHpedFull = true) (l0 l1 l2 l3 Gam : ℝ)
    (hv1 : basisVecLinear P b ![l0, l1, l2, l3, Gam] 1 = 0)
    (mu_act mu_inact tau_inact : ℝ)
    (hm_sum : mu_act + mu_inact = basisVecLinear P b ![l0, l1, l2, l3, Gam] 2 +
      basisVecLinear P b ![l0, l1, l2, l3, Gam] 3)
    (hq_eq : (if b.comb.isCFull then 0 else P.tauC * basisVecLinear P b ![l0, l1, l2, l3, Gam] 2) +
      (if b.comb.isNFull then 0 else P.tauN * basisVecLinear P b ![l0, l1, l2, l3, Gam] 3) =
      tau_inact * mu_inact)
    (htau : 0 ≤ tau_inact) :
    let v := basisVecLinear P b ![l0, l1, l2, l3, Gam]
    let D3 := P.d32 + P.d34 + P.sig3
    let Dcons := (P.sig1 + P.d10) * c1Coeff P + P.sig2 + (P.d34 + P.sig3) * P.d23 / D3
    let Keff := (P.d10 + P.s1 * P.sig1) * c1Coeff P + P.s2 * P.sig2 +
      P.s3 * P.sig3 * P.d23 / D3
    let Blin := (1 + tau_inact * P.d21) * Dcons + tau_inact * P.d21 * P.b1 * c1Coeff P
    0 < Keff ∧ 0 < Dcons ∧ 0 < Blin ∧
      objDual P v = Keff * (v 5 + v 6) + P.s3 * P.sig3 * l3 / D3 ∧
      Blin * (v 5 + v 6) + tau_inact * P.d21 * mu_act =
        (1 + tau_inact * P.d21) * (l0 + l1 + l2 + l3 - Gam - (P.d34 + P.sig3) * l3 / D3) +
        tau_inact * P.d21 * (Gam - l0) ∧
      (1 + tau_inact * P.d21) * mu_inact = Gam - l0 - P.b1 * c1Coeff P * (v 5 + v 6) - mu_act := by
  intro v D3 Dcons Keff Blin
  have hD3 : 0 < D3 := by dsimp [D3]; linarith [hP.d32_nonneg, hP.d34_nonneg, hP.sig3_pos]
  obtain ⟨he0, he1, he2, he3, he4, he5, _, _, _, _⟩ := basisVecLinear_eqs hP b l0 l1 l2 l3 Gam
  rw [repoMulVec_vec_0] at he0; rw [repoMulVec_vec_1] at he1
  rw [repoMulVec_vec_2] at he2; rw [repoMulVec_vec_3] at he3
  simp only [hcH, ↓reduceIte] at he5
  have hqC0 : (if b.comb.isCFull then 0 else -(P.tauC * P.d21)) * v 2 +
      (if b.comb.isNFull then 0 else -(P.tauN * P.d21)) * v 3 =
      -(P.d21 * (tau_inact * mu_inact)) := by
    have hm : P.d21 * ((if b.comb.isCFull then 0 else P.tauC * v 2) +
        (if b.comb.isNFull then 0 else P.tauN * v 3)) = P.d21 * (tau_inact * mu_inact) := by
      rw [hq_eq]
    linarith [q_tau_mul_d21_eq P b.comb (v 2) (v 3)]
  have hv4 : v 4 = c1Coeff P * (v 5 + v 6) := by
    rw [c1Coeff_def, div_mul_eq_mul_div, eq_div_iff (den1_678_pos hP).ne']; linarith
  have hv7 : v 7 = (l3 + P.d23 * (v 5 + v 6)) / D3 := by
    dsimp [D3]; rw [eq_div_iff hD3.ne']; linarith [hv1]
  have hv0 : v 0 = l0 + P.b1 * c1Coeff P * (v 5 + v 6) + P.d21 * tau_inact * mu_inact := by
    linear_combination he5 - hqC0 + P.b1 * hv4
  have hcap : (1 + tau_inact * P.d21) * mu_inact =
      Gam - l0 - P.b1 * c1Coeff P * (v 5 + v 6) - mu_act := by linarith [he4, hv1, hm_sum, hv0]
  have hcons : Dcons * (v 5 + v 6) + (P.d34 + P.sig3) * l3 / D3 =
      l0 + l1 + l2 + l3 + P.d21 * tau_inact * mu_inact - Gam := by
    have hsum : (P.sig1 + P.d10) * v 4 + P.sig2 * (v 5 + v 6) + (P.d34 + P.sig3) * v 7 =
        l0 + l1 + l2 + l3 + P.d21 * tau_inact * mu_inact - Gam := by linarith
    rw [hv4, hv7] at hsum; dsimp [Dcons]; field_simp [hD3.ne'] at hsum ⊢; linarith
  have := hP.d10_nonneg; have := hP.s1_pos; have := hP.sig1_pos; have := hP.s2_pos
  have := hP.sig2_pos; have := hP.s3_pos; have := hP.sig3_pos; have := hP.d23_nonneg
  have := hP.d34_nonneg; have := hP.d21_nonneg; have := hP.b1_nonneg; have := c1Coeff_nonneg hP
  exact ⟨by dsimp [Keff]; positivity, by dsimp [Dcons]; positivity, by dsimp [Blin]; positivity,
    by rw [objDual_apply, hv4, hv7]; dsimp [Keff]; field_simp [hD3.ne']; ring,
    by dsimp [Blin]; linear_combination (1 + tau_inact * P.d21) * hcons + P.d21 * tau_inact * hcap,
    hcap⟩

/-- Comparing `b11b`, `b10b`, `b12b`, and `b12c` when `1/2 < P.pc`. -/
theorem b11b_le_b10b_le_b12bc {P : HospitalParams} (hP : P.WellPosed) (hpc : 1 / 2 < P.pc)
    {Gam : ℝ} :
    objDual P (basisVec P Gam .b12b) = objDual P (basisVec P Gam .b12c) ∧
    (0 ≤ basisVec P Gam .b10b 3 →
      objDual P (basisVec P Gam .b10b) ≤ objDual P (basisVec P Gam .b12b) ∧
      (0 < P.d21 → 0 < basisVec P Gam .b10b 3 →
        objDual P (basisVec P Gam .b10b) < objDual P (basisVec P Gam .b12b))) ∧
    (((0 ≤ basisVec P Gam .b11b 2 ∧ 0 ≤ basisVec P Gam .b11b 3 ∧
          0 ≤ basisVec P Gam .b11b 5 + basisVec P Gam .b11b 6) ∨
        (0 ≤ basisVec P Gam .b10b 2 ∧ 0 ≤ basisVec P Gam .b10b 3 ∧
          0 ≤ basisVec P Gam .b10b 5 + basisVec P Gam .b10b 6)) →
      basisVec P Gam .b10b 3 < basisVec P Gam .b11b 2 ∧
        objDual P (basisVec P Gam .b11b) ≤ objDual P (basisVec P Gam .b10b) ∧
        (0 < P.d21 → objDual P (basisVec P Gam .b11b) < objDual P (basisVec P Gam .b10b))) := by
  have hm := basisVecLinear_model P Gam
  have htau_eq : P.tauN = P.tauC := by rw [HospitalParams.tauN_def, HospitalParams.tauC_def]
  have hu1 : basisVec P Gam .b11b 1 = 0 :=
    basisVec_row7_eq_zero hP Gam (b := .b11b) (k := 1) (by rw [LinBasis.row7Coord_def])
  have hw1 : basisVec P Gam .b10b 1 = 0 :=
    basisVec_row6_eq_zero hP Gam (b := .b10b) (k := 1) (by rw [LinBasis.row6Coord_def])
  have hzb1 : basisVec P Gam .b12b 1 = 0 :=
    basisVec_row6_eq_zero hP Gam (b := .b12b) (k := 1) (by rw [LinBasis.row6Coord_def])
  have hzb3 : basisVec P Gam .b12b 3 = 0 :=
    basisVec_row7_eq_zero hP Gam (b := .b12b) (k := 3) (by rw [LinBasis.row7Coord_def])
  have hzc1 : basisVec P Gam .b12c 1 = 0 :=
    basisVec_row6_eq_zero hP Gam (b := .b12c) (k := 1) (by rw [LinBasis.row6Coord_def])
  have hzc2 : basisVec P Gam .b12c 2 = 0 :=
    basisVec_row7_eq_zero hP Gam (b := .b12c) (k := 2) (by rw [LinBasis.row7Coord_def])
  obtain ⟨hKeff, _, hBlin, hu_obj, hu_eq, hu_cap⟩ := h2_linear_of_mu23_zero_lin hP (b := .b11b)
    (by rw [LinBasis.comb_def, Combination.isHpedFull_def]) P.lam1 (P.lam2 * P.pc)
    (P.lam2 * (1 - P.pc)) P.lam3 Gam (by rw [hm]; exact hu1) (basisVec P Gam .b11b 2)
    (basisVec P Gam .b11b 3) P.tauC (by rw [hm])
    (by rw [hm]
        simp [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def, htau_eq])
    hP.tauC_pos.le
  obtain ⟨_, _, _, hw_obj, hw_eq, hw_cap⟩ := h2_linear_of_mu23_zero_lin hP (b := .b10b)
    (by rw [LinBasis.comb_def, Combination.isHpedFull_def]) P.lam1 (P.lam2 * P.pc)
    (P.lam2 * (1 - P.pc)) P.lam3 Gam (by rw [hm]; exact hw1) (basisVec P Gam .b10b 3)
    (basisVec P Gam .b10b 2) P.tauC (by rw [hm]; ring)
    (by rw [hm]; simp [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def])
    hP.tauC_pos.le
  obtain ⟨_, _, _, hzb_obj, hzb_eq, _⟩ := h2_linear_of_mu23_zero_lin hP (b := .b12b)
    (by rw [LinBasis.comb_def, Combination.isHpedFull_def]) P.lam1 (P.lam2 * P.pc)
    (P.lam2 * (1 - P.pc)) P.lam3 Gam (by rw [hm]; exact hzb1) 0 (basisVec P Gam .b12b 2) P.tauC
    (by rw [hm, hzb3]; ring)
    (by rw [hm, hzb3]; simp [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def])
    hP.tauC_pos.le
  obtain ⟨_, _, _, hzc_obj, hzc_eq, _⟩ := h2_linear_of_mu23_zero_lin hP (b := .b12c)
    (by rw [LinBasis.comb_def, Combination.isHpedFull_def]) P.lam1 (P.lam2 * P.pc)
    (P.lam2 * (1 - P.pc)) P.lam3 Gam (by rw [hm]; exact hzc1) 0 (basisVec P Gam .b12c 3) P.tauC
    (by rw [hm, hzc2])
    (by rw [hm, hzc2]
        simp [LinBasis.comb_def, Combination.isCFull_def, Combination.isNFull_def, htau_eq])
    hP.tauC_pos.le
  rw [hm] at hu_obj hu_eq hu_cap hw_obj hw_eq hw_cap hzb_obj hzb_eq hzc_obj hzc_eq
  set ub := basisVec P Gam .b11b; set wb := basisVec P Gam .b10b
  set zb := basisVec P Gam .b12b; set zc := basisVec P Gam .b12c
  set Blin := (1 + P.tauC * P.d21) * ((P.sig1 + P.d10) * c1Coeff P + P.sig2 +
    (P.d34 + P.sig3) * P.d23 / (P.d32 + P.d34 + P.sig3)) + P.tauC * P.d21 * P.b1 * c1Coeff P
  have heq_bc : objDual P zb = objDual P zc := by
    have hmul : Blin * ((zb 5 + zb 6) - (zc 5 + zc 6)) = 0 := by linear_combination hzb_eq - hzc_eq
    rw [hzb_obj, hzc_obj, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hBlin.ne')]
  refine ⟨heq_bc, fun hw3_nn ↦ ?_, fun hS ↦ ?_⟩
  · have hq0 := mul_nonneg (mul_nonneg hP.tauC_pos.le hP.d21_nonneg) hw3_nn
    have hBm : Blin * (wb 5 + wb 6) ≤ Blin * (zb 5 + zb 6) := by linarith only [hw_eq, hzb_eq, hq0]
    refine ⟨by
        rw [hw_obj, hzb_obj]
        linarith [mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hBm hBlin) hKeff.le],
      fun hd21 hw3_pos ↦ ?_⟩
    have hqp := mul_pos (mul_pos hP.tauC_pos hd21) hw3_pos
    have hBm' : Blin * (wb 5 + wb 6) < Blin * (zb 5 + zb 6) := by linarith only [hw_eq, hzb_eq, hqp]
    rw [hw_obj, hzb_obj]
    linarith only [mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left hBm' hBlin.le) hKeff]
  · set D2 := P.sig2 + P.d23 + P.d21; set kC := 1 + P.tauC * P.d21
    have hD2 : 0 < D2 := by dsimp [D2]; linarith [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg]
    have hkC : 1 ≤ kC := by dsimp [kC]; linarith [mul_nonneg hP.tauC_pos.le hP.d21_nonneg]
    have hpc0 : 0 < 1 - P.pc := sub_pos.mpr hP.pc_lt_one
    have := hP.b2_nonneg; have := hP.pc_pos
    set CC := kC * (D2 + (1 - P.pc) * P.b2) + P.pc * P.b2
    set CN := kC * (D2 + P.pc * P.b2) + (1 - P.pc) * P.b2
    have hCC : 0 < CC := by dsimp [CC]; positivity
    have hCN : 0 < CN := by dsimp [CN]; positivity
    have hCC_le : CC ≤ CN := by
      have h1 : 0 ≤ P.b2 * (kC - 1) * (2 * P.pc - 1) :=
        mul_nonneg (mul_nonneg hP.b2_nonneg (by linarith only [hkC])) (by linarith only [hpc])
      dsimp [CC, CN]; linarith only [h1]
    set brC := D2 * kC * (P.lam2 + P.b2 * (ub 5 + ub 6)) + P.b2 * (kC * ub 3 + ub 2)
    set brN := D2 * kC * (P.lam2 + P.b2 * (wb 5 + wb 6)) + P.b2 * (kC * wb 2 + wb 3)
    have hCC_eq : CC * ub 2 = P.pc * brC := by
      have h := (basis_clinic_mu_eq_lin hP .b11b P.lam1 P.lam2 P.lam3 Gam).1
        (by rw [LinBasis.comb_def, Combination.isCFull_def])
      rw [hm] at h; dsimp [CC, brC, D2, kC, ub]; linear_combination kC * h
    have hCN_eq : CN * wb 3 = (1 - P.pc) * brN := by
      have h := (basis_clinic_mu_eq_lin hP .b10b P.lam1 P.lam2 P.lam3 Gam).2
        (by rw [LinBasis.comb_def, Combination.isNFull_def])
      rw [hm] at h; dsimp [CN, brN, D2, kC, wb]; linear_combination kC * h
    have hD2_b1 : 0 ≤ D2 * kC - P.b1 * c1Coeff P := by
      have hdiv : P.b1 / (P.sig1 + P.d12 + P.d10 + P.b1) ≤ 1 := (div_le_one (den1_678_pos hP)).mpr
        (by linarith only [hP.sig1_pos, hP.d12_nonneg, hP.d10_nonneg])
      have hb1c : P.b1 * c1Coeff P ≤ P.d21 := by
        have := mul_le_of_le_one_right hP.d21_nonneg hdiv; rw [c1Coeff_def]
        linarith only [this, show P.b1 * (P.d21 / (P.sig1 + P.d12 + P.d10 + P.b1)) =
          P.d21 * (P.b1 / (P.sig1 + P.d12 + P.d10 + P.b1)) by ring]
      linarith only [le_mul_of_one_le_right hD2.le hkC,
        show P.d21 ≤ D2 from by dsimp [D2]; linarith only [hP.sig2_pos, hP.d23_nonneg], hb1c]
    have hbr_diff : brC - brN =
        P.b2 * (D2 * kC - P.b1 * c1Coeff P) * ((ub 5 + ub 6) - (wb 5 + wb 6)) := by
      dsimp [brC, brN, kC] at hu_cap hw_cap ⊢; linear_combination P.b2 * (hu_cap - hw_cap)
    have hlt : wb 3 < ub 2 := by
      by_contra hle; push Not at hle
      have hS_le : wb 5 + wb 6 ≤ ub 5 + ub 6 := le_of_mul_le_mul_left
        (by linarith only [hu_eq, hw_eq,
          mul_nonneg (mul_nonneg hP.tauC_pos.le hP.d21_nonneg) (sub_nonneg.mpr hle)]) hBlin
      have hbr_le : brN ≤ brC := by
        linarith only [hbr_diff, mul_nonneg (mul_nonneg hP.b2_nonneg hD2_b1) (sub_nonneg.mpr hS_le)]
      have := hP.lam2_pos
      have hbr_pos : 0 < brN ∧ 0 < brC := by
        rcases hS with ⟨hu2_nn, hu3_nn, huS_nn⟩ | ⟨hw2_nn, hw3_nn, hwS_nn⟩
        · have hbrC : 0 < brC := by dsimp [brC]; positivity
          have hub2 : 0 < ub 2 := pos_of_mul_pos_right (hCC_eq ▸ mul_pos hP.pc_pos hbrC) hCC.le
          exact ⟨pos_of_mul_pos_right (hCN_eq.symm ▸ mul_pos hCN (hub2.trans_le hle)) hpc0.le, hbrC⟩
        · have hbrN : 0 < brN := by dsimp [brN]; positivity
          exact ⟨hbrN, hbrN.trans_le hbr_le⟩
      have hub2 : 0 < ub 2 := pos_of_mul_pos_right (hCC_eq ▸ mul_pos hP.pc_pos hbr_pos.2) hCC.le
      linarith only [hCC_eq, hCN_eq, (by nlinarith only [hpc, hbr_pos.1, hbr_le] :
        (1 - P.pc) * brN < P.pc * brC), mul_le_mul hCC_le hle hub2.le hCN.le]
    have hq_d := mul_nonneg (mul_nonneg hP.tauC_pos.le hP.d21_nonneg) (sub_pos.mpr hlt).le
    have hBm : Blin * (ub 5 + ub 6) ≤ Blin * (wb 5 + wb 6) := by linarith only [hu_eq, hw_eq, hq_d]
    refine ⟨hlt, by
        rw [hu_obj, hw_obj]
        linarith [mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hBm hBlin) hKeff.le],
      fun hd21 ↦ ?_⟩
    have hqp := mul_pos (mul_pos hP.tauC_pos hd21) (sub_pos.mpr hlt)
    have hBm' : Blin * (ub 5 + ub 6) < Blin * (wb 5 + wb 6) := by linarith only [hu_eq, hw_eq, hqp]
    rw [hu_obj, hw_obj]
    linarith only [mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left hBm' hBlin.le) hKeff]

end

end Papers.arxiv_2207_05016
