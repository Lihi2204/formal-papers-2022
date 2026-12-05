module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Ibrahim Halil Gümüş,
   Mohammad Sababheh, "Further Properties of PPT and Hyponormal Matrices", arXiv:2212.08288,
   https://arxiv.org/abs/2212.08288v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08288.AlphaBetaNormal

import PaperLib.Analysis.PositiveOperator.Cordes
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Geometric Mean Bounds, Disproofs, Positive Maps, and Norm-Square Reverses (`arxiv-2212.08288`)

Formalizes the remaining Section 3 `(α, β)`-normal matrix results of `arXiv:2212.08288v1`
(`main.tex:776-875`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with concrete `Fin 3` witnesses and standard-Lean-axioms disproofs for the false
geometric-mean bounds (`Proposition` L776 and `\eqref{22}`):

* Loewner geometric mean bounds `\eqref{21}` and alternate proof (`Remark` L796).
* Concrete `Fin 3` non-vacuity witness and standard-Lean-axioms disproofs of the false reverse
  arithmetic–geometric mean `Proposition` L776 and both parts of `\eqref{22}`.
* Positive linear map modulus bounds (`Theorem` L811).
* Reverse norm-square bounds `‖T‖^2 ≤ α⁻¹ ‖T^2‖`, `‖T‖^2 ≤ β ‖T^2‖`, and
  `‖T‖^2 ≤ min α⁻¹ β ‖T^2‖` (`Theorem \ref{24}`), together with the geometric-mean and Cordes
  operator norm route (`Remark` L866).

## Main declarations

* `Papers.arxiv_2212_08288.eq_21_abs_le_geometricMean`
* `Papers.arxiv_2212_08288.remark_21_loewner_alt`
* `Papers.arxiv_2212_08288.nonvacuity_alphaBetaNormal`
* `Papers.arxiv_2212_08288.proposition_l776_fin3_counterexample`
* `Papers.arxiv_2212_08288.proposition_l776_disproof`
* `Papers.arxiv_2212_08288.eq_22_part1_disproof`
* `Papers.arxiv_2212_08288.eq_22_part2_disproof`
* `Papers.arxiv_2212_08288.theorem_positiveLinearMap_alphaBetaNormal`
* `Papers.arxiv_2212_08288.l2_opNorm_posSemidefGeometricMean_le_norm_sqrt_mul`
* `Papers.arxiv_2212_08288.bhatia_norm_sqrt_mul_sqrt_le`
* `Papers.arxiv_2212_08288.theorem_24_first`
* `Papers.arxiv_2212_08288.theorem_24_second`
* `Papers.arxiv_2212_08288.theorem_24`
* `Papers.arxiv_2212_08288.remark_24_alt`

## Source correspondence

Section 3 (`Proposition` L776, `\eqref{21}`, `\eqref{22}`, `Remark` L796, `Theorem` L811,
`Theorem \ref{24}`, `Remark` L866) of *Further Properties of PPT and Hyponormal Matrices*
(`arXiv:2212.08288v1`, `main.tex:776-875`).

## Formalization notes

* `Proposition` (`main.tex:776-779`) and `\eqref{22}` (`main.tex:786-788`): both
  inequalities in `\eqref{22}` and the resulting reverse arithmetic–geometric mean bound are false
  in general even for invertible non-normal `(α, β)`-normal `3 × 3` matrices
  (`proposition_l776_disproof`, `eq_22_part1_disproof`, `eq_22_part2_disproof`).
  `Remark` (`main.tex:796-803`) also mentions `\eqref{22}` alongside `\eqref{21}` though its
  argument establishes only the first inequality of `\eqref{21}`.
-/

public section

noncomputable section

open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_08288

section PrivateHelpers

local instance instNonUnitalCFCMatrixABBounds {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical
  infer_instance

private lemma posSemidef_conjTranspose_mul_self_b {m : Type*} [Fintype m]
    (T : Matrix m m ℂ) : (T * Tᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Tᴴ

private lemma posSemidef_cfc_sqrt_b {m : Type*} [Fintype m]
    (M : Matrix m m ℂ) : (CFC.sqrt M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)

private lemma isHermitian_cfc_sqrt_b {m : Type*} [Fintype m]
    (M : Matrix m m ℂ) : (CFC.sqrt M).IsHermitian :=
  (posSemidef_cfc_sqrt_b M).isHermitian

private lemma cfc_sqrt_smul_of_nonneg_b {m : Type*} [Fintype m]
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  classical
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [CFC.sqrt_zero]
  · rw [CFC.sqrt_eq_rpow, CFC.sqrt_eq_rpow, posSemidef_rpow_smul hA hc_pos, Real.sqrt_eq_rpow]

private lemma l2_opNorm_cfc_sqrt_abs_b {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) : ‖CFC.sqrt (Tᴴ * T)‖ = ‖T‖ := by
  have hS := posSemidef_cfc_sqrt_b (Tᴴ * T)
  have hsq : ‖CFC.sqrt (Tᴴ * T)‖ ^ 2 = ‖T‖ ^ 2 := by
    calc ‖CFC.sqrt (Tᴴ * T)‖ ^ 2
        = ‖(CFC.sqrt (Tᴴ * T))ᴴ * CFC.sqrt (Tᴴ * T)‖ := by
          rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖CFC.sqrt (Tᴴ * T) * CFC.sqrt (Tᴴ * T)‖ := by rw [hS.isHermitian.eq]
      _ = ‖Tᴴ * T‖ := by
          rw [CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self T).nonneg]
      _ = ‖T‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose_mul_self, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma l2_opNorm_cfc_sqrt_abs_conjTranspose_b {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) : ‖CFC.sqrt (T * Tᴴ)‖ = ‖T‖ := by
  have hS := posSemidef_cfc_sqrt_b (T * Tᴴ)
  have hsq : ‖CFC.sqrt (T * Tᴴ)‖ ^ 2 = ‖T‖ ^ 2 := by
    calc ‖CFC.sqrt (T * Tᴴ)‖ ^ 2
        = ‖(CFC.sqrt (T * Tᴴ))ᴴ * CFC.sqrt (T * Tᴴ)‖ := by
          rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
      _ = ‖CFC.sqrt (T * Tᴴ) * CFC.sqrt (T * Tᴴ)‖ := by rw [hS.isHermitian.eq]
      _ = ‖T * Tᴴ‖ := by
          rw [CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self_b T).nonneg]
      _ = ‖Tᴴ‖ ^ 2 := by
          simpa only [Matrix.conjTranspose_conjTranspose, sq] using
            Matrix.l2_opNorm_conjTranspose_mul_self Tᴴ
      _ = ‖T‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end PrivateHelpers

/-! ### 1. Geometric Mean Bounds (`\eqref{21}`, `Remark` L796) and Disproofs -/

section GeometricMeanAndDisproofs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Geometric mean modulus bounds `\eqref{21}` for `(α, β)`-normal matrices (`0 < α`):
`|T| ≤ (√α)⁻¹ • (|T| # |T^*|)` and `|T^*| ≤ √β • (|T| # |T^*|)`. -/
theorem eq_21_abs_le_geometricMean {α β : ℝ} {T : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T) :
    CFC.sqrt (Tᴴ * T) ≤
      (Real.sqrt α)⁻¹ • Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) ∧
    CFC.sqrt (T * Tᴴ) ≤
      Real.sqrt β • Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) := by
  have hS := posSemidef_cfc_sqrt_b (Tᴴ * T)
  have hS' := posSemidef_cfc_sqrt_b (T * Tᴴ)
  have ⟨h18_1, h18_2⟩ := theorem_18 hα hT
  refine ⟨?_, ?_⟩
  · have hle :=
      (hS'.smul (inv_nonneg.mpr (Real.sqrt_nonneg α))).le_posSemidefGeometricMean_of_fromBlocks
        (hS.smul (inv_nonneg.mpr (Real.sqrt_nonneg α))) hS.isHermitian h18_1
    have hsm : Matrix.posSemidefGeometricMean ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ))
        ((Real.sqrt α)⁻¹ • CFC.sqrt (Tᴴ * T)) =
        (Real.sqrt α)⁻¹ •
          Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) := by
      rw [hS'.posSemidefGeometricMean_smul hS (inv_nonneg.mpr (Real.sqrt_nonneg α))
          (inv_nonneg.mpr (Real.sqrt_nonneg α)), hS'.posSemidefGeometricMean_comm hS,
        Real.sqrt_mul_self (inv_nonneg.mpr (Real.sqrt_nonneg α))]
    rwa [hsm] at hle
  · have hle :=
      (hS.smul (Real.sqrt_nonneg β)).le_posSemidefGeometricMean_of_fromBlocks
        (hS'.smul (Real.sqrt_nonneg β)) hS'.isHermitian h18_2
    have hsm : Matrix.posSemidefGeometricMean (Real.sqrt β • CFC.sqrt (Tᴴ * T))
        (Real.sqrt β • CFC.sqrt (T * Tᴴ)) =
        Real.sqrt β • Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) := by
      rw [hS.posSemidefGeometricMean_smul hS' (Real.sqrt_nonneg β) (Real.sqrt_nonneg β),
        Real.sqrt_mul_self (Real.sqrt_nonneg β)]
    rwa [hsm] at hle

/-- Operator-monotonicity derivation (`Remark` L796) of the first bound of `\eqref{21}`:
`|T| ≤ α⁻¹ • |T^*|` implies `|T| ≤ (√α)⁻¹ • (|T| # |T^*|)` for `0 < α`. -/
theorem remark_21_loewner_alt {α : ℝ} {T : Matrix n n ℂ} (hα : 0 < α)
    (hle : CFC.sqrt (Tᴴ * T) ≤ α⁻¹ • CFC.sqrt (T * Tᴴ)) :
    CFC.sqrt (Tᴴ * T) ≤
      (Real.sqrt α)⁻¹ • Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) := by
  have hS := posSemidef_cfc_sqrt_b (Tᴴ * T)
  have hS' := posSemidef_cfc_sqrt_b (T * Tᴴ)
  have hmono := hS.posSemidefGeometricMean_mono hS le_rfl hle
  rw [hS.posSemidefGeometricMean_self] at hmono
  have hsm : Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (α⁻¹ • CFC.sqrt (T * Tᴴ)) =
      (Real.sqrt α)⁻¹ • Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) := by
    calc Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (α⁻¹ • CFC.sqrt (T * Tᴴ))
        = Matrix.posSemidefGeometricMean ((1 : ℝ) • CFC.sqrt (Tᴴ * T))
            (α⁻¹ • CFC.sqrt (T * Tᴴ)) := by rw [one_smul]
      _ = Real.sqrt (1 * α⁻¹) •
            Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) :=
          hS.posSemidefGeometricMean_smul hS' zero_le_one (inv_nonneg.mpr hα.le)
      _ = (Real.sqrt α)⁻¹ •
            Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ)) := by
          rw [one_mul, Real.sqrt_inv]
  rwa [hsm] at hmono

private lemma fin3_T1_props :
    let T₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 64], ![1, 0, 0], ![0, 4, 0]]
    let α₁ : ℝ := 1 / 16
    let β₁ : ℝ := 64
    0 < α₁ ∧ α₁ < 1 ∧ 1 < β₁ ∧
      IsAlphaBetaNormal α₁ β₁ T₁ ∧
      IsUnit T₁ ∧ ¬ IsStarNormal T₁ ∧
      CFC.sqrt (T₁ᴴ * T₁) = Matrix.diagonal ![(1 : ℂ), 4, 64] ∧
      CFC.sqrt (T₁ * T₁ᴴ) = Matrix.diagonal ![(64 : ℂ), 1, 4] := by
  intro T₁ α₁ β₁
  have hA2 : T₁ᴴ * T₁ = Matrix.diagonal ![(1 : ℂ), 16, 4096] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.ext_iff] <;> norm_num
  have hB2 : T₁ * T₁ᴴ = Matrix.diagonal ![(4096 : ℂ), 1, 16] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.ext_iff] <;> norm_num
  have hA_psd : (Matrix.diagonal ![(1 : ℂ), 4, 64]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB_psd : (Matrix.diagonal ![(64 : ℂ), 1, 4]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_sq : (Matrix.diagonal ![(1 : ℂ), 4, 64]) ^ 2 = T₁ᴴ * T₁ := by
    rw [hA2, sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hB_sq : (Matrix.diagonal ![(64 : ℂ), 1, 4]) ^ 2 = T₁ * T₁ᴴ := by
    rw [hB2, sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hA_abs : CFC.sqrt (T₁ᴴ * T₁) = Matrix.diagonal ![(1 : ℂ), 4, 64] := by
    rw [← hA_sq, sqrt_sq_eq_self hA_psd]
  have hB_abs : CFC.sqrt (T₁ * T₁ᴴ) = Matrix.diagonal ![(64 : ℂ), 1, 4] := by
    rw [← hB_sq, sqrt_sq_eq_self hB_psd]
  have hAB : IsAlphaBetaNormal α₁ β₁ T₁ := by
    refine isAlphaBetaNormal_iff.mpr ⟨by norm_num [α₁], by norm_num [α₁], by norm_num [β₁], ?_, ?_⟩
    · rw [hA2, hB2, Matrix.le_iff]
      have hsub : Matrix.diagonal ![(4096 : ℂ), 1, 16] -
          (α₁ ^ 2) • Matrix.diagonal ![(1 : ℂ), 16, 4096] =
          Matrix.diagonal
            (fun i : Fin 3 ↦ ((![(4096 - 1 / 256 : ℝ), 15 / 16, 0] i : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [α₁, Complex.real_smul, Complex.ext_iff] <;> norm_num
      rw [hsub]
      refine Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      fin_cases i <;> norm_num
    · rw [hA2, hB2, Matrix.le_iff]
      have hsub : (β₁ ^ 2) • Matrix.diagonal ![(1 : ℂ), 16, 4096] -
          Matrix.diagonal ![(4096 : ℂ), 1, 16] =
          Matrix.diagonal (fun i : Fin 3 ↦ ((![(0 : ℝ), 65535, 16777200] i : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [β₁, Complex.real_smul, Complex.ext_iff] <;> norm_num
      rw [hsub]
      refine Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      fin_cases i <;> norm_num
  have hunit : IsUnit T₁ := by
    let S₁ : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![0, 1, 0], ![0, 0, 1 / 4], ![1 / 64, 0, 0]]
    refine ⟨⟨T₁, S₁, ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [T₁, S₁, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [T₁, S₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hnot_norm : ¬ IsStarNormal T₁ := fun h ↦ by
    have hcomm : T₁ * T₁ᴴ = T₁ᴴ * T₁ := by
      simpa [Matrix.star_eq_conjTranspose] using h.star_comm_self.symm.eq
    rw [hB2, hA2] at hcomm
    have h00 := congrFun (congrFun hcomm 0) 0
    norm_num at h00
  exact ⟨by norm_num [α₁], by norm_num [α₁], by norm_num [β₁], hAB, hunit, hnot_norm,
    hA_abs, hB_abs⟩

/-- Non-vacuity witness for `(α, β)`-normality: on `Fin 3`, `T₁ = [[0,0,64],[1,0,0],[0,4,0]]`
is invertible, non-normal, and `(1/16, 64)`-normal with `0 < 1/16 < 1 < 64`. -/
theorem nonvacuity_alphaBetaNormal :
    let T₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 64], ![1, 0, 0], ![0, 4, 0]]
    let α₁ : ℝ := 1 / 16
    let β₁ : ℝ := 64
    0 < α₁ ∧ α₁ < 1 ∧ 1 < β₁ ∧ IsAlphaBetaNormal α₁ β₁ T₁ ∧ IsUnit T₁ ∧ ¬ IsStarNormal T₁ := by
  have h := fin3_T1_props
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

private lemma fin3_T1_gm :
    let T₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 64], ![1, 0, 0], ![0, 4, 0]]
    Matrix.posSemidefGeometricMean (CFC.sqrt (T₁ᴴ * T₁)) (CFC.sqrt (T₁ * T₁ᴴ)) =
      Matrix.diagonal ![(8 : ℂ), 2, 16] := by
  intro T₁
  have h := fin3_T1_props
  rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
  have ha : ∀ i : Fin 3, 0 ≤ ![(1 : ℝ), 4, 64] i := fun i ↦ by fin_cases i <;> norm_num
  have hb : ∀ i : Fin 3, 0 ≤ ![(64 : ℝ), 1, 4] i := fun i ↦ by fin_cases i <;> norm_num
  have hgm := Matrix.posSemidefGeometricMean_diagonal_ofReal (𝕜 := ℂ) ha hb
  have hs64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs256 : Real.sqrt 256 = 16 := by
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine (by congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp :
    Matrix.posSemidefGeometricMean (Matrix.diagonal ![(1 : ℂ), 4, 64])
      (Matrix.diagonal ![(64 : ℂ), 1, 4]) = _).trans (hgm.trans ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num [hs64, hs4, hs256]

/-- Concrete `Fin 3` counterexample refuting the reverse arithmetic–geometric mean inequality
(`Proposition` L776) on an invertible `(1/16, 64)`-normal matrix. -/
theorem proposition_l776_fin3_counterexample :
    let T₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 64], ![1, 0, 0], ![0, 4, 0]]
    let α₁ : ℝ := 1 / 16
    let β₁ : ℝ := 64
    0 < α₁ ∧ IsAlphaBetaNormal α₁ β₁ T₁ ∧
      ¬ ((1 / 2 : ℝ) • (CFC.sqrt (T₁ᴴ * T₁) + CFC.sqrt (T₁ * T₁ᴴ)) ≤
          min (Real.sqrt α₁)⁻¹ (Real.sqrt β₁) •
            Matrix.posSemidefGeometricMean (CFC.sqrt (T₁ᴴ * T₁)) (CFC.sqrt (T₁ * T₁ᴴ))) := by
  intro T₁ α₁ β₁
  have h := fin3_T1_props
  refine ⟨h.1, h.2.2.2.1, fun hle ↦ ?_⟩
  dsimp only [T₁, α₁, β₁] at hle ⊢
  rw [fin3_T1_gm, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2] at hle
  have hdiag0 := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
  have hsα : (Real.sqrt (1 / 16 : ℝ))⁻¹ = 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hsβ : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmin : min (Real.sqrt (1 / 16 : ℝ))⁻¹ (Real.sqrt 64) = 4 := by
    rw [hsα, hsβ]; norm_num
  rw [hmin] at hdiag0
  have hval : RCLike.re (star (Pi.single (0 : Fin 3) (1 : ℂ)) ⬝ᵥ
      ((4 : ℝ) • Matrix.diagonal ![(8 : ℂ), 2, 16] -
        (1 / 2 : ℝ) • (Matrix.diagonal ![(1 : ℂ), 4, 64] + Matrix.diagonal ![(64 : ℂ), 1, 4])) *ᵥ
        Pi.single 0 1) = -1 / 2 := by
    simp [Matrix.mulVec_single, Complex.real_smul]
    norm_num
  linarith

/-- Standard-Lean-axioms disproof of `Proposition` L776 in `main.tex:776-779`. -/
theorem proposition_l776_disproof :
    ¬ (∀ (n : ℕ) (α β : ℝ) (T : Matrix (Fin n) (Fin n) ℂ),
        0 < α → IsAlphaBetaNormal α β T →
          (1 / 2 : ℝ) • (CFC.sqrt (Tᴴ * T) + CFC.sqrt (T * Tᴴ)) ≤
            min (Real.sqrt α)⁻¹ (Real.sqrt β) •
              Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))) := by
  intro hall
  have h := proposition_l776_fin3_counterexample
  exact h.2.2 (hall 3 (1 / 16) 64 _ h.1 h.2.1)

/-- Standard-Lean-axioms disproof of the first inequality in `\eqref{22}` (`main.tex:786-788`). -/
theorem eq_22_part1_disproof :
    ¬ (∀ (n : ℕ) (α β : ℝ) (T : Matrix (Fin n) (Fin n) ℂ),
        0 < α → IsAlphaBetaNormal α β T →
          CFC.sqrt (T * Tᴴ) ≤
            (Real.sqrt α)⁻¹ •
              Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))) := by
  intro hall
  have h := fin3_T1_props
  have hle := hall 3 (1 / 16) 64 _ h.1 h.2.2.2.1
  rw [fin3_T1_gm, h.2.2.2.2.2.2.2] at hle
  have hdiag0 := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
  have hsα : (Real.sqrt (1 / 16 : ℝ))⁻¹ = 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [hsα] at hdiag0
  have hval : RCLike.re (star (Pi.single (0 : Fin 3) (1 : ℂ)) ⬝ᵥ
      ((4 : ℝ) • Matrix.diagonal ![(8 : ℂ), 2, 16] - Matrix.diagonal ![(64 : ℂ), 1, 4]) *ᵥ
        Pi.single 0 1) = -32 := by
    simp [Matrix.mulVec_single, Complex.real_smul]
    norm_num
  linarith

/-- Standard-Lean-axioms disproof of the second inequality in `\eqref{22}` (`main.tex:786-788`). -/
theorem eq_22_part2_disproof :
    ¬ (∀ (n : ℕ) (α β : ℝ) (T : Matrix (Fin n) (Fin n) ℂ),
        0 < α → IsAlphaBetaNormal α β T →
          CFC.sqrt (Tᴴ * T) ≤
            Real.sqrt β •
              Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))) := by
  intro hall
  let T₂ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1 / 16], ![16, 0, 0], ![0, 1, 0]]
  let α₂ : ℝ := 1 / 256
  let β₂ : ℝ := 16
  have hA2 : T₂ᴴ * T₂ = Matrix.diagonal ![(256 : ℂ), 1, 1 / 256] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.ext_iff] <;> norm_num
  have hB2 : T₂ * T₂ᴴ = Matrix.diagonal ![(1 / 256 : ℂ), 256, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
        Complex.ext_iff] <;> norm_num
  have hA_psd : (Matrix.diagonal ![(16 : ℂ), 1, 1 / 16]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hB_psd : (Matrix.diagonal ![(1 / 16 : ℂ), 16, 1]).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hA_sq : (Matrix.diagonal ![(16 : ℂ), 1, 1 / 16]) ^ 2 = T₂ᴴ * T₂ := by
    rw [hA2, sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hB_sq : (Matrix.diagonal ![(1 / 16 : ℂ), 16, 1]) ^ 2 = T₂ * T₂ᴴ := by
    rw [hB2, sq, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hA_abs : CFC.sqrt (T₂ᴴ * T₂) = Matrix.diagonal ![(16 : ℂ), 1, 1 / 16] := by
    rw [← hA_sq, sqrt_sq_eq_self hA_psd]
  have hB_abs : CFC.sqrt (T₂ * T₂ᴴ) = Matrix.diagonal ![(1 / 16 : ℂ), 16, 1] := by
    rw [← hB_sq, sqrt_sq_eq_self hB_psd]
  have hAB : IsAlphaBetaNormal α₂ β₂ T₂ := by
    refine isAlphaBetaNormal_iff.mpr ⟨by norm_num [α₂], by norm_num [α₂], by norm_num [β₂], ?_, ?_⟩
    · rw [hA2, hB2, Matrix.le_iff]
      have hsub : Matrix.diagonal ![(1 / 256 : ℂ), 256, 1] -
          (α₂ ^ 2) • Matrix.diagonal ![(256 : ℂ), 1, 1 / 256] =
          Matrix.diagonal
            (fun i : Fin 3 ↦ ((![(0 : ℝ), 256 - 1 / 65536, 1 - 1 / 16777216] i : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [α₂, Complex.real_smul, Complex.ext_iff] <;> norm_num
      rw [hsub]
      refine Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      fin_cases i <;> norm_num
    · rw [hA2, hB2, Matrix.le_iff]
      have hsub : (β₂ ^ 2) • Matrix.diagonal ![(256 : ℂ), 1, 1 / 256] -
          Matrix.diagonal ![(1 / 256 : ℂ), 256, 1] =
          Matrix.diagonal (fun i : Fin 3 ↦ ((![(65536 - 1 / 256 : ℝ), 0, 0] i : ℝ) : ℂ)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [β₂, Complex.real_smul, Complex.ext_iff] <;> norm_num
      rw [hsub]
      refine Matrix.PosSemidef.diagonal fun i ↦ Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      fin_cases i <;> norm_num
  have hgm : Matrix.posSemidefGeometricMean (CFC.sqrt (T₂ᴴ * T₂)) (CFC.sqrt (T₂ * T₂ᴴ)) =
      Matrix.diagonal ![(1 : ℂ), 4, 1 / 4] := by
    rw [hA_abs, hB_abs]
    have ha : ∀ i : Fin 3, 0 ≤ ![(16 : ℝ), 1, 1 / 16] i := fun i ↦ by fin_cases i <;> norm_num
    have hb : ∀ i : Fin 3, 0 ≤ ![(1 / 16 : ℝ), 16, 1] i := fun i ↦ by fin_cases i <;> norm_num
    have hgm0 := Matrix.posSemidefGeometricMean_diagonal_ofReal (𝕜 := ℂ) ha hb
    have hs16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs16' : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine (by congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp :
      Matrix.posSemidefGeometricMean (Matrix.diagonal ![(16 : ℂ), 1, 1 / 16])
        (Matrix.diagonal ![(1 / 16 : ℂ), 16, 1]) = _).trans (hgm0.trans ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num [hs16, hs16']
  have hle := hall 3 α₂ β₂ T₂ (by norm_num [α₂]) hAB
  rw [hgm, hA_abs] at hle
  have hdiag0 := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (Pi.single 0 1)
  have hsβ : Real.sqrt β₂ = 4 := by
    rw [show β₂ = 4 ^ 2 by norm_num [β₂], Real.sqrt_sq (by norm_num)]
  rw [hsβ] at hdiag0
  have hval : RCLike.re (star (Pi.single (0 : Fin 3) (1 : ℂ)) ⬝ᵥ
      ((4 : ℝ) • Matrix.diagonal ![(1 : ℂ), 4, 1 / 4] -
        Matrix.diagonal ![(16 : ℂ), 1, 1 / 16]) *ᵥ Pi.single 0 1) = -12 := by
    simp [Matrix.mulVec_single, Complex.real_smul]
    norm_num
  linarith

end GeometricMeanAndDisproofs

/-! ### 2. Positive Linear Map Bounds (`Theorem` L811) -/

section PositiveLinearMaps

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Positive linear map modulus bounds (`Theorem` L811): for `(α, β)`-normal `T` (`0 < α`),
a positive linear map `Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ`, and unitary polar factor
`Φ T = U * |Φ T|`, `|Φ T| ≤ (√α)⁻¹ • (Φ |T^*| # Uᴴ Φ |T^*| U)` and
`|Φ T| ≤ √β • (Φ |T| # Uᴴ Φ |T| U)`. -/
theorem theorem_positiveLinearMap_alphaBetaNormal {α β : ℝ} {T U : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T)
    (Φ : Matrix n n ℂ →ₚ[ℂ] Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (hΦT : Φ T = U * CFC.sqrt ((Φ T)ᴴ * Φ T)) :
    CFC.sqrt ((Φ T)ᴴ * Φ T) ≤ (Real.sqrt α)⁻¹ • Matrix.posSemidefGeometricMean
      (Φ (CFC.sqrt (T * Tᴴ))) (Uᴴ * Φ (CFC.sqrt (T * Tᴴ)) * U) ∧
    CFC.sqrt ((Φ T)ᴴ * Φ T) ≤ Real.sqrt β • Matrix.posSemidefGeometricMean
      (Φ (CFC.sqrt (Tᴴ * T))) (Uᴴ * Φ (CFC.sqrt (Tᴴ * T)) * U) := by
  have ⟨h11_1, h11_2⟩ := eq_11_fromBlocks_alphaBetaNormal hα hT
  have hΦ1 := positiveLinearMap_fromBlocks_posSemidef_of_eq h11_1 Φ
  have hΦ2 := positiveLinearMap_fromBlocks_posSemidef_of_eq h11_2 Φ
  have hΦS'_psd : (Φ (CFC.sqrt (T * Tᴴ))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg (CFC.sqrt_nonneg _))
  have hΦS_psd : (Φ (CFC.sqrt (Tᴴ * T))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (Φ.map_nonneg (CFC.sqrt_nonneg _))
  have hUΦS' : (Uᴴ * Φ (CFC.sqrt (T * Tᴴ)) * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hΦS'_psd.conjTranspose_mul_mul_same U
  have hUΦS : (Uᴴ * Φ (CFC.sqrt (Tᴴ * T)) * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hΦS_psd.conjTranspose_mul_mul_same U
  have hsm1 : Φ ((Real.sqrt α)⁻¹ • CFC.sqrt (T * Tᴴ)) =
      (Real.sqrt α)⁻¹ • Φ (CFC.sqrt (T * Tᴴ)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hsm2 : Φ (Real.sqrt β • CFC.sqrt (Tᴴ * T)) = Real.sqrt β • Φ (CFC.sqrt (Tᴴ * T)) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
      ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have ⟨_, _, hβ1, _, _⟩ := isAlphaBetaNormal_iff.mp hT
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  refine ⟨?_, ?_⟩
  · have h5 := (theorem_5_repaired_half hΦ1 hU hΦT).1
    rw [hsm1, Matrix.mul_smul, Matrix.smul_mul, hΦS'_psd.posSemidefGeometricMean_smul hUΦS'
      (inv_nonneg.mpr (Real.sqrt_nonneg α)) (inv_nonneg.mpr (Real.sqrt_nonneg α)),
      Real.sqrt_mul_self (inv_nonneg.mpr (Real.sqrt_nonneg α))] at h5
    exact h5
  · have h5 := (theorem_5_repaired_half hΦ2 hU hΦT).1
    rw [hsm2, Matrix.mul_smul, Matrix.smul_mul, hΦS_psd.posSemidefGeometricMean_smul hUΦS
      (Real.sqrt_nonneg β) (Real.sqrt_nonneg β), Real.sqrt_mul_self (Real.sqrt_nonneg β)] at h5
    exact h5

end PositiveLinearMaps

/-! ### 3. Norm-Square Reverse Bounds (`Theorem \ref{24}` & `Remark` L866) -/

section Theorem24AndRemark

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Geometric-mean norm bound: for positive semidefinite matrices `A, B`,
`‖A # B‖ ≤ ‖CFC.sqrt A * CFC.sqrt B‖`. -/
theorem l2_opNorm_posSemidefGeometricMean_le_norm_sqrt_mul {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖Matrix.posSemidefGeometricMean A B‖ ≤ ‖CFC.sqrt A * CFC.sqrt B‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim (Matrix.posSemidefGeometricMean A B) 0]
  · obtain ⟨W, hW, hW_eq⟩ := hA.exists_unitary_posSemidefGeometricMean_eq hB
    have hG_sa : IsSelfAdjoint (Matrix.posSemidefGeometricMean A B) :=
      (Matrix.isHermitian_posSemidefGeometricMean A B).isSelfAdjoint
    have hspec_eq : (‖Matrix.posSemidefGeometricMean A B‖₊ : ENNReal) =
        spectralRadius ℂ (Matrix.posSemidefGeometricMean A B) :=
      hG_sa.spectralRadius_eq_nnNorm.symm
    have hcomm : spectralRadius ℂ (CFC.sqrt A * W * CFC.sqrt B) =
        spectralRadius ℂ (W * (CFC.sqrt B * CFC.sqrt A)) := by
      have heq1 : CFC.sqrt A * W * CFC.sqrt B = CFC.sqrt A * (W * CFC.sqrt B) :=
        Matrix.mul_assoc _ _ _
      rw [heq1, spectralRadius_mul_comm, ← Matrix.mul_assoc]
    have hle : (‖Matrix.posSemidefGeometricMean A B‖₊ : ENNReal) ≤
        (‖W * (CFC.sqrt B * CFC.sqrt A)‖₊ : ENNReal) := by
      rw [hspec_eq, hW_eq, hcomm]
      exact spectralRadius_le_nnNorm _
    have hnorm : ‖Matrix.posSemidefGeometricMean A B‖ ≤ ‖W * (CFC.sqrt B * CFC.sqrt A)‖ := by
      exact_mod_cast ENNReal.coe_le_coe.mp hle
    have hBA : (CFC.sqrt B * CFC.sqrt A) = (CFC.sqrt A * CFC.sqrt B)ᴴ := by
      rw [Matrix.conjTranspose_mul, (isHermitian_cfc_sqrt_b A).eq, (isHermitian_cfc_sqrt_b B).eq]
    rw [l2_opNorm_unitary_mul hW, hBA, Matrix.l2_opNorm_conjTranspose] at hnorm
    exact hnorm

/-- Bhatia–Cordes norm bound (`[4, Theorem IX.2.1]`): for positive semidefinite `A, B`,
`‖CFC.sqrt A * CFC.sqrt B‖ ≤ Real.sqrt ‖A * B‖`. -/
theorem bhatia_norm_sqrt_mul_sqrt_le {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A * CFC.sqrt B‖ ≤ Real.sqrt ‖A * B‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp [Subsingleton.elim (CFC.sqrt A * CFC.sqrt B) 0]
  · have hcord := CStarAlgebra.norm_rpow_mul_rpow_le hA.nonneg hB.nonneg
      (p := 1 / 2) ⟨by norm_num, by norm_num⟩
    simpa only [← CFC.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] using hcord

private lemma l2_opNorm_le_mul_sqrt_norm_mul_of_fromBlocks {A B X : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hX : X.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hblk : (Matrix.fromBlocks (c • A) X X (c • B)).PosSemidef) :
    ‖X‖ ≤ c * Real.sqrt ‖A * B‖ := by
  rcases isEmpty_or_nonempty n with hE | hNE
  · rw [Subsingleton.elim X 0, norm_zero]; positivity
  · have hblk' : (Matrix.fromBlocks (c • A) Xᴴ X (c • B)).PosSemidef := by
      simpa only [hX.isHermitian.eq] using hblk
    obtain ⟨K, hK, hK_eq⟩ := (fromBlocks_posSemidef_iff_exists_contraction
      (hA.smul hc.le) (hB.smul hc.le)).mp hblk'
    have hsqrt_A : CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A :=
      cfc_sqrt_smul_of_nonneg_b hc.le hA
    have hsqrt_B : CFC.sqrt (c • B) = Real.sqrt c • CFC.sqrt B :=
      cfc_sqrt_smul_of_nonneg_b hc.le hB
    have hfac : X = c • (CFC.sqrt B * K * CFC.sqrt A) := by
      conv_lhs =>
        rw [hK_eq, hsqrt_A, hsqrt_B, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Real.mul_self_sqrt hc.le]
    have hprod_sa : IsSelfAdjoint (CFC.sqrt B * K * CFC.sqrt A) := by
      have heq : c⁻¹ • X = CFC.sqrt B * K * CFC.sqrt A := by
        conv_lhs => rw [hfac, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      rw [← heq]
      exact (hX.isHermitian.smul (star_trivial c⁻¹)).isSelfAdjoint
    have hspec_eq : (‖CFC.sqrt B * K * CFC.sqrt A‖₊ : ENNReal) =
        spectralRadius ℂ (CFC.sqrt B * K * CFC.sqrt A) :=
      hprod_sa.spectralRadius_eq_nnNorm.symm
    have hcomm : spectralRadius ℂ (CFC.sqrt B * K * CFC.sqrt A) =
        spectralRadius ℂ (K * (CFC.sqrt A * CFC.sqrt B)) := by
      rw [Matrix.mul_assoc (CFC.sqrt B), spectralRadius_mul_comm, ← Matrix.mul_assoc]
    have hle_spec : (‖CFC.sqrt B * K * CFC.sqrt A‖₊ : ENNReal) ≤
        (‖K * (CFC.sqrt A * CFC.sqrt B)‖₊ : ENNReal) := by
      rw [hspec_eq, hcomm]
      exact spectralRadius_le_nnNorm _
    have h1 : ‖CFC.sqrt B * K * CFC.sqrt A‖ ≤ ‖K * (CFC.sqrt A * CFC.sqrt B)‖ := by
      exact_mod_cast ENNReal.coe_le_coe.mp hle_spec
    have h2 : ‖K * (CFC.sqrt A * CFC.sqrt B)‖ ≤ ‖K‖ * ‖CFC.sqrt A * CFC.sqrt B‖ :=
      norm_mul_le _ _
    have h3 : ‖K‖ * ‖CFC.sqrt A * CFC.sqrt B‖ ≤ ‖CFC.sqrt A * CFC.sqrt B‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    have hnorm_prod : ‖CFC.sqrt B * K * CFC.sqrt A‖ ≤ Real.sqrt ‖A * B‖ :=
      h1.trans (h2.trans (h3.trans (bhatia_norm_sqrt_mul_sqrt_le hA hB)))
    nth_rw 1 [hfac]
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left hnorm_prod hc.le

/-- First inequality of `Theorem \ref{24}`: if `T` is `(α, β)`-normal with `0 < α`, then
`‖T‖^2 ≤ α⁻¹ * ‖T^2‖`. -/
theorem theorem_24_first {α β : ℝ} {T : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T) :
    ‖T‖ ^ 2 ≤ α⁻¹ * ‖T ^ 2‖ := by
  have hS := posSemidef_cfc_sqrt_b (Tᴴ * T)
  have hS' := posSemidef_cfc_sqrt_b (T * Tᴴ)
  have hnorm_T := l2_opNorm_le_mul_sqrt_norm_mul_of_fromBlocks hS' hS hS
    (inv_pos.mpr (Real.sqrt_pos.mpr hα)) (theorem_18 hα hT).1
  have h5 : ‖CFC.sqrt (T * Tᴴ) * CFC.sqrt (Tᴴ * T)‖ = ‖T ^ 2‖ := by
    have hconj : CFC.sqrt (T * Tᴴ) * CFC.sqrt (Tᴴ * T) =
        (CFC.sqrt (Tᴴ * T) * CFC.sqrt (T * Tᴴ))ᴴ := by
      rw [Matrix.conjTranspose_mul, hS.isHermitian.eq, hS'.isHermitian.eq]
    rw [hconj, Matrix.l2_opNorm_conjTranspose, norm_abs_mul_abs_conjTranspose_eq_norm_sq]
  rw [l2_opNorm_cfc_sqrt_abs_b, h5] at hnorm_T
  have hsq := pow_le_pow_left₀ (norm_nonneg T) hnorm_T 2
  rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, Real.sq_sqrt (norm_nonneg (T ^ 2))] at hsq
  exact hsq

/-- Second inequality of `Theorem \ref{24}`: if `T` is `(α, β)`-normal, then
`‖T‖^2 ≤ β * ‖T^2‖`. -/
theorem theorem_24_second {α β : ℝ} {T : Matrix n n ℂ}
    (hT : IsAlphaBetaNormal α β T) :
    ‖T‖ ^ 2 ≤ β * ‖T ^ 2‖ := by
  have hS := posSemidef_cfc_sqrt_b (Tᴴ * T)
  have hS' := posSemidef_cfc_sqrt_b (T * Tᴴ)
  have ⟨_, _, hβ1, _, _⟩ := isAlphaBetaNormal_iff.mp hT
  have hβ0 : 0 ≤ β := zero_le_one.trans hβ1
  have hnorm_T := l2_opNorm_le_mul_sqrt_norm_mul_of_fromBlocks hS hS' hS'
    (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hβ1)) (theorem_18_second hT)
  rw [l2_opNorm_cfc_sqrt_abs_conjTranspose_b, norm_abs_mul_abs_conjTranspose_eq_norm_sq] at hnorm_T
  have hsq := pow_le_pow_left₀ (norm_nonneg T) hnorm_T 2
  rw [mul_pow, Real.sq_sqrt hβ0, Real.sq_sqrt (norm_nonneg (T ^ 2))] at hsq
  exact hsq

/-- Reverse norm-square bounds (`Theorem \ref{24}`): for `(α, β)`-normal `T` (`0 < α`),
`‖T‖^2 ≤ α⁻¹ * ‖T^2‖`, `‖T‖^2 ≤ β * ‖T^2‖`, and `‖T‖^2 ≤ min α⁻¹ β * ‖T^2‖`. -/
theorem theorem_24 {α β : ℝ} {T : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T) :
    ‖T‖ ^ 2 ≤ α⁻¹ * ‖T ^ 2‖ ∧ ‖T‖ ^ 2 ≤ β * ‖T ^ 2‖ ∧ ‖T‖ ^ 2 ≤ min α⁻¹ β * ‖T ^ 2‖ := by
  have h1 := theorem_24_first hα hT
  have h2 := theorem_24_second hT
  refine ⟨h1, h2, ?_⟩
  rw [min_mul_of_nonneg _ _ (norm_nonneg (T ^ 2))]
  exact le_min h1 h2

/-- Alternate proof (`Remark` L866) of `‖T‖^2 ≤ α⁻¹ * ‖T^2‖` via `\eqref{21}`, the geometric-mean
norm bound, and Cordes' inequality. -/
theorem remark_24_alt {α β : ℝ} {T : Matrix n n ℂ}
    (hα : 0 < α) (hT : IsAlphaBetaNormal α β T) :
    ‖T‖ ^ 2 ≤ α⁻¹ * ‖T ^ 2‖ := by
  have hS := posSemidef_cfc_sqrt_b (Tᴴ * T)
  have hS' := posSemidef_cfc_sqrt_b (T * Tᴴ)
  have h21 := (eq_21_abs_le_geometricMean hα hT).1
  have hnorm1 : ‖CFC.sqrt (Tᴴ * T)‖ ≤
      ‖(Real.sqrt α)⁻¹ •
        Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))‖ :=
    l2_opNorm_le_of_le hS h21
  rw [l2_opNorm_cfc_sqrt_abs_b, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α))] at hnorm1
  have hnorm2 : ‖Matrix.posSemidefGeometricMean (CFC.sqrt (Tᴴ * T)) (CFC.sqrt (T * Tᴴ))‖ ≤
      ‖CFC.sqrt (CFC.sqrt (Tᴴ * T)) * CFC.sqrt (CFC.sqrt (T * Tᴴ))‖ :=
    l2_opNorm_posSemidefGeometricMean_le_norm_sqrt_mul hS hS'
  have hnorm3 : ‖CFC.sqrt (CFC.sqrt (Tᴴ * T)) * CFC.sqrt (CFC.sqrt (T * Tᴴ))‖ ≤
      Real.sqrt ‖CFC.sqrt (Tᴴ * T) * CFC.sqrt (T * Tᴴ)‖ :=
    bhatia_norm_sqrt_mul_sqrt_le hS hS'
  rw [norm_abs_mul_abs_conjTranspose_eq_norm_sq] at hnorm3
  have hnorm : ‖T‖ ≤ (Real.sqrt α)⁻¹ * Real.sqrt ‖T ^ 2‖ :=
    hnorm1.trans (mul_le_mul_of_nonneg_left (hnorm2.trans hnorm3)
      (inv_nonneg.mpr (Real.sqrt_nonneg α)))
  have hsq := pow_le_pow_left₀ (norm_nonneg T) hnorm 2
  rw [mul_pow, inv_pow, Real.sq_sqrt hα.le, Real.sq_sqrt (norm_nonneg (T ^ 2))] at hsq
  exact hsq

end Theorem24AndRemark

end Papers.arxiv_2212_08288
