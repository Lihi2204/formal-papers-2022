module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130v1, https://arxiv.org/abs/2210.09130v1, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2210_09130.StripOperators

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Mode Matrix Entries, `L²`-Self-Adjointness, and `2 × 2` Coupling Solver

Mode matrix elements `m₁^{j,k}, m₂^{j,k}` of the strip operators (Lemma 4.3), the mode
inner-product expansion of `G`, `L²`-self-adjointness of `G`, and the `2 × 2` coupling matrix `M`
with uniform determinant lower bound `d_m ≥ 3 / (4π²)`, explicit inverse `M⁻¹`, and uniform
Euclidean norm bound under standard Lean axioms, formalizing Section 4 of `arXiv:2210.09130v1`.

## Main declarations

* Mode matrix entries & `L²` self-adjointness: `Papers.arxiv_2210_09130.circleOpG1`,
  `Papers.arxiv_2210_09130.circleOpG2`, `Papers.arxiv_2210_09130.matrixEntryM1`,
  `Papers.arxiv_2210_09130.matrixEntryM2`, `Papers.arxiv_2210_09130.matrixEntry_properties`,
  `Papers.arxiv_2210_09130.inner_psiMode_stripOpG`,
  `Papers.arxiv_2210_09130.isSelfAdjoint_stripOpG_zero`.
* `2 × 2` coupling matrix & solver: `Papers.arxiv_2210_09130.couplingMatrix`,
  `Papers.arxiv_2210_09130.couplingDet`, `Papers.arxiv_2210_09130.couplingMatrixInv`,
  `Papers.arxiv_2210_09130.solveCouplingSystem`,
  `Papers.arxiv_2210_09130.norm_sq_solveCouplingSystem_le`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 1 (`L²`
  self-adjointness of `G`), Section 4 Lemma 4.3 (Eqs. (4.5)–(4.7)),
  and Steps 1–3 (Eqs. (4.23)–(4.24)).
-/

public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2210_09130

/-! ### 1. Mode Matrix Elements `m₁^{j,k}, m₂^{j,k}` (Lemma 4.3) and `L²`-Self-Adjointness -/

/-- One-dimensional horizontal mean-removal action `(2π)⁻¹ φ(x) - (2π)⁻² ∫_𝕋 φ(x') dx'`
(Eq. (1.9) specialized to functions of `x`). -/
def circleOpG1 (φ : Circle2Pi → ℂ) (x : Circle2Pi) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * φ x -
    (1 / (2 * Real.pi) ^ 2 : ℂ) * ∫ x' : Circle2Pi, φ x' ∂circleLebesgueMeasure

theorem circleOpG1_def (φ : Circle2Pi → ℂ) (x : Circle2Pi) :
    circleOpG1 φ x = (1 / (2 * Real.pi) : ℂ) * φ x -
      (1 / (2 * Real.pi) ^ 2 : ℂ) * ∫ x' : Circle2Pi, φ x' ∂circleLebesgueMeasure := by rfl

/-- One-dimensional vertical mean-removal action `(2π)⁻¹ φ(y) - (2π)⁻² ∫_𝕋 φ(y') dy'`
(Eq. (1.10) specialized to functions of `y`). -/
def circleOpG2 (φ : Circle2Pi → ℂ) (y : Circle2Pi) : ℂ := circleOpG1 φ y

theorem circleOpG2_def (φ : Circle2Pi → ℂ) (y : Circle2Pi) :
    circleOpG2 φ y = (1 / (2 * Real.pi) : ℂ) * φ y -
      (1 / (2 * Real.pi) ^ 2 : ℂ) * ∫ y' : Circle2Pi, φ y' ∂circleLebesgueMeasure := by rfl

/-- Matrix entry `m₁^{j,k} := (G₁(e^{i j x}))^(k)` (Eq. (4.5)). -/
def matrixEntryM1 (j k : ℤ) : ℂ := fourierCoeff (circleOpG1 (fun x ↦ fourier j x)) k

theorem matrixEntryM1_def (j k : ℤ) :
    matrixEntryM1 j k = fourierCoeff (circleOpG1 (fun x ↦ fourier j x)) k := by rfl

/-- Matrix entry `m₂^{j,k} := (G₂(e^{i j y}))^(k)` (Eq. (4.6)). -/
def matrixEntryM2 (j k : ℤ) : ℂ := fourierCoeff (circleOpG2 (fun y ↦ fourier j y)) k

theorem matrixEntryM2_def (j k : ℤ) :
    matrixEntryM2 j k = fourierCoeff (circleOpG2 (fun y ↦ fourier j y)) k := by rfl

theorem matrixEntryM2_eq_matrixEntryM1 (j k : ℤ) : matrixEntryM2 j k = matrixEntryM1 j k := by rfl

/-- Explicit closed-form formula for `matrixEntryM1 j k` across all `j, k ∈ ℤ`. -/
theorem matrixEntryM1_eq_ite (j k : ℤ) :
    matrixEntryM1 j k = if j ≠ 0 ∧ k = j then (1 / (2 * Real.pi) : ℂ) else 0 := by
  rw [matrixEntryM1_def, fourierCoeff_circle2Pi_eq_integral]
  have hint_j : ∫ x' : Circle2Pi, (fourier j x' : ℂ) ∂circleLebesgueMeasure =
      if j = 0 then (2 * Real.pi : ℂ) else 0 := by
    rw [integral_circleLebesgueMeasure]
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := 2 * Real.pi)) 0 j
    rw [ContinuousMap.inner_toLp] at horth
    rw [show ∫ x' : Circle2Pi, (fourier j x' : ℂ) ∂AddCircle.haarAddCircle =
      if j = 0 then (1 : ℂ) else 0 by simpa [fourier_zero, eq_comm] using horth, Complex.real_smul]
    split_ifs <;> simp
  have hfn : (fun x : Circle2Pi ↦ fourier (-k) x * circleOpG1 (fun x' ↦ fourier j x') x) =
      fun x ↦ (1 / (2 * Real.pi) : ℂ) *
        (if j = 0 then 0 else fourier (j - k) x) := by
    ext x; rw [circleOpG1_def, hint_j]
    by_cases hj : j = 0
    · subst hj
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      simp only [↓reduceIte, fourier_zero]; field_simp; ring
    · simp only [hj, ↓reduceIte, mul_zero, sub_zero, mul_left_comm (fourier (-k) x),
        ← fourier_add, show -k + j = j - k by ring]
  rw [hfn, integral_const_mul, ← mul_assoc]
  by_cases hj : j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte, Ne, not_false_eq_true, true_and]
    rw [integral_circleLebesgueMeasure]
    have horth := orthonormal_iff_ite.1 (orthonormal_fourier (T := 2 * Real.pi)) 0 (j - k)
    rw [ContinuousMap.inner_toLp] at horth
    have hkj : (0 = j - k) ↔ (k = j) :=
      ⟨fun h ↦ (sub_eq_zero.1 h.symm).symm, fun h ↦ by rw [h, sub_self]⟩
    rw [show ∫ x : Circle2Pi, (fourier (j - k) x : ℂ) ∂AddCircle.haarAddCircle =
      if k = j then (1 : ℂ) else 0 by simpa [fourier_zero, hkj] using horth, Complex.real_smul]
    by_cases h : k = j
    · simp only [h, ↓reduceIte]
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp
    · simp [h]

theorem matrixEntryM2_eq_ite (j k : ℤ) :
    matrixEntryM2 j k = if j ≠ 0 ∧ k = j then (1 / (2 * Real.pi) : ℂ) else 0 :=
  matrixEntryM1_eq_ite j k

/-- Lemma 4.3 (parts (i)–(iv) and Eq. (4.7)): complete evaluation
of the mode matrix entries `m₁^{j,k}` and `m₂^{j,k}` for all `j, k ∈ ℤ`. -/
theorem matrixEntry_properties :
    (∀ j : ℤ, matrixEntryM1 j 0 = 0 ∧ matrixEntryM2 j 0 = 0) ∧
    (∀ k : ℤ, matrixEntryM1 0 k = 0 ∧ matrixEntryM2 0 k = 0) ∧
    (matrixEntryM1 0 0 = 0 ∧ matrixEntryM2 0 0 = 0) ∧
    (∀ j k : ℤ, j ≠ 0 → k ≠ 0 →
      matrixEntryM1 j k = (if j = k then (1 / (2 * Real.pi) : ℂ) else 0) ∧
      matrixEntryM2 j k = (if j = k then (1 / (2 * Real.pi) : ℂ) else 0)) := by
  refine ⟨fun j ↦ ?_, fun k ↦ ?_, ?_, fun j k hj _hk ↦ ?_⟩
  · rw [matrixEntryM1_eq_ite, matrixEntryM2_eq_ite]; by_cases hj : j = 0 <;> simp [hj, Ne.symm]
  · rw [matrixEntryM1_eq_ite, matrixEntryM2_eq_ite]; simp
  · rw [matrixEntryM1_eq_ite, matrixEntryM2_eq_ite]; simp
  · rw [matrixEntryM1_eq_ite, matrixEntryM2_eq_ite]
    by_cases hjk : j = k
    · subst hjk; simp [hj]
    · simp [hj, hjk, Ne.symm hjk]

/-- Mode inner-product identity
`(G(ψ_j), ψ_k)_{L²} = ĝ₂(k₂ - j₂) m₁^{j₁, k₁} + ĝ₁(k₁ - j₁) m₂^{j₂, k₂}`
from Step 1 of the proof of Theorem 1.1. -/
theorem inner_psiMode_stripOpG {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (j k : ℤ × ℤ) :
    ⟪psiMode 0 k, stripOpG hg₁ hg₂ 0 (psiMode 0 j)⟫_ℂ =
      fourierCoeff (fun y ↦ (g₂ y : ℂ)) (k.2 - j.2) * matrixEntryM1 j.1 k.1 +
        fourierCoeff (fun x ↦ (g₁ x : ℂ)) (k.1 - j.1) * matrixEntryM2 j.2 k.2 := by
  rw [inner_psiMode_zero_left, stripOpG_coeff, matrixEntryM1_eq_ite, matrixEntryM2_eq_ite, mul_add]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  congr 1
  · by_cases hk1 : k.1 = 0
    · simp only [hk1, ↓reduceIte]
      split_ifs with hcond
      · exact (hcond.1 hcond.2.symm).elim
      · simp
    · simp only [hk1, ↓reduceIte]
      rw [tsum_eq_single (k.2 - j.2) fun m hm ↦ ?_]
      · rw [psiMode_coeff, sub_sub_cancel]
        by_cases hj1 : j.1 = k.1
        · have hpair : (k.1, j.2) = j := Prod.ext hj1.symm rfl
          rw [ite_eq_left_of_eq_true _ _ (eq_true hpair),
            ite_eq_left_of_eq_true _ _ (eq_true (⟨hj1 ▸ hk1, hj1.symm⟩ : j.1 ≠ 0 ∧ k.1 = j.1))]
          field_simp
        · have hcond : ¬ (j.1 ≠ 0 ∧ k.1 = j.1) := fun ⟨_, heq⟩ ↦ hj1 heq.symm
          have hne : (k.1, j.2) ≠ j := fun h ↦ hj1 (Prod.ext_iff.1 h).1.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          simp
      · have hne : (k.1, k.2 - m) ≠ j := fun h ↦ hm (by have := (Prod.ext_iff.1 h).2; omega)
        simp [hne]
  · by_cases hk2 : k.2 = 0
    · simp only [hk2, ↓reduceIte]
      split_ifs with hcond
      · exact (hcond.1 hcond.2.symm).elim
      · simp
    · simp only [hk2, ↓reduceIte]
      rw [tsum_eq_single (k.1 - j.1) fun m hm ↦ ?_]
      · rw [psiMode_coeff, sub_sub_cancel]
        by_cases hj2 : j.2 = k.2
        · have hpair : (j.1, k.2) = j := Prod.ext rfl hj2.symm
          rw [ite_eq_left_of_eq_true _ _ (eq_true hpair),
            ite_eq_left_of_eq_true _ _ (eq_true (⟨hj2 ▸ hk2, hj2.symm⟩ : j.2 ≠ 0 ∧ k.2 = j.2))]
          field_simp
        · have hcond : ¬ (j.2 ≠ 0 ∧ k.2 = j.2) := fun ⟨_, heq⟩ ↦ hj2 heq.symm
          have hne : (j.1, k.2) ≠ j := fun h ↦ hj2 (Prod.ext_iff.1 h).2.symm
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne),
            ite_eq_right_of_eq_false _ _ (eq_false hcond)]
          simp
      · have hne : (k.1 - m, k.2) ≠ j := fun h ↦ hm (by have := (Prod.ext_iff.1 h).1; omega)
        simp [hne]

private theorem conj_matrixEntryM1 (a b : ℤ) :
    starRingEnd ℂ (matrixEntryM1 b a) = matrixEntryM1 a b := by
  rw [matrixEntryM1_eq_ite, matrixEntryM1_eq_ite]
  by_cases h : a ≠ 0 ∧ b = a
  · rcases h with ⟨ha, rfl⟩
    simp [ha, one_div, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  · have h' : ¬ (b ≠ 0 ∧ a = b) := fun ⟨hb, hab⟩ ↦ h ⟨hab ▸ hb, hab.symm⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'),
      ite_eq_right_of_eq_false _ _ (eq_false h), map_zero]

/-- `G` is self-adjoint as a bounded linear operator on `L_p^2(𝕋²)` (`TorusSobolev2 0`). -/
theorem isSelfAdjoint_stripOpG_zero {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) : IsSelfAdjoint (stripOpG hg₁ hg₂ 0) := by
  change (stripOpG hg₁ hg₂ 0).adjoint = stripOpG hg₁ hg₂ 0
  have hpsi (j : ℤ × ℤ) :
      (stripOpG hg₁ hg₂ 0).adjoint (psiMode 0 j) =
        stripOpG hg₁ hg₂ 0 (psiMode 0 j) := by
    ext k
    refine mul_left_cancel₀ (a := (2 * Real.pi : ℂ)) (by exact_mod_cast Real.two_pi_pos.ne') ?_
    rw [← inner_psiMode_zero_left, ← inner_psiMode_zero_left,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_psiMode_stripOpG,
      inner_psiMode_stripOpG, map_add, map_mul, map_mul, matrixEntryM2_eq_matrixEntryM1,
      matrixEntryM2_eq_matrixEntryM1, conj_matrixEntryM1, conj_matrixEntryM1,
      ← fourierCoeff_ofReal_neg g₂, ← fourierCoeff_ofReal_neg g₁, neg_sub, neg_sub]
  refine continuousLinearMap_ext_single fun j c ↦ ?_
  have hs_eq : single 0 j c = ((2 * Real.pi : ℂ) * c) • psiMode 0 j := by
    rw [psiMode_def, single_smul_eq]; congr 1
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp
  rw [hs_eq, map_smul, map_smul, hpsi j]

/-! ### 2. Coupled `2 × 2` Mode Matrix `M`, Inverse `M⁻¹`, and Uniform Norm Bound -/

/-- The `2 × 2` coupling matrix `M = [[1/π, ĝ(2m)], [ĝ(-2m), 1/π]]` from Step 2 of Theorem 1.1. -/
def couplingMatrix (g : Circle2Pi → ℝ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / Real.pi : ℂ), fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m)],
    ![fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)), (1 / Real.pi : ℂ)]]

theorem couplingMatrix_def (g : Circle2Pi → ℝ) (m : ℤ) :
    couplingMatrix g m =
      Matrix.of ![![(1 / Real.pi : ℂ), fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m)],
        ![fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)), (1 / Real.pi : ℂ)]] := by rfl

/-- Real determinant `d_m := 1 / π² - ‖ĝ(2m)‖²` of `couplingMatrix g m`. -/
def couplingDet (g : Circle2Pi → ℝ) (m : ℤ) : ℝ :=
  1 / Real.pi ^ 2 - ‖fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m)‖ ^ 2

theorem couplingDet_def (g : Circle2Pi → ℝ) (m : ℤ) :
    couplingDet g m = 1 / Real.pi ^ 2 - ‖fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m)‖ ^ 2 := by rfl

/-- Uniform determinant lower bound `d_m ≥ 3 / (4π²)` for all `m ∈ ℤ`. -/
theorem three_div_four_pi_sq_le_couplingDet {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ) :
    3 / (4 * Real.pi ^ 2) ≤ couplingDet g m := by
  rw [couplingDet_def]
  have hsq : ‖fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m)‖ ^ 2 ≤ (1 / (2 * Real.pi)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hg.norm_fourierCoeff_le (2 * m)) 2
  have hid : 1 / Real.pi ^ 2 - (1 / (2 * Real.pi)) ^ 2 = 3 / (4 * Real.pi ^ 2) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  linarith

theorem couplingDet_pos {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ) :
    0 < couplingDet g m :=
  (by positivity : 0 < 3 / (4 * Real.pi ^ 2)).trans_le (three_div_four_pi_sq_le_couplingDet hg m)

private theorem fourierCoeff_mul_neg_eq (g : Circle2Pi → ℝ) (m : ℤ) :
    fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) *
      fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) =
      ((1 / Real.pi ^ 2 - couplingDet g m : ℝ) : ℂ) := by
  rw [fourierCoeff_ofReal_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, couplingDet_def]
  push_cast; ring

theorem det_couplingMatrix (g : Circle2Pi → ℝ) (m : ℤ) :
    (couplingMatrix g m).det = (couplingDet g m : ℂ) := by
  rw [couplingMatrix_def, Matrix.det_fin_two_of, fourierCoeff_mul_neg_eq, one_div_mul_one_div, ← sq]
  push_cast; ring

/-- Explicit inverse matrix `M⁻¹` (Eq. (4.23)). -/
def couplingMatrixInv (g : Circle2Pi → ℝ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ)),
      -fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) / (couplingDet g m : ℂ)],
    ![-fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) / (couplingDet g m : ℂ),
      1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ))]]

theorem couplingMatrixInv_def (g : Circle2Pi → ℝ) (m : ℤ) :
    couplingMatrixInv g m =
      Matrix.of ![![1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ)),
          -fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) / (couplingDet g m : ℂ)],
        ![-fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) / (couplingDet g m : ℂ),
          1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ))]] := by rfl

theorem couplingMatrix_mul_inv {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ) :
    couplingMatrix g m * couplingMatrixInv g m = 1 := by
  have hd : (couplingDet g m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (couplingDet_pos hg m).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hprod := fourierCoeff_mul_neg_eq g m
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [couplingMatrix_def, couplingMatrixInv_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  · calc (1 / (Real.pi : ℂ)) * (1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ))) +
          fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) *
            (-fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) / (couplingDet g m : ℂ))
        = ((1 / (Real.pi : ℂ) ^ 2) -
            (fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) *
              fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)))) / (couplingDet g m : ℂ) := by
          field_simp; ring
      _ = 1 := by rw [hprod]; push_cast; field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · calc fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) *
            (-fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) / (couplingDet g m : ℂ)) +
          (1 / (Real.pi : ℂ)) * (1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ)))
        = ((1 / (Real.pi : ℂ) ^ 2) -
            (fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) *
              fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)))) / (couplingDet g m : ℂ) := by
          field_simp; ring
      _ = 1 := by rw [hprod]; push_cast; field_simp; ring

theorem inv_mul_couplingMatrix {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ) :
    couplingMatrixInv g m * couplingMatrix g m = 1 := by
  have hd : (couplingDet g m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (couplingDet_pos hg m).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hprod := fourierCoeff_mul_neg_eq g m
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [couplingMatrix_def, couplingMatrixInv_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  · calc (1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ))) * (1 / (Real.pi : ℂ)) +
          (-fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) / (couplingDet g m : ℂ)) *
            fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m))
        = ((1 / (Real.pi : ℂ) ^ 2) -
            (fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) *
              fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)))) / (couplingDet g m : ℂ) := by
          field_simp; ring
      _ = 1 := by rw [hprod]; push_cast; field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · calc (-fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) / (couplingDet g m : ℂ)) *
            fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) +
          (1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ))) * (1 / (Real.pi : ℂ))
        = ((1 / (Real.pi : ℂ) ^ 2) -
            (fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) *
              fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)))) / (couplingDet g m : ℂ) := by
          field_simp; ring
      _ = 1 := by rw [hprod]; push_cast; field_simp; ring

/-- Solution operator `rhs ↦ M⁻¹ *ᵥ rhs` of the `2 × 2` coupling system (Eq. (4.24)). -/
def solveCouplingSystem (g : Circle2Pi → ℝ) (m : ℤ) (rhs : Fin 2 → ℂ) : Fin 2 → ℂ :=
  couplingMatrixInv g m *ᵥ rhs

theorem solveCouplingSystem_def (g : Circle2Pi → ℝ) (m : ℤ) (rhs : Fin 2 → ℂ) :
    solveCouplingSystem g m rhs = couplingMatrixInv g m *ᵥ rhs := by rfl

@[simp, grind =] theorem couplingMatrix_mulVec_solveCouplingSystem {g : Circle2Pi → ℝ}
    (hg : IsStripWeight g) (m : ℤ) (rhs : Fin 2 → ℂ) :
    couplingMatrix g m *ᵥ solveCouplingSystem g m rhs = rhs := by
  rw [solveCouplingSystem_def, Matrix.mulVec_mulVec, couplingMatrix_mul_inv hg, Matrix.one_mulVec]

theorem eq_solveCouplingSystem_of_mulVec_eq {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ)
    {v rhs : Fin 2 → ℂ} (h : couplingMatrix g m *ᵥ v = rhs) :
    v = solveCouplingSystem g m rhs := by
  rw [solveCouplingSystem_def, ← h, Matrix.mulVec_mulVec, inv_mul_couplingMatrix hg,
    Matrix.one_mulVec]

/-- Symmetry of `solveCouplingSystem` under swapping `(0, 1)` and negating `m`. -/
theorem solveCouplingSystem_one_eq_zero_neg (g : Circle2Pi → ℝ) (m : ℤ) (r₀ r₁ : ℂ) :
    solveCouplingSystem g m ![r₀, r₁] 1 = solveCouplingSystem g (-m) ![r₁, r₀] 0 := by
  have hd : couplingDet g (-m) = couplingDet g m := by
    rw [couplingDet_def, couplingDet_def, show 2 * (-m) = -(2 * m) by ring,
      fourierCoeff_ofReal_neg, RCLike.norm_conj]
  simp only [solveCouplingSystem_def, couplingMatrixInv_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, show 2 * (-m) = -(2 * m) by ring, hd]
  ring

/-- Uniform Euclidean norm bound `‖v₀‖² + ‖v₁‖² ≤ (4π)² (‖r₀‖² + ‖r₁‖²)` independent of `m ∈ ℤ`. -/
theorem norm_sq_solveCouplingSystem_le {g : Circle2Pi → ℝ} (hg : IsStripWeight g) (m : ℤ)
    (rhs : Fin 2 → ℂ) :
    ‖solveCouplingSystem g m rhs 0‖ ^ 2 + ‖solveCouplingSystem g m rhs 1‖ ^ 2 ≤
      (4 * Real.pi) ^ 2 * (‖rhs 0‖ ^ 2 + ‖rhs 1‖ ^ 2) := by
  have hd_pos : 0 < couplingDet g m := couplingDet_pos hg m
  have hd_ge : 3 / (4 * Real.pi ^ 2) ≤ couplingDet g m := three_div_four_pi_sq_le_couplingDet hg m
  have ha : ‖1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ))‖ ≤ 4 * Real.pi / 3 := by
    rw [one_div, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hd_pos.le,
      inv_le_iff_one_le_mul₀ (mul_pos Real.pi_pos hd_pos)]
    have h1 : 1 = (4 * Real.pi / 3) * (Real.pi * (3 / (4 * Real.pi ^ 2))) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    have hprod := mul_le_mul_of_nonneg_left hd_ge Real.pi_pos.le
    nlinarith [Real.pi_pos]
  have hb_bound (n : ℤ) :
      ‖-fourierCoeff (fun z ↦ (g z : ℂ)) n / (couplingDet g m : ℂ)‖ ≤ 2 * Real.pi / 3 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
      div_le_iff₀ hd_pos]
    have hfn := hg.norm_fourierCoeff_le n
    have h2 : 1 / (2 * Real.pi) = (2 * Real.pi / 3) * (3 / (4 * Real.pi ^ 2)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp; ring
    exact hfn.trans (h2.le.trans (mul_le_mul_of_nonneg_left hd_ge (by positivity)))
  have hquad (a b : ℝ) :
      (4 * Real.pi / 3 * a + 2 * Real.pi / 3 * b) ^ 2 ≤ 8 * Real.pi ^ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b, sq_nonneg Real.pi]
  have h0 : ‖solveCouplingSystem g m rhs 0‖ ^ 2 ≤
      8 * Real.pi ^ 2 * (‖rhs 0‖ ^ 2 + ‖rhs 1‖ ^ 2) := by
    have htri : ‖1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ)) * rhs 0 +
        (-fourierCoeff (fun z ↦ (g z : ℂ)) (2 * m) / (couplingDet g m : ℂ)) * rhs 1‖ ≤
        4 * Real.pi / 3 * ‖rhs 0‖ + 2 * Real.pi / 3 * ‖rhs 1‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hb_bound (2 * m)) (norm_nonneg _)))
    have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hquad ‖rhs 0‖ ‖rhs 1‖)
    simpa only [solveCouplingSystem_def, couplingMatrixInv_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue] using hsq
  have h1 : ‖solveCouplingSystem g m rhs 1‖ ^ 2 ≤
      8 * Real.pi ^ 2 * (‖rhs 0‖ ^ 2 + ‖rhs 1‖ ^ 2) := by
    have htri : ‖(-fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) / (couplingDet g m : ℂ)) * rhs 0 +
        1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ)) * rhs 1‖ ≤
        4 * Real.pi / 3 * ‖rhs 1‖ + 2 * Real.pi / 3 * ‖rhs 0‖ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul, norm_mul, add_comm]
        exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hb_bound (-(2 * m))) (norm_nonneg _)))
    have hsq : ‖(-fourierCoeff (fun z ↦ (g z : ℂ)) (-(2 * m)) / (couplingDet g m : ℂ)) * rhs 0 +
        1 / ((Real.pi : ℂ) * (couplingDet g m : ℂ)) * rhs 1‖ ^ 2 ≤
        8 * Real.pi ^ 2 * (‖rhs 0‖ ^ 2 + ‖rhs 1‖ ^ 2) := by
      have := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hquad ‖rhs 1‖ ‖rhs 0‖)
      linarith
    simpa only [solveCouplingSystem_def, couplingMatrixInv_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue] using hsq
  linarith

end Papers.arxiv_2210_09130
