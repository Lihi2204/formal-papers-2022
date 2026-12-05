module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Badreau, Frédéric Proïa, "Consistency
   and asymptotic normality in a class of nearly unstable processes", arXiv:2211.03385,
   https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_2211_03385.Companion

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Asymptotic Precision Matrix `H` and Cauchy-Type Subblock Invertibility

This module formalizes the standardized asymptotic precision matrix `H₀` and precision matrix
`H = σ² H₀` (`\label{MatH}`), the `(p - 1) × (p - 1)` bottom-right Cauchy-type subblock `Λ`
(`\label{MatLam}`), its exact principal minor formula (`\label{DetLam}`), invertibility under
`(H₁)` and `(H₂₁)` (`\label{Lem_InvLam}`), positive definiteness when the limit companion matrix
has purely real spectrum, explicit formulas for `p ∈ {2, 3, 4}` (`Examples`), and the `(H₂₂)`
two-unit-root block structure (`\label{Rem_InvLam}`, `\label{Rem_ProofThm}`) from Sections 2, 3.1,
and 3.4 of Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of
nearly unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `arPrecisionStdComplex`, `arPrecisionComplex`, `arPrecisionStdReal`, `arPrecisionReal`:
  standardized and `σ²`-scaled asymptotic precision matrices `H₀` and `H` (`\label{MatH}`).
* `arPrecisionSubblock`, `arPrecisionSubblockHead`, `det_arPrecisionSubblockHead`,
  `isUnit_arPrecisionSubblock`, `isUnit_arPrecisionStdComplex`, `isUnit_arPrecisionComplex`:
  bottom-right `(p - 1) × (p - 1)` subblock `Λ` (`\label{MatLam}`), Cauchy principal minor formula
  (`\label{DetLam}`), and invertibility (`\label{Lem_InvLam}`).
* `posDef_arPrecisionSubblockReal`, `posDef_arPrecisionStdReal`, `posDef_arPrecisionReal`:
  positive definiteness of `Λ`, `H₀`, and `H` when `∀ j, (lam j).im = 0`.
* `arLagrangeDenom`, `arPrecisionStdComplex_apply_succ_succ`,
  `arPrecisionStdComplex_fin_two`, `arPrecisionStdComplex_fin_three`,
  `arPrecisionStdComplex_fin_four`: closed-form entries in terms of `f_i = ∏_{j ≠ i} (λ_j - λ_i)`
  for `p ∈ {2, 3, 4}`.
* `arPrecisionSubblockH22`, `isUnit_arPrecisionSubblockH22`, `arPrecisionStdH22`:
  `(p - 2) × (p - 2)` stable subblock and two-unit-root precision matrix (`\label{Rem_InvLam}`,
  `\label{Rem_ProofThm}`).

## Source correspondence

* Section 2 (`\label{MatH}`, `Examples`): `arPrecisionStdComplex`, `arPrecisionComplex`,
  `arPrecisionStdReal`, `arPrecisionReal`, `arLagrangeDenom`, `arPrecisionStdComplex_fin_two`,
  `arPrecisionStdComplex_fin_three`, `arPrecisionStdComplex_fin_four`.
* Section 3.1 (`\label{Lem_InvLam}`, `\label{MatLam}`, `\label{DetLam}`, `\label{Rem_InvLam}`):
  `arPrecisionSubblock`, `arPrecisionSubblockHead`, `det_arPrecisionSubblockHead`,
  `isUnit_arPrecisionSubblock`, `posDef_arPrecisionSubblockReal`, `posDef_arPrecisionStdReal`,
  `arPrecisionSubblockH22`, `isUnit_arPrecisionSubblockH22`.
* Section 3.4 (`\label{Rem_ProofThm}`, `e_pᵀ H⁻¹ = 2 e_pᵀ / (σ² π₁₁²)`):
  `arPrecisionComplex_inv_zero_row`, `arPrecisionStdH22`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix Polynomial
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2211_03385

/-! ### 1. Standardized and Scaled Asymptotic Precision Matrices (`\label{MatH}`) -/

section PrecisionDefs

/-- Standardized asymptotic precision matrix `H₀` (`\label{MatH}`) over `ℂ` associated to ordered
limit eigenvalues `lam : Fin p → ℂ`. -/
noncomputable def arPrecisionStdComplex {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p ↦
    if i = 0 ∧ j = 0 then ((arEigenMatrix lam)⁻¹ 0 0) ^ 2 / 2
    else if i = 0 ∨ j = 0 then 0
    else ((arEigenMatrix lam)⁻¹ i 0 * (arEigenMatrix lam)⁻¹ j 0) / (1 - lam i * lam j)

/-- Definitional expansion of `arPrecisionStdComplex`. -/
theorem arPrecisionStdComplex_def {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    arPrecisionStdComplex lam = Matrix.of fun i j : Fin p ↦
      if i = 0 ∧ j = 0 then ((arEigenMatrix lam)⁻¹ 0 0) ^ 2 / 2
      else if i = 0 ∨ j = 0 then 0
      else ((arEigenMatrix lam)⁻¹ i 0 * (arEigenMatrix lam)⁻¹ j 0) / (1 - lam i * lam j) := by
  rfl

@[simp, grind =]
theorem arPrecisionStdComplex_apply_zero_zero {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    arPrecisionStdComplex lam 0 0 = ((arEigenMatrix lam)⁻¹ 0 0) ^ 2 / 2 := by
  simp [arPrecisionStdComplex_def]

@[simp, grind =]
theorem arPrecisionStdComplex_apply_zero_of_ne {p : ℕ} [NeZero p] (lam : Fin p → ℂ)
    {j : Fin p} (hj : j ≠ 0) :
    arPrecisionStdComplex lam 0 j = 0 := by
  simp [arPrecisionStdComplex_def, hj]

@[simp, grind =]
theorem arPrecisionStdComplex_apply_of_ne_zero {p : ℕ} [NeZero p] (lam : Fin p → ℂ)
    {i : Fin p} (hi : i ≠ 0) :
    arPrecisionStdComplex lam i 0 = 0 := by
  simp [arPrecisionStdComplex_def, hi]

@[simp, grind =]
theorem arPrecisionStdComplex_apply_of_ne_of_ne {p : ℕ} [NeZero p] (lam : Fin p → ℂ)
    {i j : Fin p} (hi : i ≠ 0) (hj : j ≠ 0) :
    arPrecisionStdComplex lam i j =
      ((arEigenMatrix lam)⁻¹ i 0 * (arEigenMatrix lam)⁻¹ j 0) / (1 - lam i * lam j) := by
  simp [arPrecisionStdComplex_def, hi, hj]

@[simp]
theorem transpose_arPrecisionStdComplex {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    (arPrecisionStdComplex lam)ᵀ = arPrecisionStdComplex lam := by
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, mul_comm]

/-- Scaled asymptotic precision matrix `H = σ² H₀` (`\label{MatH}`) over `ℂ`. -/
noncomputable def arPrecisionComplex {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    Matrix (Fin p) (Fin p) ℂ :=
  (σSq : ℂ) • arPrecisionStdComplex lam

theorem arPrecisionComplex_def {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    arPrecisionComplex lam σSq = (σSq : ℂ) • arPrecisionStdComplex lam := by rfl

/-- Real projection of the standardized asymptotic precision matrix `H₀`. -/
noncomputable def arPrecisionStdReal {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (arPrecisionStdComplex lam).map Complex.re

theorem arPrecisionStdReal_def {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    arPrecisionStdReal lam = (arPrecisionStdComplex lam).map Complex.re := by rfl

@[simp]
theorem transpose_arPrecisionStdReal {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    (arPrecisionStdReal lam)ᵀ = arPrecisionStdReal lam := by
  ext i j
  exact congrArg (fun M : Matrix (Fin p) (Fin p) ℂ ↦ (M i j).re)
    (transpose_arPrecisionStdComplex lam)

/-- Real projection of the scaled asymptotic precision matrix `H = σ² H₀`. -/
noncomputable def arPrecisionReal {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  σSq • arPrecisionStdReal lam

theorem arPrecisionReal_def {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    arPrecisionReal lam σSq = σSq • arPrecisionStdReal lam := by rfl

/-- When all limit eigenvalues `lam j` are real (`(lam j).im = 0`), every entry of
`arPrecisionStdComplex lam` has zero imaginary part, so `arPrecisionStdReal lam` lifts back to
`arPrecisionStdComplex lam`. -/
theorem map_ofReal_arPrecisionStdReal {p : ℕ} [NeZero p] {lam : Fin p → ℂ}
    (him : ∀ j : Fin p, (lam j).im = 0) :
    (arPrecisionStdReal lam).map Complex.ofReal = arPrecisionStdComplex lam := by
  let μR : Fin p → ℝ := fun j ↦ (lam j).re
  have hlam_coe : lam = fun j ↦ (μR j : ℂ) := by
    ext j; apply Complex.ext <;> simp [μR, him j]
  have hP_coe : arEigenMatrix lam = (arEigenMatrix μR).map Complex.ofReal := by
    ext i j; simp [arEigenMatrix_apply, hlam_coe]
  have hPinv_coe : (arEigenMatrix lam)⁻¹ = ((arEigenMatrix μR)⁻¹).map Complex.ofReal := by
    by_cases hdet : IsUnit (arEigenMatrix μR).det
    · have hleft : ((arEigenMatrix μR)⁻¹).map Complex.ofReal * arEigenMatrix lam = 1 := by
        rw [hP_coe]
        have hmul := Matrix.nonsing_inv_mul (arEigenMatrix μR) hdet
        ext i j
        have h_entry := congrArg Complex.ofReal (congrFun (congrFun hmul i) j)
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.ofReal_sum,
          Complex.ofReal_mul] at h_entry ⊢
        split_ifs at h_entry ⊢
        · exact h_entry.trans Complex.ofReal_one
        · exact h_entry.trans Complex.ofReal_zero
      exact Matrix.inv_eq_left_inv hleft
    · have hdet_c : ¬ IsUnit (arEigenMatrix lam).det := by
        intro hunit_c
        apply hdet
        rw [hP_coe, show (arEigenMatrix μR).map Complex.ofReal =
            Complex.ofRealHom.mapMatrix (arEigenMatrix μR) from rfl,
          ← RingHom.map_det] at hunit_c
        exact isUnit_iff_ne_zero.mpr fun h0 ↦
          isUnit_iff_ne_zero.mp hunit_c (by rw [h0]; exact Complex.ofReal_zero)
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hdet_c,
        Matrix.map_zero Complex.ofReal Complex.ofReal_zero]
  ext i j
  simp only [Matrix.map_apply, arPrecisionStdReal_def]
  have him_entry : (arPrecisionStdComplex lam i j).im = 0 := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj
      rw [arPrecisionStdComplex_apply_zero_zero, hPinv_coe, Matrix.map_apply]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        Complex.ofReal_im]
    · simp [hi, hj]
    · simp [hi, hj]
    · rw [arPrecisionStdComplex_apply_of_ne_of_ne lam hi hj, hPinv_coe, hlam_coe]
      simp only [Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]
  exact Complex.ext rfl (by simpa [eq_comm] using him_entry)

theorem map_ofReal_arPrecisionReal {p : ℕ} [NeZero p] {lam : Fin p → ℂ}
    (him : ∀ j : Fin p, (lam j).im = 0) (σSq : ℝ) :
    (arPrecisionReal lam σSq).map Complex.ofReal = arPrecisionComplex lam σSq := by
  ext i j
  have h := congrArg (fun M ↦ M i j) (map_ofReal_arPrecisionStdReal him)
  simp only [Matrix.map_apply, arPrecisionReal_def, arPrecisionComplex_def, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_mul] at h ⊢
  rw [h]

end PrecisionDefs

/-! ### 2. Bottom-Right Subblock `Λ` and Cauchy Determinant Formula (`\label{Lem_InvLam}`) -/

section SubblockAndCauchy

/-- Bottom-right `(p × p)` Cauchy-type subblock `Λ` (`\label{MatLam}`) of `arPrecisionStdComplex`
for a `(p + 1)`-dimensional model. -/
noncomputable def arPrecisionSubblock {p : ℕ} (lam : Fin (p + 1) → ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p ↦
    ((arEigenMatrix lam)⁻¹ i.succ 0 * (arEigenMatrix lam)⁻¹ j.succ 0) /
      (1 - lam i.succ * lam j.succ)

theorem arPrecisionSubblock_def {p : ℕ} (lam : Fin (p + 1) → ℂ) :
    arPrecisionSubblock lam = Matrix.of fun i j : Fin p ↦
      ((arEigenMatrix lam)⁻¹ i.succ 0 * (arEigenMatrix lam)⁻¹ j.succ 0) /
        (1 - lam i.succ * lam j.succ) := by
  rfl

@[simp, grind =]
theorem arPrecisionSubblock_apply {p : ℕ} (lam : Fin (p + 1) → ℂ) (i j : Fin p) :
    arPrecisionSubblock lam i j =
      ((arEigenMatrix lam)⁻¹ i.succ 0 * (arEigenMatrix lam)⁻¹ j.succ 0) /
        (1 - lam i.succ * lam j.succ) := by
  rfl

/-- Leading `k × k` principal submatrix of `arPrecisionSubblock lam` (`k ≤ p`). -/
noncomputable def arPrecisionSubblockHead {p : ℕ} (lam : Fin (p + 1) → ℂ) {k : ℕ} (hk : k ≤ p) :
    Matrix (Fin k) (Fin k) ℂ :=
  (arPrecisionSubblock lam).submatrix (Fin.castLE hk) (Fin.castLE hk)

theorem arPrecisionSubblockHead_eq_diagonal_mul_cauchy {p : ℕ} {lam : Fin (p + 1) → ℂ}
    (hne : ∀ i : Fin (p + 1), lam i ≠ 0) {k : ℕ} (hk : k ≤ p) :
    arPrecisionSubblockHead lam hk =
      Matrix.diagonal (fun i : Fin k ↦
        (arEigenMatrix lam)⁻¹ (Fin.castLE hk i).succ 0 / lam (Fin.castLE hk i).succ) *
      Matrix.cauchyMatrix
        (fun i : Fin k ↦ (lam (Fin.castLE hk i).succ)⁻¹)
        (fun j : Fin k ↦ -lam (Fin.castLE hk j).succ) *
      Matrix.diagonal (fun j : Fin k ↦ (arEigenMatrix lam)⁻¹ (Fin.castLE hk j).succ 0) := by
  ext i j
  simp only [arPrecisionSubblockHead, submatrix_apply, arPrecisionSubblock_apply,
    Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Matrix.cauchyMatrix_apply]
      have hli : lam (Fin.castLE hk i).succ ≠ 0 := hne _
      field_simp [hli]
      ring
    · intro a _ hai; simp [hai.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro b _ hbj; simp [hbj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- **Exact Cauchy principal minor formula for `Λ`** (`\label{DetLam}`, eq. `(3.10)`): for every
`k ≤ p`, `det(Λ_k)` equals
`(∏_j π_{j+2,1}² / (1 - λ_{j+2}²)) * ∏_{i < j} (λ_{i+2} - λ_{j+2})² / (1 - λ_{i+2} λ_{j+2})²`.
-/
theorem det_arPrecisionSubblockHead {p : ℕ} {lam : Fin (p + 1) → ℂ}
    (hne : ∀ i : Fin (p + 1), lam i ≠ 0)
    (hprod_ne : ∀ i j : Fin (p + 1), i ≠ 0 → j ≠ 0 → 1 - lam i * lam j ≠ 0)
    {k : ℕ} (hk : k ≤ p) :
    (arPrecisionSubblockHead lam hk).det =
      (∏ j : Fin k,
        ((arEigenMatrix lam)⁻¹ (Fin.castLE hk j).succ 0) ^ 2 /
          (1 - (lam (Fin.castLE hk j).succ) ^ 2)) *
      (∏ j : Fin k, ∏ i ∈ Finset.Iio j,
        (lam (Fin.castLE hk i).succ - lam (Fin.castLE hk j).succ) ^ 2 /
          (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ) ^ 2) := by
  let x : Fin k → ℂ := fun i ↦ (lam (Fin.castLE hk i).succ)⁻¹
  let y : Fin k → ℂ := fun j ↦ -lam (Fin.castLE hk j).succ
  have hxy : ∀ i j : Fin k, x i + y j ≠ 0 := by
    intro i j
    dsimp [x, y]
    have hli : lam (Fin.castLE hk i).succ ≠ 0 := hne _
    have h1 := hprod_ne (Fin.castLE hk i).succ (Fin.castLE hk j).succ
      (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
    have hsub : (lam (Fin.castLE hk i).succ)⁻¹ + -lam (Fin.castLE hk j).succ =
        (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ) /
          lam (Fin.castLE hk i).succ := by
      field_simp [hli]
      ring
    rw [hsub]
    exact div_ne_zero h1 hli
  rw [arPrecisionSubblockHead_eq_diagonal_mul_cauchy hne hk, det_mul, det_mul, det_diagonal,
    det_diagonal, det_cauchyMatrix hxy]
  have hden : (∏ i : Fin k, ∏ j : Fin k, (x i + y j)) =
      (∏ i : Fin k, (lam (Fin.castLE hk i).succ)⁻¹ ^ k) *
        (∏ i : Fin k, ∏ j : Fin k,
          (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : ∀ j : Fin k, x i + y j =
        (lam (Fin.castLE hk i).succ)⁻¹ *
          (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ) := fun j ↦ by
      dsimp [x, y]; field_simp [hne _]; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnum_swap :
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j - x i) * (y j - y i)) =
        ∏ j : Fin k, ∏ i ∈ Finset.Iio j, (x j - x i) * (y j - y i) := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
        true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; cases h; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq
      exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
    · intro p _; rfl
  have hnum : (∏ j : Fin k, ∏ i ∈ Finset.Iio j, (x j - x i) * (y j - y i)) =
      (∏ j : Fin k, ∏ i ∈ Finset.Iio j,
        (lam (Fin.castLE hk i).succ - lam (Fin.castLE hk j).succ) ^ 2) /
      ((∏ j : Fin k, (lam (Fin.castLE hk j).succ) ^ j.val) *
        (∏ j : Fin k, ∏ i ∈ Finset.Iio j, lam (Fin.castLE hk i).succ)) := by
    have hterm : ∀ (j : Fin k) (i : Fin k), (x j - x i) * (y j - y i) =
        (lam (Fin.castLE hk i).succ - lam (Fin.castLE hk j).succ) ^ 2 /
          (lam (Fin.castLE hk j).succ * lam (Fin.castLE hk i).succ) := fun j i ↦ by
      dsimp [x, y]; field_simp [hne _, hne _]; ring
    simp_rw [hterm, Finset.prod_div_distrib]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  have hsplit_den :
      (∏ i : Fin k, ∏ j : Fin k, (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ)) =
        (∏ j : Fin k, (1 - lam (Fin.castLE hk j).succ ^ 2)) *
          (∏ j : Fin k, ∏ i ∈ Finset.Iio j,
            (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ) ^ 2) := by
    let f : Fin k → Fin k → ℂ := fun i j ↦
      1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ
    have hsym : ∀ i j, f i j = f j i := fun i j ↦ by dsimp [f]; ring
    have hdiag_f : ∀ j, f j j = 1 - lam (Fin.castLE hk j).succ ^ 2 := fun j ↦ by
      dsimp [f]; ring
    have hpart : (∏ i : Fin k, ∏ j : Fin k, f i j) =
        (∏ i : Fin k, f i i) *
          (∏ i : Fin k, ∏ j ∈ Finset.Iio i, f i j) *
          (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) := by
      have hsplit1 : ∀ i : Fin k, (∏ j : Fin k, f i j) =
          f i i * (∏ j ∈ Finset.Iio i, f i j) * (∏ j ∈ Finset.Ioi i, f i j) := fun i ↦ by
        have huniv : (Finset.univ : Finset (Fin k)) =
            insert i (Finset.Iio i ∪ Finset.Ioi i) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi, true_iff]
          rcases lt_trichotomy j i with hlt | heq | hgt
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl heq
          · exact Or.inr (Or.inr hgt)
        have hnotmem : i ∉ Finset.Iio i ∪ Finset.Ioi i := by simp
        have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) :=
          Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1)
            (Finset.mem_Ioi.mp h2)
        rw [huniv, Finset.prod_insert hnotmem, Finset.prod_union hdisj, mul_assoc]
      simp_rw [hsplit1, Finset.prod_mul_distrib]
    have hswap_iio : (∏ i : Fin k, ∏ j ∈ Finset.Iio i, f i j) =
        ∏ j : Fin k, ∏ i ∈ Finset.Ioi j, f i j := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; rfl
    have hswap_ioi : (∏ j : Fin k, ∏ i ∈ Finset.Ioi j, f i j) =
        ∏ j : Fin k, ∏ i ∈ Finset.Iio j, f i j := by
      rw [Finset.prod_sigma', Finset.prod_sigma']
      refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, Finset.mem_Iio,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h; cases p₁; cases p₂; cases h; rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hq
        exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
      · intro p _; exact hsym p.2 p.1
    have hsym_ioi : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
        ∏ j : Fin k, ∏ i ∈ Finset.Iio j, f i j :=
      (Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hsym i j).trans hswap_ioi
    rw [hpart, hswap_iio, hswap_ioi, hsym_ioi, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ hdiag_f j
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ (sq (f i j)).symm
  have hlam_pow :
      (∏ j : Fin k, (lam (Fin.castLE hk j).succ) ^ j.val) *
        (∏ j : Fin k, ∏ i ∈ Finset.Iio j, lam (Fin.castLE hk i).succ) =
      ∏ j : Fin k, (lam (Fin.castLE hk j).succ) ^ (k - 1) := by
    have hswap_lam :
        (∏ j : Fin k, ∏ i ∈ Finset.Iio j, lam (Fin.castLE hk i).succ) =
          ∏ i : Fin k, (lam (Fin.castLE hk i).succ) ^ (k - 1 - i.val) := by
      have hbij :
          (∏ j : Fin k, ∏ i ∈ Finset.Iio j, lam (Fin.castLE hk i).succ) =
            ∏ i : Fin k, ∏ _j ∈ Finset.Ioi i, lam (Fin.castLE hk i).succ := by
        rw [Finset.prod_sigma', Finset.prod_sigma']
        refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi,
            true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h; cases p₁; cases p₂; cases h; rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
          exact ⟨⟨q.2, q.1⟩, by simp [hq], rfl⟩
        · intro p _; rfl
      rw [hbij]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_const, Fin.card_Ioi]
    rw [hswap_lam, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_add]
    have hjlt : j.val < k := j.isLt
    congr 1; omega
  rw [hnum_swap, hnum, hden, hsplit_den, hlam_pow]
  have hdiag_prod :
      (∏ i : Fin k, (arEigenMatrix lam)⁻¹ (Fin.castLE hk i).succ 0 /
          lam (Fin.castLE hk i).succ) *
        (∏ j : Fin k, (arEigenMatrix lam)⁻¹ (Fin.castLE hk j).succ 0) =
      (∏ j : Fin k, ((arEigenMatrix lam)⁻¹ (Fin.castLE hk j).succ 0) ^ 2) /
        (∏ j : Fin k, lam (Fin.castLE hk j).succ) := by
    rw [Finset.prod_div_distrib, div_mul_eq_mul_div, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ (sq _).symm
  rw [mul_right_comm, hdiag_prod, Finset.prod_div_distrib]
  simp_rw [Finset.prod_div_distrib]
  have hne_prod1 : (∏ j : Fin k, lam (Fin.castLE hk j).succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne _
  have hne_prod2 : (∏ j : Fin k, (lam (Fin.castLE hk j).succ) ^ (k - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hne _)
  have hne_prod3 : (∏ j : Fin k, (1 - lam (Fin.castLE hk j).succ ^ 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      have h := hprod_ne (Fin.castLE hk j).succ (Fin.castLE hk j).succ
        (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
      rwa [← sq] at h
  have hne_prod4 : (∏ j : Fin k, ∏ i ∈ Finset.Iio j,
      (1 - lam (Fin.castLE hk i).succ * lam (Fin.castLE hk j).succ) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
      pow_ne_zero 2 (hprod_ne _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _))
  have hinv_k : (∏ i : Fin k, (lam (Fin.castLE hk i).succ)⁻¹ ^ k) =
      ((∏ j : Fin k, lam (Fin.castLE hk j).succ) *
        (∏ j : Fin k, (lam (Fin.castLE hk j).succ) ^ (k - 1)))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpow : (lam (Fin.castLE hk j).succ) ^ k =
        lam (Fin.castLE hk j).succ * (lam (Fin.castLE hk j).succ) ^ (k - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Fin.elim0 j
      · rw [← pow_succ', Nat.sub_add_cancel hkpos]
    rw [inv_pow, hpow]
  rw [hinv_k]
  field_simp [hne_prod1, hne_prod2, hne_prod3, hne_prod4]

/-- **Invertibility of the bottom-right subblock `Λ`** (`\label{Lem_InvLam}`): under `(H₁)` and
`(H₂₁)`, `IsUnit (arPrecisionSubblock lam)`. -/
theorem isUnit_arPrecisionSubblock {p : ℕ} {θSeq : ℕ → Fin (p + 1) → ℝ}
    {θ : Fin (p + 1) → ℝ} {lam : Fin (p + 1) → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) :
    IsUnit (arPrecisionSubblock lam) := by
  have hH1' := isHypH1_iff.mp hH1
  have hH21' := isHypH21_iff.mp hH21
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have heq : arPrecisionSubblock lam = arPrecisionSubblockHead lam le_rfl := by
    ext i j; simp [arPrecisionSubblockHead]
  rw [heq]
  have hprod_ne : ∀ i j : Fin (p + 1), i ≠ 0 → j ≠ 0 → 1 - lam i * lam j ≠ 0 := by
    intro i j hi hj h0
    have h1 : lam i * lam j = 1 := sub_eq_zero.mp (by linear_combination -h0)
    have hnorm : ‖lam i‖ * ‖lam j‖ = 1 := by
      rw [← norm_mul, h1, norm_one]
    have hli : ‖lam i‖ < 1 := hH21'.2 i hi
    have hlj : ‖lam j‖ < 1 := hH21'.2 j hj
    nlinarith [norm_nonneg (lam i), norm_nonneg (lam j)]
  rw [det_arPrecisionSubblockHead hH1.lam_ne_zero hprod_ne le_rfl]
  refine mul_ne_zero ?_ ?_
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero ?_ ?_
    · exact pow_ne_zero 2 (arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero _)
    · have h := hprod_ne (Fin.castLE le_rfl j).succ (Fin.castLE le_rfl j).succ
        (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)
      rwa [← sq] at h
  · refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Iio.mp hi)
    refine div_ne_zero ?_ ?_
    · exact pow_ne_zero 2 (sub_ne_zero.mpr fun h ↦
        hij (Fin.castLE_injective le_rfl (Fin.succ_injective _ (hH1'.2.2.1 h))))
    · exact pow_ne_zero 2 (hprod_ne _ _ (Fin.succ_ne_zero _) (Fin.succ_ne_zero _))

/-- Determinant of `arPrecisionStdComplex lam` equals `(((arEigenMatrix lam)⁻¹ 0 0) ^ 2 / 2)`
times `det(arPrecisionSubblock lam)`. -/
theorem det_arPrecisionStdComplex_succ {p : ℕ} (lam : Fin (p + 1) → ℂ) :
    (arPrecisionStdComplex lam).det =
      (((arEigenMatrix lam)⁻¹ 0 0) ^ 2 / 2) * (arPrecisionSubblock lam).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have htail : (∑ i : Fin p, (-1 : ℂ) ^ i.succ.val * arPrecisionStdComplex lam i.succ 0 *
      ((arPrecisionStdComplex lam).submatrix i.succ.succAbove (Fin.succAbove 0)).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [arPrecisionStdComplex_apply_of_ne_zero lam (Fin.succ_ne_zero i)]
  rw [Fin.succAbove_zero] at htail
  rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, arPrecisionStdComplex_apply_zero_zero]
  congr 1

/-- **Invertibility of `H₀` and `H = σ² H₀` for all `p ≥ 1`**: under `(H₁)` and `(H₂₁)`,
`IsUnit (arPrecisionStdComplex lam)` and, for `σSq ≠ 0`, `IsUnit (arPrecisionComplex lam σSq)`. -/
theorem isUnit_arPrecisionStdComplex {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) :
    IsUnit (arPrecisionStdComplex lam) := by
  have hH1' := isHypH1_iff.mp hH1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_arPrecisionStdComplex_succ]
  refine mul_ne_zero ?_ ?_
  · exact div_ne_zero
      (pow_ne_zero 2 (arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero 0))
      (by norm_num)
  · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_arPrecisionSubblock hH1 hH21))

theorem isUnit_arPrecisionComplex {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) {σSq : ℝ} (hσ : σSq ≠ 0) :
    IsUnit (arPrecisionComplex lam σSq) := by
  rw [Matrix.isUnit_iff_isUnit_det, arPrecisionComplex_def, det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero p (Complex.ofReal_ne_zero.mpr hσ))).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arPrecisionStdComplex hH1 hH21))

theorem isUnit_arPrecisionStdReal {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (him : ∀ j : Fin p, (lam j).im = 0) :
    IsUnit (arPrecisionStdReal lam) := by
  have hunit_c := isUnit_arPrecisionStdComplex hH1 hH21
  rw [← map_ofReal_arPrecisionStdReal him] at hunit_c
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit_c ⊢
  intro hdet0
  have hdet_map : ((arPrecisionStdReal lam).map Complex.ofReal).det =
      ((arPrecisionStdReal lam).det : ℂ) := by
    rw [show (arPrecisionStdReal lam).map Complex.ofReal =
        Complex.ofRealHom.mapMatrix (arPrecisionStdReal lam) from rfl, ← RingHom.map_det]
    rfl
  rw [hdet_map, hdet0, Complex.ofReal_zero] at hunit_c
  exact hunit_c rfl

theorem isUnit_arPrecisionReal {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (him : ∀ j : Fin p, (lam j).im = 0)
    {σSq : ℝ} (hσ : σSq ≠ 0) :
    IsUnit (arPrecisionReal lam σSq) := by
  rw [Matrix.isUnit_iff_isUnit_det, arPrecisionReal_def, det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero p hσ)).mul
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arPrecisionStdReal hH1 hH21 him))

/-- Top-left block inverse identity for `arPrecisionComplex lam σSq`: the `0`-th row and `0`-th
column of `H⁻¹` are `(2 / (σ² π₁₁²)) e_p` (`\label{Sec_ProofNorm}`, eq. `(3.26)`). -/
theorem arPrecisionComplex_inv_zero_zero {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) {σSq : ℝ} (hσ : σSq ≠ 0) :
    (arPrecisionComplex lam σSq)⁻¹ 0 0 = 2 / ((σSq : ℂ) * ((arEigenMatrix lam)⁻¹ 0 0) ^ 2) := by
  have hH1' := isHypH1_iff.mp hH1
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arPrecisionComplex hH1 hH21 hσ)
  have hmul := congrArg (fun M ↦ M 0 0) (Matrix.nonsing_inv_mul (arPrecisionComplex lam σSq) hunit)
  have h00 : arPrecisionComplex lam σSq 0 0 =
      (σSq : ℂ) * (((arEigenMatrix lam)⁻¹ 0 0) ^ 2 / 2) := by
    simp [arPrecisionComplex_def]
  rw [Matrix.one_apply_eq, Matrix.mul_apply, Finset.sum_eq_single 0] at hmul
  · rw [h00] at hmul
    have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    have hpi : ((arEigenMatrix lam)⁻¹ 0 0) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero 0)
    have h2 : (arPrecisionComplex lam σSq)⁻¹ 0 0 *
        ((σSq : ℂ) * ((arEigenMatrix lam)⁻¹ 0 0) ^ 2) = 2 := by
      linear_combination 2 * hmul
    exact eq_div_of_mul_eq (mul_ne_zero hσc hpi) h2
  · intro j _ hj0
    simp [arPrecisionComplex_def, hj0]
  · intro h; exact absurd (Finset.mem_univ 0) h

theorem arPrecisionComplex_inv_zero_of_ne {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) {σSq : ℝ} (hσ : σSq ≠ 0)
    {j : Fin p} (hj : j ≠ 0) :
    (arPrecisionComplex lam σSq)⁻¹ 0 j = 0 := by
  have hH1' := isHypH1_iff.mp hH1
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arPrecisionComplex hH1 hH21 hσ)
  have hmul : ((arPrecisionComplex lam σSq) * ((arPrecisionComplex lam σSq)⁻¹)) 0 j = 0 := by
    rw [Matrix.mul_nonsing_inv _ hunit, Matrix.one_apply_ne hj.symm]
  rw [Matrix.mul_apply, Finset.sum_eq_single 0] at hmul
  · simp only [arPrecisionComplex_def, Matrix.smul_apply, arPrecisionStdComplex_apply_zero_zero,
      smul_eq_mul] at hmul
    have hσc : (σSq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    have hpi : ((arEigenMatrix lam)⁻¹ 0 0) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero 0)
    rcases mul_eq_zero.mp hmul with h0 | hres
    · exact absurd h0 (mul_ne_zero hσc (div_ne_zero hpi (by norm_num)))
    · exact hres
  · intro k _ hk0
    simp [arPrecisionComplex_def, hk0]
  · intro h; exact absurd (Finset.mem_univ 0) h

end SubblockAndCauchy

/-! ### 3. Positive Definiteness under Real Limit Spectrum (`\label{Lem_InvLam}`, `\label{MatH}`) -/

section RealPositiveDefinite

/-- **Positive definiteness of `H₀` and `H = σ² H₀` under real limit eigenvalues**: when `(H₁)` and
`(H₂₁)` hold and all eigenvalues of `A` are real (`∀ j, (lam j).im = 0`), `arPrecisionStdReal lam`
is symmetric positive definite (`Matrix.PosDef`), and for `0 < σSq`, `arPrecisionReal lam σSq` is
positive definite. -/
theorem posDef_arPrecisionStdReal {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (him : ∀ j : Fin p, (lam j).im = 0) :
    (arPrecisionStdReal lam).PosDef := by
  classical
  have hH1' := isHypH1_iff.mp hH1
  let μR : Fin p → ℝ := fun j ↦ (lam j).re
  have hlam_coe : lam = fun j ↦ (μR j : ℂ) := by
    ext j; apply Complex.ext <;> simp [μR, him j]
  have hP_coe : arEigenMatrix lam = (arEigenMatrix μR).map Complex.ofReal := by
    ext i j; simp [arEigenMatrix_apply, hlam_coe]
  have hPinv_coe : (arEigenMatrix lam)⁻¹ = ((arEigenMatrix μR)⁻¹).map Complex.ofReal := by
    have hdet_r : IsUnit (arEigenMatrix μR).det := by
      have hdet_c : IsUnit (arEigenMatrix lam).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_arEigenMatrix hH1'.2.2.1 hH1.lam_ne_zero)
      rw [hP_coe, show (arEigenMatrix μR).map Complex.ofReal =
          Complex.ofRealHom.mapMatrix (arEigenMatrix μR) from rfl, ← RingHom.map_det] at hdet_c
      exact isUnit_iff_ne_zero.mpr fun h0 ↦
        isUnit_iff_ne_zero.mp hdet_c (by rw [h0]; simp)
    have hleft :
        ((arEigenMatrix μR)⁻¹).map Complex.ofReal * arEigenMatrix lam = 1 := by
      rw [hP_coe]
      have hmul := Matrix.nonsing_inv_mul (arEigenMatrix μR) hdet_r
      ext i j
      have h_entry := congrArg Complex.ofReal (congrFun (congrFun hmul i) j)
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.ofReal_sum,
        Complex.ofReal_mul] at h_entry ⊢
      split_ifs at h_entry ⊢ <;> simpa using h_entry
    exact Matrix.inv_eq_left_inv hleft
  let πR : Fin p → ℝ := fun j ↦ (arEigenMatrix μR)⁻¹ j 0
  have hπ_ne : ∀ j : Fin p, πR j ≠ 0 := fun j h0 ↦
    arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero j (by
      rw [hPinv_coe, Matrix.map_apply]; exact congrArg Complex.ofReal h0)
  have hμ_inj : Function.Injective μR := fun i j hij ↦
    hH1'.2.2.1 (by rw [hlam_coe]; exact congrArg Complex.ofReal hij)
  have hμ_sub : ∀ j : Fin p, j ≠ 0 → |μR j| < 1 := fun j hj ↦ by
    have hlt := (isHypH21_iff.mp hH21).2 j hj
    rwa [hlam_coe, Complex.norm_real, Real.norm_eq_abs] at hlt
  have hH0_entry : ∀ i j : Fin p, arPrecisionStdReal lam i j =
      if i = 0 ∧ j = 0 then πR 0 ^ 2 / 2
      else if i = 0 ∨ j = 0 then 0
      else (πR i * πR j) / (1 - μR i * μR j) := by
    intro i j
    simp only [arPrecisionStdReal_def, Matrix.map_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj
      simp [hPinv_coe, πR, sq]
    · simp [hi, hj]
    · simp [hi, hj]
    · rw [arPrecisionStdComplex_apply_of_ne_of_ne lam hi hj, hPinv_coe, hlam_coe]
      simp [hi, hj, πR, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_div]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun {x} hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transpose_arPrecisionStdReal lam
  · have hquad : x ⬝ᵥ (arPrecisionStdReal lam).mulVec x =
        (πR 0 * x 0) ^ 2 / 2 +
          ∑' m : ℕ, (∑ j ∈ Finset.univ.erase (0 : Fin p), πR j * μR j ^ m * x j) ^ 2 := by
      have hsum_m : ∀ (i j : Fin p), i ≠ 0 → j ≠ 0 →
          HasSum (fun m : ℕ ↦ (πR i * μR i ^ m * x i) * (πR j * μR j ^ m * x j))
            (x i * ((πR i * πR j) / (1 - μR i * μR j) * x j)) := by
        intro i j hi hj
        have hlt1 : |μR i| < 1 := hμ_sub i hi
        have hlt2 : |μR j| < 1 := hμ_sub j hj
        have hprod_lt : |μR i * μR j| < 1 := by
          rw [abs_mul]
          nlinarith [abs_nonneg (μR i), abs_nonneg (μR j)]
        have hgeom := (hasSum_geometric_of_abs_lt_one hprod_lt).mul_left
          (x i * (πR i * πR j * x j))
        have hgeom' := hgeom.congr_fun (fun m ↦ by rw [mul_pow])
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hgeom'
      have hsum_ij : HasSum (fun m : ℕ ↦
          ∑ i ∈ Finset.univ.erase (0 : Fin p), ∑ j ∈ Finset.univ.erase (0 : Fin p),
            (πR i * μR i ^ m * x i) * (πR j * μR j ^ m * x j))
          (∑ i ∈ Finset.univ.erase (0 : Fin p), ∑ j ∈ Finset.univ.erase (0 : Fin p),
            x i * ((πR i * πR j) / (1 - μR i * μR j) * x j)) :=
        hasSum_sum fun i hi ↦ hasSum_sum fun j hj ↦
          hsum_m i j (Finset.ne_of_mem_erase hi) (Finset.ne_of_mem_erase hj)
      have htsum_swap :
          (∑' m : ℕ, (∑ j ∈ Finset.univ.erase (0 : Fin p), πR j * μR j ^ m * x j) ^ 2) =
            ∑ i ∈ Finset.univ.erase (0 : Fin p), ∑ j ∈ Finset.univ.erase (0 : Fin p),
              x i * ((πR i * πR j) / (1 - μR i * μR j) * x j) := by
        rw [← hsum_ij.tsum_eq]
        refine tsum_congr fun m ↦ ?_
        rw [sq, Finset.sum_mul_sum]
      rw [htsum_swap, dotProduct]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have hrow0 : (∑ j : Fin p, x 0 * (arPrecisionStdReal lam 0 j * x j)) =
          (πR 0 * x 0) ^ 2 / 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p)),
          Finset.sum_eq_zero (fun j hj ↦ by
            simp [hH0_entry 0 j, Finset.ne_of_mem_erase hj]), add_zero, hH0_entry 0 0]
        simp only [and_self, ↓reduceIte]
        ring
      rw [hrow0]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p)), hH0_entry i 0]
      simp only [hi0, or_true, false_and, ↓reduceIte, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      simp [hH0_entry i j, hi0, hj0]
    have hsummable : Summable (fun m : ℕ ↦
        (∑ j ∈ Finset.univ.erase (0 : Fin p), πR j * μR j ^ m * x j) ^ 2) := by
      have hsum_ij : HasSum (fun m : ℕ ↦
          ∑ i ∈ Finset.univ.erase (0 : Fin p), ∑ j ∈ Finset.univ.erase (0 : Fin p),
            (πR i * μR i ^ m * x i) * (πR j * μR j ^ m * x j))
          (∑ i ∈ Finset.univ.erase (0 : Fin p), ∑ j ∈ Finset.univ.erase (0 : Fin p),
            x i * ((πR i * πR j) / (1 - μR i * μR j) * x j)) :=
        hasSum_sum fun i hi ↦ hasSum_sum fun j hj ↦ by
          have hlt1 : |μR i| < 1 := hμ_sub i (Finset.ne_of_mem_erase hi)
          have hlt2 : |μR j| < 1 := hμ_sub j (Finset.ne_of_mem_erase hj)
          have hprod_lt : |μR i * μR j| < 1 := by
            rw [abs_mul]; nlinarith [abs_nonneg (μR i), abs_nonneg (μR j)]
          have hgeom := (hasSum_geometric_of_abs_lt_one hprod_lt).mul_left
            (x i * (πR i * πR j * x j))
          have hgeom' := hgeom.congr_fun (fun m ↦ by rw [mul_pow])
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hgeom'
      refine hsum_ij.summable.congr fun m ↦ ?_
      rw [sq, Finset.sum_mul_sum]
    have hnonneg_t : 0 ≤ ∑' m : ℕ,
        (∑ j ∈ Finset.univ.erase (0 : Fin p), πR j * μR j ^ m * x j) ^ 2 :=
      tsum_nonneg fun _ ↦ sq_nonneg _
    have hnonneg0 : 0 ≤ (πR 0 * x 0) ^ 2 / 2 := by positivity
    by_contra hle
    push Not at hle
    have hquad_le : x ⬝ᵥ (arPrecisionStdReal lam).mulVec x ≤ 0 := hle
    have hzero0 : (πR 0 * x 0) ^ 2 / 2 = 0 := by linarith [hquad, hquad_le]
    have hzerot : (∑' m : ℕ,
        (∑ j ∈ Finset.univ.erase (0 : Fin p), πR j * μR j ^ m * x j) ^ 2) = 0 := by
      linarith [hquad, hquad_le]
    have hx0 : x 0 = 0 := by
      have hsq0 : πR 0 * x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
      exact (mul_eq_zero.mp hsq0).resolve_left (hπ_ne 0)
    have hterm0 : ∀ m : ℕ,
        (∑ j ∈ Finset.univ.erase (0 : Fin p), πR j * μR j ^ m * x j) = 0 := by
      intro m
      have hle_m := hsummable.le_tsum m (fun k _ ↦ sq_nonneg _)
      rw [hzerot] at hle_m
      exact sq_eq_zero_iff.mp (le_antisymm hle_m (sq_nonneg _))
    apply hx
    ext k
    by_cases hk0 : k = 0
    · subst hk0; exact hx0
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne p)
      subst hd
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      let V : Matrix (Fin d) (Fin d) ℝ := (Matrix.vandermonde (fun i : Fin d ↦ μR i.succ))ᵀ
      let y : Fin d → ℝ := fun i ↦ πR i.succ * x i.succ
      have hVy : V.mulVec y = 0 := by
        ext m
        simp only [V, y, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Matrix.vandermonde_apply, Pi.zero_apply]
        have hm := hterm0 m.val
        have herase : (Finset.univ.erase (0 : Fin (d + 1))).sum
            (fun i : Fin (d + 1) ↦ πR i * μR i ^ m.val * x i) =
            ∑ i : Fin d, πR i.succ * μR i.succ ^ m.val * x i.succ := by
          have hall := Fin.sum_univ_succ (fun i : Fin (d + 1) ↦ πR i * μR i ^ m.val * x i)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))] at hall
          exact add_left_cancel hall
        rw [herase] at hm
        simpa [mul_assoc, mul_left_comm, mul_comm] using hm
      have hV_unit : IsUnit V := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, Matrix.det_vandermonde]
        refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ ↦
          Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr fun h ↦ ?_)
        have hab : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp hb)
        exact hab (Fin.succ_injective _ (hμ_inj h.symm))
      have hy0 : y = 0 := by
        have h1 := congrArg V⁻¹.mulVec hVy
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          ((Matrix.isUnit_iff_isUnit_det _).mp hV_unit), Matrix.one_mulVec,
          Matrix.mulVec_zero] at h1
        exact h1
      have hyj : πR j.succ * x j.succ = 0 := congrFun hy0 j
      exact (mul_eq_zero.mp hyj).resolve_left (hπ_ne j.succ)

theorem posDef_arPrecisionReal {p : ℕ} [NeZero p] {θSeq : ℕ → Fin p → ℝ}
    {θ : Fin p → ℝ} {lam : Fin p → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (him : ∀ j : Fin p, (lam j).im = 0)
    {σSq : ℝ} (hσ : 0 < σSq) :
    (arPrecisionReal lam σSq).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun {x} hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, arPrecisionReal_def,
      Matrix.transpose_smul, transpose_arPrecisionStdReal]
  · have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp
      (posDef_arPrecisionStdReal hH1 hH21 him)).2 hx
    have hmul : star x ⬝ᵥ (arPrecisionReal lam σSq).mulVec x =
        σSq * (star x ⬝ᵥ (arPrecisionStdReal lam).mulVec x) := by
      simp only [star_trivial, arPrecisionReal_def, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
        dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul]
    exact mul_pos hσ hpos

end RealPositiveDefinite

/-! ### 4. Lagrange Denominator Formulas and Explicit Examples `p ∈ {2, 3, 4}` (`Examples`) -/

section ExplicitExamples

/-- Lagrange polynomial denominator `f_i = ∏_{j ≠ i} (λ_j - λ_i)` (`NearlyUnstable_V2.tex:350`). -/
def arLagrangeDenom {p : ℕ} (lam : Fin p → ℂ) (i : Fin p) : ℂ :=
  ∏ j ∈ Finset.univ.erase i, (lam j - lam i)

theorem arLagrangeDenom_def {p : ℕ} (lam : Fin p → ℂ) (i : Fin p) :
    arLagrangeDenom lam i = ∏ j ∈ Finset.univ.erase i, (lam j - lam i) := by rfl

theorem arEigenMatrix_inv_apply_zero_eq_div_arLagrangeDenom {p : ℕ} [NeZero p]
    {lam : Fin p → ℂ} (hinj : Function.Injective lam) (hne : ∀ i : Fin p, lam i ≠ 0)
    (i : Fin p) :
    (arEigenMatrix lam)⁻¹ i 0 = (-lam i) ^ (p - 1) / arLagrangeDenom lam i :=
  arEigenMatrix_inv_apply_zero hinj hne i

/-- General closed-form entries of `H₀` in terms of `f_i = arLagrangeDenom lam i` for all
`p = m + 2 ≥ 2` (`Examples`, `NearlyUnstable_V2.tex:348-379`). -/
theorem arPrecisionStdComplex_apply_zero_zero_eq_arLagrangeDenom {m : ℕ} {lam : Fin (m + 2) → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ i : Fin (m + 2), lam i ≠ 0) :
    arPrecisionStdComplex lam 0 0 =
      (lam 0) ^ (2 * (m + 1)) / (2 * (arLagrangeDenom lam 0) ^ 2) := by
  rw [arPrecisionStdComplex_apply_zero_zero,
    arEigenMatrix_inv_apply_zero_eq_div_arLagrangeDenom hinj hne 0]
  simp only [div_pow, ← pow_mul]
  have hneg : (-lam 0) ^ ((m + 2 - 1) * 2) = (lam 0) ^ (2 * (m + 1)) := by
    rw [show (m + 2 - 1) * 2 = (m + 1) * 2 by omega, neg_eq_neg_one_mul (lam 0),
      mul_pow, mul_comm (m + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hneg]
  ring

theorem arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom {m : ℕ} {lam : Fin (m + 2) → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ i : Fin (m + 2), lam i ≠ 0) (i j : Fin (m + 1)) :
    arPrecisionStdComplex lam i.succ j.succ =
      ((lam i.succ) ^ (m + 1) * (lam j.succ) ^ (m + 1)) /
        (arLagrangeDenom lam i.succ * arLagrangeDenom lam j.succ *
          (1 - lam i.succ * lam j.succ)) := by
  rw [arPrecisionStdComplex_apply_of_ne_of_ne lam (Fin.succ_ne_zero i) (Fin.succ_ne_zero j),
    arEigenMatrix_inv_apply_zero_eq_div_arLagrangeDenom hinj hne i.succ,
    arEigenMatrix_inv_apply_zero_eq_div_arLagrangeDenom hinj hne j.succ]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub, neg_eq_neg_one_mul (lam i.succ), neg_eq_neg_one_mul (lam j.succ), mul_pow, mul_pow]
  have hsign : ((-1 : ℂ) ^ (m + 1) * (lam i.succ) ^ (m + 1)) *
      ((-1 : ℂ) ^ (m + 1) * (lam j.succ) ^ (m + 1)) =
      (lam i.succ) ^ (m + 1) * (lam j.succ) ^ (m + 1) := by
    calc ((-1 : ℂ) ^ (m + 1) * (lam i.succ) ^ (m + 1)) *
          ((-1 : ℂ) ^ (m + 1) * (lam j.succ) ^ (m + 1))
        = ((-1 : ℂ) ^ (m + 1)) ^ 2 * ((lam i.succ) ^ (m + 1) * (lam j.succ) ^ (m + 1)) := by ring
      _ = (lam i.succ) ^ (m + 1) * (lam j.succ) ^ (m + 1) := by
        rw [← pow_mul, mul_comm (m + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [div_mul_div_comm, hsign, div_div]

/-- Explicit `p = 2` entry formulas (`Examples`, `NearlyUnstable_V2.tex:353-359`). -/
theorem arPrecisionStdComplex_fin_two {lam : Fin 2 → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ i : Fin 2, lam i ≠ 0) :
    arPrecisionStdComplex lam 0 0 =
      (lam 0) ^ 2 / (2 * (arLagrangeDenom lam 0) ^ 2) ∧
    arPrecisionStdComplex lam 0 1 = 0 ∧
    arPrecisionStdComplex lam 1 0 = 0 ∧
    arPrecisionStdComplex lam 1 1 =
      (lam 1) ^ 2 / ((arLagrangeDenom lam 1) ^ 2 * (1 - (lam 1) ^ 2)) := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · simpa using arPrecisionStdComplex_apply_zero_zero_eq_arLagrangeDenom hinj hne
  · have h :=
      arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (0 : Fin 1) (0 : Fin 1)
    simpa [sq] using h

/-- Explicit `p = 3` entry formulas (`Examples`, `NearlyUnstable_V2.tex:360-366`). -/
theorem arPrecisionStdComplex_fin_three {lam : Fin 3 → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ i : Fin 3, lam i ≠ 0) :
    arPrecisionStdComplex lam 0 0 =
      (lam 0) ^ 4 / (2 * (arLagrangeDenom lam 0) ^ 2) ∧
    arPrecisionStdComplex lam 1 1 =
      (lam 1) ^ 4 / ((arLagrangeDenom lam 1) ^ 2 * (1 - (lam 1) ^ 2)) ∧
    arPrecisionStdComplex lam 1 2 =
      ((lam 1) ^ 2 * (lam 2) ^ 2) /
        (arLagrangeDenom lam 1 * arLagrangeDenom lam 2 * (1 - lam 1 * lam 2)) ∧
    arPrecisionStdComplex lam 2 2 =
      (lam 2) ^ 4 / ((arLagrangeDenom lam 2) ^ 2 * (1 - (lam 2) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using arPrecisionStdComplex_apply_zero_zero_eq_arLagrangeDenom hinj hne
  · have h :=
      arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (0 : Fin 2) (0 : Fin 2)
    simpa only [Fin.succ_zero_eq_one, sq, ← pow_add, show 1 + 1 + (1 + 1) = 4 by rfl] using h
  · exact arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (0 : Fin 2) (1 : Fin 2)
  · have h :=
      arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (1 : Fin 2) (1 : Fin 2)
    simpa only [Fin.succ_one_eq_two, sq, ← pow_add, show 1 + 1 + (1 + 1) = 4 by rfl] using h

/-- Explicit `p = 4` entry formulas (`Examples`, `NearlyUnstable_V2.tex:368-376`). -/
theorem arPrecisionStdComplex_fin_four {lam : Fin 4 → ℂ}
    (hinj : Function.Injective lam) (hne : ∀ i : Fin 4, lam i ≠ 0) :
    arPrecisionStdComplex lam 0 0 =
      (lam 0) ^ 6 / (2 * (arLagrangeDenom lam 0) ^ 2) ∧
    arPrecisionStdComplex lam 1 1 =
      (lam 1) ^ 6 / ((arLagrangeDenom lam 1) ^ 2 * (1 - (lam 1) ^ 2)) ∧
    arPrecisionStdComplex lam 1 2 =
      ((lam 1) ^ 3 * (lam 2) ^ 3) /
        (arLagrangeDenom lam 1 * arLagrangeDenom lam 2 * (1 - lam 1 * lam 2)) ∧
    arPrecisionStdComplex lam 1 3 =
      ((lam 1) ^ 3 * (lam 3) ^ 3) /
        (arLagrangeDenom lam 1 * arLagrangeDenom lam 3 * (1 - lam 1 * lam 3)) ∧
    arPrecisionStdComplex lam 2 3 =
      ((lam 2) ^ 3 * (lam 3) ^ 3) /
        (arLagrangeDenom lam 2 * arLagrangeDenom lam 3 * (1 - lam 2 * lam 3)) ∧
    arPrecisionStdComplex lam 3 3 =
      (lam 3) ^ 6 / ((arLagrangeDenom lam 3) ^ 2 * (1 - (lam 3) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using arPrecisionStdComplex_apply_zero_zero_eq_arLagrangeDenom hinj hne
  · have h :=
      arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (0 : Fin 3) (0 : Fin 3)
    simpa [sq, show (3 : ℕ) + 3 = 6 by rfl, ← pow_add] using h
  · exact arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (0 : Fin 3) (1 : Fin 3)
  · exact arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (0 : Fin 3) (2 : Fin 3)
  · exact arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (1 : Fin 3) (2 : Fin 3)
  · have h :=
      arPrecisionStdComplex_apply_succ_succ_eq_arLagrangeDenom hinj hne (2 : Fin 3) (2 : Fin 3)
    simpa [sq, show (3 : ℕ) + 3 = 6 by rfl, ← pow_add] using h

end ExplicitExamples

/-! ### 5. Two-Unit-Root `(H₂₂)` Subblock Invertibility
(`\label{Rem_InvLam}`, `\label{Rem_ProofThm}`) -/

section TwoUnitRoots

/-- Bottom-right `(p × p)` Cauchy-type subblock under `(H₂₂)` for a `(p + 2)`-dimensional model
(`\label{Rem_InvLam}`). -/
noncomputable def arPrecisionSubblockH22 {p : ℕ} (lam : Fin (p + 2) → ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun i j : Fin p ↦
    ((arEigenMatrix lam)⁻¹ i.succ.succ 0 * (arEigenMatrix lam)⁻¹ j.succ.succ 0) /
      (1 - lam i.succ.succ * lam j.succ.succ)

/-- **Invertibility of the `(p - 2) × (p - 2)` subblock under `(H₂₂)`** (`\label{Rem_InvLam}`). -/
theorem isUnit_arPrecisionSubblockH22 {p : ℕ} {θSeq : ℕ → Fin (p + 2) → ℝ}
    {θ : Fin (p + 2) → ℝ} {lam : Fin (p + 2) → ℂ}
    (hH1 : IsHypH1 θSeq θ lam) (hH22 : IsHypH22 lam) :
    IsUnit (arPrecisionSubblockH22 lam) := by
  have hH1' := isHypH1_iff.mp hH1
  have hH22' := isHypH22_iff.mp hH22
  let x : Fin p → ℂ := fun i ↦ (lam i.succ.succ)⁻¹
  let y : Fin p → ℂ := fun j ↦ -lam j.succ.succ
  have hprod_ne : ∀ i j : Fin p, 1 - lam i.succ.succ * lam j.succ.succ ≠ 0 := by
    intro i j h0
    have h1 : lam i.succ.succ * lam j.succ.succ = 1 :=
      sub_eq_zero.mp (by linear_combination -h0)
    have hnorm : ‖lam i.succ.succ‖ * ‖lam j.succ.succ‖ = 1 := by rw [← norm_mul, h1, norm_one]
    have hli : ‖lam i.succ.succ‖ < 1 := hH22'.2.2.2 i.succ.succ (by simp)
    have hlj : ‖lam j.succ.succ‖ < 1 := hH22'.2.2.2 j.succ.succ (by simp)
    nlinarith [norm_nonneg (lam i.succ.succ), norm_nonneg (lam j.succ.succ)]
  have hxy : ∀ i j : Fin p, x i + y j ≠ 0 := by
    intro i j
    dsimp [x, y]
    have hli := hH1.lam_ne_zero i.succ.succ
    have hsub : (lam i.succ.succ)⁻¹ + -lam j.succ.succ =
        (1 - lam i.succ.succ * lam j.succ.succ) / lam i.succ.succ := by
      field_simp [hli]
      ring
    rw [hsub]
    exact div_ne_zero (hprod_ne i j) hli
  have hfac : arPrecisionSubblockH22 lam =
      Matrix.diagonal (fun i : Fin p ↦
        (arEigenMatrix lam)⁻¹ i.succ.succ 0 / lam i.succ.succ) *
      Matrix.cauchyMatrix x y *
      Matrix.diagonal (fun j : Fin p ↦ (arEigenMatrix lam)⁻¹ j.succ.succ 0) := by
    ext i j
    simp only [arPrecisionSubblockH22, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Matrix.cauchyMatrix_apply, x, y]
        have hli := hH1.lam_ne_zero i.succ.succ
        field_simp [hli]
        ring
      · intro a _ hai; simp [hai.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro b _ hbj; simp [hbj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hfac, Matrix.isUnit_iff_isUnit_det, det_mul, det_mul, det_diagonal, det_diagonal,
    isUnit_iff_ne_zero]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero
      (arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero _) (hH1.lam_ne_zero _)
  · exact det_cauchyMatrix_ne_zero hxy
      (fun i j h ↦ Fin.succ_injective _ (Fin.succ_injective _
        (hH1'.2.2.1 (inv_injective h))))
      (fun i j h ↦ Fin.succ_injective _ (Fin.succ_injective _
        (hH1'.2.2.1 (neg_injective h))))
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
      arEigenMatrix_inv_apply_zero_ne_zero hH1'.2.2.1 hH1.lam_ne_zero _

end TwoUnitRoots

end Papers.arxiv_2211_03385
