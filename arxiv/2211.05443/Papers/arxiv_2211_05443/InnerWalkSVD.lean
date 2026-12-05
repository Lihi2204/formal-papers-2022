module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05443.ParameterExistence
public import Papers.arxiv_2211_05443.SubspaceReduction

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Closed-Form SVD of the Discriminant Matrix (Section 3.2)

This module constructs and verifies the exact closed-form singular value decomposition of the
`3 × 3` discriminant matrix `D = A† B` (Section 3.2, Eqs. (19)–(20)) of Guanzhong Li and
Lvzhou Li, *Optimal exact quantum algorithm for the promised element distinctness problem*
(`arXiv:2211.05443`).

## Main definitions

* `Papers.arxiv_2211_05443.discMat`: discriminant matrix `D = A† B` of order 3.
* `Papers.arxiv_2211_05443.sigmaVal`: singular values `σ_i = cos(γ_i / 2)` for `i = 0, 1, 2`.
* `Papers.arxiv_2211_05443.svdW`, `Papers.arxiv_2211_05443.svdV`: closed-form orthonormal left
  and right singular vectors of `D`.

## Main results

* `Papers.arxiv_2211_05443.one_sub_sigmaVal_sq`: `1 - σ_i² = λ_i`.
* `Papers.arxiv_2211_05443.matA_conjTranspose_mul`,
  `Papers.arxiv_2211_05443.matB_conjTranspose_mul`: isometries `A† A = I` and `B† B = I`.
* `Papers.arxiv_2211_05443.svdW_orthonormal`, `Papers.arxiv_2211_05443.svdV_orthonormal`:
  orthonormality of the left and right singular vectors.
* `Papers.arxiv_2211_05443.discMat_mulVec_svdV`,
  `Papers.arxiv_2211_05443.discMat_conjTranspose_mulVec_svdW`: SVD equations `D v_i = σ_i w_i`
  and `D† w_i = σ_i v_i`.
* `Papers.arxiv_2211_05443.matA_mulVec_svdW_zero`: `A w₀ = |ψ₀⟩` in `ℂ⁵`.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Matrix
open scoped Matrix

/-- The `3 × 3` discriminant matrix `D = A† B` (Section 3.2). -/
@[expose] noncomputable def discMat (N r : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (matA N r)ᴴ * matB r

/-- Adjoint identity `D† = B† A`. -/
theorem discMat_conjTranspose (N r : ℕ) : (discMat N r)ᴴ = (matB r)ᴴ * matA N r := by
  simp [discMat, Matrix.conjTranspose_mul]

/-- The three singular values `σ_i = cos(γ_i / 2)` of `D = A† B` (Eq. (19)). -/
@[expose] noncomputable def sigmaVal (N r : ℕ) : Fin 3 → ℝ
  | 0 => 1
  | 1 => Real.sqrt ((1 - 1 / ((N : ℝ) - r)) * (1 - 1 / ((r : ℝ) + 1)))
  | 2 => Real.sqrt ((1 - 2 / ((N : ℝ) - r)) * (1 - 2 / ((r : ℝ) + 1)))

/-- The top singular value of `D` is `σ₀ = 1`. -/
theorem sigmaVal_zero (N r : ℕ) : sigmaVal N r 0 = 1 := by
  simp [sigmaVal]

/-- `1 - σ_i² = λ_i = i (N + 1 - i) / ((N - r)(r + 1))` for `i = 0, 1, 2`. -/
theorem one_sub_sigmaVal_sq {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (i : Fin 3) :
    1 - sigmaVal N r i ^ 2 = innerLambda N r i.val := by
  have hNr : (r : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm_pos : (0 : ℝ) < (N : ℝ) - r := by linarith
  have hq_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hm2 : (0 : ℝ) ≤ 1 - 2 / ((N : ℝ) - r) := by
    rw [sub_nonneg, div_le_one hm_pos]; linarith
  have hq2 : (0 : ℝ) ≤ 1 - 2 / ((r : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hq_pos]; linarith
  have hm1 : (0 : ℝ) ≤ 1 - 1 / ((N : ℝ) - r) := by
    rw [sub_nonneg, div_le_one hm_pos]; linarith
  have hq1 : (0 : ℝ) ≤ 1 - 1 / ((r : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hq_pos]; linarith
  fin_cases i
  · simp [sigmaVal, innerLambda_zero]
  · simp only [sigmaVal, innerLambda_eq_div]
    rw [Real.sq_sqrt (mul_nonneg hm1 hq1)]
    field_simp [hm_pos.ne', hq_pos.ne']; ring
  · simp only [sigmaVal, innerLambda_eq_div]
    rw [Real.sq_sqrt (mul_nonneg hm2 hq2)]
    field_simp [hm_pos.ne', hq_pos.ne']; ring

/-- Left singular vectors `w₀, w₁, w₂ ∈ ℝ³` of `D = A† B`. -/
@[expose] noncomputable def svdW (N r : ℕ) : Fin 3 → (Fin 3 → ℝ)
  | 0 =>
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    let d := Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))
    ![Real.sqrt (m * (m - 1)) / d,
      Real.sqrt (2 * m * (q - 1)) / d,
      Real.sqrt ((q - 1) * (q - 2)) / d]
  | 1 =>
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    let d := Real.sqrt ((N : ℝ) * ((N : ℝ) - 2))
    ![Real.sqrt (2 * (m - 1) * (q - 1)) / d,
      (q - m - 1) / d,
      -Real.sqrt (2 * m * (q - 2)) / d]
  | 2 =>
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    let d := Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2))
    ![Real.sqrt ((q - 1) * (q - 2)) / d,
      -Real.sqrt (2 * (m - 1) * (q - 2)) / d,
      Real.sqrt (m * (m - 1)) / d]

/-- Right singular vectors `v₀, v₁, v₂ ∈ ℝ³` of `D = A† B`. -/
@[expose] noncomputable def svdV (N r : ℕ) : Fin 3 → (Fin 3 → ℝ)
  | 0 =>
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    let d := Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))
    ![Real.sqrt ((m - 1) * (m - 2)) / d,
      Real.sqrt (2 * (m - 1) * q) / d,
      Real.sqrt (q * (q - 1)) / d]
  | 1 =>
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    let d := Real.sqrt ((N : ℝ) * ((N : ℝ) - 2))
    ![Real.sqrt (2 * (m - 2) * q) / d,
      (q - m + 1) / d,
      -Real.sqrt (2 * (m - 1) * (q - 1)) / d]
  | 2 =>
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    let d := Real.sqrt (((N : ℝ) - 1) * ((N : ℝ) - 2))
    ![Real.sqrt (q * (q - 1)) / d,
      -Real.sqrt (2 * (m - 2) * (q - 1)) / d,
      Real.sqrt ((m - 1) * (m - 2)) / d]

/-- `matA` has orthonormal columns (`A† A = I₃`). -/
theorem matA_conjTranspose_mul {N r : ℕ} (hN : r + 2 ≤ N) :
    (matA N r)ᴴ * matA N r = 1 := by
  have hNr : (r : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have hm_pos : (0 : ℝ) < (N : ℝ) - r := by linarith
  have hm2 : (0 : ℝ) ≤ 1 - 2 / ((N : ℝ) - r) := by
    rw [sub_nonneg, div_le_one hm_pos]; linarith
  have hm1 : (0 : ℝ) ≤ 1 - 1 / ((N : ℝ) - r) := by
    rw [sub_nonneg, div_le_one hm_pos]; linarith
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_five,
      matA_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4,
      Complex.star_def, map_zero, map_one, Complex.conj_ofReal, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, Fin.mk.injEq,
      Nat.reduceEqDiff, ↓reduceIte]
  · rw [Real.mul_self_sqrt hm2, Real.mul_self_sqrt (by positivity)]; norm_num
  · rw [Real.mul_self_sqrt hm1, Real.mul_self_sqrt (by positivity)]; norm_num

/-- `matB` has orthonormal columns (`B† B = I₃`). -/
theorem matB_conjTranspose_mul {r : ℕ} (hr : 2 ≤ r) :
    (matB r)ᴴ * matB r = 1 := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hq_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hq2 : (0 : ℝ) ≤ 1 - 2 / ((r : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hq_pos]; linarith
  have hq1 : (0 : ℝ) ≤ 1 - 1 / ((r : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hq_pos]; linarith
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_five,
      matB_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4,
      Complex.star_def, map_zero, map_one, Complex.conj_ofReal, mul_zero, zero_mul, add_zero,
      zero_add, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add, Fin.mk.injEq,
      Nat.reduceEqDiff, ↓reduceIte]
  · rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hq1]; norm_num
  · rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hq2]; norm_num

/-- Orthonormality of the left singular vectors `svdW`. -/
theorem svdW_orthonormal {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (i j : Fin 3) :
    svdW N r i ⬝ᵥ svdW N r j = if i = j then 1 else 0 := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [dotProduct_comm, this j i (by omega)]; simp [eq_comm]
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  have hmq : m + q = (N : ℝ) + 1 := by rw [hm_eq, hq_eq]; ring
  have hm2 : 2 ≤ m := by linarith [hm_eq, show (r : ℝ) + 2 ≤ N by exact_mod_cast hN]
  have hq3 : 3 ≤ q := by linarith [hq_eq, show (2 : ℝ) ≤ r by exact_mod_cast hr]
  have hN4 : (4 : ℝ) ≤ N := by linarith
  have h01 : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have h02 : 0 < (N : ℝ) * ((N : ℝ) - 2) := by nlinarith
  have h12 : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
  have hsq_eq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) :=
    fun a b ha _ ↦ (Real.sqrt_mul ha b).symm
  fin_cases i <;> fin_cases j <;>
    simp only [svdW, ← hm_eq, ← hq_eq, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff,
      ↓reduceIte]
  all_goals try (exfalso; dsimp only at hij; omega)
  · field_simp [(Real.sqrt_pos.mpr h01).ne']
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith),
      Real.sq_sqrt (by nlinarith), Real.sq_sqrt h01.le]
    nlinarith [hmq]
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
      div_eq_zero_iff]
    left
    rw [mul_neg, hsq_eq _ _ (by nlinarith) (by nlinarith), hsq_eq _ _ (by nlinarith) (by nlinarith)]
    have h1 : Real.sqrt (m * (m - 1) * (2 * (m - 1) * (q - 1))) =
        (m - 1) * Real.sqrt (2 * m * (q - 1)) := by
      rw [show m * (m - 1) * (2 * (m - 1) * (q - 1)) = (m - 1) ^ 2 * (2 * m * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt ((q - 1) * (q - 2) * (2 * m * (q - 2))) =
        (q - 2) * Real.sqrt (2 * m * (q - 1)) := by
      rw [show (q - 1) * (q - 2) * (2 * m * (q - 2)) = (q - 2) ^ 2 * (2 * m * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h1, h2]; ring
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
      div_eq_zero_iff]
    left
    rw [mul_neg, hsq_eq _ _ (by nlinarith) (by nlinarith), hsq_eq _ _ (by nlinarith) (by nlinarith),
      hsq_eq _ _ (by nlinarith) (by nlinarith)]
    have h1 : m * (m - 1) * ((q - 1) * (q - 2)) = (q - 1) * (q - 2) * (m * (m - 1)) := by ring
    have h2 : 2 * m * (q - 1) * (2 * (m - 1) * (q - 2)) =
        2 ^ 2 * (m * (m - 1) * ((q - 1) * (q - 2))) := by ring
    rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← h1]; ring
  · field_simp [(Real.sqrt_pos.mpr h02).ne']
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith), Real.sq_sqrt h02.le]
    nlinarith [hmq]
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
      div_eq_zero_iff]
    left
    rw [mul_neg, neg_mul, hsq_eq _ _ (by nlinarith) (by nlinarith),
      hsq_eq _ _ (by nlinarith) (by nlinarith)]
    have h1 : Real.sqrt (2 * (m - 1) * (q - 1) * ((q - 1) * (q - 2))) =
        (q - 1) * Real.sqrt (2 * (m - 1) * (q - 2)) := by
      rw [show 2 * (m - 1) * (q - 1) * ((q - 1) * (q - 2)) =
        (q - 1) ^ 2 * (2 * (m - 1) * (q - 2)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (2 * m * (q - 2) * (m * (m - 1))) =
        m * Real.sqrt (2 * (m - 1) * (q - 2)) := by
      rw [show 2 * m * (q - 2) * (m * (m - 1)) = m ^ 2 * (2 * (m - 1) * (q - 2)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h1, h2]; ring
  · field_simp [(Real.sqrt_pos.mpr h12).ne']
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith),
      Real.sq_sqrt (by nlinarith), Real.sq_sqrt h12.le]
    nlinarith [hmq]

/-- Orthonormality of the right singular vectors `svdV`. -/
theorem svdV_orthonormal {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (i j : Fin 3) :
    svdV N r i ⬝ᵥ svdV N r j = if i = j then 1 else 0 := by
  wlog hij : i.val ≤ j.val generalizing i j
  · rw [dotProduct_comm, this j i (by omega)]; simp [eq_comm]
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  have hmq : m + q = (N : ℝ) + 1 := by rw [hm_eq, hq_eq]; ring
  have hm2 : 2 ≤ m := by linarith [hm_eq, show (r : ℝ) + 2 ≤ N by exact_mod_cast hN]
  have hq3 : 3 ≤ q := by linarith [hq_eq, show (2 : ℝ) ≤ r by exact_mod_cast hr]
  have hN4 : (4 : ℝ) ≤ N := by linarith
  have h01 : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have h02 : 0 < (N : ℝ) * ((N : ℝ) - 2) := by nlinarith
  have h12 : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
  have hsq_eq : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) :=
    fun a b ha _ ↦ (Real.sqrt_mul ha b).symm
  fin_cases i <;> fin_cases j <;>
    simp only [svdV, ← hm_eq, ← hq_eq, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.mk.injEq, Nat.reduceEqDiff,
      ↓reduceIte]
  all_goals try (exfalso; dsimp only at hij; omega)
  · field_simp [(Real.sqrt_pos.mpr h01).ne']
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith),
      Real.sq_sqrt (by nlinarith), Real.sq_sqrt h01.le]
    nlinarith [hmq]
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
      div_eq_zero_iff]
    left
    rw [mul_neg, hsq_eq _ _ (by nlinarith) (by nlinarith), hsq_eq _ _ (by nlinarith) (by nlinarith)]
    have h1 : Real.sqrt ((m - 1) * (m - 2) * (2 * (m - 2) * q)) =
        (m - 2) * Real.sqrt (2 * (m - 1) * q) := by
      rw [show (m - 1) * (m - 2) * (2 * (m - 2) * q) = (m - 2) ^ 2 * (2 * (m - 1) * q) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (q * (q - 1) * (2 * (m - 1) * (q - 1))) =
        (q - 1) * Real.sqrt (2 * (m - 1) * q) := by
      rw [show q * (q - 1) * (2 * (m - 1) * (q - 1)) = (q - 1) ^ 2 * (2 * (m - 1) * q) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h1, h2]; ring
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
      div_eq_zero_iff]
    left
    rw [mul_neg, hsq_eq _ _ (by nlinarith) (by nlinarith), hsq_eq _ _ (by nlinarith) (by nlinarith),
      hsq_eq _ _ (by nlinarith) (by nlinarith)]
    have h1 : (m - 1) * (m - 2) * (q * (q - 1)) = q * (q - 1) * ((m - 1) * (m - 2)) := by ring
    have h2 : 2 * (m - 1) * q * (2 * (m - 2) * (q - 1)) =
        2 ^ 2 * ((m - 1) * (m - 2) * (q * (q - 1))) := by ring
    rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← h1]; ring
  · field_simp [(Real.sqrt_pos.mpr h02).ne']
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith), Real.sq_sqrt h02.le]
    nlinarith [hmq]
  · rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, ← add_div, ← add_div,
      div_eq_zero_iff]
    left
    rw [mul_neg, neg_mul, hsq_eq _ _ (by nlinarith) (by nlinarith),
      hsq_eq _ _ (by nlinarith) (by nlinarith)]
    have h1 : Real.sqrt (2 * (m - 2) * q * (q * (q - 1))) =
        q * Real.sqrt (2 * (m - 2) * (q - 1)) := by
      rw [show 2 * (m - 2) * q * (q * (q - 1)) = q ^ 2 * (2 * (m - 2) * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (2 * (m - 1) * (q - 1) * ((m - 1) * (m - 2))) =
        (m - 1) * Real.sqrt (2 * (m - 2) * (q - 1)) := by
      rw [show 2 * (m - 1) * (q - 1) * ((m - 1) * (m - 2)) =
        (m - 1) ^ 2 * (2 * (m - 2) * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h1, h2]; ring
  · field_simp [(Real.sqrt_pos.mpr h12).ne']
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith),
      Real.sq_sqrt (by nlinarith), Real.sq_sqrt h12.le]
    nlinarith [hmq]

private lemma sqrt_mul_sqrt {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) :=
  (Real.sqrt_mul hx y).symm

private lemma svd_mq_bounds {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    2 ≤ (N : ℝ) - r ∧ 3 ≤ (r : ℝ) + 1 ∧ 0 < (N : ℝ) - r ∧ 0 < (r : ℝ) + 1 := by
  have hNr : (r : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma discMat_apply {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (a b : Fin 3) :
    let m : ℝ := (N : ℝ) - r
    let q : ℝ := (r : ℝ) + 1
    discMat N r a b =
      match a.val, b.val with
      | 0, 0 => ((Real.sqrt ((m - 2) / m) : ℝ) : ℂ)
      | 0, 1 => ((Real.sqrt (2 / (m * q)) : ℝ) : ℂ)
      | 1, 1 => ((Real.sqrt ((m - 1) * (q - 1) / (m * q)) : ℝ) : ℂ)
      | 1, 2 => ((Real.sqrt (2 / (m * q)) : ℝ) : ℂ)
      | 2, 2 => ((Real.sqrt ((q - 2) / q) : ℝ) : ℂ)
      | _, _ => 0 := by
  obtain ⟨hm2, hq3, hm_pos, hq_pos⟩ := svd_mq_bounds hr hN
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  have h1m2 : 1 - 2 / m = (m - 2) / m := by field_simp [hm_pos.ne']
  have h1m1 : 1 - 1 / m = (m - 1) / m := by field_simp [hm_pos.ne']
  have h1q1 : 1 - 1 / q = (q - 1) / q := by field_simp [hq_pos.ne']
  have h1q2 : 1 - 2 / q = (q - 2) / q := by field_simp [hq_pos.ne']
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  fin_cases a <;> fin_cases b <;>
    simp only [discMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_five,
      matA_apply, matB_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4,
      ← hm_eq, ← hq_eq, Complex.star_def, map_zero, map_one, Complex.conj_ofReal, mul_zero,
      zero_mul, add_zero, zero_add, mul_one, one_mul, ← Complex.ofReal_mul]
  · congr 1; exact congrArg Real.sqrt h1m2
  · congr 1; rw [sqrt_mul_sqrt (by positivity) (by positivity)]; congr 1; ring
  · congr 1
    rw [h1m1, h1q1, sqrt_mul_sqrt (div_nonneg (by linarith) hm_pos.le)
      (div_nonneg (by linarith) hq_pos.le)]
    congr 1; ring
  · congr 1; rw [sqrt_mul_sqrt (by positivity) (by positivity)]; congr 1; ring
  · congr 1; exact congrArg Real.sqrt h1q2

private lemma discMat_mulVec_ofReal_eq {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N)
    (v w : Fin 3 → ℝ) (σ : ℝ)
    (h0 : let m : ℝ := (N : ℝ) - r; let q : ℝ := (r : ℝ) + 1
      Real.sqrt ((m - 2) / m) * v 0 + Real.sqrt (2 / (m * q)) * v 1 = σ * w 0)
    (h1 : let m : ℝ := (N : ℝ) - r; let q : ℝ := (r : ℝ) + 1
      Real.sqrt ((m - 1) * (q - 1) / (m * q)) * v 1 + Real.sqrt (2 / (m * q)) * v 2 = σ * w 1)
    (h2 : let q : ℝ := (r : ℝ) + 1
      Real.sqrt ((q - 2) / q) * v 2 = σ * w 2) :
    discMat N r *ᵥ (fun k ↦ (v k : ℂ)) = (σ : ℂ) • (fun k ↦ (w k : ℂ)) := by
  have hD := discMat_apply hr hN
  have hf2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  ext k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hD]
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, hf2, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      zero_mul, add_zero, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  · exact congrArg Complex.ofReal h0
  · exact congrArg Complex.ofReal h1
  · exact congrArg Complex.ofReal h2

private lemma discMat_mulVec_svdV_zero {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    discMat N r *ᵥ (fun k ↦ (svdV N r 0 k : ℂ)) =
      (sigmaVal N r 0 : ℂ) • (fun k ↦ (svdW N r 0 k : ℂ)) := by
  obtain ⟨hm2, hq3, hm_pos, hq_pos⟩ := svd_mq_bounds hr hN
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  refine discMat_mulVec_ofReal_eq hr hN _ _ _ ?_ ?_ ?_ <;>
    simp only [svdV, svdW, sigmaVal, ← hm_eq, ← hq_eq, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
  · rw [mul_div_assoc', mul_div_assoc', ← add_div]; congr 1
    rw [Real.sqrt_div (by linarith), Real.sqrt_div (by norm_num),
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by linarith) (by nlinarith), sqrt_mul_sqrt (by norm_num) (by nlinarith),
      Real.sqrt_mul hm_pos.le q]
    have h1 : Real.sqrt ((m - 2) * ((m - 1) * (m - 2))) = (m - 2) * Real.sqrt (m - 1) := by
      rw [show (m - 2) * ((m - 1) * (m - 2)) = (m - 2) ^ 2 * (m - 1) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (2 * (2 * (m - 1) * q)) = 2 * Real.sqrt (m - 1) * Real.sqrt q := by
      rw [show 2 * (2 * (m - 1) * q) = 2 ^ 2 * ((m - 1) * q) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by linarith) q]; ring
    rw [h1, h2, Real.sqrt_mul hm_pos.le (m - 1)]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']
    rw [Real.sq_sqrt hm_pos.le]; ring
  · rw [mul_div_assoc', mul_div_assoc', ← add_div]; congr 1
    rw [Real.sqrt_div (by nlinarith), Real.sqrt_div (by norm_num),
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by nlinarith) (by nlinarith), sqrt_mul_sqrt (by norm_num) (by nlinarith)]
    have h1 : Real.sqrt ((m - 1) * (q - 1) * (2 * (m - 1) * q)) =
        (m - 1) * Real.sqrt (2 * (q - 1) * q) := by
      rw [show (m - 1) * (q - 1) * (2 * (m - 1) * q) = (m - 1) ^ 2 * (2 * (q - 1) * q) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (2 * (q * (q - 1))) = Real.sqrt (2 * (q - 1) * q) := by congr 1; ring
    have h3 : Real.sqrt (2 * (q - 1) * q) = Real.sqrt (2 * (q - 1)) * Real.sqrt q :=
      Real.sqrt_mul (by linarith) q
    have h4 : Real.sqrt (m * q) = Real.sqrt m * Real.sqrt q := Real.sqrt_mul hm_pos.le q
    have h5 : Real.sqrt (2 * m * (q - 1)) = Real.sqrt m * Real.sqrt (2 * (q - 1)) := by
      rw [show 2 * m * (q - 1) = m * (2 * (q - 1)) by ring, Real.sqrt_mul hm_pos.le]
    rw [h1, h2, h3, h4, h5]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']
    rw [Real.sq_sqrt hm_pos.le]; ring
  · rw [mul_div_assoc']; congr 1
    rw [Real.sqrt_div (by linarith), div_mul_eq_mul_div,
      sqrt_mul_sqrt (by linarith) (by nlinarith),
      show (q - 2) * (q * (q - 1)) = q * ((q - 1) * (q - 2)) by ring, Real.sqrt_mul hq_pos.le]
    field_simp [(Real.sqrt_pos.mpr hq_pos).ne']

private lemma discMat_mulVec_svdV_one {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    discMat N r *ᵥ (fun k ↦ (svdV N r 1 k : ℂ)) =
      (sigmaVal N r 1 : ℂ) • (fun k ↦ (svdW N r 1 k : ℂ)) := by
  obtain ⟨hm2, hq3, hm_pos, hq_pos⟩ := svd_mq_bounds hr hN
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  have h1m1 : 1 - 1 / m = (m - 1) / m := by field_simp [hm_pos.ne']
  have h1q1 : 1 - 1 / q = (q - 1) / q := by field_simp [hq_pos.ne']
  refine discMat_mulVec_ofReal_eq hr hN _ _ _ ?_ ?_ ?_ <;>
    simp only [svdV, svdW, sigmaVal, ← hm_eq, ← hq_eq, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [h1m1, h1q1, mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div]; congr 1
    rw [Real.sqrt_div (by linarith), Real.sqrt_div (by norm_num),
      div_mul_div_comm (m - 1) m (q - 1) q,
      Real.sqrt_div (by nlinarith), div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by linarith) (by nlinarith), sqrt_mul_sqrt (by nlinarith) (by nlinarith),
      Real.sqrt_mul hm_pos.le q]
    have h1 : Real.sqrt ((m - 2) * (2 * (m - 2) * q)) = (m - 2) * Real.sqrt 2 * Real.sqrt q := by
      rw [show (m - 2) * (2 * (m - 2) * q) = (m - 2) ^ 2 * (2 * q) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith),
        Real.sqrt_mul (by norm_num) q]; ring
    have h2 : Real.sqrt ((m - 1) * (q - 1) * (2 * (m - 1) * (q - 1))) =
        (m - 1) * (q - 1) * Real.sqrt 2 := by
      rw [show (m - 1) * (q - 1) * (2 * (m - 1) * (q - 1)) = ((m - 1) * (q - 1)) ^ 2 * 2 by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith)]
    rw [h1, h2]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']
    rw [Real.sq_sqrt hq_pos.le]; ring
  · rw [h1m1, h1q1, mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div]; congr 1
    rw [div_mul_div_comm (m - 1) m (q - 1) q,
      Real.sqrt_div (by nlinarith), Real.sqrt_div (by norm_num)]
    have h1 : Real.sqrt 2 * Real.sqrt (2 * (m - 1) * (q - 1)) =
        2 * Real.sqrt ((m - 1) * (q - 1)) := by
      rw [sqrt_mul_sqrt (by norm_num) (by nlinarith),
        show 2 * (2 * (m - 1) * (q - 1)) = 2 ^ 2 * ((m - 1) * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [mul_neg, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, h1]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hm_pos hq_pos)).ne']; ring
  · rw [h1m1, h1q1, mul_div_assoc', mul_div_assoc']; congr 1
    rw [div_mul_div_comm (m - 1) m (q - 1) q,
      Real.sqrt_div (by linarith), Real.sqrt_div (by nlinarith),
      mul_neg, mul_neg, div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by linarith) (by nlinarith), sqrt_mul_sqrt (by nlinarith) (by nlinarith),
      Real.sqrt_mul hm_pos.le q,
      show (q - 2) * (2 * (m - 1) * (q - 1)) = (m - 1) * (q - 1) * (2 * (q - 2)) by ring,
      show (m - 1) * (q - 1) * (2 * m * (q - 2)) = m * ((m - 1) * (q - 1) * (2 * (q - 2))) by ring,
      Real.sqrt_mul hm_pos.le]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']

private lemma discMat_mulVec_svdV_two {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    discMat N r *ᵥ (fun k ↦ (svdV N r 2 k : ℂ)) =
      (sigmaVal N r 2 : ℂ) • (fun k ↦ (svdW N r 2 k : ℂ)) := by
  obtain ⟨hm2, hq3, hm_pos, hq_pos⟩ := svd_mq_bounds hr hN
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  have h1m2 : 1 - 2 / m = (m - 2) / m := by field_simp [hm_pos.ne']
  have h1q2 : 1 - 2 / q = (q - 2) / q := by field_simp [hq_pos.ne']
  refine discMat_mulVec_ofReal_eq hr hN _ _ _ ?_ ?_ ?_ <;>
    simp only [svdV, svdW, sigmaVal, ← hm_eq, ← hq_eq, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · rw [h1m2, h1q2, mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div]; congr 1
    rw [div_mul_div_comm (m - 2) m (q - 2) q,
      Real.sqrt_div (by linarith), Real.sqrt_div (by norm_num), Real.sqrt_div (by nlinarith),
      mul_neg, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by linarith) (by nlinarith), sqrt_mul_sqrt (by norm_num) (by nlinarith),
      sqrt_mul_sqrt (by nlinarith) (by nlinarith), Real.sqrt_mul hm_pos.le q]
    have h1 : Real.sqrt ((m - 2) * (q * (q - 1))) =
        Real.sqrt q * Real.sqrt ((m - 2) * (q - 1)) := by
      rw [show (m - 2) * (q * (q - 1)) = q * ((m - 2) * (q - 1)) by ring, Real.sqrt_mul hq_pos.le]
    have h2 : Real.sqrt (2 * (2 * (m - 2) * (q - 1))) = 2 * Real.sqrt ((m - 2) * (q - 1)) := by
      rw [show 2 * (2 * (m - 2) * (q - 1)) = 2 ^ 2 * ((m - 2) * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : Real.sqrt ((m - 2) * (q - 2) * ((q - 1) * (q - 2))) =
        (q - 2) * Real.sqrt ((m - 2) * (q - 1)) := by
      rw [show (m - 2) * (q - 2) * ((q - 1) * (q - 2)) = (q - 2) ^ 2 * ((m - 2) * (q - 1)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    rw [h1, h2, h3]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']
    rw [Real.sq_sqrt hq_pos.le]; ring
  · rw [h1m2, h1q2, mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div]; congr 1
    rw [div_mul_div_comm (m - 2) m (q - 2) q,
      Real.sqrt_div (by nlinarith), Real.sqrt_div (by norm_num), Real.sqrt_div (by nlinarith),
      mul_neg, mul_neg, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by nlinarith) (by nlinarith), sqrt_mul_sqrt (by norm_num) (by nlinarith),
      sqrt_mul_sqrt (by nlinarith) (by nlinarith)]
    have h1 : Real.sqrt ((m - 1) * (q - 1) * (2 * (m - 2) * (q - 1))) =
        (q - 1) * Real.sqrt (2 * (m - 1) * (m - 2)) := by
      rw [show (m - 1) * (q - 1) * (2 * (m - 2) * (q - 1)) =
        (q - 1) ^ 2 * (2 * (m - 1) * (m - 2)) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)]
    have h2 : Real.sqrt (2 * ((m - 1) * (m - 2))) = Real.sqrt (2 * (m - 1) * (m - 2)) := by
      congr 1; ring
    have h3 : Real.sqrt ((m - 2) * (q - 2) * (2 * (m - 1) * (q - 2))) =
        (q - 2) * Real.sqrt (2 * (m - 1) * (m - 2)) := by
      rw [show (m - 2) * (q - 2) * (2 * (m - 1) * (q - 2)) =
        (q - 2) ^ 2 * (2 * (m - 1) * (m - 2)) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by linarith)]
    rw [h1, h2, h3]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hm_pos hq_pos)).ne']; ring
  · rw [h1m2, h1q2, mul_div_assoc', mul_div_assoc']; congr 1
    rw [div_mul_div_comm (m - 2) m (q - 2) q,
      Real.sqrt_div (by linarith), Real.sqrt_div (by nlinarith),
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      sqrt_mul_sqrt (by linarith) (by nlinarith), sqrt_mul_sqrt (by nlinarith) (by nlinarith),
      Real.sqrt_mul hm_pos.le q,
      show (m - 2) * (q - 2) * (m * (m - 1)) = m * ((q - 2) * ((m - 1) * (m - 2))) by ring,
      Real.sqrt_mul hm_pos.le]
    field_simp [(Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr hq_pos).ne']

/-- **SVD Equation 1**: `D *ᵥ v_i = σ_i • w_i` for `i = 0, 1, 2`. -/
theorem discMat_mulVec_svdV {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (i : Fin 3) :
    discMat N r *ᵥ (fun k ↦ (svdV N r i k : ℂ)) =
      (sigmaVal N r i : ℂ) • (fun k ↦ (svdW N r i k : ℂ)) := by
  fin_cases i
  · exact discMat_mulVec_svdV_zero hr hN
  · exact discMat_mulVec_svdV_one hr hN
  · exact discMat_mulVec_svdV_two hr hN

/-- **SVD Equation 2**: `D† *ᵥ w_i = σ_i • v_i` for `i = 0, 1, 2`. -/
theorem discMat_conjTranspose_mulVec_svdW {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) (i : Fin 3) :
    (discMat N r)ᴴ *ᵥ (fun k ↦ (svdW N r i k : ℂ)) =
      (sigmaVal N r i : ℂ) • (fun k ↦ (svdV N r i k : ℂ)) := by
  let W : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k j ↦ (svdW N r j k : ℂ)
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k j ↦ (svdV N r j k : ℂ)
  let S : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun j ↦ (sigmaVal N r j : ℂ)
  have hW_orth : Wᴴ * W = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.one_apply]
    have := svdW_orthonormal hr hN a b
    rw [dotProduct] at this; rw [this]; split_ifs <;> simp
  have hV_orth : Vᴴ * V = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Matrix.one_apply]
    have := svdV_orthonormal hr hN a b
    rw [dotProduct] at this; rw [this]; split_ifs <;> simp
  have hDV : discMat N r * V = W * S := by
    ext k j
    have hj := congrFun (discMat_mulVec_svdV hr hN j) k
    simp only [Matrix.mul_apply, W, V, S, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
    simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  have hDW : (discMat N r)ᴴ * W = V * S := by
    have hV_mul : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_orth
    have hD_eq : discMat N r = W * S * Vᴴ := by
      calc discMat N r = discMat N r * (V * Vᴴ) := by rw [hV_mul, mul_one]
        _ = (discMat N r * V) * Vᴴ := by rw [Matrix.mul_assoc]
        _ = W * S * Vᴴ := by rw [hDV]
    have hS_herm : Sᴴ = S := by
      ext a b
      by_cases h : a = b
      · subst h; simp [S]
      · simp [S, Matrix.conjTranspose_apply, h, Ne.symm h]
    calc (discMat N r)ᴴ * W = (W * S * Vᴴ)ᴴ * W := by rw [hD_eq]
      _ = V * Sᴴ * Wᴴ * W := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V * S * (Wᴴ * W) := by rw [hS_herm, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = V * S := by rw [hW_orth, mul_one]
  ext k
  have hk := congrFun (congrFun hDW k) i
  simp only [Matrix.mul_apply, W, V, S, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte] at hk
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hk

/-- `A *ᵥ w₀ = |ψ₀⟩` in the 5-dimensional basis `ℋ₀`. -/
theorem matA_mulVec_svdW_zero {N r : ℕ} (hr : 2 ≤ r) (hN : r + 2 ≤ N) :
    matA N r *ᵥ (fun k ↦ (svdW N r 0 k : ℂ)) = (psiZero5 N r).ofLp := by
  set m : ℝ := (N : ℝ) - r with hm_eq
  set q : ℝ := (r : ℝ) + 1 with hq_eq
  have hNr : (r : ℝ) + 2 ≤ N := by exact_mod_cast hN
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hm2 : 2 ≤ m := by linarith [hm_eq]
  have hq3 : 3 ≤ q := by linarith [hq_eq]
  have hm_pos : 0 < m := by linarith
  have hN_pos : (0 : ℝ) < N := by linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h4 := etaCard_ratio_4_total hr hN
  have h43 := etaCard_ratio_4_3 hr hN
  have h21 := etaCard_ratio_2_1 hr hN
  have h23 := etaCard_ratio_2_3 hN
  have h01 := etaCard_ratio_0_1 hN
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h3 : (etaCardFormula N r 3 : ℝ) / (Fintype.card (QJVertex N r) : ℝ) =
      2 * (r : ℝ) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have h : (etaCardFormula N r 3 : ℝ) = 2 * (etaCardFormula N r 4 : ℝ) / ((r : ℝ) - 1) := by
      field_simp [hrm1_pos.ne']; linarith
    have h' : (etaCardFormula N r 3 : ℝ) / (Fintype.card (QJVertex N r) : ℝ) =
        2 / ((r : ℝ) - 1) * ((etaCardFormula N r 4 : ℝ) / (Fintype.card (QJVertex N r) : ℝ)) := by
      rw [h]; ring
    rw [h', h4]; field_simp [hrm1_pos.ne', hN_pos.ne', hN1_pos.ne']
  have h2 : (etaCardFormula N r 2 : ℝ) / (Fintype.card (QJVertex N r) : ℝ) =
      2 * (r : ℝ) * (m - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [h23, mul_div_right_comm, h3]; ring
  have h1 : (etaCardFormula N r 1 : ℝ) / (Fintype.card (QJVertex N r) : ℝ) =
      2 * (m - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have h : (etaCardFormula N r 1 : ℝ) = (etaCardFormula N r 2 : ℝ) / (r : ℝ) := by
      field_simp [hr_pos.ne']; linarith
    rw [h, div_div, mul_comm (r : ℝ), ← div_div, h2]
    field_simp [hr_pos.ne', hN_pos.ne', hN1_pos.ne']
  have h0 : (etaCardFormula N r 0 : ℝ) / (Fintype.card (QJVertex N r) : ℝ) =
      (m - 1) * (m - 2) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    have h : (etaCardFormula N r 0 : ℝ) = (etaCardFormula N r 1 : ℝ) * (m - 2) / 2 := by
      linarith
    rw [h, div_div, mul_comm (2 : ℝ), ← div_div, mul_div_right_comm, h1]
    field_simp [hN_pos.ne', hN1_pos.ne']
  have h1m2 : 1 - 2 / m = (m - 2) / m := by field_simp [hm_pos.ne']
  have h1m1 : 1 - 1 / m = (m - 1) / m := by field_simp [hm_pos.ne']
  have hf2 : (⟨2, by omega⟩ : Fin 5) = 2 := rfl
  have hf3 : (⟨3, by omega⟩ : Fin 5) = 3 := rfl
  have hf4 : (⟨4, by omega⟩ : Fin 5) = 4 := rfl
  have hv3 : (3 : Fin 5).val = 3 := rfl
  have hv4 : (4 : Fin 5).val = 4 := rfl
  ext c
  fin_cases c <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matA_apply, svdW,
      Fin.zero_eta, Fin.mk_one, hf2, hf3, hf4, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv4,
      ← hm_eq, ← hq_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      psiZero5_apply, zero_mul, add_zero, zero_add, one_mul, ← Complex.ofReal_mul] <;>
    congr 1
  · rw [h0, h1m2, mul_div_assoc', ← Real.sqrt_mul (div_nonneg (by linarith) hm_pos.le),
      Real.sqrt_div (mul_nonneg (by linarith) (by linarith))]
    congr 2; field_simp [hm_pos.ne']
  · rw [h1, mul_div_assoc', ← Real.sqrt_mul (by positivity),
      Real.sqrt_div (mul_nonneg (by norm_num) (by linarith))]
    congr 2; field_simp [hm_pos.ne']
  · rw [h2, h1m1, mul_div_assoc', ← Real.sqrt_mul (div_nonneg (by linarith) hm_pos.le),
      Real.sqrt_div (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) (by linarith))]
    congr 2; rw [hq_eq]; field_simp [hm_pos.ne']; ring
  · rw [h3, mul_div_assoc', ← Real.sqrt_mul (by positivity),
      Real.sqrt_div (mul_nonneg (by norm_num) hr_pos.le)]
    congr 2; rw [hq_eq]; field_simp [hm_pos.ne']; ring
  · rw [h4, Real.sqrt_div (mul_nonneg hr_pos.le hrm1_pos.le)]
    congr 2; rw [hq_eq]; ring

end Papers.arxiv_2211_05443
