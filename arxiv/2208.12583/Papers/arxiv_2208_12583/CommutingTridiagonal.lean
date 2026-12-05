/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dirckx, D. Huybrechs, R. Ongenae, "On
   the Computation of the SVD of Fourier Submatrices", arXiv:2208.12583,
   https://arxiv.org/abs/2208.12583, DOI: https://doi.org/10.1007/s10915-023-02171-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12583.PeriodicProlate
public import Papers.arxiv_2208_12583.ProlateTridiag

/-!
# Commutation of Grünbaum's Tridiagonal Matrix with the Periodic Prolate Matrix

Formalization of Section 2.3 (`\label{ss:tridiag}`, lines 161–180) of Simon Dirckx, Daan Huybrechs,
and Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), proving the unconditional intertwining of
`centeredFourierWindow` with `prolateTridiag`, Grünbaum's commutation relations between
`prolateTridiag` and `periodicProlateMatrix` (in both `(p, q)` and `(q, p)`), eigenvector
inheritance and simultaneous diagonalization, intertwining transfer of eigenvectors across `C` and
`Cᴴ`, and concrete positive and non-converse witnesses.

## Main declarations

- **Unconditional intertwining with `centeredFourierWindow` (`C`)**:
  - `centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul`,
  - `conjTranspose_centeredFourierWindow_mul_prolateTridiag`,
  - `commute_prolateTridiag_map_conjTranspose_centeredFourierWindow_mul_self`,
  - `commute_prolateTridiag_map_centeredFourierWindow_mul_conjTranspose`.
- **Grünbaum's commutation relations (`fouriersub.tex:175–178`)**:
  - `commute_prolateTridiag_periodicProlateMatrix`,
  - `prolateTridiag_mul_periodicProlateMatrix_sub`,
  - `commute_prolateTridiag_periodicProlateMatrix_swap`,
  - `prolateTridiag_mul_periodicProlateMatrix_sub_swap`,
  - `commute_prolateTridiag_map_periodicProlateMatrix_map`,
  - `commute_toEuclideanLin_prolateTridiag_periodicProlateMatrix`.
- **Eigenvector inheritance, intertwining transfer, and simultaneous diagonalization**:
  - `exists_smul_periodicProlateMatrix_of_prolateTridiag`,
  - `exists_nonneg_le_smul_periodicProlateMatrix_of_prolateTridiag`,
  - `exists_real_smul_periodicProlateMatrix_map_of_prolateTridiag_map`,
  - `exists_smul_eigenvectorBasis_periodicProlateMatrix`,
  - `exists_smul_eigenvectorBasis_periodicProlateMatrix_swap`,
  - `exists_diag_periodicProlateMatrix_of_prolateTridiag`,
  - `exists_diag_periodicProlateMatrix_of_prolateTridiag_swap`,
  - `prolateTridiag_map_mulVec_centeredFourierWindow_mulVec`,
  - `prolateTridiag_map_mulVec_conjTranspose_centeredFourierWindow_mulVec`,
  - `centeredFourierWindow_mulVec_norm_sq_of_periodicProlateMatrix`,
  - `centeredFourierWindow_mulVec_ne_zero_of_periodicProlateMatrix_pos`.
- **Concrete commutation and non-converse witnesses**:
  - `commutingTridiagonal_three_two_two_witness`,
  - `periodicProlateMatrix_four_three_three_nonconverse_witness`.

## Source correspondence

- `fouriersub.tex`, Section 2.3 (`\label{ss:tridiag}`,
  lines 161–180):
  - Commutation relations `J(p, q) S(p, q) - S(p, q) J(p, q) = 0` and
    `J(q, p) S(q, p) - S(q, p) J(q, p) = 0` (`fouriersub.tex:175–178`):
    `centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul`,
    `conjTranspose_centeredFourierWindow_mul_prolateTridiag`,
    `commute_prolateTridiag_map_conjTranspose_centeredFourierWindow_mul_self`,
    `commute_prolateTridiag_map_centeredFourierWindow_mul_conjTranspose`,
    `commute_prolateTridiag_periodicProlateMatrix`,
    `prolateTridiag_mul_periodicProlateMatrix_sub`,
    `commute_prolateTridiag_periodicProlateMatrix_swap`,
    `prolateTridiag_mul_periodicProlateMatrix_sub_swap`,
    `commute_prolateTridiag_map_periodicProlateMatrix_map`,
    `commute_toEuclideanLin_prolateTridiag_periodicProlateMatrix`.
  - Eigenvectors of `J(p, q)` are eigenvectors of `S(p, q)` (and flipped `(q, p)`), simultaneous
    diagonalization, and intertwining transfer (`fouriersub.tex:179–180`):
    `exists_smul_periodicProlateMatrix_of_prolateTridiag`,
    `exists_nonneg_le_smul_periodicProlateMatrix_of_prolateTridiag`,
    `exists_real_smul_periodicProlateMatrix_map_of_prolateTridiag_map`,
    `exists_smul_eigenvectorBasis_periodicProlateMatrix`,
    `exists_smul_eigenvectorBasis_periodicProlateMatrix_swap`,
    `exists_diag_periodicProlateMatrix_of_prolateTridiag`,
    `exists_diag_periodicProlateMatrix_of_prolateTridiag_swap`,
    `prolateTridiag_map_mulVec_centeredFourierWindow_mulVec`,
    `prolateTridiag_map_mulVec_conjTranspose_centeredFourierWindow_mulVec`,
    `centeredFourierWindow_mulVec_norm_sq_of_periodicProlateMatrix`,
    `centeredFourierWindow_mulVec_ne_zero_of_periodicProlateMatrix_pos`,
    `commutingTridiagonal_three_two_two_witness`.
  - Non-converse due to repeated eigenvalues of `S(p, q)` (`fouriersub.tex:179`):
    `periodicProlateMatrix_four_three_three_nonconverse_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### 1. Unconditional Intertwining with `centeredFourierWindow` -/

section Intertwining

private noncomputable def prolateAngle (N n : ℕ) (i : Fin n) : ℝ :=
  Real.pi * (2 * (i : ℝ) + 1 - (n : ℝ)) / (N : ℝ)

private noncomputable def prolateOffDiagExpr (N q k : ℕ) : ℝ :=
  -Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) *
    Real.sin (Real.pi * ((q : ℝ) - (k : ℝ)) / (N : ℝ))

private noncomputable def prolateIntertwineFactor (N p q : ℕ) (j : Fin p) (k : Fin q) : ℂ :=
  ((Real.cos (prolateAngle N p j) * Real.cos ((q : ℝ) * Real.pi / (N : ℝ)) +
      Real.cos (prolateAngle N q k) * Real.cos ((p : ℝ) * Real.pi / (N : ℝ)) -
      Real.cos (prolateAngle N p j) * Real.cos (prolateAngle N q k) *
        Real.cos (Real.pi / (N : ℝ)) : ℝ) : ℂ) -
    Complex.I *
      ((Real.sin (prolateAngle N p j) * Real.sin (prolateAngle N q k) *
        Real.sin (Real.pi / (N : ℝ)) : ℝ) : ℂ)

private lemma prolateOffDiagExpr_zero (N q : ℕ) : prolateOffDiagExpr N q 0 = 0 := by
  simp [prolateOffDiagExpr]

private lemma prolateOffDiagExpr_self (N q : ℕ) : prolateOffDiagExpr N q q = 0 := by
  simp [prolateOffDiagExpr]

private lemma prolateTridiagOffDiag_eq_prolateOffDiagExpr_succ (N q : ℕ) (k : Fin (q - 1)) :
    prolateTridiagOffDiag N q k = prolateOffDiagExpr N q (k.1 + 1) := by
  rw [prolateTridiagOffDiag_apply, prolateOffDiagExpr]
  push_cast
  rfl

private lemma prolateTridiagOffDiag_pred_eq_prolateOffDiagExpr (N q : ℕ) (k : Fin q)
    (hk : 0 < k.1) :
    prolateTridiagOffDiag N q ⟨k.1 - 1, by omega⟩ = prolateOffDiagExpr N q k.1 := by
  rw [prolateTridiagOffDiag_apply, prolateOffDiagExpr]
  have hcast : (((k.1 - 1 : ℕ) : ℝ) + 1) = (k.1 : ℝ) := by
    have hnat : k.1 - 1 + 1 = k.1 := by omega
    exact_mod_cast hnat
  rw [hcast]

private lemma centeredFourierWindow_pred_col (N p q : ℕ) (j : Fin p) (k : Fin q)
    (hk : 0 < k.1) :
    centeredFourierWindow N p q j ⟨k.1 - 1, by omega⟩ =
      centeredFourierWindow N p q j k * Complex.exp ((prolateAngle N p j : ℂ) * Complex.I) := by
  rw [centeredFourierWindow_apply, centeredFourierWindow_apply, ← Complex.exp_add]
  congr 1
  have hcast : ((k.1 - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have hnat : k.1 = (k.1 - 1) + 1 := by omega
    have hc : (k : ℂ) = ((k.1 - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast hnat
    linear_combination -hc
  rw [hcast, prolateAngle]
  push_cast
  ring

private lemma centeredFourierWindow_succ_col (N p q : ℕ) (j : Fin p) (k : Fin q)
    (hk : k.1 + 1 < q) :
    centeredFourierWindow N p q j ⟨k.1 + 1, hk⟩ =
      centeredFourierWindow N p q j k *
        Complex.exp (-((prolateAngle N p j : ℂ) * Complex.I)) := by
  rw [centeredFourierWindow_apply, centeredFourierWindow_apply, ← Complex.exp_add]
  congr 1
  rw [prolateAngle]
  push_cast
  ring

private lemma mul_prolateTridiag_map_apply (N p q : ℕ) (M : Matrix (Fin p) (Fin q) ℂ)
    (j : Fin p) (k : Fin q) :
    (M * (prolateTridiag N p q).map Complex.ofReal) j k =
      (if h0 : 0 < k.1 then
        M j ⟨k.1 - 1, by omega⟩ * ((prolateTridiagOffDiag N q ⟨k.1 - 1, by omega⟩ : ℝ) : ℂ)
      else 0) +
        M j k * ((prolateTridiagDiag N p q k : ℝ) : ℂ) +
        (if h1 : k.1 + 1 < q then
          M j ⟨k.1 + 1, h1⟩ * ((prolateTridiagOffDiag N q ⟨k.1, by omega⟩ : ℝ) : ℂ)
        else 0) := by
  let u : Fin q → ℝ := fun m ↦ (M j m).re
  let v : Fin q → ℝ := fun m ↦ (M j m).im
  have hre : ((M * (prolateTridiag N p q).map Complex.ofReal) j k).re =
      (prolateTridiag N p q *ᵥ u) k := by
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.map_apply, (isSymm_prolateTridiag N p q).apply m k]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, u,
      mul_comm]
  have him : ((M * (prolateTridiag N p q).map Complex.ofReal) j k).im =
      (prolateTridiag N p q *ᵥ v) k := by
    rw [Matrix.mul_apply, Complex.im_sum, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.map_apply, (isSymm_prolateTridiag N p q).apply m k]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, v,
      mul_comm]
  rw [prolateTridiag_mulVec_apply] at hre him
  apply Complex.ext
  · rw [hre]
    simp only [Complex.add_re]
    split_ifs <;>
      simp only [Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, u] <;>
      ring
  · rw [him]
    simp only [Complex.add_im]
    split_ifs <;>
      simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add, add_zero, v] <;>
      ring

private lemma neg_two_mul_sin_mul_sin (a b : ℝ) :
    -2 * Real.sin a * Real.sin b = Real.cos (a + b) - Real.cos (a - b) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private lemma two_mul_prolateOffDiagExpr_eq (N q k : ℕ) :
    2 * prolateOffDiagExpr N q k =
      Real.cos ((q : ℝ) * Real.pi / (N : ℝ)) -
        Real.cos (Real.pi * (2 * (k : ℝ) - (q : ℝ)) / (N : ℝ)) := by
  rw [prolateOffDiagExpr,
    show 2 * (-Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) *
        Real.sin (Real.pi * ((q : ℝ) - (k : ℝ)) / (N : ℝ))) =
      -2 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ)) *
        Real.sin (Real.pi * ((q : ℝ) - (k : ℝ)) / (N : ℝ)) by ring,
    neg_two_mul_sin_mul_sin]
  have hsum :
      Real.pi * (k : ℝ) / (N : ℝ) + Real.pi * ((q : ℝ) - (k : ℝ)) / (N : ℝ) =
        (q : ℝ) * Real.pi / (N : ℝ) := by
    ring
  have hdiff :
      Real.pi * (k : ℝ) / (N : ℝ) - Real.pi * ((q : ℝ) - (k : ℝ)) / (N : ℝ) =
        Real.pi * (2 * (k : ℝ) - (q : ℝ)) / (N : ℝ) := by
    ring
  rw [hsum, hdiff]

private lemma prolateOffDiagExpr_sum_eq (N q k : ℕ) :
    prolateOffDiagExpr N q k + prolateOffDiagExpr N q (k + 1) =
      Real.cos ((q : ℝ) * Real.pi / (N : ℝ)) -
        Real.cos (Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)) *
          Real.cos (Real.pi / (N : ℝ)) := by
  let φ : ℝ := Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)
  let α : ℝ := Real.pi / (N : ℝ)
  have h2a := two_mul_prolateOffDiagExpr_eq N q k
  have h2b := two_mul_prolateOffDiagExpr_eq N q (k + 1)
  have h1 : Real.pi * (2 * (k : ℝ) - (q : ℝ)) / (N : ℝ) = φ - α := by dsimp [φ, α]; ring
  have h2 : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - (q : ℝ)) / (N : ℝ) = φ + α := by
    dsimp [φ, α]; push_cast; ring
  rw [h1] at h2a
  rw [h2] at h2b
  have hcos : Real.cos (φ - α) + Real.cos (φ + α) = 2 * Real.cos φ * Real.cos α := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  dsimp [φ, α] at h2a h2b hcos
  linarith

private lemma prolateOffDiagExpr_sub_eq (N q k : ℕ) :
    prolateOffDiagExpr N q k - prolateOffDiagExpr N q (k + 1) =
      -(Real.sin (Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)) *
          Real.sin (Real.pi / (N : ℝ))) := by
  let φ : ℝ := Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)
  let α : ℝ := Real.pi / (N : ℝ)
  have h2a := two_mul_prolateOffDiagExpr_eq N q k
  have h2b := two_mul_prolateOffDiagExpr_eq N q (k + 1)
  have h1 : Real.pi * (2 * (k : ℝ) - (q : ℝ)) / (N : ℝ) = φ - α := by dsimp [φ, α]; ring
  have h2 : Real.pi * (2 * ((k + 1 : ℕ) : ℝ) - (q : ℝ)) / (N : ℝ) = φ + α := by
    dsimp [φ, α]; push_cast; ring
  rw [h1] at h2a
  rw [h2] at h2b
  have hsin : Real.cos (φ + α) - Real.cos (φ - α) = -2 * Real.sin φ * Real.sin α := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  dsimp [φ, α] at h2a h2b hsin
  linarith

private lemma centeredFourierWindow_mul_prolateTridiag_apply (N p q : ℕ) (j : Fin p) (k : Fin q) :
    (centeredFourierWindow N p q * (prolateTridiag N p q).map Complex.ofReal) j k =
      centeredFourierWindow N p q j k * prolateIntertwineFactor N p q j k := by
  rw [mul_prolateTridiag_map_apply]
  have ht0 :
      (if h0 : 0 < k.1 then
        centeredFourierWindow N p q j ⟨k.1 - 1, by omega⟩ *
          ((prolateTridiagOffDiag N q ⟨k.1 - 1, by omega⟩ : ℝ) : ℂ)
      else 0) =
        centeredFourierWindow N p q j k * Complex.exp ((prolateAngle N p j : ℂ) * Complex.I) *
          ((prolateOffDiagExpr N q k.1 : ℝ) : ℂ) := by
    split_ifs with h0
    · rw [centeredFourierWindow_pred_col N p q j k h0,
        prolateTridiagOffDiag_pred_eq_prolateOffDiagExpr N q k h0]
    · have hk0 : k.1 = 0 := by omega
      rw [hk0, prolateOffDiagExpr_zero, Complex.ofReal_zero, mul_zero]
  have ht1 :
      (if h1 : k.1 + 1 < q then
        centeredFourierWindow N p q j ⟨k.1 + 1, h1⟩ *
          ((prolateTridiagOffDiag N q ⟨k.1, by omega⟩ : ℝ) : ℂ)
      else 0) =
        centeredFourierWindow N p q j k *
          Complex.exp (-((prolateAngle N p j : ℂ) * Complex.I)) *
          ((prolateOffDiagExpr N q (k.1 + 1) : ℝ) : ℂ) := by
    split_ifs with h1
    · rw [centeredFourierWindow_succ_col N p q j k h1,
        prolateTridiagOffDiag_eq_prolateOffDiagExpr_succ N q ⟨k.1, by omega⟩]
    · have hkq : k.1 + 1 = q := by omega
      rw [hkq, prolateOffDiagExpr_self, Complex.ofReal_zero, mul_zero]
  rw [ht0, ht1]
  have hfactor :
      centeredFourierWindow N p q j k * Complex.exp ((prolateAngle N p j : ℂ) * Complex.I) *
          ((prolateOffDiagExpr N q k.1 : ℝ) : ℂ) +
        centeredFourierWindow N p q j k * ((prolateTridiagDiag N p q k : ℝ) : ℂ) +
        centeredFourierWindow N p q j k *
          Complex.exp (-((prolateAngle N p j : ℂ) * Complex.I)) *
          ((prolateOffDiagExpr N q (k.1 + 1) : ℝ) : ℂ) =
      centeredFourierWindow N p q j k *
        (Complex.exp ((prolateAngle N p j : ℂ) * Complex.I) *
            ((prolateOffDiagExpr N q k.1 : ℝ) : ℂ) +
          ((prolateTridiagDiag N p q k : ℝ) : ℂ) +
          Complex.exp (-((prolateAngle N p j : ℂ) * Complex.I)) *
            ((prolateOffDiagExpr N q (k.1 + 1) : ℝ) : ℂ)) := by
    ring
  rw [hfactor]
  congr 1
  have hexp_pos :
      Complex.exp ((prolateAngle N p j : ℂ) * Complex.I) =
        (Real.cos (prolateAngle N p j) : ℂ) + (Real.sin (prolateAngle N p j) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_neg :
      Complex.exp (-((prolateAngle N p j : ℂ) * Complex.I)) =
        (Real.cos (prolateAngle N p j) : ℂ) - (Real.sin (prolateAngle N p j) : ℂ) * Complex.I := by
    rw [show -((prolateAngle N p j : ℂ) * Complex.I) =
        ((-prolateAngle N p j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp_pos, hexp_neg, prolateTridiagDiag_apply]
  have hdiag :
      Real.cos (Real.pi * (2 * (k : ℝ) + 1 - (q : ℝ)) / (N : ℝ)) =
        Real.cos (prolateAngle N q k) := rfl
  rw [hdiag]
  have hsum := congrArg (Complex.ofReal : ℝ → ℂ) (prolateOffDiagExpr_sum_eq N q k.1)
  have hsub := congrArg (Complex.ofReal : ℝ → ℂ) (prolateOffDiagExpr_sub_eq N q k.1)
  have hφ : Real.pi * (2 * (k.1 : ℝ) + 1 - (q : ℝ)) / (N : ℝ) = prolateAngle N q k := rfl
  rw [hφ] at hsum hsub
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg]
    at hsum hsub
  rw [prolateIntertwineFactor]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination (Real.cos (prolateAngle N p j) : ℂ) * hsum +
    Complex.I * (Real.sin (prolateAngle N p j) : ℂ) * hsub

/-- **Unconditional intertwining relation (`C * J(p, q)_ℂ = J(q, p)_ℂ * C`)**: for all
`N, p, q : ℕ`, the centered Fourier window `centeredFourierWindow N p q` intertwines the complex
lifts of `prolateTridiag N p q` and `prolateTridiag N q p`. -/
theorem centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul (N p q : ℕ) :
    centeredFourierWindow N p q * (prolateTridiag N p q).map Complex.ofReal =
      (prolateTridiag N q p).map Complex.ofReal * centeredFourierWindow N p q := by
  ext j k
  have htranspose :
      ((prolateTridiag N q p).map Complex.ofReal * centeredFourierWindow N p q) j k =
        (centeredFourierWindow N q p * (prolateTridiag N q p).map Complex.ofReal) k j := by
    rw [← Matrix.transpose_apply
        ((prolateTridiag N q p).map Complex.ofReal * centeredFourierWindow N p q) k j,
      Matrix.transpose_mul, transpose_centeredFourierWindow, ← Matrix.transpose_map,
      (isSymm_prolateTridiag N q p).eq]
  rw [htranspose, centeredFourierWindow_mul_prolateTridiag_apply N p q j k,
    centeredFourierWindow_mul_prolateTridiag_apply N q p k j]
  have hC : centeredFourierWindow N q p k j = centeredFourierWindow N p q j k := by
    rw [← transpose_centeredFourierWindow N p q, Matrix.transpose_apply]
  have hfac : prolateIntertwineFactor N q p k j = prolateIntertwineFactor N p q j k := by
    simp only [prolateIntertwineFactor]
    push_cast
    ring
  rw [hC, hfac]

/-- **Adjoint intertwining relation (`Cᴴ * J(q, p)_ℂ = J(p, q)_ℂ * Cᴴ`)**: holds unconditionally
for all `N, p, q : ℕ`. -/
theorem conjTranspose_centeredFourierWindow_mul_prolateTridiag (N p q : ℕ) :
    (centeredFourierWindow N p q)ᴴ * (prolateTridiag N q p).map Complex.ofReal =
      (prolateTridiag N p q).map Complex.ofReal * (centeredFourierWindow N p q)ᴴ := by
  have h := congrArg Matrix.conjTranspose
    (centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul N p q)
  have hJ1 : ((prolateTridiag N p q).map Complex.ofReal)ᴴ =
      (prolateTridiag N p q).map Complex.ofReal :=
    ((isHermitian_prolateTridiag N p q).map_algebraMap_real (𝕜 := ℂ)).eq
  have hJ2 : ((prolateTridiag N q p).map Complex.ofReal)ᴴ =
      (prolateTridiag N q p).map Complex.ofReal :=
    ((isHermitian_prolateTridiag N q p).map_algebraMap_real (𝕜 := ℂ)).eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ1, hJ2] at h
  exact h.symm

/-- Unconditional commutation of `prolateTridiag N p q` (lifted to `ℂ`) with the Gram matrix
`Cᴴ * C`, holding for all `N, p, q : ℕ`. -/
theorem commute_prolateTridiag_map_conjTranspose_centeredFourierWindow_mul_self (N p q : ℕ) :
    Commute ((prolateTridiag N p q).map Complex.ofReal)
      ((centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_assoc,
    ← conjTranspose_centeredFourierWindow_mul_prolateTridiag N p q, Matrix.mul_assoc,
    ← centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul N p q, ← Matrix.mul_assoc]

/-- Unconditional commutation of `prolateTridiag N q p` (lifted to `ℂ`) with the Gram matrix
`C * Cᴴ`, holding for all `N, p, q : ℕ`. -/
theorem commute_prolateTridiag_map_centeredFourierWindow_mul_conjTranspose (N p q : ℕ) :
    Commute ((prolateTridiag N q p).map Complex.ofReal)
      (centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ) := by
  rw [Commute, SemiconjBy, ← Matrix.mul_assoc,
    ← centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul N p q, Matrix.mul_assoc,
    ← conjTranspose_centeredFourierWindow_mul_prolateTridiag N p q, ← Matrix.mul_assoc]

end Intertwining

/-! ### 2. Grünbaum's Commutation Relations -/

section CommutationRelations

/-- Complex-lifted Grünbaum commutation relation: when `N ≠ 0` and `q ≤ N`,
`(prolateTridiag N p q).map Complex.ofReal` commutes with
`(periodicProlateMatrix N p q).map Complex.ofReal`. -/
theorem commute_prolateTridiag_map_periodicProlateMatrix_map {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) :
    Commute ((prolateTridiag N p q).map Complex.ofReal)
      ((periodicProlateMatrix N p q).map Complex.ofReal) := by
  rw [← conjTranspose_centeredFourierWindow_mul_self p hq]
  exact commute_prolateTridiag_map_conjTranspose_centeredFourierWindow_mul_self N p q

/-- **Grünbaum's commutation relation (`fouriersub.tex:175–178`)**: when `N ≠ 0` and `q ≤ N`,
`prolateTridiag N p q` commutes with `periodicProlateMatrix N p q`. -/
theorem commute_prolateTridiag_periodicProlateMatrix {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N) :
    Commute (prolateTridiag N p q) (periodicProlateMatrix N p q) := by
  have hcomm := (commute_prolateTridiag_map_periodicProlateMatrix_map p hq).eq
  rw [Commute, SemiconjBy]
  ext j k
  have hentry := congrFun (congrFun hcomm j) k
  simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    at hentry
  exact Complex.ofReal_injective hentry

/-- Zero-commutator form of Grünbaum's commutation relation:
`J(p, q) * S(p, q) - S(p, q) * J(p, q) = 0`. -/
theorem prolateTridiag_mul_periodicProlateMatrix_sub {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N) :
    prolateTridiag N p q * periodicProlateMatrix N p q -
      periodicProlateMatrix N p q * prolateTridiag N p q = 0 :=
  sub_eq_zero.mpr (commute_prolateTridiag_periodicProlateMatrix p hq).eq

/-- **Swapped Grünbaum commutation relation (`fouriersub.tex:175–178`)**: when `N ≠ 0` and `p ≤ N`,
`prolateTridiag N q p` commutes with `periodicProlateMatrix N q p`. -/
theorem commute_prolateTridiag_periodicProlateMatrix_swap {N p : ℕ} (q : ℕ) [NeZero N]
    (hp : p ≤ N) :
    Commute (prolateTridiag N q p) (periodicProlateMatrix N q p) :=
  commute_prolateTridiag_periodicProlateMatrix q hp

/-- Zero-commutator form of the swapped Grünbaum commutation relation:
`J(q, p) * S(q, p) - S(q, p) * J(q, p) = 0`. -/
theorem prolateTridiag_mul_periodicProlateMatrix_sub_swap {N p : ℕ} (q : ℕ) [NeZero N]
    (hp : p ≤ N) :
    prolateTridiag N q p * periodicProlateMatrix N q p -
      periodicProlateMatrix N q p * prolateTridiag N q p = 0 :=
  sub_eq_zero.mpr (commute_prolateTridiag_periodicProlateMatrix_swap q hp).eq

/-- Euclidean linear operator form of Grünbaum's commutation relation (`fouriersub.tex:175–178`). -/
theorem commute_toEuclideanLin_prolateTridiag_periodicProlateMatrix {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) :
    Commute (toEuclideanLin (prolateTridiag N p q))
      (toEuclideanLin (periodicProlateMatrix N p q)) := by
  change Commute (toLpLin 2 2 (prolateTridiag N p q)) (toLpLin 2 2 (periodicProlateMatrix N p q))
  rw [Commute, SemiconjBy, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← toLpLin_mul_same,
    ← toLpLin_mul_same, (commute_prolateTridiag_periodicProlateMatrix p hq).eq]

end CommutationRelations

/-! ### 3. Eigenvector Inheritance, Intertwining Transfer, and Simultaneous Diagonalization -/

section EigenvectorInheritance

/-- **Eigenvector inheritance (`fouriersub.tex:179–180`)**: when `N ≠ 0` and `q ≤ N`, every
nonzero real eigenvector of `prolateTridiag N p q` is an eigenvector of
`periodicProlateMatrix N p q`. -/
theorem exists_smul_periodicProlateMatrix_of_prolateTridiag {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) {μ : ℝ} {v : Fin q → ℝ} (hv0 : v ≠ 0)
    (hv : prolateTridiag N p q *ᵥ v = μ • v) :
    ∃ l : ℝ, periodicProlateMatrix N p q *ᵥ v = l • v :=
  exists_smul_eq_of_commute_prolateTridiag hq
    (commute_prolateTridiag_periodicProlateMatrix p hq) hv0 hv

open scoped Matrix.Norms.L2Operator in
/-- When `N ≠ 0`, `p ≤ N`, and `q ≤ N`, every nonzero real eigenvector of `prolateTridiag N p q`
is an eigenvector of `periodicProlateMatrix N p q` with eigenvalue `l` satisfying `0 ≤ l ≤ N`. -/
theorem exists_nonneg_le_smul_periodicProlateMatrix_of_prolateTridiag {N p q : ℕ} [NeZero N]
    (hp : p ≤ N) (hq : q ≤ N) {μ : ℝ} {v : Fin q → ℝ} (hv0 : v ≠ 0)
    (hv : prolateTridiag N p q *ᵥ v = μ • v) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ (N : ℝ) ∧ periodicProlateMatrix N p q *ᵥ v = l • v := by
  obtain ⟨l, hl⟩ := exists_smul_periodicProlateMatrix_of_prolateTridiag p hq hv0 hv
  have hpsd := (posSemidef_periodicProlateMatrix p hq).re_dotProduct_nonneg v
  have hdot_pos : 0 < star v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hi
  have hnonneg : 0 ≤ l := by
    have hmul : RCLike.re (star v ⬝ᵥ (periodicProlateMatrix N p q *ᵥ v)) = l * (star v ⬝ᵥ v) := by
      rw [hl, dotProduct_smul, smul_eq_mul, RCLike.re_to_real]
    rw [hmul] at hpsd
    exact nonneg_of_mul_nonneg_left hpsd hdot_pos
  have hle : l ≤ (N : ℝ) := by
    let x : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 v
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx ↦ hv0 (congrArg WithLp.ofLp hx)
    have hnorm_op := (periodicProlateMatrix N p q).l2_opNorm_mulVec x
    have hmul_eq : (EuclideanSpace.equiv (Fin q) ℝ).symm (periodicProlateMatrix N p q *ᵥ x) =
        l • x := by
      apply WithLp.ofLp_injective 2
      simpa [x] using hl
    rw [hmul_eq, norm_smul, Real.norm_eq_abs] at hnorm_op
    have hbound : |l| * ‖x‖ ≤ (N : ℝ) * ‖x‖ :=
      hnorm_op.trans (mul_le_mul_of_nonneg_right (l2_opNorm_periodicProlateMatrix_le hp hq)
        (norm_nonneg x))
    have habs : |l| ≤ (N : ℝ) := le_of_mul_le_mul_right hbound hx_pos
    exact (le_abs_self l).trans habs
  exact ⟨l, hnonneg, hle, hl⟩

/-- Complex version of eigenvector inheritance (`fouriersub.tex:179–180`): when `N ≠ 0` and
`q ≤ N`, every nonzero complex eigenvector of `(prolateTridiag N p q).map Complex.ofReal` is an
eigenvector of `(periodicProlateMatrix N p q).map Complex.ofReal` with a real eigenvalue `l : ℝ`. -/
theorem exists_real_smul_periodicProlateMatrix_map_of_prolateTridiag_map {N q : ℕ} (p : ℕ)
    [NeZero N] (hq : q ≤ N) {μ : ℂ} {v : Fin q → ℂ} (hv0 : v ≠ 0)
    (hv : ((prolateTridiag N p q).map Complex.ofReal) *ᵥ v = μ • v) :
    ∃ l : ℝ, ((periodicProlateMatrix N p q).map Complex.ofReal) *ᵥ v = (l : ℂ) • v :=
  exists_real_smul_eq_of_commute_prolateTridiag_map (𝕜 := ℂ) hq
    ((isHermitian_periodicProlateMatrix N p q).map_algebraMap_real (𝕜 := ℂ))
    (commute_prolateTridiag_map_periodicProlateMatrix_map p hq) hv0 hv

/-- When `N ≠ 0` and `q ≤ N`, every basis eigenvector
`(isHermitian_prolateTridiag N p q).eigenvectorBasis k` of `prolateTridiag N p q` is an
eigenvector of `periodicProlateMatrix N p q`. -/
theorem exists_smul_eigenvectorBasis_periodicProlateMatrix {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) (k : Fin q) :
    ∃ l : ℝ,
      periodicProlateMatrix N p q *ᵥ ⇑((isHermitian_prolateTridiag N p q).eigenvectorBasis k) =
        l • ⇑((isHermitian_prolateTridiag N p q).eigenvectorBasis k) :=
  exists_smul_eigenvectorBasis_of_commute_prolateTridiag hq
    (commute_prolateTridiag_periodicProlateMatrix p hq) k

/-- Swapped basis-eigenvector inheritance (`fouriersub.tex:180`): when `N ≠ 0` and `p ≤ N`, every
basis eigenvector of `prolateTridiag N q p` is an eigenvector of `periodicProlateMatrix N q p`. -/
theorem exists_smul_eigenvectorBasis_periodicProlateMatrix_swap {N p : ℕ} (q : ℕ) [NeZero N]
    (hp : p ≤ N) (k : Fin p) :
    ∃ l : ℝ,
      periodicProlateMatrix N q p *ᵥ ⇑((isHermitian_prolateTridiag N q p).eigenvectorBasis k) =
        l • ⇑((isHermitian_prolateTridiag N q p).eigenvectorBasis k) :=
  exists_smul_eigenvectorBasis_periodicProlateMatrix q hp k

/-- **Simultaneous diagonalization of `S(p, q)` by the eigenbasis of `J(p, q)`**: when `N ≠ 0`
and `q ≤ N`, the orthogonal matrix `U := (isHermitian_prolateTridiag N p q).eigenvectorUnitary`
diagonalizes `periodicProlateMatrix N p q`. -/
theorem exists_diag_periodicProlateMatrix_of_prolateTridiag {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) :
    let hJ := isHermitian_prolateTridiag N p q
    let U : Matrix (Fin q) (Fin q) ℝ := (hJ.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℝ)
    ∃ l : Fin q → ℝ, Uᵀ * periodicProlateMatrix N p q * U = diagonal l :=
  exists_diag_of_commute_prolateTridiag hq (commute_prolateTridiag_periodicProlateMatrix p hq)

/-- **Swapped simultaneous diagonalization (`fouriersub.tex:180`)**: when `N ≠ 0` and `p ≤ N`, the
orthogonal eigenbasis matrix of `prolateTridiag N q p` diagonalizes
`periodicProlateMatrix N q p`. -/
theorem exists_diag_periodicProlateMatrix_of_prolateTridiag_swap {N p : ℕ} (q : ℕ) [NeZero N]
    (hp : p ≤ N) :
    let hJ := isHermitian_prolateTridiag N q p
    let U : Matrix (Fin p) (Fin p) ℝ := (hJ.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
    ∃ l : Fin p → ℝ, Uᵀ * periodicProlateMatrix N q p * U = diagonal l :=
  exists_diag_periodicProlateMatrix_of_prolateTridiag q hp

/-- Unconditional intertwining transfer of eigenvectors from `J(p, q)_ℂ` to `J(q, p)_ℂ` via `C`:
if `J(p, q)_ℂ *ᵥ v = μ • v`, then `J(q, p)_ℂ *ᵥ (C *ᵥ v) = μ • (C *ᵥ v)`. -/
theorem prolateTridiag_map_mulVec_centeredFourierWindow_mulVec {N p q : ℕ} {μ : ℂ}
    {v : Fin q → ℂ} (hv : ((prolateTridiag N p q).map Complex.ofReal) *ᵥ v = μ • v) :
    ((prolateTridiag N q p).map Complex.ofReal) *ᵥ (centeredFourierWindow N p q *ᵥ v) =
      μ • (centeredFourierWindow N p q *ᵥ v) := by
  rw [mulVec_mulVec, ← centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul N p q,
    ← mulVec_mulVec, hv, mulVec_smul]

/-- Unconditional intertwining transfer of eigenvectors from `J(q, p)_ℂ` to `J(p, q)_ℂ` via `Cᴴ`:
if `J(q, p)_ℂ *ᵥ u = μ • u`, then `J(p, q)_ℂ *ᵥ (Cᴴ *ᵥ u) = μ • (Cᴴ *ᵥ u)`. -/
theorem prolateTridiag_map_mulVec_conjTranspose_centeredFourierWindow_mulVec {N p q : ℕ} {μ : ℂ}
    {u : Fin p → ℂ} (hu : ((prolateTridiag N q p).map Complex.ofReal) *ᵥ u = μ • u) :
    ((prolateTridiag N p q).map Complex.ofReal) *ᵥ ((centeredFourierWindow N p q)ᴴ *ᵥ u) =
      μ • ((centeredFourierWindow N p q)ᴴ *ᵥ u) := by
  rw [mulVec_mulVec, ← conjTranspose_centeredFourierWindow_mul_prolateTridiag N p q,
    ← mulVec_mulVec, hu, mulVec_smul]

/-- Squared Euclidean norm of `C *ᵥ (Complex.ofReal ∘ v)` on an eigenvector `v` of `S(p, q)`:
`‖C *ᵥ v‖² = l * ‖v‖²` when `N ≠ 0`, `q ≤ N`, and `S(p, q) *ᵥ v = l • v`. -/
theorem centeredFourierWindow_mulVec_norm_sq_of_periodicProlateMatrix {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) {l : ℝ} {v : Fin q → ℝ} (hv : periodicProlateMatrix N p q *ᵥ v = l • v) :
    star (centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ v)) ⬝ᵥ
        (centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ v)) =
      (l : ℂ) * ((star v ⬝ᵥ v : ℝ) : ℂ) := by
  let C := centeredFourierWindow N p q
  let vc : Fin q → ℂ := Complex.ofReal ∘ v
  have hmul_vc : ((periodicProlateMatrix N p q).map Complex.ofReal) *ᵥ vc = (l : ℂ) • vc := by
    ext i
    have hi := congrArg (Complex.ofReal : ℝ → ℂ) (congrFun hv i)
    rw [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_mul] at hi
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    change ∑ j : Fin q, (periodicProlateMatrix N p q).map Complex.ofReal i j * (v j : ℂ) =
      (l : ℂ) * (v i : ℂ)
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.map_apply, Complex.ofReal_mul]
  calc star (C *ᵥ vc) ⬝ᵥ (C *ᵥ vc)
      = (star vc ᵥ* Cᴴ) ⬝ᵥ (C *ᵥ vc) := by rw [star_mulVec]
    _ = star vc ⬝ᵥ (Cᴴ *ᵥ (C *ᵥ vc)) := by rw [← dotProduct_mulVec]
    _ = star vc ⬝ᵥ ((Cᴴ * C) *ᵥ vc) := by rw [mulVec_mulVec]
    _ = star vc ⬝ᵥ (((periodicProlateMatrix N p q).map Complex.ofReal) *ᵥ vc) := by
        rw [conjTranspose_centeredFourierWindow_mul_self p hq]
    _ = star vc ⬝ᵥ ((l : ℂ) • vc) := by rw [hmul_vc]
    _ = (l : ℂ) * (star vc ⬝ᵥ vc) := by rw [dotProduct_smul, smul_eq_mul]
    _ = (l : ℂ) * ((star v ⬝ᵥ v : ℝ) : ℂ) := by
        congr 1
        simp [vc, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

/-- If `v ≠ 0` is an eigenvector of `S(p, q)` with strictly positive eigenvalue `0 < l` (for
`N ≠ 0` and `q ≤ N`), then `centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ v) ≠ 0`. -/
theorem centeredFourierWindow_mulVec_ne_zero_of_periodicProlateMatrix_pos {N q : ℕ} (p : ℕ)
    [NeZero N] (hq : q ≤ N) {l : ℝ} {v : Fin q → ℝ} (hl : 0 < l) (hv0 : v ≠ 0)
    (hv : periodicProlateMatrix N p q *ᵥ v = l • v) :
    centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ v) ≠ 0 := by
  intro hzero
  have hsq := centeredFourierWindow_mulVec_norm_sq_of_periodicProlateMatrix p hq hv
  rw [hzero, star_zero, zero_dotProduct] at hsq
  have hdot_pos : 0 < star v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hi
  have hne : (l : ℂ) * ((star v ⬝ᵥ v : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hl.ne') (Complex.ofReal_ne_zero.mpr hdot_pos.ne')
  exact hne hsq.symm

end EigenvectorInheritance

/-! ### 4. Concrete Commutation Witness `(3, 2, 2)` and Non-Converse Witness `(4, 3, 3)` -/

section Witnesses

private lemma sin_three_pi_div_four_div :
    Real.sin (3 * Real.pi / 4) / Real.sin (Real.pi / 4) = 1 := by
  rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
    div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne']

private lemma sin_three_pi_div_two_div :
    Real.sin (3 * Real.pi / 2) / Real.sin (Real.pi / 2) = -1 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.sin_pi,
    Real.cos_pi, Real.sin_pi_div_two]
  norm_num

/-- **Concrete commutation witness `(N, p, q) = (3, 2, 2)`**: bundles `Commute J(2, 2) S(2, 2)`,
zero commutator `J(2, 2) * S(2, 2) - S(2, 2) * J(2, 2) = 0`, the shared eigenvectors `![1, 1]` and
`![1, -1]` (eigenvalues `-1, 1 / 2` for `J(2, 2)` vs `3, 1` for `S(2, 2)`), and the intertwining
identity `C * J(2, 2)_ℂ = J(2, 2)_ℂ * C`. -/
theorem commutingTridiagonal_three_two_two_witness :
    let C := centeredFourierWindow 3 2 2
    let J := prolateTridiag 3 2 2
    let S := periodicProlateMatrix 3 2 2
    Commute J S ∧
      J * S - S * J = 0 ∧
      J *ᵥ ![1, 1] = (-1 : ℝ) • ![1, 1] ∧
      J *ᵥ ![1, -1] = (1 / 2 : ℝ) • ![1, -1] ∧
      S *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧
      S *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] ∧
      C * J.map Complex.ofReal = J.map Complex.ofReal * C := by
  dsimp only
  rcases prolateTridiag_three_two_two_witness with ⟨_, _, hJ1, hJ2, _⟩
  rcases periodicProlateMatrix_three_two_two_witness with ⟨_, _, _, _, _, _, _, hS1, hS2, _⟩
  exact ⟨commute_prolateTridiag_periodicProlateMatrix 2 (by decide),
    prolateTridiag_mul_periodicProlateMatrix_sub 2 (by decide),
    hJ1, hJ2, hS1, hS2,
    centeredFourierWindow_mul_prolateTridiag_eq_prolateTridiag_mul 3 2 2⟩

/-- **Concrete non-converse witness `(N, p, q) = (4, 3, 3)` (`fouriersub.tex:179`)**: with
`1 ≤ p, q < N`, `J(3, 3)` and `S(3, 3)` commute, yet `S(3, 3) = [[3, 1, -1], [1, 3, 1], [-1, 1, 3]]`
has repeated eigenvalue `4` on `![1, 1, 0]` and `![0, 1, 1]`, and the nonzero eigenvector
`![1, 1, 0]` of `S(3, 3)` is NOT an eigenvector of `J(3, 3)`. -/
theorem periodicProlateMatrix_four_three_three_nonconverse_witness :
    let J := prolateTridiag 4 3 3
    let S := periodicProlateMatrix 4 3 3
    S = Matrix.of ![![3, 1, -1], ![1, 3, 1], ![-1, 1, 3]] ∧
      Commute J S ∧
      S *ᵥ ![1, 1, 0] = (4 : ℝ) • ![1, 1, 0] ∧
      S *ᵥ ![0, 1, 1] = (4 : ℝ) • ![0, 1, 1] ∧
      (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 ∧
      ¬ ∃ μ : ℝ, J *ᵥ ![1, 1, 0] = μ • ![1, 1, 0] := by
  dsimp only
  have hS_eq :
      periodicProlateMatrix 4 3 3 = Matrix.of ![![3, 1, -1], ![1, 3, 1], ![-1, 1, 3]] := by
    ext j k
    fin_cases j <;> fin_cases k
    · simp
    · rw [periodicProlateMatrix_apply_ne 4 3 3 (by decide)]
      have h1 : ((3 : ℕ) : ℝ) * ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          -(3 * Real.pi / 4) := by push_cast; ring
      have h2 : ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          -(Real.pi / 4) := by push_cast; ring
      rw [h1, h2, Real.sin_neg, Real.sin_neg, neg_div_neg_eq, sin_three_pi_div_four_div]
      norm_num
    · rw [periodicProlateMatrix_apply_ne 4 3 3 (by decide)]
      have h1 : ((3 : ℕ) : ℝ) * ((((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          -(3 * Real.pi / 2) := by push_cast; ring
      have h2 : ((((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          -(Real.pi / 2) := by push_cast; ring
      rw [h1, h2, Real.sin_neg, Real.sin_neg, neg_div_neg_eq, sin_three_pi_div_two_div]
      norm_num
    · rw [periodicProlateMatrix_apply_ne 4 3 3 (by decide)]
      have h1 : ((3 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          3 * Real.pi / 4 := by push_cast; ring
      have h2 : ((((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          Real.pi / 4 := by push_cast; ring
      rw [h1, h2, sin_three_pi_div_four_div]
      norm_num
    · simp
    · rw [periodicProlateMatrix_apply_ne 4 3 3 (by decide)]
      have h1 : ((3 : ℕ) : ℝ) * ((((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          -(3 * Real.pi / 4) := by push_cast; ring
      have h2 : ((((1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          -(Real.pi / 4) := by push_cast; ring
      rw [h1, h2, Real.sin_neg, Real.sin_neg, neg_div_neg_eq, sin_three_pi_div_four_div]
      norm_num
    · rw [periodicProlateMatrix_apply_ne 4 3 3 (by decide)]
      have h1 : ((3 : ℕ) : ℝ) * ((((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          3 * Real.pi / 2 := by push_cast; ring
      have h2 : ((((2 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          Real.pi / 2 := by push_cast; ring
      rw [h1, h2, sin_three_pi_div_two_div]
      norm_num
    · rw [periodicProlateMatrix_apply_ne 4 3 3 (by decide)]
      have h1 : ((3 : ℕ) : ℝ) * ((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          3 * Real.pi / 4 := by push_cast; ring
      have h2 : ((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.pi / ((4 : ℕ) : ℝ)) =
          Real.pi / 4 := by push_cast; ring
      rw [h1, h2, sin_three_pi_div_four_div]
      norm_num
    · simp
  have hv1 : periodicProlateMatrix 4 3 3 *ᵥ ![1, 1, 0] = (4 : ℝ) • ![1, 1, 0] := by
    rw [hS_eq]
    ext i
    fin_cases i <;>
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul]
        norm_num
  have hv2 : periodicProlateMatrix 4 3 3 *ᵥ ![0, 1, 1] = (4 : ℝ) • ![0, 1, 1] := by
    rw [hS_eq]
    ext i
    fin_cases i <;>
      · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul]
        norm_num
  have hv0 : (![1, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num at h0
  have hnot : ¬ ∃ μ : ℝ, prolateTridiag 4 3 3 *ᵥ ![1, 1, 0] = μ • ![1, 1, 0] := by
    rintro ⟨μ, hμ⟩
    have h2 := congrFun hμ 2
    rw [prolateTridiag_mulVec_apply] at h2
    have hne : prolateTridiagOffDiag 4 3 ⟨1, by decide⟩ ≠ 0 :=
      prolateTridiagOffDiag_ne_zero (N := 4) (q := 3) (by decide) ⟨1, by decide⟩
    have hv1_val : (![1, 1, 0] : Fin 3 → ℝ) ⟨1, by decide⟩ = 1 := rfl
    have hv2_val : (![1, 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp only [Fin.val_two, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_one_sub_one, Nat.lt_irrefl,
      hv1_val, hv2_val, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at h2
    exact hne h2
  exact ⟨hS_eq, commute_prolateTridiag_periodicProlateMatrix 3 (by decide), hv1, hv2, hv0, hnot⟩

end Witnesses

end Papers.arxiv_2208_12583
