/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dirckx, D. Huybrechs, R. Ongenae, "On
   the Computation of the SVD of Fourier Submatrices", arXiv:2208.12583v1 (2022),
   https://arxiv.org/abs/2208.12583v1; published version DOI:
   https://doi.org/10.1007/s10915-023-02171-z (2023). Original paper copyright (c) 2022–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Fourier Matrix, Contiguous Submatrices, FFT Factorization, and Full Rank

Formalization of Section 1, Section 1.1, Section 2.6 Eq. (14), and the full-rank and singular-value
bounds for contiguous submatrices of the Discrete Fourier Transform (DFT) matrix from Simon Dirckx,
Daan Huybrechs, and Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`).

## Main declarations

- **Twiddle factor and DFT matrix (Section 1)**:
  - `fourierTwiddle`, `fourierTwiddle_def`, `norm_fourierTwiddle`,
    `fourierTwiddle_mem_unitary`, `fourierTwiddle_ne_zero`,
    `fourierTwiddle_pow_eq_one`, `fourierTwiddle_zpow_eq_exp`,
    `star_fourierTwiddle`, `fourierTwiddle_inv_eq_exp`.
  - `discreteFourierMatrix`, `discreteFourierMatrix_def`,
    `discreteFourierMatrix_apply`, `discreteFourierMatrix_eq_smul_dftMatrix`,
    `discreteFourierMatrix_apply_eq_fourierTwiddle`,
    `discreteFourierMatrix_conjTranspose_mul_self`,
    `discreteFourierMatrix_mul_conjTranspose`, `dft_mulVec_eq_iff_inv`.
- **Diagonal phase shifts and shifted Fourier windows (Section 1.1 & Footnote 1)**:
  - `fourierDiagShift`, `fourierDiagShift_def`, `fourierDiagShift_apply`,
    `fourierDiagShift_zero`, `fourierDiagShift_add`,
    `fourierDiagShift_conjTranspose`, `fourierDiagShift_mul_neg`,
    `fourierDiagShift_neg_mul`, `fourierDiagShift_mem_unitaryGroup`,
    `fourierDiagShift_zpow`.
  - `fourierWindow`, `fourierWindow_def`, `fourierWindow_apply`,
    `fourierWindow_eq_submatrix`.
  - `shiftedFourierWindow`, `shiftedFourierWindow_def`,
    `shiftedFourierWindow_apply`, `shiftedFourierWindow_eq_submatrix`,
    `shiftedFourierWindow_zero`, `shiftedFourierWindow_eq`,
    `fourierWindow_eq_shiftedFourierWindow`, `singularValues_shiftedFourierWindow_eq`.
- **Row restriction, zero-padding, and FFT factorization (Section 2.6, Eq. (14))**:
  - `rowRestrictMatrix`, `rowRestrictMatrix_def`, `rowRestrictMatrix_apply`,
    `zeroPadMatrix`, `zeroPadMatrix_def`, `zeroPadMatrix_apply`,
    `transpose_zeroPadMatrix`, `transpose_rowRestrictMatrix`,
    `rowRestrictMatrix_mul_transpose`, `zeroPadMatrix_transpose_mul`,
    `fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad`.
- **Vandermonde full rank, singular-value bounds, and concrete witness**:
  - `det_fourierWindow_square_ne_zero`, `rank_fourierWindow`,
    `rank_shiftedFourierWindow`, `singularValues_fourierWindow_pos`,
    `singularValues_fourierWindow_le_sqrt`, `fourierWindow_three_two_two_witness`.

## Source correspondence

- `fouriersub.tex`:
  - Section 1 (DFT, twiddle factor $\omega$, and inverse DFT
    $\mathbf{x} = \frac{1}{N} F^* \mathbf{X}$):
    `fourierTwiddle`, `discreteFourierMatrix`,
    `discreteFourierMatrix_conjTranspose_mul_self`,
    `discreteFourierMatrix_mul_conjTranspose`, `dft_mulVec_eq_iff_inv`.
  - Section 1.1 & Footnote 1 (submatrices $A$, $D_n$, $B$, Eq. (1), and inverse
    recovery):
    `fourierDiagShift`, `fourierDiagShift_zpow`, `fourierWindow`,
    `shiftedFourierWindow`, `shiftedFourierWindow_eq`,
    `fourierWindow_eq_shiftedFourierWindow`, `singularValues_shiftedFourierWindow_eq`.
  - Section 2.6, Eq. (14) ($A = R_p F E_q$):
    `rowRestrictMatrix`, `zeroPadMatrix`,
    `rowRestrictMatrix_mul_transpose`, `zeroPadMatrix_transpose_mul`,
    `fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad`.
  - Full rank $\min(p, q)$ via Vandermonde nonsingularity, positivity of the first $\min(p, q)$
    singular values, $\sigma_k(A) \le \sqrt{N}$, and `(N, p, q) = (3, 2, 2)` witness:
    `det_fourierWindow_square_ne_zero`, `rank_fourierWindow`,
    `singularValues_fourierWindow_pos`, `singularValues_fourierWindow_le_sqrt`,
    `fourierWindow_three_two_two_witness`.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### Section 1: Twiddle Factor and Discrete Fourier Transform Matrix -/

/-- The `N`-th primitive root of unity twiddle factor `ω = exp (2πi / N)` from Section 1. -/
noncomputable def fourierTwiddle (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.fourierTwiddle`. -/
theorem fourierTwiddle_def (N : ℕ) :
    fourierTwiddle N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) :=
  rfl

/-- The twiddle factor `fourierTwiddle N` has unit modulus `1`. -/
@[simp, grind =]
theorem norm_fourierTwiddle (N : ℕ) : ‖fourierTwiddle N‖ = 1 := by
  rw [fourierTwiddle_def, show 2 * Real.pi * Complex.I / (N : ℂ) =
    ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The twiddle factor `fourierTwiddle N` lies in `unitary ℂ`. -/
theorem fourierTwiddle_mem_unitary (N : ℕ) : fourierTwiddle N ∈ unitary ℂ := by
  rw [Unitary.mem_iff, Complex.star_def]
  have hnorm : starRingEnd ℂ (fourierTwiddle N) * fourierTwiddle N = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_fourierTwiddle]
    simp
  exact ⟨hnorm, (mul_comm (starRingEnd ℂ (fourierTwiddle N)) (fourierTwiddle N)) ▸ hnorm⟩

/-- The twiddle factor `fourierTwiddle N` is nonzero. -/
@[simp]
theorem fourierTwiddle_ne_zero (N : ℕ) : fourierTwiddle N ≠ 0 :=
  Complex.exp_ne_zero _

/-- For `N ≠ 0`, `fourierTwiddle N` is an `N`-th root of unity. -/
@[simp]
theorem fourierTwiddle_pow_eq_one (N : ℕ) [NeZero N] : fourierTwiddle N ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [fourierTwiddle_def, ← Complex.exp_nat_mul,
    show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) = 2 * Real.pi * Complex.I by
      field_simp [hN]]
  exact Complex.exp_two_pi_mul_I

/-- For any `N : ℕ` and `k : ℤ`, `fourierTwiddle N ^ k = exp (2πi k / N)`. -/
theorem fourierTwiddle_zpow_eq_exp (N : ℕ) (k : ℤ) :
    fourierTwiddle N ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ)) := by
  rw [fourierTwiddle_def, ← Complex.exp_int_mul]
  congr 1
  ring

/-- Complex conjugation sends `fourierTwiddle N` to its inverse. -/
@[simp, grind =]
theorem star_fourierTwiddle (N : ℕ) : star (fourierTwiddle N) = (fourierTwiddle N)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (fourierTwiddle_mem_unitary N).1).symm

/-- Explicit negative-phase exponential formula for `(fourierTwiddle N)⁻¹`. -/
theorem fourierTwiddle_inv_eq_exp (N : ℕ) :
    (fourierTwiddle N)⁻¹ = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := by
  rw [fourierTwiddle_def, ← Complex.exp_neg]
  congr 1
  ring

/-- The unnormalized `N × N` discrete Fourier transform matrix `F` from Section 1, with `(j, k)`
entry `exp (-2πi j k / N)`. -/
noncomputable def discreteFourierMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (j k : Fin N) ↦
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.discreteFourierMatrix`. -/
theorem discreteFourierMatrix_def (N : ℕ) :
    discreteFourierMatrix N =
      Matrix.of fun (j k : Fin N) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.discreteFourierMatrix`. -/
@[simp, grind =]
theorem discreteFourierMatrix_apply (N : ℕ) (j k : Fin N) :
    discreteFourierMatrix N j k =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- For `N ≠ 0`, `discreteFourierMatrix N` equals `√N` times the unitary `Matrix.dftMatrix N`. -/
theorem discreteFourierMatrix_eq_smul_dftMatrix (N : ℕ) [NeZero N] :
    discreteFourierMatrix N = (Real.sqrt N : ℂ) • dftMatrix N := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  ext j k
  rw [Matrix.smul_apply, smul_eq_mul, dftMatrix_apply, discreteFourierMatrix_apply,
    mul_inv_cancel_left₀ hsqrt]

/-- Twiddle-power expression `F_{j, k} = ω ^ (-(j * k))`. -/
theorem discreteFourierMatrix_apply_eq_fourierTwiddle (N : ℕ) (j k : Fin N) :
    discreteFourierMatrix N j k = fourierTwiddle N ^ (-((j.1 * k.1 : ℕ) : ℤ)) := by
  rw [discreteFourierMatrix_apply, fourierTwiddle_zpow_eq_exp]
  congr 1
  push_cast
  ring

/-- Column orthogonality of the DFT matrix: `Fᴴ * F = N • 1` for `N ≠ 0`. -/
theorem discreteFourierMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (discreteFourierMatrix N)ᴴ * discreteFourierMatrix N = (N : ℂ) • 1 := by
  rw [discreteFourierMatrix_eq_smul_dftMatrix, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, dftMatrix_conjTranspose_mul_self N, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N),
    Complex.ofReal_natCast]

/-- Row orthogonality of the DFT matrix: `F * Fᴴ = N • 1` for `N ≠ 0`. -/
theorem discreteFourierMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    discreteFourierMatrix N * (discreteFourierMatrix N)ᴴ = (N : ℂ) • 1 := by
  have hunit : dftMatrix N * (dftMatrix N)ᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (dftMatrix_mem_unitaryGroup N)
  rw [discreteFourierMatrix_eq_smul_dftMatrix, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hunit, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

/-- Discrete Fourier transform inversion equivalence from Section 1: `X = F *ᵥ x` if and only if
`x = N⁻¹ • (Fᴴ *ᵥ X)` for `N ≠ 0`. -/
theorem dft_mulVec_eq_iff_inv {N : ℕ} [NeZero N] (x X : Fin N → ℂ) :
    X = discreteFourierMatrix N *ᵥ x ↔
      x = ((N : ℂ)⁻¹) • ((discreteFourierMatrix N)ᴴ *ᵥ X) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  constructor
  · rintro rfl
    rw [mulVec_mulVec, discreteFourierMatrix_conjTranspose_mul_self, smul_mulVec, one_mulVec,
      smul_smul, inv_mul_cancel₀ hN, one_smul]
  · rintro rfl
    rw [mulVec_smul, mulVec_mulVec, discreteFourierMatrix_mul_conjTranspose, smul_mulVec,
      one_mulVec, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-! ### Section 1.1: Diagonal Shifts, Contiguous Submatrices, and Wrapped Windows -/

/-- The `n × n` diagonal phase-shift matrix `D_n^α` with `(j, j)` entry `exp (-2πi j α / N)`.
Explicitly parameterizing by `α : ℝ` fixes branch cuts for fractional shifts (Footnote 1). -/
noncomputable def fourierDiagShift (N n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j : Fin n ↦
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (α : ℂ) / (N : ℂ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.fourierDiagShift`. -/
theorem fourierDiagShift_def (N n : ℕ) (α : ℝ) :
    fourierDiagShift N n α = Matrix.diagonal fun j : Fin n ↦
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (α : ℂ) / (N : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.fourierDiagShift`. -/
@[simp, grind =]
theorem fourierDiagShift_apply (N n : ℕ) (α : ℝ) (i j : Fin n) :
    fourierDiagShift N n α i j =
      if i = j then Complex.exp (-2 * Real.pi * Complex.I * (i : ℂ) * (α : ℂ) / (N : ℂ))
      else 0 :=
  rfl

/-- At shift `α = 0`, `fourierDiagShift N n 0` is the identity matrix. -/
@[simp]
theorem fourierDiagShift_zero (N n : ℕ) : fourierDiagShift N n 0 = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- Additivity of the shift parameter: `fourierDiagShift N n (α + β) = D_n^α * D_n^β`. -/
theorem fourierDiagShift_add (N n : ℕ) (α β : ℝ) :
    fourierDiagShift N n (α + β) = fourierDiagShift N n α * fourierDiagShift N n β := by
  rw [fourierDiagShift_def, fourierDiagShift_def, fourierDiagShift_def, diagonal_mul_diagonal]
  congr 1
  funext j
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The conjugate transpose of `fourierDiagShift N n α` is `fourierDiagShift N n (-α)`. -/
@[simp]
theorem fourierDiagShift_conjTranspose (N n : ℕ) (α : ℝ) :
    (fourierDiagShift N n α)ᴴ = fourierDiagShift N n (-α) := by
  rw [fourierDiagShift_def, fourierDiagShift_def, diagonal_conjTranspose]
  congr 1
  funext j
  rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, Complex.ofReal_neg]
  ring

/-- Right-inversion of `fourierDiagShift`: `D_n^α * D_n^(-α) = 1`. -/
@[simp]
theorem fourierDiagShift_mul_neg (N n : ℕ) (α : ℝ) :
    fourierDiagShift N n α * fourierDiagShift N n (-α) = 1 := by
  rw [← fourierDiagShift_add, add_neg_cancel, fourierDiagShift_zero]

/-- Left-inversion of `fourierDiagShift`: `D_n^(-α) * D_n^α = 1`. -/
@[simp]
theorem fourierDiagShift_neg_mul (N n : ℕ) (α : ℝ) :
    fourierDiagShift N n (-α) * fourierDiagShift N n α = 1 := by
  rw [← fourierDiagShift_add, neg_add_cancel, fourierDiagShift_zero]

/-- Every diagonal phase-shift matrix `fourierDiagShift N n α` lies in `unitaryGroup (Fin n) ℂ`. -/
theorem fourierDiagShift_mem_unitaryGroup (N n : ℕ) (α : ℝ) :
    fourierDiagShift N n α ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fourierDiagShift_conjTranspose,
    fourierDiagShift_mul_neg]

private lemma fourierDiagShift_pow (N n m : ℕ) :
    fourierDiagShift N n 1 ^ m = fourierDiagShift N n (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← fourierDiagShift_add, Nat.cast_add, Nat.cast_one]

/-- Integer powers of the unit shift `D_n = fourierDiagShift N n 1` coincide with
`fourierDiagShift N n k` for every `k : ℤ`. -/
theorem fourierDiagShift_zpow (N n : ℕ) (k : ℤ) :
    fourierDiagShift N n 1 ^ k = fourierDiagShift N n (k : ℝ) := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, fourierDiagShift_pow, Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc, fourierDiagShift_pow, Int.cast_negSucc]
    exact Matrix.inv_eq_right_inv (fourierDiagShift_mul_neg N n _)

/-- The leading contiguous `p × q` Fourier submatrix `A` from Section 1.1, with `(j, k)` entry
`exp (-2πi j k / N)`. -/
noncomputable def fourierWindow (N p q : ℕ) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun (j : Fin p) (k : Fin q) ↦
    Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.fourierWindow`. -/
theorem fourierWindow_def (N p q : ℕ) :
    fourierWindow N p q =
      Matrix.of fun (j : Fin p) (k : Fin q) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.fourierWindow`. -/
@[simp, grind =]
theorem fourierWindow_apply (N p q : ℕ) (j : Fin p) (k : Fin q) :
    fourierWindow N p q j k =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- When `p ≤ N` and `q ≤ N`, `fourierWindow N p q` is the leading `p × q` submatrix of
`discreteFourierMatrix N`. -/
theorem fourierWindow_eq_submatrix {N p q : ℕ} (hp : p ≤ N) (hq : q ≤ N) :
    fourierWindow N p q =
      (discreteFourierMatrix N).submatrix (Fin.castLE hp) (Fin.castLE hq) := by
  ext j k
  simp

/-- The contiguous `p × q` Fourier submatrix `B` starting at `(j0, k0)` with periodic
wrap-around modulo `N` from Section 1.1. -/
noncomputable def shiftedFourierWindow (N p q j0 k0 : ℕ) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun j k ↦
    Complex.exp
      (-2 * Real.pi * Complex.I * (((j0 + j.1) % N : ℕ) : ℂ) *
        (((k0 + k.1) % N : ℕ) : ℂ) / (N : ℂ))

/-- Definitional expansion of `Papers.arxiv_2208_12583.shiftedFourierWindow`. -/
theorem shiftedFourierWindow_def (N p q j0 k0 : ℕ) :
    shiftedFourierWindow N p q j0 k0 =
      Matrix.of fun j k ↦
        Complex.exp
          (-2 * Real.pi * Complex.I * (((j0 + j.1) % N : ℕ) : ℂ) *
            (((k0 + k.1) % N : ℕ) : ℂ) / (N : ℂ)) :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.shiftedFourierWindow`. -/
@[simp, grind =]
theorem shiftedFourierWindow_apply (N p q j0 k0 : ℕ) (j : Fin p) (k : Fin q) :
    shiftedFourierWindow N p q j0 k0 j k =
      Complex.exp
        (-2 * Real.pi * Complex.I * (((j0 + j.1) % N : ℕ) : ℂ) *
          (((k0 + k.1) % N : ℕ) : ℂ) / (N : ℂ)) :=
  rfl

/-- For `N ≠ 0`, `shiftedFourierWindow N p q j0 k0` is the periodically wrapped submatrix of
`discreteFourierMatrix N`. -/
theorem shiftedFourierWindow_eq_submatrix (N p q j0 k0 : ℕ) [NeZero N] :
    shiftedFourierWindow N p q j0 k0 =
      (discreteFourierMatrix N).submatrix
        (fun j : Fin p ↦ ⟨(j0 + j.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩)
        (fun k : Fin q ↦ ⟨(k0 + k.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩) := by
  ext j k
  simp

private lemma exp_neg_two_pi_I_mul_mod {N : ℕ} [NeZero N] (a b : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * ((a % N : ℕ) : ℂ) * ((b % N : ℕ) : ℂ) / (N : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (N : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let m : ℕ := (a / N) * b + (a % N) * (b / N)
  have hm : a * b = (a % N) * (b % N) + N * m := by
    calc a * b
        = (N * (a / N) + a % N) * b := by rw [Nat.div_add_mod]
      _ = N * ((a / N) * b) + (a % N) * b := by ring
      _ = N * ((a / N) * b) + (a % N) * (N * (b / N) + b % N) := by conv_rhs => rw [Nat.div_add_mod]
      _ = (a % N) * (b % N) + N * m := by dsimp [m]; ring
  have hmC : (a : ℂ) * (b : ℂ) = ((a % N : ℕ) : ℂ) * ((b % N : ℕ) : ℂ) + (N : ℂ) * (m : ℂ) := by
    exact_mod_cast hm
  rw [mul_assoc (-2 * Real.pi * Complex.I) (a : ℂ) (b : ℂ), hmC,
    show -2 * Real.pi * Complex.I *
        (((a % N : ℕ) : ℂ) * ((b % N : ℕ) : ℂ) + (N : ℂ) * (m : ℂ)) / (N : ℂ) =
      -2 * Real.pi * Complex.I * ((a % N : ℕ) : ℂ) * ((b % N : ℕ) : ℂ) / (N : ℂ) +
        ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hN]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifting by `(0, 0)` recovers the leading Fourier window `fourierWindow N p q` for `N ≠ 0`. -/
@[simp]
theorem shiftedFourierWindow_zero (N p q : ℕ) [NeZero N] :
    shiftedFourierWindow N p q 0 0 = fourierWindow N p q := by
  ext j k
  rw [shiftedFourierWindow_apply, fourierWindow_apply, Nat.zero_add, Nat.zero_add,
    exp_neg_two_pi_I_mul_mod]

/-- Diagonal phase-shift formula (Eq. (1)) for any shifted Fourier submatrix:
`B = ω ^ (-(j0 * k0)) • (D_p ^ k0 * A * D_q ^ j0)`. -/
theorem shiftedFourierWindow_eq (N p q j0 k0 : ℕ) [NeZero N] :
    shiftedFourierWindow N p q j0 k0 =
      fourierTwiddle N ^ (-((j0 * k0 : ℕ) : ℤ)) •
        (fourierDiagShift N p 1 ^ k0 * fourierWindow N p q * fourierDiagShift N q 1 ^ j0) := by
  rw [fourierDiagShift_pow, fourierDiagShift_pow, fourierTwiddle_zpow_eq_exp]
  ext j k
  rw [shiftedFourierWindow_apply, Matrix.smul_apply, smul_eq_mul, fourierDiagShift_def,
    fourierDiagShift_def, Matrix.mul_diagonal, Matrix.diagonal_mul, fourierWindow_apply,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  refine (exp_neg_two_pi_I_mul_mod (j0 + j.1) (k0 + k.1)).trans ?_
  congr 1
  push_cast
  ring

/-- Inverse recovery of the leading Fourier window `A` from a shifted window `B`:
`A = ω ^ (j0 * k0) • (D_p ^ (-k0) * B * D_q ^ (-j0))`. -/
theorem fourierWindow_eq_shiftedFourierWindow (N p q j0 k0 : ℕ) [NeZero N] :
    fourierWindow N p q =
      fourierTwiddle N ^ (j0 * k0) •
        (fourierDiagShift N p 1 ^ (-(k0 : ℤ)) * shiftedFourierWindow N p q j0 k0 *
          fourierDiagShift N q 1 ^ (-(j0 : ℤ))) := by
  rw [shiftedFourierWindow_eq N p q j0 k0, fourierDiagShift_zpow, fourierDiagShift_zpow,
    fourierDiagShift_pow, fourierDiagShift_pow]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← zpow_natCast (fourierTwiddle N),
    ← zpow_add₀ (fourierTwiddle_ne_zero N), add_neg_cancel, zpow_zero, one_smul]
  simp only [Int.cast_neg, Int.cast_natCast, ← Matrix.mul_assoc, fourierDiagShift_neg_mul,
    Matrix.one_mul]
  rw [Matrix.mul_assoc, fourierDiagShift_mul_neg, Matrix.mul_one]

/-- Shifted contiguous Fourier submatrices have the exact same singular values as the leading
Fourier window `fourierWindow N p q`. -/
theorem singularValues_shiftedFourierWindow_eq (N p q j0 k0 : ℕ) [NeZero N] :
    (toEuclideanLin (shiftedFourierWindow N p q j0 k0)).singularValues =
      (toEuclideanLin (fourierWindow N p q)).singularValues := by
  rw [shiftedFourierWindow_eq N p q j0 k0, fourierDiagShift_pow, fourierDiagShift_pow]
  let U : unitaryGroup (Fin p) ℂ :=
    ⟨fourierDiagShift N p (k0 : ℝ), fourierDiagShift_mem_unitaryGroup N p (k0 : ℝ)⟩
  let V : unitaryGroup (Fin q) ℂ :=
    ⟨fourierDiagShift N q (j0 : ℝ), fourierDiagShift_mem_unitaryGroup N q (j0 : ℝ)⟩
  rw [LinearEquiv.map_smul, LinearMap.singularValues_smul, norm_zpow, norm_fourierTwiddle,
    _root_.one_zpow, one_smul]
  change (toEuclideanLin ((U : Matrix (Fin p) (Fin p) ℂ) * fourierWindow N p q *
      (V : Matrix (Fin q) (Fin q) ℂ))).singularValues =
    (toEuclideanLin (fourierWindow N p q)).singularValues
  rw [singularValues_toEuclideanLin_mul_unitary, singularValues_toEuclideanLin_unitary_mul]

/-! ### Section 2.6: Row Restriction, Zero-Padding, and Eq. (14) (`A = R_p F E_q`) -/

/-- The `p × N` real row-restriction matrix `R_p` keeping the first `p` entries of a vector of
length `N` (Section 2.6). -/
def rowRestrictMatrix (p N : ℕ) : Matrix (Fin p) (Fin N) ℝ :=
  Matrix.of fun (j : Fin p) (k : Fin N) ↦ if (j : ℕ) = (k : ℕ) then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2208_12583.rowRestrictMatrix`. -/
theorem rowRestrictMatrix_def (p N : ℕ) :
    rowRestrictMatrix p N =
      Matrix.of fun (j : Fin p) (k : Fin N) ↦ if (j : ℕ) = (k : ℕ) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.rowRestrictMatrix`. -/
@[simp, grind =]
theorem rowRestrictMatrix_apply (p N : ℕ) (j : Fin p) (k : Fin N) :
    rowRestrictMatrix p N j k = if (j : ℕ) = (k : ℕ) then 1 else 0 :=
  rfl

/-- The `N × q` real zero-padding matrix `E_q` extending a vector of length `q` to length `N` by
appending zeros (Section 2.6). -/
def zeroPadMatrix (N q : ℕ) : Matrix (Fin N) (Fin q) ℝ :=
  Matrix.of fun (j : Fin N) (k : Fin q) ↦ if (j : ℕ) = (k : ℕ) then 1 else 0

/-- Definitional expansion of `Papers.arxiv_2208_12583.zeroPadMatrix`. -/
theorem zeroPadMatrix_def (N q : ℕ) :
    zeroPadMatrix N q =
      Matrix.of fun (j : Fin N) (k : Fin q) ↦ if (j : ℕ) = (k : ℕ) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.zeroPadMatrix`. -/
@[simp, grind =]
theorem zeroPadMatrix_apply (N q : ℕ) (j : Fin N) (k : Fin q) :
    zeroPadMatrix N q j k = if (j : ℕ) = (k : ℕ) then 1 else 0 :=
  rfl

/-- The transpose of `zeroPadMatrix N q` is `rowRestrictMatrix q N`. -/
@[simp]
theorem transpose_zeroPadMatrix (N q : ℕ) :
    (zeroPadMatrix N q)ᵀ = rowRestrictMatrix q N := by
  ext j k
  simp [eq_comm]

/-- The transpose of `rowRestrictMatrix p N` is `zeroPadMatrix N p`. -/
@[simp]
theorem transpose_rowRestrictMatrix (p N : ℕ) :
    (rowRestrictMatrix p N)ᵀ = zeroPadMatrix N p := by
  ext j k
  simp [eq_comm]

/-- For `p ≤ N`, `rowRestrictMatrix p N` is a real co-isometry: `R_p * R_pᵀ = 1`. -/
theorem rowRestrictMatrix_mul_transpose {p N : ℕ} (hp : p ≤ N) :
    rowRestrictMatrix p N * (rowRestrictMatrix p N)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (Fin.castLE hp i)]
  · simp [Fin.ext_iff, eq_comm]
  · intro k _ hk
    have hne : (i : ℕ) ≠ k := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For `q ≤ N`, `zeroPadMatrix N q` is a real isometry: `E_qᵀ * E_q = 1`. -/
theorem zeroPadMatrix_transpose_mul {N q : ℕ} (hq : q ≤ N) :
    (zeroPadMatrix N q)ᵀ * zeroPadMatrix N q = 1 := by
  rw [transpose_zeroPadMatrix, ← transpose_rowRestrictMatrix]
  exact rowRestrictMatrix_mul_transpose hq

/-- FFT factorization of the leading Fourier submatrix (Eq. (14)): `A = R_p * F * E_q` whenever
`p ≤ N` and `q ≤ N`. -/
theorem fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad {N p q : ℕ}
    (hp : p ≤ N) (hq : q ≤ N) :
    fourierWindow N p q =
      (rowRestrictMatrix p N).map Complex.ofReal * discreteFourierMatrix N *
        (zeroPadMatrix N q).map Complex.ofReal := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hq k)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hp j)]
    · simp
    · intro r _ hr
      have hne : (j : ℕ) ≠ r := fun h ↦ hr (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro s _ hs
    have hne : (s : ℕ) ≠ k := fun h ↦ hs (Fin.ext h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Vandermonde Full Rank, Singular Value Positivity, and `√N` Upper Bound -/

/-- Every leading `r × r` Fourier submatrix with `r ≤ N` and `N ≠ 0` is nonsingular, via
identification with a Vandermonde matrix at distinct `N`-th roots of unity. -/
theorem det_fourierWindow_square_ne_zero {N r : ℕ} [NeZero N] (hr : r ≤ N) :
    (fourierWindow N r r).det ≠ 0 := by
  let v : Fin r → ℂ := fun j ↦ Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))
  have hvan : fourierWindow N r r = Matrix.vandermonde v := by
    ext j k
    rw [fourierWindow_apply, Matrix.vandermonde_apply]
    dsimp [v]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hvan, Matrix.det_vandermonde_ne_zero_iff]
  intro j₁ j₂ hj
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hj
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : -((j₁ : ℂ) / (N : ℂ)) = -((j₂ : ℂ) / (N : ℂ)) + (m : ℂ) := by
    apply mul_left_cancel₀ h2piI
    linear_combination hm
  have hmul' : (j₂ : ℂ) - (j₁ : ℂ) = (m : ℂ) * (N : ℂ) := by
    have hscaled := congrArg (· * (N : ℂ)) hmul
    field_simp [hN] at hscaled
    linear_combination hscaled
  have hdiffZ : (j₂ : ℤ) - (j₁ : ℤ) = m * (N : ℤ) := by exact_mod_cast hmul'
  have hm0 : m = 0 := by
    nlinarith [Int.ofNat_lt.mpr (j₁.2.trans_le hr), Int.ofNat_lt.mpr (j₂.2.trans_le hr),
      Int.natCast_nonneg j₁.1, Int.natCast_nonneg j₂.1]
  rw [hm0, zero_mul] at hdiffZ
  exact Fin.ext (by omega)

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, `fourierWindow N p q` has full rank `min p q`. -/
theorem rank_fourierWindow {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    (fourierWindow N p q).rank = min p q := by
  refine le_antisymm ?_ ?_
  · exact le_min
      (by simpa using (fourierWindow N p q).rank_le_card_height)
      (by simpa using (fourierWindow N p q).rank_le_card_width)
  · have hmin : min p q ≤ N := by
      rcases le_total p q with hpq | hqp
      · simpa [min_eq_left hpq] using hp
      · simpa [min_eq_right hqp] using hq
    have hsub : (fourierWindow N p q).submatrix (Fin.castLE (min_le_left p q))
        (Fin.castLE (min_le_right p q)) = fourierWindow N (min p q) (min p q) := by
      ext j k
      simp
    have hdet : ((fourierWindow N p q).submatrix (Fin.castLE (min_le_left p q))
        (Fin.castLE (min_le_right p q))).det ≠ 0 := by
      rw [hsub]
      exact det_fourierWindow_square_ne_zero hmin
    have hrank : ((fourierWindow N p q).submatrix (Fin.castLE (min_le_left p q))
        (Fin.castLE (min_le_right p q))).rank = min p q := by
      simpa using rank_of_det_ne_zero hdet
    exact hrank ▸ Matrix.rank_submatrix_le (fourierWindow N p q) _ _

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, every shifted Fourier submatrix
`shiftedFourierWindow N p q j0 k0` also has full rank `min p q`. -/
theorem rank_shiftedFourierWindow {N p q : ℕ} (j0 k0 : ℕ) [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    (shiftedFourierWindow N p q j0 k0).rank = min p q := by
  rw [rank_eq_finrank_range_toEuclideanLin, ← LinearMap.card_support_singularValues,
    singularValues_shiftedFourierWindow_eq, LinearMap.card_support_singularValues,
    ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, the first `min p q` singular values of `fourierWindow N p q`
are strictly positive. -/
theorem singularValues_fourierWindow_pos {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ∀ k < min p q, 0 < (toEuclideanLin (fourierWindow N p q)).singularValues k := by
  intro k hk
  rwa [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]

private lemma norm_toEuclideanLin_rowRestrictMatrix_le {p N : ℕ} (hp : p ≤ N)
    (z : EuclideanSpace ℂ (Fin N)) :
    ‖toEuclideanLin ((rowRestrictMatrix p N).map Complex.ofReal) z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp_rw [EuclideanSpace.norm_sq_eq]
  have hcoord (i : Fin p) :
      (toEuclideanLin ((rowRestrictMatrix p N).map Complex.ofReal) z) i =
        z (Fin.castLE hp i) := by
    rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (Fin.castLE hp i)]
    · simp
    · intro k _ hk
      have hne : (i : ℕ) ≠ k := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hcoord]
  change ∑ x : Fin p, ‖z.ofLp (Fin.castLEEmb hp x)‖ ^ 2 ≤ ∑ x : Fin N, ‖z.ofLp x‖ ^ 2
  rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hp) (fun j ↦ ‖z.ofLp j‖ ^ 2)]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

private lemma norm_toEuclideanLin_discreteFourierMatrix {N : ℕ} [NeZero N]
    (y : EuclideanSpace ℂ (Fin N)) :
    ‖toEuclideanLin (discreteFourierMatrix N) y‖ = Real.sqrt N * ‖y‖ := by
  rw [discreteFourierMatrix_eq_smul_dftMatrix, LinearEquiv.map_smul, LinearMap.smul_apply,
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg N)]
  have hU := Unitary.map_mem (toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) (dftMatrix_mem_unitaryGroup N)
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.norm_map_of_mem_unitary hU]

private lemma norm_toEuclideanLin_zeroPadMatrix {N q : ℕ} (hq : q ≤ N)
    (x : EuclideanSpace ℂ (Fin q)) :
    ‖toEuclideanLin ((zeroPadMatrix N q).map Complex.ofReal) x‖ = ‖x‖ := by
  have hE : ((zeroPadMatrix N q).map Complex.ofReal)ᴴ *
      (zeroPadMatrix N q).map Complex.ofReal = 1 := by
    ext i j
    have hentry := congr_fun (congr_fun (zeroPadMatrix_transpose_mul hq) i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hentry, Matrix.one_apply]
    split_ifs <;> simp
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← Complex.ofReal_inj]
  have hnorm_inner (m : ℕ) (v : EuclideanSpace ℂ (Fin m)) :
      ((‖v‖ ^ 2 : ℝ) : ℂ) = inner ℂ v v := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hnorm_inner N, hnorm_inner q, ← LinearMap.adjoint_inner_right,
    ← toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    hE, toLpLin_one, LinearMap.id_apply]

/-- For `N ≠ 0`, `p ≤ N`, and `q ≤ N`, every singular value of `fourierWindow N p q` is at most
`√N`. -/
theorem singularValues_fourierWindow_le_sqrt {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ∀ k : ℕ, (toEuclideanLin (fourierWindow N p q)).singularValues k ≤ Real.sqrt N := by
  intro k
  refine LinearMap.singularValues_le_of_norm_apply_le (Real.sqrt_nonneg N) (fun x ↦ ?_) k
  rw [fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad hp hq, Matrix.mul_assoc,
    toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, toLpLin_mul_same,
    LinearMap.comp_apply]
  calc ‖toEuclideanLin ((rowRestrictMatrix p N).map Complex.ofReal)
        (toEuclideanLin (discreteFourierMatrix N)
          (toEuclideanLin ((zeroPadMatrix N q).map Complex.ofReal) x))‖
      ≤ ‖toEuclideanLin (discreteFourierMatrix N)
          (toEuclideanLin ((zeroPadMatrix N q).map Complex.ofReal) x)‖ :=
        norm_toEuclideanLin_rowRestrictMatrix_le hp _
    _ = Real.sqrt N * ‖toEuclideanLin ((zeroPadMatrix N q).map Complex.ofReal) x‖ :=
        norm_toEuclideanLin_discreteFourierMatrix _
    _ = Real.sqrt N * ‖x‖ := by rw [norm_toEuclideanLin_zeroPadMatrix hq]

/-- Concrete `(N, p, q) = (3, 2, 2)` witness verifying non-vacuity of full rank `2`, determinant
nonvanishing, strict positivity of both leading singular values, and the `≤ √3` upper bound. -/
theorem fourierWindow_three_two_two_witness :
    (fourierWindow 3 2 2).rank = 2 ∧
      (fourierWindow 3 2 2).det ≠ 0 ∧
      (∀ k < 2, 0 < (toEuclideanLin (fourierWindow 3 2 2)).singularValues k) ∧
      (∀ k, (toEuclideanLin (fourierWindow 3 2 2)).singularValues k ≤ Real.sqrt 3) :=
  ⟨by simpa using rank_fourierWindow (N := 3) (p := 2) (q := 2) (by omega) (by omega),
   det_fourierWindow_square_ne_zero (N := 3) (r := 2) (by omega),
   by simpa using singularValues_fourierWindow_pos (N := 3) (p := 2) (q := 2) (by omega) (by omega),
   singularValues_fourierWindow_le_sqrt (N := 3) (p := 2) (q := 2) (by omega) (by omega)⟩

end Papers.arxiv_2208_12583
