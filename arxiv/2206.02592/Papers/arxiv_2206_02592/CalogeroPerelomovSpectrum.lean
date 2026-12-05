/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei,
   "The eigenvectors-eigenvalues identity and Sun's conjectures on determinants and permanents",
   arXiv:2206.02592 (v1), https://arxiv.org/abs/2206.02592. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CalogeroPerelomov
public import Papers.arxiv_2206_02592.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# Calogero-Perelomov Matrix Spectral Decomposition and Primitive-Root Transfers

Recalls the canonical Calogero-Perelomov cotangent matrix, eigenvalues, orthonormal Fourier
eigenbasis, characteristic polynomial factorization, and even-order determinant from
`PaperLib.LinearAlgebra.Matrix.CalogeroPerelomov` into `Papers.arxiv_2206_02592`, and proves
the `(n - 1) × (n - 1)` principal minor bridge and primitive-root Galois permutation transfers under
standard Lean axioms.

## Main declarations

- `calogeroPerelomovMat`, `calogeroPerelomovMat_def`, `calogeroPerelomovMat_apply_self`,
  `calogeroPerelomovMat_apply_ne`, `calogeroPerelomovEigval`, `calogeroPerelomovEigval_def`,
  `calogeroPerelomovEigval_apply`, `calogeroPerelomovEigval_eq_intCast`,
  `calogeroPerelomovEigvec`, `calogeroPerelomovEigvec_def`, `calogeroPerelomovEigvec_apply`,
  `calogeroPerelomovBasis`, `calogeroPerelomovBasis_def`, `calogeroPerelomovBasis_apply`
- `sin_sub_mul_pi_div_ne_zero`, `calogeroPerelomovMat_apply_ne_eq_two_div`,
  `isHermitian_calogeroPerelomovMat`, `calogeroPerelomovEigvec_norm_sq`,
  `orthonormal_calogeroPerelomovEigvec`, `norm_calogeroPerelomovEigvec`,
  `calogeroPerelomovMat_mulVec_eigvec`, `det_calogeroPerelomovMat_even`,
  `charpoly_calogeroPerelomovMat`, `calogero_perelomov_theorem`,
  `calogero_perelomov_fin2_witness`
- `calogeroPerelomovMat_submatrix_castLE`: leading `(n - 1) × (n - 1)` principal submatrix
  bridge to `2 • offDiagRootMat (exp (2πi / n)) (n - 1)`.
- `sum_derangements_inv_root_eq_of_isPrimitiveRoot`,
  `sum_derangements_sub_inv_root_eq_of_isPrimitiveRoot`: invariance of weighted derangement sums
  across all primitive `n`-th roots of unity.

## Source correspondence

- `main.tex` (`arXiv:2206.02592v1`):
  - Theorem 2.1 (, lines 172-184): `calogeroPerelomovMat`,
    `calogeroPerelomovEigval`, `calogeroPerelomovEigvec`, `calogeroPerelomovBasis`,
    `isHermitian_calogeroPerelomovMat`, `orthonormal_calogeroPerelomovEigvec`,
    `norm_calogeroPerelomovEigvec`, `calogeroPerelomovEigval_eq_intCast`,
    `calogeroPerelomovMat_mulVec_eigvec`, `charpoly_calogeroPerelomovMat`,
    `calogero_perelomov_theorem`
  - Proof of `\eqref{eq1.3}` (lines 198-215): `calogeroPerelomovMat_apply_ne_eq_two_div`,
    `det_calogeroPerelomovMat_even`, `calogeroPerelomovMat_submatrix_castLE`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_02592

open scoped BigOperators Matrix Nat Polynomial

/-- The `n × n` Calogero-Perelomov off-diagonal Hermitian cotangent matrix with entries
`(1 - δ_jk)(1 + i cot((j - k) π / n))`. -/
noncomputable abbrev calogeroPerelomovMat := Matrix.calogeroPerelomovMat

/-- Definitional unfolding of `calogeroPerelomovMat`. -/
theorem calogeroPerelomovMat_def (n : ℕ) :
    calogeroPerelomovMat n =
      Matrix.of fun (j k : Fin n) ↦
        if j = k then 0 else 1 + Complex.I * Complex.cot (((j : ℤ) - (k : ℤ)) * Real.pi / n) :=
  Matrix.calogeroPerelomovMat_def n

/-- Diagonal entries of `calogeroPerelomovMat n` vanish. -/
theorem calogeroPerelomovMat_apply_self (n : ℕ) (j : Fin n) :
    calogeroPerelomovMat n j j = 0 :=
  Matrix.calogeroPerelomovMat_apply_self n j

/-- Off-diagonal `(j, k)` entries of `calogeroPerelomovMat n` equal
`1 + i cot((j - k) π / n)`. -/
theorem calogeroPerelomovMat_apply_ne (n : ℕ) {j k : Fin n} (hjk : j ≠ k) :
    calogeroPerelomovMat n j k =
      1 + Complex.I * Complex.cot (((j : ℤ) - (k : ℤ)) * Real.pi / n) :=
  Matrix.calogeroPerelomovMat_apply_ne n hjk

/-- The `i`-th Calogero-Perelomov eigenvalue `2(i + 1) - n - 1` (indexing `i : Fin n` from `0`). -/
abbrev calogeroPerelomovEigval := Matrix.calogeroPerelomovEigval

/-- Definitional unfolding of `calogeroPerelomovEigval`. -/
theorem calogeroPerelomovEigval_def (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigval n i = 2 * ((i : ℕ) + 1 : ℝ) - n - 1 :=
  Matrix.calogeroPerelomovEigval_def n i

/-- Evaluation of `calogeroPerelomovEigval n i` as `2(i + 1) - n - 1`. -/
theorem calogeroPerelomovEigval_apply (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigval n i = 2 * ((i : ℕ) + 1 : ℝ) - n - 1 :=
  Matrix.calogeroPerelomovEigval_apply n i

/-- Each eigenvalue `calogeroPerelomovEigval n i` equals the integer `2(i + 1) - n - 1` cast to
`ℝ`. -/
theorem calogeroPerelomovEigval_eq_intCast (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigval n i = ((2 * ((i : ℕ) + 1 : ℤ) - (n : ℤ) - 1 : ℤ) : ℝ) :=
  Matrix.calogeroPerelomovEigval_eq_intCast n i

/-- The `i`-th Calogero-Perelomov unit eigenvector with `j`-th component
`exp(-2πi (i + 1)(j + 1) / n) / √n`. -/
noncomputable abbrev calogeroPerelomovEigvec := Matrix.calogeroPerelomovEigvec

/-- Definitional unfolding of `calogeroPerelomovEigvec`. -/
theorem calogeroPerelomovEigvec_def (n : ℕ) (i : Fin n) :
    calogeroPerelomovEigvec n i =
      WithLp.toLp 2 fun (j : Fin n) ↦
        Complex.exp (-2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) /
          Real.sqrt n :=
  Matrix.calogeroPerelomovEigvec_def n i

/-- Coordinate evaluation of `calogeroPerelomovEigvec n i` at index `j : Fin n`. -/
theorem calogeroPerelomovEigvec_apply (n : ℕ) (i j : Fin n) :
    ⇑(calogeroPerelomovEigvec n i) j =
      Complex.exp (-2 * Real.pi * Complex.I * (((i : ℕ) + 1 : ℂ) * ((j : ℕ) + 1 : ℂ)) / n) /
        Real.sqrt n :=
  Matrix.calogeroPerelomovEigvec_apply n i j

/-- For `0 < n` and distinct indices `j ≠ k` in `Fin n`, `sin (((j - k) * π) / n)` is nonzero. -/
theorem sin_sub_mul_pi_div_ne_zero {n : ℕ} (hn : 0 < n) {j k : Fin n} (hjk : j ≠ k) :
    Complex.sin (((j : ℤ) - (k : ℤ)) * Real.pi / n) ≠ 0 :=
  Matrix.sin_sub_mul_pi_div_ne_zero hn hjk

/-- Off-diagonal entries of `calogeroPerelomovMat n` equal `2 / (1 - ζ₀ ^ (j - k))`, where
`ζ₀ = exp (2πi / n)`. -/
theorem calogeroPerelomovMat_apply_ne_eq_two_div {n : ℕ} (hn : 0 < n) {j k : Fin n}
    (hjk : j ≠ k) :
    calogeroPerelomovMat n j k =
      2 / (1 - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((j : ℤ) - (k : ℤ))) :=
  Matrix.calogeroPerelomovMat_apply_ne_eq_two_div hn hjk

/-- The Calogero-Perelomov matrix `calogeroPerelomovMat n` is Hermitian for every `n : ℕ`. -/
theorem isHermitian_calogeroPerelomovMat (n : ℕ) : (calogeroPerelomovMat n).IsHermitian :=
  Matrix.isHermitian_calogeroPerelomovMat n

/-- Every component of `calogeroPerelomovEigvec n i` has squared norm `n⁻¹` for `0 < n`. -/
theorem calogeroPerelomovEigvec_norm_sq {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    ‖⇑(calogeroPerelomovEigvec n i) j‖ ^ 2 = (n : ℝ)⁻¹ :=
  Matrix.calogeroPerelomovEigvec_norm_sq hn i j

/-- The vectors `calogeroPerelomovEigvec n` form an orthonormal family in
`EuclideanSpace ℂ (Fin n)` for `0 < n`. -/
theorem orthonormal_calogeroPerelomovEigvec {n : ℕ} (hn : 0 < n) :
    Orthonormal ℂ (calogeroPerelomovEigvec n) :=
  Matrix.orthonormal_calogeroPerelomovEigvec hn

/-- Each eigenvector `calogeroPerelomovEigvec n i` has Euclidean norm `1` for `0 < n`. -/
theorem norm_calogeroPerelomovEigvec {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ‖calogeroPerelomovEigvec n i‖ = 1 :=
  Matrix.norm_calogeroPerelomovEigvec hn i

/-- The orthonormal eigenbasis of `calogeroPerelomovMat n` in `EuclideanSpace ℂ (Fin n)` for
`0 < n`. -/
noncomputable abbrev calogeroPerelomovBasis := @Matrix.calogeroPerelomovBasis

/-- Definitional unfolding of `calogeroPerelomovBasis`. -/
theorem calogeroPerelomovBasis_def {n : ℕ} (hn : 0 < n) :
    calogeroPerelomovBasis hn =
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      OrthonormalBasis.mk (orthonormal_calogeroPerelomovEigvec hn)
        ((orthonormal_calogeroPerelomovEigvec hn).linearIndependent.span_eq_top_of_card_eq_finrank
          (by simp)).ge :=
  Matrix.calogeroPerelomovBasis_def hn

/-- Applying `calogeroPerelomovBasis hn` to `i : Fin n` yields `calogeroPerelomovEigvec n i`. -/
theorem calogeroPerelomovBasis_apply {n : ℕ} (hn : 0 < n) (i : Fin n) :
    calogeroPerelomovBasis hn i = calogeroPerelomovEigvec n i :=
  Matrix.calogeroPerelomovBasis_apply hn i

/-- For `0 < n` and `i : Fin n`, `calogeroPerelomovEigvec n i` is an eigenvector of
`calogeroPerelomovMat n` with eigenvalue `calogeroPerelomovEigval n i = 2(i + 1) - n - 1`. -/
theorem calogeroPerelomovMat_mulVec_eigvec {n : ℕ} (hn : 0 < n) (i : Fin n) :
    calogeroPerelomovMat n *ᵥ ⇑(calogeroPerelomovEigvec n i) =
      (calogeroPerelomovEigval n i : ℂ) • ⇑(calogeroPerelomovEigvec n i) :=
  Matrix.calogeroPerelomovMat_mulVec_eigvec hn i

/-- The determinant of `calogeroPerelomovMat n` for even `n > 0` equals
`(-1) ^ (n / 2) * ((n - 1)‼) ^ 2`. -/
theorem det_calogeroPerelomovMat_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (calogeroPerelomovMat n).det = (-1 : ℂ) ^ (n / 2) * (((n - 1)‼ : ℕ) : ℂ) ^ 2 :=
  Matrix.det_calogeroPerelomovMat_even hn heven

/-- The characteristic polynomial of `calogeroPerelomovMat n` splits into linear factors over the
eigenvalues `calogeroPerelomovEigval n i = 2(i + 1) - n - 1`. -/
theorem charpoly_calogeroPerelomovMat (n : ℕ) :
    (calogeroPerelomovMat n).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (calogeroPerelomovEigval n i : ℂ)) :=
  Matrix.charpoly_calogeroPerelomovMat n

/-- Theorem 2.1 ( of `arXiv:2206.02592v1`, Calogero–Perelomov): for every `n : ℕ`,
`calogeroPerelomovMat n` is Hermitian with integer eigenvalues `2(i + 1) - n - 1`, orthonormal
eigenvectors `calogeroPerelomovEigvec n i` (for `0 < n`), and characteristic polynomial splitting
over those eigenvalues. -/
theorem calogero_perelomov_theorem (n : ℕ) :
    (calogeroPerelomovMat n).IsHermitian ∧
    (∀ i : Fin n, ∃ m : ℤ, calogeroPerelomovEigval n i = (m : ℝ)) ∧
    (0 < n →
      (∀ i : Fin n, ‖calogeroPerelomovEigvec n i‖ = 1) ∧
      Orthonormal ℂ (calogeroPerelomovEigvec n) ∧
      ∀ i : Fin n,
        calogeroPerelomovMat n *ᵥ ⇑(calogeroPerelomovEigvec n i) =
          (calogeroPerelomovEigval n i : ℂ) • ⇑(calogeroPerelomovEigvec n i)) ∧
    (calogeroPerelomovMat n).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (calogeroPerelomovEigval n i : ℂ)) :=
  Matrix.calogero_perelomov_theorem n

/-- Non-degenerate `n = 2` witness for `calogeroPerelomovMat 2`: Hermiticity, eigenvalues `-1` and
`1`, and determinant `-1`. -/
theorem calogero_perelomov_fin2_witness :
    (calogeroPerelomovMat 2).IsHermitian ∧
    calogeroPerelomovEigval 2 ⟨0, by decide⟩ = -1 ∧
    calogeroPerelomovEigval 2 ⟨1, by decide⟩ = 1 ∧
    (calogeroPerelomovMat 2).det = -1 :=
  Matrix.calogero_perelomov_fin2_witness

/-- The leading `(n - 1) × (n - 1)` principal submatrix of `calogeroPerelomovMat n` (for `0 < n`)
equals `2 • offDiagRootMat (exp (2πi / n)) (n - 1)`. -/
theorem calogeroPerelomovMat_submatrix_castLE {n : ℕ} (hn : 0 < n) :
    (calogeroPerelomovMat n).submatrix (Fin.castLE (Nat.sub_le n 1))
        (Fin.castLE (Nat.sub_le n 1)) =
      (2 : ℂ) • offDiagRootMat (Complex.exp (2 * Real.pi * Complex.I / n)) (n - 1) := by
  ext r s
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hrs : r = s
  · subst hrs
    rw [calogeroPerelomovMat_apply_self, offDiagRootMat_apply_self, mul_zero]
  · rw [calogeroPerelomovMat_apply_ne_eq_two_div hn (fun h ↦ hrs (Fin.castLE_injective _ h)),
      offDiagRootMat_apply_ne _ hrs, ← div_eq_mul_inv]
    rfl

private lemma zpow_eq_of_modEq {ζ₀ : ℂ} {n : ℕ} (hn : n ≠ 0) (hζ₀ : ζ₀ ^ n = 1) {a b : ℤ}
    (hab : a ≡ b [ZMOD n]) : ζ₀ ^ a = ζ₀ ^ b := by
  have hne : ζ₀ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_pow hn] at hζ₀; exact hζ₀)
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hab
  rw [show b = a + (n : ℤ) * q by omega, zpow_add₀ hne, zpow_mul, zpow_natCast, hζ₀,
    one_zpow, mul_one]

private lemma sum_derangements_conj_eq {m n : ℕ} (hn0 : n ≠ 0) {ζ₀ ζ : ℂ}
    (hζ₀ : ζ₀ ^ n = 1) (r : ℕ) (hrpow : ζ₀ ^ r = ζ) (π : Equiv.Perm (Fin m))
    (hπ_diff : ∀ j k : Fin m,
      ((π j : ℤ) - (π k : ℤ)) ≡ (r : ℤ) * ((j : ℤ) - (k : ℤ)) [ZMOD n])
    (w : ℤˣ → ℂ) :
    ∑ τ ∈ derangementsFinset m,
        w (Equiv.Perm.sign τ) * ∏ j : Fin m, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ∑ τ ∈ derangementsFinset m,
        w (Equiv.Perm.sign τ) * ∏ j : Fin m, 1 / (1 - ζ₀ ^ ((j : ℤ) - (τ j : ℤ))) := by
  let conjπ : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun τ ↦ π * τ * π⁻¹
      invFun := fun σ ↦ π⁻¹ * σ * π
      left_inv := fun τ ↦ by group
      right_inv := fun σ ↦ by group }
  refine Finset.sum_nbij' conjπ conjπ.symm ?_ ?_ ?_ ?_ ?_
  · intro τ hτ
    rw [mem_derangementsFinset_iff] at hτ ⊢
    intro k heq
    exact hτ (π.symm k) (by simpa [conjπ] using congrArg π.symm heq)
  · intro σ hσ
    rw [mem_derangementsFinset_iff] at hσ ⊢
    intro k heq
    exact hσ (π k) (by simpa [conjπ] using congrArg π heq)
  · intro τ _; exact conjπ.left_inv τ
  · intro σ _; exact conjπ.right_inv σ
  · intro τ _
    have hsign : (conjπ τ).sign = τ.sign := by
      change (π * τ * π⁻¹).sign = τ.sign
      simp only [map_mul, map_inv, Int.units_inv_eq_self]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
    rw [hsign]
    congr 1
    refine Fintype.prod_equiv π _ _ fun j ↦ ?_
    have hconj_apply : (conjπ τ) (π j) = π (τ j) := by simp [conjπ]
    rw [hconj_apply,
      zpow_eq_of_modEq hn0 hζ₀ (hπ_diff j (τ j)), zpow_mul, zpow_natCast, hrpow]

/-- Weighted sums over `derangementsFinset n` are invariant under changing the primitive `n`-th
root of unity from `exp(2πi / n)` to any primitive `n`-th root `ζ`. -/
theorem sum_derangements_inv_root_eq_of_isPrimitiveRoot {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (w : ℤˣ → ℂ) :
    ∑ τ ∈ derangementsFinset n,
        w (Equiv.Perm.sign τ) * ∏ j : Fin n, 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ∑ τ ∈ derangementsFinset n,
        w (Equiv.Perm.sign τ) *
          ∏ j : Fin n,
            1 / (1 - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((j : ℤ) - (τ j : ℤ))) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ₀ : IsPrimitiveRoot ζ₀ n := Complex.isPrimitiveRoot_exp n hn0
  obtain ⟨r, _, hrcop, hrpow⟩ := hζ₀.isPrimitiveRoot_iff.mp hζ
  let g : Fin n → Fin n := fun j ↦ ⟨(r * j.1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hzmod : ((r : ZMod n) * (a.1 : ZMod n)) = (r : ZMod n) * (b.1 : ZMod n) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact congrArg Fin.val hab
    have ha' : a.1 % n = b.1 % n :=
      (ZMod.natCast_eq_natCast_iff' a.1 b.1 n).mp
        (((ZMod.isUnit_iff_coprime r n).mpr hrcop).mul_left_cancel hzmod)
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at ha'
    exact Fin.ext ha'
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
  have hπ_val : ∀ j : Fin n, ((π j : ℕ) : ℤ) ≡ (r : ℤ) * (j : ℤ) [ZMOD n] := fun j ↦ by
    change (((r * j.1) % n : ℕ) : ℤ) ≡ (r : ℤ) * (j.1 : ℤ) [ZMOD n]
    rw [Int.ModEq, Int.natCast_emod, Int.emod_emod, ← Nat.cast_mul]
  exact sum_derangements_conj_eq hn0 hζ₀.pow_eq_one r hrpow π
    (fun j k ↦ by
      have hsub := (hπ_val j).sub (hπ_val k)
      simpa only [mul_sub] using hsub) w

/-- Weighted sums over `derangementsFinset (n - 1)` are invariant under changing the primitive
`n`-th root of unity from `exp(2πi / n)` to any primitive `n`-th root `ζ`. -/
theorem sum_derangements_sub_inv_root_eq_of_isPrimitiveRoot {n : ℕ} (hn : 1 < n) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (w : ℤˣ → ℂ) :
    ∑ τ ∈ derangementsFinset (n - 1),
        w (Equiv.Perm.sign τ) * ∏ j : Fin (n - 1), 1 / (1 - ζ ^ ((j : ℤ) - (τ j : ℤ))) =
      ∑ τ ∈ derangementsFinset (n - 1),
        w (Equiv.Perm.sign τ) *
          ∏ j : Fin (n - 1),
            1 / (1 - (Complex.exp (2 * Real.pi * Complex.I / n)) ^ ((j : ℤ) - (τ j : ℤ))) := by
  classical
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ₀ : IsPrimitiveRoot ζ₀ n := Complex.isPrimitiveRoot_exp n hn0
  obtain ⟨r, _, hrcop, hrpow⟩ := hζ₀.isPrimitiveRoot_iff.mp hζ
  have hmod_pos : ∀ j : Fin (n - 1), 0 < (r * (j.1 + 1)) % n := fun j ↦
    Nat.pos_of_ne_zero fun h0 ↦ Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)
      (hrcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h0))
  let g : Fin (n - 1) → Fin (n - 1) := fun j ↦
    ⟨(r * (j.1 + 1)) % n - 1, by
      have hlt := Nat.mod_lt (r * (j.1 + 1)) (Nat.pos_of_ne_zero hn0)
      have hpos := hmod_pos j
      omega⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hsub : (r * (a.1 + 1)) % n - 1 = (r * (b.1 + 1)) % n - 1 := congrArg Fin.val hab
    have ha_pos := hmod_pos a
    have hb_pos := hmod_pos b
    have hzmod : ((r : ZMod n) * ((a.1 + 1 : ℕ) : ZMod n)) =
        (r : ZMod n) * ((b.1 + 1 : ℕ) : ZMod n) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact show (r * (a.1 + 1)) % n = (r * (b.1 + 1)) % n by omega
    have ha' : (a.1 + 1) % n = (b.1 + 1) % n :=
      (ZMod.natCast_eq_natCast_iff' (a.1 + 1) (b.1 + 1) n).mp
        (((ZMod.isUnit_iff_coprime r n).mpr hrcop).mul_left_cancel hzmod)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ha'
    exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin (n - 1)) :=
    Equiv.ofBijective g ((Finite.injective_iff_bijective).mp hg_inj)
  have hπ_val : ∀ j : Fin (n - 1),
      ((π j : ℕ) + 1 : ℤ) ≡ (r : ℤ) * ((j : ℕ) + 1 : ℤ) [ZMOD n] := fun j ↦ by
    have hpos := hmod_pos j
    have hcast : ((π j : ℕ) + 1 : ℤ) = (((r * (j.1 + 1)) % n : ℕ) : ℤ) :=
      mod_cast (show (r * (j.1 + 1)) % n - 1 + 1 = (r * (j.1 + 1)) % n by omega)
    rw [hcast, Int.ModEq, Int.natCast_emod, Int.emod_emod]
    push_cast
    rfl
  exact sum_derangements_conj_eq hn0 hζ₀.pow_eq_one r hrpow π (fun j k ↦ by
    have hsub := (hπ_val j).sub (hπ_val k)
    have hL : ((π j : ℕ) + 1 : ℤ) - ((π k : ℕ) + 1 : ℤ) = (π j : ℤ) - (π k : ℤ) := by ring
    have hR : (r : ℤ) * ((j : ℕ) + 1 : ℤ) - (r : ℤ) * ((k : ℕ) + 1 : ℤ) =
        (r : ℤ) * ((j : ℤ) - (k : ℤ)) := by ring
    rwa [hL, hR] at hsub) w

end Papers.arxiv_2206_02592
