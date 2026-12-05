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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2208_12583.ProlateSingularVectors

/-!
# Spectral Conditioning of Fourier Submatrices via Periodic Prolate Matrices

Formalization of Section 3.2 (`fouriersub.tex` lines 302–310) of Simon Dirckx, Daan Huybrechs,
and Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), inside `namespace Papers.arxiv_2208_12583`.

We prove square nonsingularity (`IsUnit`) of `fourierWindow N p p`, `centeredFourierWindow N p p`,
and `shiftedFourierWindow N p p j0 k0`, positive definiteness (`PosDef`) and positivity of all
eigenvalues of `periodicProlateMatrix N p p` for `p ≤ N` and `N ≠ 0`, exact spectral-norm and
inverse-norm formulas in terms of singular values and extreme eigenvalues of `S(p, q)`, the
squared-condition identity `κ₂(S(p, p)) = κ₂(A)^2` together with unitary shift and full-DFT
specializations (`κ₂(F_N) = 1`), the tridiagonal extreme-eigenvector characterization of `κ₂(A)`,
the rectangular singular-value ratio `σ₀ / σ_{min p q - 1}`, and a concrete `(N, p, q) = (3, 2, 2)`
conditioning witness.

## Main declarations

- **Square invertibility and positive definiteness**:
  `isUnit_fourierWindow`, `isUnit_centeredFourierWindow`,
  `isUnit_shiftedFourierWindow`, `posDef_periodicProlateMatrix`,
  `eigenvalues₀_periodicProlateMatrix_square_pos`.
- **Spectral norm and inverse norm**:
  `l2_opNorm_fourierWindow_eq_singularValues_zero`,
  `l2_opNorm_fourierWindow_eq_sqrt_eigenvalues₀`,
  `l2_opNorm_fourierWindow_eq_sqrt_maxEigenvalue`,
  `l2_opNorm_fourierWindow_inv_eq_inv_sqrt_minEigenvalue`.
- **Condition number identities (Section 3.2)**:
  `l2CondNumber_fourierWindow_eq_div_singularValues`,
  `l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues₀`,
  `l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues`,
  `l2CondNumber_periodicProlateMatrix_eq_sq`,
  `l2CondNumber_periodicProlateMatrix_eq_div_eigenvalues`,
  `l2CondNumber_centeredFourierWindow_eq`,
  `l2CondNumber_shiftedFourierWindow_eq`,
  `l2CondNumber_discreteFourierMatrix`, `l2CondNumber_fourierWindow_full`,
  `one_le_l2CondNumber_fourierWindow`.
- **Tridiagonal extreme-eigenvector characterization and rectangular singular-value ratio**:
  `exists_prolateTridiag_eigenvectors_l2CondNumber`,
  `singularValues_div_min_eq_sqrt_periodicProlateMatrix`.
- **Concrete `(3, 2, 2)` witness**:
  `prolateConditioning_three_two_two_witness`.

## Source correspondence

- `fouriersub.tex`, Section 3.2 (`fouriersub.tex:302–310`):
  - Nonsingularity and positive definiteness of square prolate windows:
    `isUnit_fourierWindow`, `isUnit_centeredFourierWindow`,
    `isUnit_shiftedFourierWindow`, `posDef_periodicProlateMatrix`,
    `eigenvalues₀_periodicProlateMatrix_square_pos`.
  - Smallest and largest singular values and spectral condition number of `A`
    (`fouriersub.tex:304`):
    `l2_opNorm_fourierWindow_eq_singularValues_zero`,
    `l2_opNorm_fourierWindow_eq_sqrt_eigenvalues₀`,
    `l2_opNorm_fourierWindow_eq_sqrt_maxEigenvalue`,
    `l2_opNorm_fourierWindow_inv_eq_inv_sqrt_minEigenvalue`,
    `l2CondNumber_fourierWindow_eq_div_singularValues`,
    `l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues₀`,
    `l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues`,
    `l2CondNumber_periodicProlateMatrix_eq_sq`,
    `l2CondNumber_periodicProlateMatrix_eq_div_eigenvalues`,
    `l2CondNumber_centeredFourierWindow_eq`,
    `l2CondNumber_shiftedFourierWindow_eq`,
    `l2CondNumber_discreteFourierMatrix`, `l2CondNumber_fourierWindow_full`,
    `one_le_l2CondNumber_fourierWindow`,
    `singularValues_div_min_eq_sqrt_periodicProlateMatrix`.
  - Computing the smallest and largest eigenvalues and eigenvectors via `J(p, q)`
    (`fouriersub.tex:304`): `exists_prolateTridiag_eigenvectors_l2CondNumber`.
  - Concrete non-vacuity and ill-conditioning witness `(3, 2, 2)`:
    `prolateConditioning_three_two_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### 1. Square Invertibility and Positive Definiteness -/

section SquareInvertibilityAndPosDef

private lemma isUnit_of_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : IsUnit U :=
  isUnit_iff_exists_inv.mpr ⟨star U, Unitary.mul_star_self_of_mem hU⟩

private lemma isUnit_smul_of_ne_zero {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M) : IsUnit (c • M) := by
  have h1 : IsUnit (c • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, Matrix.one_mul,
        one_smul]⟩
  simpa only [Matrix.smul_mul, Matrix.one_mul] using h1.mul hM

/-- For `N ≠ 0` and `p ≤ N`, the square leading Fourier submatrix `fourierWindow N p p` is
invertible (`IsUnit`). -/
theorem isUnit_fourierWindow {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    IsUnit (fourierWindow N p p) :=
  (fourierWindow N p p).isUnit_iff_isUnit_det.mpr (det_fourierWindow_square_ne_zero hp).isUnit

/-- For `N ≠ 0` and `p ≤ N`, the square centered Fourier submatrix `centeredFourierWindow N p p`
is invertible (`IsUnit`). -/
theorem isUnit_centeredFourierWindow {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    IsUnit (centeredFourierWindow N p p) := by
  rw [centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift]
  refine isUnit_smul_of_ne_zero (Complex.exp_ne_zero _) ?_
  exact ((isUnit_of_mem_unitaryGroup (fourierDiagShift_mem_unitaryGroup N p _)).mul
    (isUnit_fourierWindow hp)).mul
    (isUnit_of_mem_unitaryGroup (fourierDiagShift_mem_unitaryGroup N p _))

/-- For `N ≠ 0` and `p ≤ N`, every square shifted Fourier submatrix
`shiftedFourierWindow N p p j0 k0` is invertible (`IsUnit`). -/
theorem isUnit_shiftedFourierWindow {N p : ℕ} (j0 k0 : ℕ) [NeZero N] (hp : p ≤ N) :
    IsUnit (shiftedFourierWindow N p p j0 k0) := by
  rw [shiftedFourierWindow_eq N p p j0 k0]
  refine isUnit_smul_of_ne_zero (zpow_ne_zero _ (fourierTwiddle_ne_zero N)) ?_
  have hU1 : IsUnit (fourierDiagShift N p 1 ^ k0) :=
    (isUnit_of_mem_unitaryGroup (fourierDiagShift_mem_unitaryGroup N p 1)).pow k0
  have hU2 : IsUnit (fourierDiagShift N p 1 ^ j0) :=
    (isUnit_of_mem_unitaryGroup (fourierDiagShift_mem_unitaryGroup N p 1)).pow j0
  exact (hU1.mul (isUnit_fourierWindow hp)).mul hU2

/-- For `N ≠ 0` and `p ≤ N`, every sorted eigenvalue of the square periodic prolate matrix
`periodicProlateMatrix N p p` is strictly positive. -/
theorem eigenvalues₀_periodicProlateMatrix_square_pos {N p : ℕ} [NeZero N] (hp : p ≤ N)
    (k : Fin (Fintype.card (Fin p))) :
    0 < (isHermitian_periodicProlateMatrix N p p).eigenvalues₀ k := by
  rw [eigenvalues₀_periodicProlateMatrix_pos_iff hp hp k, min_self]
  exact k.2.trans_eq (Fintype.card_fin p)

/-- For `N ≠ 0` and `p ≤ N`, the square periodic prolate matrix `periodicProlateMatrix N p p` is
positive definite (`PosDef`). -/
theorem posDef_periodicProlateMatrix {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    (periodicProlateMatrix N p p).PosDef := by
  by_cases hp0 : p = 0
  · subst hp0
    exact (isHermitian_periodicProlateMatrix N 0 0).posDef_iff_eigenvalues_pos.mpr
      fun i ↦ i.elim0
  · have : NeZero p := ⟨hp0⟩
    rw [(isHermitian_periodicProlateMatrix N p p).posDef_iff_minEigenvalue_pos,
      IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact eigenvalues₀_periodicProlateMatrix_square_pos hp _

end SquareInvertibilityAndPosDef

/-! ### 2. Spectral Norm and Inverse Spectral Norm -/

section SpectralNorms

/-- Unconditional singular-value characterization of the Euclidean spectral norm of
`fourierWindow N p q`:
`‖fourierWindow N p q‖ = (toEuclideanLin (fourierWindow N p q)).singularValues 0`. -/
theorem l2_opNorm_fourierWindow_eq_singularValues_zero (N p q : ℕ) :
    ‖fourierWindow N p q‖ = (toEuclideanLin (fourierWindow N p q)).singularValues 0 :=
  l2_opNorm_eq_singularValues_zero (fourierWindow N p q)

/-- For `N ≠ 0`, `q ≠ 0`, and `q ≤ N`, the Euclidean spectral norm of `fourierWindow N p q` equals
the square root of the largest eigenvalue
`(isHermitian_periodicProlateMatrix N p q).eigenvalues₀ 0`. -/
theorem l2_opNorm_fourierWindow_eq_sqrt_eigenvalues₀ {N q : ℕ} [NeZero N] [NeZero q] (p : ℕ)
    (hq : q ≤ N) :
    ‖fourierWindow N p q‖ =
      Real.sqrt ((isHermitian_periodicProlateMatrix N p q).eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
  rw [l2_opNorm_fourierWindow_eq_singularValues_zero]
  simpa using singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hq ⟨0, Fintype.card_pos⟩

/-- For `N ≠ 0`, `q ≠ 0`, and `q ≤ N`, the Euclidean spectral norm of `fourierWindow N p q` equals
`√((isHermitian_periodicProlateMatrix N p q).maxEigenvalue)`. -/
theorem l2_opNorm_fourierWindow_eq_sqrt_maxEigenvalue {N q : ℕ} [NeZero N] [NeZero q] (p : ℕ)
    (hq : q ≤ N) :
    ‖fourierWindow N p q‖ =
      Real.sqrt (isHermitian_periodicProlateMatrix N p q).maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_def]
  exact l2_opNorm_fourierWindow_eq_sqrt_eigenvalues₀ p hq

/-- For `N ≠ 0`, `p ≠ 0`, and `p ≤ N`, the Euclidean spectral norm of `(fourierWindow N p p)⁻¹`
equals `(√((isHermitian_periodicProlateMatrix N p p).minEigenvalue))⁻¹`. -/
theorem l2_opNorm_fourierWindow_inv_eq_inv_sqrt_minEigenvalue {N p : ℕ} [NeZero N] [NeZero p]
    (hp : p ≤ N) :
    ‖(fourierWindow N p p)⁻¹‖ =
      (Real.sqrt (isHermitian_periodicProlateMatrix N p p).minEigenvalue)⁻¹ := by
  rw [l2_opNorm_inv_eq_inv_singularValues_pred (isUnit_fourierWindow hp),
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  congr 1
  simpa using singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hp
    ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

end SpectralNorms

/-! ### 3. Condition Number Identities (Section 3.2) -/

section ConditionNumberIdentities

/-- For `N ≠ 0`, `p ≠ 0`, and `p ≤ N`, the Euclidean condition number of `fourierWindow N p p`
equals the ratio `σ₀ / σ_{p - 1}` of its largest and smallest singular values. -/
theorem l2CondNumber_fourierWindow_eq_div_singularValues {N p : ℕ} [NeZero N] [NeZero p]
    (hp : p ≤ N) :
    (fourierWindow N p p).l2CondNumber =
      (toEuclideanLin (fourierWindow N p p)).singularValues 0 /
        (toEuclideanLin (fourierWindow N p p)).singularValues (p - 1) :=
  l2CondNumber_eq_div_singularValues (isUnit_fourierWindow hp)

/-- For `N ≠ 0`, `p ≠ 0`, and `p ≤ N`, `(fourierWindow N p p).l2CondNumber` equals
`√(λ₀(S(p, p)) / λ_{p - 1}(S(p, p)))`. -/
theorem l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues₀ {N p : ℕ} [NeZero N] [NeZero p]
    (hp : p ≤ N) :
    (fourierWindow N p p).l2CondNumber =
      Real.sqrt
        ((isHermitian_periodicProlateMatrix N p p).eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (isHermitian_periodicProlateMatrix N p p).eigenvalues₀
            ⟨p - 1,
              (Nat.sub_lt (NeZero.pos p) Nat.one_pos).trans_eq (Fintype.card_fin p).symm⟩) := by
  have hlt : p - 1 < Fintype.card (Fin p) :=
    (Nat.sub_lt (NeZero.pos p) Nat.one_pos).trans_eq (Fintype.card_fin p).symm
  have h0 := singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hp ⟨0, Fintype.card_pos⟩
  have h1 := singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hp ⟨p - 1, hlt⟩
  rw [l2CondNumber_fourierWindow_eq_div_singularValues hp]
  change (toEuclideanLin (fourierWindow N p p)).singularValues
        (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin p))).1 /
      (toEuclideanLin (fourierWindow N p p)).singularValues
        (⟨p - 1, hlt⟩ : Fin (Fintype.card (Fin p))).1 = _
  rw [h0, h1, ← Real.sqrt_div (eigenvalues₀_periodicProlateMatrix_nonneg p hp _)]

/-- For `N ≠ 0`, `p ≠ 0`, and `p ≤ N`, `(fourierWindow N p p).l2CondNumber` equals
`√(maxEigenvalue / minEigenvalue)` of `periodicProlateMatrix N p p`. -/
theorem l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues {N p : ℕ} [NeZero N] [NeZero p]
    (hp : p ≤ N) :
    (fourierWindow N p p).l2CondNumber =
      Real.sqrt
        ((isHermitian_periodicProlateMatrix N p p).maxEigenvalue /
          (isHermitian_periodicProlateMatrix N p p).minEigenvalue) := by
  rw [l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues₀ hp, IsHermitian.maxEigenvalue_def,
    IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
  congr 3
  exact Fin.ext (by simp)

/-- For `N ≠ 0`, `p ≠ 0`, and `p ≤ N`, the Euclidean condition number of
`periodicProlateMatrix N p p` equals `maxEigenvalue / minEigenvalue`. -/
theorem l2CondNumber_periodicProlateMatrix_eq_div_eigenvalues {N p : ℕ} [NeZero N] [NeZero p]
    (hp : p ≤ N) :
    (periodicProlateMatrix N p p).l2CondNumber =
      (isHermitian_periodicProlateMatrix N p p).maxEigenvalue /
        (isHermitian_periodicProlateMatrix N p p).minEigenvalue := by
  rw [l2CondNumber_def]
  exact (posDef_periodicProlateMatrix hp).l2_opNorm_mul_l2_opNorm_inv

/-- For `N ≠ 0` and `p ≤ N`, the Euclidean condition number of `periodicProlateMatrix N p p` equals
the square of `(fourierWindow N p p).l2CondNumber`. -/
theorem l2CondNumber_periodicProlateMatrix_eq_sq {N p : ℕ} [NeZero N] (hp : p ≤ N) :
    (periodicProlateMatrix N p p).l2CondNumber = (fourierWindow N p p).l2CondNumber ^ 2 := by
  by_cases hp0 : p = 0
  · subst hp0
    have hnorm0 {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin 0) (Fin 0) 𝕜) : ‖M‖ = 0 := by
      rw [l2_opNorm_eq_singularValues_zero,
        (toEuclideanLin M).singularValues_eq_zero_iff_le_finrank_range,
        ← M.rank_eq_finrank_range_toEuclideanLin]
      exact M.rank_le_card_width.trans_eq (Fintype.card_fin 0)
    have hS0 : ‖periodicProlateMatrix N 0 0‖ = 0 := hnorm0 _
    have hA0 : ‖fourierWindow N 0 0‖ = 0 := hnorm0 _
    rw [l2CondNumber_def, l2CondNumber_def, hS0, hA0, zero_mul, zero_mul,
      zero_pow two_ne_zero]
  · have : NeZero p := ⟨hp0⟩
    rw [l2CondNumber_periodicProlateMatrix_eq_div_eigenvalues hp,
      l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues hp]
    have hpd := posDef_periodicProlateMatrix hp
    have hmin_pos : 0 < (isHermitian_periodicProlateMatrix N p p).minEigenvalue :=
      hpd.minEigenvalue_pos
    have hmax_nn : 0 ≤ (isHermitian_periodicProlateMatrix N p p).maxEigenvalue :=
      hmin_pos.le.trans (isHermitian_periodicProlateMatrix N p p).minEigenvalue_le_maxEigenvalue
    rw [Real.sq_sqrt (div_nonneg hmax_nn hmin_pos.le)]

/-- Unconditionally for all `N, p : ℕ`, `centeredFourierWindow N p p` has the exact same Euclidean
condition number as `fourierWindow N p p`. -/
theorem l2CondNumber_centeredFourierWindow_eq (N p : ℕ) :
    (centeredFourierWindow N p p).l2CondNumber = (fourierWindow N p p).l2CondNumber := by
  rw [centeredFourierWindow_eq_shift_mul_fourierWindow_mul_shift,
    l2CondNumber_smul_of_ne_zero _ (Complex.exp_ne_zero _),
    l2CondNumber_unitary_mul_mul _ (fourierDiagShift_mem_unitaryGroup N p _)
      (fourierDiagShift_mem_unitaryGroup N p _)]

/-- For `N ≠ 0`, every square shifted Fourier submatrix `shiftedFourierWindow N p p j0 k0` has the
exact same Euclidean condition number as `fourierWindow N p p`. -/
theorem l2CondNumber_shiftedFourierWindow_eq (N p j0 k0 : ℕ) [NeZero N] :
    (shiftedFourierWindow N p p j0 k0).l2CondNumber = (fourierWindow N p p).l2CondNumber := by
  rw [shiftedFourierWindow_eq N p p j0 k0,
    l2CondNumber_smul_of_ne_zero _ (zpow_ne_zero _ (fourierTwiddle_ne_zero N)),
    ← zpow_natCast (fourierDiagShift N p 1), ← zpow_natCast (fourierDiagShift N p 1),
    fourierDiagShift_zpow, fourierDiagShift_zpow,
    l2CondNumber_unitary_mul_mul _ (fourierDiagShift_mem_unitaryGroup N p _)
      (fourierDiagShift_mem_unitaryGroup N p _)]

/-- For `N ≠ 0`, the unnormalized DFT matrix `discreteFourierMatrix N` is perfectly conditioned
in the Euclidean norm: `(discreteFourierMatrix N).l2CondNumber = 1`. -/
theorem l2CondNumber_discreteFourierMatrix (N : ℕ) [NeZero N] :
    (discreteFourierMatrix N).l2CondNumber = 1 := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  rw [discreteFourierMatrix_eq_smul_dftMatrix, l2CondNumber_smul_of_ne_zero _ hsqrt,
    l2CondNumber_eq_one_of_mem_unitaryGroup (dftMatrix_mem_unitaryGroup N)]

/-- For `N ≠ 0`, the full `N × N` Fourier window `fourierWindow N N N` has Euclidean condition
number `1`. -/
theorem l2CondNumber_fourierWindow_full (N : ℕ) [NeZero N] :
    (fourierWindow N N N).l2CondNumber = 1 := by
  have hfull : fourierWindow N N N = discreteFourierMatrix N := by
    ext j k
    simp [fourierWindow_apply, discreteFourierMatrix_apply]
  rw [hfull, l2CondNumber_discreteFourierMatrix N]

/-- For `N ≠ 0`, `p ≠ 0`, and `p ≤ N`, `1 ≤ (fourierWindow N p p).l2CondNumber`. -/
theorem one_le_l2CondNumber_fourierWindow {N p : ℕ} [NeZero N] [NeZero p] (hp : p ≤ N) :
    1 ≤ (fourierWindow N p p).l2CondNumber :=
  one_le_l2CondNumber (isUnit_fourierWindow hp)

end ConditionNumberIdentities

/-! ### 4. Tridiagonal Extreme-Eigenvector Characterization and Rectangular Ratio -/

section ExtremeEigenvectorsAndRectangular

/-- **Tridiagonal extreme-eigenvector characterization of `κ₂(A)` (Section 3.2)**: for `N ≠ 0`,
`p ≠ 0`, and `p ≤ N`, there exist unit real eigenvectors `vtilde_max` and `vtilde_min` of
`prolateTridiag N p p` (with eigenvalues `μ_max, μ_min`) that are simultaneously eigenvectors of
`periodicProlateMatrix N p p` with eigenvalues `λ_max = maxEigenvalue` and `λ_min = minEigenvalue`,
such that `A *ᵥ prolateRightSingularVec N p p vtilde_max` attains `‖A‖`,
`A *ᵥ prolateRightSingularVec N p p vtilde_min` attains `‖A⁻¹‖⁻¹`, and
`A.l2CondNumber = √(λ_max / λ_min) = ‖A v_max‖ / ‖A v_min‖`. -/
theorem exists_prolateTridiag_eigenvectors_l2CondNumber {N p : ℕ} [NeZero N] [NeZero p]
    (hp : p ≤ N) :
    let A := fourierWindow N p p
    let S := periodicProlateMatrix N p p
    let J := prolateTridiag N p p
    let hS := isHermitian_periodicProlateMatrix N p p
    let l_max := hS.maxEigenvalue
    let l_min := hS.minEigenvalue
    ∃ (vtilde_max vtilde_min : Fin p → ℝ) (μ_max μ_min : ℝ),
      ‖(WithLp.toLp 2 vtilde_max : EuclideanSpace ℝ (Fin p))‖ = 1 ∧
      ‖(WithLp.toLp 2 vtilde_min : EuclideanSpace ℝ (Fin p))‖ = 1 ∧
      J *ᵥ vtilde_max = μ_max • vtilde_max ∧
      J *ᵥ vtilde_min = μ_min • vtilde_min ∧
      S *ᵥ vtilde_max = l_max • vtilde_max ∧
      S *ᵥ vtilde_min = l_min • vtilde_min ∧
      ‖toEuclideanLin A (WithLp.toLp 2 (prolateRightSingularVec N p p vtilde_max))‖ = ‖A‖ ∧
      ‖toEuclideanLin A (WithLp.toLp 2 (prolateRightSingularVec N p p vtilde_min))‖ = ‖A⁻¹‖⁻¹ ∧
      A.l2CondNumber = Real.sqrt (l_max / l_min) ∧
      A.l2CondNumber =
        ‖toEuclideanLin A (WithLp.toLp 2 (prolateRightSingularVec N p p vtilde_max))‖ /
          ‖toEuclideanLin A (WithLp.toLp 2 (prolateRightSingularVec N p p vtilde_min))‖ := by
  dsimp only
  obtain ⟨vtilde, μ, _, hv_ortho, _, hvJ, hvS, heig₀, _, _, _, _⟩ :=
    exists_ordered_prolateSingularVec_eigenbasis hp hp (N := N)
  let k_max : Fin p := ⟨0, NeZero.pos p⟩
  let k_min : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
  let hS := isHermitian_periodicProlateMatrix N p p
  let l_max := hS.maxEigenvalue
  let l_min := hS.minEigenvalue
  have hlmax_eq :
      (toEuclideanLin (fourierWindow N p p)).singularValues k_max ^ 2 = l_max := by
    have h0 := (heig₀ k_max).symm
    have hidx : Fin.cast (Fintype.card_fin p).symm k_max = ⟨0, Fintype.card_pos⟩ :=
      Fin.ext rfl
    rwa [hidx, ← IsHermitian.maxEigenvalue_def] at h0
  have hlmin_eq :
      (toEuclideanLin (fourierWindow N p p)).singularValues k_min ^ 2 = l_min := by
    have hlast := (heig₀ k_min).symm
    have hidx :
        Fin.cast (Fintype.card_fin p).symm k_min =
          ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      Fin.ext (by simp [k_min])
    rwa [hidx, ← IsHermitian.minEigenvalue_eq_eigenvalues₀_last] at hlast
  have hvS_max : periodicProlateMatrix N p p *ᵥ vtilde k_max = l_max • vtilde k_max :=
    hlmax_eq ▸ hvS k_max
  have hvS_min : periodicProlateMatrix N p p *ᵥ vtilde k_min = l_min • vtilde k_min :=
    hlmin_eq ▸ hvS k_min
  have hlmin_pos : 0 < l_min := (posDef_periodicProlateMatrix hp).minEigenvalue_pos
  have hlmax_nn : 0 ≤ l_max := hlmin_pos.le.trans hS.minEigenvalue_le_maxEigenvalue
  have hAv_max :
      ‖toEuclideanLin (fourierWindow N p p)
          (WithLp.toLp 2 (prolateRightSingularVec N p p (vtilde k_max)))‖ =
        ‖fourierWindow N p p‖ := by
    rw [norm_fourierWindow_mulVec_prolateRightSingularVec p hp hlmax_nn hvS_max, hv_ortho.1 k_max,
      mul_one, l2_opNorm_fourierWindow_eq_sqrt_maxEigenvalue p hp]
  have hAv_min :
      ‖toEuclideanLin (fourierWindow N p p)
          (WithLp.toLp 2 (prolateRightSingularVec N p p (vtilde k_min)))‖ =
        ‖(fourierWindow N p p)⁻¹‖⁻¹ := by
    rw [norm_fourierWindow_mulVec_prolateRightSingularVec p hp hlmin_pos.le hvS_min,
      hv_ortho.1 k_min, mul_one, l2_opNorm_fourierWindow_inv_eq_inv_sqrt_minEigenvalue hp,
      inv_inv]
  have hcond_sqrt : (fourierWindow N p p).l2CondNumber = Real.sqrt (l_max / l_min) :=
    l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues hp
  have hcond_ratio :
      (fourierWindow N p p).l2CondNumber =
        ‖toEuclideanLin (fourierWindow N p p)
            (WithLp.toLp 2 (prolateRightSingularVec N p p (vtilde k_max)))‖ /
          ‖toEuclideanLin (fourierWindow N p p)
            (WithLp.toLp 2 (prolateRightSingularVec N p p (vtilde k_min)))‖ := by
    rw [hAv_max, hAv_min, div_inv_eq_mul, l2CondNumber_def]
  exact ⟨vtilde k_max, vtilde k_min, μ k_max, μ k_min, hv_ortho.1 k_max, hv_ortho.1 k_min,
    hvJ k_max, hvJ k_min, hvS_max, hvS_min, hAv_max, hAv_min, hcond_sqrt, hcond_ratio⟩

/-- For rectangular Fourier windows with `N ≠ 0`, `p ≠ 0`, `q ≠ 0`, `p ≤ N`, and `q ≤ N`, the
ratio `σ₀ / σ_{min p q - 1}` of the largest to smallest positive singular value of
`fourierWindow N p q` equals `√(λ₀(S(p, q)) / λ_{min p q - 1}(S(p, q)))`. -/
theorem singularValues_div_min_eq_sqrt_periodicProlateMatrix {N p q : ℕ} [NeZero N] [NeZero p]
    [NeZero q] (hp : p ≤ N) (hq : q ≤ N) :
    (toEuclideanLin (fourierWindow N p q)).singularValues 0 /
        (toEuclideanLin (fourierWindow N p q)).singularValues (min p q - 1) =
      Real.sqrt
        ((isHermitian_periodicProlateMatrix N p q).eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
          (isHermitian_periodicProlateMatrix N p q).eigenvalues₀
            ⟨min p q - 1,
              ((Nat.sub_lt (lt_min (NeZero.pos p) (NeZero.pos q)) Nat.one_pos).trans_le
                (min_le_right p q)).trans_eq (Fintype.card_fin q).symm⟩) := by
  have hmin_lt : min p q - 1 < Fintype.card (Fin q) :=
    ((Nat.sub_lt (lt_min (NeZero.pos p) (NeZero.pos q)) Nat.one_pos).trans_le
      (min_le_right p q)).trans_eq (Fintype.card_fin q).symm
  have h0_pos :
      0 < (isHermitian_periodicProlateMatrix N p q).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (eigenvalues₀_periodicProlateMatrix_pos_iff hp hq ⟨0, Fintype.card_pos⟩).mpr
      (lt_min (NeZero.pos p) (NeZero.pos q))
  have h0 := singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hq ⟨0, Fintype.card_pos⟩
  have hlast := singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hq ⟨min p q - 1, hmin_lt⟩
  change (toEuclideanLin (fourierWindow N p q)).singularValues
        (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin q))).1 /
      (toEuclideanLin (fourierWindow N p q)).singularValues
        (⟨min p q - 1, hmin_lt⟩ : Fin (Fintype.card (Fin q))).1 = _
  rw [h0, hlast, ← Real.sqrt_div h0_pos.le]

end ExtremeEigenvectorsAndRectangular

/-! ### 5. Concrete `(3, 2, 2)` Witness -/

section Witness

/-- Concrete `(N, p, q) = (3, 2, 2)` conditioning witness verifying square invertibility of
`fourierWindow 3 2 2`, positive definiteness of `periodicProlateMatrix 3 2 2`, extreme eigenvalues
`maxEigenvalue = 3` and `minEigenvalue = 1`, condition numbers `κ₂(A) = √3 > 1`, `κ₂(S) = 3`,
shifted invariance `κ₂(shiftedFourierWindow 3 2 2 1 2) = √3`, and the extreme `J(2, 2)`/`S(2, 2)`
eigenpairs `![1, 1]` (`μ = -1`, `λ = 3`) and `![1, -1]` (`μ = 1 / 2`, `λ = 1`). -/
theorem prolateConditioning_three_two_two_witness :
    let A := fourierWindow 3 2 2
    let S := periodicProlateMatrix 3 2 2
    let J := prolateTridiag 3 2 2
    let hS := isHermitian_periodicProlateMatrix 3 2 2
    IsUnit A ∧
      S.PosDef ∧
      hS.maxEigenvalue = 3 ∧
      hS.minEigenvalue = 1 ∧
      A.l2CondNumber = Real.sqrt 3 ∧
      1 < A.l2CondNumber ∧
      S.l2CondNumber = 3 ∧
      (shiftedFourierWindow 3 2 2 1 2).l2CondNumber = Real.sqrt 3 ∧
      J *ᵥ ![1, 1] = (-1 : ℝ) • ![1, 1] ∧
      S *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧
      J *ᵥ ![1, -1] = (1 / 2 : ℝ) • ![1, -1] ∧
      S *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] := by
  dsimp only
  rcases prolateTridiag_three_two_two_witness with ⟨_, _, hJ1, hJ2, _⟩
  rcases periodicProlateMatrix_three_two_two_witness with
    ⟨_, _, _, _, _, _, _, hS1, hS2, heig0, heig1, _⟩
  have hmax : (isHermitian_periodicProlateMatrix 3 2 2).maxEigenvalue = 3 := by
    rw [IsHermitian.maxEigenvalue_def]
    exact (congrArg _ (Fin.ext rfl)).trans heig0
  have hmin : (isHermitian_periodicProlateMatrix 3 2 2).minEigenvalue = 1 := by
    rw [IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    exact (congrArg _ (Fin.ext (by simp))).trans heig1
  have hcondA : (fourierWindow 3 2 2).l2CondNumber = Real.sqrt 3 := by
    rw [l2CondNumber_fourierWindow_eq_sqrt_div_eigenvalues (by decide), hmax, hmin, div_one]
  have hlt : 1 < (fourierWindow 3 2 2).l2CondNumber := by
    rw [hcondA, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hcondS : (periodicProlateMatrix 3 2 2).l2CondNumber = 3 := by
    rw [l2CondNumber_periodicProlateMatrix_eq_div_eigenvalues (by decide), hmax, hmin, div_one]
  have hcondB : (shiftedFourierWindow 3 2 2 1 2).l2CondNumber = Real.sqrt 3 := by
    rw [l2CondNumber_shiftedFourierWindow_eq, hcondA]
  exact ⟨isUnit_fourierWindow (by decide), posDef_periodicProlateMatrix (by decide), hmax, hmin,
    hcondA, hlt, hcondS, hcondB, hJ1, hS1, hJ2, hS2⟩

end Witness

end Papers.arxiv_2208_12583
