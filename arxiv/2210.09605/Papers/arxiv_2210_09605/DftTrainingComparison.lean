module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea L. Miller, Peter J. Smith, Pawel A.
   Dmochowski, "Optimal Phase Design for RIS Channel Estimation", arXiv:2210.09605 (v1),
   https://arxiv.org/abs/2210.09605. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import Papers.arxiv_2210_09605.OptimalPhaseDesign

/-!
# Augmented DFT Training Phase Design and Comparison with MDFT

This module formalizes the augmented DFT training phase comparison in Section V of Chelsea L.
Miller, Peter J. Smith, and Pawel A. Dmochowski, *Optimal Phase Design for RIS Channel Estimation*
(`arXiv:2210.09605v1`), building on `OptimalPhaseDesign` and reusing the canonical unnormalized
DFT matrix `Matrix.dftHadamardMatrix` from
`PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance`. All declarations and proofs hold under
standard Lean axioms.

## Main declarations

* `augDftMatrix`, `isUnitModulusMatrix_dftHadamardMatrix`, `isUnitModulusMatrix_augDftMatrix`,
  `phaseCorrMatrix_dftHadamardMatrix`, `phaseSumVec_dftHadamardMatrix`,
  `phaseCorrMatrix_augDftMatrix`, and `phaseSumVec_augDftMatrix`: the augmented $(N + 1)$-column
  DFT training matrix $\boldsymbol{\Phi}^{\mathrm{DFT}}(\mathbf{w}) = [\mathbf{W} \ \mathbf{w}]$
  built from `Matrix.dftHadamardMatrix N`, and exact correlation formulas
  $\boldsymbol{\Omega}^{\mathrm{DFT}} = N \mathbf{I}_N + \mathbf{w}^* \mathbf{w}^{\mathrm{T}}$
  and $\boldsymbol{\omega}^{\mathrm{DFT}} = N \mathbf{1}^{N \times 1}_{11} + \mathbf{w}^*$.
* `dftCorrInv`, `phaseCorrMatrix_augDftMatrix_mul_dftCorrInv`, `inv_phaseCorrMatrix_augDftMatrix`,
  `trace_dftCorrInv`, `quadFormVec_dftCorrInv_augDftMatrix`,
  `schurScalar_dftCorrInv_augDftMatrix`, `quadFormVec_sq_dftCorrInv_augDftMatrix`,
  `isUnit_estObsGram_augDftMatrix`, `not_isUnit_estObsGram_augDftMatrix_of_eq_one`, and
  `isUnit_estObsGram_augDftMatrix_iff`: exact Sherman-Morrison inverse of
  $\boldsymbol{\Omega}^{\mathrm{DFT}}$, trace and Schur scalar derivations, and exact
  invertibility equivalence ($w_1 \ne 1$) for the augmented DFT Stage 1 LoS Gram matrix.
* `traceX11Dft`, `traceX22Dft`, `re_trace_noiseInvX11_augDftMatrix`,
  `re_trace_noiseInvX22_augDftMatrix`, `traceX11Dft_ge_at_neg_one`, `traceX22Dft_ge_at_neg_one`,
  `traceX11Dft_best_eq_mdft_add_gap`, `traceX22Dft_best_eq_mdft_add_gap`,
  `mdft_strictly_outperforms_best_dft_X11`, `mdft_strictly_outperforms_best_dft_X22`, and
  `benchmark_mdft_vs_dft_comparison`: matrix-level derivations of Eqs. (34)–(36), strict
  optimality of MDFT over all unit-modulus augmented DFT designs for $N \ge 2$, and concrete
  intended-domain comparison on `benchmarkCellGeometry 50`.

## Source correspondence

* Section V, Eqs. (34)–(36): `augDftMatrix`, `phaseCorrMatrix_augDftMatrix`,
  `phaseSumVec_augDftMatrix`, `dftCorrInv`, `isUnit_estObsGram_augDftMatrix`,
  `not_isUnit_estObsGram_augDftMatrix_of_eq_one`, `isUnit_estObsGram_augDftMatrix_iff`,
  `traceX11Dft`, `traceX22Dft`, `re_trace_noiseInvX11_augDftMatrix`,
  `re_trace_noiseInvX22_augDftMatrix`, `traceX11Dft_ge_at_neg_one`, `traceX22Dft_ge_at_neg_one`,
  `mdft_strictly_outperforms_best_dft_X11`, `mdft_strictly_outperforms_best_dft_X22`,
  `benchmark_mdft_vs_dft_comparison`.

## Formalization Notes

None in the sections formalized by this module.
-/

public section

namespace Papers.arxiv_2210_09605

open scoped BigOperators Matrix ComplexConjugate

private theorem star_exp_I_mul_ofReal' (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp

/-! ### Section V: Augmented DFT Training Phase Design and Sherman-Morrison Inverse -/

/-- Every entry of the $N \times N$ unnormalized DFT matrix `Matrix.dftHadamardMatrix N` has
unit modulus. -/
theorem isUnitModulusMatrix_dftHadamardMatrix (N : ℕ) :
    IsUnitModulusMatrix (Matrix.dftHadamardMatrix N) := by
  refine (isUnitModulusMatrix_iff _).mpr fun i k ↦ ?_
  by_cases hN : N = 0
  · subst hN; exact Fin.elim0 i
  · exact CStarRing.norm_of_mem_unitary
      ((Matrix.isHadamard_dftHadamardMatrix N (Nat.pos_of_ne_zero hN)).apply_mem i k)

/-- The $N \times (N + 1)$ augmented DFT training phase matrix
$\boldsymbol{\Phi}^{\mathrm{DFT}}(\mathbf{w}) = \begin{bmatrix} \mathbf{W} & \mathbf{w}
\end{bmatrix}$ whose first $N$ columns are `Matrix.dftHadamardMatrix N` and whose $(N + 1)$-th
column is $\mathbf{w} \in \mathbb{C}^N$. -/
noncomputable def augDftMatrix {N : ℕ} (w : Fin N → ℂ) : Matrix (Fin N) (Fin (N + 1)) ℂ :=
  Matrix.of fun i t ↦ if h : t.1 < N then Matrix.dftHadamardMatrix N i ⟨t.1, h⟩ else w i

/-- Entry evaluation of `augDftMatrix` on the first $N$ columns `Fin.castSucc t`. -/
@[simp] theorem augDftMatrix_castSucc {N : ℕ} (w : Fin N → ℂ) (i t : Fin N) :
    augDftMatrix w i (Fin.castSucc t) = Matrix.dftHadamardMatrix N i t := by
  simp [augDftMatrix, t.2]

/-- Entry evaluation of `augDftMatrix` on the final column `Fin.last N`. -/
@[simp] theorem augDftMatrix_last {N : ℕ} (w : Fin N → ℂ) (i : Fin N) :
    augDftMatrix w i (Fin.last N) = w i := by simp [augDftMatrix]

/-- Whenever $\mathbf{w}$ has unit-modulus entries, $\boldsymbol{\Phi}^{\mathrm{DFT}}(\mathbf{w})$
is a unit-modulus training phase matrix. -/
theorem isUnitModulusMatrix_augDftMatrix {N : ℕ} {w : Fin N → ℂ} (hw : IsUnitModulusVec w) :
    IsUnitModulusMatrix (augDftMatrix w) := by
  refine (isUnitModulusMatrix_iff _).mpr fun i t ↦ ?_
  dsimp [augDftMatrix]
  split_ifs with h
  · exact (isUnitModulusMatrix_iff _).mp (isUnitModulusMatrix_dftHadamardMatrix N) i ⟨t.1, h⟩
  · exact (isUnitModulusVec_iff _).mp hw i

/-- Phase correlation matrix of the $N \times N$ DFT matrix:
$(\mathbf{W}\mathbf{W}^\dagger)^* = N \mathbf{I}_N$, derived from
`Matrix.isHadamard_dftHadamardMatrix`. -/
@[simp] theorem phaseCorrMatrix_dftHadamardMatrix (N : ℕ) :
    phaseCorrMatrix (Matrix.dftHadamardMatrix N) = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  by_cases hN : N = 0
  · subst hN; ext i; exact Fin.elim0 i
  · have hsymm : (Matrix.dftHadamardMatrix N).transpose = Matrix.dftHadamardMatrix N := by
      ext i k; simp [Matrix.dftHadamardMatrix_apply, mul_comm]
    rw [phaseCorrMatrix_def, hsymm,
      (Matrix.isHadamard_dftHadamardMatrix N (Nat.pos_of_ne_zero hN)).conjTranspose_mul,
      Fintype.card_fin]

/-- Conjugate row-sum vector of the $N \times N$ DFT matrix:
$\boldsymbol{\omega}(\mathbf{W}) = N \mathbf{1}^{N \times 1}_{11}$. -/
theorem phaseSumVec_dftHadamardMatrix (N : ℕ) (i : Fin N) :
    phaseSumVec (Matrix.dftHadamardMatrix N) i = if i.1 = 0 then (N : ℂ) else 0 := by
  rw [phaseSumVec_apply]
  split_ifs with hi0
  · calc
      (∑ t : Fin N, star (Matrix.dftHadamardMatrix N i t)) = ∑ _t : Fin N, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Matrix.dftHadamardMatrix_apply, hi0]; simp
      _ = (N : ℂ) := by simp
  · let q : ℤ := -(i.1 : ℤ)
    have hq0 : q ≠ 0 := by dsimp [q]; omega
    have hqm : |q| < (N : ℤ) := by
      have hi : i.1 < N := i.2
      dsimp [q]; rw [abs_neg, abs_of_pos (by omega)]; omega
    have hrewrite :
        (∑ t : Fin N, star (Matrix.dftHadamardMatrix N i t)) =
          ∑ t : Fin N,
            Complex.exp (Complex.I * ↑(2 * Real.pi * (q : ℝ) * (t.1 : ℝ) / (N : ℝ))) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.dftHadamardMatrix_apply,
        show 2 * ↑Real.pi * Complex.I * (↑(i : ℕ) * ↑(t : ℕ)) / ↑N =
          Complex.I * ↑(2 * Real.pi * (i.1 : ℝ) * (t.1 : ℝ) / (N : ℝ)) by push_cast; ring,
        star_exp_I_mul_ofReal']
      congr 2; dsimp [q]; push_cast; ring
    rw [hrewrite]
    exact sum_root_of_unity_eq_zero hq0 hqm

/-- Phase correlation matrix of the augmented DFT design:
$\boldsymbol{\Omega}^{\mathrm{DFT}} = N \mathbf{I}_N + \mathbf{w}^* \mathbf{w}^{\mathrm{T}}$. -/
theorem phaseCorrMatrix_augDftMatrix {N : ℕ} (w : Fin N → ℂ) (i k : Fin N) :
    phaseCorrMatrix (augDftMatrix w) i k =
      ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i k + star (w i) * w k := by
  rw [phaseCorrMatrix_apply, Fin.sum_univ_castSucc]
  simp only [augDftMatrix_castSucc, augDftMatrix_last]
  have hdft : (∑ t : Fin N, star (Matrix.dftHadamardMatrix N i t) *
        Matrix.dftHadamardMatrix N k t) =
      phaseCorrMatrix (Matrix.dftHadamardMatrix N) i k := by
    rw [phaseCorrMatrix_apply]
  rw [hdft, phaseCorrMatrix_dftHadamardMatrix]

/-- Conjugate row-sum vector of the augmented DFT design:
$\boldsymbol{\omega}^{\mathrm{DFT}} = N \mathbf{1}^{N \times 1}_{11} + \mathbf{w}^*$. -/
theorem phaseSumVec_augDftMatrix {N : ℕ} (w : Fin N → ℂ) (i : Fin N) :
    phaseSumVec (augDftMatrix w) i = (if i.1 = 0 then (N : ℂ) else 0) + star (w i) := by
  rw [phaseSumVec_apply, Fin.sum_univ_castSucc]
  simp only [augDftMatrix_castSucc, augDftMatrix_last]
  have hdft : (∑ t : Fin N, star (Matrix.dftHadamardMatrix N i t)) =
      phaseSumVec (Matrix.dftHadamardMatrix N) i := by
    rw [phaseSumVec_apply]
  rw [hdft, phaseSumVec_dftHadamardMatrix]

/-- Sherman-Morrison inverse $(\boldsymbol{\Omega}^{\mathrm{DFT}})^{-1} =
N^{-1} \mathbf{I}_N - (2 N^2)^{-1} \mathbf{w}^* \mathbf{w}^{\mathrm{T}}$ of the augmented DFT
correlation matrix for any unit-modulus column $\mathbf{w} \in \mathbb{C}^N$. -/
noncomputable def dftCorrInv {N : ℕ} (w : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (N : ℂ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) -
    (2 * (N : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec (star w) w

/-- Definitional unfolding of `dftCorrInv`. -/
theorem dftCorrInv_def {N : ℕ} (w : Fin N → ℂ) :
    dftCorrInv w = (N : ℂ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (2 * (N : ℂ) ^ 2)⁻¹ • Matrix.vecMulVec (star w) w := by rfl

/-- Entry evaluation of `dftCorrInv`. -/
@[simp] theorem dftCorrInv_apply {N : ℕ} (w : Fin N → ℂ) (i k : Fin N) :
    dftCorrInv w i k =
      (N : ℂ)⁻¹ * (1 : Matrix (Fin N) (Fin N) ℂ) i k -
        (2 * (N : ℂ) ^ 2)⁻¹ * (star (w i) * w k) := by
  simp [dftCorrInv_def, Matrix.vecMulVec_apply]

/-- Hermitian symmetry of `dftCorrInv w`. -/
theorem conjTranspose_dftCorrInv {N : ℕ} (w : Fin N → ℂ) :
    (dftCorrInv w).conjTranspose = dftCorrInv w := by
  ext i k
  by_cases hik : i = k
  · subst hik
    simp [Matrix.conjTranspose_apply, dftCorrInv_apply, mul_comm]
  · simp [Matrix.conjTranspose_apply, dftCorrInv_apply, Matrix.one_apply_ne hik,
      Matrix.one_apply_ne (Ne.symm hik), mul_comm]

/-- Exact Sherman-Morrison inversion identity
$\boldsymbol{\Omega}^{\mathrm{DFT}} (\boldsymbol{\Omega}^{\mathrm{DFT}})^{-1} = \mathbf{I}_N$ for
any unit-modulus augmented column $\mathbf{w} \in \mathbb{C}^N$ with $N \ne 0$. -/
theorem phaseCorrMatrix_augDftMatrix_mul_dftCorrInv {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    phaseCorrMatrix (augDftMatrix w) * dftCorrInv w = 1 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hΩ : phaseCorrMatrix (augDftMatrix w) =
      (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + Matrix.vecMulVec (star w) w := by
    ext i k; rw [phaseCorrMatrix_augDftMatrix]; simp [Matrix.vecMulVec_apply]
  have hsq : Matrix.vecMulVec (star w) w * Matrix.vecMulVec (star w) w =
      (N : ℂ) • Matrix.vecMulVec (star w) w := by
    ext i k
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      (∑ j : Fin N, Matrix.vecMulVec (star w) w i j * Matrix.vecMulVec (star w) w j k) =
          ∑ _j : Fin N, star (w i) * w k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.vecMulVec_apply, Pi.star_apply]
        have hj : w j * star (w j) = 1 := mul_star_self_of_isUnitModulusVec hw j
        calc (star (w i) * w j) * (star (w j) * w k)
          _ = (w j * star (w j)) * (star (w i) * w k) := by ring
          _ = star (w i) * w k := by rw [hj, one_mul]
      _ = (N : ℂ) * (star (w i) * w k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hΩ, dftCorrInv_def, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hsq, smul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hNC, one_smul]
  ext i k
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hcancel : (N : ℂ) * (2 * (N : ℂ) ^ 2)⁻¹ = (2 * (N : ℂ))⁻¹ := by field_simp [hNC]
  have hcancel2 : (N : ℂ)⁻¹ - (2 * (N : ℂ))⁻¹ - (2 * (N : ℂ))⁻¹ = 0 := by
    field_simp [hNC]; ring
  calc
    (1 : Matrix (Fin N) (Fin N) ℂ) i k -
        (N : ℂ) * (2 * (N : ℂ) ^ 2)⁻¹ * Matrix.vecMulVec (star w) w i k +
        ((N : ℂ)⁻¹ * Matrix.vecMulVec (star w) w i k -
          (2 * (N : ℂ) ^ 2)⁻¹ * (N : ℂ) * Matrix.vecMulVec (star w) w i k) =
      (1 : Matrix (Fin N) (Fin N) ℂ) i k +
        ((N : ℂ)⁻¹ - (N : ℂ) * (2 * (N : ℂ) ^ 2)⁻¹ -
          (N : ℂ) * (2 * (N : ℂ) ^ 2)⁻¹) * Matrix.vecMulVec (star w) w i k := by ring
    _ = (1 : Matrix (Fin N) (Fin N) ℂ) i k := by rw [hcancel, hcancel2, zero_mul, add_zero]

/-- Left Sherman-Morrison inverse identity for `augDftMatrix`. -/
theorem dftCorrInv_mul_phaseCorrMatrix_augDftMatrix {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    dftCorrInv w * phaseCorrMatrix (augDftMatrix w) = 1 :=
  mul_eq_one_comm.mp (phaseCorrMatrix_augDftMatrix_mul_dftCorrInv hN hw)

/-- Explicit inverse equality `(phaseCorrMatrix (augDftMatrix w))⁻¹ = dftCorrInv w`. -/
theorem inv_phaseCorrMatrix_augDftMatrix {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    (phaseCorrMatrix (augDftMatrix w))⁻¹ = dftCorrInv w :=
  Matrix.inv_eq_right_inv (phaseCorrMatrix_augDftMatrix_mul_dftCorrInv hN hw)

/-- Trace of the Sherman-Morrison inverse: $\mathrm{tr}((\boldsymbol{\Omega}^{\mathrm{DFT}})^{-1})
= 1 - (2N)^{-1}$. -/
theorem trace_dftCorrInv {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ} (hw : IsUnitModulusVec w) :
    Matrix.trace (dftCorrInv w) = 1 - (2 * (N : ℂ))⁻¹ := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Matrix.trace]
  calc
    (∑ i : Fin N, Matrix.diag (dftCorrInv w) i) =
        ∑ _i : Fin N, ((N : ℂ)⁻¹ - (2 * (N : ℂ) ^ 2)⁻¹) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, dftCorrInv_apply, Matrix.one_apply_eq,
        star_mul_self_of_isUnitModulusVec hw i, mul_one, mul_one]
    _ = (N : ℂ) * ((N : ℂ)⁻¹ - (2 * (N : ℂ) ^ 2)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 1 - (2 * (N : ℂ))⁻¹ := by field_simp [hNC]

private theorem dftCorrInv_mulVec_phaseSumVec {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) (k : Fin N) :
    (dftCorrInv w).mulVec (phaseSumVec (augDftMatrix w)) k =
      (if k.1 = 0 then (1 : ℂ) else 0) +
        star (w k) * (1 - w ⟨0, Nat.pos_of_ne_zero hN⟩) / (2 * (N : ℂ)) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsum_w : (∑ i : Fin N, w i * star (w i)) = (N : ℂ) :=
    sum_mul_star_self_of_isUnitModulusVec hw
  have hinner : (∑ i : Fin N, w i * phaseSumVec (augDftMatrix w) i) =
      (N : ℂ) * w ⟨0, Nat.pos_of_ne_zero hN⟩ + (N : ℂ) := by
    simp_rw [phaseSumVec_augDftMatrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    have hrew : ∀ i : Fin N, (if i.1 = 0 then w i * (N : ℂ) else 0) =
        if i = ⟨0, Nat.pos_of_ne_zero hN⟩ then (N : ℂ) * w ⟨0, Nat.pos_of_ne_zero hN⟩ else 0 := by
      intro i
      by_cases hi : i.1 = 0
      · have hieq : i = ⟨0, Nat.pos_of_ne_zero hN⟩ := Fin.ext hi
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hi)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hieq)), hieq, mul_comm]
      · have hine : i ≠ ⟨0, Nat.pos_of_ne_zero hN⟩ := fun h ↦ hi (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hine h))]
    simp_rw [hrew, hsum_w, Finset.sum_ite_eq']
    simp
  rw [Matrix.mulVec, dotProduct]
  calc
    (∑ i : Fin N, dftCorrInv w k i * phaseSumVec (augDftMatrix w) i)
      = (N : ℂ)⁻¹ * phaseSumVec (augDftMatrix w) k -
          (2 * (N : ℂ) ^ 2)⁻¹ * star (w k) *
            (∑ i : Fin N, w i * phaseSumVec (augDftMatrix w) i) := by
        have hterm : ∀ i : Fin N, dftCorrInv w k i * phaseSumVec (augDftMatrix w) i =
            (if k = i then (N : ℂ)⁻¹ * phaseSumVec (augDftMatrix w) i else 0) -
              ((2 * (N : ℂ) ^ 2)⁻¹ * star (w k)) * (w i * phaseSumVec (augDftMatrix w) i) := by
          intro i
          rw [dftCorrInv_apply]
          by_cases hki : k = i
          · subst hki; rw [Matrix.one_apply_eq]; simp only [↓reduceIte]; ring
          · rw [Matrix.one_apply_ne hki]; simp only [hki, ↓reduceIte]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp [Finset.mul_sum]
    _ = (N : ℂ)⁻¹ * ((if k.1 = 0 then (N : ℂ) else 0) + star (w k)) -
          (2 * (N : ℂ) ^ 2)⁻¹ * star (w k) *
            ((N : ℂ) * w ⟨0, Nat.pos_of_ne_zero hN⟩ + (N : ℂ)) := by
        rw [phaseSumVec_augDftMatrix, hinner]
    _ = (if k.1 = 0 then (1 : ℂ) else 0) +
          star (w k) * (1 - w ⟨0, Nat.pos_of_ne_zero hN⟩) / (2 * (N : ℂ)) := by
        split_ifs <;> · field_simp [hNC]; ring

/-- Quadratic form $\boldsymbol{\omega}^{\mathrm{DFT}\dagger}
(\boldsymbol{\Omega}^{\mathrm{DFT}})^{-1} \boldsymbol{\omega}^{\mathrm{DFT}} =
N + \mathrm{Re}(w_1)$ for any unit-modulus vector $\mathbf{w} \in \mathbb{C}^N$ ($N \ne 0$). -/
theorem quadFormVec_dftCorrInv_augDftMatrix {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    quadFormVec (dftCorrInv w) (phaseSumVec (augDftMatrix w)) =
      (N : ℂ) + ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set z : ℂ := w ⟨0, Nat.pos_of_ne_zero hN⟩
  have hzz : star z * z = 1 := star_mul_self_of_isUnitModulusVec hw _
  have hsum_w : (∑ k : Fin N, w k * star (w k)) = (N : ℂ) :=
    sum_mul_star_self_of_isUnitModulusVec hw
  have hsum_star_omega :
      (∑ k : Fin N, star (phaseSumVec (augDftMatrix w) k) * star (w k)) =
        (N : ℂ) * star z + (N : ℂ) := by
    simp only [phaseSumVec_augDftMatrix, star_add, star_star, add_mul, Finset.sum_add_distrib,
      hsum_w]
    have hfirst :
        (∑ k : Fin N, star (if k.1 = 0 then (N : ℂ) else 0) * star (w k)) = (N : ℂ) * star z := by
      have hterm : ∀ k : Fin N, star (if k.1 = 0 then (N : ℂ) else 0) * star (w k) =
          if k = ⟨0, Nat.pos_of_ne_zero hN⟩ then (N : ℂ) * star z else 0 := fun k ↦ by
        by_cases hk : k.1 = 0
        · have hkeq : k = ⟨0, Nat.pos_of_ne_zero hN⟩ := Fin.ext hk
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkeq)), hkeq, star_natCast]
        · have hkne : k ≠ ⟨0, Nat.pos_of_ne_zero hN⟩ := fun h ↦ hk (congrArg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne h)), star_zero, zero_mul]
      simp_rw [hterm]
      simp
    rw [hfirst]
  have hre : z + star z = ↑(2 * z.re) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [quadFormVec_eq_dotProduct_mulVec]
  change (∑ k : Fin N, star (phaseSumVec (augDftMatrix w) k) *
      (dftCorrInv w).mulVec (phaseSumVec (augDftMatrix w)) k) = (N : ℂ) + ↑z.re
  have hsplit : (∑ k : Fin N, star (phaseSumVec (augDftMatrix w) k) *
      (dftCorrInv w).mulVec (phaseSumVec (augDftMatrix w)) k) =
      (N : ℂ) + z + ((N : ℂ) * star z + (N : ℂ)) * ((1 - z) / (2 * (N : ℂ))) := by
    simp_rw [dftCorrInv_mulVec_phaseSumVec hN hw, mul_add, Finset.sum_add_distrib]
    congr 1
    · have hterm : ∀ k : Fin N, star (phaseSumVec (augDftMatrix w) k) *
          (if k.1 = 0 then (1 : ℂ) else 0) =
          if k = ⟨0, Nat.pos_of_ne_zero hN⟩ then (N : ℂ) + z else 0 := fun k ↦ by
        by_cases hk : k.1 = 0
        · have hkeq : k = ⟨0, Nat.pos_of_ne_zero hN⟩ := Fin.ext hk
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkeq)), mul_one,
            phaseSumVec_augDftMatrix, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)), star_add,
            star_natCast, star_star, hkeq]
        · have hkne : k ≠ ⟨0, Nat.pos_of_ne_zero hN⟩ := fun h ↦ hk (congrArg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
            ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne h)), mul_zero]
      simp_rw [hterm]
      simp
    · calc (∑ k : Fin N, star (phaseSumVec (augDftMatrix w) k) *
              (star (w k) * (1 - z) / (2 * (N : ℂ))))
          = ∑ k : Fin N, (star (phaseSumVec (augDftMatrix w) k) * star (w k)) *
              ((1 - z) / (2 * (N : ℂ))) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ((N : ℂ) * star z + (N : ℂ)) * ((1 - z) / (2 * (N : ℂ))) := by
            rw [← Finset.sum_mul, hsum_star_omega]
  rw [hsplit]
  have halg : ((N : ℂ) * star z + (N : ℂ)) * ((1 - z) / (2 * (N : ℂ))) =
      (star z - star z * z + (1 - z)) / 2 := by
    field_simp [hNC]
  rw [halg, hzz]
  have hcombine : (N : ℂ) + z + (star z - 1 + (1 - z)) / 2 = (N : ℂ) + (z + star z) / 2 := by ring
  rw [hcombine, hre]
  push_cast; ring

/-- Schur scalar under the augmented DFT training phase design:
$\alpha^{\mathrm{DFT}} = 1 - \mathrm{Re}(w_1)$. -/
theorem schurScalar_dftCorrInv_augDftMatrix {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    schurScalar (N + 1) (phaseSumVec (augDftMatrix w)) (dftCorrInv w) =
      (1 : ℂ) - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re := by
  rw [schurScalar_def, quadFormVec_dftCorrInv_augDftMatrix hN hw]
  push_cast; ring

/-- Quadratic form $\boldsymbol{\omega}^{\mathrm{DFT}\dagger}
(\boldsymbol{\Omega}^{\mathrm{DFT}})^{-2} \boldsymbol{\omega}^{\mathrm{DFT}} =
1 - \frac{1 - \mathrm{Re}(w_1)}{2N}$ for any unit-modulus vector $\mathbf{w} \in \mathbb{C}^N$
($N \ne 0$). -/
theorem quadFormVec_sq_dftCorrInv_augDftMatrix {N : ℕ} (hN : N ≠ 0) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    quadFormVec (dftCorrInv w * dftCorrInv w) (phaseSumVec (augDftMatrix w)) =
      1 - (1 - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re) / (2 * (N : ℂ)) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set z : ℂ := w ⟨0, Nat.pos_of_ne_zero hN⟩
  have hzz : star z * z = 1 := star_mul_self_of_isUnitModulusVec hw _
  have hre : z + star z = ↑(2 * z.re) := by
    rw [Complex.star_def, Complex.add_conj]
  let v := (dftCorrInv w).mulVec (phaseSumVec (augDftMatrix w))
  have hdot : quadFormVec (dftCorrInv w * dftCorrInv w) (phaseSumVec (augDftMatrix w)) =
      ∑ k : Fin N, star (v k) * v k := by
    rw [quadFormVec_eq_dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    dsimp [v]
    change (∑ i : Fin N, star (phaseSumVec (augDftMatrix w) i) * (dftCorrInv w).mulVec v i) =
      ∑ k : Fin N, star (v k) * v k
    have hassoc : (∑ i : Fin N, star (phaseSumVec (augDftMatrix w) i) *
        (dftCorrInv w).mulVec v i) =
        ∑ k : Fin N, star ((dftCorrInv w).conjTranspose.mulVec (phaseSumVec (augDftMatrix w)) k) *
          v k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hassoc, conjTranspose_dftCorrInv]
  rw [hdot]
  have hv_expand : ∀ k : Fin N, star (v k) * v k =
      (if k.1 = 0 then (1 : ℂ) else 0) +
        (if k.1 = 0 then w k * (1 - star z) / (2 * (N : ℂ)) +
          star (w k) * (1 - z) / (2 * (N : ℂ)) else 0) +
        (1 - star z) * (1 - z) / (4 * (N : ℂ) ^ 2) := fun k ↦ by
    have hvk : v k = (if k.1 = 0 then (1 : ℂ) else 0) +
        star (w k) * (1 - z) / (2 * (N : ℂ)) :=
      dftCorrInv_mulVec_phaseSumVec hN hw k
    have hsvk : star (v k) = (if k.1 = 0 then (1 : ℂ) else 0) +
        w k * (1 - star z) / (2 * (N : ℂ)) := by
      rw [hvk, star_add, star_div₀, star_mul', star_star, star_sub, star_one, star_mul',
        star_ofNat, star_natCast]
      split_ifs <;> simp
    have hwk : w k * star (w k) = 1 := mul_star_self_of_isUnitModulusVec hw k
    rw [hsvk, hvk]
    by_cases hk : k.1 = 0
    · simp only [hk, ↓reduceIte]
      calc (1 + w k * (1 - star z) / (2 * (N : ℂ))) *
            (1 + star (w k) * (1 - z) / (2 * (N : ℂ)))
        _ = 1 + (w k * (1 - star z) / (2 * (N : ℂ)) +
              star (w k) * (1 - z) / (2 * (N : ℂ))) +
            (w k * star (w k)) * ((1 - star z) * (1 - z)) / (4 * (N : ℂ) ^ 2) := by
          field_simp [hNC]; ring
        _ = 1 + (w k * (1 - star z) / (2 * (N : ℂ)) +
              star (w k) * (1 - z) / (2 * (N : ℂ))) +
            (1 - star z) * (1 - z) / (4 * (N : ℂ) ^ 2) := by rw [hwk, one_mul]
    · simp only [hk, ↓reduceIte, zero_add]
      calc (w k * (1 - star z) / (2 * (N : ℂ))) *
            (star (w k) * (1 - z) / (2 * (N : ℂ)))
        _ = (w k * star (w k)) * ((1 - star z) * (1 - z)) / (4 * (N : ℂ) ^ 2) := by
          field_simp [hNC]; ring
        _ = (1 - star z) * (1 - z) / (4 * (N : ℂ) ^ 2) := by rw [hwk, one_mul]
  simp_rw [hv_expand, Finset.sum_add_distrib]
  have hs1 : (∑ k : Fin N, if k.1 = 0 then (1 : ℂ) else 0) = 1 := by
    have hrew : ∀ k : Fin N, (if k.1 = 0 then (1 : ℂ) else 0) =
        if k = ⟨0, Nat.pos_of_ne_zero hN⟩ then (1 : ℂ) else 0 := fun k ↦ by
      by_cases hk : k.1 = 0
      · have hkeq : k = ⟨0, Nat.pos_of_ne_zero hN⟩ := Fin.ext hk
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkeq))]
      · have hkne : k ≠ ⟨0, Nat.pos_of_ne_zero hN⟩ := fun h ↦ hk (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne h))]
    simp_rw [hrew]
    simp
  have hs2 : (∑ k : Fin N, if k.1 = 0 then w k * (1 - star z) / (2 * (N : ℂ)) +
      star (w k) * (1 - z) / (2 * (N : ℂ)) else 0) =
      (z * (1 - star z) + star z * (1 - z)) / (2 * (N : ℂ)) := by
    have hrew : ∀ k : Fin N, (if k.1 = 0 then w k * (1 - star z) / (2 * (N : ℂ)) +
        star (w k) * (1 - z) / (2 * (N : ℂ)) else 0) =
        if k = ⟨0, Nat.pos_of_ne_zero hN⟩ then
          z * (1 - star z) / (2 * (N : ℂ)) + star z * (1 - z) / (2 * (N : ℂ)) else 0 := fun k ↦ by
      by_cases hk : k.1 = 0
      · have hkeq : k = ⟨0, Nat.pos_of_ne_zero hN⟩ := Fin.ext hk
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkeq)), hkeq]
      · have hkne : k ≠ ⟨0, Nat.pos_of_ne_zero hN⟩ := fun h ↦ hk (congrArg Fin.val h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hkne h))]
    simp_rw [hrew]
    simp; ring
  have hs3 : (∑ _k : Fin N, (1 - star z) * (1 - z) / (4 * (N : ℂ) ^ 2)) =
      (1 - star z) * (1 - z) / (4 * (N : ℂ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNC]
  rw [hs1, hs2, hs3]
  have hmid : z * (1 - star z) + star z * (1 - z) = (z + star z) - 2 * (star z * z) := by ring
  have hend : (1 - star z) * (1 - z) = 1 - (z + star z) + star z * z := by ring
  rw [hmid, hend, hzz, hre]
  push_cast
  field_simp [hNC]; ring

private theorem re_lt_one_of_isUnitModulus_ne_one {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    z.re < 1 := by
  refine lt_of_le_of_ne ((Complex.re_le_norm z).trans_eq hz) fun hre ↦ hz1 ?_
  have hsq := Complex.normSq_apply z
  have hn : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [hn, hre, one_mul] at hsq
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hre him

/-- Whenever $N \ne 0$ and the augmented DFT final column $\mathbf{w}$ has unit-modulus entries
with $w_1 \ne 1$, the Stage 1 LoS Gram matrix $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ under
$\boldsymbol{\Phi}^{\mathrm{DFT}}(\mathbf{w})$ is invertible. -/
theorem isUnit_estObsGram_augDftMatrix {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) {rho betaBarBR : ℝ}
    (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB)
    {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {w : Fin N → ℂ} (hw : IsUnitModulusVec w)
    (hw0 : w ⟨0, Nat.pos_of_ne_zero hN⟩ ≠ 1) :
    IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) (augDftMatrix w)).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) (augDftMatrix w)) := by
  have hw_norm : ∀ i, ‖w i‖ = 1 := (isUnitModulusVec_iff _).mp hw
  have hlt := re_lt_one_of_isUnitModulus_ne_one (hw_norm ⟨0, Nat.pos_of_ne_zero hN⟩) hw0
  have halpha : schurScalar (N + 1) (phaseSumVec (augDftMatrix w)) (dftCorrInv w) ≠ 0 := by
    rw [schurScalar_dftCorrInv_augDftMatrix hN hw]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  exact isUnit_estObsGram_of_omegaInv hM (Nat.succ_ne_zero N) hrho hbeta haB haR
    (dftCorrInv_mul_phaseCorrMatrix_augDftMatrix hN hw)
    (phaseCorrMatrix_augDftMatrix_mul_dftCorrInv hN hw)
    (conjTranspose_dftCorrInv w) halpha

/-- Whenever $N \ne 0$ and the augmented DFT final column $\mathbf{w}$ has unit-modulus entries
with $w_1 = 1$, the Schur scalar $\alpha^{\mathrm{DFT}} = 1 - \mathrm{Re}(w_1)$ vanishes, so the
Stage 1 LoS Gram matrix $\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is singular. -/
theorem not_isUnit_estObsGram_augDftMatrix_of_eq_one {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) (hw0 : w ⟨0, Nat.pos_of_ne_zero hN⟩ = 1) :
    ¬ IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) (augDftMatrix w)).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) (augDftMatrix w)) := by
  intro hUnit
  have hpos :=
    (schurScalar_pos_of_isUnit_estObsGram hM (Nat.succ_ne_zero N) hrho hbeta haB haR hUnit).1
  rw [inv_phaseCorrMatrix_augDftMatrix hN hw, schurScalar_dftCorrInv_augDftMatrix hN hw, hw0]
    at hpos
  simp at hpos

/-- Exact invertibility equivalence for the augmented DFT Stage 1 LoS Gram matrix: for any
unit-modulus vector $\mathbf{w} \in \mathbb{C}^N$ ($N \ne 0$),
$\hat{\mathbf{V}}^\dagger \hat{\mathbf{V}}$ is invertible if and only if $w_1 \ne 1$. -/
theorem isUnit_estObsGram_augDftMatrix_iff {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    {rho betaBarBR : ℝ} (hrho : 0 < rho) (hbeta : 0 < betaBarBR) {aB : Fin M → ℂ}
    (haB : IsUnitModulusVec aB) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) :
    IsUnit ((estObsMatrix rho (losChannelBR betaBarBR aB aR) (augDftMatrix w)).conjTranspose *
      estObsMatrix rho (losChannelBR betaBarBR aB aR) (augDftMatrix w)) ↔
      w ⟨0, Nat.pos_of_ne_zero hN⟩ ≠ 1 :=
  ⟨fun hUnit hw0 ↦
    not_isUnit_estObsGram_augDftMatrix_of_eq_one hM hN hrho hbeta haB haR hw hw0 hUnit,
   isUnit_estObsGram_augDftMatrix hM hN hrho hbeta haB haR hw⟩

/-! ### Section V: Exact DFT Block Traces and Strict MDFT Superiority -/

/-- Exact trace formula `traceX11Dft` (Section V, Eq. ):
$\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{DFT}}) = (M \bar{\beta}^{\mathrm{BR}})^{-1}
(1 - 1/N - (\mathrm{Re}(w_1) - 1)^{-1})$. -/
noncomputable def traceX11Dft (M N : ℕ) (betaBarBR reW1 : ℝ) : ℝ :=
  ((M : ℝ) * betaBarBR)⁻¹ * (1 - 1 / (N : ℝ) - (reW1 - 1)⁻¹)

/-- Definitional unfolding of `traceX11Dft`. -/
theorem traceX11Dft_def (M N : ℕ) (betaBarBR reW1 : ℝ) :
    traceX11Dft M N betaBarBR reW1 =
      ((M : ℝ) * betaBarBR)⁻¹ * (1 - 1 / (N : ℝ) - (reW1 - 1)⁻¹) := by rfl

/-- Exact trace formula `traceX22Dft`:
$\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{DFT}}) = (N + 1)^{-1}
(M + \frac{N + \mathrm{Re}(w_1)}{1 - \mathrm{Re}(w_1)})$. -/
noncomputable def traceX22Dft (M N : ℕ) (reW1 : ℝ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ((M : ℝ) + ((N : ℝ) + reW1) / (1 - reW1))

/-- Definitional unfolding of `traceX22Dft`. -/
theorem traceX22Dft_def (M N : ℕ) (reW1 : ℝ) :
    traceX22Dft M N reW1 =
      ((N : ℝ) + 1)⁻¹ * ((M : ℝ) + ((N : ℝ) + reW1) / (1 - reW1)) := by rfl

/-- Exact matrix-level derivation of Eq. : for any unit-modulus vector
$\mathbf{w} \in \mathbb{C}^N$ ($N \ne 0$) with $w_1 \ne 1$, the actual augmented DFT matrix trace
$\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{DFT}}))$ equals `traceX11Dft`. -/
theorem re_trace_noiseInvX11_augDftMatrix {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) {betaBarBR : ℝ}
    (hbeta : betaBarBR ≠ 0) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR) {w : Fin N → ℂ}
    (hw : IsUnitModulusVec w) (hw0 : w ⟨0, Nat.pos_of_ne_zero hN⟩ ≠ 1) :
    let Phi := augDftMatrix w
    let X11 := noiseInvX11 M betaBarBR aR (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    (Matrix.trace X11).re = traceX11Dft M N betaBarBR (w ⟨0, Nat.pos_of_ne_zero hN⟩).re := by
  have hw_norm : ∀ i, ‖w i‖ = 1 := (isUnitModulusVec_iff _).mp hw
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hre_ne : (w ⟨0, Nat.pos_of_ne_zero hN⟩).re ≠ 1 :=
    ne_of_lt (re_lt_one_of_isUnitModulus_ne_one (hw_norm ⟨0, Nat.pos_of_ne_zero hN⟩) hw0)
  have h1C : (1 : ℂ) - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hre_ne.symm
  have h2C : ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re - (1 : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hre_ne
  have halpha : schurScalar (N + 1) (phaseSumVec (augDftMatrix w))
      (phaseCorrMatrix (augDftMatrix w))⁻¹ ≠ 0 := by
    rw [inv_phaseCorrMatrix_augDftMatrix hN hw, schurScalar_dftCorrInv_augDftMatrix hN hw]
    exact h1C
  dsimp only
  rw [trace_noiseInvX11 hM hbeta haR _ _ halpha, inv_phaseCorrMatrix_augDftMatrix hN hw,
    trace_dftCorrInv hN hw, schurScalar_dftCorrInv_augDftMatrix hN hw,
    quadFormVec_sq_dftCorrInv_augDftMatrix hN hw]
  have hcast :
      ((M : ℂ) * ↑betaBarBR)⁻¹ *
          ((1 - (2 * (N : ℂ))⁻¹) +
            ((1 : ℂ) - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re)⁻¹ *
              (1 - (1 - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re) / (2 * (N : ℂ)))) =
        ((traceX11Dft M N betaBarBR (w ⟨0, Nat.pos_of_ne_zero hN⟩).re : ℝ) : ℂ) := by
    rw [traceX11Dft_def]
    push_cast
    congr 1
    field_simp [hNC, h1C, h2C]
    ring
  rw [hcast, Complex.ofReal_re]

/-- Exact matrix-level derivation of $\mathrm{Re}(\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{DFT}}))$
matching `traceX22Dft` whenever $w_1 \ne 1$. -/
theorem re_trace_noiseInvX22_augDftMatrix {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {w : Fin N → ℂ} (hw : IsUnitModulusVec w)
    (hw0 : w ⟨0, Nat.pos_of_ne_zero hN⟩ ≠ 1) :
    let Phi := augDftMatrix w
    let X22 := noiseInvX22 (N + 1) aB (phaseCorrMatrix Phi)⁻¹ (phaseSumVec Phi)
      (schurScalar (N + 1) (phaseSumVec Phi) (phaseCorrMatrix Phi)⁻¹)
    (Matrix.trace X22).re = traceX22Dft M N (w ⟨0, Nat.pos_of_ne_zero hN⟩).re := by
  have hw_norm : ∀ i, ‖w i‖ = 1 := (isUnitModulusVec_iff _).mp hw
  have hre_ne : (w ⟨0, Nat.pos_of_ne_zero hN⟩).re ≠ 1 :=
    ne_of_lt (re_lt_one_of_isUnitModulus_ne_one (hw_norm ⟨0, Nat.pos_of_ne_zero hN⟩) hw0)
  have h1C : (1 : ℂ) - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hre_ne.symm
  have halpha : schurScalar (N + 1) (phaseSumVec (augDftMatrix w))
      (phaseCorrMatrix (augDftMatrix w))⁻¹ ≠ 0 := by
    rw [inv_phaseCorrMatrix_augDftMatrix hN hw, schurScalar_dftCorrInv_augDftMatrix hN hw]
    exact h1C
  dsimp only
  rw [trace_noiseInvX22 hM (Nat.succ_ne_zero N) haB _ _ halpha,
    inv_phaseCorrMatrix_augDftMatrix hN hw, schurScalar_dftCorrInv_augDftMatrix hN hw,
    quadFormVec_dftCorrInv_augDftMatrix hN hw]
  have hcast :
      ((N + 1 : ℕ) : ℂ)⁻¹ *
          ((M : ℂ) + ((1 : ℂ) - ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re)⁻¹ *
            ((N : ℂ) + ↑(w ⟨0, Nat.pos_of_ne_zero hN⟩).re)) =
        ((traceX22Dft M N (w ⟨0, Nat.pos_of_ne_zero hN⟩).re : ℝ) : ℂ) := by
    rw [traceX22Dft_def, div_eq_inv_mul]
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

/-- At $w_1 = e^{j\pi} = -1$ ($\mathrm{Re}(w_1) = -1$),
$\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{DFT}})$ evaluates to
$(M \bar{\beta}^{\mathrm{BR}})^{-1}(3/2 - 1/N)$. -/
theorem traceX11Dft_at_neg_one {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) {betaBarBR : ℝ}
    (hbeta : betaBarBR ≠ 0) :
    traceX11Dft M N betaBarBR (-1) = ((M : ℝ) * betaBarBR)⁻¹ * (3 / 2 - 1 / (N : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [traceX11Dft_def]
  field_simp [hM0, hN0, hbeta]
  ring

/-- Lower bound (Section V, Eq. ): for $\mathrm{Re}(w_1) \in [-1, 1)$,
$M, N \ne 0$, and $\bar{\beta}^{\mathrm{BR}} > 0$, $\mathrm{tr}(\mathbf{X}_{11}^{\mathrm{DFT}})$
is minimized at $w_1 = -1$. -/
theorem traceX11Dft_ge_at_neg_one {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) {betaBarBR : ℝ}
    (hbeta : 0 < betaBarBR) {reW1 : ℝ} (hge : -1 ≤ reW1) (hlt : reW1 < 1) :
    ((M : ℝ) * betaBarBR)⁻¹ * (3 / 2 - 1 / (N : ℝ)) ≤ traceX11Dft M N betaBarBR reW1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hdenom : 0 < (M : ℝ) * betaBarBR := mul_pos hMpos hbeta
  rw [traceX11Dft_def]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (inv_pos.mpr hdenom))
  have hpos : 0 < 1 - reW1 := by linarith
  have hinv : (2 : ℝ)⁻¹ ≤ (1 - reW1)⁻¹ := (inv_le_inv₀ (by norm_num) hpos).mpr (by linarith)
  have hneg : -(reW1 - 1)⁻¹ = (1 - reW1)⁻¹ := by
    have hsub : reW1 - 1 = -(1 - reW1) := by ring
    rw [hsub, inv_neg, neg_neg]
  have hNnonneg : 0 ≤ 1 / (N : ℝ) := div_nonneg zero_le_one (le_of_lt hNpos)
  linarith

/-- Exact additive gap (Section V, Eq. ) between the optimal augmented DFT
$\mathbf{X}_{11}$ trace and the MDFT trace. -/
theorem traceX11Dft_best_eq_mdft_add_gap {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) {betaBarBR : ℝ}
    (hbeta : betaBarBR ≠ 0) :
    ((M : ℝ) * betaBarBR)⁻¹ * (3 / 2 - 1 / (N : ℝ)) =
      traceNoiseX11 M betaBarBR ((N : ℝ) / ((N : ℝ) + 1)) ((N : ℝ) + 1) 0 +
        ((M : ℝ) * betaBarBR)⁻¹ * (1 / 2 - ((N : ℝ) * ((N : ℝ) + 1))⁻¹) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [traceNoiseX11_def, mul_zero, add_zero]
  field_simp [hMR, hbeta, hNR, hN1]
  ring

/-- At $w_1 = e^{j\pi} = -1$, $\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{DFT}})$ evaluates to
$((N + 1)^2)^{-1}((N + 1)M + \frac{1}{2}(N^2 - 1))$. -/
theorem traceX22Dft_at_neg_one (M N : ℕ) :
    traceX22Dft M N (-1) =
      (((N : ℝ) + 1) ^ 2)⁻¹ * (((N : ℝ) + 1) * (M : ℝ) + ((N : ℝ) ^ 2 - 1) / 2) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [traceX22Dft_def]; field_simp [hN1]; ring

/-- Lower bound (Section V, Eq. ): for $\mathrm{Re}(w_1) \in [-1, 1)$,
$\mathrm{tr}(\mathbf{X}_{22}^{\mathrm{DFT}})$ is minimized at $w_1 = -1$. -/
theorem traceX22Dft_ge_at_neg_one (M N : ℕ) {reW1 : ℝ} (hge : -1 ≤ reW1) (hlt : reW1 < 1) :
    (((N : ℝ) + 1) ^ 2)⁻¹ * (((N : ℝ) + 1) * (M : ℝ) + ((N : ℝ) ^ 2 - 1) / 2) ≤
      traceX22Dft M N reW1 := by
  rw [← traceX22Dft_at_neg_one M N, traceX22Dft_def, traceX22Dft_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpos : 0 < 1 - reW1 := by linarith
  have hdiff : ((N : ℝ) + reW1) / (1 - reW1) - ((N : ℝ) + (-1)) / (1 - (-1)) =
      ((N : ℝ) + 1) * (1 + reW1) / (2 * (1 - reW1)) := by field_simp [ne_of_gt hpos]; ring
  have hnonneg : 0 ≤ ((N : ℝ) + 1) * (1 + reW1) / (2 * (1 - reW1)) :=
    div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  linarith

/-- Exact additive gap (Section V, Eq. ) between the optimal augmented DFT
$\mathbf{X}_{22}$ trace and the MDFT trace. -/
theorem traceX22Dft_best_eq_mdft_add_gap (M N : ℕ) :
    (((N : ℝ) + 1) ^ 2)⁻¹ * (((N : ℝ) + 1) * (M : ℝ) + ((N : ℝ) ^ 2 - 1) / 2) =
      traceNoiseX22 M (N + 1) ((N : ℝ) + 1) 0 + (1 / 2 - ((N : ℝ) + 1)⁻¹) := by
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [traceNoiseX22_mdft]; field_simp [hN1]; ring

/-- Matrix-level strict optimality on $\mathbf{X}_{11}$ (Section V, Eq. ):
for all $M > 0$, $N \ge 2$, $\bar{\beta}^{\mathrm{BR}} > 0$, and any unit-modulus augmented DFT
column $\mathbf{w}$ with $w_1 \ne 1$, the MDFT noise covariance block
$\mathbf{X}_{11}^{\mathrm{MD}}$ strictly outperforms $\mathbf{X}_{11}^{\mathrm{DFT}}(\mathbf{w})$
in trace. -/
theorem mdft_strictly_outperforms_best_dft_X11 {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {betaBarBR : ℝ} (hbeta : 0 < betaBarBR) {aR : Fin N → ℂ} (haR : IsUnitModulusVec aR)
    {w : Fin N → ℂ} (hw : IsUnitModulusVec w) (hw0 : w ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ≠ 1) :
    let X11_md := noiseInvX11 M betaBarBR aR (phaseCorrMatrix (mdftMatrix N))⁻¹
      (phaseSumVec (mdftMatrix N))
      (schurScalar (N + 1) (phaseSumVec (mdftMatrix N)) (phaseCorrMatrix (mdftMatrix N))⁻¹)
    let PhiDft := augDftMatrix w
    let X11_dft := noiseInvX11 M betaBarBR aR (phaseCorrMatrix PhiDft)⁻¹ (phaseSumVec PhiDft)
      (schurScalar (N + 1) (phaseSumVec PhiDft) (phaseCorrMatrix PhiDft)⁻¹)
    (Matrix.trace X11_md).re < (Matrix.trace X11_dft).re := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  have hN0 : N ≠ 0 := by omega
  have hw_norm : ∀ i, ‖w i‖ = 1 := (isUnitModulusVec_iff _).mp hw
  dsimp only
  rw [re_trace_noiseInvX11_mdftMatrix hM0 (ne_of_gt hbeta) haR,
    re_trace_noiseInvX11_augDftMatrix hM0 hN0 (ne_of_gt hbeta) haR hw hw0]
  have hle : -1 ≤ (w ⟨0, Nat.pos_of_ne_zero hN0⟩).re := by
    have habs : |(w ⟨0, Nat.pos_of_ne_zero hN0⟩).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (hw_norm _)
    exact (abs_le.mp habs).1
  have hlt := re_lt_one_of_isUnitModulus_ne_one (hw_norm ⟨0, Nat.pos_of_ne_zero hN0⟩) hw0
  have hbound := traceX11Dft_ge_at_neg_one hM0 hN0 hbeta hle hlt
  rw [traceX11Dft_best_eq_mdft_add_gap hM0 hN0 (ne_of_gt hbeta)] at hbound
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hprod : (2 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by nlinarith
  have hgap : 0 < 1 / 2 - ((N : ℝ) * ((N : ℝ) + 1))⁻¹ := by
    have hinv : ((N : ℝ) * ((N : ℝ) + 1))⁻¹ < (2 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hprod
    linarith
  have hcoeff : 0 < ((M : ℝ) * betaBarBR)⁻¹ :=
    inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hM) hbeta)
  have hpos : 0 < ((M : ℝ) * betaBarBR)⁻¹ * (1 / 2 - ((N : ℝ) * ((N : ℝ) + 1))⁻¹) :=
    mul_pos hcoeff hgap
  linarith

/-- Matrix-level strict optimality on $\mathbf{X}_{22}$ (Section V, Eq. ):
for all $M > 0$, $N \ge 2$, and any unit-modulus augmented DFT column $\mathbf{w}$ with
$w_1 \ne 1$, the MDFT noise covariance block $\mathbf{X}_{22}^{\mathrm{MD}}$ strictly
outperforms $\mathbf{X}_{22}^{\mathrm{DFT}}(\mathbf{w})$ in trace. -/
theorem mdft_strictly_outperforms_best_dft_X22 {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    {aB : Fin M → ℂ} (haB : IsUnitModulusVec aB) {w : Fin N → ℂ} (hw : IsUnitModulusVec w)
    (hw0 : w ⟨0, Nat.pos_of_ne_zero (by omega)⟩ ≠ 1) :
    let X22_md := noiseInvX22 (N + 1) aB (phaseCorrMatrix (mdftMatrix N))⁻¹
      (phaseSumVec (mdftMatrix N))
      (schurScalar (N + 1) (phaseSumVec (mdftMatrix N)) (phaseCorrMatrix (mdftMatrix N))⁻¹)
    let PhiDft := augDftMatrix w
    let X22_dft := noiseInvX22 (N + 1) aB (phaseCorrMatrix PhiDft)⁻¹ (phaseSumVec PhiDft)
      (schurScalar (N + 1) (phaseSumVec PhiDft) (phaseCorrMatrix PhiDft)⁻¹)
    (Matrix.trace X22_md).re < (Matrix.trace X22_dft).re := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  have hN0 : N ≠ 0 := by omega
  have hw_norm : ∀ i, ‖w i‖ = 1 := (isUnitModulusVec_iff _).mp hw
  dsimp only
  rw [re_trace_noiseInvX22_mdftMatrix hM0 haB,
    re_trace_noiseInvX22_augDftMatrix hM0 hN0 haB hw hw0]
  have hle : -1 ≤ (w ⟨0, Nat.pos_of_ne_zero hN0⟩).re := by
    have habs : |(w ⟨0, Nat.pos_of_ne_zero hN0⟩).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (hw_norm _)
    exact (abs_le.mp habs).1
  have hlt := re_lt_one_of_isUnitModulus_ne_one (hw_norm ⟨0, Nat.pos_of_ne_zero hN0⟩) hw0
  have hbound := traceX22Dft_ge_at_neg_one M N hle hlt
  rw [traceX22Dft_best_eq_mdft_add_gap M N] at hbound
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hinv : ((N : ℝ) + 1)⁻¹ < (2 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
  linarith

/-- Intended-domain MDFT-vs-DFT comparison instantiated on `benchmarkCellGeometry 50` with $M = 32$
BS antennas, $N = 96$ VURA RIS elements ($N_y = 12, N_z = 8$), and specular LoS pathloss: both
MDFT and optimal augmented DFT ($w_1 = -1$) yield invertible Stage 1 LoS Gram matrices, MDFT
achieves global minimum total error variance against every admissible unit-modulus training matrix,
and MDFT strictly outperforms the best augmented DFT matrix on both $\mathrm{tr}(\mathbf{X}_{11})$
and $\mathrm{tr}(\mathbf{X}_{22})$. -/
theorem benchmark_mdft_vs_dft_comparison (rho : ℝ) (hrho : 0 < rho)
    (HtildeBR : Matrix (Fin 32) (Fin 96) ℂ) (hRU : Fin 96 → ℂ) :
    let geom := benchmarkCellGeometry 50
    let betaBarBR := pathloss 1 1 geom.dBR 1 2
    let aB := bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2)
    let aR := risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2)
    let Hbar := losChannelBR betaBarBR aB aR
    let wOpt : Fin 96 → ℂ := fun _ ↦ -1
    let PhiMD := mdftMatrix 96
    let PhiDFT := augDftMatrix wOpt
    let X11_md := noiseInvX11 32 betaBarBR aR (phaseCorrMatrix PhiMD)⁻¹ (phaseSumVec PhiMD)
      (schurScalar 97 (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹)
    let X21_md := noiseInvX21 betaBarBR aB aR (phaseCorrMatrix PhiMD)⁻¹ (phaseSumVec PhiMD)
      (schurScalar 97 (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹)
    let X22_md := noiseInvX22 97 aB (phaseCorrMatrix PhiMD)⁻¹ (phaseSumVec PhiMD)
      (schurScalar 97 (phaseSumVec PhiMD) (phaseCorrMatrix PhiMD)⁻¹)
    let Y11_md := scatterErrorY11 X11_md X21_md (scatterBlockAtilde Hbar HtildeBR PhiMD)
      (scatterBlockCtilde HtildeBR PhiMD) hRU
    let X11_dft := noiseInvX11 32 betaBarBR aR (phaseCorrMatrix PhiDFT)⁻¹ (phaseSumVec PhiDFT)
      (schurScalar 97 (phaseSumVec PhiDFT) (phaseCorrMatrix PhiDFT)⁻¹)
    let X21_dft := noiseInvX21 betaBarBR aB aR (phaseCorrMatrix PhiDFT)⁻¹ (phaseSumVec PhiDFT)
      (schurScalar 97 (phaseSumVec PhiDFT) (phaseCorrMatrix PhiDFT)⁻¹)
    let X22_dft := noiseInvX22 97 aB (phaseCorrMatrix PhiDFT)⁻¹ (phaseSumVec PhiDFT)
      (schurScalar 97 (phaseSumVec PhiDFT) (phaseCorrMatrix PhiDFT)⁻¹)
    let Y11_dft := scatterErrorY11 X11_dft X21_dft (scatterBlockAtilde Hbar HtildeBR PhiDFT)
      (scatterBlockCtilde HtildeBR PhiDFT) hRU
    let Y22_dft := scatterErrorY22 X21_dft X22_dft (scatterBlockAtilde Hbar HtildeBR PhiDFT)
      (scatterBlockCtilde HtildeBR PhiDFT) hRU
    geom.InValidZone ∧ 0 < betaBarBR ∧
      IsUnit ((estObsMatrix rho Hbar PhiMD).conjTranspose * estObsMatrix rho Hbar PhiMD) ∧
      IsUnit ((estObsMatrix rho Hbar PhiDFT).conjTranspose * estObsMatrix rho Hbar PhiDFT) ∧
      (Matrix.trace X11_md).re < (Matrix.trace X11_dft).re ∧
      (Matrix.trace X22_md).re < (Matrix.trace X22_dft).re ∧
      ((Matrix.trace X11_md).re + (Matrix.trace X22_md).re +
        (Matrix.trace (Matrix.vecMulVec Y11_md (star Y11_md))).re ≤
      (Matrix.trace X11_dft).re + (Matrix.trace X22_dft).re +
        (Matrix.trace (Matrix.vecMulVec Y11_dft (star Y11_dft))).re +
        (Matrix.trace (Matrix.vecMulVec Y22_dft (star Y22_dft))).re) := by
  dsimp only
  have hgeom : (benchmarkCellGeometry 50).InValidZone :=
    benchmarkCellGeometry_inValidZone (by norm_num) (by norm_num)
  have hdBR : 0 < (benchmarkCellGeometry 50).dBR :=
    (CellGeometry.inValidZone_iff _).mp hgeom |>.2.2.2.1
  have hbeta : 0 < pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2 :=
    pathloss_pos zero_lt_one zero_lt_one hdBR zero_lt_one 2
  have haB : IsUnitModulusVec (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2)) :=
    isUnitModulusVec_bsSteeringVec _ _ _ _
  have haR : IsUnitModulusVec (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2)) :=
    isUnitModulusVec_risSteeringVecFlat _ _ _ _ _
  have hw : IsUnitModulusVec (fun _ : Fin 96 ↦ (-1 : ℂ)) :=
    (isUnitModulusVec_iff _).mpr fun _ ↦ by simp
  have hw0 : (fun _ : Fin 96 ↦ (-1 : ℂ)) ⟨0, by decide⟩ ≠ 1 := by norm_num
  have hUnitMD := isUnit_estObsGram_mdftMatrix (N := 96) (by decide) hrho hbeta haB haR
  have hUnitDFT := isUnit_estObsGram_augDftMatrix (by decide) (by decide) hrho hbeta haB haR hw hw0
  have hThm := mdft_optimal_total_error_variance (M := 32) (N := 96) (by decide) hrho hbeta haB haR
    HtildeBR hRU (isUnitModulusMatrix_augDftMatrix hw) hUnitDFT
  have hY22 : scatterErrorY22
      (noiseInvX21 (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)
        (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
        (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2))
        (phaseCorrMatrix (mdftMatrix 96))⁻¹ (phaseSumVec (mdftMatrix 96))
        (schurScalar 97 (phaseSumVec (mdftMatrix 96)) (phaseCorrMatrix (mdftMatrix 96))⁻¹))
      (noiseInvX22 97 (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
        (phaseCorrMatrix (mdftMatrix 96))⁻¹ (phaseSumVec (mdftMatrix 96))
        (schurScalar 97 (phaseSumVec (mdftMatrix 96)) (phaseCorrMatrix (mdftMatrix 96))⁻¹))
      (scatterBlockAtilde
        (losChannelBR (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)
          (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
          (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2)))
        HtildeBR (mdftMatrix 96))
      (scatterBlockCtilde HtildeBR (mdftMatrix 96)) hRU = 0 :=
    scatterErrorY22_eq_zero_of_phaseSumVec_eq_zero _ _ _ HtildeBR (mdftMatrix 96)
      (phaseSumVec_mdftMatrix 96) _ _ hRU
  have htrY22_md : (Matrix.trace (Matrix.vecMulVec
      (scatterErrorY22
        (noiseInvX21 (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)
          (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
          (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2))
          (phaseCorrMatrix (mdftMatrix 96))⁻¹ (phaseSumVec (mdftMatrix 96))
          (schurScalar 97 (phaseSumVec (mdftMatrix 96)) (phaseCorrMatrix (mdftMatrix 96))⁻¹))
        (noiseInvX22 97 (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
          (phaseCorrMatrix (mdftMatrix 96))⁻¹ (phaseSumVec (mdftMatrix 96))
          (schurScalar 97 (phaseSumVec (mdftMatrix 96)) (phaseCorrMatrix (mdftMatrix 96))⁻¹))
        (scatterBlockAtilde
          (losChannelBR (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)
            (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
            (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2)))
          HtildeBR (mdftMatrix 96))
        (scatterBlockCtilde HtildeBR (mdftMatrix 96)) hRU)
      (star (scatterErrorY22
        (noiseInvX21 (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)
          (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
          (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2))
          (phaseCorrMatrix (mdftMatrix 96))⁻¹ (phaseSumVec (mdftMatrix 96))
          (schurScalar 97 (phaseSumVec (mdftMatrix 96)) (phaseCorrMatrix (mdftMatrix 96))⁻¹))
        (noiseInvX22 97 (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
          (phaseCorrMatrix (mdftMatrix 96))⁻¹ (phaseSumVec (mdftMatrix 96))
          (schurScalar 97 (phaseSumVec (mdftMatrix 96)) (phaseCorrMatrix (mdftMatrix 96))⁻¹))
        (scatterBlockAtilde
          (losChannelBR (pathloss 1 1 (benchmarkCellGeometry 50).dBR 1 2)
            (bsSteeringVec 32 (1 / 2) (Real.pi / 6) (Real.pi / 2))
            (risSteeringVecFlat 12 8 (1 / 4) (Real.pi / 6) (Real.pi / 2)))
          HtildeBR (mdftMatrix 96))
        (scatterBlockCtilde HtildeBR (mdftMatrix 96)) hRU)))).re = 0 := by
    rw [hY22, star_zero, Matrix.vecMulVec_zero, Matrix.trace_zero, Complex.zero_re]
  refine ⟨hgeom, hbeta, hUnitMD, hUnitDFT, ?_, ?_, ?_⟩
  · exact mdft_strictly_outperforms_best_dft_X11 (by decide) (by decide) hbeta haR hw hw0
  · exact mdft_strictly_outperforms_best_dft_X22 (by decide) (by decide) haB hw hw0
  · dsimp only at hThm; linarith [hThm, htrY22_md]

end Papers.arxiv_2210_09605
