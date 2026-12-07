module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Subhrakanti Dey,
Michele Rossi, and Luca Schenato, "SHED: A Newton-type algorithm for federated learning
based on incremental Hessian eigenvector sharing", arXiv:2202.05800 (v2),
https://arxiv.org/abs/2202.05800.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.SelfConcordant.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Spectral Top-q Hessian Approximation, Federated Matrix Averaging, and Newton-Type Update

Spectral top-`q` Hessian approximations, federated arithmetic averages of local Hessian
approximations, Newton-type parameter updates, Loewner-order sandwiches, Euclidean operator-norm
bounds, and a non-diagonal `2 × 2` intended-domain witness for the SHED federated Newton-type
optimization framework (`arXiv:2202.05800v2`).

## Main declarations

* **Spectral top-`q` Hessian approximation**: `spectralTruncApprox`, `spectralTruncApprox_def`,
  `spectralTruncApprox_apply`, `spectralTruncApprox_isHermitian`, `spectralTruncApprox_isSymm`,
  `spectralTruncApprox_posDef`, `spectralTruncApprox_eq_self`, `spectralTruncApprox_zero`,
  `spectralTruncApprox_eq_sum_outer`, `spectralTruncApprox_eq_sum_scaled`,
  `spectralTruncApprox_mulVec_eigenvector`, `spectralTruncApprox_inv`,
  `spectralTruncApprox_inv_mul_self`, `one_sub_smul_spectralTruncApprox_inv_mul_self`,
  `l2_opNorm_one_sub_smul_inv_mul_self`, `l2_opNorm_one_sub_smul_inv_mul_self_le_iff`,
  `abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self`, `l2_opNorm_one_sub_inv_mul_self`,
  `l2_opNorm_one_sub_inv_mul_self_le_iff`.
* **Loewner order sandwiches & Euclidean operator-norm error bounds**:
  `smul_le_spectralTruncApprox_of_head`, `smul_le_spectralTruncApprox`, `le_spectralTruncApprox`,
  `spectralTruncApprox_le`, `smul_le_spectralTruncApprox_and_le`, `spectralTruncApprox_le_smul`,
  `l2_opNorm_spectralTruncApprox_inv_le`, `l2_opNorm_spectralTruncApprox_sub_of_le`,
  `l2_opNorm_spectralTruncApprox_sub`.
* **Federated matrix average & Newton-type update**: `fedAvgMatrix`, `fedAvgMatrix_def`,
  `fedAvgMatrix_apply`, `fedAvgMatrix_const`, `fedAvgMatrix_posDef`, `smul_le_fedAvgMatrix`,
  `smul_le_fedAvgMatrix_const`, `fedAvgMatrix_le_smul`, `fedAvgMatrix_le_smul_sum`,
  `l2_opNorm_fedAvgMatrix_inv_le`, `l2_opNorm_fedAvgMatrix_inv_le_const`,
  `l2_opNorm_fedAvgMatrix_sub_le`, `l2_opNorm_fedAvgMatrix_sub_const_le`, `ntUpdate`,
  `ntUpdate_def`, `ntUpdate_apply`, `ntUpdate_ofLp`, `ntUpdate_quadratic_sub`,
  `norm_ntUpdate_quadratic_sub_le`.
* **Non-diagonal `2 × 2` intended-domain witness**: `witnessMat2D`, `witnessMat2D_def`,
  `witnessMat2D_apply`, `witnessMat2D_offDiag_ne_zero`, `witnessMat2D_isSymm`,
  `witnessMat2D_isHermitian`, `witnessMat2D_posDef`, `witnessMat2D_eigenvalues₀_zero`,
  `witnessMat2D_eigenvalues₀_one`, `spectralTruncApprox_witnessMat2D_zero`,
  `spectralTruncApprox_witnessMat2D_one`, `spectralTruncApprox_witnessMat2D_one_six`,
  `spectralTruncApprox_witnessMat2D_one_one`, `spectralTruncApprox_witnessMat2D_two`,
  `witnessMat2D_le_spectralTruncApprox_six_one`,
  `smul_le_spectralTruncApprox_witnessMat2D_six_one`,
  `spectralTruncApprox_witnessMat2D_six_one_le_smul`,
  `smul_le_spectralTruncApprox_witnessMat2D_midpoint`,
  `l2_opNorm_spectralTruncApprox_witnessMat2D_six_one_sub`,
  `l2_opNorm_spectralTruncApprox_witnessMat2D_midpoint_zero_sub`,
  `l2_opNorm_spectralTruncApprox_witnessMat2D_two_sub`.

## Source correspondence

Corresponds to `JMLR/section_2.tex`, `JMLR/section_3.tex`, and `JMLR/section_5.tex`
(`arXiv:2202.05800v2`):
* Eq. (4) (`section_2.tex:67–69`), Eq. (13) (`section_3.tex:144`), and
  Eq. (30) (`section_5.tex:57`):
  `spectralTruncApprox`, `spectralTruncApprox_eq_sum_outer`, `spectralTruncApprox_eq_sum_scaled`.
* Eq. (11) (`section_3.tex:48–52`):
  `spectralTruncApprox_mulVec_eigenvector`, `spectralTruncApprox_inv`,
  `spectralTruncApprox_inv_mul_self`, `one_sub_smul_spectralTruncApprox_inv_mul_self`,
  `l2_opNorm_one_sub_smul_inv_mul_self`.
* Eq. (12) (`section_3.tex:140`) and Eq. (26) (`section_5.tex:39`):
  `fedAvgMatrix`, `fedAvgMatrix_posDef`, `smul_le_fedAvgMatrix`, `fedAvgMatrix_le_smul`,
  `l2_opNorm_fedAvgMatrix_inv_le`, `l2_opNorm_fedAvgMatrix_sub_le`.
* Eq. (3) (`section_2.tex:61`) and Eq. (5) (`section_3.tex:9`):
  `ntUpdate`, `ntUpdate_quadratic_sub`, `norm_ntUpdate_quadratic_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05800

open Matrix Optimization Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Spectral Top-q Hessian Approximation -/

section SpectralTruncApprox

/-- Spectral top-`q` Hessian approximation $\hat{H}(\rho, q) = V \hat{\Lambda}(\rho, q) V^{\top}$,
retaining the top `q` eigenvalues of a symmetric positive-definite matrix `H` and replacing the
remaining tail eigenvalues by `ρ`. -/
@[expose]
noncomputable def spectralTruncApprox {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
    (Matrix.diagonal fun j ↦
      if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < q then
        hH.isHermitian.eigenvalues j
      else ρ)

/-- Definitional expansion of `spectralTruncApprox`. -/
theorem spectralTruncApprox_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) :
    spectralTruncApprox H hH ρ q =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < q
          then hH.isHermitian.eigenvalues j else ρ) := rfl

private lemma conjStarAlgAut_eigenvectorUnitary_diagonal_eq_sum_vecMulVec {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (d : Fin n → ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary (Matrix.diagonal d) =
      ∑ m : Fin n, d m • Matrix.vecMulVec (hH.eigenvectorBasis m) (hH.eigenvectorBasis m) := by
  ext i j; rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hstar : (star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) m j =
      hH.eigenvectorBasis m j := by
    simp only [Matrix.star_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [Matrix.mul_diagonal, Matrix.IsHermitian.eigenvectorUnitary_apply, hstar,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

@[simp, grind =]
theorem spectralTruncApprox_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) (i j : Fin n) :
    spectralTruncApprox H hH ρ q i j =
      ∑ m : Fin n,
        (if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm m : ℕ) < q
         then hH.isHermitian.eigenvalues m else ρ) *
          (hH.isHermitian.eigenvectorBasis m i * hH.isHermitian.eigenvectorBasis m j) := by
  rw [spectralTruncApprox_def,
    conjStarAlgAut_eigenvectorUnitary_diagonal_eq_sum_vecMulVec hH.isHermitian, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- `spectralTruncApprox H hH ρ q` is Hermitian for every `ρ` and `q`. -/
theorem spectralTruncApprox_isHermitian {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) : (spectralTruncApprox H hH ρ q).IsHermitian := by
  rw [spectralTruncApprox_def, Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star]
  congr 1; ext i j; by_cases hij : i = j <;> simp [Matrix.star_apply, hij, Ne.symm]

/-- `spectralTruncApprox H hH ρ q` is symmetric for every `ρ` and `q`. -/
theorem spectralTruncApprox_isSymm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) : (spectralTruncApprox H hH ρ q).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (spectralTruncApprox_isHermitian H hH ρ q)

/-- When `0 < ρ`, `spectralTruncApprox H hH ρ q` is positive definite. -/
theorem spectralTruncApprox_posDef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    (spectralTruncApprox H hH ρ q).PosDef := by
  rw [spectralTruncApprox_def, Unitary.conjStarAlgAut_apply,
    (Unitary.isUnit_coe).posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  intro j; split_ifs
  · exact hH.eigenvalues_pos j
  · exact hρ

/-- When `n ≤ q`, `spectralTruncApprox H hH ρ q` recovers the exact Hessian `H`. -/
theorem spectralTruncApprox_eq_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) {q : ℕ} (hq : n ≤ q) :
    spectralTruncApprox H hH ρ q = H := by
  rw [spectralTruncApprox_def]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hdiag : (Matrix.diagonal fun j : Fin n ↦
        if (e.symm j : ℕ) < q then hH.isHermitian.eigenvalues j else ρ) =
      Matrix.diagonal (RCLike.ofReal ∘ hH.isHermitian.eigenvalues) := by
    ext i j; by_cases hij : i = j
    · subst hij
      simp [e, lt_of_lt_of_le (by simpa using (e.symm i).isLt) hq]
    · simp [hij]
  rw [hdiag, ← hH.isHermitian.spectral_theorem]

/-- When `q = 0`, `spectralTruncApprox H hH ρ 0` equals the scalar matrix `ρ • 1`. -/
@[simp]
theorem spectralTruncApprox_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) :
    spectralTruncApprox H hH ρ 0 = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [spectralTruncApprox_def]
  have hdiag : (Matrix.diagonal fun j : Fin n ↦
        if ((Fintype.equivOfCardEq
            (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < 0 then
          hH.isHermitian.eigenvalues j
        else ρ) = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_smul, map_one]

/-- Outer-product sum representation:
$\hat{H}(\rho, q) = \sum_{k < q} (\lambda_k - \rho) v_k v_k^{\top} + \rho I$. -/
theorem spectralTruncApprox_eq_sum_outer {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) :
    spectralTruncApprox H hH ρ q =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ (k : ℕ) < q),
        (hH.isHermitian.eigenvalues₀ k - ρ) •
          Matrix.vecMulVec
            (hH.isHermitian.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k))
            (hH.isHermitian.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k))) +
        ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let v : Fin (Fintype.card (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ hH.isHermitian.eigenvectorBasis (e k)
  rw [spectralTruncApprox_def,
    conjStarAlgAut_eigenvectorUnitary_diagonal_eq_sum_vecMulVec hH.isHermitian]
  have hreidx :
      (∑ m : Fin n, (if (e.symm m : ℕ) < q then hH.isHermitian.eigenvalues m else ρ) •
          Matrix.vecMulVec (hH.isHermitian.eigenvectorBasis m)
            (hH.isHermitian.eigenvectorBasis m)) =
        ∑ k : Fin (Fintype.card (Fin n)),
          (if (k : ℕ) < q then hH.isHermitian.eigenvalues₀ k else ρ) •
            Matrix.vecMulVec (v k) (v k) := by
    refine (Fintype.sum_equiv e _ _ fun k ↦ ?_).symm
    dsimp only [e, v]
    rw [Equiv.symm_apply_apply, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  have hterm : ∀ k : Fin (Fintype.card (Fin n)),
      (if (k : ℕ) < q then hH.isHermitian.eigenvalues₀ k else ρ) • Matrix.vecMulVec (v k) (v k) =
        (if (k : ℕ) < q then
          (hH.isHermitian.eigenvalues₀ k - ρ) • Matrix.vecMulVec (v k) (v k) else 0) +
          ρ • Matrix.vecMulVec (v k) (v k) := fun k ↦ by
    by_cases hk : (k : ℕ) < q <;> simp [hk, ← add_smul]
  have htail : (∑ k : Fin (Fintype.card (Fin n)), ρ • Matrix.vecMulVec (v k) (v k)) =
      ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Fintype.sum_equiv e _ (fun m ↦ ρ • Matrix.vecMulVec (hH.isHermitian.eigenvectorBasis m)
        (hH.isHermitian.eigenvectorBasis m)) (fun _ ↦ rfl),
      ← conjStarAlgAut_eigenvectorUnitary_diagonal_eq_sum_vecMulVec hH.isHermitian]
    have hdiag_rho : Matrix.diagonal (fun _ : Fin n ↦ ρ) = ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag_rho, map_smul, map_one]
  rw [hreidx, Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_add_distrib,
    ← Finset.sum_filter, htail]

/-- Scaled-eigenvector outer-product representation:
when `ρ ≤ λ_k` for all `k < q`, with $\tilde{v}_k = \sqrt{\lambda_k - \rho}\,v_k$,
$\hat{H}(\rho, q) = \sum_{k < q} \tilde{v}_k \tilde{v}_k^{\top} + \rho I$. -/
theorem spectralTruncApprox_eq_sum_scaled {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    (hρ : ∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < q → ρ ≤ hH.isHermitian.eigenvalues₀ k) :
    spectralTruncApprox H hH ρ q =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin n)) ↦ (k : ℕ) < q),
        Matrix.vecMulVec
          (Real.sqrt (hH.isHermitian.eigenvalues₀ k - ρ) •
            hH.isHermitian.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k))
          (Real.sqrt (hH.isHermitian.eigenvalues₀ k - ρ) •
            hH.isHermitian.eigenvectorBasis
              (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k))) +
        ρ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [spectralTruncApprox_eq_sum_outer]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  rw [WithLp.ofLp_smul, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul,
    Real.mul_self_sqrt (sub_nonneg.mpr (hρ k hk.2))]

/-- Exact action of `spectralTruncApprox H hH ρ q` on the `k`-th orthonormal eigenvector `v_k`. -/
theorem spectralTruncApprox_mulVec_eigenvector {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ) (k : Fin (Fintype.card (Fin n))) :
    spectralTruncApprox H hH ρ q *ᵥ
        (hH.isHermitian.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)) =
      (if (k : ℕ) < q then hH.isHermitian.eigenvalues₀ k else ρ) •
        (hH.isHermitian.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)) := by
  let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k
  set d : Fin n → ℝ := fun m ↦
    if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm m : ℕ) < q then
      hH.isHermitian.eigenvalues m
    else ρ
  have hsingle : Pi.single j (d j) = d j • Pi.single j (1 : ℝ) := by
    ext i; by_cases hij : i = j <;> simp [hij]
  rw [spectralTruncApprox_def, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hH.isHermitian.star_eigenvectorUnitary_mulVec j,
    Matrix.diagonal_mulVec_single, mul_one, hsingle, Matrix.mulVec_smul,
    hH.isHermitian.eigenvectorUnitary_mulVec j]
  simp only [d, j, Equiv.symm_apply_apply, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]

/-- Exact spectral formula for the inverse `(spectralTruncApprox H hH ρ q)⁻¹` when `0 < ρ`. -/
theorem spectralTruncApprox_inv {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    (spectralTruncApprox H hH ρ q)⁻¹ =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < q
          then (hH.isHermitian.eigenvalues j)⁻¹ else ρ⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [spectralTruncApprox_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hdiag : Matrix.diagonal (fun j : Fin n ↦
        (if (e.symm j : ℕ) < q then hH.isHermitian.eigenvalues j else ρ) *
        (if (e.symm j : ℕ) < q then (hH.isHermitian.eigenvalues j)⁻¹ else ρ⁻¹)) =
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : (e.symm i : ℕ) < q
      · simp [e, hi, (hH.eigenvalues_pos i).ne']
      · simp [e, hi, hρ.ne']
    · simp [hij]
  rw [hdiag, map_one]

/-- Exact spectral diagonalization of `(spectralTruncApprox H hH ρ q)⁻¹ * H`. -/
theorem spectralTruncApprox_inv_mul_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    (spectralTruncApprox H hH ρ q)⁻¹ * H =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < q
          then 1 else hH.isHermitian.eigenvalues j / ρ) := by
  rw [spectralTruncApprox_inv H hH hρ q]
  conv_lhs => rhs; rw [hH.isHermitian.spectral_theorem]
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  congr 1; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : (e.symm i : ℕ) < q
    · simp [e, hi, (hH.eigenvalues_pos i).ne']
    · simp [e, hi, div_eq_inv_mul]
  · simp [hij]

/-- Exact spectral diagonalization of `1 - η • (spectralTruncApprox H hH ρ q)⁻¹ * H`. -/
theorem one_sub_smul_spectralTruncApprox_inv_mul_self {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) (q : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm j : ℕ) < q
          then 1 - η else 1 - η * (hH.isHermitian.eigenvalues j / ρ)) := by
  rw [smul_mul_assoc, spectralTruncApprox_inv_mul_self H hH hρ q]
  nth_rw 1 [← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
    hH.isHermitian.eigenvectorUnitary)]
  rw [← map_smul, ← map_sub]
  congr 1; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hi : (e.symm i : ℕ) < q <;> simp [e, hi]
  · simp [hij]

private lemma l2_opNorm_conjStarAlgAut_diagonal {n : ℕ}
    (u : Matrix.unitaryGroup (Fin n) ℝ) (d : Fin n → ℝ) :
    ‖Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u (Matrix.diagonal d)‖ =
      ‖fun k : Fin (Fintype.card (Fin n)) ↦
        d (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) k)‖ := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ by
      simpa [e] using
        norm_le_pi_norm (fun k : Fin (Fintype.card (Fin n)) ↦ d (e k)) (e.symm j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k ↦ norm_le_pi_norm d (e k))

/-- Exact Euclidean operator norm of `1 - η • (spectralTruncApprox H hH ρ q)⁻¹ * H`. -/
theorem l2_opNorm_one_sub_smul_inv_mul_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) (q : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖ =
      ‖fun k : Fin (Fintype.card (Fin n)) ↦
        if (k : ℕ) < q then 1 - η else 1 - η * (hH.isHermitian.eigenvalues₀ k / ρ)‖ := by
  rw [one_sub_smul_spectralTruncApprox_inv_mul_self H hH hρ η q, l2_opNorm_conjStarAlgAut_diagonal]
  congr 1; ext k
  simp only [Equiv.symm_apply_apply, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]

/-- Characterization of `‖1 - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖ ≤ r` for `0 ≤ r` via
the explicit diagonal eigenvalues. -/
theorem l2_opNorm_one_sub_smul_inv_mul_self_le_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (η : ℝ) (q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖ ≤ r ↔
      ∀ k : Fin (Fintype.card (Fin n)),
        |if (k : ℕ) < q then 1 - η else 1 - η * (hH.isHermitian.eigenvalues₀ k / ρ)| ≤ r := by
  rw [l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

/-- Each diagonal eigenvalue `|if k < q then 1 - η else 1 - η * (λ_k / ρ)|` is bounded by
`‖1 - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖`. -/
theorem abs_diag_le_l2_opNorm_one_sub_smul_inv_mul_self {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ)
    (η : ℝ) (q : ℕ) (k : Fin (Fintype.card (Fin n))) :
    |if (k : ℕ) < q then 1 - η else 1 - η * (hH.isHermitian.eigenvalues₀ k / ρ)| ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - η • (spectralTruncApprox H hH ρ q)⁻¹ * H‖ := by
  rw [l2_opNorm_one_sub_smul_inv_mul_self H hH hρ η q]
  simpa only [Real.norm_eq_abs] using
    norm_le_pi_norm (fun j : Fin (Fintype.card (Fin n)) ↦
      if (j : ℕ) < q then 1 - η else 1 - η * (hH.isHermitian.eigenvalues₀ j / ρ)) k

/-- Unit-stepsize (`η = 1`) Euclidean operator norm of
`1 - (spectralTruncApprox H hH ρ q)⁻¹ * H`. -/
theorem l2_opNorm_one_sub_inv_mul_self {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (spectralTruncApprox H hH ρ q)⁻¹ * H‖ =
      ‖fun k : Fin (Fintype.card (Fin n)) ↦
        if (k : ℕ) < q then (0 : ℝ) else 1 - hH.isHermitian.eigenvalues₀ k / ρ‖ := by
  simpa using l2_opNorm_one_sub_smul_inv_mul_self H hH hρ 1 q

/-- Unit-stepsize (`η = 1`) operator-norm bound `‖1 - (spectralTruncApprox H hH ρ q)⁻¹ * H‖ ≤ r`
for `0 ≤ r` in terms of the tail eigenvalues `q ≤ k`. -/
theorem l2_opNorm_one_sub_inv_mul_self_le_iff {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ‖(1 : Matrix (Fin n) (Fin n) ℝ) - (spectralTruncApprox H hH ρ q)⁻¹ * H‖ ≤ r ↔
      ∀ k : Fin (Fintype.card (Fin n)), q ≤ (k : ℕ) →
        |1 - hH.isHermitian.eigenvalues₀ k / ρ| ≤ r := by
  rw [l2_opNorm_one_sub_inv_mul_self H hH hρ q, pi_norm_le_iff_of_nonneg hr]
  refine ⟨fun h k hk ↦ ?_, fun h k ↦ ?_⟩
  · simpa [Nat.not_lt.mpr hk] using h k
  · by_cases hk : (k : ℕ) < q
    · simpa [hk] using hr
    · simpa [hk] using h k (Nat.le_of_not_lt hk)

/-! ### Loewner Order Sandwiches and Operator-Norm Error Bounds -/

private lemma conjStarAlgAut_diagonal_le_iff {n : ℕ}
    (u : Matrix.unitaryGroup (Fin n) ℝ) (d₁ d₂ : Fin n → ℝ) :
    Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u (Matrix.diagonal d₁) ≤
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u (Matrix.diagonal d₂) ↔
      ∀ j : Fin n, d₁ j ≤ d₂ j := by
  rw [Matrix.le_iff, ← map_sub, Unitary.conjStarAlgAut_apply,
    (Unitary.isUnit_coe).posSemidef_star_right_conjugate_iff]
  have hdiag : Matrix.diagonal d₂ - Matrix.diagonal d₁ = Matrix.diagonal (fun j ↦ d₂ j - d₁ j) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  simp only [sub_nonneg]

private lemma smul_one_eq_conjStarAlgAut_diagonal {n : ℕ}
    (u : Matrix.unitaryGroup (Fin n) ℝ) (r : ℝ) :
    r • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u (Matrix.diagonal fun _ ↦ r) := by
  have hdiag : Matrix.diagonal (fun _ : Fin n ↦ r) = r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_smul, map_one]

/-- Loewner lower bound `ρ • 1 ≤ spectralTruncApprox H hH ρ q` when `ρ` is bounded above by all
retained head eigenvalues `λ_k` (`k < q`). Covers both `ρ = λ_q` and `ρ = (λ_q + λ_{n-1}) / 2`. -/
theorem smul_le_spectralTruncApprox_of_head {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    (hρ : ∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < q → ρ ≤ hH.isHermitian.eigenvalues₀ k) :
    ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ spectralTruncApprox H hH ρ q := by
  rw [spectralTruncApprox_def,
    smul_one_eq_conjStarAlgAut_diagonal hH.isHermitian.eigenvectorUnitary ρ,
    conjStarAlgAut_diagonal_le_iff]
  intro j; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  by_cases hj : (e.symm j : ℕ) < q
  · simp only [e, hj, ↓reduceIte]
    rw [← Equiv.apply_symm_apply e j, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
    exact hρ (e.symm j) hj
  · simp [e, hj]

/-- Loewner lower bound `ρ • 1 ≤ spectralTruncApprox H hH ρ q` when `q < n` and `ρ` is bounded
above by all tail eigenvalues `λ_k` (`q ≤ k`). -/
theorem smul_le_spectralTruncApprox {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) {q : ℕ} (hq : q < n)
    (hρ : ∀ k : Fin (Fintype.card (Fin n)), q ≤ (k : ℕ) → ρ ≤ hH.isHermitian.eigenvalues₀ k) :
    ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ spectralTruncApprox H hH ρ q :=
  smul_le_spectralTruncApprox_of_head H hH ρ q fun _ hk ↦
    (hρ ⟨q, by simpa using hq⟩ le_rfl).trans (hH.isHermitian.eigenvalues₀_antitone hk.le)

private lemma spectral_diagonal_le_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (d : Fin n → ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal d) ≤ H ↔ ∀ j : Fin n, d j ≤ hH.eigenvalues j) ∧
      (H ≤ Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.eigenvectorUnitary
        (Matrix.diagonal d) ↔ ∀ j : Fin n, hH.eigenvalues j ≤ d j) := by
  have hspec : H = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      hH.eigenvectorUnitary (Matrix.diagonal hH.eigenvalues) := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using hH.spectral_theorem
  refine ⟨?_, ?_⟩
  · conv_lhs => rhs; rw [hspec]
    exact conjStarAlgAut_diagonal_le_iff _ _ _
  · conv_lhs => lhs; rw [hspec]
    exact conjStarAlgAut_diagonal_le_iff _ _ _

/-- Loewner upper comparison `spectralTruncApprox H hH ρ q ≤ H` when `ρ` is bounded above by all
tail eigenvalues `λ_k` (`q ≤ k`). -/
theorem spectralTruncApprox_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    (hρ : ∀ k : Fin (Fintype.card (Fin n)), q ≤ (k : ℕ) → ρ ≤ hH.isHermitian.eigenvalues₀ k) :
    spectralTruncApprox H hH ρ q ≤ H := by
  rw [spectralTruncApprox_def, (spectral_diagonal_le_iff hH.isHermitian _).1]
  intro j; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  by_cases hj : (e.symm j : ℕ) < q
  · simp [e, hj]
  · simp only [e, hj, ↓reduceIte]
    rw [← Equiv.apply_symm_apply e j, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
    exact hρ (e.symm j) (Nat.le_of_not_lt hj)

/-- Loewner majorization `H ≤ spectralTruncApprox H hH ρ q` when `ρ` dominates all discarded tail
eigenvalues `λ_k` (`q ≤ k`, e.g., `ρ = λ_q`). -/
theorem le_spectralTruncApprox {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    (hρ : ∀ k : Fin (Fintype.card (Fin n)), q ≤ (k : ℕ) → hH.isHermitian.eigenvalues₀ k ≤ ρ) :
    H ≤ spectralTruncApprox H hH ρ q := by
  rw [spectralTruncApprox_def, (spectral_diagonal_le_iff hH.isHermitian _).2]
  intro j; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  by_cases hj : (e.symm j : ℕ) < q
  · simp [e, hj]
  · simp only [e, hj, ↓reduceIte]
    rw [← Equiv.apply_symm_apply e j, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
    exact hρ (e.symm j) (Nat.le_of_not_lt hj)

/-- Simultaneous Loewner sandwich `ρ • 1 ≤ spectralTruncApprox H hH ρ q` and
`H ≤ spectralTruncApprox H hH ρ q` when `ρ` sits between the head and tail eigenvalues. -/
theorem smul_le_spectralTruncApprox_and_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    (hhead : ∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < q → ρ ≤ hH.isHermitian.eigenvalues₀ k)
    (htail : ∀ k : Fin (Fintype.card (Fin n)), q ≤ (k : ℕ) → hH.isHermitian.eigenvalues₀ k ≤ ρ) :
    ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ spectralTruncApprox H hH ρ q ∧
      H ≤ spectralTruncApprox H hH ρ q :=
  ⟨smul_le_spectralTruncApprox_of_head H hH ρ q hhead, le_spectralTruncApprox H hH ρ q htail⟩

/-- Loewner upper bound `spectralTruncApprox H hH ρ q ≤ λ_0 • 1` when `ρ ≤ λ_0`. -/
theorem spectralTruncApprox_le_smul {n : ℕ} [NeZero n] (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) (q : ℕ)
    (hρ : ρ ≤ hH.isHermitian.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩) :
    spectralTruncApprox H hH ρ q ≤
      hH.isHermitian.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩ •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  set lam₀ := hH.isHermitian.eigenvalues₀ ⟨0, by simpa using NeZero.pos n⟩
  rw [spectralTruncApprox_def,
    smul_one_eq_conjStarAlgAut_diagonal hH.isHermitian.eigenvectorUnitary lam₀,
    conjStarAlgAut_diagonal_le_iff]
  intro j; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  by_cases hj : (e.symm j : ℕ) < q
  · simp only [e, hj, ↓reduceIte]
    rw [← Equiv.apply_symm_apply e j, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
    exact hH.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm j))
  · simpa [e, hj] using hρ

/-- Euclidean operator-norm bound `‖(spectralTruncApprox H hH ρ q)⁻¹‖ ≤ ρ⁻¹` for `0 < ρ`
when `ρ ≤ λ_k` for all retained head eigenvalues `k < q`. -/
theorem l2_opNorm_spectralTruncApprox_inv_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ)
    (hhead : ∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < q → ρ ≤ hH.isHermitian.eigenvalues₀ k) :
    ‖(spectralTruncApprox H hH ρ q)⁻¹‖ ≤ ρ⁻¹ := by
  rw [spectralTruncApprox_inv H hH hρ q, l2_opNorm_conjStarAlgAut_diagonal,
    pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hρ.le)]
  intro k
  simp only [Equiv.symm_apply_apply, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq]
  by_cases hk : (k : ℕ) < q
  · have hk_pos : 0 < hH.isHermitian.eigenvalues₀ k := lt_of_lt_of_le hρ (hhead k hk)
    simp only [hk, ↓reduceIte, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    exact inv_anti₀ hρ (hhead k hk)
  · simp [hk, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]

/-- Exact Euclidean operator-norm approximation error vanishes when `n ≤ q`. -/
theorem l2_opNorm_spectralTruncApprox_sub_of_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) {q : ℕ} (hq : n ≤ q) :
    ‖spectralTruncApprox H hH ρ q - H‖ = 0 := by
  rw [spectralTruncApprox_eq_self H hH ρ hq, sub_self, norm_zero]

/-- Exact Euclidean operator-norm approximation error
`‖spectralTruncApprox H hH ρ q - H‖ = ρ - λ_{n-1}` whenever `q < n` and
`(λ_q + λ_{n-1}) / 2 ≤ ρ` (covering both `ρ = (λ_q + λ_{n-1}) / 2` and `ρ = λ_q`). -/
theorem l2_opNorm_spectralTruncApprox_sub {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (hH : H.PosDef) (ρ : ℝ) {q : ℕ} (hq : q < n)
    (hρ : (hH.isHermitian.eigenvalues₀ ⟨q, by simpa using hq⟩ +
      hH.isHermitian.eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt (Nat.zero_lt_of_lt hq) Nat.one_pos⟩) / 2 ≤ ρ) :
    ‖spectralTruncApprox H hH ρ q - H‖ =
      ρ - hH.isHermitian.eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt (Nat.zero_lt_of_lt hq) Nat.one_pos⟩ := by
  let kq : Fin (Fintype.card (Fin n)) := ⟨q, by simpa using hq⟩
  let kn : Fin (Fintype.card (Fin n)) :=
    ⟨n - 1, by simpa using Nat.sub_lt (Nat.zero_lt_of_lt hq) Nat.one_pos⟩
  have hle_last_q : hH.isHermitian.eigenvalues₀ kn ≤ hH.isHermitian.eigenvalues₀ kq :=
    hH.isHermitian.eigenvalues₀_antitone (by rw [Fin.le_def]; dsimp [kq, kn]; omega)
  have hnonneg : 0 ≤ ρ - hH.isHermitian.eigenvalues₀ kn := by linarith
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hsub_eq : spectralTruncApprox H hH ρ q - H =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
        (Matrix.diagonal fun j ↦
          (if (e.symm j : ℕ) < q then hH.isHermitian.eigenvalues j else ρ) -
            hH.isHermitian.eigenvalues j) := by
    rw [spectralTruncApprox_def]; conv_lhs => rhs; rw [hH.isHermitian.spectral_theorem]
    rw [← map_sub]; congr 1; ext i j; by_cases hij : i = j <;> simp [e, hij]
  rw [hsub_eq, l2_opNorm_conjStarAlgAut_diagonal]
  have hdiag_norm : ‖fun k : Fin (Fintype.card (Fin n)) ↦
        (if (k : ℕ) < q then hH.isHermitian.eigenvalues₀ k else ρ) -
          hH.isHermitian.eigenvalues₀ k‖ = ρ - hH.isHermitian.eigenvalues₀ kn := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hnonneg).mpr fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; by_cases hk : (k : ℕ) < q
      · simpa [hk] using hnonneg
      · have hlt : (k : ℕ) < n := by simpa using k.isLt
        have hk_le_q := hH.isHermitian.eigenvalues₀_antitone (show kq ≤ k from Nat.le_of_not_lt hk)
        have hlast_le_k := hH.isHermitian.eigenvalues₀_antitone
          (show k ≤ kn by rw [Fin.le_def]; dsimp [kn]; omega)
        simp only [hk, ↓reduceIte, abs_le]; constructor <;> linarith
    · have hkn_not_lt : ¬ (kn : ℕ) < q := by dsimp [kn]; omega
      simpa [hkn_not_lt, Real.norm_of_nonneg hnonneg] using norm_le_pi_norm
        (fun k : Fin (Fintype.card (Fin n)) ↦
          (if (k : ℕ) < q then hH.isHermitian.eigenvalues₀ k else ρ) -
            hH.isHermitian.eigenvalues₀ k) kn
  dsimp only [e]; simpa only [Equiv.symm_apply_apply,
    Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] using hdiag_norm

end SpectralTruncApprox

/-! ### Federated Matrix Averaging and Newton-Type Update -/

section FedAvgAndNTUpdate

/-- Federated arithmetic average $\hat{H} = \frac{1}{M} \sum_{i=1}^M A_i$ of `M` local square
matrices. -/
@[expose]
noncomputable def fedAvgMatrix {M n : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ((M : ℝ)⁻¹) • ∑ i : Fin M, A i

/-- Definitional expansion of `fedAvgMatrix`. -/
theorem fedAvgMatrix_def {M n : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    fedAvgMatrix A = ((M : ℝ)⁻¹) • ∑ i : Fin M, A i := rfl

@[simp, grind =]
theorem fedAvgMatrix_apply {M n : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (j k : Fin n) : fedAvgMatrix A j k = (M : ℝ)⁻¹ * ∑ i : Fin M, A i j k := by
  simp [fedAvgMatrix_def, Matrix.sum_apply]

/-- The federated average of a constant matrix family equals that matrix. -/
@[simp]
theorem fedAvgMatrix_const {M n : ℕ} [NeZero M] (B : Matrix (Fin n) (Fin n) ℝ) :
    fedAvgMatrix (fun _ : Fin M ↦ B) = B := by
  rw [fedAvgMatrix_def, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (NeZero.natCast_ne M ℝ), one_smul]

/-- The federated average of positive-definite matrices is positive definite. -/
theorem fedAvgMatrix_posDef {M n : ℕ} [NeZero M] {A : Fin M → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i : Fin M, (A i).PosDef) : (fedAvgMatrix A).PosDef :=
  (Matrix.PosDef.finset_sum Finset.univ_nonempty fun i _ ↦ hA i).smul
    (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M)))

/-- Loewner lower bound on `fedAvgMatrix A` from per-agent scalar lower bounds `ρ i • 1 ≤ A i`. -/
theorem smul_le_fedAvgMatrix {M n : ℕ} {A : Fin M → Matrix (Fin n) (Fin n) ℝ}
    {ρ : Fin M → ℝ} (hA : ∀ i : Fin M, ρ i • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A i) :
    ((M : ℝ)⁻¹ * ∑ i : Fin M, ρ i) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ fedAvgMatrix A := by
  have hsum : (∑ i : Fin M, ρ i) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ ∑ i : Fin M, A i := by
    rw [Finset.sum_smul]; exact Finset.sum_le_sum fun i _ ↦ hA i
  rw [fedAvgMatrix_def, ← smul_smul]; exact smul_le_smul_of_nonneg_left hsum (by positivity)

/-- Loewner lower bound on `fedAvgMatrix A` from a uniform scalar lower bound `ρ • 1 ≤ A i`. -/
theorem smul_le_fedAvgMatrix_const {M n : ℕ} [NeZero M] {A : Fin M → Matrix (Fin n) (Fin n) ℝ}
    {ρ : ℝ} (hA : ∀ i : Fin M, ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A i) :
    ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ fedAvgMatrix A := by
  have h := smul_le_fedAvgMatrix hA
  rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (NeZero.natCast_ne M ℝ), one_mul] at h

/-- Loewner upper bound on `fedAvgMatrix A` from a uniform scalar upper bound `A i ≤ K • 1`. -/
theorem fedAvgMatrix_le_smul {M n : ℕ} [NeZero M] {A : Fin M → Matrix (Fin n) (Fin n) ℝ}
    {K : ℝ} (hA : ∀ i : Fin M, A i ≤ K • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    fedAvgMatrix A ≤ K • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [fedAvgMatrix_def]
  have hsum : (∑ i : Fin M, A i) ≤ (M : ℝ) • (K • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Finset.sum_le_sum fun i _ ↦ hA i).trans_eq
      (by rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ])
  have hscaled := smul_le_smul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (M : ℝ)⁻¹)
  rwa [smul_smul, inv_mul_cancel₀ (NeZero.natCast_ne M ℝ), one_smul] at hscaled

/-- Loewner upper bound on `fedAvgMatrix A` from per-agent scalar upper bounds `A i ≤ K i • 1`. -/
theorem fedAvgMatrix_le_smul_sum {M n : ℕ} {A : Fin M → Matrix (Fin n) (Fin n) ℝ}
    {K : Fin M → ℝ} (hA : ∀ i : Fin M, A i ≤ K i • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    fedAvgMatrix A ≤ ((M : ℝ)⁻¹ * ∑ i : Fin M, K i) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hsum : (∑ i : Fin M, A i) ≤ (∑ i : Fin M, K i) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Finset.sum_smul]; exact Finset.sum_le_sum fun i _ ↦ hA i
  rw [fedAvgMatrix_def, ← smul_smul]; exact smul_le_smul_of_nonneg_left hsum (by positivity)

private lemma l2_opNorm_inv_le_of_smul_one_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : 0 < r) (hB : r • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ B) : ‖B⁻¹‖ ≤ r⁻¹ := by
  have hB_pos : B.PosDef := by
    simpa only [add_sub_cancel] using
      (Matrix.PosDef.one.smul hr).add_posSemidef (Matrix.le_iff.mp hB)
  have hspec' : Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      hB_pos.isHermitian.eigenvectorUnitary
      (Matrix.diagonal hB_pos.isHermitian.eigenvalues) = B := by
    simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using
      hB_pos.isHermitian.spectral_theorem.symm
  have hle_eig : ∀ j : Fin n, r ≤ hB_pos.isHermitian.eigenvalues j := by
    refine (conjStarAlgAut_diagonal_le_iff hB_pos.isHermitian.eigenvectorUnitary _ _).mp ?_
    rw [← smul_one_eq_conjStarAlgAut_diagonal, hspec']; exact hB
  have hBinv : B⁻¹ = Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ)
      hB_pos.isHermitian.eigenvectorUnitary
      (Matrix.diagonal fun j ↦ (hB_pos.isHermitian.eigenvalues j)⁻¹) := by
    apply Matrix.inv_eq_right_inv; conv_lhs => lhs; rw [← hspec']
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun j : Fin n ↦
        hB_pos.isHermitian.eigenvalues j * (hB_pos.isHermitian.eigenvalues j)⁻¹) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [(hB_pos.eigenvalues_pos i).ne']
      · simp [hij]
    rw [h1, map_one]
  rw [hBinv, l2_opNorm_conjStarAlgAut_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hr.le)]
  intro k; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hB_pos.eigenvalues_pos (e k)).le)]
  exact inv_anti₀ hr (hle_eig (e k))

/-- Euclidean operator-norm bound `‖(fedAvgMatrix A)⁻¹‖ ≤ ((M : ℝ)⁻¹ * ∑ i, ρ i)⁻¹` from
per-agent Loewner lower bounds `ρ i • 1 ≤ A i` with positive average `0 < (M : ℝ)⁻¹ * ∑ i, ρ i`. -/
theorem l2_opNorm_fedAvgMatrix_inv_le {M n : ℕ}
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {ρ : Fin M → ℝ}
    (hρ_pos : 0 < (M : ℝ)⁻¹ * ∑ i : Fin M, ρ i)
    (hA : ∀ i : Fin M, ρ i • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A i) :
    ‖(fedAvgMatrix A)⁻¹‖ ≤ ((M : ℝ)⁻¹ * ∑ i : Fin M, ρ i)⁻¹ :=
  l2_opNorm_inv_le_of_smul_one_le hρ_pos (smul_le_fedAvgMatrix hA)

/-- Euclidean operator-norm bound `‖(fedAvgMatrix A)⁻¹‖ ≤ ρ⁻¹` from uniform Loewner lower bounds
`ρ • 1 ≤ A i` with `0 < ρ`. -/
theorem l2_opNorm_fedAvgMatrix_inv_le_const {M n : ℕ} [NeZero M]
    {A : Fin M → Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hA : ∀ i : Fin M, ρ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A i) : ‖(fedAvgMatrix A)⁻¹‖ ≤ ρ⁻¹ :=
  l2_opNorm_inv_le_of_smul_one_le hρ (smul_le_fedAvgMatrix_const hA)

/-- Triangle-inequality Euclidean operator-norm bound on the difference of two federated matrix
averages: `‖fedAvgMatrix A - fedAvgMatrix B‖ ≤ (M : ℝ)⁻¹ * ∑ i, ‖A i - B i‖`. -/
theorem l2_opNorm_fedAvgMatrix_sub_le {M n : ℕ} (A B : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    ‖fedAvgMatrix A - fedAvgMatrix B‖ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖A i - B i‖ := by
  rw [fedAvgMatrix_def, fedAvgMatrix_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ fun i ↦ A i - B i) (by positivity)

/-- Euclidean operator-norm bound comparing `fedAvgMatrix A` to a fixed matrix `B`:
`‖fedAvgMatrix A - B‖ ≤ (M : ℝ)⁻¹ * ∑ i, ‖A i - B‖`. -/
theorem l2_opNorm_fedAvgMatrix_sub_const_le {M n : ℕ} [NeZero M]
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖fedAvgMatrix A - B‖ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M, ‖A i - B‖ := by
  simpa only [fedAvgMatrix_const] using l2_opNorm_fedAvgMatrix_sub_le A (fun _ ↦ B)

/-- Newton-type parameter update $\theta^{+} = \theta - \eta \hat{H}^{-1} \nabla f(\theta)$. -/
@[expose]
noncomputable def ntUpdate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Hhat : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := θ - η • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient f θ).ofLp)

/-- Definitional expansion of `ntUpdate`. -/
theorem ntUpdate_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (Hhat : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    ntUpdate f Hhat η θ = θ - η • WithLp.toLp 2 (Hhat⁻¹ *ᵥ (gradient f θ).ofLp) := rfl

@[simp, grind =]
theorem ntUpdate_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Hhat : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ntUpdate f Hhat η θ i = θ i - η * (Hhat⁻¹ *ᵥ (gradient f θ).ofLp) i := by simp [ntUpdate_def]

/-- Coordinate vector `ofLp` of `ntUpdate`. -/
theorem ntUpdate_ofLp {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (Hhat : Matrix (Fin n) (Fin n) ℝ)
    (η : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    (ntUpdate f Hhat η θ).ofLp = θ.ofLp - η • (Hhat⁻¹ *ᵥ (gradient f θ).ofLp) := by
  simp [ntUpdate_def]

/-- Discrete-time error transition identity: when
$\nabla f(\theta) = H (\theta - \theta^*)$, one step of `ntUpdate` satisfies
$\mathrm{ntUpdate}\,f\,\hat{H}\,\eta\,\theta - \theta^* =
  (I - \eta \hat{H}^{-1} H)(\theta - \theta^*)$. -/
theorem ntUpdate_quadratic_sub {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Hhat H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (θ θStar : EuclideanSpace ℝ (Fin n))
    (hgrad : gradient f θ = WithLp.toLp 2 (H *ᵥ (θ - θStar).ofLp)) :
    ntUpdate f Hhat η θ - θStar = WithLp.toLp 2 ((1 - η • Hhat⁻¹ * H) *ᵥ (θ - θStar).ofLp) := by
  rw [ntUpdate_def, hgrad]; apply WithLp.ofLp_injective 2
  simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Euclidean norm contraction bound for one step of `ntUpdate` under the linear gradient law
$\nabla f(\theta) = H (\theta - \theta^*)$. -/
theorem norm_ntUpdate_quadratic_sub_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Hhat H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (θ θStar : EuclideanSpace ℝ (Fin n))
    (hgrad : gradient f θ = WithLp.toLp 2 (H *ᵥ (θ - θStar).ofLp)) :
    ‖ntUpdate f Hhat η θ - θStar‖ ≤
      ‖(1 : Matrix (Fin n) (Fin n) ℝ) - η • Hhat⁻¹ * H‖ * ‖θ - θStar‖ := by
  rw [ntUpdate_quadratic_sub f Hhat H η θ θStar hgrad]
  exact ((1 : Matrix (Fin n) (Fin n) ℝ) - η • Hhat⁻¹ * H).l2_opNorm_mulVec (θ - θStar)

end FedAvgAndNTUpdate

/-! ### Non-Diagonal 2 × 2 Intended-Domain Witness -/

section WitnessFinTwo

/-- Explicit non-diagonal symmetric positive-definite `2 × 2` witness matrix
$W = \begin{pmatrix} 5 & 2 \\ 2 & 2 \end{pmatrix}$ with eigenvalues `6` and `1`. -/
@[expose]
def witnessMat2D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 2]]

/-- Definitional expansion of `witnessMat2D`. -/
theorem witnessMat2D_def : witnessMat2D = Matrix.of ![![5, 2], ![2, 2]] := rfl

@[simp, grind =]
theorem witnessMat2D_apply (i j : Fin 2) :
    witnessMat2D i j = (![![5, 2], ![2, 2]] : Fin 2 → Fin 2 → ℝ) i j := rfl

/-- `witnessMat2D` has nonzero off-diagonal entry `2`. -/
theorem witnessMat2D_offDiag_ne_zero : witnessMat2D 0 1 ≠ 0 := by norm_num [witnessMat2D_apply]

/-- `witnessMat2D` is symmetric. -/
theorem witnessMat2D_isSymm :
    witnessMat2D.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMat2D_apply]

/-- `witnessMat2D` is Hermitian. -/
theorem witnessMat2D_isHermitian :
    witnessMat2D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr witnessMat2D_isSymm

/-- `witnessMat2D` is positive definite, since
$x^{\top} W x = (2 x_0 + x_1)^2 + x_0^2 + x_1^2 > 0$ for all $x \neq 0$. -/
theorem witnessMat2D_posDef : witnessMat2D.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos witnessMat2D_isHermitian fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (witnessMat2D *ᵥ x) = (2 * x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessMat2D_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]; ring
  rw [hquad]
  by_contra! hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])

private lemma fin_card_fin_two_cases (k : Fin (Fintype.card (Fin 2))) :
    k = ⟨0, by simp⟩ ∨ k = ⟨1, by simp⟩ := by
  rcases k with ⟨v, hv⟩; have hv2 : v < 2 := (Fintype.card_fin 2).symm ▸ hv
  obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma witnessMat2D_eigenvalues₀_pair :
    witnessMat2D_posDef.isHermitian.eigenvalues₀ ⟨0, by simp⟩ = 6 ∧
      witnessMat2D_posDef.isHermitian.eigenvalues₀ ⟨1, by simp⟩ = 1 := by
  let hW := witnessMat2D_posDef.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩
  let k₁ : Fin (Fintype.card (Fin 2)) := ⟨1, by simp⟩
  have huniv : (Finset.univ : Finset (Fin 2)) = {e k₀, e k₁} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases fin_card_fin_two_cases (e.symm j) with h | h
    · exact Or.inl ((e.apply_symm_apply j).symm.trans (congrArg e h))
    · exact Or.inr ((e.apply_symm_apply j).symm.trans (congrArg e h))
  have hne : e k₀ ≠ e k₁ := fun h ↦ by
    have h' := congrArg (fun x : Fin (Fintype.card (Fin 2)) ↦ (x : ℕ)) (e.injective h)
    simp [k₀, k₁] at h'
  have htrace_eq : hW.eigenvalues₀ k₀ + hW.eigenvalues₀ k₁ = 7 := by
    have ht := hW.trace_eq_sum_eigenvalues
    rw [huniv, Finset.sum_pair hne, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at ht
    exact ht.symm.trans (by norm_num [Matrix.trace, Fin.sum_univ_two, witnessMat2D_apply])
  have hdet_eq : hW.eigenvalues₀ k₀ * hW.eigenvalues₀ k₁ = 6 := by
    have hd := hW.det_eq_prod_eigenvalues
    rw [huniv, Finset.prod_pair hne, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq] at hd
    exact hd.symm.trans (by norm_num [Matrix.det_fin_two, witnessMat2D_apply])
  have hanti : hW.eigenvalues₀ k₁ ≤ hW.eigenvalues₀ k₀ :=
    hW.eigenvalues₀_antitone (by rw [Fin.le_def]; simp [k₀, k₁])
  rcases mul_eq_zero.mp (show (hW.eigenvalues₀ k₀ - 6) * (hW.eigenvalues₀ k₀ - 1) = 0 by nlinarith)
    with h6 | h1
  · exact ⟨sub_eq_zero.mp h6, by linarith [sub_eq_zero.mp h6]⟩
  · exfalso; linarith [sub_eq_zero.mp h1]

/-- Largest eigenvalue of `witnessMat2D` is `6`. -/
theorem witnessMat2D_eigenvalues₀_zero :
    witnessMat2D_posDef.isHermitian.eigenvalues₀ ⟨0, by simp⟩ =
      6 := witnessMat2D_eigenvalues₀_pair.1

/-- Smallest eigenvalue of `witnessMat2D` is `1`. -/
theorem witnessMat2D_eigenvalues₀_one :
    witnessMat2D_posDef.isHermitian.eigenvalues₀ ⟨1, by simp⟩ =
      1 := witnessMat2D_eigenvalues₀_pair.2

/-- At `q = 0`, `spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 0 = ρ • 1`. -/
theorem spectralTruncApprox_witnessMat2D_zero (ρ : ℝ) :
    spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 0 =
      ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := spectralTruncApprox_zero _ _ ρ

/-- At `q = 1`, `spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 1` equals
`[[(24 + ρ) / 5, (12 - 2 * ρ) / 5], [(12 - 2 * ρ) / 5, (6 + 4 * ρ) / 5]]`. -/
theorem spectralTruncApprox_witnessMat2D_one (ρ : ℝ) :
    spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 1 =
      Matrix.of ![![(24 + ρ) / 5, (12 - 2 * ρ) / 5], ![(12 - 2 * ρ) / 5, (6 + 4 * ρ) / 5]] := by
  rw [spectralTruncApprox_eq_sum_outer]
  let k₀ : Fin (Fintype.card (Fin 2)) := ⟨0, by simp⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let v₀ : EuclideanSpace ℝ (Fin 2) := witnessMat2D_posDef.isHermitian.eigenvectorBasis (e k₀)
  have hfilt : (Finset.univ.filter fun k : Fin (Fintype.card (Fin 2)) ↦ (k : ℕ) < 1) = {k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases fin_card_fin_two_cases k with rfl | rfl <;> simp [k₀]
  rw [hfilt, Finset.sum_singleton, witnessMat2D_eigenvalues₀_zero]
  have hmul : witnessMat2D *ᵥ (v₀ : Fin 2 → ℝ) = (6 : ℝ) • (v₀ : Fin 2 → ℝ) := by
    have hm := witnessMat2D_posDef.isHermitian.mulVec_eigenvectorBasis (e k₀)
    rwa [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq, witnessMat2D_eigenvalues₀_zero] at hm
  have hrow0 : v₀ 0 = 2 * v₀ 1 := by
    have h0 := congrFun hmul 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessMat2D_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Pi.smul_apply, smul_eq_mul] at h0
    linarith
  have hnorm : ‖v₀‖ = 1 := witnessMat2D_posDef.isHermitian.eigenvectorBasis.norm_eq_one (e k₀)
  have hsq1 : v₀ 1 ^ 2 = 1 / 5 := by
    have hnsq : ‖v₀‖ ^ 2 = v₀ 0 ^ 2 + v₀ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hnorm, one_pow, hrow0] at hnsq; ring_nf at hnsq; linarith
  have hvv : Matrix.vecMulVec (v₀ : Fin 2 → ℝ) v₀ =
      Matrix.of ![![4 / 5, 2 / 5], ![2 / 5, 1 / 5]] := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [Matrix.vecMulVec_apply] <;>
      (try rw [hrow0]) <;> nlinarith [hsq1]
  change (6 - ρ) • Matrix.vecMulVec (v₀ : Fin 2 → ℝ) v₀ + ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [hvv]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- At `q = 1` and `ρ = 6`, `spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 = 6 • 1`. -/
theorem spectralTruncApprox_witnessMat2D_one_six :
    spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 =
      (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [spectralTruncApprox_witnessMat2D_one]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- At `q = 1` and `ρ = 1`,
`spectralTruncApprox witnessMat2D witnessMat2D_posDef 1 1 = witnessMat2D`. -/
theorem spectralTruncApprox_witnessMat2D_one_one :
    spectralTruncApprox witnessMat2D witnessMat2D_posDef 1 1 = witnessMat2D := by
  rw [spectralTruncApprox_witnessMat2D_one]; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [witnessMat2D_apply]

/-- At `q = 2`, `spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 2 = witnessMat2D`. -/
theorem spectralTruncApprox_witnessMat2D_two (ρ : ℝ) :
    spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 2 =
      witnessMat2D := spectralTruncApprox_eq_self _ _ ρ le_rfl

/-- Loewner majorization
`witnessMat2D ≤ spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1`. -/
theorem witnessMat2D_le_spectralTruncApprox_six_one :
    witnessMat2D ≤ spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 := by
  refine le_spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 fun k hk ↦ ?_
  rcases fin_card_fin_two_cases k with rfl | rfl
  · exact absurd hk (by decide)
  · rw [witnessMat2D_eigenvalues₀_one]; norm_num

/-- Loewner lower bound `6 • 1 ≤ spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1`. -/
theorem smul_le_spectralTruncApprox_witnessMat2D_six_one :
    (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 := by
  refine smul_le_spectralTruncApprox_of_head witnessMat2D witnessMat2D_posDef 6 1 fun k hk ↦ ?_
  rcases fin_card_fin_two_cases k with rfl | rfl
  · rw [witnessMat2D_eigenvalues₀_zero]
  · exact absurd hk (by decide)

/-- Loewner upper bound `spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 ≤ 6 • 1`. -/
theorem spectralTruncApprox_witnessMat2D_six_one_le_smul :
    spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 ≤
      (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := spectralTruncApprox_le_smul witnessMat2D witnessMat2D_posDef 6 1
    (by rw [witnessMat2D_eigenvalues₀_zero])
  rwa [witnessMat2D_eigenvalues₀_zero] at h

/-- Midpoint Loewner lower bound `(7 / 2) • 1 ≤ spectralTruncApprox witnessMat2D _ (7 / 2) 0`. -/
theorem smul_le_spectralTruncApprox_witnessMat2D_midpoint :
    (7 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      spectralTruncApprox witnessMat2D witnessMat2D_posDef (7 / 2) 0 :=
  smul_le_spectralTruncApprox_of_head witnessMat2D witnessMat2D_posDef (7 / 2) 0
    fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- Exact Euclidean operator-norm error on `witnessMat2D` at `ρ = 6, q = 1`:
`‖spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 - witnessMat2D‖ = 5`. -/
theorem l2_opNorm_spectralTruncApprox_witnessMat2D_six_one_sub :
    ‖spectralTruncApprox witnessMat2D witnessMat2D_posDef 6 1 - witnessMat2D‖ = 5 := by
  have hsub := l2_opNorm_spectralTruncApprox_sub witnessMat2D witnessMat2D_posDef 6 (q := 1)
    (by decide) (by rw [witnessMat2D_eigenvalues₀_one]; norm_num)
  linarith [witnessMat2D_eigenvalues₀_one]

/-- Exact Euclidean operator-norm error on `witnessMat2D` at midpoint `ρ = 7 / 2, q = 0`:
`‖spectralTruncApprox witnessMat2D witnessMat2D_posDef (7 / 2) 0 - witnessMat2D‖ = 5 / 2`. -/
theorem l2_opNorm_spectralTruncApprox_witnessMat2D_midpoint_zero_sub :
    ‖spectralTruncApprox witnessMat2D witnessMat2D_posDef (7 / 2) 0 - witnessMat2D‖ = 5 / 2 := by
  have hsub := l2_opNorm_spectralTruncApprox_sub witnessMat2D witnessMat2D_posDef (7 / 2) (q := 0)
    (by decide) (by rw [witnessMat2D_eigenvalues₀_zero, witnessMat2D_eigenvalues₀_one]; norm_num)
  linarith [witnessMat2D_eigenvalues₀_one]

/-- Exact Euclidean operator-norm error on `witnessMat2D` at `q = 2` vanishes for every `ρ`. -/
theorem l2_opNorm_spectralTruncApprox_witnessMat2D_two_sub (ρ : ℝ) :
    ‖spectralTruncApprox witnessMat2D witnessMat2D_posDef ρ 2 - witnessMat2D‖ =
      0 := l2_opNorm_spectralTruncApprox_sub_of_le _ _ ρ le_rfl

end WitnessFinTwo

end Papers.arxiv_2202_05800
