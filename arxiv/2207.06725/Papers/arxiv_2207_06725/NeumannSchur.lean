module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Zamolo, Davide Miotti, Enrico
   Nobile, "Accurate Stabilization Techniques for RBF-FD Meshless Discretizations with Neumann
   Boundary Conditions", arXiv:2207.06725 (v1), https://arxiv.org/abs/2207.06725v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2207_06725.DMatrix

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Order.IntermediateValue

/-!
# Neumann Boundary Schur Complements, Optimal Directions, and Polynomial Augmentation

Schur-complement determinant factorizations, cofactor and cardinal-function optimal-direction
identities, topological existence of singular boundary normals, extrapolation-residual
representations, and exact polynomial-augmentation Schur-complement differences for RBF-FD
stencils with Neumann boundary conditions.

## Main declarations

- Single-boundary-node bare RBF: `oneBoundaryMatrix`, `oneBoundaryCofactor`, `oneBoundaryWeight`,
  `oneBoundaryOptimalVec`, `oneBoundarySchur`, `internalRBFInterpolant`,
  `oneBoundaryCofactor_eq_signed_minor`, `det_oneBoundaryMatrix_eq_sum_cofactor`,
  `det_oneBoundaryMatrix_eq_inner`, `det_oneBoundaryMatrix_le_norm`,
  `exists_unitNormal_det_oneBoundaryMatrix_eq_zero`, `oneBoundarySchur_eq_transpose`,
  `det_oneBoundaryMatrix_eq_det_mul_schur`, `oneBoundaryCofactor_eq_neg_det_mul_cardinal`,
  `oneBoundaryOptimalVec_eq_schur`, `oneBoundarySchur_eq_extrapolation_residual`.
- Multiple-boundary-node bare RBF: `revBoundaryBlock`, `revBoundaryInternalBlock`,
  `det_rbfBCMatrix_eq_det_mul_det_schur`, `rbfSchurComplement_eq_neg_rev_extrapolation`,
  `rbfSchurComplement_eq_cardinal`, `det_rbfSchurComplement_fin_one_eq_inner`,
  `oneBoundaryOptimalVec_eq_det_smul_boundaryGradDiff`, `exists_vec_det_rbfBCMatrix_eq_inner`.
- Polynomial augmentation: `augInternalMatrix`, `augIBBlock`, `augBIBlock`,
  `rearrangedInterpMatrix`, `interpReindexEquiv`, `polyWBB`, `polyAugSchurComplement`,
  `polyMomentGramInv`, `polyValResidual`, `polyDerivResidual`, `polyBlockK2`, `polyBlockK1`,
  `polySchurDiff`, `rearrangedInterpMatrix_eq_reindex`,
  `det_interpMatrix_eq_det_augInternal_mul_det_schur`, `augInternalMatrix_mul_fromRows_polyBlock`,
  `polyWBB_eq_sub_polySchurDiff`, `polyAugSchurComplement_sub_rbfSchurComplement`.

## Source correspondence

From `arXiv:2207.06725v1` (`sections/Neumann.tex`):
`\label{eq:InterpM_pureRBF_OneBoundaryNode}`, and `\label{eq:DeltaW_wpoly_end}`.

## Formalization Notes

None in this module.
-/

public noncomputable section

namespace Papers.arxiv_2207_06725

open Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Bare RBF with One Boundary Node -/

section OneBoundaryMatrix
variable {d : ℕ} {ιI : Type*}

/-- Bare RBF-BC interpolation matrix `M(n)` for internal nodes `xI` and one boundary node `xB0`
with normal vector `n`. -/
def oneBoundaryMatrix (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 n : EuclideanSpace ℝ (Fin d)) : Matrix (ιI ⊕ Fin 1) (ιI ⊕ Fin 1) ℝ :=
  rbfBCMatrix Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n)

theorem oneBoundaryMatrix_def (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 n : EuclideanSpace ℝ (Fin d)) :
    oneBoundaryMatrix Φ xI xB0 n = rbfBCMatrix Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n) := by
  rfl

/-- Under `Φ'(0) = 0`, `oneBoundaryMatrix` splits as `fromBlocks φ_II φ_IB ∂φ_BI 0`. -/
theorem oneBoundaryMatrix_eq_fromBlocks {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    oneBoundaryMatrix Φ xI xB0 n =
      Matrix.fromBlocks (rbfInternalBlock Φ xI)
        (rbfInternalBoundaryBlock Φ xI (fun _ : Fin 1 ↦ xB0))
        (rbfBoundaryInternalBlock Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n)) 0 := by
  rw [oneBoundaryMatrix_def, rbfBCMatrix_def]
  congr 1; ext k l; rw [Fin.eq_zero k, Fin.eq_zero l]; exact rbfBoundaryBlock_diag hΦ0 _ _ 0

private lemma updateRow_oneBoundaryMatrix_inr [DecidableEq ιI] (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d))
    (u : ιI ⊕ Fin 1 → ℝ) :
    (oneBoundaryMatrix Φ xI xB0 n).updateRow (Sum.inr 0) u =
      (oneBoundaryMatrix Φ xI xB0 0).updateRow (Sum.inr 0) u := by
  ext r c; rcases r with i | k
  · rcases c with j | m <;> simp [oneBoundaryMatrix_def, rbfBCMatrix_def]
  · rw [Fin.eq_zero k]; simp
end OneBoundaryMatrix

section OneBoundaryFintype
variable {d : ℕ} {ιI : Type*} [Fintype ιI] [DecidableEq ιI]

/-- Cofactor `C_{m, j}` of entry `(Sum.inr 0, Sum.inl j)` in `oneBoundaryMatrix`, independent of
the normal vector `n`. -/
def oneBoundaryCofactor (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) (j : ιI) : ℝ :=
  ((oneBoundaryMatrix Φ xI xB0 0).updateRow (Sum.inr 0) (Pi.single (Sum.inl j) 1)).det

theorem oneBoundaryCofactor_def (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) (j : ιI) :
    oneBoundaryCofactor Φ xI xB0 j =
      ((oneBoundaryMatrix Φ xI xB0 0).updateRow (Sum.inr 0) (Pi.single (Sum.inl j) 1)).det := by
  rfl

/-- Last-row cofactor expansion `det(M) = ∑ j, C_{m, j} ∂φ_j(x_m)` under `Φ'(0) = 0`. -/
theorem det_oneBoundaryMatrix_eq_sum_cofactor {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    (oneBoundaryMatrix Φ xI xB0 n).det =
      ∑ j : ιI, oneBoundaryCofactor Φ xI xB0 j * normalDeriv (radialBasis Φ (xI j)) xB0 n := by
  rw [Matrix.det_eq_sum_mul_adjugate_row (oneBoundaryMatrix Φ xI xB0 n) (Sum.inr 0),
    Fintype.sum_sum_type]
  have hright : ∑ k : Fin 1, oneBoundaryMatrix Φ xI xB0 n (Sum.inr 0) (Sum.inr k) *
      (oneBoundaryMatrix Φ xI xB0 n).adjugate (Sum.inr k) (Sum.inr 0) = 0 := by
    rw [Fin.sum_univ_one]
    simp [oneBoundaryMatrix_def, rbfBCMatrix_def, normalDeriv_radialBasis_self hΦ0]
  rw [hright, add_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.adjugate_apply, updateRow_oneBoundaryMatrix_inr, ← oneBoundaryCofactor_def, mul_comm]
  simp [oneBoundaryMatrix_def, rbfBCMatrix_def]

/-- Scalar weight `w_{j, m} = C_{m, j} Φ'(‖x_m - x_j‖)` in `oneBoundaryOptimalVec`. -/
def oneBoundaryWeight (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) (j : ιI) : ℝ :=
  oneBoundaryCofactor Φ xI xB0 j * deriv Φ ‖xB0 - xI j‖

theorem oneBoundaryWeight_def (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) (j : ιI) :
    oneBoundaryWeight Φ xI xB0 j = oneBoundaryCofactor Φ xI xB0 j * deriv Φ ‖xB0 - xI j‖ := by rfl

/-- Optimal normal vector `v = ∑ j, w_{j, m} • unitDir (xI j) xB0` for a single boundary node. -/
def oneBoundaryOptimalVec (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : ιI, oneBoundaryWeight Φ xI xB0 j • unitDir (xI j) xB0

theorem oneBoundaryOptimalVec_def (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) :
    oneBoundaryOptimalVec Φ xI xB0 = ∑ j : ιI, oneBoundaryWeight Φ xI xB0 j • unitDir (xI j) xB0 :=
  by rfl

/-- Dot-product formula `det(M(n)) = ⟪v, n⟫_ℝ` for a single boundary node. -/
theorem det_oneBoundaryMatrix_eq_inner {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    (oneBoundaryMatrix Φ xI xB0 n).det = ⟪oneBoundaryOptimalVec Φ xI xB0, n⟫_ℝ := by
  rw [det_oneBoundaryMatrix_eq_sum_cofactor hΦ0, oneBoundaryOptimalVec_def, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, oneBoundaryWeight_def,
    normalDeriv_radialBasis_eq hΦ0 hΦ, mul_assoc]

/-- Singularity of `M(n)` is equivalent to orthogonality `⟪v, n⟫_ℝ = 0`. -/
theorem det_oneBoundaryMatrix_eq_zero_iff_ortho {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    (oneBoundaryMatrix Φ xI xB0 n).det = 0 ↔ ⟪oneBoundaryOptimalVec Φ xI xB0, n⟫_ℝ = 0 := by
  rw [det_oneBoundaryMatrix_eq_inner hΦ0 hΦ]

/-- `det(M(n)) = 0` for all normal vectors `n` iff the optimal direction vector `v` vanishes. -/
theorem forall_det_oneBoundaryMatrix_eq_zero_iff {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 : EuclideanSpace ℝ (Fin d)) :
    (∀ n : EuclideanSpace ℝ (Fin d), (oneBoundaryMatrix Φ xI xB0 n).det = 0) ↔
      oneBoundaryOptimalVec Φ xI xB0 = 0 := by
  simp_rw [det_oneBoundaryMatrix_eq_inner hΦ0 hΦ]
  exact ⟨fun h ↦ inner_self_eq_zero.mp (h _), fun h n ↦ by simp [h]⟩

/-- Cauchy--Schwarz bound `det(M(n)) ≤ ‖v‖` for every unit normal `‖n‖ = 1`. -/
theorem det_oneBoundaryMatrix_le_norm {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 : EuclideanSpace ℝ (Fin d))
    {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) :
    (oneBoundaryMatrix Φ xI xB0 n).det ≤ ‖oneBoundaryOptimalVec Φ xI xB0‖ := by
  rw [det_oneBoundaryMatrix_eq_inner hΦ0 hΦ]
  exact (real_inner_le_norm _ _).trans_eq (by rw [hn, mul_one])

/-- When `v ≠ 0`, `‖v‖⁻¹ • v` maximizes `det(M(n))` on the unit sphere with value `‖v‖` and
`-(‖v‖⁻¹ • v)` minimizes `det(M(n))` with value `-‖v‖`. -/
theorem det_oneBoundaryMatrix_optimalDir {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 : EuclideanSpace ℝ (Fin d))
    (hv : oneBoundaryOptimalVec Φ xI xB0 ≠ 0) :
    let v := oneBoundaryOptimalVec Φ xI xB0
    ‖‖v‖⁻¹ • v‖ = 1 ∧ (oneBoundaryMatrix Φ xI xB0 (‖v‖⁻¹ • v)).det = ‖v‖ ∧
      (oneBoundaryMatrix Φ xI xB0 (-(‖v‖⁻¹ • v))).det = -‖v‖ := by
  dsimp only; set v := oneBoundaryOptimalVec Φ xI xB0
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hmax : (oneBoundaryMatrix Φ xI xB0 (‖v‖⁻¹ • v)).det = ‖v‖ := by
    rw [det_oneBoundaryMatrix_eq_inner hΦ0 hΦ, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hnorm, one_mul]
  refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm], hmax, ?_⟩
  rw [det_oneBoundaryMatrix_eq_inner hΦ0 hΦ, inner_neg_right,
    ← det_oneBoundaryMatrix_eq_inner hΦ0 hΦ, hmax]

/-- Reversing the boundary normal negates `det(M(n))`. -/
theorem det_oneBoundaryMatrix_neg (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 n : EuclideanSpace ℝ (Fin d)) :
    (oneBoundaryMatrix Φ xI xB0 (-n)).det = -(oneBoundaryMatrix Φ xI xB0 n).det := by
  have hrow : oneBoundaryMatrix Φ xI xB0 (-n) = (oneBoundaryMatrix Φ xI xB0 n).updateRow (Sum.inr 0)
        ((-1 : ℝ) • oneBoundaryMatrix Φ xI xB0 n (Sum.inr 0)) := by
    ext r c; rcases r with i | k
    · rcases c with j | l <;> simp [oneBoundaryMatrix_def, rbfBCMatrix_def]
    · rw [Fin.eq_zero k]; rcases c with j | l <;>
        simp [oneBoundaryMatrix_def, rbfBCMatrix_def, rbfBoundaryInternalBlock_apply,
          rbfBoundaryBlock_apply]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

private lemma continuous_det_oneBoundaryMatrix (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 : EuclideanSpace ℝ (Fin d)) :
    Continuous fun n : EuclideanSpace ℝ (Fin d) ↦ (oneBoundaryMatrix Φ xI xB0 n).det := by
  simp only [Matrix.det_apply, oneBoundaryMatrix_def, rbfBCMatrix_def]
  refine continuous_finsetSum Finset.univ fun σ _ ↦
    (continuous_finsetProd Finset.univ fun s _ ↦ ?_).const_smul _
  rcases σ s with i | k
  · rcases s with j | l <;> exact continuous_const
  · rcases s with j | l
    · simpa only [Matrix.fromBlocks_apply₂₁, rbfBoundaryInternalBlock_apply, normalDeriv_def] using
        (fderiv ℝ (radialBasis Φ (xI j)) xB0).continuous
    · simpa only [Matrix.fromBlocks_apply₂₂, rbfBoundaryBlock_apply, normalDeriv_def] using
        (fderiv ℝ (radialBasis Φ xB0) xB0).continuous

/-- In dimension `d ≥ 2`, preconnectedness of the unit sphere and `det(M(-n)) = -det(M(n))`
yield at least one unit normal `n` on the unit sphere with `det(M(n)) = 0`. -/
theorem exists_unitNormal_det_oneBoundaryMatrix_eq_zero (hd : 2 ≤ d) (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 : EuclideanSpace ℝ (Fin d)) :
    ∃ n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (oneBoundaryMatrix Φ xI xB0 n).det = 0 := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < d)
  have hs := isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin d)) 1
  let n0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, by omega⟩
  have hn0_norm : ‖n0‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 ⟨0, by omega⟩
  have hn0_mem : n0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [hn0_norm]
  have hneg_mem : -n0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [hn0_norm]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ (oneBoundaryMatrix Φ xI xB0 n).det
  have hf_cont := (continuous_det_oneBoundaryMatrix Φ xI xB0).continuousOn (s := Metric.sphere 0 1)
  have hf_neg : f (-n0) = -f n0 := det_oneBoundaryMatrix_neg Φ xI xB0 n0
  rcases le_total 0 (f n0) with hpos | hneg
  · exact hs.intermediate_value hneg_mem hn0_mem hf_cont ⟨by linarith, hpos⟩
  · exact hs.intermediate_value hn0_mem hneg_mem hf_cont ⟨hneg, by linarith⟩

/-- Scalar Schur complement `S_BB` of `φ_II` in `oneBoundaryMatrix`. -/
def oneBoundarySchur (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB0 n : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rbfSchurComplement Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n) 0 0

/-- Under `Φ'(0) = 0`, `S_BB = -(∂φ_BI * φ_II⁻¹ * φ_IB)_{0, 0}`. -/
theorem oneBoundarySchur_eq {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    oneBoundarySchur Φ xI xB0 n =
      -((rbfBoundaryInternalBlock Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n) *
          (rbfInternalBlock Φ xI)⁻¹ * rbfInternalBoundaryBlock Φ xI (fun _ : Fin 1 ↦ xB0)) 0 0) :=
  by rw [oneBoundarySchur, rbfSchurComplement_def, Matrix.sub_apply, rbfBoundaryBlock_diag hΦ0,
      zero_sub]

/-- Transposed scalar Schur complement `S_BB = -(φ_IB^T * φ_II⁻¹ * ∂φ_BI^T)_{0, 0}` from symmetry
of `φ_II`. -/
theorem oneBoundarySchur_eq_transpose {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    oneBoundarySchur Φ xI xB0 n =
      -(((rbfInternalBoundaryBlock Φ xI (fun _ : Fin 1 ↦ xB0))ᵀ * (rbfInternalBlock Φ xI)⁻¹ *
          (rbfBoundaryInternalBlock Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n))ᵀ) 0 0) := by
  rw [oneBoundarySchur_eq hΦ0]; congr 1
  let P := rbfBoundaryInternalBlock Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n) *
    (rbfInternalBlock Φ xI)⁻¹ * rbfInternalBoundaryBlock Φ xI (fun _ : Fin 1 ↦ xB0)
  change P 0 0 = _; change Pᵀ 0 0 = _; dsimp only [P]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_rbfInternalBlock Φ xI).inv.eq,
    Matrix.mul_assoc]

/-- Determinant factorization `det(M) = det(φ_II) * S_BB` when `φ_II` is nonsingular. -/
theorem det_oneBoundaryMatrix_eq_det_mul_schur (Φ : ℝ → ℝ)
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (xB0 n : EuclideanSpace ℝ (Fin d)) :
    (oneBoundaryMatrix Φ xI xB0 n).det =
      (rbfInternalBlock Φ xI).det * oneBoundarySchur Φ xI xB0 n := by
  let _ : Invertible (rbfInternalBlock Φ xI) := Matrix.invertibleOfIsUnitDet _ hII
  rw [oneBoundaryMatrix_def, rbfBCMatrix_def, Matrix.det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv, ← rbfSchurComplement_def, Matrix.det_fin_one, ← oneBoundarySchur]

/-- Cofactor--cardinal identity `C_{m, j} = -det(φ_II) * ψ̄_j(x_m)` when `φ_II` is nonsingular. -/
theorem oneBoundaryCofactor_eq_neg_det_mul_cardinal (Φ : ℝ → ℝ)
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (xB0 : EuclideanSpace ℝ (Fin d)) (j : ιI) :
    oneBoundaryCofactor Φ xI xB0 j =
      -(rbfInternalBlock Φ xI).det * internalCardinalMatrix Φ xI (fun _ : Fin 1 ↦ xB0) j 0 := by
  let _ : Invertible (rbfInternalBlock Φ xI) := Matrix.invertibleOfIsUnitDet _ hII
  let Ej : Matrix (Fin 1) ιI ℝ := Matrix.of fun _ k ↦ (Pi.single j 1 : ιI → ℝ) k
  have hblk : (oneBoundaryMatrix Φ xI xB0 0).updateRow (Sum.inr 0) (Pi.single (Sum.inl j) 1) =
      Matrix.fromBlocks (rbfInternalBlock Φ xI)
        (rbfInternalBoundaryBlock Φ xI (fun _ : Fin 1 ↦ xB0)) Ej 0 := by
    ext r c; rcases r with i | k
    · rcases c with l | m <;> simp [oneBoundaryMatrix_def, rbfBCMatrix_def]
    · rw [Fin.eq_zero k]; rcases c with l | m
      · by_cases hlj : l = j <;> simp [Ej, hlj]
      · simp
  rw [oneBoundaryCofactor_def, hblk, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.mul_assoc, ← internalCardinalMatrix_def, Matrix.det_fin_one]
  simp [Ej, Matrix.mul_apply, Pi.single_apply]

/-- Schur-cardinal formula `v = -det(φ_II) • ∑ j, (ψ̄_j(x_m) * Φ'(r_{j, m})) • e_{j, m}`. -/
theorem oneBoundaryOptimalVec_eq_schur (Φ : ℝ → ℝ)
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (xB0 : EuclideanSpace ℝ (Fin d)) :
    oneBoundaryOptimalVec Φ xI xB0 = -(rbfInternalBlock Φ xI).det •
      ∑ j : ιI, (internalCardinalMatrix Φ xI (fun _ : Fin 1 ↦ xB0) j 0 * deriv Φ ‖xB0 - xI j‖) •
        unitDir (xI j) xB0 := by
  rw [oneBoundaryOptimalVec_def, neg_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [oneBoundaryWeight_def, oneBoundaryCofactor_eq_neg_det_mul_cardinal Φ hII xB0 j,
    smul_smul, ← neg_smul]
  congr 1; ring

/-- Bare RBF interpolant of `F` built solely from the internal nodes `xI`, evaluated at `x`. -/
def internalRBFInterpolant (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ιI, ((rbfInternalBlock Φ xI)⁻¹ *ᵥ fun j ↦ F (xI j)) i * radialBasis Φ (xI i) x

/-- Nodal interpolation `internalRBFInterpolant Φ xI F (xI k) = F (xI k)` when `φ_II` is a unit. -/
theorem internalRBFInterpolant_node (Φ : ℝ → ℝ)
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (k : ιI) :
    internalRBFInterpolant Φ xI F (xI k) = F (xI k) := by
  have hmul : internalRBFInterpolant Φ xI F (xI k) =
      (rbfInternalBlock Φ xI *ᵥ ((rbfInternalBlock Φ xI)⁻¹ *ᵥ fun j ↦ F (xI j))) k := by
    simp only [internalRBFInterpolant, Matrix.mulVec, dotProduct, rbfInternalBlock_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hII, Matrix.one_mulVec]

private lemma internalRBFInterpolant_eq_sum_cardinal {ιB : Type*}
    (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB : ιB → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (k : ιB) :
    internalRBFInterpolant Φ xI F (xB k) =
      ∑ j : ιI, F (xI j) * internalCardinalMatrix Φ xI xB j k := by
  simp only [internalRBFInterpolant, Matrix.mulVec, dotProduct, Finset.sum_mul,
    internalCardinalMatrix_def, Matrix.mul_apply, rbfInternalBoundaryBlock_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(isSymm_rbfInternalBlock Φ xI).inv.apply j i, radialBasis_symm Φ (xI i) (xB k)]; ring

/-- Extrapolation-residual identity for `S_BB`: `S_BB` equals `0` (`∂_n φ_m(x_m)`) minus the
internal-stencil RBF interpolant of `-∂_n φ_m` at `x_m`, equivalently minus the residual
`∂_n φ_m(x_m) - internalRBFInterpolant Φ xI (x ↦ ∂_n φ_m(x)) x_m`. -/
theorem oneBoundarySchur_eq_extrapolation_residual {Φ : ℝ → ℝ} (hΦ0 : HasDerivAt Φ 0 0)
    (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    oneBoundarySchur Φ xI xB0 n =
      -(normalDeriv (radialBasis Φ xB0) xB0 n -
          internalRBFInterpolant Φ xI (fun x ↦ normalDeriv (radialBasis Φ xB0) x n) xB0) ∧
    oneBoundarySchur Φ xI xB0 n =
      0 - internalRBFInterpolant Φ xI (fun x ↦ -normalDeriv (radialBasis Φ xB0) x n) xB0 := by
  have hcard : oneBoundarySchur Φ xI xB0 n =
      internalRBFInterpolant Φ xI (fun x ↦ normalDeriv (radialBasis Φ xB0) x n) xB0 := by
    rw [oneBoundarySchur_eq hΦ0, Matrix.mul_assoc, ← internalCardinalMatrix_def,
      internalRBFInterpolant_eq_sum_cardinal Φ xI (fun _ : Fin 1 ↦ xB0) _ 0, Matrix.mul_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rbfBoundaryInternalBlock_apply, normalDeriv_radialBasis_eq_neg_revNormalDeriv hΦ0 hΦ,
      revNormalDeriv_def]; ring
  have hneg : internalRBFInterpolant Φ xI (fun x ↦ -normalDeriv (radialBasis Φ xB0) x n) xB0 =
      -internalRBFInterpolant Φ xI (fun x ↦ normalDeriv (radialBasis Φ xB0) x n) xB0 := by
    rw [internalRBFInterpolant_eq_sum_cardinal Φ xI (fun _ : Fin 1 ↦ xB0) _ 0,
      internalRBFInterpolant_eq_sum_cardinal Φ xI (fun _ : Fin 1 ↦ xB0) _ 0,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ neg_mul _ _
  exact ⟨by rw [hcard, normalDeriv_radialBasis_self hΦ0, zero_sub, neg_neg],
    by rw [hcard, hneg, zero_sub, neg_neg]⟩
end OneBoundaryFintype

/-- On `ιI = Fin mI` reindexed to `Fin (mI + 1)` via `finSumFinEquiv`, `oneBoundaryCofactor`
equals the signed `(mI, j)` minor `(-1)^(mI + j) * det(submatrix ...)`. -/
theorem oneBoundaryCofactor_eq_signed_minor {d mI : ℕ} (Φ : ℝ → ℝ)
    (xI : Fin mI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) (j : Fin mI) :
    oneBoundaryCofactor Φ xI xB0 j = (-1 : ℝ) ^ (mI + j.val) *
      ((Matrix.reindex finSumFinEquiv finSumFinEquiv (oneBoundaryMatrix Φ xI xB0 n)).submatrix
        (Fin.last mI).succAbove (Fin.castSucc j).succAbove).det := by
  let e : Fin mI ⊕ Fin 1 ≃ Fin (mI + 1) := finSumFinEquiv
  let A : Matrix (Fin (mI + 1)) (Fin (mI + 1)) ℝ :=
    Matrix.reindex e e (oneBoundaryMatrix Φ xI xB0 n)
  have he_inl : e (Sum.inl j) = Fin.castSucc j := by ext; simp [e, finSumFinEquiv_apply_left]
  have he_inr : e (Sum.inr 0) = Fin.last mI := by ext; simp [e, finSumFinEquiv_apply_right]
  have hupd : A.updateRow (e (Sum.inr 0)) (Pi.single (e (Sum.inl j)) 1) =
      Matrix.reindex e e
        ((oneBoundaryMatrix Φ xI xB0 n).updateRow (Sum.inr 0) (Pi.single (Sum.inl j) 1)) := by
    ext r c; by_cases hr : r = e (Sum.inr 0)
    · subst hr
      simp only [Matrix.updateRow_self, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      by_cases hc : e.symm c = Sum.inl j
      · have hc' : c = e (Sum.inl j) := by rw [← hc, Equiv.apply_symm_apply]
        simp [hc']
      · have hc' : c ≠ e (Sum.inl j) := fun h ↦ hc (by rw [h, Equiv.symm_apply_apply])
        simp [hc, hc']
    · have hr' : e.symm r ≠ Sum.inr 0 := fun h ↦ hr (by rw [← h, Equiv.apply_symm_apply])
      simp [A, hr, hr']
  have hadj : A.adjugate (Fin.castSucc j) (Fin.last mI) = oneBoundaryCofactor Φ xI xB0 j := by
    rw [← he_inl, ← he_inr, Matrix.adjugate_apply, hupd, Matrix.det_reindex_self,
      updateRow_oneBoundaryMatrix_inr, ← oneBoundaryCofactor_def]
  rw [← hadj, Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_last, Fin.val_castSucc]

/-! ### 2. Bare RBF with Multiple Boundary Nodes -/

section MultipleBoundaryBlocks
variable {d : ℕ} {ιI ιB : Type*}

/-- Center-reversed boundary-boundary normal-derivative block `∂* φ_BB`. -/
def revBoundaryBlock (Φ : ℝ → ℝ) (xB nB : ιB → EuclideanSpace ℝ (Fin d)) : Matrix ιB ιB ℝ :=
  Matrix.of fun k l ↦ revNormalDeriv Φ (xB k) (nB k) (xB l)

@[simp, grind =]
theorem revBoundaryBlock_apply (Φ : ℝ → ℝ) (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (k l : ιB) :
    revBoundaryBlock Φ xB nB k l = revNormalDeriv Φ (xB k) (nB k) (xB l) := by rfl

/-- Center-reversed boundary-internal normal-derivative block `∂* φ_BI`. -/
def revBoundaryInternalBlock (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) : Matrix ιB ιI ℝ :=
  Matrix.of fun k j ↦ revNormalDeriv Φ (xB k) (nB k) (xI j)

@[simp, grind =]
theorem revBoundaryInternalBlock_apply (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (k : ιB) (j : ιI) :
    revBoundaryInternalBlock Φ xI xB nB k j = revNormalDeriv Φ (xB k) (nB k) (xI j) := by rfl
end MultipleBoundaryBlocks

section MultipleBoundarySchur
variable {d : ℕ} {ιI ιB : Type*} [Fintype ιI] [DecidableEq ιI]

/-- Center-reversed Schur-complement identity `S_BB = -(∂* φ_BB - ∂* φ_BI * φ_II⁻¹ * φ_IB)`. -/
theorem rbfSchurComplement_eq_neg_rev_extrapolation {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfSchurComplement Φ xI xB nB =
      -(revBoundaryBlock Φ xB nB -
          revBoundaryInternalBlock Φ xI xB nB * (rbfInternalBlock Φ xI)⁻¹ *
            rbfInternalBoundaryBlock Φ xI xB) := by
  have hBB : rbfBoundaryBlock Φ xB nB = -revBoundaryBlock Φ xB nB := by
    ext k l; simp [rbfBoundaryBlock_apply, normalDeriv_radialBasis_eq_neg_revNormalDeriv hΦ0 hΦ]
  have hBI : rbfBoundaryInternalBlock Φ xI xB nB = -revBoundaryInternalBlock Φ xI xB nB := by
    ext k j; simp [rbfBoundaryInternalBlock_apply,
      normalDeriv_radialBasis_eq_neg_revNormalDeriv hΦ0 hΦ]
  rw [rbfSchurComplement_def, hBB, hBI, Matrix.neg_mul, Matrix.neg_mul]; abel

/-- Cardinal-matrix representation `S_BB = ∂φ_BB - ∂φ_BI * ψ̄` of the bare-RBF Schur complement. -/
theorem rbfSchurComplement_eq_cardinal (Φ : ℝ → ℝ)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    rbfSchurComplement Φ xI xB nB = rbfBoundaryBlock Φ xB nB -
      rbfBoundaryInternalBlock Φ xI xB nB * internalCardinalMatrix Φ xI xB := by
  rw [rbfSchurComplement_def, internalCardinalMatrix_def, Matrix.mul_assoc]

/-- Single-boundary-node specialization `det(S_BB) = S_BB = ⟪g_{1, 1}, n⟫_ℝ` of the geometric
$d$-matrix Schur-complement determinant formula. -/
theorem det_rbfSchurComplement_fin_one_eq_inner {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB0 n : EuclideanSpace ℝ (Fin d)) :
    (rbfSchurComplement Φ xI (fun _ : Fin 1 ↦ xB0) (fun _ : Fin 1 ↦ n)).det =
      oneBoundarySchur Φ xI xB0 n ∧
    oneBoundarySchur Φ xI xB0 n = ⟪boundaryGradDiffDMatrix Φ xI (fun _ : Fin 1 ↦ xB0) 0 0, n⟫_ℝ :=
  ⟨Matrix.det_fin_one _, by
    rw [oneBoundarySchur, rbfSchurComplement_eq_rowInnerOp hΦ0 hΦ, rowInnerOp_apply]⟩

/-- Consistency `v = det(φ_II) • g_{1, 1}` between `oneBoundaryOptimalVec` and entry `(0, 0)` of
`boundaryGradDiffDMatrix`. -/
theorem oneBoundaryOptimalVec_eq_det_smul_boundaryGradDiff (Φ : ℝ → ℝ)
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (xB0 : EuclideanSpace ℝ (Fin d)) :
    oneBoundaryOptimalVec Φ xI xB0 =
      (rbfInternalBlock Φ xI).det • boundaryGradDiffDMatrix Φ xI (fun _ : Fin 1 ↦ xB0) 0 0 := by
  rw [oneBoundaryOptimalVec_eq_schur Φ hII xB0, boundaryGradDiffDMatrix_def, Matrix.sub_apply,
    geomDMatrixBB_diag, zero_sub, smul_neg, neg_smul, dmatMul_apply]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [geomDMatrixBI_apply, radialGradVec_def, smul_smul]
end MultipleBoundarySchur

section MultipleBoundaryDet
variable {d : ℕ} {ιI ιB : Type*} [Fintype ιI] [DecidableEq ιI] [Fintype ιB] [DecidableEq ιB]

/-- Determinant factorization `det(φ_BC) = det(φ_II) * det(S_BB)` for multiple boundary nodes. -/
theorem det_rbfBCMatrix_eq_det_mul_det_schur (Φ : ℝ → ℝ)
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) :
    (rbfBCMatrix Φ xI xB nB).det =
      (rbfInternalBlock Φ xI).det * (rbfSchurComplement Φ xI xB nB).det := by
  let _ : Invertible (rbfInternalBlock Φ xI) := Matrix.invertibleOfIsUnitDet _ hII
  rw [rbfBCMatrix_def, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    ← rbfSchurComplement_def]

/-- Single-normal linearity of `det(φ_BC)`: for each `k : ιB`, there exists `v_k` depending only
on `{nB l | l ≠ k}` such that `det(φ_BC(update nB k n)) = ⟪v_k, n⟫_ℝ` for every `n`. -/
theorem exists_vec_det_rbfBCMatrix_eq_inner {Φ : ℝ → ℝ}
    (hΦ0 : HasDerivAt Φ 0 0) (hΦ : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ Φ r)
    (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (k : ιB) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      ∀ n : EuclideanSpace ℝ (Fin d),
        (rbfBCMatrix Φ xI xB (Function.update nB k n)).det = ⟪v, n⟫_ℝ := by
  refine ⟨∑ s : ιI ⊕ ιB,
      ((rbfBCMatrix Φ xI xB (Function.update nB k 0)).updateRow (Sum.inr k) (Pi.single s 1)).det •
        radialGradVec Φ (Sum.elim xI xB s) (xB k), fun n ↦ ?_⟩
  rw [Matrix.det_eq_sum_mul_adjugate_row (rbfBCMatrix Φ xI xB (Function.update nB k n))
    (Sum.inr k), sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hupd : (rbfBCMatrix Φ xI xB (Function.update nB k n)).updateRow (Sum.inr k)
        (Pi.single s 1) =
      (rbfBCMatrix Φ xI xB (Function.update nB k 0)).updateRow (Sum.inr k) (Pi.single s 1) := by
    ext r c; rcases r with i | l
    · rcases c with j | m <;> simp [rbfBCMatrix_def]
    · by_cases hlk : l = k
      · subst hlk; simp
      · have hne : Sum.inr l ≠ (Sum.inr k : ιI ⊕ ιB) := fun h ↦ hlk (Sum.inr.inj h)
        rcases c with j | m <;>
          simp [rbfBCMatrix_def, hne, hlk, rbfBoundaryInternalBlock_apply, rbfBoundaryBlock_apply]
  have hentry : rbfBCMatrix Φ xI xB (Function.update nB k n) (Sum.inr k) s =
      ⟪radialGradVec Φ (Sum.elim xI xB s) (xB k), n⟫_ℝ := by
    rcases s with j | m <;>
      simp [rbfBCMatrix_def, rbfBoundaryInternalBlock_apply, rbfBoundaryBlock_apply,
        normalDeriv_radialBasis_eq_inner_radialGradVec hΦ0 hΦ]
  rw [Matrix.adjugate_apply, hupd, hentry, inner_smul_left, RCLike.conj_to_real, mul_comm]
end MultipleBoundaryDet

/-! ### 3. Influence of the Polynomial Augmentation -/

section PolyBlocks
variable {d : ℕ} {ιI ιB ιP : Type*}

/-- Internal-and-polynomial saddle-point block `M_II = fromBlocks φ_II P_I P_I^T 0`. -/
def augInternalMatrix (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (ιI ⊕ ιP) (ιI ⊕ ιP) ℝ :=
  Matrix.fromBlocks (rbfInternalBlock Φ xI) (polyInternalBlock xI p) (polyInternalBlock xI p)ᵀ 0

/-- Augmented internal-to-boundary block `Q_IB = fromRows φ_IB P_B^T`. -/
def augIBBlock (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (ιI ⊕ ιP) ιB ℝ :=
  Matrix.fromRows (rbfInternalBoundaryBlock Φ xI xB) (polyBoundaryValBlock xB p)ᵀ

/-- Augmented boundary-to-internal normal-derivative block `∂Q_BI = fromCols ∂φ_BI ∂P_B`. -/
def augBIBlock (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιB (ιI ⊕ ιP) ℝ :=
  Matrix.fromCols (rbfBoundaryInternalBlock Φ xI xB nB) (polyBoundaryDerivBlock xB nB p)

/-- Polynomial-augmented interpolation matrix rearranged in `(internal, polynomial, boundary)`
block order: `fromBlocks M_II Q_IB ∂Q_BI ∂φ_BB`. -/
def rearrangedInterpMatrix (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ((ιI ⊕ ιP) ⊕ ιB) ((ιI ⊕ ιP) ⊕ ιB) ℝ :=
  Matrix.fromBlocks (augInternalMatrix Φ xI p) (augIBBlock Φ xI xB p)
    (augBIBlock Φ xI xB nB p) (rbfBoundaryBlock Φ xB nB)

/-- Canonical index permutation `(ιI ⊕ ιB) ⊕ ιP ≃ (ιI ⊕ ιP) ⊕ ιB` swapping boundary-node and
polynomial-basis blocks. -/
def interpReindexEquiv (ιI ιB ιP : Type*) : (ιI ⊕ ιB) ⊕ ιP ≃ (ιI ⊕ ιP) ⊕ ιB :=
  (Equiv.sumAssoc ιI ιB ιP).trans
    ((Equiv.sumCongr (Equiv.refl ιI) (Equiv.sumComm ιB ιP)).trans (Equiv.sumAssoc ιI ιP ιB).symm)

/-- `rearrangedInterpMatrix` is a symmetric row-and-column `Matrix.reindex` of `interpMatrix`. -/
theorem rearrangedInterpMatrix_eq_reindex (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    rearrangedInterpMatrix Φ xI xB nB p =
      Matrix.reindex (interpReindexEquiv ιI ιB ιP) (interpReindexEquiv ιI ιB ιP)
        (interpMatrix Φ xI xB nB p) := by
  have hPBC : polyBCMatrix xI xB nB p =
      Matrix.fromRows (polyInternalBlock xI p) (polyBoundaryDerivBlock xB nB p) :=
    polyBCMatrix_def xI xB nB p
  ext r c
  rcases r with (i | q) | k <;> rcases c with (j | s) | l <;>
    simp [rearrangedInterpMatrix, augInternalMatrix, augIBBlock, augBIBlock, interpMatrix_def,
      rbfBCMatrix_def, hPBC, polyEvalTranspose_def, polyInternalBlock_apply,
      polyBoundaryValBlock_apply, polyBoundaryDerivBlock_apply, interpReindexEquiv]
end PolyBlocks

section PolyResiduals
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [DecidableEq ιI]

/-- Boundary polynomial value extrapolation-residual matrix `E = φ_IB^T * φ_II⁻¹ * P_I - P_B`. -/
def polyValResidual (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιB ιP ℝ :=
  (rbfInternalBoundaryBlock Φ xI xB)ᵀ * (rbfInternalBlock Φ xI)⁻¹ * polyInternalBlock xI p -
    polyBoundaryValBlock xB p

/-- Boundary polynomial normal-derivative extrapolation-residual matrix
`∂E = ∂φ_BI * φ_II⁻¹ * P_I - ∂P_B`. -/
def polyDerivResidual (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιB ιP ℝ :=
  rbfBoundaryInternalBlock Φ xI xB nB * (rbfInternalBlock Φ xI)⁻¹ * polyInternalBlock xI p -
    polyBoundaryDerivBlock xB nB p
end PolyResiduals

section PolySchur
variable {d : ℕ} {ιI ιB ιP : Type*} [Fintype ιI] [DecidableEq ιI] [Fintype ιP] [DecidableEq ιP]

/-- Double matrix-product block `W_BB = ∂Q_BI * M_II⁻¹ * Q_IB`. -/
def polyWBB (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιB ιB ℝ :=
  augBIBlock Φ xI xB nB p * (augInternalMatrix Φ xI p)⁻¹ * augIBBlock Φ xI xB p

/-- Boundary Schur complement `S_BB^poly = ∂φ_BB - W_BB` of `M_II` in `rearrangedInterpMatrix`. -/
def polyAugSchurComplement (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιB ιB ℝ :=
  rbfBoundaryBlock Φ xB nB - polyWBB Φ xI xB nB p

/-- Inverse polynomial moment Gram matrix `S = (P_I^T * φ_II⁻¹ * P_I)⁻¹`. -/
def polyMomentGramInv (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ιP ιP ℝ :=
  ((polyInternalBlock xI p)ᵀ * (rbfInternalBlock Φ xI)⁻¹ * polyInternalBlock xI p)⁻¹

/-- Polynomial multiplier block `K_2 = S * E^T` in `M_II⁻¹ * Q_IB`. -/
def polyBlockK2 (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιP ιB ℝ :=
  polyMomentGramInv Φ xI p * (polyValResidual Φ xI xB p)ᵀ

/-- Radial weight block `K_1 = φ_II⁻¹ * (φ_IB - P_I * K_2)` in `M_II⁻¹ * Q_IB`. -/
def polyBlockK1 (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιI ιB ℝ :=
  (rbfInternalBlock Φ xI)⁻¹ *
    (rbfInternalBoundaryBlock Φ xI xB - polyInternalBlock xI p * polyBlockK2 Φ xI xB p)

/-- Polynomial-augmentation Schur-complement correction `ΔW = ∂E * S * E^T`. -/
def polySchurDiff (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d))
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ιB ιB ℝ :=
  polyDerivResidual Φ xI xB nB p * polyMomentGramInv Φ xI p * (polyValResidual Φ xI xB p)ᵀ

/-- Nonsingularity of `M_II = augInternalMatrix Φ xI p` when `φ_II` and the moment Gram matrix
`P_I^T * φ_II⁻¹ * P_I` have unit determinants. -/
theorem isUnit_det_augInternalMatrix {Φ : ℝ → ℝ} {xI : ιI → EuclideanSpace ℝ (Fin d)}
    {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (hGram : IsUnit ((polyInternalBlock xI p)ᵀ * (rbfInternalBlock Φ xI)⁻¹ *
      polyInternalBlock xI p).det) :
    IsUnit (augInternalMatrix Φ xI p).det := by
  let _ : Invertible (rbfInternalBlock Φ xI) := Matrix.invertibleOfIsUnitDet _ hII
  unfold augInternalMatrix
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, zero_sub, Matrix.det_neg]
  exact hII.mul ((isUnit_one.neg.pow _).mul hGram)

/-- Exact saddle-point block solve `M_II * fromRows K_1 K_2 = Q_IB`. -/
theorem augInternalMatrix_mul_fromRows_polyBlock {Φ : ℝ → ℝ}
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (xB : ιB → EuclideanSpace ℝ (Fin d))
    {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (hGram : IsUnit ((polyInternalBlock xI p)ᵀ * (rbfInternalBlock Φ xI)⁻¹ *
      polyInternalBlock xI p).det) :
    augInternalMatrix Φ xI p * Matrix.fromRows (polyBlockK1 Φ xI xB p) (polyBlockK2 Φ xI xB p) =
      augIBBlock Φ xI xB p := by
  unfold augInternalMatrix augIBBlock; rw [Matrix.fromBlocks_mul_fromRows]; congr 1
  · unfold polyBlockK1; rw [Matrix.mul_nonsing_inv_cancel_left _ _ hII, sub_add_cancel]
  · rw [Matrix.zero_mul, add_zero]; unfold polyBlockK1
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc]
    unfold polyBlockK2 polyMomentGramInv; rw [Matrix.mul_nonsing_inv_cancel_left _ _ hGram]
    unfold polyValResidual
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSymm_rbfInternalBlock Φ xI).inv.eq, ← Matrix.mul_assoc, sub_sub_cancel]

/-- Decomposition `W_BB = ∂φ_BI * K_1 + ∂P_B * K_2` when `φ_II` and the moment Gram matrix are
nonsingular. -/
theorem polyWBB_eq_add {Φ : ℝ → ℝ} {xI : ιI → EuclideanSpace ℝ (Fin d)}
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ}
    (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (hGram : IsUnit ((polyInternalBlock xI p)ᵀ * (rbfInternalBlock Φ xI)⁻¹ *
      polyInternalBlock xI p).det) :
    polyWBB Φ xI xB nB p = rbfBoundaryInternalBlock Φ xI xB nB * polyBlockK1 Φ xI xB p +
      polyBoundaryDerivBlock xB nB p * polyBlockK2 Φ xI xB p := by
  have hMII := isUnit_det_augInternalMatrix hII hGram
  have hinv : (augInternalMatrix Φ xI p)⁻¹ * augIBBlock Φ xI xB p =
      Matrix.fromRows (polyBlockK1 Φ xI xB p) (polyBlockK2 Φ xI xB p) := by
    rw [← augInternalMatrix_mul_fromRows_polyBlock xB hII hGram,
      Matrix.nonsing_inv_mul_cancel_left _ _ hMII]
  unfold polyWBB augBIBlock; rw [Matrix.mul_assoc, hinv, Matrix.fromCols_mul_fromRows]

/-- Difference identity `W_BB = ∂φ_BI * φ_II⁻¹ * φ_IB - ΔW` isolating `ΔW = polySchurDiff`. -/
theorem polyWBB_eq_sub_polySchurDiff {Φ : ℝ → ℝ} {xI : ιI → EuclideanSpace ℝ (Fin d)}
    (xB nB : ιB → EuclideanSpace ℝ (Fin d)) {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ}
    (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (hGram : IsUnit ((polyInternalBlock xI p)ᵀ * (rbfInternalBlock Φ xI)⁻¹ *
      polyInternalBlock xI p).det) :
    polyWBB Φ xI xB nB p = rbfBoundaryInternalBlock Φ xI xB nB * (rbfInternalBlock Φ xI)⁻¹ *
      rbfInternalBoundaryBlock Φ xI xB - polySchurDiff Φ xI xB nB p := by
  rw [polyWBB_eq_add xB nB hII hGram]; unfold polySchurDiff
  rw [Matrix.mul_assoc (polyDerivResidual Φ xI xB nB p)]
  change _ = _ - polyDerivResidual Φ xI xB nB p * polyBlockK2 Φ xI xB p
  unfold polyBlockK1 polyDerivResidual
  simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc]; abel

/-- Exact Schur-complement difference `S_BB^poly - S_BB = ΔW` between the polynomial-augmented and
bare-RBF boundary Schur complements. -/
theorem polyAugSchurComplement_sub_rbfSchurComplement {Φ : ℝ → ℝ}
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ} (hII : IsUnit (rbfInternalBlock Φ xI).det)
    (hGram : IsUnit ((polyInternalBlock xI p)ᵀ * (rbfInternalBlock Φ xI)⁻¹ *
      polyInternalBlock xI p).det) :
    polyAugSchurComplement Φ xI xB nB p - rbfSchurComplement Φ xI xB nB =
      polySchurDiff Φ xI xB nB p := by
  unfold polyAugSchurComplement
  rw [polyWBB_eq_sub_polySchurDiff xB nB hII hGram, rbfSchurComplement_def]; abel

/-- `ΔW = 0` whenever the boundary polynomial value residual `E = polyValResidual` vanishes. -/
theorem polySchurDiff_eq_zero_of_polyValResidual_eq_zero {Φ : ℝ → ℝ}
    {xI : ιI → EuclideanSpace ℝ (Fin d)} {xB : ιB → EuclideanSpace ℝ (Fin d)}
    (nB : ιB → EuclideanSpace ℝ (Fin d)) {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ}
    (hE : polyValResidual Φ xI xB p = 0) : polySchurDiff Φ xI xB nB p = 0 := by
  unfold polySchurDiff; rw [hE, Matrix.transpose_zero, Matrix.mul_zero]

/-- `ΔW = 0` whenever the boundary polynomial derivative residual `∂E = polyDerivResidual`
vanishes. -/
theorem polySchurDiff_eq_zero_of_polyDerivResidual_eq_zero {Φ : ℝ → ℝ}
    {xI : ιI → EuclideanSpace ℝ (Fin d)} {xB nB : ιB → EuclideanSpace ℝ (Fin d)}
    {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ} (hdE : polyDerivResidual Φ xI xB nB p = 0) :
    polySchurDiff Φ xI xB nB p = 0 := by
  unfold polySchurDiff; rw [hdE, Matrix.zero_mul, Matrix.zero_mul]
end PolySchur

section PolyDet
variable {d : ℕ} {ιI ιB ιP : Type*}
  [Fintype ιI] [DecidableEq ιI] [Fintype ιB] [DecidableEq ιB] [Fintype ιP] [DecidableEq ιP]

/-- Symmetric row-and-column rearrangement preserves the determinant:
`det(rearrangedInterpMatrix) = det(interpMatrix)`. -/
theorem det_rearrangedInterpMatrix_eq_det_interpMatrix
    (Φ : ℝ → ℝ) (xI : ιI → EuclideanSpace ℝ (Fin d)) (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    (p : ιP → EuclideanSpace ℝ (Fin d) → ℝ) :
    (rearrangedInterpMatrix Φ xI xB nB p).det = (interpMatrix Φ xI xB nB p).det := by
  rw [rearrangedInterpMatrix_eq_reindex, Matrix.det_reindex_self]

/-- Determinant factorization `det(M) = det(M_II) * det(S_BB^poly)` when `M_II` is nonsingular. -/
theorem det_interpMatrix_eq_det_augInternal_mul_det_schur {Φ : ℝ → ℝ}
    {xI : ιI → EuclideanSpace ℝ (Fin d)} (xB nB : ιB → EuclideanSpace ℝ (Fin d))
    {p : ιP → EuclideanSpace ℝ (Fin d) → ℝ} (hMII : IsUnit (augInternalMatrix Φ xI p).det) :
    (interpMatrix Φ xI xB nB p).det =
      (augInternalMatrix Φ xI p).det * (polyAugSchurComplement Φ xI xB nB p).det := by
  let _ : Invertible (augInternalMatrix Φ xI p) := Matrix.invertibleOfIsUnitDet _ hMII
  rw [← det_rearrangedInterpMatrix_eq_det_interpMatrix]
  unfold rearrangedInterpMatrix polyAugSchurComplement polyWBB
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
end PolyDet

end Papers.arxiv_2207_06725
