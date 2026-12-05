module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2209_11850.GaussianGriffiths
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Ornstein–Uhlenbeck Semigroup, Lie–Trotter Formula, and Second Griffiths Inequality

This module constructs the Mehler kernel representation and $L^2(\mu)$ Ornstein–Uhlenbeck
contraction semigroup `ouSemigroupL2` for Section 3 (`Proposition 3.1`) of Ira Herbst,
*Griffiths inequalities for non-interacting rotors* (`arXiv:2209.11850v1`, lines 518–521),
building on `Papers.«arxiv-2209.11850».GaussianGriffiths`.

## Main declarations

- `ouDriftMatrix`, `ouCovDiff`, `ouCovDiff_nonneg`, `ouCovDiff_posSemidef`: Mehler drift matrix
  $e^{-t\widetilde{F}}$ and covariance difference $\Sigma - e^{-t\widetilde{F}} \Sigma
  e^{-t\widetilde{F}}$.
- `ouMehlerOp`, `ouSemigroupL2`: explicit Mehler integral operator and $L^2(\mu)$ contraction
  semigroup $e^{tA}$ on `GaussianSpinConfig n N`.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 3, lines 518–521):
  - Ornstein–Uhlenbeck contraction semigroup $e^{tA}$ in $L^2(\mu)$: `ouMehlerOp`,
    `ouSemigroupL2`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder
open scoped ZeroAtInfty

namespace Papers.arxiv_2209_11850

/-! ### 1. Mehler Semigroup Algebra, Measure Invariance, and $L^2(\mu)$ Contraction Semigroup -/

section MehlerAlgebra

open scoped Matrix.Norms.L2Operator

private lemma isHermitian_exp_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : (NormedSpace.exp M).IsHermitian := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  let trLM : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }
  have hL : Continuous trLM := by
    change Continuous fun A : Matrix ι ι ℝ ↦ Matrix.transpose A
    fun_prop
  have hser := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map trLM.toAddMonoidHom hL
  have hser2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  change trLM.toAddMonoidHom (NormedSpace.exp M) = NormedSpace.exp M
  rw [← hser.tsum_eq, ← hser2.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  change Matrix.transpose ((k.factorial : ℝ)⁻¹ • M ^ k) = (k.factorial : ℝ)⁻¹ • M ^ k
  rw [Matrix.transpose_smul, Matrix.transpose_pow]
  have hMT : Matrix.transpose M = M := by simpa [Matrix.IsHermitian] using hM
  rw [hMT]

private lemma exp_smul_eq_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ) :
    NormedSpace.exp (c • M) =
      (hM.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ Real.exp (c * hM.eigenvalues i)) *
        star (hM.eigenvectorUnitary : Matrix ι ι ℝ) := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  let Uinv : Matrix ι ι ℝ := star hM.eigenvectorUnitary
  let d : ι → ℝ := hM.eigenvalues
  have hUU1 : U * Uinv = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUU2 : Uinv * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hM_spec : M = U * Matrix.diagonal d * Uinv := by
    simpa [U, Uinv, d, Function.comp_def] using hM.spectral_theorem
  have hpow : ∀ k : ℕ, (c • M) ^ k = U * Matrix.diagonal (fun i ↦ (c * d i) ^ k) * Uinv := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]; exact hUU1.symm
    | succ k ih =>
      rw [pow_succ, ih, hM_spec]
      calc U * Matrix.diagonal (fun i ↦ (c * d i) ^ k) * Uinv *
            (c • (U * Matrix.diagonal d * Uinv))
          = c • (U * Matrix.diagonal (fun i ↦ (c * d i) ^ k) * (Uinv * U) *
              Matrix.diagonal d * Uinv) := by
              rw [mul_smul_comm]
              simp only [Matrix.mul_assoc]
        _ = U * (c • (Matrix.diagonal (fun i ↦ (c * d i) ^ k) * Matrix.diagonal d)) * Uinv := by
              rw [hUU2, Matrix.mul_one, ← smul_mul_assoc, Matrix.mul_assoc U, ← mul_smul_comm]
        _ = U * Matrix.diagonal (fun i ↦ (c * d i) ^ (k + 1)) * Uinv := by
              rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
              have hdiag : Matrix.diagonal (c • fun i ↦ (c * d i) ^ k * d i) =
                  Matrix.diagonal (fun i ↦ (c * d i) ^ (k + 1)) := by
                ext i j
                simp only [Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul]
                split_ifs with hij
                · subst hij; simp [pow_succ]; ring
                · rfl
              rw [hdiag]
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) U).comp
      ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)).flip Uinv)
  have hL_apply : ∀ A : Matrix ι ι ℝ, L A = U * A * Uinv := fun A ↦ by simp [L, Matrix.mul_assoc]
  have hserD := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Matrix.diagonal (fun i : ι ↦ c * d i))
  have hser_eq : NormedSpace.exp (c • M) =
      U * NormedSpace.exp (Matrix.diagonal (fun i : ι ↦ c * d i)) * Uinv := by
    rw [← hL_apply, ← (hserD.mapL L).tsum_eq,
      ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • M)).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [map_smul, hL_apply, hpow, Matrix.diagonal_pow]
    rfl
  rw [hser_eq, Matrix.exp_diagonal]
  have hpi : ∀ i : ι, (NormedSpace.exp (fun j : ι ↦ c * d j)) i =
      NormedSpace.exp (c * d i) := fun i ↦ by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (fun j : ι ↦ c * d j)).map
      (Pi.evalAddMonoidHom (fun _ : ι ↦ ℝ) i) (continuous_apply i)
    have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c * d i)
    exact h1.unique h2
  have hexp_diag : Matrix.diagonal (NormedSpace.exp (fun i : ι ↦ c * d i)) =
      Matrix.diagonal (fun i ↦ Real.exp (c * hM.eigenvalues i)) := by
    ext i j
    simp only [Matrix.diagonal_apply, hpi, Real.exp_eq_exp_ℝ, d]
  rw [hexp_diag]

private lemma ouDriftMatrix_zero (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) :
    ouDriftMatrix n N F 0 = 1 := by
  simp [ouDriftMatrix_def]

private lemma ouDriftMatrix_add (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    ouDriftMatrix n N F (s + t) = ouDriftMatrix n N F s * ouDriftMatrix n N F t := by
  let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    .restrictScalars ℚ ℝ _
  rw [ouDriftMatrix_def, ouDriftMatrix_def, ouDriftMatrix_def]
  rw [show -(s + t) = -s + -t by ring, add_smul]
  exact NormedSpace.exp_add_of_commute
    (((Commute.refl (gaussianCouplingKronecker n N F)).smul_left (-s)).smul_right (-t))

private lemma ouDriftMatrix_comm (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (s t : ℝ) :
    ouDriftMatrix n N F s * ouDriftMatrix n N F t =
      ouDriftMatrix n N F t * ouDriftMatrix n N F s := by
  rw [← ouDriftMatrix_add, add_comm s t, ouDriftMatrix_add]

private lemma ouDriftMatrix_mul_inv (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) :
    ouDriftMatrix n N F t * ouDriftMatrix n N F (-t) = 1 := by
  rw [← ouDriftMatrix_add, add_neg_cancel, ouDriftMatrix_zero]

private lemma ouDriftMatrix_isHermitian {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) (t : ℝ) : (ouDriftMatrix n N F t).IsHermitian :=
  isHermitian_exp_of_isHermitian
    ((gaussianCouplingKronecker_posDef hF).isHermitian.smul (star_trivial (-t)))

private lemma commute_gaussianSpinCov_ouDriftMatrix {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : F.PosDef) (t : ℝ) :
    Commute (gaussianSpinCov n N F) (ouDriftMatrix n N F t) := by
  have hS : (gaussianSpinCov n N F).PosDef := by
    rw [gaussianSpinCov_eq_kronecker]
    exact hF.inv.kronecker Matrix.PosDef.one
  have hcommF : Commute (gaussianSpinCov n N F) (gaussianCouplingKronecker n N F) := by
    rw [Commute, SemiconjBy, ← gaussianSpinCov_inv_eq hF,
      Matrix.nonsing_inv_mul _ hS.det_pos.ne'.isUnit,
      Matrix.mul_nonsing_inv _ hS.det_pos.ne'.isUnit]
  exact (hcommF.smul_right (-t)).exp_right

private lemma ouCovDiff_zero (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) :
    ouCovDiff n N F 0 = 0 := by
  simp [ouCovDiff_def, ouDriftMatrix_zero]

private lemma ouCovDiff_posSemidef {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) {t : ℝ} (ht : 0 ≤ t) : (ouCovDiff n N F t).PosSemidef := by
  open scoped Matrix in
  let Ft := gaussianCouplingKronecker n N F
  have hFt : Ft.PosDef := gaussianCouplingKronecker_posDef hF
  let hH : Ft.IsHermitian := hFt.isHermitian
  let U : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := hH.eigenvectorUnitary
  let Uinv : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := star hH.eigenvectorUnitary
  let d : Fin N × Fin n → ℝ := hH.eigenvalues
  have hUU1 : U * Uinv = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUU2 : Uinv * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hFt_spec : Ft = U * Matrix.diagonal d * Uinv := by
    simpa [U, Uinv, d, Function.comp_def] using hH.spectral_theorem
  have hS_pos : (gaussianSpinCov n N F).PosDef := by
    rw [gaussianSpinCov_eq_kronecker]
    exact hF.inv.kronecker Matrix.PosDef.one
  have hSigma_spec : gaussianSpinCov n N F = U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv := by
    have hFt_inv : Ft * (U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv) = 1 := by
      rw [hFt_spec]
      calc (U * Matrix.diagonal d * Uinv) * (U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv)
          = U * Matrix.diagonal d * (Uinv * U) * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal (fun p ↦ (d p)⁻¹)) * Uinv := by
              rw [hUU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uinv := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag1 : Matrix.diagonal (fun p ↦ d p * (d p)⁻¹) =
                  (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) := by
                ext p q
                simp only [Matrix.diagonal_apply, Matrix.one_apply]
                split_ifs with hpq
                · subst hpq; exact mul_inv_cancel₀ (hFt.eigenvalues_pos p).ne'
                · rfl
              rw [hdiag1]
        _ = 1 := by rw [Matrix.mul_one, hUU1]
    have hS_Ft : gaussianSpinCov n N F * Ft = 1 := by
      dsimp only [Ft]
      rw [← gaussianSpinCov_inv_eq hF]
      exact Matrix.mul_nonsing_inv _ hS_pos.det_pos.ne'.isUnit
    calc gaussianSpinCov n N F
        = gaussianSpinCov n N F * 1 := (Matrix.mul_one _).symm
      _ = gaussianSpinCov n N F * (Ft * (U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv)) := by
            rw [hFt_inv]
      _ = (gaussianSpinCov n N F * Ft) * (U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv := by
            rw [hS_Ft, Matrix.one_mul]
  have hA_spec : ouDriftMatrix n N F t =
      U * Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * Uinv :=
    exp_smul_eq_conj_diagonal hH (-t)
  have hC_spec : ouCovDiff n N F t =
      U * Matrix.diagonal (fun p ↦ (d p)⁻¹ * (1 - Real.exp (-2 * t * d p))) * Uinv := by
    rw [ouCovDiff_def]
    rw [hSigma_spec, hA_spec]
    have hprod : (U * Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * Uinv) *
        (U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv) *
        (U * Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * Uinv) =
        U * Matrix.diagonal (fun p ↦ (d p)⁻¹ * Real.exp (-2 * t * d p)) * Uinv := by
      calc (U * Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * Uinv) *
            (U * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Uinv) *
            (U * Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * Uinv)
          = U * Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * (Uinv * U) *
              Matrix.diagonal (fun p ↦ (d p)⁻¹) * (Uinv * U) *
              Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) * Uinv := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun p ↦ Real.exp (-t * d p)) *
              Matrix.diagonal (fun p ↦ (d p)⁻¹) *
              Matrix.diagonal (fun p ↦ Real.exp (-t * d p))) * Uinv := by
              rw [hUU2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun p ↦ (d p)⁻¹ * Real.exp (-2 * t * d p)) * Uinv := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hdiag2 :
                  Matrix.diagonal (fun p ↦ Real.exp (-t * d p) * (d p)⁻¹ * Real.exp (-t * d p)) =
                  Matrix.diagonal (fun p ↦ (d p)⁻¹ * Real.exp (-2 * t * d p)) := by
                ext p q
                simp only [Matrix.diagonal_apply]
                split_ifs with hpq
                · subst hpq
                  rw [mul_comm (Real.exp _) (d p)⁻¹, mul_assoc, ← Real.exp_add]
                  congr 2; ring
                · rfl
              rw [hdiag2]
    rw [hprod, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have hdiag3 :
        Matrix.diagonal (fun p ↦ (d p)⁻¹ - (d p)⁻¹ * Real.exp (-2 * t * d p)) =
        Matrix.diagonal (fun p ↦ (d p)⁻¹ * (1 - Real.exp (-2 * t * d p))) := by
      ext p q
      simp only [Matrix.diagonal_apply]
      split_ifs with hpq
      · subst hpq; ring
      · rfl
    rw [hdiag3]
  have hH_C : (ouCovDiff n N F t).IsHermitian := by
    rw [ouCovDiff_def]
    have hS_H : (gaussianSpinCov n N F).IsHermitian := hS_pos.isHermitian
    have hA_H : (ouDriftMatrix n N F t).IsHermitian := ouDriftMatrix_isHermitian hF t
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hS_H.eq, hA_H.eq, Matrix.mul_assoc]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH_C fun v ↦ ?_
  rw [hC_spec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have hUstar : Matrix.vecMul v U = star (Uinv *ᵥ v) := by
    ext p
    simp [U, Uinv, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hsv0 : star v = v := by ext p; simp
  have hsv : star (Uinv *ᵥ v) = Uinv *ᵥ v := by ext p; simp
  rw [hsv0, hUstar, hsv]
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  have hnonneg : 0 ≤ (d p)⁻¹ * (1 - Real.exp (-2 * t * d p)) := by
    refine mul_nonneg (inv_nonneg.mpr (hFt.eigenvalues_pos p).le) ?_
    have hle : -2 * t * d p ≤ 0 := by nlinarith [hFt.eigenvalues_pos p]
    linarith [Real.exp_le_one_iff.mpr hle]
  nlinarith [sq_nonneg (∑ x, Uinv p x * v x)]

private lemma ouCovDiff_add {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ} (s t : ℝ) :
    ouDriftMatrix n N F t * ouCovDiff n N F s * ouDriftMatrix n N F t + ouCovDiff n N F t =
      ouCovDiff n N F (s + t) := by
  rw [ouCovDiff_def, ouCovDiff_def, ouCovDiff_def]
  have hadd : ouDriftMatrix n N F (s + t) = ouDriftMatrix n N F t * ouDriftMatrix n N F s := by
    rw [add_comm s t, ouDriftMatrix_add]
  have hcomm_st := ouDriftMatrix_comm n N F s t
  rw [hadd]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hcomm_st]
  abel_nf

private lemma inner_toEuclideanCLM_symm {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.IsHermitian)
    (u v : GaussianSpinConfig n N) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) S u, v⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) S v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hST : ∀ p q, S q p = S p q := by
    have hT : Matrix.transpose S = S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hS.eq
    exact fun p q ↦ congrFun (congrFun hT p) q
  have hSu : ∀ p, (Matrix.toEuclideanCLM (𝕜 := ℝ) S u).ofLp p = ∑ q, S p q * u.ofLp q :=
    fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
  have hSv : ∀ p, (Matrix.toEuclideanCLM (𝕜 := ℝ) S v).ofLp p = ∑ q, S p q * v.ofLp q :=
    fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
  simp_rw [hSu, hSv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hST p q]
  ring

private lemma quadForm_symmetric_matrix_eq {n N : ℕ}
    {S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hS : S.PosSemidef)
    (ξ : GaussianSpinConfig n N) :
    ∑ i : Fin N × Fin n, ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ).ofLp i) ^ 2 =
      ξ.ofLp ⬝ᵥ Matrix.mulVec S ξ.ofLp := by
  have hB_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  have hB_T : Matrix.transpose (CFC.sqrt S) = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hB_ofLp : (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) ξ).ofLp =
      Matrix.mulVec (CFC.sqrt S) ξ.ofLp := by
    rw [Matrix.toEuclideanCLM_apply]; rfl
  rw [hB_ofLp]
  conv_rhs => rw [← hB_sq, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hpq := congrFun (congrFun hB_T q) p
  dsimp only [Matrix.transpose_apply] at hpq
  rw [hpq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma quadForm_conj_eq {n N : ℕ}
    {A S : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ} (hA : A.IsHermitian)
    (ξ : GaussianSpinConfig n N) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ).ofLp ⬝ᵥ
        Matrix.mulVec S (Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ).ofLp) =
      ξ.ofLp ⬝ᵥ Matrix.mulVec (A * S * A) ξ.ofLp := by
  open scoped Matrix in
  have hA_ofLp : (Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ).ofLp = A *ᵥ ξ.ofLp := by
    rw [Matrix.toEuclideanCLM_apply]; rfl
  have hA_T : Matrix.transpose A = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.eq
  rw [hA_ofLp]
  calc (A *ᵥ ξ.ofLp) ⬝ᵥ (S *ᵥ (A *ᵥ ξ.ofLp))
      = (Aᵀ *ᵥ ξ.ofLp) ⬝ᵥ (S *ᵥ (A *ᵥ ξ.ofLp)) := by rw [hA_T]
    _ = (ξ.ofLp ᵥ* A) ⬝ᵥ (S *ᵥ (A *ᵥ ξ.ofLp)) := by rw [Matrix.mulVec_transpose]
    _ = ξ.ofLp ⬝ᵥ (A *ᵥ (S *ᵥ (A *ᵥ ξ.ofLp))) := by rw [← Matrix.dotProduct_mulVec]
    _ = ξ.ofLp ⬝ᵥ ((A * S * A) *ᵥ ξ.ofLp) := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private lemma quadForm_ou_eq {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t)
    (ξ : GaussianSpinConfig n N) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) ξ).ofLp ⬝ᵥ
        Matrix.mulVec (gaussianSpinCov n N F)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) ξ).ofLp) +
      ∑ i : Fin N × Fin n,
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) ξ).ofLp i) ^ 2 =
      ξ.ofLp ⬝ᵥ Matrix.mulVec (gaussianSpinCov n N F) ξ.ofLp := by
  rw [quadForm_conj_eq (ouDriftMatrix_isHermitian hF.1 t) ξ,
    quadForm_symmetric_matrix_eq (ouCovDiff_posSemidef hF.1 ht) ξ,
    ← dotProduct_add, ← Matrix.add_mulVec]
  congr 2
  rw [ouCovDiff_def]
  exact add_sub_cancel _ _

/-- Invariance of `gaussianSpinMeasure n N F` under the Mehler transition kernel
$(X, Y) \mapsto e^{-t\widetilde{F}} X + C_t^{1/2} Y$ for $t \ge 0$. -/
theorem map_prod_gaussianSpinMeasure_stdGaussian_ou {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map
      (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2) =
      gaussianSpinMeasure n N F := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t))
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    gaussianSpinMeasure_def,
    charFun_multivariateGaussian (gaussianSpinCov_posDef hF).posSemidef ξ]
  have hsplit : ∀ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
      Complex.exp ((⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) q.1 +
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2, ξ⟫ : ℝ) *
        Complex.I) =
        Complex.exp ((⟪q.1, A ξ⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪q.2, B ξ⟫ : ℝ) * Complex.I) := by
    intro q
    have hB_herm : (CFC.sqrt (ouCovDiff n N F t)).IsHermitian :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F t))).isHermitian
    rw [inner_add_left,
      inner_toEuclideanCLM_symm (ouDriftMatrix_isHermitian hF.1 t) q.1 ξ,
      inner_toEuclideanCLM_symm hB_herm q.2 ξ,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hsplit]
  rw [integral_prod_mul (f := fun x : GaussianSpinConfig n N ↦
        Complex.exp ((⟪x, A ξ⟫ : ℝ) * Complex.I))
      (g := fun y : GaussianSpinConfig n N ↦
        Complex.exp ((⟪y, B ξ⟫ : ℝ) * Complex.I))]
  change charFun (gaussianSpinMeasure n N F) (A ξ) *
      charFun (stdGaussian (GaussianSpinConfig n N)) (B ξ) =
    Complex.exp (⟪ξ, (0 : GaussianSpinConfig n N)⟫ * Complex.I -
      ξ.ofLp ⬝ᵥ Matrix.mulVec (gaussianSpinCov n N F) ξ.ofLp / 2)
  rw [gaussianSpinMeasure_def,
    charFun_multivariateGaussian (gaussianSpinCov_posDef hF).posSemidef (A ξ),
    charFun_stdGaussian (B ξ), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hB_normR : ‖B ξ‖ ^ 2 = ∑ i : Fin N × Fin n, ((B ξ).ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hB_normC : (‖B ξ‖ : ℂ) ^ 2 = ((∑ i : Fin N × Fin n, ((B ξ).ofLp i) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hB_normR
  rw [hB_normC]
  have hquadC : (((A ξ).ofLp ⬝ᵥ Matrix.mulVec (gaussianSpinCov n N F) (A ξ).ofLp : ℝ) : ℂ) +
      ((∑ i : Fin N × Fin n, ((B ξ).ofLp i) ^ 2 : ℝ) : ℂ) =
      ((ξ.ofLp ⬝ᵥ Matrix.mulVec (gaussianSpinCov n N F) ξ.ofLp : ℝ) : ℂ) := by
    exact_mod_cast quadForm_ou_eq hF ht ξ
  linear_combination -hquadC / 2

private lemma map_prod_stdGaussian_ouCovDiff {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((stdGaussian (GaussianSpinConfig n N)).prod (stdGaussian (GaussianSpinConfig n N))).map
      (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s)) q.1) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2) =
      (stdGaussian (GaussianSpinConfig n N)).map
        (fun y : GaussianSpinConfig n N ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (s + t))) y) := by
  let At := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
  let Bs := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s))
  let Bt := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t))
  let Bst := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (s + t)))
  have hBs_herm : (CFC.sqrt (ouCovDiff n N F s)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F s))).isHermitian
  have hBt_herm : (CFC.sqrt (ouCovDiff n N F t)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F t))).isHermitian
  have hBst_herm : (CFC.sqrt (ouCovDiff n N F (s + t))).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F (s + t)))).isHermitian
  apply Measure.ext_of_charFun
  ext ξ
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
    charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hsplit : ∀ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
      Complex.exp ((⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s)) q.1) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2, ξ⟫ : ℝ) *
        Complex.I) =
        Complex.exp ((⟪q.1, Bs (At ξ)⟫ : ℝ) * Complex.I) *
          Complex.exp ((⟪q.2, Bt ξ⟫ : ℝ) * Complex.I) := by
    intro q
    rw [inner_add_left,
      inner_toEuclideanCLM_symm (ouDriftMatrix_isHermitian hF.1 t) _ ξ,
      inner_toEuclideanCLM_symm hBs_herm q.1 (At ξ),
      inner_toEuclideanCLM_symm hBt_herm q.2 ξ,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hsplit]
  rw [integral_prod_mul (f := fun x ↦ Complex.exp ((⟪x, Bs (At ξ)⟫ : ℝ) * Complex.I))
      (g := fun y ↦ Complex.exp ((⟪y, Bt ξ⟫ : ℝ) * Complex.I))]
  have hrhs : ∀ y : GaussianSpinConfig n N,
      Complex.exp ((⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (s + t))) y,
          ξ⟫ : ℝ) * Complex.I) =
        Complex.exp ((⟪y, Bst ξ⟫ : ℝ) * Complex.I) := fun y ↦ by
    rw [inner_toEuclideanCLM_symm hBst_herm y ξ]
  simp_rw [hrhs]
  change charFun (stdGaussian (GaussianSpinConfig n N)) (Bs (At ξ)) *
      charFun (stdGaussian (GaussianSpinConfig n N)) (Bt ξ) =
    charFun (stdGaussian (GaussianSpinConfig n N)) (Bst ξ)
  rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hnorm_sq : ∀ v : GaussianSpinConfig n N,
      ‖v‖ ^ 2 = ∑ i : Fin N × Fin n, (v.ofLp i) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hq : ‖Bs (At ξ)‖ ^ 2 + ‖Bt ξ‖ ^ 2 = ‖Bst ξ‖ ^ 2 := by
    rw [hnorm_sq, hnorm_sq, hnorm_sq,
      quadForm_symmetric_matrix_eq (ouCovDiff_posSemidef hF.1 hs) (At ξ),
      quadForm_symmetric_matrix_eq (ouCovDiff_posSemidef hF.1 ht) ξ,
      quadForm_symmetric_matrix_eq (ouCovDiff_posSemidef hF.1 (add_nonneg hs ht)) ξ,
      quadForm_conj_eq (ouDriftMatrix_isHermitian hF.1 t) ξ,
      ← dotProduct_add, ← Matrix.add_mulVec, ouCovDiff_add s t]
  have hqC : ((‖Bs (At ξ)‖ ^ 2 : ℝ) : ℂ) + ((‖Bt ξ‖ ^ 2 : ℝ) : ℂ) =
      ((‖Bst ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hq
  push_cast at hqC ⊢
  linear_combination -hqC / 2

@[simp]
theorem ouMehlerOp_zero (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ)
    (f : GaussianSpinConfig n N → ℝ) (x : GaussianSpinConfig n N) :
    ouMehlerOp n N F 0 f x = f x := by
  rw [ouMehlerOp_def, ouDriftMatrix_zero, ouCovDiff_zero, CFC.sqrt_zero]
  simp

theorem ouMehlerOp_add_of_bounded_continuous {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {f : GaussianSpinConfig n N → ℝ}
    (hf_cont : Continuous f) {C : ℝ} (hf_bd : ∀ x, ‖f x‖ ≤ C)
    (x : GaussianSpinConfig n N) :
    ouMehlerOp n N F (s + t) f x = ouMehlerOp n N F s (ouMehlerOp n N F t f) x := by
  let At := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
  let Ast := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (s + t))
  let Bs := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s))
  let Bt := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t))
  have hA_comp : ∀ z : GaussianSpinConfig n N,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F s) z) = Ast z := fun z ↦ by
    have hadd : ouDriftMatrix n N F (s + t) = ouDriftMatrix n N F t * ouDriftMatrix n N F s := by
      rw [add_comm s t, ouDriftMatrix_add]
    ext p
    dsimp only [Ast]
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
    change (ouDriftMatrix n N F t).mulVec ((ouDriftMatrix n N F s).mulVec z.ofLp) p =
      (ouDriftMatrix n N F (s + t)).mulVec z.ofLp p
    rw [Matrix.mulVec_mulVec, hadd]
  let γ₀ := stdGaussian (GaussianSpinConfig n N)
  have hint_prod : Integrable (fun q : GaussianSpinConfig n N × GaussianSpinConfig n N ↦
      f (Ast x + (At (Bs q.1) + Bt q.2))) (γ₀.prod γ₀) :=
    (integrable_const C).mono' (hf_cont.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ hf_bd _)
  have hrhs : ouMehlerOp n N F s (ouMehlerOp n N F t f) x =
      ∫ q : GaussianSpinConfig n N × GaussianSpinConfig n N,
        (fun z ↦ f (Ast x + z)) (At (Bs q.1) + Bt q.2) ∂(γ₀.prod γ₀) := by
    rw [integral_prod _ hint_prod]
    simp only [ouMehlerOp_def]
    refine integral_congr_ae (ae_of_all _ fun y₁ ↦ integral_congr_ae (ae_of_all _ fun y₂ ↦ ?_))
    dsimp only
    congr 1
    rw [map_add, hA_comp, add_assoc]
  let ψ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
    fun q ↦ At (Bs q.1) + Bt q.2
  have hψ_meas : Measurable ψ := by fun_prop
  rw [hrhs, ← integral_map (φ := ψ) (f := fun z ↦ f (Ast x + z)) hψ_meas.aemeasurable
      (hf_cont.comp (by fun_prop)).aestronglyMeasurable,
    map_prod_stdGaussian_ouCovDiff hF hs ht,
    integral_map (f := fun z ↦ f (Ast x + z)) (by fun_prop : Measurable _).aemeasurable
      (hf_cont.comp (by fun_prop)).aestronglyMeasurable,
    ouMehlerOp_def]

end MehlerAlgebra

/-! ### 2. $L^2(\mu)$ Contraction Semigroup `ouSemigroupL2`, Self-Adjointness, and Ergodicity -/

section L2Semigroup

open scoped Matrix.Norms.L2Operator

private lemma ouCovDiff_norm_le {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ) :
    ‖ouCovDiff n N F t‖ ≤
      ‖gaussianSpinCov n N F‖ * ‖ouDriftMatrix n N F t - 1‖ * (‖ouDriftMatrix n N F t‖ + 1) := by
  let S := gaussianSpinCov n N F
  let A := ouDriftMatrix n N F t
  have hS_herm : S.IsHermitian := (gaussianSpinCov_posDef hF).isHermitian
  have hcomm : Commute S A := commute_gaussianSpinCov_ouDriftMatrix hF.1 t
  have hdecomp : ouCovDiff n N F t = S * (1 - A) * (A + 1) := by
    rw [ouCovDiff_def]
    change gaussianSpinCov n N F - A * gaussianSpinCov n N F * A = S * (1 - A) * (A + 1)
    have h1 : A * S * A = S * (A * A) := by rw [← hcomm.eq, Matrix.mul_assoc]
    change S - A * S * A = S * (1 - A) * (A + 1)
    rw [h1]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one]
    abel_nf
    rw [Matrix.mul_assoc]
  rw [hdecomp]
  have h1A : ‖(1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) - A‖ = ‖A - 1‖ := norm_sub_rev 1 A
  calc ‖S * (1 - A) * (A + 1)‖
      ≤ ‖S * (1 - A)‖ * ‖A + 1‖ := norm_mul_le _ _
    _ ≤ ‖S‖ * ‖1 - A‖ * (‖A‖ + ‖(1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)‖) := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_add_le _ _
    _ ≤ ‖S‖ * ‖A - 1‖ * (‖A‖ + 1) := by
        rw [h1A]
        have hone : ‖(1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
        gcongr

private lemma norm_cfc_sqrt_ouCovDiff_apply_le {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {t : ℝ} (ht : 0 ≤ t) (y : GaussianSpinConfig n N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y‖ ≤
      Real.sqrt ‖ouCovDiff n N F t‖ * ‖y‖ := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y‖ ^ 2 ≤
      (Real.sqrt ‖ouCovDiff n N F t‖ * ‖y‖) ^ 2 := by
    have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y‖ ^ 2 =
        ∑ i : Fin N × Fin n,
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y).ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm, quadForm_symmetric_matrix_eq (ouCovDiff_posSemidef hF.1 ht) y, mul_pow,
      Real.sq_sqrt (norm_nonneg _)]
    have hinner : y.ofLp ⬝ᵥ Matrix.mulVec (ouCovDiff n N F t) y.ofLp =
        ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F t) y⟫ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, Matrix.toEuclideanCLM_apply]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F t)‖ = ‖ouCovDiff n N F t‖ :=
      (Matrix.l2_opNorm_def _).symm
    rw [hinner]
    calc ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F t) y⟫
        ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F t) y‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F t)‖ * ‖y‖) := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖ouCovDiff n N F t‖ * ‖y‖ ^ 2 := by
          rw [hop]; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) y),
    Real.sqrt_nonneg ‖ouCovDiff n N F t‖, norm_nonneg y,
    mul_nonneg (Real.sqrt_nonneg ‖ouCovDiff n N F t‖) (norm_nonneg y)]

theorem memLp_ouMehlerOp_two {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {t : ℝ} (ht : 0 ≤ t) {f : GaussianSpinConfig n N → ℝ}
    (hf : MemLp f 2 (gaussianSpinMeasure n N F)) :
    MemLp (ouMehlerOp n N F t f) 2 (gaussianSpinMeasure n N F) ∧
      eLpNorm (ouMehlerOp n N F t f) 2 (gaussianSpinMeasure n N F) ≤
        eLpNorm f 2 (gaussianSpinMeasure n N F) := by
  let Φ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
    fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) q.1 +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2
  have hΦ_meas : Measurable Φ := by fun_prop
  have hmap : ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ =
      gaussianSpinMeasure n N F :=
    map_prod_gaussianSpinMeasure_stdGaussian_ou hF ht
  have hf_map : MemLp f 2
      (((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ) := by
    rw [hmap]; exact hf
  have hfΦ : MemLp (f ∘ Φ) 2
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) :=
    (memLp_map_measure_iff hf_map.aestronglyMeasurable hΦ_meas.aemeasurable).mp hf_map
  have hfΦ_int1 : Integrable (f ∘ Φ)
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) :=
    hfΦ.integrable one_le_two
  have hfΦ_sq : Integrable (fun q ↦ ‖f (Φ q)‖ ^ 2)
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) := by
    simpa using hfΦ.integrable_norm_rpow'
  have hae_int : ∀ᵐ x ∂gaussianSpinMeasure n N F,
      Integrable (fun y ↦ f (Φ (x, y))) (stdGaussian (GaussianSpinConfig n N)) :=
    hfΦ_int1.prod_right_ae
  have hae_sq : ∀ᵐ x ∂gaussianSpinMeasure n N F,
      Integrable (fun y ↦ ‖f (Φ (x, y))‖ ^ 2) (stdGaussian (GaussianSpinConfig n N)) :=
    hfΦ_sq.prod_right_ae
  have hae_pt : ∀ᵐ x ∂gaussianSpinMeasure n N F,
      ‖ouMehlerOp n N F t f x‖ ^ 2 ≤
        ∫ y, ‖f (Φ (x, y))‖ ^ 2 ∂stdGaussian (GaussianSpinConfig n N) := by
    filter_upwards [hae_int, hae_sq] with x hx1 hx2
    have hnorm_le : ‖ouMehlerOp n N F t f x‖ ≤
        ∫ y, ‖f (Φ (x, y))‖ ∂stdGaussian (GaussianSpinConfig n N) :=
      norm_integral_le_integral_norm _
    set c : ℝ := ∫ y, ‖f (Φ (x, y))‖ ∂stdGaussian (GaussianSpinConfig n N)
    have hvar : 0 ≤ ∫ y, (‖f (Φ (x, y))‖ - c) ^ 2 ∂stdGaussian (GaussianSpinConfig n N) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun y ↦ (‖f (Φ (x, y))‖ - c) ^ 2) =
        fun y ↦ (‖f (Φ (x, y))‖ ^ 2 - 2 * c * ‖f (Φ (x, y))‖) + c ^ 2 := by
      ext y; ring
    rw [hexp, integral_add (f := fun y ↦ ‖f (Φ (x, y))‖ ^ 2 - 2 * c * ‖f (Φ (x, y))‖)
        (g := fun _ ↦ c ^ 2) (hx2.sub (hx1.norm.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub hx2 (hx1.norm.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hvar
    have hcs : c ^ 2 ≤ ∫ y, ‖f (Φ (x, y))‖ ^ 2 ∂stdGaussian (GaussianSpinConfig n N) := by
      change 0 ≤ (∫ y, ‖f (Φ (x, y))‖ ^ 2 ∂stdGaussian (GaussianSpinConfig n N)) -
        2 * c * c + c ^ 2 at hvar
      linarith
    have h0 : 0 ≤ ‖ouMehlerOp n N F t f x‖ := norm_nonneg _
    nlinarith
  have hmeas_op : AEStronglyMeasurable (ouMehlerOp n N F t f) (gaussianSpinMeasure n N F) :=
    hfΦ_int1.aestronglyMeasurable.integral_prod_right'
  have hint_rhs : Integrable (fun x ↦
      ∫ y, ‖f (Φ (x, y))‖ ^ 2 ∂stdGaussian (GaussianSpinConfig n N)) (gaussianSpinMeasure n N F) :=
    hfΦ_sq.integral_prod_left
  have hint_lhs : Integrable (fun x ↦ ‖ouMehlerOp n N F t f x‖ ^ 2) (gaussianSpinMeasure n N F) :=
    hint_rhs.mono' (by fun_prop) (hae_pt.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hmem : MemLp (ouMehlerOp n N F t f) 2 (gaussianSpinMeasure n N F) :=
    (memLp_two_iff_integrable_sq hmeas_op).mpr
      (hint_lhs.congr (ae_of_all _ fun x ↦ by simp [Real.norm_eq_abs, sq_abs]))
  have hint_le : ∫ x, ‖ouMehlerOp n N F t f x‖ ^ 2 ∂gaussianSpinMeasure n N F ≤
      ∫ x, ‖f x‖ ^ 2 ∂gaussianSpinMeasure n N F := by
    have hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) (gaussianSpinMeasure n N F) := by
      simpa using hf.integrable_norm_rpow'
    have hmeas_sq_map : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2)
        (((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ) := by
      rw [hmap]; exact hf_sq.aestronglyMeasurable
    have hmap_int : ∫ q, ‖f (Φ q)‖ ^ 2
        ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) =
        ∫ x, ‖f x‖ ^ 2
          ∂(((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ) :=
      (integral_map (f := fun x ↦ ‖f x‖ ^ 2) hΦ_meas.aemeasurable hmeas_sq_map).symm
    calc ∫ x, ‖ouMehlerOp n N F t f x‖ ^ 2 ∂gaussianSpinMeasure n N F
        ≤ ∫ x, ∫ y, ‖f (Φ (x, y))‖ ^ 2 ∂stdGaussian (GaussianSpinConfig n N)
            ∂gaussianSpinMeasure n N F := integral_mono_ae hint_lhs hint_rhs hae_pt
      _ = ∫ q, ‖f (Φ q)‖ ^ 2
            ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) :=
          (integral_prod _ hfΦ_sq).symm
      _ = ∫ x, ‖f x‖ ^ 2
            ∂(((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ) :=
          hmap_int
      _ = ∫ x, ‖f x‖ ^ 2 ∂gaussianSpinMeasure n N F := by rw [hmap]
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas_op,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hf_sq : Integrable (fun x ↦ ‖f x‖ ^ 2) (gaussianSpinMeasure n N F) := by
    simpa using hf.integrable_norm_rpow'
  have h1 : (∫⁻ x, ‖ouMehlerOp n N F t f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂gaussianSpinMeasure n N F) =
      ENNReal.ofReal (∫ x, ‖ouMehlerOp n N F t f x‖ ^ 2 ∂gaussianSpinMeasure n N F) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
    norm_num
  have h2 : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂gaussianSpinMeasure n N F) =
      ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂gaussianSpinMeasure n N F) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, sq_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
    norm_num
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal hint_le

theorem ouMehlerOp_ae_congr {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {t : ℝ} (ht : 0 ≤ t) {f g : GaussianSpinConfig n N → ℝ}
    (hfg : f =ᵐ[gaussianSpinMeasure n N F] g) :
    ouMehlerOp n N F t f =ᵐ[gaussianSpinMeasure n N F] ouMehlerOp n N F t g := by
  let Φ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
    fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F t) q.1 +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F t)) q.2
  have hmap : ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ =
      gaussianSpinMeasure n N F :=
    map_prod_gaussianSpinMeasure_stdGaussian_ou hF ht
  have hfg' : f =ᵐ[((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))).map Φ]
      g := by rw [hmap]; exact hfg
  have hae_prod : ∀ᵐ q ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))),
      f (Φ q) = g (Φ q) :=
    ae_of_ae_map (by fun_prop : Measurable Φ).aemeasurable hfg'
  filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with x hx
  exact integral_congr_ae hx

/-- The Ornstein–Uhlenbeck operator at time `t : ℝ≥0` as a contraction on
`Lp ℝ 2 (gaussianSpinMeasure n N F)`. -/
def ouSemigroupL2Op (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    (t : ℝ≥0) :
    Lp ℝ 2 (gaussianSpinMeasure n N F) →L[ℝ] Lp ℝ 2 (gaussianSpinMeasure n N F) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1.toLp
          (ouMehlerOp n N F (t : ℝ) f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        let Φ : GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
          fun q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t : ℝ)) q.1 +
            Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t : ℝ))) q.2
        have hmap : ((gaussianSpinMeasure n N F).prod
            (stdGaussian (GaussianSpinConfig n N))).map Φ = gaussianSpinMeasure n N F :=
          map_prod_gaussianSpinMeasure_stdGaussian_ou hF (t := (t : ℝ)) t.2
        have hfg : (⇑(f + g) : GaussianSpinConfig n N → ℝ) =ᵐ[gaussianSpinMeasure n N F]
            ⇑f + ⇑g := Lp.coeFn_add f g
        have hf_map : MemLp (⇑f) 2 (((gaussianSpinMeasure n N F).prod
            (stdGaussian (GaussianSpinConfig n N))).map Φ) := by rw [hmap]; exact Lp.memLp f
        have hg_map : MemLp (⇑g) 2 (((gaussianSpinMeasure n N F).prod
            (stdGaussian (GaussianSpinConfig n N))).map Φ) := by rw [hmap]; exact Lp.memLp g
        have hfΦ : Integrable (⇑f ∘ Φ) ((gaussianSpinMeasure n N F).prod
            (stdGaussian (GaussianSpinConfig n N))) :=
          ((memLp_map_measure_iff hf_map.aestronglyMeasurable
            (by fun_prop : Measurable Φ).aemeasurable).mp hf_map).integrable one_le_two
        have hgΦ : Integrable (⇑g ∘ Φ) ((gaussianSpinMeasure n N F).prod
            (stdGaussian (GaussianSpinConfig n N))) :=
          ((memLp_map_measure_iff hg_map.aestronglyMeasurable
            (by fun_prop : Measurable Φ).aemeasurable).mp hg_map).integrable one_le_two
        filter_upwards [
          MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp (f + g))).1,
          Lp.coeFn_add
            ((memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1.toLp
              (ouMehlerOp n N F (t : ℝ) f))
            ((memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp g)).1.toLp
              (ouMehlerOp n N F (t : ℝ) g)),
          MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1,
          MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp g)).1,
          ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 hfg,
          hfΦ.prod_right_ae, hgΦ.prod_right_ae] with x hx1 hx2 hx3 hx4 hx5 hfx hgx
        simp only [hx1, hx2, hx3, hx4, hx5, ouMehlerOp_def, Pi.add_apply]
        exact integral_add hfx hgx
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply]
        apply Lp.ext
        have hcf : (⇑(c • f) : GaussianSpinConfig n N → ℝ) =ᵐ[gaussianSpinMeasure n N F]
            c • ⇑f := Lp.coeFn_smul c f
        filter_upwards [
          MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp (c • f))).1,
          Lp.coeFn_smul c
            ((memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1.toLp
              (ouMehlerOp n N F (t : ℝ) f)),
          MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1,
          ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 hcf] with x hx1 hx2 hx3 hx4
        simp only [hx1, hx2, hx3, hx4, ouMehlerOp_def, Pi.smul_apply]
        exact integral_const_mul c _ }
    1
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top
        (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).2

@[simp]
theorem ouSemigroupL2Op_apply (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ≥0) (f : Lp ℝ 2 (gaussianSpinMeasure n N F)) :
    ouSemigroupL2Op n N hF t f =
      (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1.toLp
        (ouMehlerOp n N F (t : ℝ) f) := rfl

theorem ouSemigroupL2Op_norm_le_one (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ≥0) :
    ‖ouSemigroupL2Op n N hF t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem ouSemigroupL2Op_coeFn (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ≥0)
    (f : Lp ℝ 2 (gaussianSpinMeasure n N F)) :
    (ouSemigroupL2Op n N hF t f : GaussianSpinConfig n N → ℝ) =ᵐ[gaussianSpinMeasure n N F]
      ouMehlerOp n N F (t : ℝ) f :=
  MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 (Lp.memLp f)).1

theorem ouSemigroupL2Op_toLp (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ≥0)
    {f : GaussianSpinConfig n N → ℝ} (hf : MemLp f 2 (gaussianSpinMeasure n N F)) :
    ouSemigroupL2Op n N hF t (hf.toLp f) =
      (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 hf).1.toLp (ouMehlerOp n N F (t : ℝ) f) := by
  apply Lp.ext
  filter_upwards [ouSemigroupL2Op_coeFn n N hF t (hf.toLp f),
    MemLp.coeFn_toLp (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 hf).1,
    ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 (MemLp.coeFn_toLp hf)] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

theorem ouSemigroupL2Op_zero (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) :
    ouSemigroupL2Op n N hF 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 (gaussianSpinMeasure n N F)) := by
  ext1 f
  rw [ContinuousLinearMap.id_apply]
  apply Lp.ext
  filter_upwards [ouSemigroupL2Op_coeFn n N hF 0 f] with x hx
  rw [hx, NNReal.coe_zero, ouMehlerOp_zero]

theorem ouSemigroupL2Op_add (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (s t : ℝ≥0) :
    ouSemigroupL2Op n N hF (s + t) =
      (ouSemigroupL2Op n N hF s).comp (ouSemigroupL2Op n N hF t) := by
  have hbd : ∀ (g : GaussianSpinConfig n N → ℝ) (hg_cont : Continuous g) {C : ℝ}
      (hg_bd : ∀ x, ‖g x‖ ≤ C) (hg_mem : MemLp g 2 (gaussianSpinMeasure n N F)),
      ouSemigroupL2Op n N hF (s + t) (hg_mem.toLp g) =
        ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t (hg_mem.toLp g)) := by
    intro g hg_cont C hg_bd hg_mem
    have htg_cont : Continuous (ouMehlerOp n N F (t : ℝ) g) := by
      rw [funext (ouMehlerOp_def n N F (t : ℝ) g)]
      refine continuous_of_dominated
        (fun x ↦ (hg_cont.comp (by fun_prop)).aestronglyMeasurable)
        (fun _ ↦ ae_of_all _ fun _ ↦ hg_bd _)
        (integrable_const C) (ae_of_all _ fun y ↦ hg_cont.comp (by fun_prop))
    have htg_bd : ∀ x, ‖ouMehlerOp n N F (t : ℝ) g x‖ ≤ C := fun x ↦ by
      rw [ouMehlerOp_def]
      calc ‖∫ y, g (Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t : ℝ)) x +
              Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t : ℝ))) y)
            ∂stdGaussian (GaussianSpinConfig n N)‖
          ≤ C * (stdGaussian (GaussianSpinConfig n N)).real univ :=
            norm_integral_le_of_norm_le_const (ae_of_all _ fun _ ↦ hg_bd _)
        _ = C := by simp
    apply Lp.ext
    filter_upwards [ouSemigroupL2Op_coeFn n N hF (s + t) (hg_mem.toLp g),
      ouSemigroupL2Op_coeFn n N hF s (ouSemigroupL2Op n N hF t (hg_mem.toLp g)),
      ouMehlerOp_ae_congr hF (t := ((s + t : ℝ≥0) : ℝ)) (s + t).2 (MemLp.coeFn_toLp hg_mem),
      ouMehlerOp_ae_congr hF (t := (s : ℝ)) s.2
        ((ouSemigroupL2Op_coeFn n N hF t (hg_mem.toLp g)).trans
          (ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 (MemLp.coeFn_toLp hg_mem)))] with
      x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4, NNReal.coe_add]
    exact ouMehlerOp_add_of_bounded_continuous hF s.2 t.2 hg_cont hg_bd x
  ext1 f
  rw [ContinuousLinearMap.comp_apply, ← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨C, hC⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hfg_norm : ‖f - hg_mem.toLp g‖ ≤ ε / 2 := by
    rw [Lp.norm_def]
    have hae : (⇑(f - hg_mem.toLp g) : GaussianSpinConfig n N → ℝ) =ᵐ[gaussianSpinMeasure n N F]
        ⇑f - g :=
      (Lp.coeFn_sub f (hg_mem.toLp g)).trans ((ae_eq_refl _).sub (MemLp.coeFn_toLp hg_mem))
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hg_dist).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)
  have h1 : ‖ouSemigroupL2Op n N hF (s + t) f -
      ouSemigroupL2Op n N hF (s + t) (hg_mem.toLp g)‖ ≤ ε / 2 := by
    rw [← map_sub]
    calc ‖ouSemigroupL2Op n N hF (s + t) (f - hg_mem.toLp g)‖
        ≤ ‖ouSemigroupL2Op n N hF (s + t)‖ * ‖f - hg_mem.toLp g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε / 2) := mul_le_mul (ouSemigroupL2Op_norm_le_one n N hF _) hfg_norm
          (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _
  have h2 : ‖ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t (hg_mem.toLp g)) -
      ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t f)‖ ≤ ε / 2 := by
    rw [← map_sub, ← map_sub]
    calc ‖ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t (hg_mem.toLp g - f))‖
        ≤ ‖ouSemigroupL2Op n N hF s‖ * ‖ouSemigroupL2Op n N hF t (hg_mem.toLp g - f)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖ouSemigroupL2Op n N hF t‖ * ‖hg_mem.toLp g - f‖) :=
          mul_le_mul (ouSemigroupL2Op_norm_le_one n N hF _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * (ε / 2)) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (ouSemigroupL2Op_norm_le_one n N hF _) hfg_norm (norm_nonneg _) zero_le_one)
            zero_le_one
      _ = ε / 2 := by ring
  calc ‖ouSemigroupL2Op n N hF (s + t) f -
          ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t f)‖
      ≤ ‖ouSemigroupL2Op n N hF (s + t) f - ouSemigroupL2Op n N hF (s + t) (hg_mem.toLp g)‖ +
          ‖ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t (hg_mem.toLp g)) -
            ouSemigroupL2Op n N hF s (ouSemigroupL2Op n N hF t f)‖ := by
          rw [← hbd g hg_cont hC hg_mem]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

private lemma integrable_sum_of_forall_ou {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {g : κ → α → ℝ} (hg : ∀ k ∈ s, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ s, g k x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ k ∈ insert a s, g k x) = fun x ↦ g a x + ∑ k ∈ s, g k x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

private lemma integrable_norm_stdGaussian {n N : ℕ} :
    Integrable (fun y : GaussianSpinConfig n N ↦ ‖y‖) (stdGaussian (GaussianSpinConfig n N)) := by
  have hcoord : ∀ p : Fin N × Fin n,
      Integrable (fun y : GaussianSpinConfig n N ↦ |y.ofLp p|)
        (stdGaussian (GaussianSpinConfig n N)) := fun p ↦ by
    have hdual := ProbabilityTheory.IsGaussian.integrable_dual
      (μ := stdGaussian (GaussianSpinConfig n N))
      (innerSL ℝ (EuclideanSpace.single p (1 : ℝ)))
    refine hdual.norm.congr (ae_of_all _ fun y ↦ ?_)
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hsum : Integrable (fun y : GaussianSpinConfig n N ↦ ∑ p : Fin N × Fin n, |y.ofLp p|)
      (stdGaussian (GaussianSpinConfig n N)) :=
    integrable_sum_of_forall_ou Finset.univ fun p _ ↦ hcoord p
  refine hsum.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hsq : ‖y‖ ^ 2 ≤ (∑ p : Fin N × Fin n, |y.ofLp p|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq_abs : (∑ p : Fin N × Fin n, ‖y.ofLp p‖ ^ 2) =
        ∑ p : Fin N × Fin n, |y.ofLp p| ^ 2 := by
      simp [Real.norm_eq_abs]
    rw [hsq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ abs_nonneg _
  nlinarith [norm_nonneg y, Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) ↦ abs_nonneg (y.ofLp p)]

theorem ouSemigroupL2Op_continuousAt_zero (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (f : Lp ℝ 2 (gaussianSpinMeasure n N F)) :
    ContinuousAt (fun t : ℝ≥0 ↦ ouSemigroupL2Op n N hF t f) 0 := by
  let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
    .restrictScalars ℚ ℝ _
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (div_pos hε zero_lt_four)).ne'
  obtain ⟨C, hC⟩ := hg_supp.exists_bound_of_continuous hg_cont
  have hfg_norm : ‖f - hg_mem.toLp g‖ ≤ ε / 4 := by
    rw [Lp.norm_def]
    have hae : (⇑(f - hg_mem.toLp g) : GaussianSpinConfig n N → ℝ) =ᵐ[gaussianSpinMeasure n N F]
        ⇑f - g :=
      (Lp.coeFn_sub f (hg_mem.toLp g)).trans ((ae_eq_refl _).sub (MemLp.coeFn_toLp hg_mem))
    rw [eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hg_dist).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hε.le zero_le_four))
  let Φ : ℝ≥0 → GaussianSpinConfig n N × GaussianSpinConfig n N → GaussianSpinConfig n N :=
    fun t q ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t : ℝ)) q.1 +
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t : ℝ))) q.2
  let M_bd : ℝ := (2 * max C 0) ^ 2
  have h2C_nn : 0 ≤ 2 * max C 0 := mul_nonneg zero_le_two (le_max_right C 0)
  have hsq_le_M : ∀ (t : ℝ≥0) (q : GaussianSpinConfig n N × GaussianSpinConfig n N),
      (g (Φ t q) - g q.1) ^ 2 ≤ M_bd := fun t q ↦ by
    have h1 : |g (Φ t q) - g q.1| ≤ 2 * max C 0 := by
      calc |g (Φ t q) - g q.1| ≤ |g (Φ t q)| + |g q.1| := abs_sub _ _
        _ ≤ max C 0 + max C 0 := add_le_add ((hC _).trans (le_max_left _ _))
            ((hC q.1).trans (le_max_left _ _))
        _ = 2 * max C 0 := by ring
    have hsq : |g (Φ t q) - g q.1| ^ 2 ≤ M_bd := by
      dsimp only [M_bd]; nlinarith [abs_nonneg (g (Φ t q) - g q.1)]
    simpa only [sq_abs] using hsq
  have hdom_int : Integrable (fun _ : GaussianSpinConfig n N × GaussianSpinConfig n N ↦ M_bd)
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) :=
    integrable_const M_bd
  have ht_lim : Tendsto
      (fun t : ℝ≥0 ↦ ∫ q, (g (Φ t q) - g q.1) ^ 2
        ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))))
      (𝓝 0) (𝓝 0) := by
    have h0 : ∫ q : GaussianSpinConfig n N × GaussianSpinConfig n N, (g (Φ 0 q) - g q.1) ^ 2
        ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) = 0 := by
      simp [Φ, ouDriftMatrix_zero, ouCovDiff_zero, CFC.sqrt_zero]
    rw [← h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_bd)
      (Eventually.of_forall fun t ↦ by
        have hcont_t : Continuous (fun q ↦ (g (Φ t q) - g q.1) ^ 2) := by
          dsimp only [Φ]; fun_prop
        exact hcont_t.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le_M t q)
      hdom_int
      (ae_of_all _ fun q ↦ ?_)
    have hA_tend : Tendsto (fun t : ℝ≥0 ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t : ℝ)) q.1) (𝓝 0) (𝓝 q.1) := by
      have hA_cont : Continuous (fun t : ℝ≥0 ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F (t : ℝ)) q.1) := by
        simp_rw [ouDriftMatrix_def]; fun_prop
      simpa [ouDriftMatrix_zero] using (hA_cont.continuousAt (x := (0 : ℝ≥0))).tendsto
    have hB_tend : Tendsto (fun t : ℝ≥0 ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F (t : ℝ))) q.2) (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC_cont : Continuous (fun t : ℝ≥0 ↦ Real.sqrt ‖ouCovDiff n N F (t : ℝ)‖ * ‖q.2‖) := by
        simp_rw [ouCovDiff_def, ouDriftMatrix_def]; fun_prop
      have hC_tend : Tendsto (fun t : ℝ≥0 ↦ Real.sqrt ‖ouCovDiff n N F (t : ℝ)‖ * ‖q.2‖)
          (𝓝 0) (𝓝 0) := by
        simpa [ouCovDiff_zero] using (hC_cont.continuousAt (x := (0 : ℝ≥0))).tendsto
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun t ↦ norm_cfc_sqrt_ouCovDiff_apply_le hF t.2 q.2) hC_tend
    have hΦ_tend : Tendsto (fun t : ℝ≥0 ↦ (g (Φ t q) - g q.1) ^ 2) (𝓝 0) (𝓝 0) := by
      have hadd := hA_tend.add hB_tend
      rw [add_zero] at hadd
      have hsub := ((hg_cont.continuousAt.tendsto.comp hadd).sub
        (tendsto_const_nhds (x := g q.1))).pow 2
      simpa only [Function.comp_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] using hsub
    simpa [Φ, ouDriftMatrix_zero, ouCovDiff_zero, CFC.sqrt_zero] using hΦ_tend
  have hsmall :=
    ht_lim.eventually (Metric.ball_mem_nhds 0 (sq_pos_of_pos (div_pos hε zero_lt_four)))
  rw [Metric.eventually_nhds_iff] at hsmall
  obtain ⟨δ, hδ_pos, hδ⟩ := hsmall
  refine ⟨δ, hδ_pos, fun {t} ht ↦ ?_⟩
  have ht_sq : ∫ q, (g (Φ t q) - g q.1) ^ 2
      ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) < (ε / 4) ^ 2 := by
    have hb := hδ ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hb
    exact hb
  have hsq_int : Integrable (fun q ↦ (g (Φ t q) - g q.1) ^ 2)
      ((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) :=
    hdom_int.mono' (by dsimp only [Φ]; fun_prop) (ae_of_all _ fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le_M t q)
  have hg_op_norm : ‖ouSemigroupL2Op n N hF t (hg_mem.toLp g) - hg_mem.toLp g‖ ≤ ε / 4 := by
    have hdiff_mem : MemLp (ouMehlerOp n N F (t : ℝ) g - g) 2 (gaussianSpinMeasure n N F) :=
      (memLp_ouMehlerOp_two hF (t := (t : ℝ)) t.2 hg_mem).1.sub hg_mem
    have hae : (⇑(ouSemigroupL2Op n N hF t (hg_mem.toLp g) - hg_mem.toLp g) :
        GaussianSpinConfig n N → ℝ) =ᵐ[gaussianSpinMeasure n N F]
        ouMehlerOp n N F (t : ℝ) g - g := by
      filter_upwards [Lp.coeFn_sub (ouSemigroupL2Op n N hF t (hg_mem.toLp g)) (hg_mem.toLp g),
        ouSemigroupL2Op_coeFn n N hF t (hg_mem.toLp g),
        ouMehlerOp_ae_congr hF (t := (t : ℝ)) t.2 (MemLp.coeFn_toLp hg_mem),
        MemLp.coeFn_toLp hg_mem] with x hx1 hx2 hx3 hx4
      simp only [hx1, hx2, hx3, hx4, Pi.sub_apply]
    have hpt_sq : ∀ x : GaussianSpinConfig n N,
        (ouMehlerOp n N F (t : ℝ) g x - g x) ^ 2 ≤
          ∫ y, (g (Φ t (x, y)) - g x) ^ 2 ∂stdGaussian (GaussianSpinConfig n N) := by
      intro x
      have hint1 : Integrable (fun y ↦ g (Φ t (x, y))) (stdGaussian (GaussianSpinConfig n N)) :=
        (integrable_const (max C 0)).mono' (by dsimp only [Φ]; fun_prop)
          (ae_of_all _ fun _ ↦ (hC _).trans (le_max_left _ _))
      have hint2 : Integrable (fun y ↦ (g (Φ t (x, y)) - g x) ^ 2)
          (stdGaussian (GaussianSpinConfig n N)) :=
        (integrable_const M_bd).mono' (by dsimp only [Φ]; fun_prop)
          (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le_M t (x, y))
      have hsub : ouMehlerOp n N F (t : ℝ) g x - g x =
          ∫ y, (g (Φ t (x, y)) - g x) ∂stdGaussian (GaussianSpinConfig n N) := by
        calc ouMehlerOp n N F (t : ℝ) g x - g x
            = (∫ y, g (Φ t (x, y)) ∂stdGaussian _) - (∫ _, g x ∂stdGaussian _) := by
              simp [ouMehlerOp_def, Φ]
          _ = ∫ y, (g (Φ t (x, y)) - g x) ∂stdGaussian _ :=
              (integral_sub hint1 (integrable_const (g x))).symm
      set c := ∫ y, (g (Φ t (x, y)) - g x) ∂stdGaussian (GaussianSpinConfig n N)
      have hvar : 0 ≤ ∫ y, ((g (Φ t (x, y)) - g x) - c) ^ 2
          ∂stdGaussian (GaussianSpinConfig n N) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun y ↦ ((g (Φ t (x, y)) - g x) - c) ^ 2) =
          fun y ↦ ((g (Φ t (x, y)) - g x) ^ 2 - 2 * c * (g (Φ t (x, y)) - g x)) + c ^ 2 := by
        ext y; ring
      rw [hexp, integral_add
          (f := fun y ↦ (g (Φ t (x, y)) - g x) ^ 2 - 2 * c * (g (Φ t (x, y)) - g x))
          (g := fun _ ↦ c ^ 2) (hint2.sub ((hint1.sub (integrable_const (g x))).const_mul (2 * c)))
          (integrable_const (c ^ 2)),
        integral_sub (f := fun y ↦ (g (Φ t (x, y)) - g x) ^ 2)
          (g := fun y ↦ 2 * c * (g (Φ t (x, y)) - g x))
          hint2 ((hint1.sub (integrable_const (g x))).const_mul (2 * c)),
        integral_const_mul, integral_const, probReal_univ, one_smul] at hvar
      change 0 ≤ (∫ y, (g (Φ t (x, y)) - g x) ^ 2 ∂stdGaussian _) - 2 * c * c + c ^ 2 at hvar
      rw [hsub]
      linarith
    have hint_diff_sq : ∫ x, (ouMehlerOp n N F (t : ℝ) g x - g x) ^ 2 ∂gaussianSpinMeasure n N F ≤
        (ε / 4) ^ 2 := by
      calc ∫ x, (ouMehlerOp n N F (t : ℝ) g x - g x) ^ 2 ∂gaussianSpinMeasure n N F
          ≤ ∫ x, ∫ y, (g (Φ t (x, y)) - g x) ^ 2 ∂stdGaussian (GaussianSpinConfig n N)
              ∂gaussianSpinMeasure n N F :=
            integral_mono
              (by simpa [Real.norm_eq_abs, sq_abs] using hdiff_mem.integrable_norm_rpow')
              hsq_int.integral_prod_left hpt_sq
        _ = ∫ q, (g (Φ t q) - g q.1) ^ 2
              ∂((gaussianSpinMeasure n N F).prod (stdGaussian (GaussianSpinConfig n N))) :=
            (integral_prod _ hsq_int).symm
        _ ≤ (ε / 4) ^ 2 := ht_sq.le
    rw [Lp.norm_def, eLpNorm_congr_ae hae,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hdiff_mem.aestronglyMeasurable]
    have hlint : (∫⁻ x, ‖(ouMehlerOp n N F (t : ℝ) g - g) x‖ₑ ^ (2 : ℝ≥0∞).toReal
        ∂gaussianSpinMeasure n N F) =
        ENNReal.ofReal (∫ x, (ouMehlerOp n N F (t : ℝ) g x - g x) ^ 2
          ∂gaussianSpinMeasure n N F) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (by simpa [Real.norm_eq_abs, sq_abs] using hdiff_mem.integrable_norm_rpow')
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.sub_apply, ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two]
      norm_num
    rw [hlint, ENNReal.toReal_ofNat]
    have hpow_le : (ENNReal.ofReal (∫ x, (ouMehlerOp n N F (t : ℝ) g x - g x) ^ 2
        ∂gaussianSpinMeasure n N F)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (ε / 4) := by
      calc (ENNReal.ofReal (∫ x, (ouMehlerOp n N F (t : ℝ) g x - g x) ^ 2
            ∂gaussianSpinMeasure n N F)) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal ((ε / 4) ^ 2)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hint_diff_sq) (by norm_num)
        _ = ENNReal.ofReal (((ε / 4) ^ 2) ^ (1 / 2 : ℝ)) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
        _ = ENNReal.ofReal (ε / 4) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hε.le zero_le_four)]
            norm_num
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow_le).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hε.le zero_le_four))
  have h1 : ‖ouSemigroupL2Op n N hF t f - ouSemigroupL2Op n N hF t (hg_mem.toLp g)‖ ≤ ε / 4 := by
    rw [← map_sub]
    calc ‖ouSemigroupL2Op n N hF t (f - hg_mem.toLp g)‖
        ≤ ‖ouSemigroupL2Op n N hF t‖ * ‖f - hg_mem.toLp g‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (ε / 4) := mul_le_mul (ouSemigroupL2Op_norm_le_one n N hF t) hfg_norm
          (norm_nonneg _) zero_le_one
      _ = ε / 4 := one_mul _
  rw [ouSemigroupL2Op_zero, ContinuousLinearMap.id_apply, dist_eq_norm]
  calc ‖ouSemigroupL2Op n N hF t f - f‖
      ≤ ‖ouSemigroupL2Op n N hF t f - ouSemigroupL2Op n N hF t (hg_mem.toLp g)‖ +
          ‖ouSemigroupL2Op n N hF t (hg_mem.toLp g) - hg_mem.toLp g‖ +
          ‖hg_mem.toLp g - f‖ := by
          calc ‖ouSemigroupL2Op n N hF t f - f‖
              ≤ ‖ouSemigroupL2Op n N hF t f - hg_mem.toLp g‖ + ‖hg_mem.toLp g - f‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ‖ouSemigroupL2Op n N hF t f - ouSemigroupL2Op n N hF t (hg_mem.toLp g)‖ +
                  ‖ouSemigroupL2Op n N hF t (hg_mem.toLp g) - hg_mem.toLp g‖ +
                  ‖hg_mem.toLp g - f‖ := by
                gcongr
                exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by
        rw [norm_sub_rev (hg_mem.toLp g) f]
        exact add_le_add (add_le_add h1 hg_op_norm) hfg_norm
    _ < ε := by linarith

/-- The Ornstein–Uhlenbeck contraction semigroup on `Lp ℝ 2 (gaussianSpinMeasure n N F)`
(Herbst, Section 3, line 518). -/
def ouSemigroupL2 (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (gaussianSpinMeasure n N F)) where
  toFun := ouSemigroupL2Op n N hF
  map_zero' := ouSemigroupL2Op_zero n N hF
  map_add' := ouSemigroupL2Op_add n N hF
  continuousAt_zero' := ouSemigroupL2Op_continuousAt_zero n N hF
  contracting t := ouSemigroupL2Op_norm_le_one n N hF t

@[simp]
theorem ouSemigroupL2_apply (n N : ℕ) {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : IsFerromagneticCoupling F) (t : ℝ≥0) (f : Lp ℝ 2 (gaussianSpinMeasure n N F)) :
    ouSemigroupL2 n N hF t f = ouSemigroupL2Op n N hF t f := rfl

end L2Semigroup

end Papers.arxiv_2209_11850
end
