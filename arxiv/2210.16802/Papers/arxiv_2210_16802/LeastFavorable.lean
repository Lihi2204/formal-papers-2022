module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenglun Yi, Mattia Zorzi, "Robust
   fixed-lag smoothing under model perturbations", arXiv:2210.16802v1,
   https://arxiv.org/abs/2210.16802. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2210_16802.Model
public import Papers.arxiv_2210_16802.RiskSensitivity
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Least-Favorable Model, Backward Recursion, and Tilting Factorization

This module formalizes Algorithm 3, the augmented least-favorable
system matrices, Schur-complement backward well-posedness and
positive definiteness (`K̃_{v_t} > 0` and `Ṽ_t⁻¹ - Ω̃_t⁻¹ > 0`), the completing-the-square
and multi-step Gaussian tilting factorization, and the reduction from the augmented
least-favorable model (`\ref{least_favorable_model}`) to the state-space least-favorable
model (`\ref{LF_x}`) of Shenglun Yi and Mattia Zorzi, *Robust fixed-lag smoothing under
model perturbations* (`arXiv:2210.16802v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_16802.LFIdx` (imported from `Defs.lean`): joint index
  `AugIdx L n ⊕ AugIdx L n` for the least-favorable state vector
  $\eta_t = [\xi_t^\top, \tilde e_t^\top]^\top$.
* `Papers.arxiv_2210_16802.psdLowerFactor`, `lfOmegaInv`, `lfWInv`, `lfNoiseCov`,
  `lfNoiseGain`, `lfNoiseFactor`: Algorithm 3 backward recursion yielding
  $\tilde\Omega_t^{-1}$, $W_{t+1}^{-1}$, $\tilde K_{v_t}$, $\tilde S_t$, and canonical
  lower-triangular square-root factor $L_t$ with $L_t L_t^\top = \tilde K_{v_t}$.
* `Papers.arxiv_2210_16802.lfA`, `lfB`, `lfC`, `lfD`: augmented least-favorable
  matrices $\bar A_t, \bar B_t, \bar C_t, \bar D_t$ of Eq. (`\ref{matrices_LF}`).
* `Papers.arxiv_2210_16802.posDef_lfNoiseCov_and_inv_sub_omega`,
  `rflsCovSeq`, `rflsRiccatiSeq`, `rflsGainSeq`, `rflsThetaSeq`,
  `rfls_backward_invariant`, `rfls_backward_wellPosed`: Schur-complement well-posedness
  and positive definiteness of Algorithm 3 along Algorithm 1.
* `Papers.arxiv_2210_16802.lf_completing_the_square`, `lf_gaussian_tilt_step`,
  `lf_gaussian_tilt_horizon`, `lf_gaussian_tilt_horizon_rfls`, `lf_zero_theta`:
  completing-the-square identity, multi-step Gaussian tilting factorization (general and
  along Algorithm 1), and nominal recovery when $\theta_t = 0$.
* `Papers.arxiv_2210_16802.lfStateTraj`, `lfOutputTraj`, `lfXi`, `lfErr`,
  `lfTraj_stateSpace_reduction`, `lfTraj_error_consistent`: reduction of
  (`\ref{least_favorable_model}`) to the non-augmented state-space model (`\ref{LF_x}`).

## Source correspondence

* `\label{least_favorable_model}`, `\label{matrices_LF}` (`Final-FI-D-21-01970.tex:799-817`):
  `LFIdx` (from `Defs.lean`), `lfA`, `lfB`, `lfC`, `lfD`, `lfStateTraj`, `lfOutputTraj`.
* Algorithm 3 (`\label{code:least}`, `Final-FI-D-21-01970.tex:819-836`):
  `lfOmegaInv`, `lfWInv`, `lfNoiseCov`, `lfNoiseGain`, `lfNoiseFactor`,
  `rfls_backward_wellPosed`.
* State-space reduction (`\label{LF_x}`, `Final-FI-D-21-01970.tex:838-846`):
  `lfTraj_stateSpace_reduction`, `lfTraj_error_consistent`.
-/

public section

open Matrix
open scoped MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2210_16802

/-! ### Private Matrix Helpers -/

private lemma real_transpose_eq_of_isHermitian {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : Aᵀ = A := by
  ext i j
  simpa using (hA.apply j i).symm

private lemma posSemidef_transpose_mul_self {ι κ : Type*} [Fintype ι]
    (A : Matrix ι κ ℝ) : (Aᵀ * A).PosSemidef := by
  classical
  have h1 : (1 : Matrix ι ι ℝ).PosSemidef := Matrix.PosSemidef.one
  simpa [Matrix.one_mul, Matrix.conjTranspose_eq_transpose_of_trivial] using
    h1.conjTranspose_mul_mul_same A

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma dotProduct_sq_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  have hcs := abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  have hsq : (⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫) ^ 2 ≤
      ‖WithLp.toLp 2 u‖ ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hinner : ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫ = u ⬝ᵥ v := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hnu : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  have hnv : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
  rwa [hinner, hnu, hnv] at hsq

private lemma dotProduct_mulVec_symm_comm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  have hMt : Mᵀ = M := real_transpose_eq_of_isHermitian hM
  calc u ⬝ᵥ M *ᵥ v = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
    _ = v ⬝ᵥ (u ᵥ* M) := dotProduct_comm _ _
    _ = v ⬝ᵥ Mᵀ *ᵥ u := by rw [Matrix.mulVec_transpose]
    _ = v ⬝ᵥ M *ᵥ u := by rw [hMt]

private lemma dotProduct_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) :
    u ⬝ᵥ A *ᵥ v = (Aᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma posDef_one_sub_transpose_mul_of_posDef_one_sub_mul_transpose
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (h : (1 - X * Xᵀ).PosDef) :
    (1 - Xᵀ * X).PosDef := by
  have hHerm : (1 - Xᵀ * X).IsHermitian :=
    Matrix.isHermitian_one.sub (posSemidef_transpose_mul_self X).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  have hz_pos : 0 < z ⬝ᵥ z := dotProduct_self_pos_of_ne_zero hz
  have hquad : star z ⬝ᵥ (1 - Xᵀ * X) *ᵥ z = z ⬝ᵥ z - (X *ᵥ z) ⬝ᵥ (X *ᵥ z) := by
    rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    congr 1
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mul, Matrix.transpose_transpose]
  rw [hquad]
  set y : ι → ℝ := X *ᵥ z
  by_cases hy : y = 0
  · simp [hy, hz_pos]
  · have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy
    have h1y := h.dotProduct_mulVec_pos hy
    have h1y' : 0 < y ⬝ᵥ y - (Xᵀ *ᵥ y) ⬝ᵥ (Xᵀ *ᵥ y) := by
      have hrew : star y ⬝ᵥ (1 - X * Xᵀ) *ᵥ y = y ⬝ᵥ y - (Xᵀ *ᵥ y) ⬝ᵥ (Xᵀ *ᵥ y) := by
        rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        congr 1
        rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mul]
      rwa [hrew] at h1y
    have hlt : (Xᵀ *ᵥ y) ⬝ᵥ (Xᵀ *ᵥ y) < y ⬝ᵥ y := sub_pos.mp h1y'
    have hdot : y ⬝ᵥ y = (Xᵀ *ᵥ y) ⬝ᵥ z := dotProduct_transpose_mul X y z
    have hcs : (y ⬝ᵥ y) ^ 2 ≤ ((Xᵀ *ᵥ y) ⬝ᵥ (Xᵀ *ᵥ y)) * (z ⬝ᵥ z) := by
      rw [hdot]; exact dotProduct_sq_le (Xᵀ *ᵥ y) z
    have hstrict : (y ⬝ᵥ y) * (y ⬝ᵥ y) < (y ⬝ᵥ y) * (z ⬝ᵥ z) := by
      calc (y ⬝ᵥ y) * (y ⬝ᵥ y) = (y ⬝ᵥ y) ^ 2 := (sq _).symm
        _ ≤ ((Xᵀ *ᵥ y) ⬝ᵥ (Xᵀ *ᵥ y)) * (z ⬝ᵥ z) := hcs
        _ < (y ⬝ᵥ y) * (z ⬝ᵥ z) := mul_lt_mul_of_pos_right hlt hz_pos
    have hylt : y ⬝ᵥ y < z ⬝ᵥ z := lt_of_mul_lt_mul_left hstrict hy_pos.le
    linarith

private lemma posDef_fromBlocks_schur₂₂
    {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D : Matrix κ κ ℝ}
    (hM : (Matrix.fromBlocks A B Bᵀ D).PosDef) :
    D.PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  let _ := Fintype.ofFinite ι
  have hD : D.PosDef := by
    have hsub : D = (Matrix.fromBlocks A B Bᵀ D).submatrix Sum.inr Sum.inr := by
      ext i j; simp
    rw [hsub]
    exact hM.submatrix Sum.inr_injective
  have hD_det : IsUnit D.det := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  have hD_inv_mul : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hD_mul_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hD_inv_symm : D⁻¹ᵀ = D⁻¹ := real_transpose_eq_of_isHermitian hD.inv.isHermitian
  have hU_inj : Function.Injective (Matrix.blockUpperShear (-(B * D⁻¹))).vecMul := by
    intro x y hxy
    have hmul := congrArg (· ᵥ* Matrix.blockUpperShear (B * D⁻¹)) hxy
    simpa only [Matrix.vecMul_vecMul, ← Matrix.blockUpperShear_add, neg_add_cancel,
      Matrix.blockUpperShear_zero, Matrix.vecMul_one] using hmul
  have hcong :
      (Matrix.blockUpperShear (-(B * D⁻¹)) * Matrix.fromBlocks A B Bᵀ D *
        (Matrix.blockUpperShear (-(B * D⁻¹)))ᴴ).PosDef :=
    hM.mul_mul_conjTranspose_same hU_inj
  have hdiag :
      Matrix.blockUpperShear (-(B * D⁻¹)) * Matrix.fromBlocks A B Bᵀ D *
          (Matrix.blockUpperShear (-(B * D⁻¹)))ᴴ =
        Matrix.fromBlocks (A - B * D⁻¹ * Bᵀ) 0 0 D := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_blockUpperShear,
      Matrix.blockUpperShear_def, Matrix.blockLowerShear_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_mul,
      hD_inv_symm, zero_add]
    have h12 : B + -(B * D⁻¹ * D) = 0 := by
      rw [Matrix.mul_assoc, hD_inv_mul, Matrix.mul_one, add_neg_cancel]
    have h21 : Bᵀ + -(D * (D⁻¹ * Bᵀ)) = 0 := by
      rw [← Matrix.mul_assoc, hD_mul_inv, Matrix.one_mul, add_neg_cancel]
    have h11 : A + -(B * D⁻¹ * Bᵀ) + -((B + -(B * D⁻¹ * D)) * (D⁻¹ * Bᵀ)) =
        A - B * D⁻¹ * Bᵀ := by
      rw [h12, Matrix.zero_mul, neg_zero, add_zero, sub_eq_add_neg]
    congr 1
  rw [hdiag] at hcong
  have hS : (A - B * D⁻¹ * Bᵀ).PosDef := by
    have hsub : A - B * D⁻¹ * Bᵀ =
        (Matrix.fromBlocks (A - B * D⁻¹ * Bᵀ) 0 0 D).submatrix Sum.inl Sum.inl := by
      ext i j; simp
    rw [hsub]
    exact hcong.submatrix Sum.inl_injective
  exact ⟨hD, hS⟩

private lemma real_inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  rfl

private lemma real_norm_sq_eq_dotProduct {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma posDef_of_mul_transpose_self_posDef {ι : Type*} [Fintype ι]
    {SV V : Matrix ι ι ℝ} (hV : V.PosDef) (hSV_psd : SV.PosSemidef)
    (hSV_sq : SV * SVᵀ = V) : SV.PosDef := by
  classical
  have hSV_symm : SVᵀ = SV := real_transpose_eq_of_isHermitian hSV_psd.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSV_psd.isHermitian fun x hx ↦ ?_
  have hnn : 0 ≤ star x ⬝ᵥ SV *ᵥ x := hSV_psd.dotProduct_mulVec_nonneg x
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hSVx : SV *ᵥ x = 0 := by
      set y := CFC.sqrt SV *ᵥ x
      have hy_psd : (CFC.sqrt SV).PosSemidef :=
        Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SV)
      have hy_sq : CFC.sqrt SV * (CFC.sqrt SV)ᵀ = SV := hSV_psd.sqrt_mul_transpose_sqrt
      have hy_symm : (CFC.sqrt SV)ᵀ = CFC.sqrt SV :=
        real_transpose_eq_of_isHermitian hy_psd.isHermitian
      have hy_sq' : CFC.sqrt SV * CFC.sqrt SV = SV := by rwa [hy_symm] at hy_sq
      have hy0 : y ⬝ᵥ y = 0 := by
        have hrew : y ⬝ᵥ y = star x ⬝ᵥ SV *ᵥ x := by
          calc y ⬝ᵥ y = y ⬝ᵥ (CFC.sqrt SV *ᵥ x) := rfl
            _ = ((CFC.sqrt SV)ᵀ *ᵥ y) ⬝ᵥ x := dotProduct_transpose_mul (CFC.sqrt SV) y x
            _ = (SV *ᵥ x) ⬝ᵥ x := by
                rw [hy_symm, show y = CFC.sqrt SV *ᵥ x from rfl, Matrix.mulVec_mulVec, hy_sq']
            _ = star x ⬝ᵥ SV *ᵥ x := by rw [star_trivial, dotProduct_comm]
        linarith
      have hy_eq : y = 0 := by
        by_contra hne
        linarith [dotProduct_self_pos_of_ne_zero hne]
      calc SV *ᵥ x = (CFC.sqrt SV * CFC.sqrt SV) *ᵥ x := by rw [hy_sq']
        _ = CFC.sqrt SV *ᵥ (CFC.sqrt SV *ᵥ x) := (Matrix.mulVec_mulVec x _ _).symm
        _ = 0 := by rw [show CFC.sqrt SV *ᵥ x = y from rfl, hy_eq, Matrix.mulVec_zero]
    have hVx : V *ᵥ x = 0 := by
      calc V *ᵥ x = (SV * SVᵀ) *ᵥ x := by rw [hSV_sq]
        _ = SV *ᵥ (SV *ᵥ x) := by rw [hSV_symm, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hSVx, Matrix.mulVec_zero]
    have hposV := hV.dotProduct_mulVec_pos hx
    rw [hVx, dotProduct_zero] at hposV
    exact lt_irrefl 0 hposV
  · exact hpos

private lemma fromCols_transpose_mul_mul_fromCols {ι κ ν : Type*} [Fintype ν]
    (A : Matrix ν ι ℝ) (B : Matrix ν κ ℝ) (W : Matrix ν ν ℝ) :
    (Matrix.fromCols A B)ᵀ * W * Matrix.fromCols A B =
      Matrix.fromBlocks (Aᵀ * W * A) (Aᵀ * W * B) (Bᵀ * W * A) (Bᵀ * W * B) := by
  have htr : (Matrix.fromCols A B)ᵀ = Matrix.fromRows Aᵀ Bᵀ := by
    ext i j
    cases i <;> rfl
  rw [htr, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]

/-! ### 1. Algorithm 3 Backward Recursion and Augmented Least-Favorable Matrices -/

/-- Canonical lower-triangular Cholesky factor `L` with `L * Lᵀ = K` when `K.PosSemidef`,
and `0` otherwise. -/
noncomputable def psdLowerFactor {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := by
  classical
  exact if h : K.PosSemidef then
    (Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self h).choose
  else 0

/-- Defining equation for `psdLowerFactor`. -/
theorem psdLowerFactor_def {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) [Decidable K.PosSemidef] :
    psdLowerFactor K =
      if h : K.PosSemidef then
        (Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self h).choose
      else 0 := by
  dsimp [psdLowerFactor]
  split_ifs <;> rfl

/-- `psdLowerFactor K` is lower triangular whenever `K` is positive semidefinite. -/
theorem isLowerTriangular_psdLowerFactor {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) : (psdLowerFactor K).IsLowerTriangular := by
  classical
  rw [psdLowerFactor_def]
  split_ifs
  exact (Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self hK).choose_spec.1

/-- Diagonal entries of `psdLowerFactor K` are nonnegative whenever `K` is positive semidefinite.
-/
theorem psdLowerFactor_diag_nonneg {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) (i : Fin d) : 0 ≤ psdLowerFactor K i i := by
  classical
  rw [psdLowerFactor_def]
  split_ifs
  exact (Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self hK).choose_spec.2.1 i

/-- Exact factorization `L * Lᵀ = K` for `L = psdLowerFactor K` whenever `K` is PSD. -/
theorem psdLowerFactor_mul_transpose {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : K.PosSemidef) : psdLowerFactor K * (psdLowerFactor K)ᵀ = K := by
  classical
  rw [psdLowerFactor_def]
  split_ifs
  exact (Matrix.PosSemidef.exists_isLowerTriangular_mul_transpose_self hK).choose_spec.2.2.symm

/-- Backward-recursion step computing `Ω̃_t⁻¹` from `Ω̃_{t+1}⁻¹`. -/
noncomputable def lfBackwardStepOmega {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℝ)
    (ΩInvNext : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  let WInv := ΩInvNext + θ • ((augH L n)ᵀ * augH L n)
  let F := augA L M.A - G * augC L M.C
  let E := augB L M.B - G * augD M.D
  let KvInv := (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) - Eᵀ * WInv * E
  let Kv := KvInv⁻¹
  let S := Kv * Eᵀ * WInv * F
  Fᵀ * WInv * F + Sᵀ * Kv⁻¹ * S

/-- Defining equation for `lfBackwardStepOmega`. -/
theorem lfBackwardStepOmega_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℝ)
    (ΩInvNext : Matrix (AugIdx L n) (AugIdx L n) ℝ) :
    lfBackwardStepOmega M L G θ ΩInvNext =
      let WInv := ΩInvNext + θ • ((augH L n)ᵀ * augH L n)
      let F := augA L M.A - G * augC L M.C
      let E := augB L M.B - G * augD M.D
      let Kv := ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) - Eᵀ * WInv * E)⁻¹
      let S := Kv * Eᵀ * WInv * F
      Fᵀ * WInv * F + Sᵀ * Kv⁻¹ * S := by rfl

/-- Auxiliary backward induction helper `lfOmegaInvAux M L G θ N k` computing `Ω̃_{N + 1 - k}⁻¹`
with base `k = 0 ↦ 0` (`Ω̃_{N+1}⁻¹ = 0`). -/
noncomputable def lfOmegaInvAux {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ) :
    ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ
  | 0 => 0
  | k + 1 =>
    lfBackwardStepOmega M L (G (N - k)) (θ (N - k)) (lfOmegaInvAux M L G θ N k)

/-- Backward precision matrix `Ω̃_t⁻¹` from Algorithm 3 over horizon
`[0, N]`, with terminal condition `Ω̃_{N+1}⁻¹ = 0` (and `0` for `t > N`). -/
noncomputable def lfOmegaInv {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  if t ≤ N + 1 then lfOmegaInvAux M L G θ N (N + 1 - t) else 0

/-- Defining equation for `lfOmegaInv`. -/
theorem lfOmegaInv_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    lfOmegaInv M L G θ N t =
      if t ≤ N + 1 then lfOmegaInvAux M L G θ N (N + 1 - t) else 0 := by rfl

/-- Terminal condition of Algorithm 3 Step 1: `Ω̃_{N+1}⁻¹ = 0`. -/
@[simp]
theorem lfOmegaInv_terminal {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ) :
    lfOmegaInv M L G θ N (N + 1) = 0 := by
  simp [lfOmegaInv_def, lfOmegaInvAux]

/-- Backward recursion of `lfOmegaInv` for `t ≤ N`. -/
theorem lfOmegaInv_step {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ) {t : ℕ} (ht : t ≤ N) :
    lfOmegaInv M L G θ N t =
      lfBackwardStepOmega M L (G t) (θ t) (lfOmegaInv M L G θ N (t + 1)) := by
  have ht1 : t ≤ N + 1 := Nat.le_succ_of_le ht
  have ht2 : t + 1 ≤ N + 1 := Nat.succ_le_succ ht
  have hsub : N + 1 - t = (N - t) + 1 := by omega
  have hsub2 : N + 1 - (t + 1) = N - t := by omega
  have hsub3 : N - (N - t) = t := by omega
  simp only [lfOmegaInv_def, ht1, ht2, ↓reduceIte, hsub, hsub2, lfOmegaInvAux, hsub3]

/-- Weight matrix `W_{t+1}⁻¹ = Ω̃_{t+1}⁻¹ + θ_t H̃ᵀ H̃` (Algorithm 3 Step 3). -/
noncomputable def lfWInv {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  lfOmegaInv M L G θ N (t + 1) + θ t • ((augH L n)ᵀ * augH L n)

/-- Defining equation for `lfWInv`. -/
theorem lfWInv_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    lfWInv M L G θ N t =
      lfOmegaInv M L G θ N (t + 1) + θ t • ((augH L n)ᵀ * augH L n) := by rfl

/-- Least-favorable conditional noise covariance
`K̃_{v_t} = (I - (B̃ - G̃_t D̃)ᵀ W_{t+1}⁻¹ (B̃ - G̃_t D̃))⁻¹` (Algorithm 3 Step 4). -/
noncomputable def lfNoiseCov {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
    (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t * (augB L M.B - G t * augD M.D))⁻¹

/-- Defining equation for `lfNoiseCov`. -/
theorem lfNoiseCov_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    lfNoiseCov M L G θ N t =
      ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
        (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t *
          (augB L M.B - G t * augD M.D))⁻¹ := by rfl

/-- Least-favorable error-to-noise gain
`S̃_t = K̃_{v_t} (B̃ - G̃_t D̃)ᵀ W_{t+1}⁻¹ (Ã - G̃_t C̃)` (Algorithm 3 Step 5). -/
noncomputable def lfNoiseGain {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    Matrix (Fin (m + n)) (AugIdx L n) ℝ :=
  lfNoiseCov M L G θ N t * (augB L M.B - G t * augD M.D)ᵀ *
    lfWInv M L G θ N t * (augA L M.A - G t * augC L M.C)

/-- Defining equation for `lfNoiseGain`. -/
theorem lfNoiseGain_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    lfNoiseGain M L G θ N t =
      lfNoiseCov M L G θ N t * (augB L M.B - G t * augD M.D)ᵀ *
        lfWInv M L G θ N t * (augA L M.A - G t * augC L M.C) := by rfl

/-- Canonical square-root factor `L_t` with `L_t L_tᵀ = K̃_{v_t}` (Algorithm 3 Step 6). -/
noncomputable def lfNoiseFactor {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  psdLowerFactor (lfNoiseCov M L G θ N t)

/-- Defining equation for `lfNoiseFactor`. -/
theorem lfNoiseFactor_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N t : ℕ) :
    lfNoiseFactor M L G θ N t = psdLowerFactor (lfNoiseCov M L G θ N t) := by rfl

/-- Exact Algorithm 3 Step 8 recursion for `Ω̃_t⁻¹` (`t ≤ N`). -/
theorem lfOmegaInv_eq_step8 {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ) {t : ℕ} (ht : t ≤ N) :
    lfOmegaInv M L G θ N t =
      (augA L M.A - G t * augC L M.C)ᵀ * lfWInv M L G θ N t *
          (augA L M.A - G t * augC L M.C) +
        (lfNoiseGain M L G θ N t)ᵀ * (lfNoiseCov M L G θ N t)⁻¹ *
          lfNoiseGain M L G θ N t := by
  rw [lfOmegaInv_step M L G θ N ht, lfBackwardStepOmega_def, lfWInv_def, lfNoiseCov_def,
    lfNoiseGain_def]
  rfl

/-- Augmented least-favorable state matrix `Ā_t` (Eq. `\ref{matrices_LF}`). -/
def lfA {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : Matrix (AugIdx L n) (Fin m) ℝ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    Matrix (LFIdx L n) (LFIdx L n) ℝ :=
  Matrix.fromBlocks
    (augA L M.A)
    (augB L M.B * S)
    0
    (augA L M.A - G * augC L M.C + (augB L M.B - G * augD M.D) * S)

/-- Defining equation for `lfA`. -/
theorem lfA_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : Matrix (AugIdx L n) (Fin m) ℝ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    lfA M L G S =
      Matrix.fromBlocks
        (augA L M.A)
        (augB L M.B * S)
        0
        (augA L M.A - G * augC L M.C + (augB L M.B - G * augD M.D) * S) := by rfl

/-- Augmented least-favorable noise input matrix `B̄_t` (Eq. `\ref{matrices_LF}`). -/
def lfB {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : Matrix (AugIdx L n) (Fin m) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    Matrix (LFIdx L n) (Fin (m + n)) ℝ :=
  Matrix.fromRows (augB L M.B) (augB L M.B - G * augD M.D) * Lfac

/-- Defining equation for `lfB`. -/
theorem lfB_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : Matrix (AugIdx L n) (Fin m) ℝ)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    lfB M L G Lfac =
      Matrix.fromRows (augB L M.B) (augB L M.B - G * augD M.D) * Lfac := by rfl

/-- Augmented least-favorable observation matrix `C̄_t` (Eq. `\ref{matrices_LF}`). -/
def lfC {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    Matrix (Fin m) (LFIdx L n) ℝ :=
  Matrix.fromCols (augC L M.C) (augD M.D * S)

/-- Defining equation for `lfC`. -/
theorem lfC_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (S : Matrix (Fin (m + n)) (AugIdx L n) ℝ) :
    lfC M L S = Matrix.fromCols (augC L M.C) (augD M.D * S) := by rfl

/-- Augmented least-favorable measurement-noise matrix `D̄_t` (Eq. `\ref{matrices_LF}`). -/
def lfD {n m : ℕ} (M : StateSpaceModel n m)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    Matrix (Fin m) (Fin (m + n)) ℝ :=
  augD M.D * Lfac

/-- Defining equation for `lfD`. -/
theorem lfD_def {n m : ℕ} (M : StateSpaceModel n m)
    (Lfac : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    lfD M Lfac = augD M.D * Lfac := by rfl

/-! ### 2. Schur-Complement Well-Posedness and Backward Positive Definiteness -/

/-- One-step Schur-complement well-posedness theorem for Algorithm 3:
if `V > 0`, `P = F V Fᵀ + E Eᵀ` (the Joseph form), `W ≥ 0`, and `P⁻¹ - W > 0`, then
`I - Eᵀ W E > 0`, `K_v = (I - Eᵀ W E)⁻¹ > 0`, `Ω_prev := Fᵀ W F + Sᵀ K_v⁻¹ S ≥ 0`,
and `V⁻¹ - Ω_prev > 0`. -/
theorem posDef_lfNoiseCov_and_inv_sub_omega
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {V W : Matrix ι ι ℝ} {F : Matrix ι ι ℝ} {E : Matrix ι κ ℝ}
    (hV : V.PosDef) (hW : W.PosSemidef)
    (hP : (F * V * Fᵀ + E * Eᵀ).PosDef)
    (hPW : ((F * V * Fᵀ + E * Eᵀ)⁻¹ - W).PosDef) :
    let KvInv := (1 : Matrix κ κ ℝ) - Eᵀ * W * E
    let Kv := KvInv⁻¹
    let S := Kv * Eᵀ * W * F
    let ΩPrev := Fᵀ * W * F + Sᵀ * Kv⁻¹ * S
    KvInv.PosDef ∧ Kv.PosDef ∧ ΩPrev.PosSemidef ∧ (V⁻¹ - ΩPrev).PosDef := by
  intro KvInv Kv S ΩPrev
  set P : Matrix ι ι ℝ := F * V * Fᵀ + E * Eᵀ
  set SV : Matrix ι ι ℝ := CFC.sqrt V
  set SW : Matrix ι ι ℝ := CFC.sqrt W
  have hSV_psd : SV.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg V)
  have hSV_sq : SV * SVᵀ = V := hV.posSemidef.sqrt_mul_transpose_sqrt
  have hSV_pd : SV.PosDef := posDef_of_mul_transpose_self_posDef hV hSV_psd hSV_sq
  have hSW_psd : SW.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)
  have hSV_symm : SVᵀ = SV := real_transpose_eq_of_isHermitian hSV_pd.isHermitian
  have hSW_symm : SWᵀ = SW := real_transpose_eq_of_isHermitian hSW_psd.isHermitian
  have hSW_sq : SW * SWᵀ = W := hW.sqrt_mul_transpose_sqrt
  have hSV_det : IsUnit SV.det := isUnit_iff_ne_zero.mpr hSV_pd.det_pos.ne'
  have hSV_inv_sq : SV⁻¹ * SV⁻¹ = V⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc V * (SV⁻¹ * SV⁻¹) = (SV * SV) * (SV⁻¹ * SV⁻¹) := by
          conv_lhs => rw [← hSV_sq, hSV_symm]
      _ = SV * (SV * SV⁻¹) * SV⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv SV hSV_det, Matrix.mul_one, Matrix.mul_nonsing_inv SV hSV_det]
  have h1_sub_SP : (1 - CFC.sqrt P * W * CFC.sqrt P).PosDef :=
    (hP.posDef_inv_sub_iff W).mp hPW
  set SP : Matrix ι ι ℝ := CFC.sqrt P
  have hSP_psd : SP.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hSP_symm : SPᵀ = SP := real_transpose_eq_of_isHermitian hSP_psd.isHermitian
  have hSP_sq : SP * SPᵀ = P := hP.posSemidef.sqrt_mul_transpose_sqrt
  have hSP_sq' : SP * SP = P := by rwa [hSP_symm] at hSP_sq
  have hSW_sq' : SW * SW = W := by rwa [hSW_symm] at hSW_sq
  have h1_sub_WS : (1 - SW * P * SW).PosDef := by
    have hX1 : CFC.sqrt P * W * CFC.sqrt P = (SP * SW) * (SP * SW)ᵀ := by
      rw [Matrix.transpose_mul, hSP_symm, ← Matrix.mul_assoc, Matrix.mul_assoc SP SW SWᵀ, hSW_sq]
    have hX2 : SW * P * SW = (SP * SW)ᵀ * (SP * SW) := by
      calc SW * P * SW = SW * (SP * SP) * SW := by rw [hSP_sq']
        _ = (SW * SP) * (SP * SW) := by simp only [Matrix.mul_assoc]
        _ = (SP * SW)ᵀ * (SP * SW) := by rw [Matrix.transpose_mul, hSW_symm, hSP_symm]
    rw [hX1] at h1_sub_SP
    rw [hX2]
    exact posDef_one_sub_transpose_mul_of_posDef_one_sub_mul_transpose h1_sub_SP
  set Bmat : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols (F * SV) E
  have hBmat_sq : Bmat * Bmatᵀ = P := by
    have hFSV : F * SV * (F * SV)ᵀ = F * V * Fᵀ := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc F SV SVᵀ, hSV_sq]
    have hB : Bmat * Bmatᵀ = (F * SV) * (F * SV)ᵀ + E * Eᵀ := by
      ext i j
      simp only [Bmat, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.add_apply]
    rw [hB, hFSV]
  have hX_pd : (1 - (SW * Bmat) * (SW * Bmat)ᵀ).PosDef := by
    have hrew : (SW * Bmat) * (SW * Bmat)ᵀ = SW * P * SW := by
      rw [Matrix.transpose_mul, hSW_symm, ← Matrix.mul_assoc, Matrix.mul_assoc SW Bmat Bmatᵀ,
        hBmat_sq]
    rwa [hrew]
  have hInner_pd : (1 - Bmatᵀ * W * Bmat).PosDef := by
    have h := posDef_one_sub_transpose_mul_of_posDef_one_sub_mul_transpose hX_pd
    have hInner_eq : (SW * Bmat)ᵀ * (SW * Bmat) = Bmatᵀ * W * Bmat := by
      calc (SW * Bmat)ᵀ * (SW * Bmat) = Bmatᵀ * (SW * SW) * Bmat := by
            rw [Matrix.transpose_mul, hSW_symm]; simp only [Matrix.mul_assoc]
        _ = Bmatᵀ * W * Bmat := by rw [hSW_sq']
    rwa [hInner_eq] at h
  set Ddiag : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks SV⁻¹ 0 0 1
  let Dinv : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks SV 0 0 1
  have hDdiag_inj : Function.Injective Ddiag.vecMul := by
    intro x y hxy
    have hmul := congrArg (· ᵥ* Dinv) hxy
    have hprod : Ddiag * Dinv = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul,
        Matrix.nonsing_inv_mul SV hSV_det]
      exact Matrix.fromBlocks_one
    simpa only [Matrix.vecMul_vecMul, hprod, Matrix.vecMul_one] using hmul
  have hM_pd : (Ddiag * (1 - Bmatᵀ * W * Bmat) * Ddiagᴴ).PosDef :=
    hInner_pd.mul_mul_conjTranspose_same hDdiag_inj
  have hM_blocks :
      Ddiag * (1 - Bmatᵀ * W * Bmat) * Ddiagᴴ =
        Matrix.fromBlocks (V⁻¹ - Fᵀ * W * F) (-(Fᵀ * W * E)) (-(Eᵀ * W * F)) KvInv := by
    have hDdiag_conj : Ddiagᴴ = Ddiag := by
      ext i j
      cases i <;> cases j
      · simpa [Ddiag] using hSV_pd.inv.isHermitian.apply _ _
      · simp [Ddiag]
      · simp [Ddiag]
      · simp [Ddiag, Matrix.one_apply, eq_comm]
    rw [hDdiag_conj, fromCols_transpose_mul_mul_fromCols]
    have h11_b : (F * SV)ᵀ * W * (F * SV) = SV * Fᵀ * W * F * SV := by
      rw [Matrix.transpose_mul, hSV_symm]; simp only [Matrix.mul_assoc]
    have h12_b : (F * SV)ᵀ * W * E = SV * Fᵀ * W * E := by
      rw [Matrix.transpose_mul, hSV_symm]
    have h21_b : Eᵀ * W * (F * SV) = Eᵀ * W * F * SV := by simp only [Matrix.mul_assoc]
    have hI : (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) = Matrix.fromBlocks 1 0 0 1 :=
      Matrix.fromBlocks_one.symm
    rw [h11_b, h12_b, h21_b, hI, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add, zero_add, zero_add]
    simp only [Ddiag, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
    have h11 : SV⁻¹ * (1 + -(SV * Fᵀ * W * F * SV)) * SV⁻¹ = V⁻¹ - Fᵀ * W * F := by
      rw [← sub_eq_add_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSV_inv_sq]
      congr 1
      calc SV⁻¹ * (SV * Fᵀ * W * F * SV) * SV⁻¹
          = (SV⁻¹ * SV) * (Fᵀ * W * F) * (SV * SV⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Fᵀ * W * F := by
          rw [Matrix.nonsing_inv_mul SV hSV_det, Matrix.mul_nonsing_inv SV hSV_det,
            Matrix.one_mul, Matrix.mul_one]
    have h12 : SV⁻¹ * -(SV * Fᵀ * W * E) = -(Fᵀ * W * E) := by
      rw [Matrix.mul_neg]
      congr 1
      calc SV⁻¹ * (SV * Fᵀ * W * E) = (SV⁻¹ * SV) * (Fᵀ * W * E) := by simp only [Matrix.mul_assoc]
        _ = Fᵀ * W * E := by rw [Matrix.nonsing_inv_mul SV hSV_det, Matrix.one_mul]
    have h21 : -(Eᵀ * W * F * SV) * SV⁻¹ = -(Eᵀ * W * F) := by
      rw [Matrix.neg_mul]
      congr 1
      calc Eᵀ * W * F * SV * SV⁻¹ = (Eᵀ * W * F) * (SV * SV⁻¹) := by simp only [Matrix.mul_assoc]
        _ = Eᵀ * W * F := by rw [Matrix.mul_nonsing_inv SV hSV_det, Matrix.mul_one]
    rw [h11, h12, h21, ← sub_eq_add_neg]
  rw [hM_blocks] at hM_pd
  have hW_symm : Wᵀ = W := real_transpose_eq_of_isHermitian hW.isHermitian
  have htrans : (-(Fᵀ * W * E))ᵀ = -(Eᵀ * W * F) := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hW_symm, Matrix.mul_assoc]
  rw [← htrans] at hM_pd
  obtain ⟨hKvInv_pd, hSchur_pd⟩ := posDef_fromBlocks_schur₂₂ hM_pd
  have hKv_pd : Kv.PosDef := hKvInv_pd.inv
  have hKv_symm : Kvᵀ = Kv := real_transpose_eq_of_isHermitian hKv_pd.isHermitian
  have hSchur_eq : V⁻¹ - Fᵀ * W * F - -(Fᵀ * W * E) * KvInv⁻¹ * (-(Fᵀ * W * E))ᵀ =
      V⁻¹ - ΩPrev := by
    have hS_term : Sᵀ * Kv⁻¹ * S = Fᵀ * W * E * Kv * Eᵀ * W * F := by
      have hKv_mul : Kv * Kv⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Kv (isUnit_iff_ne_zero.mpr hKv_pd.det_pos.ne')
      calc Sᵀ * Kv⁻¹ * S
          = (Fᵀ * Wᵀ * E * Kvᵀ) * Kv⁻¹ * (Kv * Eᵀ * W * F) := by
            simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Fᵀ * W * E * (Kv * Kv⁻¹) * Kv * Eᵀ * W * F := by
            rw [hW_symm, hKv_symm]; simp only [Matrix.mul_assoc]
        _ = Fᵀ * W * E * Kv * Eᵀ * W * F := by
            rw [hKv_mul, Matrix.mul_one]
    rw [htrans]
    change V⁻¹ - Fᵀ * W * F - -(Fᵀ * W * E) * Kv * -(Eᵀ * W * F) = V⁻¹ - ΩPrev
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ΩPrev, hS_term, Matrix.mul_assoc]
    abel
  rw [hSchur_eq] at hSchur_pd
  have hΩ_psd : ΩPrev.PosSemidef :=
    (hW.conjTranspose_mul_mul_same F).add (hKv_pd.inv.posSemidef.conjTranspose_mul_mul_same S)
  exact ⟨hKvInv_pd, hKv_pd, hΩ_psd, hSchur_pd⟩

/-- Algorithm 1 covariance sequence `Ṽ_t` generated from initial `V₀` and tolerances `c_t`. -/
noncomputable def rflsCovSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) :
    ℕ → Matrix (AugIdx L n) (AugIdx L n) ℝ
  | 0 => V₀
  | t + 1 =>
    let P := nominalRiccatiCov M L (rflsCovSeq M L V₀ c t)
    perturbedCov P (riskSensitivityTheta P (c t))

/-- Initial value of `rflsCovSeq`. -/
@[simp]
theorem rflsCovSeq_zero {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) :
    rflsCovSeq M L V₀ c 0 = V₀ := by rfl

/-- Step equation of `rflsCovSeq`. -/
@[simp]
theorem rflsCovSeq_succ {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) :
    rflsCovSeq M L V₀ c (t + 1) =
      perturbedCov (nominalRiccatiCov M L (rflsCovSeq M L V₀ c t))
        (riskSensitivityTheta (nominalRiccatiCov M L (rflsCovSeq M L V₀ c t)) (c t)) := by rfl

/-- Algorithm 1 Riccati covariance `P̃_{t+1}` at step `t`. -/
noncomputable def rflsRiccatiSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) :
    Matrix (AugIdx L n) (AugIdx L n) ℝ :=
  nominalRiccatiCov M L (rflsCovSeq M L V₀ c t)

/-- Defining equation for `rflsRiccatiSeq`. -/
theorem rflsRiccatiSeq_def {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) :
    rflsRiccatiSeq M L V₀ c t = nominalRiccatiCov M L (rflsCovSeq M L V₀ c t) := by rfl

/-- Algorithm 1 predictor gain `G̃_t` at step `t`. -/
noncomputable def rflsGainSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) :
    Matrix (AugIdx L n) (Fin m) ℝ :=
  nominalGain M L (rflsCovSeq M L V₀ c t)

/-- Defining equation for `rflsGainSeq`. -/
theorem rflsGainSeq_def {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) :
    rflsGainSeq M L V₀ c t = nominalGain M L (rflsCovSeq M L V₀ c t) := by rfl

/-- Algorithm 1 risk-sensitivity parameter `θ_t` at step `t`. -/
noncomputable def rflsThetaSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  riskSensitivityTheta (rflsRiccatiSeq M L V₀ c t) (c t)

/-- Defining equation for `rflsThetaSeq`. -/
theorem rflsThetaSeq_def {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    (V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ) (c : ℕ → ℝ) (t : ℕ) :
    rflsThetaSeq M L V₀ c t = riskSensitivityTheta (rflsRiccatiSeq M L V₀ c t) (c t) := by rfl

/-- Positive definiteness of Algorithm 1's perturbed covariance `Ṽ_t` for all `t`. -/
theorem posDef_rflsCovSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    (rflsCovSeq M L V₀ c t).PosDef := by
  induction t with
  | zero => simpa using hV₀
  | succ t ih =>
    have hP := posDef_nominalRiccatiCov M L ih
    exact posDef_perturbedCov hP (riskSensitivityTheta_mul_maxEig_lt_one hP (hc t))

/-- Positive definiteness of Algorithm 1's nominal Riccati covariance `P̃_{t+1}` for all `t`. -/
theorem posDef_rflsRiccatiSeq {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    (rflsRiccatiSeq M L V₀ c t).PosDef :=
  posDef_nominalRiccatiCov M L (posDef_rflsCovSeq M L hV₀ hc t)

/-- Precision-matrix identity `Ṽ_{t+1}⁻¹ = P̃_{t+1}⁻¹ - θ_t H̃ᵀ H̃` along Algorithm 1. -/
theorem rflsCovSeq_succ_inv {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (t : ℕ) :
    (rflsCovSeq M L V₀ c (t + 1))⁻¹ =
      (rflsRiccatiSeq M L V₀ c t)⁻¹ -
        rflsThetaSeq M L V₀ c t • ((augH L n)ᵀ * augH L n) := by
  have hP := posDef_rflsRiccatiSeq M L hV₀ hc t
  have hsub_pd : ((rflsRiccatiSeq M L V₀ c t)⁻¹ -
      rflsThetaSeq M L V₀ c t • ((augH L n)ᵀ * augH L n)).PosDef :=
    (posDef_inv_sub_smul_augH_iff hP (rflsThetaSeq M L V₀ c t)).mpr
      (riskSensitivityTheta_mul_maxEig_lt_one hP (hc t))
  rw [rflsCovSeq_succ, perturbedCov_def, rflsRiccatiSeq_def, rflsThetaSeq_def, rflsRiccatiSeq_def]
  exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hsub_pd.det_pos.ne')

/-- Backward invariant of Algorithm 3 along Algorithm 1: for all `t ≤ N + 1`,
`Ω̃_t⁻¹` is positive semidefinite and `Ṽ_t⁻¹ - Ω̃_t⁻¹ > 0`. -/
theorem rfls_backward_invariant {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (N : ℕ) :
    ∀ k ≤ N + 1,
      let t := N + 1 - k
      let G := rflsGainSeq M L V₀ c
      let θ := rflsThetaSeq M L V₀ c
      (lfOmegaInv M L G θ N t).PosSemidef ∧
        ((rflsCovSeq M L V₀ c t)⁻¹ - lfOmegaInv M L G θ N t).PosDef := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, lfOmegaInv_terminal, sub_zero]
    exact ⟨Matrix.PosSemidef.zero, (posDef_rflsCovSeq M L hV₀ hc (N + 1)).inv⟩
  | succ k ih =>
    intro hk
    dsimp only
    have hk_le : k ≤ N + 1 := Nat.le_of_succ_le hk
    obtain ⟨hΩ_next_psd, hV_sub_next⟩ := ih hk_le
    set t := N + 1 - (k + 1)
    have ht_le : t ≤ N := by omega
    have ht_succ : t + 1 = N + 1 - k := by omega
    rw [← ht_succ] at hΩ_next_psd hV_sub_next
    set G := rflsGainSeq M L V₀ c
    set θ := rflsThetaSeq M L V₀ c
    have hVt := posDef_rflsCovSeq M L hV₀ hc t
    have hPt := posDef_rflsRiccatiSeq M L hV₀ hc t
    have hθ_nn : 0 ≤ θ t := riskSensitivityTheta_nonneg hPt (hc t)
    have hW_psd : (lfWInv M L G θ N t).PosSemidef := by
      rw [lfWInv_def]
      exact hΩ_next_psd.add ((posSemidef_transpose_mul_self (augH L n)).smul hθ_nn)
    have hPW_eq : (rflsRiccatiSeq M L V₀ c t)⁻¹ - lfWInv M L G θ N t =
        (rflsCovSeq M L V₀ c (t + 1))⁻¹ - lfOmegaInv M L G θ N (t + 1) := by
      rw [lfWInv_def, rflsCovSeq_succ_inv M L hV₀ hc t]
      abel
    have hPW_pd : ((rflsRiccatiSeq M L V₀ c t)⁻¹ - lfWInv M L G θ N t).PosDef :=
      hPW_eq ▸ hV_sub_next
    have hJos : rflsRiccatiSeq M L V₀ c t =
        (augA L M.A - G t * augC L M.C) * rflsCovSeq M L V₀ c t *
            (augA L M.A - G t * augC L M.C)ᵀ +
          (augB L M.B - G t * augD M.D) * (augB L M.B - G t * augD M.D)ᵀ := by
      change nominalRiccatiCov M L (rflsCovSeq M L V₀ c t) =
        (augA L M.A - rflsGainSeq M L V₀ c t * augC L M.C) * rflsCovSeq M L V₀ c t *
            (augA L M.A - rflsGainSeq M L V₀ c t * augC L M.C)ᵀ +
          (augB L M.B - rflsGainSeq M L V₀ c t * augD M.D) *
            (augB L M.B - rflsGainSeq M L V₀ c t * augD M.D)ᵀ
      rw [rflsGainSeq_def]
      exact nominalRiccatiCov_eq_joseph M L hVt.posSemidef
    rw [hJos] at hPt hPW_pd
    obtain ⟨_, _, hΩt_psd, hVt_sub⟩ :=
      posDef_lfNoiseCov_and_inv_sub_omega hVt hW_psd hPt hPW_pd
    rw [lfOmegaInv_eq_step8 M L G θ N ht_le, lfNoiseGain_def, lfNoiseCov_def]
    exact ⟨hΩt_psd, hVt_sub⟩

/-- Full well-posedness of Algorithm 3 along Algorithm 1: for every `t ≤ N`,
`W_{t+1}⁻¹ ≥ 0`, `I - (B̃ - G̃_t D̃)ᵀ W_{t+1}⁻¹ (B̃ - G̃_t D̃) > 0`, `K̃_{v_t} > 0`,
`L_t L_tᵀ = K̃_{v_t}`, `Ω̃_t⁻¹ ≥ 0`, and `Ṽ_t⁻¹ - Ω̃_t⁻¹ > 0`. -/
theorem rfls_backward_wellPosed {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (N : ℕ) {t : ℕ} (ht : t ≤ N) :
    let G := rflsGainSeq M L V₀ c
    let θ := rflsThetaSeq M L V₀ c
    (lfWInv M L G θ N t).PosSemidef ∧
    ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
      (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t *
        (augB L M.B - G t * augD M.D)).PosDef ∧
    (lfNoiseCov M L G θ N t).PosDef ∧
    lfNoiseFactor M L G θ N t * (lfNoiseFactor M L G θ N t)ᵀ = lfNoiseCov M L G θ N t ∧
    (lfOmegaInv M L G θ N t).PosSemidef ∧
    ((rflsCovSeq M L V₀ c t)⁻¹ - lfOmegaInv M L G θ N t).PosDef := by
  intro G θ
  have hnext := rfls_backward_invariant M L hV₀ hc N (N - t) (by omega)
  dsimp only at hnext
  have hidx : N + 1 - (N - t) = t + 1 := by omega
  rw [hidx] at hnext
  obtain ⟨hΩ_next_psd, hV_sub_next⟩ := hnext
  have hVt := posDef_rflsCovSeq M L hV₀ hc t
  have hPt := posDef_rflsRiccatiSeq M L hV₀ hc t
  have hθ_nn : 0 ≤ θ t := riskSensitivityTheta_nonneg hPt (hc t)
  have hW_psd : (lfWInv M L G θ N t).PosSemidef := by
    rw [lfWInv_def]
    exact hΩ_next_psd.add ((posSemidef_transpose_mul_self (augH L n)).smul hθ_nn)
  have hPW_eq : (rflsRiccatiSeq M L V₀ c t)⁻¹ - lfWInv M L G θ N t =
      (rflsCovSeq M L V₀ c (t + 1))⁻¹ - lfOmegaInv M L G θ N (t + 1) := by
    rw [lfWInv_def, rflsCovSeq_succ_inv M L hV₀ hc t]
    abel
  have hPW_pd : ((rflsRiccatiSeq M L V₀ c t)⁻¹ - lfWInv M L G θ N t).PosDef :=
    hPW_eq ▸ hV_sub_next
  have hJos : rflsRiccatiSeq M L V₀ c t =
      (augA L M.A - G t * augC L M.C) * rflsCovSeq M L V₀ c t *
          (augA L M.A - G t * augC L M.C)ᵀ +
        (augB L M.B - G t * augD M.D) * (augB L M.B - G t * augD M.D)ᵀ := by
    change nominalRiccatiCov M L (rflsCovSeq M L V₀ c t) =
      (augA L M.A - rflsGainSeq M L V₀ c t * augC L M.C) * rflsCovSeq M L V₀ c t *
          (augA L M.A - rflsGainSeq M L V₀ c t * augC L M.C)ᵀ +
        (augB L M.B - rflsGainSeq M L V₀ c t * augD M.D) *
          (augB L M.B - rflsGainSeq M L V₀ c t * augD M.D)ᵀ
    rw [rflsGainSeq_def]
    exact nominalRiccatiCov_eq_joseph M L hVt.posSemidef
  rw [hJos] at hPt hPW_pd
  obtain ⟨hKvInv_pd, hKv_pd, hΩt_psd, hVt_sub⟩ :=
    posDef_lfNoiseCov_and_inv_sub_omega hVt hW_psd hPt hPW_pd
  have hKv_pd' : (lfNoiseCov M L G θ N t).PosDef := by
    rw [lfNoiseCov_def]; exact hKv_pd
  have hfac : lfNoiseFactor M L G θ N t * (lfNoiseFactor M L G θ N t)ᵀ =
      lfNoiseCov M L G θ N t := by
    rw [lfNoiseFactor_def]
    exact psdLowerFactor_mul_transpose hKv_pd'.posSemidef
  rw [lfOmegaInv_eq_step8 M L G θ N ht, lfNoiseGain_def, lfNoiseCov_def]
  exact ⟨hW_psd, hKvInv_pd, hKv_pd', hfac, hΩt_psd, hVt_sub⟩

/-! ### 3. Completing the Square, Gaussian Tilting Factorization, and Nominal Recovery -/

/-- Exact one-step completing-the-square identity underlying Algorithm 3:
`(F e + E v)ᵀ W (F e + E v) - vᵀ v = eᵀ Ω̃_t⁻¹ e - (v - S̃_t e)ᵀ K̃_{v_t}⁻¹ (v - S̃_t e)`. -/
theorem lf_completing_the_square {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ) {t : ℕ} (ht : t ≤ N)
    (hW : (lfWInv M L G θ N t).IsHermitian)
    (hKvInv : IsUnit ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
      (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t *
        (augB L M.B - G t * augD M.D)).det)
    (e : AugIdx L n → ℝ) (v : Fin (m + n) → ℝ) :
    let F := augA L M.A - G t * augC L M.C
    let E := augB L M.B - G t * augD M.D
    let W := lfWInv M L G θ N t
    let Kv := lfNoiseCov M L G θ N t
    let S := lfNoiseGain M L G θ N t
    (F *ᵥ e + E *ᵥ v) ⬝ᵥ W *ᵥ (F *ᵥ e + E *ᵥ v) - v ⬝ᵥ v =
      e ⬝ᵥ lfOmegaInv M L G θ N t *ᵥ e -
        (v - S *ᵥ e) ⬝ᵥ Kv⁻¹ *ᵥ (v - S *ᵥ e) := by
  intro F E W Kv S
  set KvInv : Matrix (Fin (m + n)) (Fin (m + n)) ℝ := 1 - Eᵀ * W * E
  have hKv_eq : Kv = KvInv⁻¹ := lfNoiseCov_def M L G θ N t
  have hKv_inv : Kv⁻¹ = KvInv := by
    rw [hKv_eq]
    exact Matrix.nonsing_inv_nonsing_inv KvInv hKvInv
  have hKvInv_mul : KvInv * Kv = 1 := by
    rw [hKv_eq]
    exact Matrix.mul_nonsing_inv KvInv hKvInv
  have hWt : Wᵀ = W := real_transpose_eq_of_isHermitian hW
  have hKvInv_herm : KvInv.IsHermitian := by
    dsimp only [KvInv]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hWt,
      ← Matrix.mul_assoc]
  have hKvInv_S : KvInv * S = Eᵀ * W * F := by
    calc KvInv * S = (KvInv * Kv) * (Eᵀ * W * F) := by
          change KvInv * lfNoiseGain M L G θ N t = _
          rw [lfNoiseGain_def]
          change KvInv * (Kv * Eᵀ * W * F) = _
          simp only [Matrix.mul_assoc]
      _ = Eᵀ * W * F := by rw [hKvInv_mul, Matrix.one_mul]
  have hLHS : (F *ᵥ e + E *ᵥ v) ⬝ᵥ W *ᵥ (F *ᵥ e + E *ᵥ v) - v ⬝ᵥ v =
      e ⬝ᵥ (Fᵀ * W * F) *ᵥ e + 2 * (v ⬝ᵥ (Eᵀ * W * F) *ᵥ e) - v ⬝ᵥ KvInv *ᵥ v := by
    have hcross : (E *ᵥ v) ⬝ᵥ W *ᵥ (F *ᵥ e) = (F *ᵥ e) ⬝ᵥ W *ᵥ (E *ᵥ v) :=
      dotProduct_mulVec_symm_comm hW (E *ᵥ v) (F *ᵥ e)
    have h1 : (F *ᵥ e) ⬝ᵥ W *ᵥ (F *ᵥ e) = e ⬝ᵥ (Fᵀ * W * F) *ᵥ e := by
      calc (F *ᵥ e) ⬝ᵥ W *ᵥ (F *ᵥ e)
          = (Fᵀ *ᵥ (W *ᵥ (F *ᵥ e))) ⬝ᵥ e := by
            rw [dotProduct_comm, dotProduct_transpose_mul]
        _ = e ⬝ᵥ (Fᵀ * W * F) *ᵥ e := by
            rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h2 : (E *ᵥ v) ⬝ᵥ W *ᵥ (F *ᵥ e) = v ⬝ᵥ (Eᵀ * W * F) *ᵥ e := by
      calc (E *ᵥ v) ⬝ᵥ W *ᵥ (F *ᵥ e)
          = (Eᵀ *ᵥ (W *ᵥ (F *ᵥ e))) ⬝ᵥ v := by
            rw [dotProduct_comm, dotProduct_transpose_mul]
        _ = v ⬝ᵥ (Eᵀ * W * F) *ᵥ e := by
            rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : v ⬝ᵥ KvInv *ᵥ v = v ⬝ᵥ v - (E *ᵥ v) ⬝ᵥ W *ᵥ (E *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      congr 1
      calc v ⬝ᵥ (Eᵀ * W * E) *ᵥ v
          = v ⬝ᵥ Eᵀ *ᵥ (W *ᵥ (E *ᵥ v)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (E *ᵥ v) ⬝ᵥ W *ᵥ (E *ᵥ v) := by
            rw [dotProduct_transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, ← hcross, h1, h2, h3]
    linarith
  have hRHS : e ⬝ᵥ lfOmegaInv M L G θ N t *ᵥ e - (v - S *ᵥ e) ⬝ᵥ Kv⁻¹ *ᵥ (v - S *ᵥ e) =
      e ⬝ᵥ (Fᵀ * W * F) *ᵥ e + 2 * (v ⬝ᵥ (Eᵀ * W * F) *ᵥ e) - v ⬝ᵥ KvInv *ᵥ v := by
    rw [lfOmegaInv_eq_step8 M L G θ N ht, hKv_inv]
    have hOm : e ⬝ᵥ (Fᵀ * W * F + Sᵀ * KvInv * S) *ᵥ e =
        e ⬝ᵥ (Fᵀ * W * F) *ᵥ e + (S *ᵥ e) ⬝ᵥ KvInv *ᵥ (S *ᵥ e) := by
      rw [Matrix.add_mulVec, dotProduct_add]
      congr 1
      calc e ⬝ᵥ (Sᵀ * KvInv * S) *ᵥ e
          = e ⬝ᵥ Sᵀ *ᵥ (KvInv *ᵥ (S *ᵥ e)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (S *ᵥ e) ⬝ᵥ KvInv *ᵥ (S *ᵥ e) := by
            rw [dotProduct_transpose_mul, Matrix.transpose_transpose]
    have hsub : (v - S *ᵥ e) ⬝ᵥ KvInv *ᵥ (v - S *ᵥ e) =
        v ⬝ᵥ KvInv *ᵥ v - 2 * (v ⬝ᵥ (Eᵀ * W * F) *ᵥ e) +
          (S *ᵥ e) ⬝ᵥ KvInv *ᵥ (S *ᵥ e) := by
      have hcomm : (S *ᵥ e) ⬝ᵥ KvInv *ᵥ v = v ⬝ᵥ KvInv *ᵥ (S *ᵥ e) :=
        dotProduct_mulVec_symm_comm hKvInv_herm (S *ᵥ e) v
      have hKS : v ⬝ᵥ KvInv *ᵥ (S *ᵥ e) = v ⬝ᵥ (Eᵀ * W * F) *ᵥ e := by
        rw [Matrix.mulVec_mulVec, hKvInv_S]
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm, hKS]
      ring
    rw [hOm, hsub]
    ring
  rw [hLHS, hRHS]

/-- One-step Gaussian density tilting identity:
the risk-sensitive exponential weight times the nominal standard Gaussian density of `v_t`
equals the ratio of boundary exponentials times the least-favorable conditional Gaussian density
`N(S̃_t e_t, K̃_{v_t})` up to the normalizing factor `(det K̃_{v_t})^{1/2}`. -/
theorem lf_gaussian_tilt_step {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ) {t : ℕ} (ht : t ≤ N)
    (hW : (lfWInv M L G θ N t).IsHermitian)
    (hKvInv : ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
      (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t *
        (augB L M.B - G t * augD M.D)).PosDef)
    (e : EuclideanSpace ℝ (AugIdx L n)) (v : EuclideanSpace ℝ (Fin (m + n))) :
    let F := augA L M.A - G t * augC L M.C
    let E := augB L M.B - G t * augD M.D
    let eNext : EuclideanSpace ℝ (AugIdx L n) := F.toEuclideanLin e + E.toEuclideanLin v
    let Kv := lfNoiseCov M L G θ N t
    let S := lfNoiseGain M L G θ N t
    Real.exp (θ t * ‖(augH L n).toEuclideanLin eNext‖ ^ 2 / 2) *
        Real.exp (⟪eNext, (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin eNext⟫ / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 1 v =
      Real.exp (⟪e, (lfOmegaInv M L G θ N t).toEuclideanLin e⟫ / 2) *
        Kv.det ^ ((1 : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal (S.toEuclideanLin e) Kv v := by
  intro F E eNext Kv S
  have hKv_pd : Kv.PosDef := by
    change (lfNoiseCov M L G θ N t).PosDef
    rw [lfNoiseCov_def]
    exact hKvInv.inv
  have hdet_pos : 0 < Kv.det := hKv_pd.det_pos
  have hdet_cancel : Kv.det ^ ((1 : ℝ) / 2) * Kv.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdet_pos]
    norm_num
  have heNext_ofLp : eNext.ofLp = F *ᵥ e.ofLp + E *ᵥ v.ofLp := rfl
  have hH_quad : θ t * ‖(augH L n).toEuclideanLin eNext‖ ^ 2 =
      eNext.ofLp ⬝ᵥ (θ t • ((augH L n)ᵀ * augH L n)) *ᵥ eNext.ofLp := by
    rw [real_norm_sq_eq_dotProduct]
    change θ t * ((augH L n *ᵥ eNext.ofLp) ⬝ᵥ (augH L n *ᵥ eNext.ofLp)) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    congr 1
    rw [dotProduct_comm, dotProduct_transpose_mul, dotProduct_comm]
  have hW_quad : eNext.ofLp ⬝ᵥ lfWInv M L G θ N t *ᵥ eNext.ofLp =
      ⟪eNext, (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin eNext⟫ +
        θ t * ‖(augH L n).toEuclideanLin eNext‖ ^ 2 := by
    rw [lfWInv_def, Matrix.add_mulVec, dotProduct_add,
      real_inner_toEuclideanLin_eq_dotProduct, hH_quad]
  have hcsq := lf_completing_the_square M L G θ N ht hW
    (isUnit_iff_ne_zero.mpr hKvInv.det_pos.ne') e.ofLp v.ofLp
  dsimp only at hcsq
  rw [← heNext_ofLp, hW_quad] at hcsq
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, Matrix.det_one, Real.one_rpow, mul_one]
  have hv_inner : ⟪v, ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)⁻¹).toEuclideanLin v⟫ =
      v.ofLp ⬝ᵥ v.ofLp := by
    have h1inv : (1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [real_inner_toEuclideanLin_eq_dotProduct, h1inv, Matrix.one_mulVec]
  have hSub_inner : ⟪v - S.toEuclideanLin e, Kv⁻¹.toEuclideanLin (v - S.toEuclideanLin e)⟫ =
      (v.ofLp - S *ᵥ e.ofLp) ⬝ᵥ Kv⁻¹ *ᵥ (v.ofLp - S *ᵥ e.ofLp) :=
    real_inner_toEuclideanLin_eq_dotProduct Kv⁻¹ (v - S.toEuclideanLin e) (v - S.toEuclideanLin e)
  have hOm_inner : ⟪e, (lfOmegaInv M L G θ N t).toEuclideanLin e⟫ =
      e.ofLp ⬝ᵥ lfOmegaInv M L G θ N t *ᵥ e.ofLp :=
    real_inner_toEuclideanLin_eq_dotProduct _ e e
  rw [hv_inner, hSub_inner, hOm_inner]
  have hexp_eq :
      θ t * ‖(augH L n).toEuclideanLin eNext‖ ^ 2 / 2 +
        ⟪eNext, (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin eNext⟫ / 2 +
        -(v.ofLp ⬝ᵥ v.ofLp) / 2 =
      e.ofLp ⬝ᵥ lfOmegaInv M L G θ N t *ᵥ e.ofLp / 2 +
        -((v.ofLp - S *ᵥ e.ofLp) ⬝ᵥ Kv⁻¹ *ᵥ (v.ofLp - S *ᵥ e.ofLp)) / 2 := by
    linarith
  calc Real.exp (θ t * ‖(augH L n).toEuclideanLin eNext‖ ^ 2 / 2) *
          Real.exp (⟪eNext, (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin eNext⟫ / 2) *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin (m + n)) : ℝ) / 2) *
            Real.exp (-(v.ofLp ⬝ᵥ v.ofLp) / 2))
      = (2 * Real.pi) ^ (-(Fintype.card (Fin (m + n)) : ℝ) / 2) *
          Real.exp (θ t * ‖(augH L n).toEuclideanLin eNext‖ ^ 2 / 2 +
            ⟪eNext, (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin eNext⟫ / 2 +
            -(v.ofLp ⬝ᵥ v.ofLp) / 2) := by
          rw [Real.exp_add, Real.exp_add]; ring
    _ = (2 * Real.pi) ^ (-(Fintype.card (Fin (m + n)) : ℝ) / 2) *
          Real.exp (e.ofLp ⬝ᵥ lfOmegaInv M L G θ N t *ᵥ e.ofLp / 2 +
            -((v.ofLp - S *ᵥ e.ofLp) ⬝ᵥ Kv⁻¹ *ᵥ (v.ofLp - S *ᵥ e.ofLp)) / 2) := by
          rw [hexp_eq]
    _ = Real.exp (e.ofLp ⬝ᵥ lfOmegaInv M L G θ N t *ᵥ e.ofLp / 2) *
          (Kv.det ^ ((1 : ℝ) / 2) * Kv.det ^ (-(1 : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(Fintype.card (Fin (m + n)) : ℝ) / 2) *
            Real.exp (-((v.ofLp - S *ᵥ e.ofLp) ⬝ᵥ Kv⁻¹ *ᵥ (v.ofLp - S *ᵥ e.ofLp)) / 2)) := by
          rw [hdet_cancel, mul_one, Real.exp_add]; ring
    _ = _ := by ring

/-- Multi-step Gaussian tilting factorization over the full horizon `0, ..., N`:
along any nominal error trajectory `e_{t+1} = (Ã - G̃_t C̃) e_t + (B̃ - G̃_t D̃) v_t`,
the exponential risk-sensitive weight times the product of standard Gaussian noise densities
factors into `exp((1/2) e_0ᵀ Ω̃_0⁻¹ e_0)` times `(∏_t det(K̃_{v_t})^{1/2})` times the product of
the least-favorable conditional Gaussian densities `N(S̃_t e_t, K̃_{v_t})`. -/
theorem lf_gaussian_tilt_horizon {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (θ : ℕ → ℝ) (N : ℕ)
    (hW : ∀ t ≤ N, (lfWInv M L G θ N t).IsHermitian)
    (hKvInv : ∀ t ≤ N, ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
      (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t *
        (augB L M.B - G t * augD M.D)).PosDef)
    (e : ℕ → EuclideanSpace ℝ (AugIdx L n)) (v : ℕ → EuclideanSpace ℝ (Fin (m + n)))
    (he : ∀ t ≤ N, e (t + 1) =
      (augA L M.A - G t * augC L M.C).toEuclideanLin (e t) +
        (augB L M.B - G t * augD M.D).toEuclideanLin (v t)) :
    ∀ k ≤ N + 1,
      Real.exp (∑ s ∈ Finset.Ico (N + 1 - k) (N + 1),
          θ s * ‖(augH L n).toEuclideanLin (e (s + 1))‖ ^ 2 / 2) *
        ∏ s ∈ Finset.Ico (N + 1 - k) (N + 1),
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v s) =
      Real.exp (⟪e (N + 1 - k),
          (lfOmegaInv M L G θ N (N + 1 - k)).toEuclideanLin (e (N + 1 - k))⟫ / 2) *
        (∏ s ∈ Finset.Ico (N + 1 - k) (N + 1), (lfNoiseCov M L G θ N s).det ^ ((1 : ℝ) / 2)) *
        ∏ s ∈ Finset.Ico (N + 1 - k) (N + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            ((lfNoiseGain M L G θ N s).toEuclideanLin (e s)) (lfNoiseCov M L G θ N s) (v s) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [lfOmegaInv_terminal]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ N + 1 := Nat.le_of_succ_le hk
    have hih := ih hk_le
    set t := N + 1 - (k + 1)
    have ht_le : t ≤ N := by omega
    have ht_succ : t + 1 = N + 1 - k := by omega
    rw [← ht_succ] at hih
    have hIco : Finset.Ico t (N + 1) = insert t (Finset.Ico (t + 1) (N + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have ht_notmem : t ∉ Finset.Ico (t + 1) (N + 1) := by simp
    have hstep := lf_gaussian_tilt_step M L G θ N ht_le (hW t ht_le) (hKvInv t ht_le) (e t) (v t)
    dsimp only at hstep
    rw [← he t ht_le] at hstep
    rw [hIco, Finset.sum_insert ht_notmem, Real.exp_add, Finset.prod_insert ht_notmem,
      Finset.prod_insert ht_notmem, Finset.prod_insert ht_notmem]
    calc Real.exp (θ t * ‖(augH L n).toEuclideanLin (e (t + 1))‖ ^ 2 / 2) *
            Real.exp (∑ s ∈ Finset.Ico (t + 1) (N + 1),
              θ s * ‖(augH L n).toEuclideanLin (e (s + 1))‖ ^ 2 / 2) *
            (TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v t) *
              ∏ s ∈ Finset.Ico (t + 1) (N + 1),
                TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v s))
        = Real.exp (θ t * ‖(augH L n).toEuclideanLin (e (t + 1))‖ ^ 2 / 2) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v t) *
            (Real.exp (∑ s ∈ Finset.Ico (t + 1) (N + 1),
              θ s * ‖(augH L n).toEuclideanLin (e (s + 1))‖ ^ 2 / 2) *
              ∏ s ∈ Finset.Ico (t + 1) (N + 1),
                TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v s)) := by ring
      _ = Real.exp (θ t * ‖(augH L n).toEuclideanLin (e (t + 1))‖ ^ 2 / 2) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v t) *
            (Real.exp (⟪e (t + 1),
              (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin (e (t + 1))⟫ / 2) *
              (∏ s ∈ Finset.Ico (t + 1) (N + 1), (lfNoiseCov M L G θ N s).det ^ ((1 : ℝ) / 2)) *
              ∏ s ∈ Finset.Ico (t + 1) (N + 1),
                TauCeti.Probability.multivariateGaussianPDFReal
                  ((lfNoiseGain M L G θ N s).toEuclideanLin (e s))
                  (lfNoiseCov M L G θ N s) (v s)) := by rw [hih]
      _ = (Real.exp (θ t * ‖(augH L n).toEuclideanLin (e (t + 1))‖ ^ 2 / 2) *
            Real.exp (⟪e (t + 1),
              (lfOmegaInv M L G θ N (t + 1)).toEuclideanLin (e (t + 1))⟫ / 2) *
            TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v t)) *
            ((∏ s ∈ Finset.Ico (t + 1) (N + 1), (lfNoiseCov M L G θ N s).det ^ ((1 : ℝ) / 2)) *
              ∏ s ∈ Finset.Ico (t + 1) (N + 1),
                TauCeti.Probability.multivariateGaussianPDFReal
                  ((lfNoiseGain M L G θ N s).toEuclideanLin (e s))
                  (lfNoiseCov M L G θ N s) (v s)) := by ring
      _ = (Real.exp (⟪e t, (lfOmegaInv M L G θ N t).toEuclideanLin (e t)⟫ / 2) *
            (lfNoiseCov M L G θ N t).det ^ ((1 : ℝ) / 2) *
            TauCeti.Probability.multivariateGaussianPDFReal
              ((lfNoiseGain M L G θ N t).toEuclideanLin (e t))
              (lfNoiseCov M L G θ N t) (v t)) *
            ((∏ s ∈ Finset.Ico (t + 1) (N + 1), (lfNoiseCov M L G θ N s).det ^ ((1 : ℝ) / 2)) *
              ∏ s ∈ Finset.Ico (t + 1) (N + 1),
                TauCeti.Probability.multivariateGaussianPDFReal
                  ((lfNoiseGain M L G θ N s).toEuclideanLin (e s))
                  (lfNoiseCov M L G θ N s) (v s)) := by rw [hstep]
      _ = _ := by ring

/-- Horizon-level Gaussian tilting factorization specialized to Algorithm 1's gain sequence
`G̃_t = rflsGainSeq M L V₀ c t` and risk-sensitivity sequence `θ_t = rflsThetaSeq M L V₀ c t`:
under `V₀ > 0` and `c t ≥ 0`, `rfls_backward_wellPosed` automatically supplies the Hermitian and
Schur-complement positivity hypotheses of `lf_gaussian_tilt_horizon` over `[0, N]` (`Finset.range
(N + 1)`), yielding the full-horizon factorization (and every suffix `[t, N]` for `t ≤ N + 1`).
-/
theorem lf_gaussian_tilt_horizon_rfls {n m : ℕ} [NeZero n] (M : StateSpaceModel n m) (L : ℕ)
    {V₀ : Matrix (AugIdx L n) (AugIdx L n) ℝ} (hV₀ : V₀.PosDef)
    {c : ℕ → ℝ} (hc : ∀ t, 0 ≤ c t) (N : ℕ)
    (e : ℕ → EuclideanSpace ℝ (AugIdx L n)) (v : ℕ → EuclideanSpace ℝ (Fin (m + n)))
    (he : ∀ t ≤ N, e (t + 1) =
      (augA L M.A - rflsGainSeq M L V₀ c t * augC L M.C).toEuclideanLin (e t) +
        (augB L M.B - rflsGainSeq M L V₀ c t * augD M.D).toEuclideanLin (v t)) :
    let G := rflsGainSeq M L V₀ c
    let θ := rflsThetaSeq M L V₀ c
    (Real.exp (∑ t ∈ Finset.range (N + 1),
          θ t * ‖(augH L n).toEuclideanLin (e (t + 1))‖ ^ 2 / 2) *
        ∏ t ∈ Finset.range (N + 1),
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v t) =
      Real.exp (⟪e 0, (lfOmegaInv M L G θ N 0).toEuclideanLin (e 0)⟫ / 2) *
        (∏ t ∈ Finset.range (N + 1), (lfNoiseCov M L G θ N t).det ^ ((1 : ℝ) / 2)) *
        ∏ t ∈ Finset.range (N + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            ((lfNoiseGain M L G θ N t).toEuclideanLin (e t)) (lfNoiseCov M L G θ N t) (v t)) ∧
    (∀ t ≤ N + 1,
      Real.exp (∑ s ∈ Finset.Ico t (N + 1),
          θ s * ‖(augH L n).toEuclideanLin (e (s + 1))‖ ^ 2 / 2) *
        ∏ s ∈ Finset.Ico t (N + 1),
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 (v s) =
      Real.exp (⟪e t, (lfOmegaInv M L G θ N t).toEuclideanLin (e t)⟫ / 2) *
        (∏ s ∈ Finset.Ico t (N + 1), (lfNoiseCov M L G θ N s).det ^ ((1 : ℝ) / 2)) *
        ∏ s ∈ Finset.Ico t (N + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            ((lfNoiseGain M L G θ N s).toEuclideanLin (e s)) (lfNoiseCov M L G θ N s) (v s)) := by
  intro G θ
  have hW : ∀ t ≤ N, (lfWInv M L G θ N t).IsHermitian :=
    fun t ht ↦ (rfls_backward_wellPosed M L hV₀ hc N ht).1.isHermitian
  have hKvInv : ∀ t ≤ N, ((1 : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) -
      (augB L M.B - G t * augD M.D)ᵀ * lfWInv M L G θ N t *
        (augB L M.B - G t * augD M.D)).PosDef :=
    fun t ht ↦ (rfls_backward_wellPosed M L hV₀ hc N ht).2.1
  have hhor := lf_gaussian_tilt_horizon M L G θ N hW hKvInv e v he
  have h0 := hhor (N + 1) le_rfl
  rw [Nat.sub_self, Nat.Ico_zero_eq_range] at h0
  refine ⟨h0, fun t ht ↦ ?_⟩
  have hk := hhor (N + 1 - t) (Nat.sub_le (N + 1) t)
  rwa [Nat.sub_sub_self ht] at hk

/-- Nominal recovery when `θ_t = 0` for all `t`: Algorithm 3 yields
`Ω̃_t⁻¹ = 0`, `W_{t+1}⁻¹ = 0`, `K̃_{v_t} = I`, and `S̃_t = 0` for all `t`. -/
theorem lf_zero_theta {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ) (N : ℕ) :
    (∀ t, lfOmegaInv M L G (fun _ ↦ 0) N t = 0) ∧
    (∀ t, lfWInv M L G (fun _ ↦ 0) N t = 0) ∧
    (∀ t, lfNoiseCov M L G (fun _ ↦ 0) N t = 1) ∧
    (∀ t, lfNoiseGain M L G (fun _ ↦ 0) N t = 0) := by
  have haux : ∀ k, lfOmegaInvAux M L G (fun _ ↦ 0) N k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [lfOmegaInvAux, lfBackwardStepOmega_def, ih]
  have hOm : ∀ t, lfOmegaInv M L G (fun _ ↦ 0) N t = 0 := fun t ↦ by
    rw [lfOmegaInv_def]
    split_ifs <;> simp [haux]
  have hW : ∀ t, lfWInv M L G (fun _ ↦ 0) N t = 0 := fun t ↦ by
    simp [lfWInv_def, hOm]
  have hKv : ∀ t, lfNoiseCov M L G (fun _ ↦ 0) N t = 1 := fun t ↦ by
    simp [lfNoiseCov_def, hW]
  have hS : ∀ t, lfNoiseGain M L G (fun _ ↦ 0) N t = 0 := fun t ↦ by
    simp [lfNoiseGain_def, hW]
  exact ⟨hOm, hW, hKv, hS⟩

/-! ### 4. Reduction from Augmented Least-Favorable Model to State-Space Model (Eq. 26) -/

/-- Recursive trajectory `η_t = [ξ_t; ẽ_t]` of the augmented least-favorable model
(`\ref{least_favorable_model}`): `η_{t+1} = Ā_t η_t + B̄_t ε_t`. -/
noncomputable def lfStateTraj {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) :
    ℕ → EuclideanSpace ℝ (LFIdx L n)
  | 0 => η₀
  | t + 1 =>
    (lfA M L (G t) (S t)).toEuclideanLin (lfStateTraj M L G S Lfac η₀ ε t) +
      (lfB M L (G t) (Lfac t)).toEuclideanLin (ε t)

/-- Initial state of `lfStateTraj`. -/
@[simp]
theorem lfStateTraj_zero {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) :
    lfStateTraj M L G S Lfac η₀ ε 0 = η₀ := by rfl

/-- Step equation of `lfStateTraj`. -/
@[simp]
theorem lfStateTraj_succ {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) (t : ℕ) :
    lfStateTraj M L G S Lfac η₀ ε (t + 1) =
      (lfA M L (G t) (S t)).toEuclideanLin (lfStateTraj M L G S Lfac η₀ ε t) +
        (lfB M L (G t) (Lfac t)).toEuclideanLin (ε t) := by rfl

/-- Output `y_t = C̄_t η_t + D̄_t ε_t` of the augmented least-favorable model. -/
noncomputable def lfOutputTraj {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  (lfC M L (S t)).toEuclideanLin (lfStateTraj M L G S Lfac η₀ ε t) +
    (lfD M (Lfac t)).toEuclideanLin (ε t)

/-- Defining equation for `lfOutputTraj`. -/
theorem lfOutputTraj_def {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) (t : ℕ) :
    lfOutputTraj M L G S Lfac η₀ ε t =
      (lfC M L (S t)).toEuclideanLin (lfStateTraj M L G S Lfac η₀ ε t) +
        (lfD M (Lfac t)).toEuclideanLin (ε t) := by rfl

/-- Extract the upper `ξ_t` component of `η_t = [ξ_t; ẽ_t]`. -/
noncomputable def lfXi {L n : ℕ} (η : EuclideanSpace ℝ (LFIdx L n)) :
    EuclideanSpace ℝ (AugIdx L n) :=
  (EuclideanSpace.sumEquivProd η).1

/-- Extract the lower `ẽ_t` component of `η_t = [ξ_t; ẽ_t]`. -/
noncomputable def lfErr {L n : ℕ} (η : EuclideanSpace ℝ (LFIdx L n)) :
    EuclideanSpace ℝ (AugIdx L n) :=
  (EuclideanSpace.sumEquivProd η).2

/-- Entrywise evaluation of `lfXi`. -/
@[simp]
theorem lfXi_apply {L n : ℕ} (η : EuclideanSpace ℝ (LFIdx L n)) (p : AugIdx L n) :
    lfXi η p = η (Sum.inl p) := by rfl

/-- Entrywise evaluation of `lfErr`. -/
@[simp]
theorem lfErr_apply {L n : ℕ} (η : EuclideanSpace ℝ (LFIdx L n)) (p : AugIdx L n) :
    lfErr η p = η (Sum.inr p) := by rfl

/-- Augmented-to-state-space reduction (Eq. `\ref{LF_x}`): along any trajectory of
`\ref{least_favorable_model}`, with driving noise `ṽ_t := S̃_t ẽ_t + L_t ε_t`:
1. `ξ_{t+1} = Ã ξ_t + B̃ ṽ_t` and `y_t = C̃ ξ_t + D̃ ṽ_t`;
2. the top block `x_t := blockVec ξ_t 0` satisfies the non-augmented least-favorable state-space
   equations `x_{t+1} = A x_t + B ṽ_t` and `y_t = C x_t + D ṽ_t`;
3. every shifted block `j + 1` satisfies `blockVec ξ_{t+1} (j.succ) = blockVec ξ_t j.castSucc`,
   preserving the exact lag-`L` delay structure. -/
theorem lfTraj_stateSpace_reduction {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n))) (t : ℕ) :
    let η := lfStateTraj M L G S Lfac η₀ ε
    let v : EuclideanSpace ℝ (Fin (m + n)) :=
      (S t).toEuclideanLin (lfErr (η t)) + (Lfac t).toEuclideanLin (ε t)
    lfXi (η (t + 1)) =
      (augA L M.A).toEuclideanLin (lfXi (η t)) + (augB L M.B).toEuclideanLin v ∧
    lfOutputTraj M L G S Lfac η₀ ε t =
      (augC L M.C).toEuclideanLin (lfXi (η t)) + (augD M.D).toEuclideanLin v ∧
    blockVec (lfXi (η (t + 1))).ofLp 0 =
      M.A *ᵥ blockVec (lfXi (η t)).ofLp 0 + M.B *ᵥ v.ofLp ∧
    (lfOutputTraj M L G S Lfac η₀ ε t).ofLp =
      M.C *ᵥ blockVec (lfXi (η t)).ofLp 0 + M.D *ᵥ v.ofLp ∧
    ∀ j : Fin L,
      blockVec (lfXi (η (t + 1))).ofLp j.succ = blockVec (lfXi (η t)).ofLp j.castSucc := by
  intro η v
  have hξ_step : lfXi (η (t + 1)) =
      (augA L M.A).toEuclideanLin (lfXi (η t)) + (augB L M.B).toEuclideanLin v := by
    ext p
    have hη_inl : (η (t + 1)) (Sum.inl p) =
        ((augA L M.A *ᵥ (lfXi (η t)).ofLp) p + ((augB L M.B * S t) *ᵥ (lfErr (η t)).ofLp) p) +
          ((augB L M.B * Lfac t) *ᵥ (ε t).ofLp) p := by
      change ((lfA M L (G t) (S t) *ᵥ (η t).ofLp) (Sum.inl p)) +
          ((lfB M L (G t) (Lfac t) *ᵥ (ε t).ofLp) (Sum.inl p)) = _
      rw [lfA_def, lfB_def, Matrix.fromRows_mul, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
      rfl
    have hv_ofLp : v.ofLp = S t *ᵥ (lfErr (η t)).ofLp + Lfac t *ᵥ (ε t).ofLp := rfl
    change (η (t + 1)) (Sum.inl p) =
      (augA L M.A *ᵥ (lfXi (η t)).ofLp) p + (augB L M.B *ᵥ v.ofLp) p
    rw [hη_inl, hv_ofLp, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, add_assoc]
  have hy_step : lfOutputTraj M L G S Lfac η₀ ε t =
      (augC L M.C).toEuclideanLin (lfXi (η t)) + (augD M.D).toEuclideanLin v := by
    ext i
    have hy_i : lfOutputTraj M L G S Lfac η₀ ε t i =
        ((augC L M.C *ᵥ (lfXi (η t)).ofLp) i + ((augD M.D * S t) *ᵥ (lfErr (η t)).ofLp) i) +
          ((augD M.D * Lfac t) *ᵥ (ε t).ofLp) i := by
      change ((lfC M L (S t) *ᵥ (η t).ofLp) i) + ((lfD M (Lfac t) *ᵥ (ε t).ofLp) i) = _
      rw [lfC_def, lfD_def, Matrix.fromCols_mulVec]
      rfl
    have hv_ofLp : v.ofLp = S t *ᵥ (lfErr (η t)).ofLp + Lfac t *ᵥ (ε t).ofLp := rfl
    change lfOutputTraj M L G S Lfac η₀ ε t i =
      (augC L M.C *ᵥ (lfXi (η t)).ofLp) i + (augD M.D *ᵥ v.ofLp) i
    rw [hy_i, hv_ofLp, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, add_assoc]
  have htop : blockVec (lfXi (η (t + 1))).ofLp 0 =
      M.A *ᵥ blockVec (lfXi (η t)).ofLp 0 + M.B *ᵥ v.ofLp := by
    have hofLp : (lfXi (η (t + 1))).ofLp =
        augA L M.A *ᵥ (lfXi (η t)).ofLp + augB L M.B *ᵥ v.ofLp :=
      congrArg WithLp.ofLp hξ_step
    ext a
    rw [blockVec_apply, hofLp, Pi.add_apply, Pi.add_apply]
    have hA0 := congrFun (blockVec_augA_mulVec_zero L M.A (lfXi (η t)).ofLp) a
    have hB0 : (augB L M.B *ᵥ v.ofLp) (0, a) = (M.B *ᵥ v.ofLp) a := by
      simp [Matrix.mulVec, dotProduct]
    rw [← blockVec_apply (augA L M.A *ᵥ (lfXi (η t)).ofLp) 0 a, hA0, hB0]
  have hy_nonaug : (lfOutputTraj M L G S Lfac η₀ ε t).ofLp =
      M.C *ᵥ blockVec (lfXi (η t)).ofLp 0 + M.D *ᵥ v.ofLp := by
    have hofLp : (lfOutputTraj M L G S Lfac η₀ ε t).ofLp =
        augC L M.C *ᵥ (lfXi (η t)).ofLp + augD M.D *ᵥ v.ofLp :=
      congrArg WithLp.ofLp hy_step
    rw [hofLp, augD_eq]
    congr 1
    ext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, augC_apply, blockVec_apply]
    rw [Finset.sum_eq_single (0 : Fin (L + 1))]
    · simp
    · intro k _ hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hshift : ∀ j : Fin L,
      blockVec (lfXi (η (t + 1))).ofLp j.succ = blockVec (lfXi (η t)).ofLp j.castSucc := by
    intro j
    have hofLp : (lfXi (η (t + 1))).ofLp =
        augA L M.A *ᵥ (lfXi (η t)).ofLp + augB L M.B *ᵥ v.ofLp :=
      congrArg WithLp.ofLp hξ_step
    ext a
    rw [blockVec_apply, hofLp, Pi.add_apply]
    have hAs := congrFun (blockVec_augA_mulVec_succ L M.A (lfXi (η t)).ofLp j) a
    have hBs : (augB L M.B *ᵥ v.ofLp) (j.succ, a) = 0 := by
      simp [Matrix.mulVec, dotProduct]
    rw [← blockVec_apply (augA L M.A *ᵥ (lfXi (η t)).ofLp) j.succ a, hAs, hBs, add_zero]
  exact ⟨hξ_step, hy_step, htop, hy_nonaug, hshift⟩

/-- Self-consistency of the error component `ẽ_t` in `\ref{least_favorable_model}`:
if `ξ̂_t` is driven by the nominal predictor recursion `ξ̂_{t+1} = Ã ξ̂_t + G̃_t (y_t - C̃ ξ̂_t)`
starting from `ẽ_0 = ξ_0 - ξ̂_0`, then `ẽ_t = ξ_t - ξ̂_t` for every `t`. -/
theorem lfTraj_error_consistent {n m : ℕ} (M : StateSpaceModel n m) (L : ℕ)
    (G : ℕ → Matrix (AugIdx L n) (Fin m) ℝ)
    (S : ℕ → Matrix (Fin (m + n)) (AugIdx L n) ℝ)
    (Lfac : ℕ → Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (η₀ : EuclideanSpace ℝ (LFIdx L n))
    (ε : ℕ → EuclideanSpace ℝ (Fin (m + n)))
    (ξHat : ℕ → EuclideanSpace ℝ (AugIdx L n))
    (h0 : lfErr η₀ = lfXi η₀ - ξHat 0)
    (hrec : ∀ t, ξHat (t + 1) =
      (augA L M.A).toEuclideanLin (ξHat t) +
        (G t).toEuclideanLin
          (lfOutputTraj M L G S Lfac η₀ ε t - (augC L M.C).toEuclideanLin (ξHat t)))
    (t : ℕ) :
    lfErr (lfStateTraj M L G S Lfac η₀ ε t) =
      lfXi (lfStateTraj M L G S Lfac η₀ ε t) - ξHat t := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    obtain ⟨hξ, hy, _, _, _⟩ := lfTraj_stateSpace_reduction M L G S Lfac η₀ ε t
    set η := lfStateTraj M L G S Lfac η₀ ε
    set v : EuclideanSpace ℝ (Fin (m + n)) :=
      (S t).toEuclideanLin (lfErr (η t)) + (Lfac t).toEuclideanLin (ε t)
    have herr_step : lfErr (η (t + 1)) =
        (augA L M.A - G t * augC L M.C).toEuclideanLin (lfErr (η t)) +
          (augB L M.B - G t * augD M.D).toEuclideanLin v := by
      ext p
      have hη_inr : (η (t + 1)) (Sum.inr p) =
          (((augA L M.A - G t * augC L M.C + (augB L M.B - G t * augD M.D) * S t) *ᵥ
            (lfErr (η t)).ofLp) p) +
          (((augB L M.B - G t * augD M.D) * Lfac t) *ᵥ (ε t).ofLp) p := by
        change ((lfA M L (G t) (S t) *ᵥ (η t).ofLp) (Sum.inr p)) +
            ((lfB M L (G t) (Lfac t) *ᵥ (ε t).ofLp) (Sum.inr p)) = _
        rw [lfA_def, lfB_def, Matrix.fromRows_mul, Matrix.fromBlocks_mulVec, Matrix.fromRows_mulVec]
        simp [Matrix.zero_mulVec]
        rfl
      have hv_ofLp : v.ofLp = S t *ᵥ (lfErr (η t)).ofLp + Lfac t *ᵥ (ε t).ofLp := rfl
      change (η (t + 1)) (Sum.inr p) =
        ((augA L M.A - G t * augC L M.C) *ᵥ (lfErr (η t)).ofLp) p +
          ((augB L M.B - G t * augD M.D) *ᵥ v.ofLp) p
      rw [hη_inr, hv_ofLp, Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, add_assoc]
    rw [herr_step, hξ, hrec t, hy, ih]
    ext p
    change ((augA L M.A - G t * augC L M.C) *ᵥ (lfXi (η t) - ξHat t).ofLp) p +
        ((augB L M.B - G t * augD M.D) *ᵥ v.ofLp) p =
      ((augA L M.A *ᵥ (lfXi (η t)).ofLp) p + (augB L M.B *ᵥ v.ofLp) p) -
        ((augA L M.A *ᵥ (ξHat t).ofLp) p +
          (G t *ᵥ (augC L M.C *ᵥ (lfXi (η t)).ofLp + augD M.D *ᵥ v.ofLp -
            augC L M.C *ᵥ (ξHat t).ofLp)) p)
    have hdiff : (lfXi (η t) - ξHat t).ofLp = (lfXi (η t)).ofLp - (ξHat t).ofLp := rfl
    rw [hdiff, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, ← Matrix.mulVec_mulVec]
    ring

end Papers.arxiv_2210_16802
