module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2209_08486.DampedPlateMatrix
public import Papers.arxiv_2209_08486.FdmLaplacian
public import Papers.arxiv_2209_08486.TriggianiSteering

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semidiscrete Finite-Difference Damped Plate Control System and Uniform Null Controllability

This module formalizes the semidiscrete finite-difference (FDM) control system and the
verification of hypotheses `(A1)`–`(A3)` with the uniform $T^{-3/2}$ null-steering energy bound
of Geredeli–Givens–Zytoon (`arXiv:2209.08486v1`):

1. **Semidiscrete FDM Control System**: the FDM generator `fdmGenerator`, input matrix `fdmInput`,
   block Kalman matrix `fdmKalman`, explicit inverse `fdmKalmanInv`, reindexed `Fin 2 × (Fin n ×
   Fin n)` inverse `fdmKalmanBlockInv`, variation-of-constants solution `fdmSolution`, and full
   equivalence with the matrix ODE and 5-point central-difference stencil ODEs.
2. **Verification of `(A1)`–`(A3)` and Uniform Null Controllability**: full Kalman rank
   `2 * (n * n)`, uniform-in-`n` bound on `‖fdmKalmanInv a n rho‖` and
   `‖fdmKalmanBlockInv a n rho‖`, semigroup contraction via dissipativity and maximality,
   uniform analyticity `‖A_N e^{t A_N}‖ ≤ E_1 / t`, uniform exponential decay
   `‖e^{t A_N}‖ ≤ C_ρ e^{-γ_ρ (8/a²) t}`, the explicit Section 4.2 formula for
   `fdmSteeringControl`, the bounded-horizon uniform theorem
   `fdm_null_controllability_uniform_bound`, and the all-`T > 0` extension
   `fdm_null_controllability_uniform_bound_all_pos`.

## Main declarations

- `Papers.arxiv_2209_08486.fdmGenerator`, `Papers.arxiv_2209_08486.fdmGenerator_def`,
  `Papers.arxiv_2209_08486.fdmGenerator_mulVec_elim`, `Papers.arxiv_2209_08486.fdmInput`,
  `Papers.arxiv_2209_08486.fdmInput_def`, `Papers.arxiv_2209_08486.fdmInput_mulVec`,
  `Papers.arxiv_2209_08486.fdmKalman`, `Papers.arxiv_2209_08486.fdmKalman_def`,
  `Papers.arxiv_2209_08486.fdmKalmanInv`, `Papers.arxiv_2209_08486.fdmKalmanInv_def`,
  `Papers.arxiv_2209_08486.fdmKalmanBlockInv`,
  `Papers.arxiv_2209_08486.fdmKalmanBlockInv_def`,
  `Papers.arxiv_2209_08486.fdmKalmanBlockInv_apply`,
  `Papers.arxiv_2209_08486.kalmanBlockMatrix_fdm_eq`,
  `Papers.arxiv_2209_08486.kalmanBlockMatrix_fdm_mul_inv`,
  `Papers.arxiv_2209_08486.fdmKalmanBlockInv_mul_kalmanBlockMatrix`,
  `Papers.arxiv_2209_08486.l2_opNorm_fdmKalmanBlockInv_eq`.
- `Papers.arxiv_2209_08486.fdmSolution`, `Papers.arxiv_2209_08486.fdmSolution_def`,
  `Papers.arxiv_2209_08486.fdmSolution_zero`, `Papers.arxiv_2209_08486.fdmSolution_zero_inl`,
  `Papers.arxiv_2209_08486.fdmSolution_zero_inr`,
  `Papers.arxiv_2209_08486.integralEq_fdmSolution`,
  `Papers.arxiv_2209_08486.hasDerivAt_fdmSolution`,
  `Papers.arxiv_2209_08486.hasDerivAt_fdmSolution_inl`,
  `Papers.arxiv_2209_08486.hasDerivAt_fdmSolution_inr`,
  `Papers.arxiv_2209_08486.hasDerivAt_fdmSolution_inl_stencil`,
  `Papers.arxiv_2209_08486.hasDerivAt_fdmSolution_inr_stencil`.
- `Papers.arxiv_2209_08486.fdmKalman_mul_inv`, `Papers.arxiv_2209_08486.fdmKalmanInv_mul`,
  `Papers.arxiv_2209_08486.isUnit_fdmKalman`, `Papers.arxiv_2209_08486.fdm_satisfies_A1`,
  `Papers.arxiv_2209_08486.fdm_satisfies_A2`,
  `Papers.arxiv_2209_08486.l2_opNorm_fdmKalmanBlockInv_le`,
  `Papers.arxiv_2209_08486.isDissipative_fdmGenerator`,
  `Papers.arxiv_2209_08486.isUnit_smul_one_sub_fdmGenerator`,
  `Papers.arxiv_2209_08486.fdm_satisfies_A3_zero`,
  `Papers.arxiv_2209_08486.fdm_satisfies_A3_one`,
  `Papers.arxiv_2209_08486.l2_opNorm_exp_fdmGenerator_le_exp_decay`.
- `Papers.arxiv_2209_08486.fdmSteeringControl`,
  `Papers.arxiv_2209_08486.fdmSteeringControl_def`,
  `Papers.arxiv_2209_08486.fdmLaplacian_mulVec_deriv_mu1`,
  `Papers.arxiv_2209_08486.fdmSteeringControl_eq`,
  `Papers.arxiv_2209_08486.fdmSolution_fdmSteeringControl_eq_zero`,
  `Papers.arxiv_2209_08486.fdm_null_controllability_uniform_bound`,
  `Papers.arxiv_2209_08486.fdm_null_controllability_uniform_bound_all_pos`.

## Source correspondence

Formalizes Section 3 (`lines 452–646, 675–1048`) of `main.tex`
(`arXiv:2209.08486v1`), skipping `%`-commented lines `618–623`:
- , , , , :
  `fdmGenerator`, `fdmInput`, `fdmSolution`, `hasDerivAt_fdmSolution_inl`,
  `hasDerivAt_fdmSolution_inr`, `hasDerivAt_fdmSolution_inl_stencil`,
  `hasDerivAt_fdmSolution_inr_stencil`.
- , , : `fdmKalman`, `fdmKalmanInv`,
  `fdmKalmanBlockInv`, `fdm_satisfies_A1`, `fdm_satisfies_A2`, `fdm_satisfies_A3_zero`,
  `fdm_satisfies_A3_one`.
- , : `fdmSteeringControl`,
  `fdm_null_controllability_uniform_bound`, `fdm_null_controllability_uniform_bound_all_pos`.

## Formalization Notes

In addition to the errata already recorded in `FdmLaplacian.lean` and `DampedPlateMatrix.lean`:
1. Section 3 (lines 579–610) writes `(t)` arguments on the initial vectors `v_{0,N}, w_{0,N}`.
2. `Theorem \ref{thm:FDM}` (`\eqref{controlboundFDM1}`) assumes terminal time `T` arbitrarily small,
   whereas `fdm_null_controllability_uniform_bound` holds on `(0, T₀]` for every `T₀ > 0` and
   `fdm_null_controllability_uniform_bound_all_pos` holds for all `T > 0`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_08486

/-! ### 1. Semidiscrete FDM Control System -/

section SemidiscreteSystem

/-- Semidiscrete finite-difference damped plate generator matrix
$\mathcal{A}_{FD,N} = \begin{bmatrix} 0 & D_N \\ -D_N & -\rho D_N \end{bmatrix}$. -/
noncomputable def fdmGenerator (a : ℝ) (n : ℕ) (rho : ℝ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ :=
  dampedPlateGenerator (fdmLaplacian a n) rho

/-- Definitional unfolding of `fdmGenerator`. -/
theorem fdmGenerator_def (a : ℝ) (n : ℕ) (rho : ℝ) :
    fdmGenerator a n rho = dampedPlateGenerator (fdmLaplacian a n) rho := rfl

/-- Semidiscrete finite-difference control input matrix
$\mathcal{B}_N = \begin{bmatrix} 0 \\ I_N \end{bmatrix}$. -/
def fdmInput (n : ℕ) : Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) (Fin n × Fin n) ℝ :=
  dampedPlateInput (Fin n × Fin n)

/-- Definitional unfolding of `fdmInput`. -/
theorem fdmInput_def (n : ℕ) : fdmInput n = dampedPlateInput (Fin n × Fin n) := rfl

/-- Semidiscrete finite-difference Kalman controllability matrix
$\mathcal{K}_N = \begin{bmatrix} 0 & D_N \\ I_N & -\rho D_N \end{bmatrix}$. -/
noncomputable def fdmKalman (a : ℝ) (n : ℕ) (rho : ℝ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ :=
  dampedPlateKalman (fdmLaplacian a n) rho

/-- Definitional unfolding of `fdmKalman`. -/
theorem fdmKalman_def (a : ℝ) (n : ℕ) (rho : ℝ) :
    fdmKalman a n rho = dampedPlateKalman (fdmLaplacian a n) rho := rfl

/-- Explicit inverse of the semidiscrete finite-difference Kalman matrix:
$\mathcal{K}_N^{-1} = \begin{bmatrix} \rho I_N & I_N \\ D_N^{-1} & 0 \end{bmatrix}$. -/
noncomputable def fdmKalmanInv (a : ℝ) (n : ℕ) (rho : ℝ) :
    Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ :=
  dampedPlateKalmanInv (fdmLaplacian a n) rho

/-- Definitional unfolding of `fdmKalmanInv`. -/
theorem fdmKalmanInv_def (a : ℝ) (n : ℕ) (rho : ℝ) :
    fdmKalmanInv a n rho = dampedPlateKalmanInv (fdmLaplacian a n) rho := rfl

/-- Reindexed `Fin 2 × (Fin n × Fin n)` right and left inverse of
`kalmanBlockMatrix 1 (fdmGenerator a n rho) (fdmInput n)` obtained by pulling back the rows of
`fdmKalmanInv a n rho` along `finTwoProdEquivSum (Fin n × Fin n)`. -/
noncomputable def fdmKalmanBlockInv (a : ℝ) (n : ℕ) (rho : ℝ) :
    Matrix (Fin 2 × (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ :=
  (fdmKalmanInv a n rho).submatrix (finTwoProdEquivSum (Fin n × Fin n)) id

/-- Definitional unfolding of `fdmKalmanBlockInv`. -/
theorem fdmKalmanBlockInv_def (a : ℝ) (n : ℕ) (rho : ℝ) :
    fdmKalmanBlockInv a n rho =
      (fdmKalmanInv a n rho).submatrix (finTwoProdEquivSum (Fin n × Fin n)) id := rfl

/-- Entrywise evaluation of `fdmKalmanBlockInv`. -/
@[simp, grind =]
theorem fdmKalmanBlockInv_apply (a : ℝ) (n : ℕ) (rho : ℝ)
    (jc : Fin 2 × (Fin n × Fin n)) (s : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    fdmKalmanBlockInv a n rho jc s =
      fdmKalmanInv a n rho (finTwoProdEquivSum (Fin n × Fin n) jc) s := rfl

/-- Action of `fdmGenerator a n rho` on a split state `Sum.elim v w`. -/
theorem fdmGenerator_mulVec_elim (a : ℝ) (n : ℕ) (rho : ℝ) (v w : Fin n × Fin n → ℝ) :
    fdmGenerator a n rho *ᵥ Sum.elim v w =
      Sum.elim (fdmLaplacian a n *ᵥ w) (-(fdmLaplacian a n *ᵥ (v + rho • w))) := by
  rw [fdmGenerator_def, dampedPlateGenerator_def, Matrix.fromBlocks_mulVec]
  ext s; cases s with
  | inl ij => simp
  | inr ij =>
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.neg_mulVec, Matrix.smul_mulVec]
    ring

/-- Action of `fdmInput n` on a grid control vector `u`. -/
theorem fdmInput_mulVec (n : ℕ) (u : Fin n × Fin n → ℝ) :
    fdmInput n *ᵥ u = Sum.elim (0 : Fin n × Fin n → ℝ) u := by
  rw [fdmInput_def, dampedPlateInput_def]
  ext s; cases s with
  | inl ij => simp [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl]
  | inr ij => simp [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inr, Matrix.one_apply]

/-- Identification of `kalmanBlockMatrix 1 (fdmGenerator a n rho) (fdmInput n)` with the column
reindexing of `fdmKalman a n rho` via `finTwoProdEquivSum (Fin n × Fin n)`. -/
theorem kalmanBlockMatrix_fdm_eq (a : ℝ) (n : ℕ) (rho : ℝ) :
    kalmanBlockMatrix 1 (fdmGenerator a n rho) (fdmInput n) =
      (fdmKalman a n rho).submatrix id (finTwoProdEquivSum (Fin n × Fin n)) := by
  ext r ⟨j, c⟩
  fin_cases j
  · simp only [Matrix.submatrix_apply, id_eq, kalmanBlockMatrix_apply, pow_zero,
      Matrix.one_mul, fdmInput_def, dampedPlateInput_def, fdmKalman_def, dampedPlateKalman_def]
    cases r with
    | inl i => simp [Matrix.fromRows_apply_inl, Matrix.fromBlocks]
    | inr i => simp [Matrix.fromRows_apply_inr, Matrix.fromBlocks]
  · simp only [Matrix.submatrix_apply, id_eq, kalmanBlockMatrix_apply, pow_one, fdmGenerator_def,
      fdmInput_def, dampedPlateGenerator_mul_dampedPlateInput, fdmKalman_def,
      dampedPlateKalman_def]
    cases r with
    | inl i => simp [Matrix.fromRows_apply_inl, Matrix.fromBlocks]
    | inr i => simp [Matrix.fromRows_apply_inr, Matrix.fromBlocks]

/-- Right inverse identity `K * fdmKalmanBlockInv = 1` for `a > 0`. -/
theorem kalmanBlockMatrix_fdm_mul_inv {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    kalmanBlockMatrix 1 (fdmGenerator a n rho) (fdmInput n) * fdmKalmanBlockInv a n rho = 1 := by
  rw [kalmanBlockMatrix_fdm_eq, fdmKalmanBlockInv_def]
  ext r s
  rw [Matrix.mul_apply]
  have hsum :
      (∑ jc : Fin 2 × (Fin n × Fin n),
          fdmKalman a n rho r (finTwoProdEquivSum (Fin n × Fin n) jc) *
            fdmKalmanInv a n rho (finTwoProdEquivSum (Fin n × Fin n) jc) s) =
        ∑ k : (Fin n × Fin n) ⊕ (Fin n × Fin n),
          fdmKalman a n rho r k * fdmKalmanInv a n rho k s :=
    Fintype.sum_equiv (finTwoProdEquivSum (Fin n × Fin n)) _ _ (fun _ ↦ rfl)
  change (∑ jc : Fin 2 × (Fin n × Fin n),
      fdmKalman a n rho r (finTwoProdEquivSum (Fin n × Fin n) jc) *
        fdmKalmanInv a n rho (finTwoProdEquivSum (Fin n × Fin n) jc) s) = _
  rw [hsum, ← Matrix.mul_apply, fdmKalman_def, fdmKalmanInv_def,
    dampedPlateKalman_mul_inv (isUnit_fdmLaplacian ha n) rho]

/-- Left inverse identity `fdmKalmanBlockInv * K = 1` for `a > 0`. -/
theorem fdmKalmanBlockInv_mul_kalmanBlockMatrix {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    fdmKalmanBlockInv a n rho * kalmanBlockMatrix 1 (fdmGenerator a n rho) (fdmInput n) = 1 := by
  rw [kalmanBlockMatrix_fdm_eq, fdmKalmanBlockInv_def]
  ext jc₁ jc₂
  rw [Matrix.mul_apply]
  change (∑ s : (Fin n × Fin n) ⊕ (Fin n × Fin n),
      fdmKalmanInv a n rho (finTwoProdEquivSum (Fin n × Fin n) jc₁) s *
        fdmKalman a n rho s (finTwoProdEquivSum (Fin n × Fin n) jc₂)) =
    (1 : Matrix (Fin 2 × (Fin n × Fin n)) (Fin 2 × (Fin n × Fin n)) ℝ) jc₁ jc₂
  rw [← Matrix.mul_apply, fdmKalmanInv_def, fdmKalman_def,
    dampedPlateKalmanInv_mul (isUnit_fdmLaplacian ha n) rho, Matrix.one_apply, Matrix.one_apply]
  simp only [(finTwoProdEquivSum (Fin n × Fin n)).apply_eq_iff_eq]

private lemma l2_opNorm_submatrix_row_le {m m' p : Type*} [Fintype m] [Fintype m'] [Fintype p]
    [DecidableEq p] (A : Matrix m p ℝ) (e : m' ≃ m) :
    ‖A.submatrix e id‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg x))).mp ?_
  have hsq : ‖(A.submatrix e id).toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
    refine Fintype.sum_equiv e _ _ fun i' ↦ ?_
    simp [Matrix.mulVec, dotProduct]
  change ‖(A.submatrix e id).toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2
  rw [hsq, mul_pow]
  have hmul := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
  simpa [Matrix.toLpLin_apply, mul_pow] using hmul

/-- Reindexing along `finTwoProdEquivSum` preserves the `ℓ²` operator norm of `fdmKalmanInv`. -/
theorem l2_opNorm_fdmKalmanBlockInv_eq (a : ℝ) (n : ℕ) (rho : ℝ) :
    ‖fdmKalmanBlockInv a n rho‖ = ‖fdmKalmanInv a n rho‖ := by
  refine le_antisymm ?_ ?_
  · rw [fdmKalmanBlockInv_def]
    exact l2_opNorm_submatrix_row_le (fdmKalmanInv a n rho) (finTwoProdEquivSum (Fin n × Fin n))
  · have hback : fdmKalmanInv a n rho =
        (fdmKalmanBlockInv a n rho).submatrix (finTwoProdEquivSum (Fin n × Fin n)).symm id := by
      ext r c; simp [fdmKalmanBlockInv_apply]
    rw [hback]
    exact l2_opNorm_submatrix_row_le (fdmKalmanBlockInv a n rho)
      (finTwoProdEquivSum (Fin n × Fin n)).symm

/-- Variation-of-constants mild solution of the semidiscrete finite-difference damped plate system
$Y(t) = e^{t \mathcal{A}_{FD,N}} [v_0, w_0] + \int_0^t e^{(t - s)\mathcal{A}_{FD,N}}
\mathcal{B}_N u(s)\,ds$. -/
noncomputable def fdmSolution (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (u : ℝ → Fin n × Fin n → ℝ) (t : ℝ) : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ :=
  Matrix.linearVariationOfConstants (fdmGenerator a n rho) (fun s ↦ fdmInput n *ᵥ u s) 0
    (Sum.elim v₀ w₀) t

/-- Definitional unfolding of `fdmSolution`. -/
theorem fdmSolution_def (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (u : ℝ → Fin n × Fin n → ℝ) (t : ℝ) :
    fdmSolution a n rho v₀ w₀ u t =
      Matrix.linearVariationOfConstants (fdmGenerator a n rho) (fun s ↦ fdmInput n *ᵥ u s) 0
        (Sum.elim v₀ w₀) t := rfl

/-- Initial value of `fdmSolution` at $t = 0$. -/
@[simp, grind =]
theorem fdmSolution_zero (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (u : ℝ → Fin n × Fin n → ℝ) :
    fdmSolution a n rho v₀ w₀ u 0 = Sum.elim v₀ w₀ := by
  rw [fdmSolution_def, Matrix.linearVariationOfConstants_self]

/-- First block component of `fdmSolution` at $t = 0$ equals `v₀`. -/
theorem fdmSolution_zero_inl (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (u : ℝ → Fin n × Fin n → ℝ) :
    (fun ij ↦ fdmSolution a n rho v₀ w₀ u 0 (Sum.inl ij)) = v₀ := by
  ext ij; simp

/-- Second block component of `fdmSolution` at $t = 0$ equals `w₀`. -/
theorem fdmSolution_zero_inr (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (u : ℝ → Fin n × Fin n → ℝ) :
    (fun ij ↦ fdmSolution a n rho v₀ w₀ u 0 (Sum.inr ij)) = w₀ := by
  ext ij; simp

/-- Integral-equation form of `fdmSolution` for any interval-integrable forcing `u` on `0..T`. -/
theorem integralEq_fdmSolution (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    {u : ℝ → Fin n × Fin n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntervalIntegrable u volume 0 T) :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      fdmSolution a n rho v₀ w₀ u t =
        Sum.elim v₀ w₀ +
          ∫ s in (0 : ℝ)..t,
            (fdmGenerator a n rho *ᵥ fdmSolution a n rho v₀ w₀ u s + fdmInput n *ᵥ u s) := by
  let L := (fdmInput n).mulVecLin.toContinuousLinearMap
  have hBu : IntervalIntegrable (fun s ↦ fdmInput n *ᵥ u s) volume 0 T :=
    ⟨L.integrable_comp hu.1, L.integrable_comp hu.2⟩
  simpa only [fdmSolution_def] using
    Matrix.integralEq_linearVariationOfConstants (fdmGenerator a n rho) (Sum.elim v₀ w₀) hT hBu

private lemma hasDerivAt_mulVec_fun {α : Type*} [Fintype α]
    {M M' : ℝ → Matrix α α ℝ} {v v' : ℝ → α → ℝ} {s : ℝ}
    (hM : HasDerivAt M (M' s) s) (hv : HasDerivAt v (v' s) s) :
    HasDerivAt (fun t ↦ M t *ᵥ v t) (M' s *ᵥ v s + M s *ᵥ v' s) s := by
  rw [hasDerivAt_pi]
  intro i
  change HasDerivAt (fun t ↦ ∑ l : α, M t i l * v t l)
    (∑ l : α, M' s i l * v s l + ∑ l : α, M s i l * v' s l) s
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun l _ ↦
    ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp hM) i)) l).mul ((hasDerivAt_pi.mp hv) l)

private lemma continuous_mulVec_mat {α : Type*} [Fintype α]
    {M : ℝ → Matrix α α ℝ} {v : ℝ → α → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun s ↦ M s *ᵥ v s) :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
    ((continuous_apply l).comp ((continuous_apply i).comp hM)).mul ((continuous_apply l).comp hv)

private lemma hasDerivAt_linearVariationOfConstants_of_continuous {α : Type*} [Fintype α]
    [DecidableEq α] (A : Matrix α α ℝ) {f : ℝ → α → ℝ} (hf : Continuous f) (Y₀ : α → ℝ)
    (t : ℝ) :
    HasDerivAt (Matrix.linearVariationOfConstants A f 0 Y₀)
      (A *ᵥ Matrix.linearVariationOfConstants A f 0 Y₀ t + f t) t := by
  let g : ℝ → α → ℝ := fun s ↦ NormedSpace.exp ((-s) • A) *ᵥ f s
  have hAcont : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • A)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const A s).continuousAt
  have hg_cont : Continuous g := continuous_mulVec_mat (hAcont.comp continuous_neg) hf
  have hYeq : Matrix.linearVariationOfConstants A f 0 Y₀ =
      fun s ↦ NormedSpace.exp (s • A) *ᵥ (Y₀ + ∫ u in (0 : ℝ)..s, g u) := by
    ext s i
    rw [Matrix.linearVariationOfConstants_def, sub_zero, Matrix.mulVec_add]
    have hcomm : (∫ u in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g u) =
        NormedSpace.exp (s • A) *ᵥ (∫ u in (0 : ℝ)..s, g u) :=
      (NormedSpace.exp (s • A)).mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm
        (hg_cont.intervalIntegrable 0 s)
    have hint_eq : (∫ u in (0 : ℝ)..s, NormedSpace.exp ((s - u) • A) *ᵥ f u) =
        ∫ u in (0 : ℝ)..s, NormedSpace.exp (s • A) *ᵥ g u := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp only [g, Matrix.mulVec_mulVec, sub_eq_add_neg, add_smul]
      rw [Matrix.exp_add_of_commute (s • A) ((-u) • A)
        (((Commute.refl A).smul_left s).smul_right (-u))]
    rw [hint_eq, hcomm]
  rw [hYeq]
  have hM : HasDerivAt (fun s ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hprim : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds t)) hg_cont.continuousAt
  refine (hasDerivAt_mulVec_fun (M' := fun s ↦ A * NormedSpace.exp (s • A))
    (v' := fun s ↦ g s) hM (hprim.const_add Y₀)).congr_deriv ?_
  have hcancel : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • A) ((-t) • A)
      (((Commute.refl A).smul_left t).smul_right (-t)), ← add_smul, add_neg_cancel,
      zero_smul, NormedSpace.exp_zero]
  rw [(Matrix.mulVec_mulVec _ _ _).symm,
    show NormedSpace.exp (t • A) *ᵥ g t = f t by
      simp only [g, Matrix.mulVec_mulVec, hcancel, Matrix.one_mulVec]]

/-- Full vector ODE satisfaction for `fdmSolution` with continuous control `u`. -/
theorem hasDerivAt_fdmSolution (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    {u : ℝ → Fin n × Fin n → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fdmSolution a n rho v₀ w₀ u)
      (fdmGenerator a n rho *ᵥ fdmSolution a n rho v₀ w₀ u t + fdmInput n *ᵥ u t) t := by
  have hBu : Continuous (fun s ↦ fdmInput n *ᵥ u s) :=
    (fdmInput n).mulVecLin.toContinuousLinearMap.continuous.comp hu
  have hfun : fdmSolution a n rho v₀ w₀ u =
      Matrix.linearVariationOfConstants (fdmGenerator a n rho)
        (fun s ↦ fdmInput n *ᵥ u s) 0 (Sum.elim v₀ w₀) := funext (fdmSolution_def a n rho v₀ w₀ u)
  rw [hfun]
  exact hasDerivAt_linearVariationOfConstants_of_continuous (fdmGenerator a n rho) hBu
    (Sum.elim v₀ w₀) t

/-- First component ODE $v_N'(t) = D_N w_N(t)$ for `fdmSolution` with continuous `u`. -/
theorem hasDerivAt_fdmSolution_inl (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    {u : ℝ → Fin n × Fin n → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fun s ij ↦ fdmSolution a n rho v₀ w₀ u s (Sum.inl ij))
      (fdmLaplacian a n *ᵥ (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij))) t := by
  let L : ((Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ij ↦ y (Sum.inl ij)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hd := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fdmSolution a n rho v₀ w₀ hu t)
  refine hd.congr_deriv ?_
  have hsol : fdmSolution a n rho v₀ w₀ u t =
      Sum.elim (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij))
        (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) := by
    ext s; cases s <;> rfl
  change L (fdmGenerator a n rho *ᵥ fdmSolution a n rho v₀ w₀ u t + fdmInput n *ᵥ u t) = _
  rw [hsol, fdmGenerator_mulVec_elim, fdmInput_mulVec]
  ext ij; simp [L]

/-- Second component ODE $w_N'(t) = -D_N(v_N(t) + \rho w_N(t)) + u(t)$ for `fdmSolution`
with continuous `u`. -/
theorem hasDerivAt_fdmSolution_inr (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    {u : ℝ → Fin n × Fin n → ℝ} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (fun s ij ↦ fdmSolution a n rho v₀ w₀ u s (Sum.inr ij))
      (-(fdmLaplacian a n *ᵥ ((fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij)) +
        rho • (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)))) + u t) t := by
  let L : ((Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ij ↦ y (Sum.inr ij)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hd := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fdmSolution a n rho v₀ w₀ hu t)
  refine hd.congr_deriv ?_
  have hsol : fdmSolution a n rho v₀ w₀ u t =
      Sum.elim (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij))
        (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) := by
    ext s; cases s <;> rfl
  change L (fdmGenerator a n rho *ᵥ fdmSolution a n rho v₀ w₀ u t + fdmInput n *ᵥ u t) = _
  rw [hsol, fdmGenerator_mulVec_elim, fdmInput_mulVec]
  ext ij; simp [L]

/-- Pointwise 5-point central-difference stencil ODE for the first component of `fdmSolution`. -/
theorem hasDerivAt_fdmSolution_inl_stencil (a : ℝ) (n : ℕ) (rho : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) {u : ℝ → Fin n × Fin n → ℝ} (hu : Continuous u)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s ↦ fdmSolution a n rho v₀ w₀ u s (Sum.inl (i, j)))
      ((4 * fdmSolution a n rho v₀ w₀ u t (Sum.inr (i, j)) -
        gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) ((i.1 : ℤ) - 1) j.1 -
        gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) ((i.1 : ℤ) + 1) j.1 -
        gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) i.1 ((j.1 : ℤ) - 1) -
        gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) i.1 ((j.1 : ℤ) + 1)) /
        (fdmStep a n) ^ 2) t := by
  have hd := (hasDerivAt_pi.mp (hasDerivAt_fdmSolution_inl a n rho v₀ w₀ hu t)) (i, j)
  rwa [fdmLaplacian_mulVec_apply] at hd

/-- Pointwise 5-point central-difference stencil ODE for the second component of `fdmSolution`. -/
theorem hasDerivAt_fdmSolution_inr_stencil (a : ℝ) (n : ℕ) (rho : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) {u : ℝ → Fin n × Fin n → ℝ} (hu : Continuous u)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s ↦ fdmSolution a n rho v₀ w₀ u s (Sum.inr (i, j)))
      (((-4 * fdmSolution a n rho v₀ w₀ u t (Sum.inl (i, j)) +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij)) ((i.1 : ℤ) - 1) j.1 +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij)) ((i.1 : ℤ) + 1) j.1 +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij)) i.1 ((j.1 : ℤ) - 1) +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inl ij)) i.1 ((j.1 : ℤ) + 1)) /
          (fdmStep a n) ^ 2) +
        rho * ((-4 * fdmSolution a n rho v₀ w₀ u t (Sum.inr (i, j)) +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) ((i.1 : ℤ) - 1) j.1 +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) ((i.1 : ℤ) + 1) j.1 +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) i.1 ((j.1 : ℤ) - 1) +
          gridEval (fun ij ↦ fdmSolution a n rho v₀ w₀ u t (Sum.inr ij)) i.1 ((j.1 : ℤ) + 1)) /
          (fdmStep a n) ^ 2) +
        u t (i, j)) t := by
  have hd := (hasDerivAt_pi.mp (hasDerivAt_fdmSolution_inr a n rho v₀ w₀ hu t)) (i, j)
  refine hd.congr_deriv ?_
  simp only [Pi.add_apply, Pi.neg_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, fdmLaplacian_mulVec_apply]
  ring

end SemidiscreteSystem

/-! ### 2. Verification of `(A1)`–`(A3)` and Uniform Null Controllability -/

section UniformNullControllability

/-- Right inverse identity `fdmKalman * fdmKalmanInv = 1` whenever `a > 0`. -/
theorem fdmKalman_mul_inv {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    fdmKalman a n rho * fdmKalmanInv a n rho = 1 := by
  rw [fdmKalman_def, fdmKalmanInv_def]
  exact dampedPlateKalman_mul_inv (isUnit_fdmLaplacian ha n) rho

/-- Left inverse identity `fdmKalmanInv * fdmKalman = 1` whenever `a > 0`. -/
theorem fdmKalmanInv_mul {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    fdmKalmanInv a n rho * fdmKalman a n rho = 1 := by
  rw [fdmKalmanInv_def, fdmKalman_def]
  exact dampedPlateKalmanInv_mul (isUnit_fdmLaplacian ha n) rho

/-- Invertibility of `fdmKalman a n rho` whenever `a > 0`. -/
theorem isUnit_fdmKalman {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    IsUnit (fdmKalman a n rho) := by
  rw [fdmKalman_def]
  exact isUnit_dampedPlateKalman (isUnit_fdmLaplacian ha n) rho

/-- Verification of `(A1)`: full Kalman rank `2 * n^2` for all `a > 0`, `n : ℕ`, and `rho : ℝ`. -/
theorem fdm_satisfies_A1 {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    (fdmKalman a n rho).rank = 2 * (n * n) := by
  rw [fdmKalman_def, rank_dampedPlateKalman (isUnit_fdmLaplacian ha n) rho, Fintype.card_prod,
    Fintype.card_fin]

/-- Verification of `(A2)`: uniform-in-`n` operator-norm bound
`‖fdmKalmanInv a n rho‖ ≤ √(ρ² + 1 + (a² / 8)²)`. -/
theorem fdm_satisfies_A2 {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    ‖fdmKalmanInv a n rho‖ ≤ Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) := by
  rw [fdmKalmanInv_def]
  refine (l2_opNorm_dampedPlateKalmanInv_le (fdmLaplacian a n) rho).trans (Real.sqrt_le_sqrt ?_)
  have hinv : ‖(fdmLaplacian a n)⁻¹‖ ≤ a ^ 2 / 8 := l2_opNorm_inv_fdmLaplacian_le ha n
  have hsq : ‖(fdmLaplacian a n)⁻¹‖ ^ 2 ≤ (a ^ 2 / 8) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hinv 2
  linarith

/-- Uniform-in-`n` operator-norm bound for the reindexed block inverse `fdmKalmanBlockInv`. -/
theorem l2_opNorm_fdmKalmanBlockInv_le {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) :
    ‖fdmKalmanBlockInv a n rho‖ ≤ Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) := by
  rw [l2_opNorm_fdmKalmanBlockInv_eq]
  exact fdm_satisfies_A2 ha n rho

/-- Dissipativity of `fdmGenerator a n rho` for `a > 0` and `rho ≥ 0`. -/
theorem isDissipative_fdmGenerator {a : ℝ} (ha : 0 < a) (n : ℕ) {rho : ℝ} (hrho : 0 ≤ rho) :
    (fdmGenerator a n rho).IsDissipative := by
  rw [fdmGenerator_def]
  exact isDissipative_dampedPlateGenerator (posDef_fdmLaplacian ha n).posSemidef hrho

/-- Maximality: `λ I - fdmGenerator a n rho` is invertible for all `a > 0`, `rho > 0`, `λ > 0`. -/
theorem isUnit_smul_one_sub_fdmGenerator {a : ℝ} (ha : 0 < a) (n : ℕ) {rho lam : ℝ}
    (hrho : 0 < rho) (hlam : 0 < lam) :
    IsUnit (lam • (1 : Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n))
      ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ) - fdmGenerator a n rho) := by
  rw [fdmGenerator_def]
  exact isUnit_smul_one_sub_dampedPlateGenerator (posDef_fdmLaplacian ha n) hrho hlam

/-- Verification of `(A3)` for $j = 0$: uniform contraction bound
`‖exp (t • fdmGenerator a n rho)‖ ≤ 1` for `a > 0`, `rho ≥ 0`, `t ≥ 0`. -/
theorem fdm_satisfies_A3_zero {a : ℝ} (ha : 0 < a) (n : ℕ) {rho t : ℝ} (hrho : 0 ≤ rho)
    (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • fdmGenerator a n rho)‖ ≤ 1 := by
  rw [fdmGenerator_def]
  exact l2_opNorm_exp_dampedPlateGenerator_le_one (posDef_fdmLaplacian ha n).posSemidef hrho ht

/-- Verification of `(A3)` for $j = 1$: uniform analyticity bound
`‖fdmGenerator a n rho * exp (t • fdmGenerator a n rho)‖ ≤ modalAnalyticConst rho 1 / t`. -/
theorem fdm_satisfies_A3_one {a : ℝ} (ha : 0 < a) (n : ℕ) {rho t : ℝ} (hrho : 0 < rho)
    (ht : 0 < t) :
    ‖fdmGenerator a n rho * NormedSpace.exp (t • fdmGenerator a n rho)‖ ≤
      modalAnalyticConst rho 1 / t := by
  rw [fdmGenerator_def]
  simpa only [pow_one] using
    l2_opNorm_pow_mul_exp_dampedPlateGenerator_le (posDef_fdmLaplacian ha n) hrho ht 1

/-- Uniform-in-`n` exponential decay of the semidiscrete finite-difference semigroup:
`‖exp (t • fdmGenerator a n rho)‖ ≤ modalDecayConst rho * exp (-modalDecayRate rho * (8 / a²) * t)`
for all `a > 0`, `rho > 0`, `t ≥ 0`. -/
theorem l2_opNorm_exp_fdmGenerator_le_exp_decay {a : ℝ} (ha : 0 < a) (n : ℕ) {rho t : ℝ}
    (hrho : 0 < rho) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • fdmGenerator a n rho)‖ ≤
      modalDecayConst rho * Real.exp (-modalDecayRate rho * (8 / a ^ 2) * t) := by
  rw [fdmGenerator_def]
  exact l2_opNorm_exp_dampedPlateGenerator_le_exp_decay (posDef_fdmLaplacian ha n)
    (eight_div_sq_le_eigenvalues_fdmLaplacian ha n) hrho ht

/-- Constructive Triggiani null-steering control for the semidiscrete FDM damped plate system. -/
noncomputable def fdmSteeringControl (a : ℝ) (n : ℕ) (rho : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (T t : ℝ) : Fin n × Fin n → ℝ :=
  triggianiControl 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho)
    (Sum.elim v₀ w₀) T t

/-- Definitional unfolding of `fdmSteeringControl`. -/
theorem fdmSteeringControl_def (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (T t : ℝ) :
    fdmSteeringControl a n rho v₀ w₀ T t =
      triggianiControl 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho)
        (Sum.elim v₀ w₀) T t := rfl

private lemma fdmKalmanBlockInv_mulVec_elim (a : ℝ) (n : ℕ) (rho : ℝ)
    (v₁ v₂ : Fin n × Fin n → ℝ) (ij : Fin n × Fin n) :
    (fdmKalmanBlockInv a n rho *ᵥ Sum.elim v₁ v₂) (0, ij) = (rho • v₁ + v₂) ij ∧
    (fdmKalmanBlockInv a n rho *ᵥ Sum.elim v₁ v₂) (1, ij) = ((fdmLaplacian a n)⁻¹ *ᵥ v₁) ij := by
  have hmul : fdmKalmanInv a n rho *ᵥ Sum.elim v₁ v₂ =
      Sum.elim (rho • v₁ + v₂) ((fdmLaplacian a n)⁻¹ *ᵥ v₁) := by
    rw [fdmKalmanInv_def, dampedPlateKalmanInv_def, Matrix.fromBlocks_mulVec]
    ext s; cases s <;> simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  constructor
  · have h0 : (fdmKalmanBlockInv a n rho *ᵥ Sum.elim v₁ v₂) (0, ij) =
        (fdmKalmanInv a n rho *ᵥ Sum.elim v₁ v₂) (Sum.inl ij) := by
      simp only [Matrix.mulVec, dotProduct, fdmKalmanBlockInv_apply, finTwoProdEquivSum_zero]
    rw [h0, hmul, Sum.elim_inl]
  · have h1 : (fdmKalmanBlockInv a n rho *ᵥ Sum.elim v₁ v₂) (1, ij) =
        (fdmKalmanInv a n rho *ᵥ Sum.elim v₁ v₂) (Sum.inr ij) := by
      simp only [Matrix.mulVec, dotProduct, fdmKalmanBlockInv_apply, finTwoProdEquivSum_one]
    rw [h1, hmul, Sum.elim_inr]

private lemma fdm_mu0_eq (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (T s : ℝ) :
    triggianiMuComp 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho) (Sum.elim v₀ w₀) T 0 s =
      -(triggianiWeight 1 T s) •
        (rho • (fun ij ↦ (NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀)
            (Sum.inl ij)) +
          (fun ij ↦ (NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀)
            (Sum.inr ij))) := by
  ext ij
  rw [triggianiMuComp_def, triggianiMu_def]
  let sol := NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀
  have hsol : sol = Sum.elim (fun ij ↦ sol (Sum.inl ij)) (fun ij ↦ sol (Sum.inr ij)) := by
    ext k; cases k <;> rfl
  change -(triggianiWeight 1 T s) * (fdmKalmanBlockInv a n rho *ᵥ sol) ((0 : Fin 2), ij) = _
  rw [hsol, (fdmKalmanBlockInv_mulVec_elim a n rho _ _ ij).1]
  rfl

private lemma fdm_mu1_eq (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (T s : ℝ) :
    triggianiMuComp 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho) (Sum.elim v₀ w₀) T 1 s =
      -(triggianiWeight 1 T s) •
        ((fdmLaplacian a n)⁻¹ *ᵥ
          (fun ij ↦ (NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀)
            (Sum.inl ij))) := by
  ext ij
  rw [triggianiMuComp_def, triggianiMu_def]
  let sol := NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀
  have hsol : sol = Sum.elim (fun ij ↦ sol (Sum.inl ij)) (fun ij ↦ sol (Sum.inr ij)) := by
    ext k; cases k <;> rfl
  change -(triggianiWeight 1 T s) * (fdmKalmanBlockInv a n rho *ᵥ sol) ((1 : Fin 2), ij) = _
  rw [hsol, (fdmKalmanBlockInv_mulVec_elim a n rho _ _ ij).2]
  rfl

private lemma hasDerivAt_fdm_mu1 (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (T t : ℝ) :
    let sol_h := NormedSpace.exp (t • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀
    let v_h : Fin n × Fin n → ℝ := fun ij ↦ sol_h (Sum.inl ij)
    let w_h : Fin n × Fin n → ℝ := fun ij ↦ sol_h (Sum.inr ij)
    HasDerivAt
      (triggianiMuComp 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho) (Sum.elim v₀ w₀) T 1)
      (-((fdmLaplacian a n)⁻¹ *ᵥ
        (triggianiWeight 1 T t • (fdmLaplacian a n *ᵥ w_h) +
          deriv (triggianiWeight 1 T) t • v_h))) t := by
  intro sol_h v_h w_h
  have hfun : triggianiMuComp 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho)
      (Sum.elim v₀ w₀) T 1 = fun s ↦ -(triggianiWeight 1 T s) •
        ((fdmLaplacian a n)⁻¹ *ᵥ
          (fun ij ↦ (NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀)
            (Sum.inl ij))) :=
    funext (fdm_mu1_eq a n rho v₀ w₀ T)
  rw [hfun]
  have hdf : HasDerivAt (fun s ↦ -(triggianiWeight 1 T s)) (-deriv (triggianiWeight 1 T) t) t :=
    ((contDiff_triggianiWeight 1 T).differentiable (by simp)).differentiableAt.hasDerivAt.neg
  let L_inl : ((Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ) →L[ℝ] (Fin n × Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ij ↦ y (Sum.inl ij)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hsol : HasDerivAt
      (fun s ↦ NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀)
      (fdmGenerator a n rho *ᵥ sol_h) t := by
    simpa only [sol_h, Matrix.mulVec_mulVec] using
      Matrix.hasDerivAt_exp_smul_mulVec (fdmGenerator a n rho) (Sum.elim v₀ w₀) t
  have hv_h : HasDerivAt
      (fun s ij ↦ (NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀) (Sum.inl ij))
      (fdmLaplacian a n *ᵥ w_h) t := by
    refine (L_inl.hasFDerivAt.comp_hasDerivAt t hsol).congr_deriv ?_
    have hsol_elim : sol_h = Sum.elim v_h w_h := by ext s; cases s <;> rfl
    change L_inl (fdmGenerator a n rho *ᵥ sol_h) = fdmLaplacian a n *ᵥ w_h
    rw [hsol_elim, fdmGenerator_mulVec_elim]
    ext ij; simp [L_inl]
  have hDinv : HasDerivAt
      (fun s ↦ (fdmLaplacian a n)⁻¹ *ᵥ
        (fun ij ↦ (NormedSpace.exp (s • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀) (Sum.inl ij)))
      ((fdmLaplacian a n)⁻¹ *ᵥ (fdmLaplacian a n *ᵥ w_h)) t :=
    (fdmLaplacian a n)⁻¹.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hv_h
  refine (hdf.smul hDinv).congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  dsimp only [v_h, sol_h]
  simp only [neg_smul, neg_add_rev, add_comm]

/-- PDE elliptic relation for the derivative $\mu_1'(t)$ of the second steering component:
$D_N \mu_1'(t) = -\bigl(f_T(t)\, D_N w_h(t) + f_T'(t)\, v_h(t)\bigr)$ when `a > 0`. -/
theorem fdmLaplacian_mulVec_deriv_mu1 {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) (T t : ℝ) :
    let sol_h := NormedSpace.exp (t • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀
    let v_h : Fin n × Fin n → ℝ := fun ij ↦ sol_h (Sum.inl ij)
    let w_h : Fin n × Fin n → ℝ := fun ij ↦ sol_h (Sum.inr ij)
    fdmLaplacian a n *ᵥ
        deriv (triggianiMuComp 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho)
          (Sum.elim v₀ w₀) T 1) t =
      -(triggianiWeight 1 T t • (fdmLaplacian a n *ᵥ w_h) +
        deriv (triggianiWeight 1 T) t • v_h) := by
  intro sol_h v_h w_h
  rw [(hasDerivAt_fdm_mu1 a n rho v₀ w₀ T t).deriv, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_fdmLaplacian ha n)),
    Matrix.one_mulVec]

/-- Explicit representation of `fdmSteeringControl` via the homogeneous flow $[v_h, w_h]$:
$u^*(t) = -f_T(t)(\rho v_h(t) + w_h(t)) - D_N^{-1}\bigl(f_T(t) D_N w_h(t) + f_T'(t) v_h(t)\bigr)$.
-/
theorem fdmSteeringControl_eq (a : ℝ) (n : ℕ) (rho : ℝ) (v₀ w₀ : Fin n × Fin n → ℝ)
    (T t : ℝ) :
    let sol_h := NormedSpace.exp (t • fdmGenerator a n rho) *ᵥ Sum.elim v₀ w₀
    let v_h : Fin n × Fin n → ℝ := fun ij ↦ sol_h (Sum.inl ij)
    let w_h : Fin n × Fin n → ℝ := fun ij ↦ sol_h (Sum.inr ij)
    fdmSteeringControl a n rho v₀ w₀ T t =
      -(triggianiWeight 1 T t) • (rho • v_h + w_h) -
        (fdmLaplacian a n)⁻¹ *ᵥ
          (triggianiWeight 1 T t • (fdmLaplacian a n *ᵥ w_h) +
            deriv (triggianiWeight 1 T) t • v_h) := by
  intro sol_h v_h w_h
  rw [fdmSteeringControl_def, triggianiControl_k1_eq, fdm_mu0_eq,
    (hasDerivAt_fdm_mu1 a n rho v₀ w₀ T t).deriv, sub_eq_add_neg]

/-- Exact null controllability of `fdmSolution` driven by `fdmSteeringControl` at any $T > 0$
when $a > 0$. -/
theorem fdmSolution_fdmSteeringControl_eq_zero {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ)
    (v₀ w₀ : Fin n × Fin n → ℝ) {T : ℝ} (hT : 0 < T) :
    fdmSolution a n rho v₀ w₀ (fdmSteeringControl a n rho v₀ w₀ T) T = 0 := by
  rw [fdmSolution_def]
  have hfn :
      (fun s ↦ fdmInput n *ᵥ fdmSteeringControl a n rho v₀ w₀ T s) =
        fun s ↦ fdmInput n *ᵥ
          triggianiControl 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho)
            (Sum.elim v₀ w₀) T s := rfl
  rw [hfn]
  exact linearVariationOfConstants_triggianiControl_eq_zero (Sum.elim v₀ w₀)
    (kalmanBlockMatrix_fdm_mul_inv ha n rho) hT

/-- Bounded-horizon uniform-in-`n` null-controllability estimate for the semidiscrete FDM plate
system: for every $a > 0$, $\rho > 0$, and $T_0 > 0$, there exists $C > 0$ independent of $n$ and
$T \in (0, T_0]$ such that for all $n \in \mathbb{N}$, $T \in (0, T_0]$, and initial data
$[v_0, w_0]$, `fdmSteeringControl` steers `fdmSolution` to $0$ at time $T$ with
$\|u_N^*\|_{L^2(0, T)} \le C\, T^{-3/2} \|[v_0, w_0]\|_2$. -/
theorem fdm_null_controllability_uniform_bound {a rho T₀ : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (hT₀ : 0 < T₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) {T : ℝ}, T ∈ Set.Ioc (0 : ℝ) T₀ →
        ∀ (v₀ w₀ : Fin n × Fin n → ℝ),
          fdmSolution a n rho v₀ w₀ (fdmSteeringControl a n rho v₀ w₀ T) T = 0 ∧
          Real.sqrt (∫ t in (0 : ℝ)..T,
              ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) ≤
            C * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
  obtain ⟨M, hM, hbound⟩ := exists_triggianiControl_l2_bound_multiscale 1
  let C₁ : ℝ := Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2)
  let E₁ : ℝ := max 1 (modalAnalyticConst rho 1)
  have hC1_pos : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hE1_pos : 0 < E₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M * C₁ * E₁ * (T₀ + 1), by positivity, fun n T hT v₀ w₀ ↦ ?_⟩
  refine ⟨fdmSolution_fdmSteeringControl_eq_zero ha n rho v₀ w₀ hT.1, ?_⟩
  have hExp : ∀ j : Fin 2, ∀ t > 0,
      ‖(fdmGenerator a n rho) ^ j.1 * NormedSpace.exp (t • fdmGenerator a n rho)‖ ≤
        E₁ / t ^ j.1 := by
    intro j t ht
    fin_cases j
    · simp only [pow_zero, one_mul, div_one]
      exact (fdm_satisfies_A3_zero ha n hrho.le ht.le).trans (le_max_left _ _)
    · simp only [pow_one]
      exact (fdm_satisfies_A3_one ha n hrho ht).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) ht.le)
  have hms := hbound (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho) C₁ E₁
    hC1_pos.le hE1_pos.le (l2_opNorm_fdmKalmanBlockInv_le ha n rho) hExp hT.1
    (Sum.elim v₀ w₀)
  have hsum :
      (∑ j : Fin 2, T ^ (-(j.1 + 1 / 2 : ℝ))) ≤ (T₀ + 1) * T ^ (-(3 / 2 : ℝ)) := by
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add]
    have hpow0 : T ^ (-(1 / 2 : ℝ)) = T * T ^ (-(3 / 2 : ℝ)) := by
      calc T ^ (-(1 / 2 : ℝ)) = T ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := by congr 1; norm_num
        _ = T ^ (1 : ℝ) * T ^ (-(3 / 2 : ℝ)) := Real.rpow_add hT.1 _ _
        _ = T * T ^ (-(3 / 2 : ℝ)) := by rw [Real.rpow_one]
    have hpow1 : T ^ (-((1 : ℝ) + 1 / 2)) = T ^ (-(3 / 2 : ℝ)) := by congr 1; norm_num
    rw [hpow0, hpow1, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right hT.2 (Real.rpow_nonneg hT.1.le _)) le_rfl
  have hfin :
      M * C₁ * E₁ * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ *
          (∑ j : Fin 2, T ^ (-(j.1 + 1 / 2 : ℝ))) ≤
        (M * C₁ * E₁ * (T₀ + 1)) * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
    calc M * C₁ * E₁ * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ *
          (∑ j : Fin 2, T ^ (-(j.1 + 1 / 2 : ℝ)))
        ≤ M * C₁ * E₁ * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ *
            ((T₀ + 1) * T ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (M * C₁ * E₁ * (T₀ + 1)) * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
          ring
  exact hms.trans hfin

private lemma mul_exp_neg_le_div_mul_exp {α t : ℝ} (hα : 0 < α) :
    t * Real.exp (-α * t) ≤ (2 / α) * Real.exp (-(α / 2) * t) := by
  have h1 : (α / 2) * t + 1 ≤ Real.exp ((α / 2) * t) := by
    simpa [add_comm] using Real.add_one_le_exp ((α / 2) * t)
  have h3 := mul_le_mul_of_nonneg_right (by linarith : (α / 2) * t ≤ Real.exp ((α / 2) * t))
    (Real.exp_pos (-α * t)).le
  have hexp : Real.exp ((α / 2) * t) * Real.exp (-α * t) = Real.exp (-(α / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / α)
  have hcancel : (2 / α) * ((α / 2) * t * Real.exp (-α * t)) = t * Real.exp (-α * t) := by
    field_simp [hα.ne']
  rwa [hcancel] at h4

private lemma norm_blockSlice_mulVec_le {a : ℝ} (ha : 0 < a) (n : ℕ) (rho : ℝ) (j : Fin 2)
    (M : Matrix ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℝ)
    (Y₀ : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ) :
    ‖WithLp.toLp 2 (fun c : Fin n × Fin n ↦
        (fdmKalmanBlockInv a n rho *ᵥ (M *ᵥ Y₀)) (j, c))‖ ≤
      Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) * ‖M‖ * ‖WithLp.toLp 2 Y₀‖ := by
  let Kinv := fdmKalmanBlockInv a n rho
  let v := M *ᵥ Y₀
  have hproj : ‖WithLp.toLp 2 (fun c : Fin n × Fin n ↦ (Kinv *ᵥ v) (j, c))‖ ≤
      ‖WithLp.toLp 2 (Kinv *ᵥ v)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type (f := fun jc : Fin 2 × (Fin n × Fin n) ↦ ((Kinv *ᵥ v) jc) ^ 2)]
    exact Finset.single_le_sum
      (f := fun j' : Fin 2 ↦ ∑ c : Fin n × Fin n, ((Kinv *ᵥ v) (j', c)) ^ 2)
      (fun j' _ ↦ Finset.sum_nonneg fun c _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hK : ‖WithLp.toLp 2 (Kinv *ᵥ v)‖ ≤
      Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) * ‖WithLp.toLp 2 v‖ :=
    (Kinv.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_fdmKalmanBlockInv_le ha n rho) (norm_nonneg _))
  have hv : ‖WithLp.toLp 2 v‖ ≤ ‖M‖ * ‖WithLp.toLp 2 Y₀‖ := M.l2_opNorm_mulVec (WithLp.toLp 2 Y₀)
  calc ‖WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ v) (j, c))‖
      ≤ ‖WithLp.toLp 2 (Kinv *ᵥ v)‖ := hproj
    _ ≤ Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) * ‖WithLp.toLp 2 v‖ := hK
    _ ≤ Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) * (‖M‖ * ‖WithLp.toLp 2 Y₀‖) :=
        mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
    _ = Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2) * ‖M‖ * ‖WithLp.toLp 2 Y₀‖ := by ring

private lemma fdmSteeringControl_large_T_pointwise {a rho : ℝ} (ha : 0 < a) (hrho : 0 < rho) :
    let α := modalDecayRate rho * (8 / a ^ 2)
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) {T t : ℝ}, 1 ≤ T → t ∈ Set.Ioc (0 : ℝ) T → ∀ (v₀ w₀ : Fin n × Fin n → ℝ),
        ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ≤
          (K * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by
  let α := modalDecayRate rho * (8 / a ^ 2)
  have hα : 0 < α := mul_pos (modalDecayRate_pos hrho) (by positivity)
  let C₁ : ℝ := Real.sqrt (rho ^ 2 + 1 + (a ^ 2 / 8) ^ 2)
  let D_c : ℝ := modalDecayConst rho
  let E₁ : ℝ := modalAnalyticConst rho 1
  have hC1 : 0 < C₁ := Real.sqrt_pos.mpr (by positivity)
  have hDc : 0 < D_c := modalDecayConst_pos hrho
  have hE1 : 0 < E₁ := modalAnalyticConst_pos hrho 1
  let B₁ : ℝ := max (Real.exp (α / 2)) (D_c * Real.exp α * (2 / α))
  let K : ℝ := 6 * C₁ * (D_c * (2 / α) + D_c + E₁ * B₁)
  refine ⟨K, by positivity, fun n T t hT ht v₀ w₀ ↦ ?_⟩
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hw0 : |triggianiWeight 1 T t| ≤ 6 * t / T ^ 2 := by
    rw [triggianiWeight_one_eq hTpos t, abs_div, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_pos ht.1,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_pos (pow_pos hTpos 3)]
    have hmul : 6 * t * (T - t) ≤ 6 * t * T :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_nonneg (by norm_num) ht.1.le)
    calc 6 * t * (T - t) / T ^ 3 ≤ 6 * t * T / T ^ 3 :=
          div_le_div_of_nonneg_right hmul (pow_pos hTpos 3).le
      _ = 6 * t / T ^ 2 := by field_simp [hTpos.ne']
  have hwd : |deriv (triggianiWeight 1 T) t| ≤ 6 / T ^ 2 := by
    rw [deriv_triggianiWeight_one_eq hTpos t, abs_div, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_pos (pow_pos hTpos 3)]
    have habs : |T - 2 * t| ≤ T := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    calc 6 * |T - 2 * t| / T ^ 3 ≤ 6 * T / T ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num))
            (pow_pos hTpos 3).le
      _ = 6 / T ^ 2 := by field_simp [hTpos.ne']
  let Y₀ := Sum.elim v₀ w₀
  let A := fdmGenerator a n rho
  let Kinv := fdmKalmanBlockInv a n rho
  have hExp0 : ‖NormedSpace.exp (t • A)‖ ≤ D_c * Real.exp (-α * t) := by
    dsimp only [A, D_c, α]
    rw [← neg_mul (modalDecayRate rho)]
    exact l2_opNorm_exp_fdmGenerator_le_exp_decay ha n hrho ht.1.le
  have h6T2 : 0 ≤ 6 * t / T ^ 2 := div_nonneg (mul_nonneg (by norm_num) ht.1.le) (sq_nonneg T)
  have hterm00 :
      ‖triggianiWeight 1 T t •
          WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (0, c))‖ ≤
        (6 * C₁ * D_c * (2 / α) * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hv := (norm_blockSlice_mulVec_le ha n rho 0 (NormedSpace.exp (t • A)) Y₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp0 hC1.le) (norm_nonneg _))
    calc |triggianiWeight 1 T t| *
          ‖WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (0, c))‖
        ≤ (6 * t / T ^ 2) * (C₁ * (D_c * Real.exp (-α * t)) * ‖WithLp.toLp 2 Y₀‖) :=
          mul_le_mul hw0 hv (norm_nonneg _) h6T2
      _ = (6 * C₁ * D_c * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * (t * Real.exp (-α * t)) := by ring
      _ ≤ (6 * C₁ * D_c * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * ((2 / α) * Real.exp (-(α / 2) * t)) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_le_div_mul_exp hα) (by positivity)
      _ = (6 * C₁ * D_c * (2 / α) * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by
          ring
  have hterm10 :
      ‖deriv (triggianiWeight 1 T) t •
          WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (1, c))‖ ≤
        (6 * C₁ * D_c * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hexp_le : Real.exp (-α * t) ≤ Real.exp (-(α / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1.le, hα])
    have hv := (norm_blockSlice_mulVec_le ha n rho 1 (NormedSpace.exp (t • A)) Y₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hExp0.trans (mul_le_mul_of_nonneg_left hexp_le hDc.le)) hC1.le) (norm_nonneg _))
    calc |deriv (triggianiWeight 1 T) t| *
          ‖WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (1, c))‖
        ≤ (6 / T ^ 2) * (C₁ * (D_c * Real.exp (-(α / 2) * t)) * ‖WithLp.toLp 2 Y₀‖) :=
          mul_le_mul hwd hv (norm_nonneg _) (by positivity)
      _ = (6 * C₁ * D_c * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by ring
  have hsub_le : t * ‖A * NormedSpace.exp (t • A)‖ ≤ (E₁ * B₁) * Real.exp (-(α / 2) * t) := by
    by_cases ht1 : t ≤ 1
    · have hA1 : ‖A * NormedSpace.exp (t • A)‖ ≤ E₁ / t := fdm_satisfies_A3_one ha n hrho ht.1
      have hcancel : t * ‖A * NormedSpace.exp (t • A)‖ ≤ E₁ :=
        (mul_le_mul_of_nonneg_left hA1 ht.1.le).trans_eq (mul_div_cancel₀ E₁ ht.1.ne')
      have hexp_one : 1 ≤ Real.exp (α / 2) * Real.exp (-(α / 2) * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [ht1, hα])
      calc t * ‖A * NormedSpace.exp (t • A)‖ ≤ E₁ * 1 := by linarith
        _ ≤ E₁ * (Real.exp (α / 2) * Real.exp (-(α / 2) * t)) :=
            mul_le_mul_of_nonneg_left hexp_one hE1.le
        _ ≤ (E₁ * B₁) * Real.exp (-(α / 2) * t) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left (Real.exp (α / 2)) _) hE1.le)
              (Real.exp_pos _).le
    · push Not at ht1
      have hsplit : A * NormedSpace.exp (t • A) =
          (A * NormedSpace.exp ((1 : ℝ) • A)) * NormedSpace.exp ((t - 1) • A) := by
        rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute ((1 : ℝ) • A) ((t - 1) • A)
          (((Commute.refl A).smul_left 1).smul_right (t - 1)), ← add_smul, add_sub_cancel]
      have hnormA : ‖A * NormedSpace.exp (t • A)‖ ≤
          E₁ * (D_c * (Real.exp α * Real.exp (-α * t))) := by
        rw [hsplit]
        have h1 : ‖A * NormedSpace.exp ((1 : ℝ) • A)‖ ≤ E₁ := by
          simpa only [div_one] using fdm_satisfies_A3_one ha n hrho zero_lt_one
        have h2 : ‖NormedSpace.exp ((t - 1) • A)‖ ≤ D_c * Real.exp (-α * (t - 1)) := by
          dsimp only [A, D_c, α]
          rw [← neg_mul (modalDecayRate rho)]
          exact l2_opNorm_exp_fdmGenerator_le_exp_decay ha n hrho (sub_nonneg.mpr ht1.le)
        have hexp_eq : Real.exp (-α * (t - 1)) = Real.exp α * Real.exp (-α * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq] at h2
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hE1.le)
      calc t * ‖A * NormedSpace.exp (t • A)‖
          ≤ t * (E₁ * (D_c * (Real.exp α * Real.exp (-α * t)))) :=
            mul_le_mul_of_nonneg_left hnormA ht.1.le
        _ = E₁ * D_c * Real.exp α * (t * Real.exp (-α * t)) := by ring
        _ ≤ E₁ * D_c * Real.exp α * ((2 / α) * Real.exp (-(α / 2) * t)) :=
            mul_le_mul_of_nonneg_left (mul_exp_neg_le_div_mul_exp hα) (by positivity)
        _ = (E₁ * (D_c * Real.exp α * (2 / α))) * Real.exp (-(α / 2) * t) := by ring
        _ ≤ (E₁ * B₁) * Real.exp (-(α / 2) * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hE1.le)
              (Real.exp_pos _).le
  have hterm11 :
      ‖triggianiWeight 1 T t •
          WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ Y₀)) (1, c))‖ ≤
        (6 * C₁ * (E₁ * B₁) * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hv := norm_blockSlice_mulVec_le ha n rho 1 (A * NormedSpace.exp (t • A)) Y₀
    calc |triggianiWeight 1 T t| *
          ‖WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ Y₀)) (1, c))‖
        ≤ (6 * t / T ^ 2) * (C₁ * ‖A * NormedSpace.exp (t • A)‖ * ‖WithLp.toLp 2 Y₀‖) :=
          mul_le_mul hw0 hv (norm_nonneg _) h6T2
      _ = (6 * C₁ * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * (t * ‖A * NormedSpace.exp (t • A)‖) := by ring
      _ ≤ (6 * C₁ * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * ((E₁ * B₁) * Real.exp (-(α / 2) * t)) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = (6 * C₁ * (E₁ * B₁) * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by ring
  have hctrl : WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t) =
      -(triggianiWeight 1 T t •
          WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (0, c)) +
        (deriv (triggianiWeight 1 T) t •
          WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ (NormedSpace.exp (t • A) *ᵥ Y₀)) (1, c)) +
        triggianiWeight 1 T t •
          WithLp.toLp 2 (fun c ↦ (Kinv *ᵥ ((A * NormedSpace.exp (t • A)) *ᵥ Y₀)) (1, c)))) := by
    rw [fdmSteeringControl_def, triggianiControl_leibniz, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Nat.zero_add, Nat.choose_self, Nat.cast_one,
      Nat.sub_self, one_smul, pow_zero, Matrix.one_mul, Fin.val_one, Nat.reduceAdd,
      Finset.sum_range_succ, Nat.choose_zero_right, Nat.sub_zero, pow_one,
      iteratedDeriv_zero, iteratedDeriv_one]
    ext c; simp [Y₀, A, Kinv, add_assoc]
  rw [hctrl, norm_neg]
  refine ((norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)).trans ?_
  calc _ ≤ (6 * C₁ * D_c * (2 / α) * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) +
        ((6 * C₁ * D_c * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) +
        (6 * C₁ * (E₁ * B₁) * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t)) :=
        add_le_add hterm00 (add_le_add hterm10 hterm11)
    _ = (K * ‖WithLp.toLp 2 Y₀‖ / T ^ 2) * Real.exp (-(α / 2) * t) := by
        dsimp only [K]; ring

/-- Global all-horizon uniform-in-`n` null-controllability estimate for the semidiscrete FDM
plate system: for all $a > 0$ and $\rho > 0$, there exists a single constant $C > 0$ independent of
both $n$ and $T > 0$ such that for all $n \in \mathbb{N}$, all $T > 0$, and all $[v_0, w_0]$,
`fdmSteeringControl` steers `fdmSolution` to $0$ at time $T$ and satisfies the $T^{-3/2}$ bound. -/
theorem fdm_null_controllability_uniform_bound_all_pos {a rho : ℝ} (ha : 0 < a) (hrho : 0 < rho) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) {T : ℝ}, 0 < T →
        ∀ (v₀ w₀ : Fin n × Fin n → ℝ),
          fdmSolution a n rho v₀ w₀ (fdmSteeringControl a n rho v₀ w₀ T) T = 0 ∧
          Real.sqrt (∫ t in (0 : ℝ)..T,
              ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) ≤
            C * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
  obtain ⟨C_small, hC_small, hsmall⟩ :=
    fdm_null_controllability_uniform_bound (a := a) (rho := rho) (T₀ := 1) ha hrho zero_lt_one
  let α := modalDecayRate rho * (8 / a ^ 2)
  have hα : 0 < α := mul_pos (modalDecayRate_pos hrho) (by positivity)
  obtain ⟨K, hK, hlarge_pt⟩ := fdmSteeringControl_large_T_pointwise ha hrho
  let C_large : ℝ := K / Real.sqrt α
  have hC_large : 0 < C_large := div_pos hK (Real.sqrt_pos.mpr hα)
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_small (le_max_left _ _), fun n T hT v₀ w₀ ↦ ?_⟩
  by_cases hT1 : T ≤ 1
  · obtain ⟨hsteer, hbd⟩ := hsmall n ⟨hT, hT1⟩ v₀ w₀
    refine ⟨hsteer, hbd.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT.le _)) (norm_nonneg _)
  · push Not at hT1
    refine ⟨fdmSolution_fdmSteeringControl_eq_zero ha n rho v₀ w₀ hT, ?_⟩
    let R : ℝ := K * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ / T ^ 2
    have hR0 : 0 ≤ R := by positivity
    have hcont : Continuous
        (fun t ↦ ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) := by
      have h1 : Continuous (fun t ↦ WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)) :=
        (EuclideanSpace.equiv (Fin n × Fin n) ℝ).symm.continuous.comp
          (contDiff_triggianiControl 1 (fdmGenerator a n rho) (fdmKalmanBlockInv a n rho)
            (Sum.elim v₀ w₀) T).continuous
      fun_prop
    have hint_le :
        (∫ t in (0 : ℝ)..T,
            ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) ≤
          ∫ t in (0 : ℝ)..T, R ^ 2 * Real.exp (-α * t) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine setIntegral_mono_on hcont.integrableOn_Ioc
        ((Continuous.intervalIntegrable (by fun_prop) 0 T).1) measurableSet_Ioc fun t ht ↦ ?_
      have hpt := hlarge_pt n hT1.le ht v₀ w₀
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      have hexp_sq : Real.exp (-(α / 2) * t) ^ 2 = Real.exp (-α * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rwa [mul_pow, hexp_sq] at hsq
    have hint_exp : (∫ t in (0 : ℝ)..T, Real.exp (-α * t)) ≤ 1 / α := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun s ↦ -Real.exp (-α * s) / α) (Real.exp (-α * t)) t := fun t _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
          simpa using (hasDerivAt_id t).const_mul (-α)
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
          (Real.hasDerivAt_exp (-α * t)).comp t hlin
        refine (h1.neg.div_const α).congr_deriv ?_
        field_simp [hα.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 T)]
      simp only [mul_zero, Real.exp_zero, sub_neg_eq_add, neg_div]
      have hle0 : -(Real.exp (-α * T) / α) ≤ 0 :=
        neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le hα.le)
      linarith
    have hcomb :
        (∫ t in (0 : ℝ)..T,
            ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) ≤
          R ^ 2 * (1 / α) := by
      refine hint_le.trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hint_exp (sq_nonneg _)
    have hsqrt :
        Real.sqrt (∫ t in (0 : ℝ)..T,
            ‖WithLp.toLp 2 (fdmSteeringControl a n rho v₀ w₀ T t)‖ ^ 2) ≤
          R / Real.sqrt α := by
      refine (Real.sqrt_le_sqrt hcomb).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR0, one_div, Real.sqrt_inv, ← div_eq_mul_inv]
    have hTpow : 1 / T ^ 2 ≤ T ^ (-(3 / 2 : ℝ)) := by
      rw [show (1 : ℝ) / T ^ 2 = T ^ (-2 : ℝ) by
        rw [one_div, Real.rpow_neg hT.le, ← Real.rpow_natCast]; norm_num]
      exact Real.rpow_le_rpow_of_exponent_le hT1.le (by norm_num)
    have hstep :
        R / Real.sqrt α ≤ C_large * T ^ (-(3 / 2 : ℝ)) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
      have heq : R / Real.sqrt α = C_large * (1 / T ^ 2) * ‖WithLp.toLp 2 (Sum.elim v₀ w₀)‖ := by
        dsimp only [R, C_large]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTpow hC_large.le) (norm_nonneg _)
    refine hsqrt.trans (hstep.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT.le _)) (norm_nonneg _)

end UniformNullControllability

end Papers.arxiv_2209_08486
