module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Malovichko, A. Orazbayev, N. Khokhlov,
   "Iterative PDE-constrained optimization for seismic full-waveform inversion",
   arXiv:2204.06489 (v1), https://arxiv.org/abs/2204.06489. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2204_06489.ForwardProblem
public import Papers.arxiv_2204_06489.GaussNewtonKKT
public import Papers.arxiv_2204_06489.PreconditionedKKT

/-!
# End-to-End Discrete Helmholtz Iteration, Multi-Frequency Continuation, and Residual Analysis

This module connects the discrete frequency-domain acoustic Helmholtz forward linearization from
`ForwardProblem` with the reduced-space and full-space Gauss–Newton KKT systems from
`GaussNewtonKKT` and the block-LU preconditioned Krylov analysis from `PreconditionedKKT` to
formalize the iterative inversion workflow and residual comparisons in Section 6 of
M. Malovichko, A. Orazbayev, and N. Khokhlov, *Iterative PDE-constrained optimization for seismic
full-waveform inversion* (`arXiv:2204.06489v1`), in Lean with standard axioms:

1. **End-to-end discrete Helmholtz Gauss–Newton / KKT step and multi-frequency continuation**:
   * Multi-source discrete Helmholtz system matrix `helmholtzMultiSourceOp` and wavefield-coupling
     matrix `helmholtzStateCoupling` evaluated along the nonlinear forward state `u_n = S(s_n)`.
   * Full-space Helmholtz KKT matrix `helmholtzKktSystem`, right-hand side `helmholtzKktRhs`,
     and single-step linear solves `helmholtzKktStepUpdate` and `helmholtzReducedStepUpdate`.
   * Equivalence theorem `helmholtzKktStep_control_eq_reduced`: whenever every source Helmholtz
     block is invertible and `0 < ε`, the control update component `δs` of the KKT step
     coincides with the reduced-space Gauss–Newton step, solves the reduced normal system, and
     is the strict global minimizer of `reducedObjective`.
   * Recursive multi-frequency continuation trajectories `multiFrequencyContinuation` and
     `reducedMultiFrequencyContinuation` along a schedule `List (ℝ × ℝ)` of `(ω_m, ε_m)` pairs
     from low to high frequency, proving `multiFrequencyContinuation_kkt_eq_reduced` and
     stagewise prefix agreement `multiFrequencyContinuation_take_kkt_eq_reduced`.
2. **Iterative solver residual metrics, `E_cg` vs `E_gmres`, and `RSGN-CG` / `FSGN-GMRes`
   equivalence**:
   * Normal-equation residual norm `cgNormalResidualNorm`, relative normal-equation residual norm
     `relativeCgNormalResidualNorm` (`‖H δs_n - g‖₂ / ‖g‖₂`), full-space KKT residual norm
     `gmresKktResidualNorm`, and relative data residual misfit `relativeResidualNorm`.
   * Exact block-elimination identity `reducedNormalResidual_eq_kktResidual_blocks` expressing
     `H δs - g` in terms of the three block residuals `(r₁, r₂, r₃)` of `M ξ - b`.
   * Vanishing implication `cgNormalResidualNorm_eq_zero_of_gmresKktResidualNorm_eq_zero` and
     non-convergence separation witness `exists_gmresKktResidualNorm_ne_cgNormalResidualNorm`.
   * Finite-termination convergence `cgIterate_reducedNormalSystem_eq_exact` of `RSGN-CG`
     (`Matrix.cgIterate`) and exact control-update equivalence `rsgnCg_controlUpdate_eq_fsgnGmres`
     with left-preconditioned `FSGN-GMRes` (`Matrix.gmresIterate`).
3. **Update-penalizing KKT variant (`-L s_n = 0`)**:
   * Right-hand side `updatePenaltyKktRhs` setting the model regularization offset `-L s_n` to zero,
     Schur-complement equivalence `updatePenaltyKkt_iff_reducedNormal`, and global minimization
     characterization `isGlobalMin_updatePenaltyObjective_iff` of the update-penalizing objective
     $\frac{1}{2}\|W(r - Q A^{-1} P \delta s)\|_2^2 + \frac{\varepsilon}{2}\|\delta s\|_2^2$.
4. **2D finite-difference Helmholtz non-vacuity and multi-frequency continuation witnesses**:
   * Two-source `2 × 2` oscillatory Helmholtz witness `exists_fdHelmholtz2D_endToEnd_witness`
     at `ω = 3 / 2`, `ε = 1`, `W = 2 • 1` simultaneously exhibiting invertible indefinite complex
     Helmholtz blocks, a nonzero multi-source forward wavefield, an invertible Hermitian indefinite
     KKT matrix, and exact KKT/reduced Gauss–Newton step equivalence.
   * Damped complex Helmholtz invertibility `isUnit_helmholtzComplexBlock_of_posImDamping` for
     all real frequencies `ω` and real slownesses `s` under nonzero imaginary damping `α ≠ 0`, and
     the unconditional non-degenerate 2-frequency `ContinuationAdmissible` witness
     `exists_continuationAdmissible_twoFreq_witness` on `[(1, 1), (2, 2)]`.

## Main declarations

* Discrete Helmholtz step & continuation: `Papers.arxiv_2204_06489.helmholtzMultiSourceOp`,
  `helmholtzStateCoupling`, `helmholtzKktSystem`, `helmholtzKktRhs`, `helmholtzKktStepUpdate`,
  `helmholtzReducedStepUpdate`, `helmholtzKktStep_control_eq_reduced`, `helmholtzKktModelStep`,
  `helmholtzReducedModelStep`, `multiFrequencyContinuation`, `reducedMultiFrequencyContinuation`,
  `ContinuationAdmissible`, `multiFrequencyContinuation_kkt_eq_reduced`,
  `multiFrequencyContinuation_take_kkt_eq_reduced`.
* Residual metrics & Krylov equivalence: `cgNormalResidualNorm`, `relativeCgNormalResidualNorm`,
  `gmresKktResidualNorm`, `relativeResidualNorm`, `reducedNormalResidual_eq_kktResidual_blocks`,
  `cgNormalResidualNorm_eq_zero_of_gmresKktResidualNorm_eq_zero`,
  `exists_gmresKktResidualNorm_ne_cgNormalResidualNorm`, `cgIterate_reducedNormalSystem_eq_exact`,
  `rsgnCg_controlUpdate_eq_fsgnGmres`.
* Update-penalizing KKT variant: `updatePenaltyKktRhs`, `updatePenaltyKkt_iff_reducedNormal`,
  `isGlobalMin_updatePenaltyObjective_iff`.
* 2D Helmholtz & continuation witnesses: `exists_fdHelmholtz2D_endToEnd_witness`,
  `isUnit_helmholtzComplexBlock_of_posImDamping`, `exists_continuationAdmissible_twoFreq_witness`.

## Source correspondence

Corresponds to `fwi-oc.tex` (lines 388–391, 521, 706–708,
746–895, 910):
* Single Gauss–Newton step comparison (lines 766–795): `helmholtzMultiSourceOp`,
  `helmholtzStateCoupling`, `helmholtzKktSystem`, `helmholtzKktRhs`, `helmholtzKktStepUpdate`,
  `helmholtzReducedStepUpdate`, `helmholtzKktStep_control_eq_reduced`.
* Solver residual metrics $E_{\mathrm{cg}}$, $E_{\mathrm{gmres}}$, and `RSGN-CG` / `FSGN-GMRes`
  convergence & equivalence (lines 388–391, 521, 706–708, 797–808, 910):
  `cgNormalResidualNorm`, `relativeCgNormalResidualNorm`, `gmresKktResidualNorm`,
  `reducedNormalResidual_eq_kktResidual_blocks`,
  `cgNormalResidualNorm_eq_zero_of_gmresKktResidualNorm_eq_zero`,
  `exists_gmresKktResidualNorm_ne_cgNormalResidualNorm`, `cgIterate_reducedNormalSystem_eq_exact`,
  `rsgnCg_controlUpdate_eq_fsgnGmres`.
* Multi-frequency continuation from low to high frequency and relative residual misfit
  (lines 839–862): `helmholtzKktModelStep`, `helmholtzReducedModelStep`,
  `multiFrequencyContinuation`, `reducedMultiFrequencyContinuation`, `ContinuationAdmissible`,
  `multiFrequencyContinuation_kkt_eq_reduced`,
  `multiFrequencyContinuation_take_kkt_eq_reduced`, `relativeResidualNorm`,
  `isUnit_helmholtzComplexBlock_of_posImDamping`, `exists_continuationAdmissible_twoFreq_witness`.
* Update-penalizing variant setting $-L s_n = 0$ (lines 865–867): `updatePenaltyKktRhs`,
  `updatePenaltyKkt_iff_reducedNormal`, `isGlobalMin_updatePenaltyObjective_iff`.

## Formalization Notes

None (Section 6 builds on the repaired weighted normal-equation and Schur-elimination
identities established in `GaussNewtonKKT`).
-/

public section

open Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2204_06489

/-! ### 1. End-to-End Discrete Helmholtz Gauss–Newton / KKT Step and Continuation -/

section HelmholtzIteration

/-- Block-diagonal multi-source discrete Helmholtz operator `A(s) = diag_k(A₀ k - ω² diag(s))`
at circular frequency `ω` and complex parameter field `s : Grid → ℂ`. -/
noncomputable def helmholtzMultiSourceOp {KIdx Grid : Type*}
    [DecidableEq KIdx] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (s : Grid → ℂ) :
    Matrix (Σ _ : KIdx, Grid) (Σ _ : KIdx, Grid) ℂ :=
  multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s

/-- Definitional unfolding of `helmholtzMultiSourceOp`. -/
theorem helmholtzMultiSourceOp_def {KIdx Grid : Type*}
    [DecidableEq KIdx] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (s : Grid → ℂ) :
    helmholtzMultiSourceOp A₀ ω s =
      multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s := by rfl

/-- `helmholtzMultiSourceOp A₀ ω s` is invertible iff every source Helmholtz block is invertible. -/
@[simp, grind =]
theorem isUnit_helmholtzMultiSourceOp_iff {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (s : Grid → ℂ) :
    IsUnit (helmholtzMultiSourceOp A₀ ω s) ↔
      ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω s) := by
  rw [helmholtzMultiSourceOp_def, isUnit_multiSourceMatrix_iff]

/-- When every source Helmholtz block is invertible, `helmholtzMultiSourceOp A₀ ω s` maps
`multiSourceForwardOp A₀ ω f s` to `f`. -/
theorem helmholtzMultiSourceOp_mulVec_multiSourceForwardOp {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    {A₀ : KIdx → Matrix Grid Grid ℂ} {ω : ℝ} (f : (Σ _ : KIdx, Grid) → ℂ) {s : Grid → ℂ}
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω s)) :
    helmholtzMultiSourceOp A₀ ω s *ᵥ multiSourceForwardOp A₀ ω f s = f := by
  rw [helmholtzMultiSourceOp_def]
  exact multiSourceMatrix_mulVec_multiSourceForwardOp f hA

/-- Stacked multi-source wavefield-coupling matrix `P(u_n) = multiSourceCoupling ω (S(s))`
evaluated at the nonlinear discrete forward wavefield `u_n = multiSourceForwardOp A₀ ω f s`. -/
noncomputable def helmholtzStateCoupling {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (s : Grid → ℂ) : Matrix (Σ _ : KIdx, Grid) Grid ℂ :=
  multiSourceCoupling ω (multiSourceForwardOp A₀ ω f s)

/-- Definitional unfolding of `helmholtzStateCoupling`. -/
theorem helmholtzStateCoupling_def {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (s : Grid → ℂ) :
    helmholtzStateCoupling A₀ ω f s =
      multiSourceCoupling ω (multiSourceForwardOp A₀ ω f s) := by rfl

section CoupledSystem

variable {KIdx Grid DIdx : Type*}
variable [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid] [Fintype DIdx]

/-- Full-space $3 \times 3$ block KKT matrix assembled for the discrete multi-source Helmholtz
system at frequency `ω`, regularization `ε`, source vector `f`, and real model `s_n`. -/
noncomputable def helmholtzKktSystem
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (s_n : Grid → ℝ) :
    Matrix (((Σ _ : KIdx, Grid) ⊕ Grid) ⊕ (Σ _ : KIdx, Grid))
      (((Σ _ : KIdx, Grid) ⊕ Grid) ⊕ (Σ _ : KIdx, Grid)) ℂ :=
  kktMatrix (weightedObsGram Q W) (regMatrix Grid ε)
    (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n))
    (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n))

/-- Definitional unfolding of `helmholtzKktSystem`. -/
theorem helmholtzKktSystem_def
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (s_n : Grid → ℝ) :
    helmholtzKktSystem A₀ Q W ω ε f s_n =
      kktMatrix (weightedObsGram Q W) (regMatrix Grid ε)
        (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n))
        (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)) := by rfl

/-- Full-space KKT right-hand side vector assembled from the nonlinear data residual
`r = d - Q *ᵥ S(s_n)` and regularization offset `-L s_n` at frequency `ω` and regularization `ε`. -/
noncomputable def helmholtzKktRhs
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ) :
    ((Σ _ : KIdx, Grid) ⊕ Grid) ⊕ (Σ _ : KIdx, Grid) → ℂ :=
  kktRhs Q W (regMatrix Grid ε)
    (dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))
    (Complex.ofReal ∘ s_n)

/-- Definitional unfolding of `helmholtzKktRhs`. -/
theorem helmholtzKktRhs_def
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ) :
    helmholtzKktRhs A₀ Q W ω ε f d s_n =
      kktRhs Q W (regMatrix Grid ε)
        (dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))
        (Complex.ofReal ∘ s_n) := by rfl

/-- Exact full-space Gauss–Newton step `ξ = M⁻¹ *ᵥ b` solving the discrete Helmholtz KKT system
at frequency `ω`, regularization `ε`, and real model `s_n`. -/
noncomputable def helmholtzKktStepUpdate
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ) :
    ((Σ _ : KIdx, Grid) ⊕ Grid) ⊕ (Σ _ : KIdx, Grid) → ℂ :=
  (helmholtzKktSystem A₀ Q W ω ε f s_n)⁻¹ *ᵥ
    helmholtzKktRhs A₀ Q W ω ε f d s_n

/-- Definitional unfolding of `helmholtzKktStepUpdate`. -/
theorem helmholtzKktStepUpdate_def
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ) :
    helmholtzKktStepUpdate A₀ Q W ω ε f d s_n =
      (helmholtzKktSystem A₀ Q W ω ε f s_n)⁻¹ *ᵥ
        helmholtzKktRhs A₀ Q W ω ε f d s_n := by rfl

/-- Exact reduced-space Gauss–Newton model step `δs = H⁻¹ *ᵥ g` solving the discrete Helmholtz
reduced normal equations at frequency `ω`, regularization `ε`, and real model `s_n`. -/
noncomputable def helmholtzReducedStepUpdate
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ) : Grid → ℂ :=
  let A := helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n)
  let P := helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)
  let J := jacobianMatrix Q A P
  let r := dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n))
  (reducedHessian J W (regMatrix Grid ε))⁻¹ *ᵥ
    reducedRhs J W (regMatrix Grid ε) r (Complex.ofReal ∘ s_n)

/-- Definitional unfolding of `helmholtzReducedStepUpdate`. -/
theorem helmholtzReducedStepUpdate_def
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ) :
    helmholtzReducedStepUpdate A₀ Q W ω ε f d s_n =
      (reducedHessian
        (jacobianMatrix Q (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n))
          (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)))
        W (regMatrix Grid ε))⁻¹ *ᵥ
      reducedRhs
        (jacobianMatrix Q (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n))
          (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)))
        W (regMatrix Grid ε)
        (dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))
        (Complex.ofReal ∘ s_n) := by rfl

/-- End-to-end discrete Helmholtz Gauss–Newton step equivalence: whenever every source Helmholtz
block is invertible and `0 < ε`, `helmholtzKktStepUpdate` solves the full-space KKT system, its
control component `δs` coincides with `helmholtzReducedStepUpdate`, solves the reduced normal
system, and is the strict global minimizer of `reducedObjective`. -/
theorem helmholtzKktStep_control_eq_reduced
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (ω ε : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (d : DIdx → ℂ) (s_n : Grid → ℝ)
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n)))
    (hε : 0 < ε) :
    let A := helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n)
    let P := helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)
    let G := frechetMatrix A P
    let J := jacobianMatrix Q A P
    let r := dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n))
    let ξ := helmholtzKktStepUpdate A₀ Q W ω ε f d s_n
    let δs_kkt : Grid → ℂ := fun x ↦ ξ (Sum.inl (Sum.inr x))
    helmholtzKktSystem A₀ Q W ω ε f s_n *ᵥ ξ = helmholtzKktRhs A₀ Q W ω ε f d s_n ∧
      δs_kkt = helmholtzReducedStepUpdate A₀ Q W ω ε f d s_n ∧
      reducedHessian J W (regMatrix Grid ε) *ᵥ δs_kkt =
        reducedRhs J W (regMatrix Grid ε) r (Complex.ofReal ∘ s_n) ∧
      ∀ v : Grid → ℂ, v ≠ δs_kkt →
        reducedObjective W Q G r ε (Complex.ofReal ∘ s_n) δs_kkt <
          reducedObjective W Q G r ε (Complex.ofReal ∘ s_n) v := by
  intro A P G J r ξ δs_kkt
  have hAtot : IsUnit A := (isUnit_helmholtzMultiSourceOp_iff A₀ ω _).mpr hA
  have hM : IsUnit (helmholtzKktSystem A₀ Q W ω ε f s_n) :=
    isUnit_kktMatrix_of_pos Q W P hAtot hε
  have hMdet : IsUnit (helmholtzKktSystem A₀ Q W ω ε f s_n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hkkt_sol :
      helmholtzKktSystem A₀ Q W ω ε f s_n *ᵥ ξ = helmholtzKktRhs A₀ Q W ω ε f d s_n := by
    dsimp only [ξ]
    rw [helmholtzKktStepUpdate_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mulVec]
  let δu_kkt : (Σ _ : KIdx, Grid) → ℂ := fun i ↦ ξ (Sum.inl (Sum.inl i))
  let lam_kkt : (Σ _ : KIdx, Grid) → ℂ := fun i ↦ ξ (Sum.inr i)
  have hξ_vec3 : Matrix.vec3 δu_kkt δs_kkt lam_kkt = ξ := Matrix.vec3_surjective ξ
  have hkkt_vec3 :
      kktMatrix (weightedObsGram Q W) (regMatrix Grid ε) A P *ᵥ
        Matrix.vec3 δu_kkt δs_kkt lam_kkt =
      kktRhs Q W (regMatrix Grid ε) r (Complex.ofReal ∘ s_n) := by
    rw [hξ_vec3]
    exact hkkt_sol
  have hred_sol :
      reducedHessian J W (regMatrix Grid ε) *ᵥ δs_kkt =
        reducedRhs J W (regMatrix Grid ε) r (Complex.ofReal ∘ s_n) :=
    ((kktMatrix_mulVec_vec3_iff_reducedNormalSystem hAtot).mp hkkt_vec3).2.2
  have hred_step :
      reducedHessian J W (regMatrix Grid ε) *ᵥ helmholtzReducedStepUpdate A₀ Q W ω ε f d s_n =
        reducedRhs J W (regMatrix Grid ε) r (Complex.ofReal ∘ s_n) := by
    have hH : (reducedHessian J W (regMatrix Grid ε)).PosDef :=
      posDef_reducedHessian_of_pos J W hε
    have hHdet : IsUnit (reducedHessian J W (regMatrix Grid ε)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
    rw [helmholtzReducedStepUpdate_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hHdet, Matrix.one_mulVec]
  have h_eq : δs_kkt = helmholtzReducedStepUpdate A₀ Q W ω ε f d s_n :=
    kkt_controlUpdate_eq_reducedNormal hAtot hε hkkt_vec3 hred_step
  have hJG : Q * G = J := by
    change Q * frechetMatrix A P = jacobianMatrix Q A P
    rw [jacobianMatrix_def, frechetMatrix_def, Matrix.mul_assoc]
  refine ⟨hkkt_sol, h_eq, hred_sol, fun v hv ↦ ?_⟩
  exact isStrictGlobalMin_reducedObjective_of_pos hε (hJG.symm ▸ hred_sol) hv

/-- Single real-model update step `s_{m+1} x = s_m x + (δs_m x).re` computed from the
full-space Helmholtz KKT step at frequency `ω` and regularization `ε`. -/
noncomputable def helmholtzKktModelStep
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (s : Grid → ℝ) (x : Grid) : ℝ :=
  s x + (helmholtzKktStepUpdate A₀ Q W ω ε (f ω) (d ω) s (Sum.inl (Sum.inr x))).re

/-- Definitional unfolding of `helmholtzKktModelStep`. -/
theorem helmholtzKktModelStep_def
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (s : Grid → ℝ) :
    helmholtzKktModelStep A₀ Q W f d ω ε s =
      fun x ↦ s x +
        (helmholtzKktStepUpdate A₀ Q W ω ε (f ω) (d ω) s (Sum.inl (Sum.inr x))).re := by rfl

/-- Single real-model update step `s_{m+1} x = s_m x + (δs_red x).re` computed from the
reduced-space Gauss–Newton step at frequency `ω` and regularization `ε`. -/
noncomputable def helmholtzReducedModelStep
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (s : Grid → ℝ) (x : Grid) : ℝ :=
  s x + (helmholtzReducedStepUpdate A₀ Q W ω ε (f ω) (d ω) s x).re

/-- Definitional unfolding of `helmholtzReducedModelStep`. -/
theorem helmholtzReducedModelStep_def
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (s : Grid → ℝ) :
    helmholtzReducedModelStep A₀ Q W f d ω ε s =
      fun x ↦ s x + (helmholtzReducedStepUpdate A₀ Q W ω ε (f ω) (d ω) s x).re := by rfl

/-- Under invertibility of every source Helmholtz block and `0 < ε`, the single-step real model
update from the full-space KKT solver coincides with the reduced-space Gauss–Newton update. -/
theorem helmholtzKktModelStep_eq_reduced
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (s : Grid → ℝ)
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s)))
    (hε : 0 < ε) :
    helmholtzKktModelStep A₀ Q W f d ω ε s = helmholtzReducedModelStep A₀ Q W f d ω ε s := by
  have hstep :=
    (helmholtzKktStep_control_eq_reduced A₀ Q W ω ε (f ω) (d ω) s hA hε).2.1
  ext x
  rw [helmholtzKktModelStep_def, helmholtzReducedModelStep_def]
  dsimp only
  rw [congrFun hstep x]

/-- Multi-frequency continuation trajectory via full-space KKT Gauss–Newton updates along a
schedule `[(ω₀, ε₀), (ω₁, ε₁), ...]` from low to high frequency. -/
noncomputable def multiFrequencyContinuation
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) : List (ℝ × ℝ) → (Grid → ℝ) → (Grid → ℝ)
  | [], s₀ => s₀
  | (ω, ε) :: rest, s₀ =>
      multiFrequencyContinuation A₀ Q W f d rest
        (helmholtzKktModelStep A₀ Q W f d ω ε s₀)

/-- Definitional unfolding of `multiFrequencyContinuation` on an empty schedule. -/
@[simp, grind =]
theorem multiFrequencyContinuation_nil
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (s₀ : Grid → ℝ) :
    multiFrequencyContinuation A₀ Q W f d [] s₀ = s₀ := by rfl

/-- Definitional unfolding of `multiFrequencyContinuation` on a nonempty schedule. -/
@[simp, grind =]
theorem multiFrequencyContinuation_cons
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (rest : List (ℝ × ℝ)) (s₀ : Grid → ℝ) :
    multiFrequencyContinuation A₀ Q W f d ((ω, ε) :: rest) s₀ =
      multiFrequencyContinuation A₀ Q W f d rest
        (helmholtzKktModelStep A₀ Q W f d ω ε s₀) := by rfl

/-- Multi-frequency continuation trajectory via reduced-space Gauss–Newton updates along a
schedule `[(ω₀, ε₀), (ω₁, ε₁), ...]` from low to high frequency. -/
noncomputable def reducedMultiFrequencyContinuation
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) : List (ℝ × ℝ) → (Grid → ℝ) → (Grid → ℝ)
  | [], s₀ => s₀
  | (ω, ε) :: rest, s₀ =>
      reducedMultiFrequencyContinuation A₀ Q W f d rest
        (helmholtzReducedModelStep A₀ Q W f d ω ε s₀)

/-- Definitional unfolding of `reducedMultiFrequencyContinuation` on an empty schedule. -/
@[simp, grind =]
theorem reducedMultiFrequencyContinuation_nil
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (s₀ : Grid → ℝ) :
    reducedMultiFrequencyContinuation A₀ Q W f d [] s₀ = s₀ := by rfl

/-- Definitional unfolding of `reducedMultiFrequencyContinuation` on a nonempty schedule. -/
@[simp, grind =]
theorem reducedMultiFrequencyContinuation_cons
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (rest : List (ℝ × ℝ)) (s₀ : Grid → ℝ) :
    reducedMultiFrequencyContinuation A₀ Q W f d ((ω, ε) :: rest) s₀ =
      reducedMultiFrequencyContinuation A₀ Q W f d rest
        (helmholtzReducedModelStep A₀ Q W f d ω ε s₀) := by rfl

/-- Stagewise admissibility predicate along a multi-frequency continuation schedule: at every stage
`(ω, ε)`, every source Helmholtz block is invertible at the current model and `0 < ε`. -/
def ContinuationAdmissible
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) : List (ℝ × ℝ) → (Grid → ℝ) → Prop
  | [], _ => True
  | (ω, ε) :: rest, s₀ =>
      (∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s₀))) ∧
        0 < ε ∧
        ContinuationAdmissible A₀ Q W f d rest (helmholtzKktModelStep A₀ Q W f d ω ε s₀)

/-- Definitional unfolding of `ContinuationAdmissible` on an empty schedule. -/
@[simp, grind =]
theorem continuationAdmissible_nil
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (s₀ : Grid → ℝ) :
    ContinuationAdmissible A₀ Q W f d [] s₀ ↔ True := by rfl

/-- Definitional unfolding of `ContinuationAdmissible` on a nonempty schedule. -/
@[simp, grind =]
theorem continuationAdmissible_cons
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (rest : List (ℝ × ℝ)) (s₀ : Grid → ℝ) :
    ContinuationAdmissible A₀ Q W f d ((ω, ε) :: rest) s₀ ↔
      (∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s₀))) ∧
        0 < ε ∧
        ContinuationAdmissible A₀ Q W f d rest (helmholtzKktModelStep A₀ Q W f d ω ε s₀) := by rfl

/-- Along any admissible frequency-continuation schedule, the full-space KKT continuation
trajectory coincides identically with the reduced-space Gauss–Newton continuation trajectory. -/
theorem multiFrequencyContinuation_kkt_eq_reduced
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) :
    ∀ (schedule : List (ℝ × ℝ)) (s₀ : Grid → ℝ),
      ContinuationAdmissible A₀ Q W f d schedule s₀ →
      multiFrequencyContinuation A₀ Q W f d schedule s₀ =
        reducedMultiFrequencyContinuation A₀ Q W f d schedule s₀
  | [], s₀, _ => rfl
  | (ω, ε) :: rest, s₀, hadm => by
      obtain ⟨hA, hε, hrest⟩ := hadm
      rw [multiFrequencyContinuation_cons, reducedMultiFrequencyContinuation_cons,
        ← helmholtzKktModelStep_eq_reduced A₀ Q W f d ω ε s₀ hA hε]
      exact multiFrequencyContinuation_kkt_eq_reduced A₀ Q W f d rest _ hrest

/-- Stagewise trajectory equality: at every prefix stage `schedule.take m` of an admissible
multi-frequency continuation schedule, the KKT-based iterate equals the reduced-space iterate. -/
theorem multiFrequencyContinuation_take_kkt_eq_reduced
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) :
    ∀ (schedule : List (ℝ × ℝ)) (m : ℕ) (s₀ : Grid → ℝ),
      ContinuationAdmissible A₀ Q W f d schedule s₀ →
      multiFrequencyContinuation A₀ Q W f d (schedule.take m) s₀ =
        reducedMultiFrequencyContinuation A₀ Q W f d (schedule.take m) s₀
  | [], _, s₀, _ => by simp
  | _ :: _, 0, s₀, _ => by simp
  | (ω, ε) :: rest, m + 1, s₀, hadm => by
      obtain ⟨hA, hε, hrest⟩ := hadm
      simp only [List.take_succ_cons, multiFrequencyContinuation_cons,
        reducedMultiFrequencyContinuation_cons]
      rw [← helmholtzKktModelStep_eq_reduced A₀ Q W f d ω ε s₀ hA hε]
      exact multiFrequencyContinuation_take_kkt_eq_reduced A₀ Q W f d rest m _ hrest

end CoupledSystem

end HelmholtzIteration

/-! ### 2. Iterative Solver Residual Metrics and `E_cg` vs `E_gmres` Bridge -/

section ResidualAnalysis

variable {UIdx SIdx DIdx : Type*}

/-- Normal-equation Euclidean residual norm `E_cg = ‖H δs_n - g‖₂` monitored by conjugate
gradients on the reduced normal system `H δs = g`. -/
noncomputable def cgNormalResidualNorm [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) : ℝ :=
  l2Norm (H *ᵥ δs - g)

/-- Definitional unfolding of `cgNormalResidualNorm`. -/
theorem cgNormalResidualNorm_def [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) :
    cgNormalResidualNorm H g δs = l2Norm (H *ᵥ δs - g) := by rfl

/-- `cgNormalResidualNorm` is always nonnegative. -/
theorem cgNormalResidualNorm_nonneg [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) :
    0 ≤ cgNormalResidualNorm H g δs :=
  l2Norm_nonneg _

/-- `cgNormalResidualNorm H g δs = 0` iff `δs` solves `H *ᵥ δs = g`. -/
@[simp, grind =]
theorem cgNormalResidualNorm_eq_zero_iff [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) :
    cgNormalResidualNorm H g δs = 0 ↔ H *ᵥ δs = g := by
  rw [cgNormalResidualNorm_def, l2Norm_eq_zero_iff, sub_eq_zero]

/-- Full-space KKT Euclidean residual norm `E_gmres = ‖M ξ_n - b‖₂` monitored by preconditioned
GMRES on the $3 \times 3$ block KKT system `M ξ = b`. -/
noncomputable def gmresKktResidualNorm [Fintype UIdx] [Fintype SIdx]
    (M : Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ)
    (b ξ : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ) : ℝ :=
  l2Norm (M *ᵥ ξ - b)

/-- Definitional unfolding of `gmresKktResidualNorm`. -/
theorem gmresKktResidualNorm_def [Fintype UIdx] [Fintype SIdx]
    (M : Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ)
    (b ξ : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ) :
    gmresKktResidualNorm M b ξ = l2Norm (M *ᵥ ξ - b) := by rfl

/-- `gmresKktResidualNorm` is always nonnegative. -/
theorem gmresKktResidualNorm_nonneg [Fintype UIdx] [Fintype SIdx]
    (M : Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ)
    (b ξ : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ) :
    0 ≤ gmresKktResidualNorm M b ξ :=
  l2Norm_nonneg _

/-- `gmresKktResidualNorm M b ξ = 0` iff `ξ` solves `M *ᵥ ξ = b`. -/
@[simp, grind =]
theorem gmresKktResidualNorm_eq_zero_iff [Fintype UIdx] [Fintype SIdx]
    (M : Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ)
    (b ξ : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ) :
    gmresKktResidualNorm M b ξ = 0 ↔ M *ᵥ ξ = b := by
  rw [gmresKktResidualNorm_def, l2Norm_eq_zero_iff, sub_eq_zero]

/-- Relative data residual misfit `‖d_approx - d‖₂ / ‖d‖₂` comparing simulated data `d_approx`
against observed data `d`. -/
noncomputable def relativeResidualNorm [Fintype DIdx]
    (d_approx d : DIdx → ℂ) : ℝ :=
  l2Norm (d_approx - d) / l2Norm d

/-- Definitional unfolding of `relativeResidualNorm`. -/
theorem relativeResidualNorm_def [Fintype DIdx]
    (d_approx d : DIdx → ℂ) :
    relativeResidualNorm d_approx d = l2Norm (d_approx - d) / l2Norm d := by rfl

/-- `relativeResidualNorm` is always nonnegative. -/
theorem relativeResidualNorm_nonneg [Fintype DIdx]
    (d_approx d : DIdx → ℂ) :
    0 ≤ relativeResidualNorm d_approx d :=
  div_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)

/-- `relativeResidualNorm d d` vanishes identically. -/
@[simp, grind =]
theorem relativeResidualNorm_self [Fintype DIdx] (d : DIdx → ℂ) :
    relativeResidualNorm d d = 0 := by
  simp [relativeResidualNorm_def]

/-- For nonzero observed data `d ≠ 0`, `relativeResidualNorm d_approx d = 0` iff `d_approx = d`. -/
theorem relativeResidualNorm_eq_zero_iff [Fintype DIdx]
    {d_approx d : DIdx → ℂ} (hd : d ≠ 0) :
    relativeResidualNorm d_approx d = 0 ↔ d_approx = d := by
  have hd_ne : l2Norm d ≠ 0 := mt l2Norm_eq_zero_iff.mp hd
  rw [relativeResidualNorm_def, div_eq_zero_iff, or_iff_left hd_ne, l2Norm_eq_zero_iff,
    sub_eq_zero]

/-- For nonzero observed data `d ≠ 0`, `0 < relativeResidualNorm d_approx d` iff `d_approx ≠ d`. -/
theorem relativeResidualNorm_pos_iff [Fintype DIdx]
    {d_approx d : DIdx → ℂ} (hd : d ≠ 0) :
    0 < relativeResidualNorm d_approx d ↔ d_approx ≠ d := by
  rw [lt_iff_le_and_ne, and_iff_right (relativeResidualNorm_nonneg d_approx d), ne_comm, ne_eq,
    relativeResidualNorm_eq_zero_iff hd]

/-- Exact Schur-complement residual relation: for invertible `A` and any GMRES iterate
`ξ = Matrix.vec3 δu δs lam` with block KKT residual
`Matrix.vec3 r₁ r₂ r₃ = kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam -`
`kktRhs Q W L r s_n`, the reduced normal residual `H δs - g` satisfies
`H δs - g = r₂ + P* (A*)⁻¹ r₁ - P* (A*)⁻¹ F A⁻¹ r₃`. -/
theorem reducedNormalResidual_eq_kktResidual_blocks
    {UIdx SIdx DIdx : Type*} [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    (r : DIdx → ℂ) (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ)
    (r₁ : UIdx → ℂ) (r₂ : SIdx → ℂ) (r₃ : UIdx → ℂ) (hA : IsUnit A)
    (hres : Matrix.vec3 r₁ r₂ r₃ =
      kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam - kktRhs Q W L r s_n) :
    reducedHessian (jacobianMatrix Q A P) W L *ᵥ δs -
        reducedRhs (jacobianMatrix Q A P) W L r s_n =
      r₂ + (Pᴴ * (Aᴴ)⁻¹) *ᵥ r₁ - (Pᴴ * (Aᴴ)⁻¹ * weightedObsGram Q W * A⁻¹) *ᵥ r₃ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hAh : IsUnit Aᴴ := by
    rw [isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
    exact hAdet.star
  have hAhdet : IsUnit Aᴴ.det := (Matrix.isUnit_iff_isUnit_det Aᴴ).mp hAh
  rw [kktMatrix_mulVec_vec3, kktRhs_def, Matrix.vec3_sub, Matrix.vec3_ext_iff] at hres
  obtain ⟨hr₁, hr₂, hr₃⟩ := hres
  have hδu : δu = A⁻¹ *ᵥ (P *ᵥ δs) + A⁻¹ *ᵥ r₃ := by
    have h1 : A *ᵥ δu = P *ᵥ δs + r₃ := by
      rw [hr₃, sub_zero]
      abel
    calc δu = (1 : Matrix UIdx UIdx ℂ) *ᵥ δu := (Matrix.one_mulVec δu).symm
      _ = (A⁻¹ * A) *ᵥ δu := by rw [Matrix.nonsing_inv_mul A hAdet]
      _ = A⁻¹ *ᵥ (A *ᵥ δu) := (Matrix.mulVec_mulVec δu A⁻¹ A).symm
      _ = A⁻¹ *ᵥ (P *ᵥ δs + r₃) := by rw [h1]
      _ = A⁻¹ *ᵥ (P *ᵥ δs) + A⁻¹ *ᵥ r₃ := Matrix.mulVec_add _ _ _
  have hlam : lam =
      (Aᴴ)⁻¹ *ᵥ ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
        weightedObsGram Q W *ᵥ δu + r₁) := by
    have h1 : Aᴴ *ᵥ lam =
        (Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
          weightedObsGram Q W *ᵥ δu + r₁ := by
      rw [hr₁]
      abel
    calc lam = (1 : Matrix UIdx UIdx ℂ) *ᵥ lam := (Matrix.one_mulVec lam).symm
      _ = ((Aᴴ)⁻¹ * Aᴴ) *ᵥ lam := by rw [Matrix.nonsing_inv_mul Aᴴ hAhdet]
      _ = (Aᴴ)⁻¹ *ᵥ (Aᴴ *ᵥ lam) := (Matrix.mulVec_mulVec lam (Aᴴ)⁻¹ Aᴴ).symm
      _ = _ := by rw [h1]
  rw [reducedHessian_jacobianMatrix_eq, reducedRhs_jacobianMatrix_eq, hr₂, hlam, hδu]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.neg_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Whenever a full-space GMRES iterate `Matrix.vec3 δu δs lam` has zero KKT residual
(`E_gmres = 0`) and `A` is invertible, its control component `δs` has zero normal-equation
residual (`E_cg = 0`). -/
theorem cgNormalResidualNorm_eq_zero_of_gmresKktResidualNorm_eq_zero
    {UIdx SIdx DIdx : Type*} [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    (r : DIdx → ℂ) (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ)
    (hA : IsUnit A)
    (hgmres : gmresKktResidualNorm (kktMatrix (weightedObsGram Q W) L A P)
      (kktRhs Q W L r s_n) (Matrix.vec3 δu δs lam) = 0) :
    cgNormalResidualNorm (reducedHessian (jacobianMatrix Q A P) W L)
      (reducedRhs (jacobianMatrix Q A P) W L r s_n) δs = 0 := by
  have hkkt : kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam =
      kktRhs Q W L r s_n :=
    (gmresKktResidualNorm_eq_zero_iff _ _ _).mp hgmres
  have hres : Matrix.vec3 (0 : UIdx → ℂ) (0 : SIdx → ℂ) (0 : UIdx → ℂ) =
      kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam - kktRhs Q W L r s_n := by
    rw [hkkt, sub_self, Matrix.vec3_zero]
  have hcg := reducedNormalResidual_eq_kktResidual_blocks r s_n δu δs lam 0 0 0 hA hres
  simp only [Matrix.mulVec_zero, add_zero, sub_zero] at hcg
  rw [cgNormalResidualNorm_def, hcg, l2Norm_zero]

/-- Off convergence, the full-space KKT residual `E_gmres` and the reduced normal residual `E_cg`
need not agree: on `Fin 1` with `s_n = 1` and `r = 1`, the zero KKT iterate `ξ = 0` already has
`E_cg = 0` while `E_gmres > 0` because the state and adjoint equations are not yet satisfied. -/
theorem exists_gmresKktResidualNorm_ne_cgNormalResidualNorm :
    ∃ (Q : Matrix (Fin 1) (Fin 1) ℂ) (W : Matrix (Fin 1) (Fin 1) ℝ)
      (L : Matrix (Fin 1) (Fin 1) ℂ) (A : Matrix (Fin 1) (Fin 1) ℂ)
      (P : Matrix (Fin 1) (Fin 1) ℂ) (r : Fin 1 → ℂ) (s_n : Fin 1 → ℂ)
      (δu : Fin 1 → ℂ) (δs : Fin 1 → ℂ) (lam : Fin 1 → ℂ),
      IsUnit A ∧
        gmresKktResidualNorm (kktMatrix (weightedObsGram Q W) L A P)
          (kktRhs Q W L r s_n) (Matrix.vec3 δu δs lam) ≠
        cgNormalResidualNorm (reducedHessian (jacobianMatrix Q A P) W L)
          (reducedRhs (jacobianMatrix Q A P) W L r s_n) δs := by
  refine ⟨1, 1, regMatrix (Fin 1) 1, 1, 1, fun _ ↦ 1, fun _ ↦ 1, 0, 0, 0, isUnit_one, ?_⟩
  have hcg :
      cgNormalResidualNorm (reducedHessian (jacobianMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (regMatrix (Fin 1) 1))
        (reducedRhs (jacobianMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) (regMatrix (Fin 1) 1) (fun _ ↦ 1) (fun _ ↦ 1)) 0 = 0 := by
    rw [cgNormalResidualNorm_eq_zero_iff]
    ext i
    fin_cases i
    simp [jacobianMatrix_def, reducedHessian_def, reducedRhs_def, regMatrix_def, mulVec,
      dotProduct]
  have hgmres_ne :
      gmresKktResidualNorm
        (kktMatrix (weightedObsGram (1 : Matrix (Fin 1) (Fin 1) ℂ) 1) (regMatrix (Fin 1) 1) 1 1)
        (kktRhs (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 (regMatrix (Fin 1) 1) (fun _ ↦ 1) (fun _ ↦ 1))
        (Matrix.vec3 0 0 0) ≠ 0 := by
    intro h0
    have heq := (gmresKktResidualNorm_eq_zero_iff _ _ _).mp h0
    have hcomp := congrFun heq (Sum.inl (Sum.inl 0))
    simp [kktMatrix_def, kktRhs_def, regMatrix_def, mulVec, dotProduct] at hcomp
  rw [hcg]
  exact hgmres_ne

/-- Relative normal-equation Euclidean residual norm `‖H δs_n - g‖₂ / ‖g‖₂` monitored by
conjugate gradients on the reduced normal system `H δs = g`. -/
noncomputable def relativeCgNormalResidualNorm [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) : ℝ :=
  cgNormalResidualNorm H g δs / l2Norm g

/-- Definitional unfolding of `relativeCgNormalResidualNorm`. -/
theorem relativeCgNormalResidualNorm_def [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) :
    relativeCgNormalResidualNorm H g δs = cgNormalResidualNorm H g δs / l2Norm g := by rfl

/-- `relativeCgNormalResidualNorm` is always nonnegative. -/
theorem relativeCgNormalResidualNorm_nonneg [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) (g δs : SIdx → ℂ) :
    0 ≤ relativeCgNormalResidualNorm H g δs :=
  div_nonneg (cgNormalResidualNorm_nonneg H g δs) (l2Norm_nonneg _)

/-- For nonzero right-hand side `g ≠ 0`, `relativeCgNormalResidualNorm H g δs = 0` iff
`H *ᵥ δs = g`. -/
theorem relativeCgNormalResidualNorm_eq_zero_iff [Fintype SIdx]
    (H : Matrix SIdx SIdx ℂ) {g : SIdx → ℂ} (hg : g ≠ 0) (δs : SIdx → ℂ) :
    relativeCgNormalResidualNorm H g δs = 0 ↔ H *ᵥ δs = g := by
  have hg_ne : l2Norm g ≠ 0 := mt l2Norm_eq_zero_iff.mp hg
  rw [relativeCgNormalResidualNorm_def, div_eq_zero_iff, or_iff_left hg_ne,
    cgNormalResidualNorm_eq_zero_iff]

/-- Finite termination of `RSGN-CG` (`Matrix.cgIterate`) on the reduced Gauss–Newton normal
system `H δs = g` for `0 < ε` and `k ≥ Fintype.card SIdx`. -/
theorem cgIterate_reducedNormalSystem_eq_exact
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ)
    (r : DIdx → ℂ) (s_n : SIdx → ℂ) {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℂ SIdx) {k : ℕ} (hk : Fintype.card SIdx ≤ k) :
    let H := reducedHessian (jacobianMatrix Q A P) W (regMatrix SIdx ε)
    let g := reducedRhs (jacobianMatrix Q A P) W (regMatrix SIdx ε) r s_n
    H.cgIterate (WithLp.toLp 2 g) x₀ k = H⁻¹.toEuclideanLin (WithLp.toLp 2 g) ∧
      cgNormalResidualNorm H g (H.cgIterate (WithLp.toLp 2 g) x₀ k).ofLp = 0 := by
  intro H g
  have hH : H.PosDef := posDef_reducedHessian_of_pos (jacobianMatrix Q A P) W hε
  have hcg : H.cgIterate (WithLp.toLp 2 g) x₀ k = H⁻¹.toEuclideanLin (WithLp.toLp 2 g) :=
    Matrix.cgIterate_eq_of_card_le hH (WithLp.toLp 2 g) x₀ hk
  refine ⟨hcg, ?_⟩
  rw [hcg, cgNormalResidualNorm_eq_zero_iff]
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  change H *ᵥ (H⁻¹ *ᵥ g) = g
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hHdet, Matrix.one_mulVec]

/-- Exact control-update equivalence between `RSGN-CG` (`Matrix.cgIterate` on the reduced
normal system) and left-preconditioned `FSGN-GMRes` (`Matrix.gmresIterate` on `Pmat⁻¹ M`)
after finite Krylov termination (`k_cg ≥ Fintype.card SIdx`,
`k_gmres ≥ Fintype.card ((UIdx ⊕ SIdx) ⊕ UIdx)`). -/
theorem rsgnCg_controlUpdate_eq_fsgnGmres
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ)
    {Pmat : Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ}
    (r : DIdx → ℂ) (s_n : SIdx → ℂ) {ε : ℝ}
    (hA : IsUnit A) (hε : 0 < ε) (hPmat : IsUnit Pmat)
    (ξ₀ : EuclideanSpace ℂ ((UIdx ⊕ SIdx) ⊕ UIdx)) (δs₀ : EuclideanSpace ℂ SIdx)
    {k_cg k_gmres : ℕ} (hk_cg : Fintype.card SIdx ≤ k_cg)
    (hk_gmres : Fintype.card ((UIdx ⊕ SIdx) ⊕ UIdx) ≤ k_gmres) :
    let M := kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P
    let b := kktRhs Q W (regMatrix SIdx ε) r s_n
    let T := Pmat⁻¹ * M
    let b_pre := Pmat⁻¹.toEuclideanLin (WithLp.toLp 2 b)
    let H := reducedHessian (jacobianMatrix Q A P) W (regMatrix SIdx ε)
    let g := reducedRhs (jacobianMatrix Q A P) W (regMatrix SIdx ε) r s_n
    (fun x ↦ (T.gmresIterate b_pre ξ₀ k_gmres).ofLp (Sum.inl (Sum.inr x))) =
        (H.cgIterate (WithLp.toLp 2 g) δs₀ k_cg).ofLp ∧
      gmresKktResidualNorm M b (T.gmresIterate b_pre ξ₀ k_gmres).ofLp = 0 ∧
      cgNormalResidualNorm H g (H.cgIterate (WithLp.toLp 2 g) δs₀ k_cg).ofLp = 0 := by
  intro M b T b_pre H g
  have hM : IsUnit M := isUnit_kktMatrix_of_pos Q W P hA hε
  obtain ⟨hgmres_res, _⟩ :=
    gmresIterate_leftPreconditioned_eq_exact hPmat hM (WithLp.toLp 2 b) ξ₀ hk_gmres
  have hgmres_mul : M *ᵥ (T.gmresIterate b_pre ξ₀ k_gmres).ofLp = b := by
    have h0 := congrArg WithLp.ofLp hgmres_res
    change b - M *ᵥ (T.gmresIterate b_pre ξ₀ k_gmres).ofLp = 0 at h0
    exact (sub_eq_zero.mp h0).symm
  have hgmres_norm : gmresKktResidualNorm M b (T.gmresIterate b_pre ξ₀ k_gmres).ofLp = 0 :=
    (gmresKktResidualNorm_eq_zero_iff M b _).mpr hgmres_mul
  obtain ⟨_, hcg_norm⟩ :=
    cgIterate_reducedNormalSystem_eq_exact Q W A P r s_n hε δs₀ hk_cg
  have hcg_mul : H *ᵥ (H.cgIterate (WithLp.toLp 2 g) δs₀ k_cg).ofLp = g :=
    (cgNormalResidualNorm_eq_zero_iff H g _).mp hcg_norm
  let ξ_gmres := (T.gmresIterate b_pre ξ₀ k_gmres).ofLp
  have hvec3 :
      Matrix.vec3 (fun i ↦ ξ_gmres (Sum.inl (Sum.inl i)))
        (fun x ↦ ξ_gmres (Sum.inl (Sum.inr x))) (fun i ↦ ξ_gmres (Sum.inr i)) = ξ_gmres :=
    Matrix.vec3_surjective ξ_gmres
  have hkkt_vec3 :
      M *ᵥ Matrix.vec3 (fun i ↦ ξ_gmres (Sum.inl (Sum.inl i)))
        (fun x ↦ ξ_gmres (Sum.inl (Sum.inr x))) (fun i ↦ ξ_gmres (Sum.inr i)) = b := by
    rw [hvec3]
    exact hgmres_mul
  exact ⟨kkt_controlUpdate_eq_reducedNormal hA hε hkkt_vec3 hcg_mul, hgmres_norm, hcg_norm⟩

end ResidualAnalysis

/-! ### 3. Section 6 Update-Penalizing Variant (`-L s_n = 0`) -/

section UpdatePenaltyVariant

variable {UIdx SIdx DIdx : Type*}

/-- KKT right-hand side `b_upd = [Q* W^T W r, 0, 0]^T` obtained by setting `-L s_n = 0` in the
full-space KKT system so that the regularizer penalizes `‖δs‖₂²` rather than `‖s_n + δs‖₂²`. -/
def updatePenaltyKktRhs [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) (r : DIdx → ℂ) :
    (UIdx ⊕ SIdx) ⊕ UIdx → ℂ :=
  Matrix.vec3 ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r)
    (0 : SIdx → ℂ) (0 : UIdx → ℂ)

/-- Definitional unfolding of `updatePenaltyKktRhs`. -/
theorem updatePenaltyKktRhs_def [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) (r : DIdx → ℂ) :
    updatePenaltyKktRhs Q W r =
      Matrix.vec3 ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r)
        (0 : SIdx → ℂ) (0 : UIdx → ℂ) := by rfl

/-- `updatePenaltyKktRhs Q W r` equals `kktRhs Q W L r 0` (setting `s_n = 0` in the offset). -/
theorem updatePenaltyKktRhs_eq_kktRhs_zero [Fintype SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) (L : Matrix SIdx SIdx ℂ) (r : DIdx → ℂ) :
    updatePenaltyKktRhs Q W r = kktRhs Q W L r 0 := by
  rw [updatePenaltyKktRhs_def, kktRhs_def, Matrix.mulVec_zero]

/-- Schur-complement equivalence for the update-penalizing KKT system (`-L s_n = 0`): for
invertible `A`, solving `M *ᵥ Matrix.vec3 δu δs lam = updatePenaltyKktRhs Q W r` is equivalent to
eliminating `δu` and `lam` and solving `H *ᵥ δs = reducedRhs J W L r 0`. -/
theorem updatePenaltyKkt_iff_reducedNormal
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    {r : DIdx → ℂ} {δu : UIdx → ℂ} {δs : SIdx → ℂ} {lam : UIdx → ℂ}
    (hA : IsUnit A) :
    kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam = updatePenaltyKktRhs Q W r ↔
      δu = A⁻¹ *ᵥ (P *ᵥ δs) ∧
        lam = (Aᴴ)⁻¹ *ᵥ
          ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
            weightedObsGram Q W *ᵥ (A⁻¹ *ᵥ (P *ᵥ δs))) ∧
        reducedHessian (jacobianMatrix Q A P) W L *ᵥ δs =
          reducedRhs (jacobianMatrix Q A P) W L r 0 := by
  rw [updatePenaltyKktRhs_eq_kktRhs_zero Q W L r,
    kktMatrix_mulVec_vec3_iff_reducedNormalSystem hA]

/-- For invertible `A` and `0 ≤ ε`, solvability of the `-L s_n = 0` KKT system characterizes
global minimization of the update-penalizing Gauss–Newton objective
`½ ‖W(r - Q A⁻¹ P δs)‖₂² + (ε / 2) ‖δs‖₂²`. -/
theorem isGlobalMin_updatePenaltyObjective_iff
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    {W : Matrix DIdx DIdx ℝ} {Q : Matrix DIdx UIdx ℂ} {A : Matrix UIdx UIdx ℂ}
    {P : Matrix UIdx SIdx ℂ} {r : DIdx → ℂ} {ε : ℝ} (hA : IsUnit A) (hε : 0 ≤ ε)
    {δs : SIdx → ℂ} :
    (∃ (δu : UIdx → ℂ) (lam : UIdx → ℂ),
      kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P *ᵥ Matrix.vec3 δu δs lam =
        updatePenaltyKktRhs Q W r) ↔
      ∀ v : SIdx → ℂ,
        (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - (Q * (A⁻¹ * P)) *ᵥ δs)) ^ 2 +
            (ε / 2) * l2Norm δs ^ 2 ≤
          (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - (Q * (A⁻¹ * P)) *ᵥ v)) ^ 2 +
            (ε / 2) * l2Norm v ^ 2 := by
  have hobj : ∀ w : SIdx → ℂ,
      (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - (Q * (A⁻¹ * P)) *ᵥ w)) ^ 2 +
          (ε / 2) * l2Norm w ^ 2 =
        reducedObjective W Q (A⁻¹ * P) r ε 0 w := fun w ↦ by rw [reducedObjective_def, zero_add]
  have hJ : Q * (A⁻¹ * P) = jacobianMatrix Q A P := by rw [jacobianMatrix_def, Matrix.mul_assoc]
  simp_rw [hobj]
  rw [isGlobalMin_reducedObjective_iff_normalSystem hε, hJ]
  exact ⟨fun ⟨_, _, hkkt⟩ ↦ ((updatePenaltyKkt_iff_reducedNormal hA).mp hkkt).2.2,
    fun hnorm ↦ ⟨A⁻¹ *ᵥ (P *ᵥ δs),
      (Aᴴ)⁻¹ *ᵥ ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
        weightedObsGram Q W *ᵥ (A⁻¹ *ᵥ (P *ᵥ δs))),
      (updatePenaltyKkt_iff_reducedNormal hA).mpr ⟨rfl, rfl, hnorm⟩⟩⟩

end UpdatePenaltyVariant

/-! ### 4. End-to-End 2D Discrete Helmholtz Non-Vacuity Benchmark -/

section HelmholtzBenchmark

private theorem not_posSemidef_map_ofReal {n : Type*} [Finite n]
    {M : Matrix n n ℝ} (hM : ¬ M.PosSemidef) :
    ¬ (M.map Complex.ofReal).PosSemidef := by
  have := Fintype.ofFinite n
  intro hMc
  apply hM
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hij := congrArg Complex.re (congrFun (congrFun hMc.1.eq i) j)
    simpa [Matrix.conjTranspose_apply] using hij
  · let xc : n → ℂ := Complex.ofReal ∘ x
    have hge : 0 ≤ (star xc ⬝ᵥ ((M.map Complex.ofReal) *ᵥ xc)).re :=
      hMc.re_dotProduct_nonneg xc
    have hdot :
        (star xc ⬝ᵥ ((M.map Complex.ofReal) *ᵥ xc)).re = dotProduct (star x) (M *ᵥ x) := by
      simp only [xc, dotProduct, mulVec, Function.comp_apply, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re, star_trivial]
    rwa [hdot] at hge

/-- End-to-end two-source `2 × 2` discrete Helmholtz non-vacuity witness (`ω = 3 / 2`, `s_n = 1`,
`ε = 1`, `W = 2 • 1`): simultaneously establishes that every source Helmholtz matrix is invertible
and strictly indefinite, the multi-source forward wavefield is nonzero, the full-space KKT matrix
is Hermitian indefinite and invertible, and `helmholtzKktStepUpdate` uniquely solves the KKT system
while matching `helmholtzReducedStepUpdate` and strictly minimizing `reducedObjective`. -/
theorem exists_fdHelmholtz2D_endToEnd_witness :
    let A₀ : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ (NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1).map Complex.ofReal
    let ω : ℝ := 3 / 2
    let s_n : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    let ε : ℝ := 1
    ∃ (f : (Σ _ : Fin 2, Fin 2 × Fin 2) → ℂ) (d : Fin 1 → ℂ)
      (Q : Matrix (Fin 1) (Σ _ : Fin 2, Fin 2 × Fin 2) ℂ) (W : Matrix (Fin 1) (Fin 1) ℝ),
      let M := helmholtzKktSystem A₀ Q W ω ε f s_n
      let b := helmholtzKktRhs A₀ Q W ω ε f d s_n
      let ξ := helmholtzKktStepUpdate A₀ Q W ω ε f d s_n
      let δs_red := helmholtzReducedStepUpdate A₀ Q W ω ε f d s_n
      f ≠ 0 ∧
      d ≠ 0 ∧
      (∀ k,
        let H_k := helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n)
        IsUnit H_k ∧ ¬ H_k.PosSemidef ∧ ¬ (-H_k).PosSemidef) ∧
      multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n) ≠ 0 ∧
      M.IsHermitian ∧
      ¬ M.PosSemidef ∧
      ¬ (-M).PosSemidef ∧
      IsUnit M ∧
      (∀ ξ', M *ᵥ ξ' = b ↔ ξ' = ξ) ∧
      (fun x ↦ ξ (Sum.inl (Sum.inr x))) = δs_red ∧
      ∀ v : Fin 2 × Fin 2 → ℂ, v ≠ δs_red →
        reducedObjective W Q
            (frechetMatrix (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n))
              (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)))
            (dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))
            ε (Complex.ofReal ∘ s_n) δs_red <
          reducedObjective W Q
            (frechetMatrix (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n))
              (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)))
            (dataResidual d Q (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))
            ε (Complex.ofReal ∘ s_n) v := by
  intro A₀ ω s_n ε
  let f : (Σ _ : Fin 2, Fin 2 × Fin 2) → ℂ := fun _ ↦ 1
  let d : Fin 1 → ℂ := fun _ ↦ 1
  let Q : Matrix (Fin 1) (Σ _ : Fin 2, Fin 2 × Fin 2) ℂ :=
    Matrix.of fun _ kx ↦ if kx = ⟨0, (0, 0)⟩ then 1 else 0
  let W : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  obtain ⟨hnpsd, hnnegpsd, hunit_real⟩ := indefinite_and_isUnit_fdHelmholtz2DReal_two
  have hblock_eq : ∀ k : Fin 2,
      helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n) =
        (fdHelmholtz2DReal 2 2 1 1 (3 / 2) (fun _ ↦ 1)).map Complex.ofReal := by
    intro k
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [A₀, ω, s_n, helmholtzComplexBlock_def, fdHelmholtz2DReal_eq]
    · simp [A₀, ω, s_n, helmholtzComplexBlock_def, fdHelmholtz2DReal_eq,
        discreteMassMatrix_def, Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
  have hA_indef : ∀ k : Fin 2,
      let H_k := helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n)
      IsUnit H_k ∧ ¬ H_k.PosSemidef ∧ ¬ (-H_k).PosSemidef := by
    intro k
    dsimp only
    rw [hblock_eq k]
    refine ⟨hunit_real.map (RingHom.mapMatrix Complex.ofRealHom),
      not_posSemidef_map_ofReal hnpsd, ?_⟩
    rw [← Matrix.map_neg _ Complex.ofReal_neg]
    exact not_posSemidef_map_ofReal hnnegpsd
  have hA_unit : ∀ k : Fin 2, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n)) :=
    fun k ↦ (hA_indef k).1
  have hf_ne : f ≠ 0 := fun hf0 ↦ by
    have h0 : (1 : ℂ) = 0 := by simpa [f] using congrFun hf0 ⟨0, (0, 0)⟩
    norm_num at h0
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have h0 : (1 : ℂ) = 0 := by simpa [d] using congrFun hd0 0
    norm_num at h0
  have hu_ne : multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n) ≠ 0 := fun hu0 ↦ by
    have hmul := helmholtzMultiSourceOp_mulVec_multiSourceForwardOp f hA_unit
    rw [hu0, Matrix.mulVec_zero] at hmul
    exact hf_ne hmul.symm
  have hAtot_unit : IsUnit (helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s_n)) :=
    (isUnit_helmholtzMultiSourceOp_iff A₀ ω _).mpr hA_unit
  have hkkt_ind := isHermitian_and_indefinite_kktMatrix_of_isUnit Q W
    (helmholtzStateCoupling A₀ ω f (Complex.ofReal ∘ s_n)) ε hAtot_unit
  obtain ⟨hkkt_sol, h_eq, _, h_min⟩ :=
    helmholtzKktStep_control_eq_reduced A₀ Q W ω ε f d s_n hA_unit zero_lt_one
  obtain ⟨_, _, hkkt_uniq⟩ :=
    existsUnique_kkt_solution_of_pos Q W _ _ (Complex.ofReal ∘ s_n) hAtot_unit zero_lt_one
  refine ⟨f, d, Q, W, hf_ne, hd_ne, hA_indef, hu_ne, hkkt_ind.1, hkkt_ind.2.1, hkkt_ind.2.2,
    isUnit_kktMatrix_of_pos Q W _ hAtot_unit zero_lt_one,
    fun ξ' ↦ ⟨fun hξ' ↦ (hkkt_uniq ξ' hξ').trans (hkkt_uniq _ hkkt_sol).symm,
      fun hξ' ↦ hξ' ▸ hkkt_sol⟩,
    h_eq, fun v hv ↦ by rw [← h_eq] at hv ⊢; exact h_min v hv⟩

/-- Every damped complex Helmholtz block `(L_real + i α I) - ω² diag(s)` with symmetric real
`L_real`, nonzero imaginary damping `α ≠ 0`, real frequency `ω`, and real slowness `s` is
invertible (`IsUnit`). -/
theorem isUnit_helmholtzComplexBlock_of_posImDamping
    {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    {L_real : Matrix Grid Grid ℝ} (hL : L_real.IsSymm)
    {α : ℝ} (hα : α ≠ 0) (ω : ℝ) (s : Grid → ℝ) :
    IsUnit (helmholtzComplexBlock
      (L_real.map Complex.ofReal + ((α : ℂ) * Complex.I) • 1)
      ω (Complex.ofReal ∘ s)) := by
  let B_real : Matrix Grid Grid ℝ := L_real - ω ^ 2 • discreteMassMatrix s
  have hB_symm : B_real.IsSymm := hL.sub ((isSymm_discreteMassMatrix s).smul (ω ^ 2))
  have hB_herm : (B_real.map Complex.ofReal).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hB_symm x) y)
  let H := helmholtzComplexBlock
    (L_real.map Complex.ofReal + ((α : ℂ) * Complex.I) • 1) ω (Complex.ofReal ∘ s)
  have hH_split : H = B_real.map Complex.ofReal + ((α : ℂ) * Complex.I) • 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [H, B_real, helmholtzComplexBlock_def, discreteMassMatrix_def]
      ring
    · simp [H, B_real, helmholtzComplexBlock_def, discreteMassMatrix_def,
        Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
  have him_quad : ∀ v : Grid → ℂ, (star v ⬝ᵥ (H *ᵥ v)).im = α * l2Norm v ^ 2 := by
    intro v
    have hherm_im : (star v ⬝ᵥ ((B_real.map Complex.ofReal) *ᵥ v)).im = 0 := by
      have hconj : star (star v ⬝ᵥ ((B_real.map Complex.ofReal) *ᵥ v)) =
          star v ⬝ᵥ ((B_real.map Complex.ofReal) *ᵥ v) := by
        calc star (star v ⬝ᵥ ((B_real.map Complex.ofReal) *ᵥ v))
            = (star ((B_real.map Complex.ofReal) *ᵥ v)) ⬝ᵥ v := by
                rw [star_dotProduct, star_star]
          _ = (star v ᵥ* (B_real.map Complex.ofReal)ᴴ) ⬝ᵥ v := by
              rw [star_mulVec]
          _ = star v ⬝ᵥ ((B_real.map Complex.ofReal)ᴴ *ᵥ v) :=
              (Matrix.dotProduct_mulVec (star v) (B_real.map Complex.ofReal)ᴴ v).symm
          _ = star v ⬝ᵥ ((B_real.map Complex.ofReal) *ᵥ v) := by
              rw [hB_herm.eq]
      have him_eq := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at him_eq
      linarith
    rw [hH_split, Matrix.add_mulVec, dotProduct_add, Complex.add_im, hherm_im, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ← ofReal_l2Norm_sq v]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, zero_add, add_zero]
  refine Matrix.mulVec_injective_iff_isUnit.mp fun u w huw ↦ ?_
  have hdiff : H *ᵥ (u - w) = 0 := by rw [Matrix.mulVec_sub, huw, sub_self]
  have h0 : α * l2Norm (u - w) ^ 2 = 0 := by
    rw [← him_quad (u - w), hdiff, dotProduct_zero, Complex.zero_im]
  have hnorm0 : l2Norm (u - w) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hα)
  exact sub_eq_zero.mp (l2Norm_eq_zero_iff.mp hnorm0)

private theorem helmholtzKktModelStep_sum_sq_le_and_lt {KIdx Grid DIdx : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid] [Fintype DIdx]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (Q : Matrix DIdx (Σ _ : KIdx, Grid) ℂ)
    (W : Matrix DIdx DIdx ℝ) (f : ℝ → (Σ _ : KIdx, Grid) → ℂ)
    (d : ℝ → DIdx → ℂ) (ω ε : ℝ) (s : Grid → ℝ)
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s)))
    (hε : 0 < ε)
    (hd : d ω = Q *ᵥ multiSourceForwardOp A₀ ω (f ω) (Complex.ofReal ∘ s)) :
    (∑ x : Grid, (helmholtzKktModelStep A₀ Q W f d ω ε s x) ^ 2 ≤ ∑ x : Grid, (s x) ^ 2) ∧
      (s ≠ 0 → ∑ x : Grid, (helmholtzKktModelStep A₀ Q W f d ω ε s x) ^ 2 < ∑ x : Grid,
        (s x) ^ 2) := by
  let s' := helmholtzKktModelStep A₀ Q W f d ω ε s
  let δs := helmholtzReducedStepUpdate A₀ Q W ω ε (f ω) (d ω) s
  have hs'_eq : ∀ x : Grid, s' x = ((Complex.ofReal ∘ s + δs) x).re := by
    intro x
    have hstep := congrFun (helmholtzKktModelStep_eq_reduced A₀ Q W f d ω ε s hA hε) x
    rw [helmholtzReducedModelStep_def] at hstep
    simpa [s', δs] using hstep
  have hsum_s' : ∑ x : Grid, (s' x) ^ 2 ≤ l2Norm (Complex.ofReal ∘ s + δs) ^ 2 := by
    rw [l2Norm_sq_eq_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [hs'_eq x]
    have habs : |((Complex.ofReal ∘ s + δs) x).re| ≤ ‖(Complex.ofReal ∘ s + δs) x‖ :=
      Complex.abs_re_le_norm _
    exact sq_le_sq.mpr (by rwa [abs_norm])
  have hsum_s : ∑ x : Grid, (s x) ^ 2 = l2Norm (Complex.ofReal ∘ s) ^ 2 := by
    rw [l2Norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [Complex.norm_real, sq_abs]
  let A := helmholtzMultiSourceOp A₀ ω (Complex.ofReal ∘ s)
  let P := helmholtzStateCoupling A₀ ω (f ω) (Complex.ofReal ∘ s)
  let G := frechetMatrix A P
  let r := dataResidual (d ω) Q (multiSourceForwardOp A₀ ω (f ω) (Complex.ofReal ∘ s))
  have hr0 : r = 0 := by
    dsimp only [r]
    rw [dataResidual_def]
    exact sub_eq_zero.mpr hd
  obtain ⟨_, hstep_eq, hnorm_kkt, hmin_kkt⟩ :=
    helmholtzKktStep_control_eq_reduced A₀ Q W ω ε (f ω) (d ω) s hA hε
  have hnorm : reducedHessian (jacobianMatrix Q A P) W (regMatrix Grid ε) *ᵥ δs =
      reducedRhs (jacobianMatrix Q A P) W (regMatrix Grid ε) r (Complex.ofReal ∘ s) := by
    rwa [hstep_eq] at hnorm_kkt
  have hmin : ∀ v : Grid → ℂ, v ≠ δs →
      reducedObjective W Q G r ε (Complex.ofReal ∘ s) δs <
        reducedObjective W Q G r ε (Complex.ofReal ∘ s) v := by
    rwa [hstep_eq] at hmin_kkt
  have hobj0 :
      reducedObjective W Q G r ε (Complex.ofReal ∘ s) 0 =
        (ε / 2) * l2Norm (Complex.ofReal ∘ s) ^ 2 := by
    rw [reducedObjective_def, hr0, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_zero,
      l2Norm_zero, sq, mul_zero, mul_zero, zero_add, add_zero]
  have hobj_δs :
      (ε / 2) * l2Norm (Complex.ofReal ∘ s + δs) ^ 2 ≤
        reducedObjective W Q G r ε (Complex.ofReal ∘ s) δs := by
    rw [reducedObjective_def]
    have hnonneg :
        0 ≤ (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - (Q * G) *ᵥ δs)) ^ 2 := by
      positivity
    linarith
  have hstrict_of_δs_ne : δs ≠ 0 → ∑ x : Grid, (s' x) ^ 2 < ∑ x : Grid, (s x) ^ 2 := by
    intro hδs
    have hlt := hmin 0 (Ne.symm hδs)
    rw [hobj0] at hlt
    have hmul_lt :
        (ε / 2) * l2Norm (Complex.ofReal ∘ s + δs) ^ 2 <
          (ε / 2) * l2Norm (Complex.ofReal ∘ s) ^ 2 := lt_of_le_of_lt hobj_δs hlt
    have hnorm_lt : l2Norm (Complex.ofReal ∘ s + δs) ^ 2 < l2Norm (Complex.ofReal ∘ s) ^ 2 :=
      lt_of_mul_lt_mul_left hmul_lt (by positivity)
    rw [hsum_s]
    exact lt_of_le_of_lt hsum_s' hnorm_lt
  refine ⟨?_, fun hs0 ↦ hstrict_of_δs_ne fun hδs0 ↦ hs0 ?_⟩
  · by_cases hδs0 : δs = 0
    · have hs'_eq_s : s' = s := by
        ext x
        rw [hs'_eq x, hδs0, Pi.add_apply, Pi.zero_apply, add_zero, Function.comp_apply,
          Complex.ofReal_re]
      change ∑ x : Grid, (s' x) ^ 2 ≤ ∑ x : Grid, (s x) ^ 2
      rw [hs'_eq_s]
    · exact (hstrict_of_δs_ne hδs0).le
  · rw [hδs0, Matrix.mulVec_zero, hr0, reducedRhs_def, Matrix.mulVec_zero, zero_sub,
      regMatrix_mulVec] at hnorm
    have hsc0 : ((ε : ℂ) • (Complex.ofReal ∘ s)) = 0 := neg_eq_zero.mp hnorm.symm
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    have hcs0 : Complex.ofReal ∘ s = 0 := (smul_eq_zero.mp hsc0).resolve_left hεc
    ext x
    exact Complex.ofReal_eq_zero.mp (congrFun hcs0 x)

/-- Unconditional non-degenerate 2-frequency `ContinuationAdmissible` witness on `Fin 2 × Fin 2`
with schedule `[(1, 1), (2, 2)]`, positive imaginary damping `α = 1`, nonzero source and data,
exact KKT/reduced continuation trajectory equality, and strict model progress `s₂ ≠ s₀`. -/
theorem exists_continuationAdmissible_twoFreq_witness :
    let A₀ : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ (NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1).map Complex.ofReal +
        Complex.I • 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Q : Matrix (Fin 2) (Σ _ : Fin 2, Fin 2 × Fin 2) ℂ :=
      Matrix.of fun k kx ↦ if kx = ⟨k, (0, 0)⟩ then 1 else 0
    let f : ℝ → (Σ _ : Fin 2, Fin 2 × Fin 2) → ℂ := fun _ _ ↦ 1
    let s₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    ∃ d : ℝ → Fin 2 → ℂ,
      f 1 ≠ 0 ∧
      f 2 ≠ 0 ∧
      d 1 ≠ 0 ∧
      ContinuationAdmissible A₀ Q W f d [(1, 1), (2, 2)] s₀ ∧
      multiFrequencyContinuation A₀ Q W f d [(1, 1), (2, 2)] s₀ =
        reducedMultiFrequencyContinuation A₀ Q W f d [(1, 1), (2, 2)] s₀ ∧
      multiFrequencyContinuation A₀ Q W f d [(1, 1), (2, 2)] s₀ ≠ s₀ := by
  intro A₀ W Q f s₀
  have hL_symm : (NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1).IsSymm :=
    NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix 2 2 1 1
  have hA_all : ∀ (k : Fin 2) (ω : ℝ) (s : Fin 2 × Fin 2 → ℝ),
      IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s)) := by
    intro k ω s
    have hA0 : A₀ k =
        (NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1).map Complex.ofReal +
          ((1 : ℝ) * Complex.I) • 1 := by
      simp [A₀]
    rw [hA0]
    exact isUnit_helmholtzComplexBlock_of_posImDamping hL_symm one_ne_zero ω s
  let d₁ : Fin 2 → ℂ := Q *ᵥ multiSourceForwardOp A₀ 1 (f 1) (Complex.ofReal ∘ s₀)
  let s₁ : Fin 2 × Fin 2 → ℝ := helmholtzKktModelStep A₀ Q W f (fun _ ↦ d₁) 1 1 s₀
  let d₂ : Fin 2 → ℂ := Q *ᵥ multiSourceForwardOp A₀ 2 (f 2) (Complex.ofReal ∘ s₁)
  let d : ℝ → Fin 2 → ℂ := fun ω ↦ if ω = 1 then d₁ else d₂
  have hd1 : d 1 = d₁ := by simp [d]
  have hd2 : d 2 = d₂ := by simp [d]
  have hf1_ne : f 1 ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, (0, 0)⟩
    simp [f] at h
  have hf2_ne : f 2 ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, (0, 0)⟩
    simp [f] at h
  have hd1_ne : d 1 ≠ 0 := by
    let H₀ := helmholtzComplexBlock (A₀ 0) 1 (Complex.ofReal ∘ s₀)
    have hH₀_one : H₀ *ᵥ (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ)) =
        (1 + Complex.I) • (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ)) := by
      ext ⟨i, j⟩
      have hlap_one :
          (NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1 *ᵥ
            fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) (i, j) = 2 := by
        rw [NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply]
        fin_cases i <;> fin_cases j <;>
          (simp [NumericalAnalysis.dirichletLaplacian2DApply_def]; norm_num)
      have hlap_c :
          ((NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1).map Complex.ofReal *ᵥ
            fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ)) (i, j) = 2 := by
        have hconv :
            ((NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1).map Complex.ofReal *ᵥ
              fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ)) (i, j) =
            Complex.ofReal ((NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1 *ᵥ
              fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) (i, j)) := by
          simp [mulVec, dotProduct]
        rw [hconv, hlap_one]
        norm_num
      simp only [H₀, A₀, s₀, helmholtzComplexBlock_def, Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, discreteMassMatrix_mulVec, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Complex.ofReal_one,
        one_pow, mul_one] at hlap_c ⊢
      rw [hlap_c]
      ring
    have h1I_ne : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      norm_num at hre
    have hH₀_inv : H₀⁻¹ *ᵥ (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ)) =
        (1 + Complex.I)⁻¹ • (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ)) := by
      have hdet : IsUnit H₀.det := (Matrix.isUnit_iff_isUnit_det H₀).mp (hA_all 0 1 s₀)
      have hmul : H₀⁻¹ *ᵥ (H₀ *ᵥ (fun _ : Fin 2 × Fin 2 ↦ (1 : ℂ))) = fun _ ↦ 1 := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H₀ hdet, Matrix.one_mulVec]
      calc H₀⁻¹ *ᵥ (fun _ ↦ (1 : ℂ))
          = H₀⁻¹ *ᵥ ((1 + Complex.I)⁻¹ • ((1 + Complex.I) • (fun _ ↦ (1 : ℂ)))) := by
              rw [smul_smul, inv_mul_cancel₀ h1I_ne, one_smul]
        _ = H₀⁻¹ *ᵥ ((1 + Complex.I)⁻¹ • (H₀ *ᵥ (fun _ ↦ (1 : ℂ)))) := by
              rw [hH₀_one]
        _ = (1 + Complex.I)⁻¹ • (H₀⁻¹ *ᵥ (H₀ *ᵥ (fun _ ↦ (1 : ℂ)))) :=
              Matrix.mulVec_smul H₀⁻¹ (1 + Complex.I)⁻¹ (H₀ *ᵥ (fun _ ↦ (1 : ℂ)))
        _ = (1 + Complex.I)⁻¹ • (fun _ ↦ (1 : ℂ)) := by
              rw [hmul]
    have hval0 : d 1 0 = (1 + Complex.I)⁻¹ := by
      rw [hd1]
      dsimp only [d₁]
      have hQ0 :
          (Q *ᵥ multiSourceForwardOp A₀ 1 (f 1) (Complex.ofReal ∘ s₀)) 0 =
            multiSourceForwardOp A₀ 1 (f 1) (Complex.ofReal ∘ s₀) ⟨0, (0, 0)⟩ := by
        simp only [Q, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single ⟨0, (0, 0)⟩]
        · simp
        · intro kx _ hkx
          simp [hkx]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hQ0, multiSourceForwardOp_apply (f 1) (fun k ↦ hA_all k 1 s₀) 0 (0, 0),
        discreteForwardOp_def]
      have h0 : (H₀⁻¹ *ᵥ (fun _ ↦ (1 : ℂ))) (0, 0) = (1 + Complex.I)⁻¹ := by
        rw [hH₀_inv]
        simp
      simpa [H₀, f] using h0
    intro hd0
    have h0 : (1 + Complex.I)⁻¹ = (0 : ℂ) := hval0.symm.trans (congrFun hd0 0)
    exact inv_ne_zero h1I_ne h0
  have hadm : ContinuationAdmissible A₀ Q W f d [(1, 1), (2, 2)] s₀ := by
    simp only [continuationAdmissible_cons, continuationAdmissible_nil]
    exact ⟨fun k ↦ hA_all k 1 s₀, zero_lt_one, fun k ↦ hA_all k 2 _, zero_lt_two, trivial⟩
  have hstep1_eq : helmholtzKktModelStep A₀ Q W f d 1 1 s₀ = s₁ := by
    ext x
    simp [s₁, helmholtzKktModelStep_def, helmholtzKktStepUpdate_def, helmholtzKktRhs_def, hd1]
  have hs0_ne : s₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 (0, 0)
    norm_num [s₀] at h
  have hdec1 : ∑ x : Fin 2 × Fin 2, (s₁ x) ^ 2 < ∑ x : Fin 2 × Fin 2, (s₀ x) ^ 2 := by
    rw [← hstep1_eq]
    exact (helmholtzKktModelStep_sum_sq_le_and_lt A₀ Q W f d 1 1 s₀
      (fun k ↦ hA_all k 1 s₀) zero_lt_one hd1).2 hs0_ne
  let s₂ := helmholtzKktModelStep A₀ Q W f d 2 2 s₁
  have hdec2 : ∑ x : Fin 2 × Fin 2, (s₂ x) ^ 2 ≤ ∑ x : Fin 2 × Fin 2, (s₁ x) ^ 2 :=
    (helmholtzKktModelStep_sum_sq_le_and_lt A₀ Q W f d 2 2 s₁
      (fun k ↦ hA_all k 2 s₁) zero_lt_two hd2).1
  have hcont_eq : multiFrequencyContinuation A₀ Q W f d [(1, 1), (2, 2)] s₀ = s₂ := by
    simp [multiFrequencyContinuation_cons, multiFrequencyContinuation_nil, hstep1_eq, s₂]
  have hcont_ne : multiFrequencyContinuation A₀ Q W f d [(1, 1), (2, 2)] s₀ ≠ s₀ := by
    rw [hcont_eq]
    intro heq
    have hsum_eq : ∑ x : Fin 2 × Fin 2, (s₂ x) ^ 2 = ∑ x : Fin 2 × Fin 2, (s₀ x) ^ 2 := by
      rw [heq]
    linarith
  exact ⟨d, hf1_ne, hf2_ne, hd1_ne, hadm,
    multiFrequencyContinuation_kkt_eq_reduced A₀ Q W f d [(1, 1), (2, 2)] s₀ hadm, hcont_ne⟩
end HelmholtzBenchmark
end Papers.arxiv_2204_06489
