module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.Examples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formalization Counterexamples: Shifts, Dirichlet Domain, and Observer BCs

This module provides machine-checked counterexamples for the shift convention in `T(0)`, the
Dirichlet domain test case used across the stability and transport counterexamples, and the
reaction-diffusion boundary observer identity mismatch.

## Main declarations

- **Shift convention**: `shiftTMatrix_nonzero_at_neg_one`.
- **Dirichlet test boundary parameters**: `dirichletLeftBoundaryParams`,
  `isAdmissibleBC_dirichletLeft`, `dirichletLeft_evalLeft_eq_zero_of_inPDEDomain`,
  `constOneState`, `constOneState_not_in_dirichletLeft_domain`, `constOne_not_in_range_piTOp`.
- **Observer boundary mismatch**: `rdObserverMismatchState`, `rdObserver_ftc_dirichlet_mismatch`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Appendix: evaluation of $T(0)$ when $a \ne 0$.
  - Section IV–V (`\label{defn:PDE}`, Definition 4; `\label{thm:T_map}`, Theorem 2): range of
    $\mathcal{T}$ on $L_2[0, 1]$ under $x(0) = 0$.
  - Section VII.B: homogeneous Dirichlet boundary conditions vs. left
    Neumann boundary identity.

## Formalization notes

Supports Notes 1, 2, and 5 in `Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`;
`TransportCounterexample.lean` and `L2WeightCounterexample.lean` formalize Notes 2 and 4).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-! ### Note 1: Shift argument in $T(0)$ when $a \ne 0$ -/

/-- Counterexample showing that if the upper-right block of `T` used `s - a` at `s = 0` without
reparameterizing the shift, then evaluating at `0 - 1 = -1` does not produce the identity matrix
`1` (here for $a = 1, b = 2, n = (0, 0, 1)$). -/
theorem shiftTMatrix_nonzero_at_neg_one :
    shiftTMatrix 0 1 (0 - 1 : ℝ) ≠ 1 := by
  intro h
  let i₀ : Fin (nsDim 0 1) := finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr (0 : Fin 1))))
  let j₀ : Fin (nsDim 0 1) := finSumFinEquiv (Sum.inr (0 : Fin 1))
  have hne : i₀ ≠ j₀ := by
    intro hEq
    exact Sum.inl_ne_inr (finSumFinEquiv.injective hEq)
  have h01 := congrFun (congrFun h i₀) j₀
  rw [Matrix.one_apply_ne hne, shiftTMatrix_def] at h01
  simp only [block2x2_def, block2x1_def, block1x2_def, Matrix.of_apply, i₀, j₀,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_eq, Matrix.zero_apply] at h01
  norm_num at h01

/-! ### Dirichlet boundary conditions and `constOneState` witness -/

/-- Dirichlet boundary parameters on $[0, 1]$ with $n = (0, 1, 0)$ and $x(0) = 0$. -/
def dirichletLeftBoundaryParams : BoundaryParams 0 1 0 1 0 1 where
  B := block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)
  BI := IntervalLinfty.const 0 1 0

/-- Projection identity for `dirichletLeftBoundaryParams.B`. -/
theorem dirichletLeftBoundaryParams_B :
    dirichletLeftBoundaryParams.B =
      block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)
        (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) := by
  rw [dirichletLeftBoundaryParams]

/-- Projection identity for `dirichletLeftBoundaryParams.BI`. -/
theorem dirichletLeftBoundaryParams_BI :
    dirichletLeftBoundaryParams.BI = IntervalLinfty.const 0 1 0 := by
  rw [dirichletLeftBoundaryParams]

/-- Admissibility of `dirichletLeftBoundaryParams` ($B_T = I_1$). -/
theorem isAdmissibleBC_dirichletLeft : IsAdmissibleBC 0 1 dirichletLeftBoundaryParams := by
  rw [isAdmissibleBC_iff_det]
  refine ⟨rfl, ?_⟩
  have hBI_zero := integral_const_zero_BI_shiftT dirichletLeftBoundaryParams rfl
  have hBT : boundaryTMatrix 0 1 dirichletLeftBoundaryParams = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [boundaryTMatrix_def, matrixToEuclideanCLM_symm_entry, boundaryTCLM_def, sub_apply,
      ContinuousLinearMap.comp_apply, hBI_zero, zero_apply, sub_zero]
    change (matrixToEuclideanCLM (block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) 0)
      (matrixToEuclideanCLM (block2x1 (shiftTMatrix 1 0 0) (shiftTMatrix 1 0 (1 - 0)))
        (EuclideanSpace.single 0 1))) 0 = 1
    rw [matrixToEuclideanCLM_block2x1_apply, matrixToEuclideanCLM_block1x2_apply,
      matrixToEuclideanCLM_one_apply, matrixToEuclideanCLM_zero_apply, add_zero,
      ← euclidIncl30_single_one, shiftT_apply_split3]
    simp only [smul_zero, add_zero, map_zero]
    change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 = 1
    rw [euclidIncl30_zero_apply]
    simp
  dsimp only
  change (boundaryTMatrix 0 1 dirichletLeftBoundaryParams : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0
  rw [hBT, Matrix.det_one]
  exact one_ne_zero

/-- Extraction of the left boundary trace $x_1(0) = 0$ from
`inPDEDomain dirichletLeftBoundaryParams`. -/
theorem dirichletLeft_evalLeft_eq_zero_of_inPDEDomain
    {x : SobolevState 0 1 0 1 0} (hx : inPDEDomain dirichletLeftBoundaryParams x) :
    IntervalH1.evalLeft x.x1 0 = 0 := by
  rw [inPDEDomain_iff] at hx
  have hBI_zero : (∫ s in (0 : ℝ)..1, dirichletLeftBoundaryParams.BI s (x.allDerivs s)) = 0 := by
    have hcongr : (∫ s in (0 : ℝ)..1, dirichletLeftBoundaryParams.BI s (x.allDerivs s)) =
        ∫ _s in (0 : ℝ)..1, (0 : EuclideanSpace ℝ (Fin 1)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [IntervalLinfty.coeFn_const 0 1
        (0 : EuclideanSpace ℝ (Fin (xdDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1))] with s hs
      rw [dirichletLeftBoundaryParams, hs]
      simp
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hBI_zero] at hx
  have hB : matrixToEuclideanCLM dirichletLeftBoundaryParams.B (SobolevState.boundaryVec x) =
      SobolevState.contTraceAt x 0 := by
    change matrixToEuclideanCLM (block1x2 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) 0)
      (euclidInclLeft (SobolevState.contTraceAt x 0) +
        euclidInclRight (SobolevState.contTraceAt x 1)) = _
    rw [matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_one_apply,
      matrixToEuclideanCLM_zero_apply, add_zero]
  rw [hB, SobolevState.contTraceAt_def] at hx
  have hx2a : IntervalH1.contRep (IntervalH2.lowerOrder x.x2) 0 = 0 := by
    ext i; exact Fin.elim0 i
  have hx2b : IntervalH1.contRep (IntervalH2.derivH1 x.x2) 0 = 0 := by
    ext i; exact Fin.elim0 i
  rw [hx2a, hx2b, map_zero, map_zero, add_zero, add_zero] at hx
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (nsDim 1 0)) ↦ v 0) hx
  change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
    (IntervalH1.contRep x.x1 0)).ofLp 0 = (0 : ℝ) at h0
  rw [euclidIncl30_zero_apply] at h0
  exact h0

/-- Constant-one state $\mathbf{x}(s) \equiv 1 \in W_1^1[0, 1]$ for $n = (0, 1, 0)$. -/
def constOneState : SobolevState 0 1 0 1 0 where
  x0 := 0
  x1 := IntervalH1.ofPrimitive zero_le_one (EuclideanSpace.single 0 1) 0
  x2 := 0

/-- The constant function $\mathbf{x}(s) \equiv 1 \in W_1^1[0, 1]$ violates $x(0) = 0$ and does
not lie in $X$. -/
theorem constOneState_not_in_dirichletLeft_domain :
    ¬ inPDEDomain dirichletLeftBoundaryParams constOneState := by
  intro hx
  have h0 := dirichletLeft_evalLeft_eq_zero_of_inPDEDomain hx
  have h1 : IntervalH1.evalLeft constOneState.x1 0 = 1 := by
    simp [constOneState, IntervalH1.evalLeft_ofPrimitive zero_lt_one]
  linarith

/-- The constant function $1 \in W_1^1[0, 1]$ violates the boundary condition $x(0) = 0$ and
therefore lies outside the range of $\mathcal{T}$ on $L_2[0, 1]$. -/
theorem constOne_not_in_range_piTOp
    (xf : IntervalL2 0 1 (nxDim 0 1 0)) :
    piTOp 0 1 dirichletLeftBoundaryParams xf ≠ SobolevState.toL2 constOneState := by
  intro heq
  let u := (piState 0 1 zero_lt_one dirichletLeftBoundaryParams xf).x1
  have h0 : IntervalH1.evalLeft u 0 = 0 :=
    dirichletLeft_evalLeft_eq_zero_of_inPDEDomain
      (piState_mem_pdeDomain 0 1 zero_lt_one isAdmissibleBC_dirichletLeft xf)
  have hval_eq : IntervalH1.value u = IntervalH1.value constOneState.x1 := by
    have hproj := congrArg IntervalL2.proj31 heq
    rw [← toL2_piState 0 1 zero_lt_one dirichletLeftBoundaryParams xf] at hproj
    change IntervalL2.proj31 (SobolevState.toL2 _) =
      IntervalL2.proj31 (SobolevState.toL2 _) at hproj
    rw [SobolevState.toL2_def, SobolevState.toL2_def, map_add, map_add, map_add, map_add,
      IntervalL2.proj31_incl30, IntervalL2.proj31_incl31, IntervalL2.proj31_incl32,
      IntervalL2.proj31_incl30, IntervalL2.proj31_incl31, IntervalL2.proj31_incl32,
      zero_add, add_zero, zero_add, add_zero] at hproj
    exact hproj
  have hae : (IntervalH1.value u : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[
      volume.restrict (Set.Ioo 0 1)] IntervalH1.contRep constOneState.x1 := by
    rw [hval_eq]
    exact IntervalH1.value_ae_eq_contRep constOneState.x1
  have hcont_eq := IntervalH1.eqOn_contRep_of_ae_eq zero_lt_one u
    (IntervalH1.continuousOn_contRep constOneState.x1) hae (Set.left_mem_Icc.mpr zero_le_one)
  have h1 : IntervalH1.evalLeft constOneState.x1 0 = 1 := by
    simp [constOneState, IntervalH1.evalLeft_ofPrimitive zero_lt_one]
  rw [IntervalH1.evalLeft_def] at h0 h1
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hcont_eq
  linarith

/-! ### Note 5: Section VII.B Dirichlet BCs vs. left Neumann identity -/

/-- State $\mathbf{x}(s) = (s(1 - s), 0) \in W_2^2[0, 1]$ satisfying homogeneous Dirichlet boundary
conditions $x(0) = x(1) = \hat{x}(0) = \hat{x}(1) = 0$ (`rdObserverBoundaryParams`), while
violating $\partial_s x(0) = 0$. -/
def rdObserverMismatchState : SobolevState 0 1 0 0 2 where
  x0 := 0
  x1 := 0
  x2 := IntervalH2.ofPrimitive zero_le_one 0 (EuclideanSpace.single 0 1)
    (IntervalL2.ofContinuousOn (fun _ ↦ EuclideanSpace.single 0 (-2)) continuousOn_const)

/-- The state `rdObserverMismatchState` belongs to the closed-loop reaction-diffusion Dirichlet
domain `inPDEDomain rdObserverBoundaryParams`, yet $\partial_s x(0) = (1, 0) \ne 0$ and the
simplified FTC identity $\partial_s x(1) = \int_0^1 \partial_s^2 x(s)\,ds$ fails. -/
theorem rdObserver_ftc_dirichlet_mismatch :
    inPDEDomain rdObserverBoundaryParams rdObserverMismatchState ∧
      IntervalH2.derivEvalLeft rdObserverMismatchState.x2 ≠ 0 ∧
      IntervalH2.derivEvalRight rdObserverMismatchState.x2 ≠
        ∫ s in (0 : ℝ)..1, IntervalH2.deriv2 rdObserverMismatchState.x2 s := by
  let g : IntervalL2 0 1 2 :=
    IntervalL2.ofContinuousOn (fun _ ↦ EuclideanSpace.single 0 (-2)) continuousOn_const
  have hg_int : ∫ s in (0 : ℝ)..1, g s = EuclideanSpace.single 0 (-2) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, g s =
        ∫ _s in Set.Ioo (0 : ℝ) 1, EuclideanSpace.single (0 : Fin 2) (-2) :=
      integral_congr_ae (IntervalL2.coeFn_ofContinuousOn _ _)
    rw [hcongr, setIntegral_const, Measure.real_def, Real.volume_Ioo]
    simp
  have hx2_l : IntervalH2.evalLeft rdObserverMismatchState.x2 = 0 :=
    IntervalH2.evalLeft_ofPrimitive zero_lt_one _ _ _
  have hdx2_l : IntervalH2.derivEvalLeft rdObserverMismatchState.x2 = EuclideanSpace.single 0 1 :=
    IntervalH2.derivEvalLeft_ofPrimitive zero_lt_one _ _ _
  have hx2_r : IntervalH2.evalRight rdObserverMismatchState.x2 = 0 := by
    dsimp only [rdObserverMismatchState]
    rw [IntervalH2.evalRight_def, IntervalH2.lowerOrder_ofPrimitive,
      IntervalH1.evalRight_eq_evalLeft_add_integral zero_le_one,
      IntervalH1.evalLeft_ofPrimitive zero_lt_one, zero_add, IntervalH1.deriv_ofPrimitive]
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1,
        IntervalH1.value (IntervalH1.ofPrimitive zero_le_one (EuclideanSpace.single 0 1) g) s =
        ∫ s in Set.Ioo (0 : ℝ) 1, EuclideanSpace.single (0 : Fin 2) (1 - 2 * s) := by
      refine integral_congr_ae ?_
      filter_upwards [IntervalH1.value_ofPrimitive_ae zero_le_one (EuclideanSpace.single 0 1) g,
        ae_restrict_mem measurableSet_Ioo] with s hs hmem
      rw [hs, intervalIntegral.integral_of_le hmem.1.le, integral_Ioc_eq_integral_Ioo]
      have hg_s : ∫ θ in Set.Ioo 0 s, g θ =
          ∫ _θ in Set.Ioo 0 s, EuclideanSpace.single (0 : Fin 2) (-2) :=
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Set.Ioo_subset_Ioo le_rfl hmem.2.le) (IntervalL2.coeFn_ofContinuousOn _ _))
      rw [hg_s, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hmem.1.le]
      ext i; fin_cases i
      · simp; ring
      · simp
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp : ∫ s in (0 : ℝ)..1, EuclideanSpace.single (0 : Fin 2) (1 - 2 * s) = 0 := by
      ext i
      have hfn0 : (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 - 2 * s)) =
          fun s ↦ euclidSingleCLM (0 : Fin 2) (1 - 2 * s) := by
        funext s; simp [euclidSingleCLM_apply]
      have hint : IntervalIntegrable (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 - 2 * s))
          volume 0 1 := by
        rw [hfn0]
        exact ((euclidSingleCLM (0 : Fin 2)).continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id'))).intervalIntegrable 0 1
      have hc := ((euclidCoordCLM i).intervalIntegral_comp_comm hint).symm
      rw [PiLp.zero_apply, ← euclidCoordCLM_apply, hc]
      fin_cases i
      · simp_rw [euclidCoordCLM_apply, PiLp.ofLp_single]
        simp only [Fin.zero_eta, Pi.single_eq_same]
        have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
        have hint2 : IntervalIntegrable (fun s : ℝ ↦ 2 * s) volume 0 1 :=
          (continuous_const.mul continuous_id').intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub hint1 hint2,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
        norm_num
      · simp [euclidCoordCLM_apply]
    exact hcomp
  refine ⟨?_, ?_, ?_⟩
  · rw [inPDEDomain_iff]
    have hBI_zero : ∫ s in (0 : ℝ)..1,
        rdObserverBoundaryParams.BI s (rdObserverMismatchState.allDerivs s) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hae : (fun s ↦ rdObserverBoundaryParams.BI s (rdObserverMismatchState.allDerivs s)) =ᵐ[
          volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 4)) := by
        filter_upwards [IntervalLinfty.coeFn_const 0 1
          (0 : EuclideanSpace ℝ (Fin (xdDim 0 0 2)) →L[ℝ] EuclideanSpace ℝ (Fin 4))] with s hs
        rw [rdObserverBoundaryParams_BI, hs]
        simp
      rw [integral_congr_ae hae, integral_zero]
    rw [hBI_zero, rdObserverBoundaryParams_B, rdObserverB_def, SobolevState.boundaryVec_def]
    change matrixToEuclideanCLM (block2x2
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
        (0 : Matrix (Fin 2) (Fin (nsDim 0 2)) ℝ)
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)))
      (euclidInclLeft (SobolevState.contTraceAt rdObserverMismatchState 0) +
        euclidInclRight (SobolevState.contTraceAt rdObserverMismatchState 1)) = 0
    simp only [matrixToEuclideanCLM_block2x2_apply, matrixToEuclideanCLM_zero_apply,
      add_zero, zero_add]
    have hl0 : matrixToEuclideanCLM
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (SobolevState.contTraceAt rdObserverMismatchState 0) = 0 := by
      have hx1 : IntervalH1.contRep rdObserverMismatchState.x1 0 = 0 := by
        ext i; exact Fin.elim0 i
      have hx2a : IntervalH1.contRep (IntervalH2.lowerOrder rdObserverMismatchState.x2) 0 = 0 := by
        rw [← IntervalH1.evalLeft_def, ← IntervalH2.evalLeft_def]
        exact hx2_l
      have hvec : SobolevState.contTraceAt rdObserverMismatchState 0 =
          euclidInclLeft (m₁ := 0 + 2) (m₂ := 2) 0 +
          euclidInclRight (IntervalH1.contRep
            (IntervalH2.derivH1 rdObserverMismatchState.x2) 0) := by
        rw [SobolevState.contTraceAt_def, hx1, hx2a, map_zero, map_zero, euclidIncl32_def,
          map_zero]
        ext k; simp
      rw [hvec, matrixToEuclideanCLM_block1x2_apply, map_zero, matrixToEuclideanCLM_zero_apply,
        add_zero]
    have hr0 : matrixToEuclideanCLM
        (block1x2 (1 : Matrix (Fin 2) (Fin (0 + 2)) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ))
        (SobolevState.contTraceAt rdObserverMismatchState 1) = 0 := by
      have hx1 : IntervalH1.contRep rdObserverMismatchState.x1 1 = 0 := by
        ext i; exact Fin.elim0 i
      have hx2a : IntervalH1.contRep (IntervalH2.lowerOrder rdObserverMismatchState.x2) 1 = 0 := by
        rw [← IntervalH1.evalRight_def, ← IntervalH2.evalRight_def]
        exact hx2_r
      have hvec : SobolevState.contTraceAt rdObserverMismatchState 1 =
          euclidInclLeft (m₁ := 0 + 2) (m₂ := 2) 0 +
          euclidInclRight (IntervalH1.contRep
            (IntervalH2.derivH1 rdObserverMismatchState.x2) 1) := by
        rw [SobolevState.contTraceAt_def, hx1, hx2a, map_zero, map_zero, euclidIncl32_def,
          map_zero]
        ext k; simp
      rw [hvec, matrixToEuclideanCLM_block1x2_apply, map_zero, matrixToEuclideanCLM_zero_apply,
        add_zero]
    rw [hl0, hr0, map_zero, map_zero, add_zero]
  · intro h0
    rw [hdx2_l] at h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp at hc
  · rw [IntervalH2.derivEvalRight_def, IntervalH1.evalRight_eq_evalLeft_add_integral zero_le_one,
      ← IntervalH2.derivEvalLeft_def, IntervalH2.deriv_derivH1, hdx2_l,
      show IntervalH2.deriv2 rdObserverMismatchState.x2 = g from
        IntervalH2.deriv2_ofPrimitive zero_le_one _ _ _, hg_int]
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp at hc

end Papers.arxiv_2212_08119
