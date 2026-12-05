module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/


public import Papers.arxiv_2212_08119.StabilityCounterexamples
import Papers.arxiv_2212_08119.McKendrickKernels
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formalization Note 3 LPI Verification: Exponential $L_2$-Decay Operator Identity

This module establishes the boundary admissibility, operator identities, and Lyapunov LPI
hypotheses for the hyperbolic PDE $\dot{x}(t, s) = 2s\,\partial_s x(t, s)$ on $[0, 1]$ with
$n = (0, 1, 0)$ and $x(t, 1) = 0$:

- Boundary admissibility ($\det(B_T) = 1 \ne 0$) and injectivity of $\mathcal{T}$;
- Exact Lyapunov identity
  $H = -(\mathcal{T}^* R \mathcal{A} + \mathcal{A}^* R \mathcal{T}) =
  2\mathcal{T}^*\mathcal{T} = \mathcal{P}_{\{0, 2\theta, 2s\}} \in [\Pi_3]_{1, 1}^+$
  for $R = I$ ($\alpha = 1$, $\delta = 2$);
- Full instantiation of `lpi_stability_L2` proving exponential $L_2$-decay of all
  classical solutions (`expGrowth_lpi_L2_decay`).

The companion module `GrowthCounterexample.lean` constructs an explicit trajectory solving this
PDE whose Sobolev $H$-norm blows up exponentially, completing Note 3 in
`Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`).

## Main declarations

- `expGrowthBoundaryParams`, `expGrowthBoundaryParams_B`, `expGrowthBoundaryParams_BI`,
  `isAdmissibleBC_expGrowth`, `expGrowthDynamicsParams`, `expGrowth_piTOp_injective`,
  `expGrowth_pdeRHS_ae`.
- `expGrowthH1`, `expGrowthH2`, `isSeparableKernel_expGrowthH1`, `isSeparableKernel_expGrowthH2`,
  `expGrowth_H_eq_two_TT`, `expGrowth_H_eq_threePIOp`, `expGrowth_H_posDef`.
- `expGrowth_lpi_L2_decay`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section VI (`\label{sec:stab_pde}`, Definition 6; `\label{thm:LPI_stability}`, Theorem 6).

## Formalization notes

Operator setup and LPI verification for the Sobolev $H$-norm counterexample in Note 3 of
`Papers/arxiv_2212_08119/README.md` (`## Formalization Notes`; continued in
`GrowthCounterexample.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory

/-! ### PDE parameters and explicit $\mathcal{T}, \mathcal{A}$ formulas -/

/-- Boundary parameters on $[0, 1]$ with $n = (0, 1, 0)$ encoding $x(t, 1) = 0$. -/
def expGrowthBoundaryParams : BoundaryParams 0 1 0 1 0 1 where
  B := block1x2 (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)
    (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)
  BI := IntervalLinfty.const 0 1 0

/-- Projection identity for `expGrowthBoundaryParams.B`. -/
theorem expGrowthBoundaryParams_B :
    expGrowthBoundaryParams.B =
      block1x2 (0 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ)
        (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ) := by
  rw [expGrowthBoundaryParams]

/-- Projection identity for `expGrowthBoundaryParams.BI`. -/
theorem expGrowthBoundaryParams_BI :
    expGrowthBoundaryParams.BI = IntervalLinfty.const 0 1 0 := by
  rw [expGrowthBoundaryParams]

/-- Admissibility of `expGrowthBoundaryParams` ($B_T = I_1$, $\det B_T = 1 \ne 0$). -/
theorem isAdmissibleBC_expGrowth : IsAdmissibleBC 0 1 expGrowthBoundaryParams := by
  rw [isAdmissibleBC_iff_det]
  refine ⟨rfl, ?_⟩
  have hBI_zero := integral_const_zero_BI_shiftT expGrowthBoundaryParams rfl
  have hBT : boundaryTMatrix 0 1 expGrowthBoundaryParams = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [boundaryTMatrix_def, matrixToEuclideanCLM_symm_entry, boundaryTCLM_def, sub_apply,
      ContinuousLinearMap.comp_apply, hBI_zero, zero_apply, sub_zero]
    change (matrixToEuclideanCLM (block1x2 0 (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ))
      (matrixToEuclideanCLM (block2x1 (shiftTMatrix 1 0 0) (shiftTMatrix 1 0 (1 - 0)))
        (EuclideanSpace.single 0 1))) 0 = 1
    rw [matrixToEuclideanCLM_block2x1_apply, matrixToEuclideanCLM_block1x2_apply,
      matrixToEuclideanCLM_zero_apply, matrixToEuclideanCLM_one_apply, zero_add,
      ← euclidIncl30_single_one, shiftT_apply_split3]
    simp only [smul_zero, add_zero, map_zero]
    change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).ofLp 0 = 1
    rw [euclidIncl30_zero_apply]
    simp
  dsimp only
  change (boundaryTMatrix 0 1 expGrowthBoundaryParams : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0
  rw [hBT, Matrix.det_one]
  exact one_ne_zero

private lemma expGrowth_evalRight_eq_zero_of_inPDEDomain
    {x : SobolevState 0 1 0 1 0} (hx : inPDEDomain expGrowthBoundaryParams x) :
    IntervalH1.evalRight x.x1 = 0 := by
  rw [inPDEDomain_iff] at hx
  have hBI_zero :
      (∫ s in (0 : ℝ)..1, expGrowthBoundaryParams.BI s (x.allDerivs s)) = 0 := by
    have hcongr : (∫ s in (0 : ℝ)..1, expGrowthBoundaryParams.BI s (x.allDerivs s)) =
        ∫ _s in (0 : ℝ)..1, (0 : EuclideanSpace ℝ (Fin 1)) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [IntervalLinfty.coeFn_const 0 1
        (0 : EuclideanSpace ℝ (Fin (xdDim 0 1 0)) →L[ℝ] EuclideanSpace ℝ (Fin 1))] with s hs
      rw [expGrowthBoundaryParams_BI, hs]
      simp
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hBI_zero, expGrowthBoundaryParams_B, SobolevState.boundaryVec_def,
    matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply,
    matrixToEuclideanCLM_one_apply, zero_add, SobolevState.contTraceAt_def] at hx
  have hx2a : IntervalH1.contRep (IntervalH2.lowerOrder x.x2) 1 = 0 := by
    ext i; exact Fin.elim0 i
  have hx2b : IntervalH1.contRep (IntervalH2.derivH1 x.x2) 1 = 0 := by
    ext i; exact Fin.elim0 i
  rw [hx2a, hx2b, map_zero, map_zero, add_zero, add_zero] at hx
  ext i; fin_cases i
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (nsDim 1 0)) ↦ v 0) hx
  change (euclidIncl30 (m₀ := 1) (m₁ := 0) (m₂ := 0)
    (IntervalH1.contRep x.x1 1)).ofLp 0 = (0 : ℝ) at h0
  rw [euclidIncl30_zero_apply] at h0
  simpa [IntervalH1.evalRight_def] using h0

private def expGrowthA0Matrix (s : ℝ) :
    Matrix (Fin (nxDim 0 1 0)) (Fin (xdDim 0 1 0)) ℝ :=
  block1x2 (0 : Matrix (Fin 1) (Fin (nxDim 0 1 0)) ℝ)
    ((2 * s) • (1 : Matrix (Fin 1) (Fin (nsDim 1 0)) ℝ))

private lemma expGrowthA0Matrix_continuous :
    Continuous (fun s ↦ matrixToEuclideanCLM (expGrowthA0Matrix s)) := by
  refine (matrixToEuclideanCLM.toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  rcases finSumFinEquiv.surjective j with ⟨j1 | j2, rfl⟩
  · simp only [expGrowthA0Matrix, block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Matrix.zero_apply]
    exact continuous_const
  · simp only [expGrowthA0Matrix, block1x2_def, Matrix.of_apply, Equiv.symm_apply_apply,
      Sum.elim_inr, Matrix.smul_apply, smul_eq_mul]
    exact (continuous_const.mul continuous_id').mul continuous_const

/-- Dynamics parameters on $[0, 1]$ with $n = (0, 1, 0)$ for the PDE
$\dot{x}(t, s) = 2s\,\partial_s x(t, s)$. -/
def expGrowthDynamicsParams : PDEDynamicsParams 0 1 0 1 0 where
  A0 := IntervalLinfty.ofContinuousOn (a := 0) (b := 1)
    (fun s ↦ matrixToEuclideanCLM (expGrowthA0Matrix s))
    expGrowthA0Matrix_continuous.continuousOn
  A1 := 0
  A2 := 0

private lemma expGrowthDynamicsParams_A0 :
    expGrowthDynamicsParams.A0 =
      IntervalLinfty.ofContinuousOn (a := 0) (b := 1)
        (fun s ↦ matrixToEuclideanCLM (expGrowthA0Matrix s))
        expGrowthA0Matrix_continuous.continuousOn := by
  rw [expGrowthDynamicsParams]

/-- Projection identity for `expGrowthDynamicsParams.A1`. -/
theorem expGrowthDynamicsParams_A1 : expGrowthDynamicsParams.A1 = 0 := by
  rw [expGrowthDynamicsParams]

/-- Projection identity for `expGrowthDynamicsParams.A2`. -/
theorem expGrowthDynamicsParams_A2 : expGrowthDynamicsParams.A2 = 0 := by
  rw [expGrowthDynamicsParams]

private lemma proj31_010_exp (v : IntervalL2 0 1 1) :
    IntervalL2.proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) v = v := by
  apply Lp.ext_iff.mpr
  filter_upwards [IntervalL2.coeFn_proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) v] with s hs
  rw [hs]
  ext i; fin_cases i
  change euclidProj31 (m₀ := 0) (m₁ := 1) (m₂ := 0) (v s) 0 = (v s) 0
  rw [euclidProj31_apply]
  rfl

private lemma expGrowth_coeFn_piTOp (xf : IntervalL2 0 1 1) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      piTOp 0 1 expGrowthBoundaryParams xf s 0 = -(∫ θ in Set.Ioo s 1, xf θ 0) := by
  let y := piState 0 1 zero_lt_one expGrowthBoundaryParams xf
  have hy_dom : inPDEDomain expGrowthBoundaryParams y :=
    piState_mem_pdeDomain 0 1 zero_lt_one isAdmissibleBC_expGrowth xf
  have hy_r : IntervalH1.evalRight y.x1 = 0 :=
    expGrowth_evalRight_eq_zero_of_inPDEDomain hy_dom
  have hy_val : IntervalH1.value y.x1 = piTOp 0 1 expGrowthBoundaryParams xf := by
    have hto : SobolevState.toL2 y = piTOp 0 1 expGrowthBoundaryParams xf :=
      toL2_piState 0 1 zero_lt_one expGrowthBoundaryParams xf
    have hp := congrArg (IntervalL2.proj31 (m₀ := 0) (m₁ := 1) (m₂ := 0)) hto
    rw [SobolevState.toL2_def, map_add, map_add, IntervalL2.proj31_incl30,
      IntervalL2.proj31_incl31, IntervalL2.proj31_incl32, zero_add, add_zero,
      proj31_010_exp] at hp
    exact hp
  have hy_deriv : IntervalH1.deriv y.x1 = xf := by
    dsimp only [y]
    rw [piState_def]
    dsimp only
    rw [IntervalH1.deriv_ofPrimitive, proj31_010_exp]
  have hy_l : IntervalH1.evalLeft y.x1 = -(∫ θ in (0 : ℝ)..1, xf θ) := by
    have hev := IntervalH1.evalRight_eq_evalLeft_add_integral zero_le_one y.x1
    rw [hy_r, hy_deriv] at hev
    exact eq_neg_of_add_eq_zero_left hev.symm
  have hint01 : IntervalIntegrable xf volume 0 1 := IntervalL2.intervalIntegrable zero_le_one xf
  have hint01_c : IntervalIntegrable (fun θ ↦ xf θ 0) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (scalar_lp_coord0_integrable xf)
  filter_upwards [IntervalH1.value_ae_eq_taylor zero_le_one y.x1,
    ae_restrict_mem measurableSet_Ioo] with s hs hmem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hs
  rw [hy_val, hy_l, hy_deriv] at h0
  change piTOp 0 1 expGrowthBoundaryParams xf s 0 =
    (-(∫ θ in (0 : ℝ)..1, xf θ) + ∫ θ in (0 : ℝ)..s, xf θ) 0 at h0
  rw [PiLp.add_apply, PiLp.neg_apply] at h0
  have hint0s : IntervalIntegrable xf volume 0 s :=
    hint01.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hmem.1.le]
      exact Set.Icc_subset_Icc le_rfl hmem.2.le)
  have hc01 := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint01).symm
  have hc0s := ((euclidCoordCLM 0).intervalIntegral_comp_comm hint0s).symm
  simp_rw [euclidCoordCLM_apply] at hc01 hc0s
  rw [hc01, hc0s] at h0
  have h0s_c : IntervalIntegrable (fun θ ↦ xf θ 0) volume 0 s :=
    hint01_c.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hmem.1.le]
      exact Set.Icc_subset_Icc le_rfl hmem.2.le)
  have hs1_c : IntervalIntegrable (fun θ ↦ xf θ 0) volume s 1 :=
    hint01_c.mono_set (by
      rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hmem.2.le]
      exact Set.Icc_subset_Icc hmem.1.le le_rfl)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0s_c hs1_c
  rw [h0, ← hadd, intervalIntegral.integral_of_le hmem.2.le, integral_Ioc_eq_integral_Ioo]
  ring

/-- Injectivity of `piTOp 0 1 expGrowthBoundaryParams` on $L_2[0, 1]$. -/
theorem expGrowth_piTOp_injective {xf : IntervalL2 0 1 1}
    (h : piTOp 0 1 expGrowthBoundaryParams xf = 0) : xf = 0 := by
  let y := piState 0 1 zero_lt_one expGrowthBoundaryParams xf
  have hy_val : IntervalH1.value y.x1 = 0 := by
    have h2 : SobolevState.toL2 y = 0 := by
      rw [toL2_piState 0 1 zero_lt_one expGrowthBoundaryParams xf, h]
    have hproj := congrArg IntervalL2.proj31 h2
    simpa only [y, SobolevState.toL2_def, map_add, IntervalL2.proj31_incl30,
      IntervalL2.proj31_incl31, IntervalL2.proj31_incl32, zero_add, add_zero, map_zero] using hproj
  have hy_x1 : y.x1 = 0 := by
    apply PiLp.ext
    intro i; fin_cases i
    apply TauCeti.W1p.ext_value
    have hae : (TauCeti.W1p.value (y.x1 0) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
      have hcoord := IntervalH1.coeFn_value_coord y.x1 0
      rw [hy_val] at hcoord
      filter_upwards [hcoord.symm, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))] with s hs hzs
      rw [hs, hzs]
      rfl
    have hv : TauCeti.W1p.value (y.x1 0) = 0 :=
      Lp.ext_iff.mpr (hae.trans (Lp.coeFn_zero ℝ 2 _).symm)
    have hz : TauCeti.W1p.value (0 : ScalarH1 0 1) = 0 := by
      simpa only [← TauCeti.W1p.valueL_apply] using
        map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := openInterval 0 1) (p := 2))
    change TauCeti.W1p.value (y.x1 0) = TauCeti.W1p.value 0
    rw [hz]
    exact hv
  have hy_x0 : y.x0 = 0 := by
    apply Lp.ext_iff.mpr
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 0)) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1))] with s hs
    rw [hs]; ext i; exact Fin.elim0 i
  have hy_x2 : y.x2 = 0 := by
    apply PiLp.ext; intro i; exact Fin.elim0 i
  have hy_diff : SobolevState.diffOp y = 0 := by
    rw [SobolevState.diffOp_def, hy_x0, hy_x1, hy_x2, IntervalH1.deriv_zero,
      IntervalH2.deriv2_zero]
    simp only [map_zero, add_zero]
  rw [← diffOp_piState 0 1 zero_lt_one expGrowthBoundaryParams xf]
  exact hy_diff

/-- Almost-everywhere evaluation of `pdeRHS expGrowthDynamicsParams y` on $(0, 1)$. -/
theorem expGrowth_pdeRHS_ae (y : SobolevState 0 1 0 1 0) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      pdeRHS expGrowthDynamicsParams y s 0 = (2 * s) * (IntervalH1.deriv y.x1 s 0) := by
  rw [pdeRHS_def, expGrowthDynamicsParams_A0, expGrowthDynamicsParams_A1,
    expGrowthDynamicsParams_A2, threePIOp_zero_kernels]
  let A0Fun := IntervalLinfty.ofContinuousOn (a := 0) (b := 1)
    (fun s ↦ matrixToEuclideanCLM (expGrowthA0Matrix s))
    expGrowthA0Matrix_continuous.continuousOn
  let d0 : IntervalL2 0 1 (nsDim 1 0) :=
    IntervalL2.incl30 (IntervalH1.deriv y.x1) +
      IntervalL2.incl31 (IntervalH2.deriv y.x2) +
      IntervalL2.incl32 (IntervalH2.deriv2 y.x2)
  filter_upwards [IntervalLinfty.coeFn_mulCLM A0Fun (SobolevState.allDerivs y),
    IntervalLinfty.coeFn_ofContinuousOn (a := 0) (b := 1)
      (fun s ↦ matrixToEuclideanCLM (expGrowthA0Matrix s))
      expGrowthA0Matrix_continuous.continuousOn,
    IntervalL2.coeFn_inclLeft (SobolevState.toL2 y),
    IntervalL2.coeFn_inclRight d0,
    Lp.coeFn_add (IntervalL2.inclLeft (SobolevState.toL2 y)) _,
    Lp.coeFn_add (IntervalL2.incl30 (IntervalH1.deriv y.x1))
      (IntervalL2.incl31 (IntervalH2.deriv y.x2)),
    Lp.coeFn_add
      (IntervalL2.incl30 (IntervalH1.deriv y.x1) + IntervalL2.incl31 (IntervalH2.deriv y.x2))
      (IntervalL2.incl32 (IntervalH2.deriv2 y.x2)),
    IntervalL2.coeFn_incl30 (IntervalH1.deriv y.x1),
    IntervalL2.coeFn_incl31 (IntervalH2.deriv y.x2),
    IntervalL2.coeFn_incl32 (IntervalH2.deriv2 y.x2)] with
    s hmul hA0 hil hir hadd1 hadd2 hadd3 hi0 hi1 hi2
  have hall_s : SobolevState.allDerivs y s =
      euclidInclLeft (SobolevState.toL2 y s) + euclidInclRight (IntervalH1.deriv y.x1 s) := by
    rw [SobolevState.allDerivs_def, hadd1, Pi.add_apply, hil, hir]
    congr 1
    rw [hadd3, Pi.add_apply, hadd2, Pi.add_apply, hi0, hi1, hi2]
    have hx2a : IntervalH2.deriv y.x2 s = 0 := by ext i; exact Fin.elim0 i
    have hx2b : IntervalH2.deriv2 y.x2 s = 0 := by ext i; exact Fin.elim0 i
    rw [hx2a, hx2b, map_zero, map_zero]
    simp only [add_zero]
    congr 1
    ext i; rw [Fin.eq_zero i]
    exact euclidIncl30_zero_apply _
  change (IntervalLinfty.mulCLM A0Fun (SobolevState.allDerivs y) s).ofLp 0 = _
  rw [hmul, hA0, hall_s]
  dsimp only [expGrowthA0Matrix]
  rw [matrixToEuclideanCLM_block1x2_apply, matrixToEuclideanCLM_zero_apply, zero_add]
  simp only [matrixToEuclideanCLM_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply,
    smul_eq_mul]
  have hj0 : ∀ j : Fin (nsDim 1 0), j = 0 := fun j ↦ by fin_cases j; rfl
  rw [Finset.sum_eq_single (0 : Fin (nsDim 1 0)) (fun j _ hj ↦ absurd (hj0 j) hj)
    (fun h ↦ absurd (Finset.mem_univ 0) h)]
  change (2 * s * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0) * (IntervalH1.deriv y.x1 s).ofLp 0 = _
  simp

private lemma expGrowth_coeFn_piAOp (xf : IntervalL2 0 1 1) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams xf s 0 =
        (2 * s) * (xf s 0) := by
  let y := piState 0 1 zero_lt_one expGrowthBoundaryParams xf
  have hy_deriv : IntervalH1.deriv y.x1 = xf := by
    dsimp only [y]
    rw [piState_def]
    dsimp only
    rw [IntervalH1.deriv_ofPrimitive, proj31_010_exp]
  have h := expGrowth_pdeRHS_ae y
  rwa [pdeRHS_piState_eq_piAOp 0 1 zero_lt_one expGrowthBoundaryParams
    expGrowthDynamicsParams xf, hy_deriv] at h

/-! ### Lyapunov operator identity $H = 2\mathcal{T}^*\mathcal{T}$ -/

private def hOneMat (_s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 : Matrix (Fin 1) (Fin 1) ℝ)

private def hTwoVarMat (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (2 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma hTwoVarMat_cont : ContinuousOn hTwoVarMat (Set.Icc 0 1) :=
  ((continuous_const.mul continuous_id').smul continuous_const).continuousOn

/-- Lower Volterra kernel $H_1(s, \theta) = 2\theta$ of $H = \mathcal{P}_{\{0, 2\theta, 2s\}}$. -/
def expGrowthH1 : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (fun s θ ↦ hOneMat s * hTwoVarMat θ)
    (continuousOn_matrix_prod hOneMat hTwoVarMat continuousOn_const hTwoVarMat_cont)

/-- Upper Volterra kernel $H_2(s, \theta) = 2s$ of $H = \mathcal{P}_{\{0, 2\theta, 2s\}}$. -/
def expGrowthH2 : IntervalLinfty2 0 1 1 1 :=
  IntervalLinfty2.ofContinuousOn (fun s θ ↦ hTwoVarMat s * hOneMat θ)
    (continuousOn_matrix_prod hTwoVarMat hOneMat hTwoVarMat_cont continuousOn_const)

/-- Separability of `expGrowthH1`. -/
theorem isSeparableKernel_expGrowthH1 : IsSeparableKernel expGrowthH1 :=
  isSeparableKernel_prodContinuousOn hOneMat hTwoVarMat continuousOn_const hTwoVarMat_cont

/-- Separability of `expGrowthH2`. -/
theorem isSeparableKernel_expGrowthH2 : IsSeparableKernel expGrowthH2 :=
  isSeparableKernel_prodContinuousOn hTwoVarMat hOneMat hTwoVarMat_cont continuousOn_const

private lemma coeFn_expGrowthH1 :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        expGrowthH1 (s, θ) =
          (2 * θ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  refine Measure.ae_ae_of_ae_prod
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (p := fun z : ℝ × ℝ ↦ expGrowthH1 z =
      (2 * z.2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ?_
  filter_upwards [IntervalLinfty2.coeFn_ofContinuousOn (fun s θ ↦ hOneMat s * hTwoVarMat θ)
    (continuousOn_matrix_prod hOneMat hTwoVarMat continuousOn_const hTwoVarMat_cont)] with z hz
  dsimp only [expGrowthH1]
  rw [hz]
  apply ContinuousLinearMap.ext
  intro v; ext i; fin_cases i
  simp [hOneMat, hTwoVarMat, map_smul]

private lemma coeFn_expGrowthH2 :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        expGrowthH2 (s, θ) =
          (2 * s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  refine Measure.ae_ae_of_ae_prod
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (ν := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (p := fun z : ℝ × ℝ ↦ expGrowthH2 z =
      (2 * z.1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) ?_
  filter_upwards [IntervalLinfty2.coeFn_ofContinuousOn (fun s θ ↦ hTwoVarMat s * hOneMat θ)
    (continuousOn_matrix_prod hTwoVarMat hOneMat hTwoVarMat_cont continuousOn_const)] with z hz
  dsimp only [expGrowthH2]
  rw [hz]
  apply ContinuousLinearMap.ext
  intro v; ext i; fin_cases i
  simp [hOneMat, hTwoVarMat, map_smul]

private lemma integrable_prod_min (xf yf : IntervalL2 0 1 1) :
    Integrable (fun p : ℝ × ℝ ↦ (2 * min p.1 p.2) * (yf p.1 0 * xf p.2 0))
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ yf p.1 0 * xf p.2 0) (μ.prod μ) :=
    (scalar_lp_coord0_integrable yf).mul_prod (scalar_lp_coord0_integrable xf)
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (2 * min p.1 p.2) * (yf p.1 0 * xf p.2 0)) (μ.prod μ) :=
    (continuous_const.mul (continuous_fst.min continuous_snd)).aestronglyMeasurable.mul
      ((aesm_coord0 yf).comp_fst.mul (aesm_coord0 xf).comp_snd)
  have hmem_fst : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; have heq : {p : ℝ × ℝ | p.1 ∉ Set.Ioo (0 : ℝ) 1} =
      (Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by ext p; simp
    rw [heq, Measure.prod_prod]; simp [μ]
  have hmem_snd : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; have heq : {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} =
      Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ := by ext p; simp
    rw [heq, Measure.prod_prod]; simp [μ]
  refine (hint_prod.norm.const_mul 2).mono' hmeas ?_
  filter_upwards [hmem_fst, hmem_snd] with p hp1 hp2
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hmin0 : 0 ≤ min p.1 p.2 := le_min hp1.1.le hp2.1.le
  have hmin1 : min p.1 p.2 ≤ 1 := min_le_of_left_le hp1.2.le
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma expGrowth_inner_H_eq_prod (xf yf : IntervalL2 0 1 1) :
    inner ℝ yf
      (-((piTOp 0 1 expGrowthBoundaryParams).adjoint.comp
          ((ContinuousLinearMap.id ℝ _).comp
            (piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams)) +
        (piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams).adjoint.comp
          ((ContinuousLinearMap.id ℝ _).comp (piTOp 0 1 expGrowthBoundaryParams))) xf) =
      ∫ p : ℝ × ℝ, (2 * min p.1 p.2) * (yf p.1 0 * xf p.2 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let T := piTOp 0 1 expGrowthBoundaryParams
  let A := piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hLHS : inner ℝ yf
      (-(T.adjoint.comp ((ContinuousLinearMap.id ℝ _).comp A) +
          A.adjoint.comp ((ContinuousLinearMap.id ℝ _).comp T)) xf) =
      -(inner ℝ (T yf) (A xf) + inner ℝ (A yf) (T xf)) := by
    change inner ℝ yf (-(T.adjoint (A xf) + A.adjoint (T xf))) = _
    rw [inner_neg_right, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hLHS]
  have hS_lt : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hS_gt : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  let baseFn : ℝ × ℝ → ℝ := fun p ↦ (2 * min p.1 p.2) * (yf p.1 0 * xf p.2 0)
  have hint_base : Integrable baseFn (μ.prod μ) := integrable_prod_min xf yf
  let K1 : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator baseFn
  let K2 : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.1 < p.2}.indicator baseFn
  have hint_K1 : Integrable K1 (μ.prod μ) := hint_base.indicator hS_lt
  have hint_K2 : Integrable K2 (μ.prod μ) := hint_base.indicator hS_gt
  have hTA_eq : -inner ℝ (T yf) (A xf) = ∫ p : ℝ × ℝ, K1 p ∂(μ.prod μ) := by
    rw [scalar_interval_inner zero_le_one]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, T yf s 0 * A xf s 0 =
        -∫ s in Set.Ioo (0 : ℝ) 1, (2 * s * xf s 0) * ∫ θ in Set.Ioo s 1, yf θ 0 := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [expGrowth_coeFn_piTOp yf, expGrowth_coeFn_piAOp xf] with s hT hA
      rw [hT, hA]
      ring
    have hslice : ∀ᵐ θ ∂μ,
        ∫ s in Set.Ioo (0 : ℝ) 1, K1 (s, θ) =
          (2 * θ * xf θ 0) * ∫ s in Set.Ioo θ 1, yf s 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hfn : (fun s ↦ K1 (s, θ)) =
          (Set.Ioi θ).indicator (fun s ↦ (2 * θ * xf θ 0) * yf s 0) := by
        funext s
        by_cases hlt : θ < s
        · have hmin : min s θ = θ := min_eq_right hlt.le
          simp only [K1, baseFn, Set.indicator_of_mem (show (s, θ) ∈ {p : ℝ × ℝ | p.2 < p.1}
            from hlt), hmin, Set.mem_Ioi.mpr hlt, Set.indicator_of_mem]
          ring
        · simp [K1, hlt]
      rw [hfn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Set.Ioi θ ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo θ 1 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans hθ.1 h1, h2⟩⟩
      rw [hinter, integral_const_mul]
    rw [hcongr, neg_neg, MeasureTheory.integral_prod_symm _ hint_K1]
    exact (integral_congr_ae hslice).symm
  have hAT_eq : -inner ℝ (A yf) (T xf) = ∫ p : ℝ × ℝ, K2 p ∂(μ.prod μ) := by
    rw [scalar_interval_inner zero_le_one]
    have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, A yf s 0 * T xf s 0 =
        -∫ s in Set.Ioo (0 : ℝ) 1, (2 * s * yf s 0) * ∫ θ in Set.Ioo s 1, xf θ 0 := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [expGrowth_coeFn_piAOp yf, expGrowth_coeFn_piTOp xf] with s hA hT
      rw [hA, hT]
      ring
    have hslice : ∀ᵐ s ∂μ,
        ∫ θ in Set.Ioo (0 : ℝ) 1, K2 (s, θ) =
          (2 * s * yf s 0) * ∫ θ in Set.Ioo s 1, xf θ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hfn : (fun θ ↦ K2 (s, θ)) =
          (Set.Ioi s).indicator (fun θ ↦ (2 * s * yf s 0) * xf θ 0) := by
        funext θ
        by_cases hlt : s < θ
        · have hmin : min s θ = s := min_eq_left hlt.le
          simp only [K2, baseFn, Set.indicator_of_mem (show (s, θ) ∈ {p : ℝ × ℝ | p.1 < p.2}
            from hlt), hmin, Set.mem_Ioi.mpr hlt, Set.indicator_of_mem]
          ring
        · simp [K2, hlt]
      rw [hfn, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Set.Ioi s ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo s 1 := by
        ext θ; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_trans hs.1 h1, h2⟩⟩
      rw [hinter, integral_const_mul]
    rw [hcongr, neg_neg, MeasureTheory.integral_prod _ hint_K2]
    exact (integral_congr_ae hslice).symm
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa [ne_eq, not_not] using ae_prod_diag_null μ)
  have hae : (fun p : ℝ × ℝ ↦ K1 p + K2 p) =ᵐ[μ.prod μ] baseFn := by
    filter_upwards [hdiag] with p hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [K1, K2, hlt, hlt.not_gt]
    · simp [K1, K2, hgt, hgt.not_gt]
  rw [neg_add, add_comm (-inner ℝ (T yf) (A xf)), hAT_eq, hTA_eq, add_comm,
    ← integral_add hint_K1 hint_K2, integral_congr_ae hae]

private lemma expGrowth_two_TT_inner_eq_prod (xf yf : IntervalL2 0 1 1) :
    2 * inner ℝ (piTOp 0 1 expGrowthBoundaryParams yf)
        (piTOp 0 1 expGrowthBoundaryParams xf) =
      ∫ p : ℝ × ℝ, (2 * min p.1 p.2) * (yf p.1 0 * xf p.2 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let T := piTOp 0 1 expGrowthBoundaryParams
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ yf p.1 0 * xf p.2 0) (μ.prod μ) :=
    (scalar_lp_coord0_integrable yf).mul_prod (scalar_lp_coord0_integrable xf)
  rw [scalar_interval_inner zero_le_one]
  have hcongr : ∫ β in Set.Ioo (0 : ℝ) 1, T yf β 0 * T xf β 0 =
      ∫ β in Set.Ioo (0 : ℝ) 1,
        (∫ s in Set.Ioo (0 : ℝ) 1, (Set.Ioi β).indicator (fun s ↦ yf s 0) s) *
          (∫ θ in Set.Ioo (0 : ℝ) 1, (Set.Ioi β).indicator (fun θ ↦ xf θ 0) θ) := by
    refine integral_congr_ae ?_
    filter_upwards [expGrowth_coeFn_piTOp yf, expGrowth_coeFn_piTOp xf,
      ae_restrict_mem measurableSet_Ioo] with β h1 h2 hβ
    have hsp : ∀ (g : IntervalL2 0 1 1),
        ∫ s in Set.Ioo (0 : ℝ) 1, (Set.Ioi β).indicator (fun s ↦ g s 0) s =
          ∫ s in Set.Ioo β 1, g s 0 := by
      intro g
      rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Set.Ioi β ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo β 1 := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
        exact ⟨fun ⟨ha, _, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, lt_trans hβ.1 ha, hb⟩⟩
      rw [hinter]
    rw [h1, h2, hsp yf, hsp xf, neg_mul_neg]
  rw [hcongr, ← integral_const_mul]
  have hprod_mul : ∫ β in Set.Ioo (0 : ℝ) 1, 2 *
      ((∫ s in Set.Ioo (0 : ℝ) 1, (Set.Ioi β).indicator (fun s ↦ yf s 0) s) *
        (∫ θ in Set.Ioo (0 : ℝ) 1, (Set.Ioi β).indicator (fun θ ↦ xf θ 0) θ)) =
      ∫ β in Set.Ioo (0 : ℝ) 1, ∫ p : ℝ × ℝ,
        ({q : ℝ × ℝ | β < q.1 ∧ β < q.2}.indicator (fun p ↦ 2 * (yf p.1 0 * xf p.2 0)) p)
        ∂(μ.prod μ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun β ↦ ?_)
    dsimp only
    rw [← MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun s ↦ (Set.Ioi β).indicator (fun s ↦ yf s 0) s)
      (fun θ ↦ (Set.Ioi β).indicator (fun θ ↦ xf θ 0) θ), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases h1 : β < p.1 <;> by_cases h2 : β < p.2 <;> simp [h1, h2]
  rw [hprod_mul]
  let E : Set (ℝ × (ℝ × ℝ)) := {q | q.1 < q.2.1 ∧ q.1 < q.2.2}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd))
  have hint_trip : Integrable (Function.uncurry fun β (p : ℝ × ℝ) ↦
      {q : ℝ × ℝ | β < q.1 ∧ β < q.2}.indicator (fun p ↦ 2 * (yf p.1 0 * xf p.2 0)) p)
      (μ.prod (μ.prod μ)) := by
    have heq_fun : (Function.uncurry fun β (p : ℝ × ℝ) ↦
        {q : ℝ × ℝ | β < q.1 ∧ β < q.2}.indicator (fun p ↦ 2 * (yf p.1 0 * xf p.2 0)) p) =
        E.indicator (fun q : ℝ × (ℝ × ℝ) ↦ 2 * (yf q.2.1 0 * xf q.2.2 0)) := by
      funext q
      by_cases hq : q ∈ E
      · rw [Function.uncurry_apply_pair, Set.indicator_of_mem hq,
          Set.indicator_of_mem (show q.2 ∈ {r : ℝ × ℝ | q.1 < r.1 ∧ q.1 < r.2} from hq)]
      · rw [Function.uncurry_apply_pair, Set.indicator_of_notMem hq,
          Set.indicator_of_notMem (show q.2 ∉ {r : ℝ × ℝ | q.1 < r.1 ∧ q.1 < r.2} from hq)]
    rw [heq_fun]
    exact ((hint_prod.const_mul 2).comp_snd μ).indicator hE
  rw [MeasureTheory.integral_integral_swap hint_trip]
  refine integral_congr_ae ?_
  have hmem_fst : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; have heq : {p : ℝ × ℝ | p.1 ∉ Set.Ioo (0 : ℝ) 1} =
      (Set.Ioo (0 : ℝ) 1)ᶜ ×ˢ Set.univ := by ext p; simp
    rw [heq, Measure.prod_prod]; simp [μ]
  have hmem_snd : ∀ᵐ p : ℝ × ℝ ∂μ.prod μ, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]; have heq : {p : ℝ × ℝ | p.2 ∉ Set.Ioo (0 : ℝ) 1} =
      Set.univ ×ˢ (Set.Ioo (0 : ℝ) 1)ᶜ := by ext p; simp
    rw [heq, Measure.prod_prod]; simp [μ]
  filter_upwards [hmem_fst, hmem_snd] with p hp1 hp2
  have hslice : (fun β ↦ {q : ℝ × ℝ | β < q.1 ∧ β < q.2}.indicator
      (fun p ↦ 2 * (yf p.1 0 * xf p.2 0)) p) =
      (Set.Iio (min p.1 p.2)).indicator (fun _ ↦ 2 * (yf p.1 0 * xf p.2 0)) := by
    funext β
    by_cases hlt : β < min p.1 p.2
    · have hb := lt_min_iff.mp hlt
      simp [hlt, hb.1, hb.2]
    · have hnot : ¬ (β < p.1 ∧ β < p.2) := fun h ↦ hlt (lt_min h.1 h.2)
      simp [hlt, hnot]
  rw [hslice, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hinter : Set.Iio (min p.1 p.2) ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 (min p.1 p.2) := by
    ext β; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_of_lt_of_le h2 (min_le_of_left_le hp1.2.le)⟩⟩
  rw [hinter, setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (le_min hp1.1.le hp2.1.le), smul_eq_mul]
  ring

private lemma expGrowth_threePI_H_inner_eq_prod (xf yf : IntervalL2 0 1 1) :
    inner ℝ yf (threePIOp 0 expGrowthH1 expGrowthH2 xf) =
      ∫ p : ℝ × ℝ, (2 * min p.1 p.2) * (yf p.1 0 * xf p.2 0)
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmeas_xf := aesm_coord0 xf
  have hval : ∀ᵐ s ∂μ,
      threePIOp 0 expGrowthH1 expGrowthH2 xf s 0 =
        ∫ θ in Set.Ioo (0 : ℝ) 1, (if θ < s then 2 * θ else 2 * s) * xf θ 0 := by
    filter_upwards [coeFn_threePIOp 0 expGrowthH1 expGrowthH2 xf,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ⊤ μ,
      coeFn_expGrowthH1, coeFn_expGrowthH2, ae_restrict_mem measurableSet_Ioo] with
      s hs hz h1s h2s hmem
    have h0s : ((0 : IntervalLinfty 0 1 1 1) s) (xf s) = 0 := by rw [hz]; rfl
    have hc1' : Continuous (fun θ : ℝ ↦ 2 * θ) := continuous_const.mul continuous_id'
    have hs1 := scalar_kernel_slice_integral (C := 2)
      (Set.Ioo_subset_Ioo le_rfl hmem.2.le) hmem.1.le
      expGrowthH1 (fun θ ↦ 2 * θ) hc1'
      (fun θ hθ ↦ by
        rw [abs_of_nonneg (by linarith [hθ.1])]
        linarith [hθ.2, hmem.2])
      h1s xf
    have hs2 := scalar_kernel_slice_integral (C := 2)
      (Set.Ioo_subset_Ioo hmem.1.le le_rfl) hmem.2.le
      expGrowthH2 (fun _ ↦ 2 * s) continuous_const
      (fun _ _ ↦ by
        rw [abs_of_nonneg (by linarith [hmem.1])]
        linarith [hmem.2])
      h2s xf
    rw [hs, PiLp.add_apply, PiLp.add_apply, h0s, PiLp.zero_apply, zero_add, hs1.2, hs2.2]
    have hint_k : IntervalIntegrable
        (fun θ ↦ (if θ < s then 2 * θ else 2 * s) * xf θ 0) volume 0 1 := by
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ?_
      have hmeas_fn : AEStronglyMeasurable
          (fun θ ↦ (if θ < s then 2 * θ else 2 * s) * xf θ 0) μ :=
        (Measurable.ite measurableSet_Iio hc1'.measurable
          measurable_const).aestronglyMeasurable.mul hmeas_xf
      refine ((scalar_lp_coord0_integrable xf).norm.const_mul 2).mono' hmeas_fn ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      split_ifs
      · rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
      · rw [abs_of_nonneg (by linarith [hmem.1])]; linarith [hmem.2]
    rw [integral_split_at_s hmem hint_k]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      simp only [hθ.2, ↓reduceIte]
    · refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      simp only [hθ.1.not_gt, ↓reduceIte]
  rw [scalar_interval_inner zero_le_one]
  have hcongr : ∫ s in Set.Ioo (0 : ℝ) 1, yf s 0 * threePIOp 0 expGrowthH1 expGrowthH2 xf s 0 =
      ∫ s in Set.Ioo (0 : ℝ) 1, ∫ θ in Set.Ioo (0 : ℝ) 1,
        (2 * min s θ) * (yf s 0 * xf θ 0) := by
    refine integral_congr_ae ?_
    filter_upwards [hval] with s hs
    rw [hs, ← integral_const_mul]
    have hdiag_s : ∀ᵐ θ ∂μ, θ ≠ s := ae_iff.mpr (by
      have heq : {θ : ℝ | ¬ θ ≠ s} = {s} := by ext θ; simp
      rw [heq]; exact measure_singleton s)
    refine integral_congr_ae ?_
    filter_upwards [hdiag_s] with θ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmin : min s θ = θ := min_eq_right hlt.le
      simp only [hlt, ↓reduceIte, hmin]; ring
    · have hmin : min s θ = s := min_eq_left hgt.le
      have hnot : ¬ θ < s := not_lt.mpr hgt.le
      simp only [hnot, ↓reduceIte, hmin]; ring
  rw [hcongr, ← MeasureTheory.integral_prod _ (integrable_prod_min xf yf)]

/-- Operator identity
$-(\mathcal{T}^* \mathcal{A} + \mathcal{A}^* \mathcal{T}) = 2 \mathcal{T}^* \mathcal{T}$ for
$\dot{x} = 2s\,\partial_s x$ with $x(t, 1) = 0$. -/
theorem expGrowth_H_eq_two_TT :
    -((piTOp 0 1 expGrowthBoundaryParams).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp
          (piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams)) +
      (piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp (piTOp 0 1 expGrowthBoundaryParams))) =
      (2 : ℝ) • ((piTOp 0 1 expGrowthBoundaryParams).adjoint.comp
        (piTOp 0 1 expGrowthBoundaryParams)) := by
  apply ContinuousLinearMap.ext; intro xf
  apply ext_inner_left ℝ; intro yf
  have h1 := expGrowth_inner_H_eq_prod xf yf
  have h2 := expGrowth_two_TT_inner_eq_prod xf yf
  simp only [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  exact h1.trans h2.symm

/-- Explicit 3-PI representation
$-(\mathcal{T}^* \mathcal{A} + \mathcal{A}^* \mathcal{T}) = \mathcal{P}_{\{0, 2\theta, 2s\}}$. -/
theorem expGrowth_H_eq_threePIOp :
    -((piTOp 0 1 expGrowthBoundaryParams).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp
          (piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams)) +
      (piAOp 0 1 expGrowthBoundaryParams expGrowthDynamicsParams).adjoint.comp
        ((ContinuousLinearMap.id ℝ _).comp (piTOp 0 1 expGrowthBoundaryParams))) =
      threePIOp 0 expGrowthH1 expGrowthH2 := by
  apply ContinuousLinearMap.ext; intro xf
  apply ext_inner_left ℝ; intro yf
  exact (expGrowth_inner_H_eq_prod xf yf).trans (expGrowth_threePI_H_inner_eq_prod xf yf).symm

/-- Positive definiteness $H \in [\Pi_3]_{1, 1}^+$ of the Lyapunov operator
$H = \mathcal{P}_{\{0, 2\theta, 2s\}}$. -/
theorem expGrowth_H_posDef :
    IsPosDefThreePIOp (threePIOp 0 expGrowthH1 expGrowthH2) := by
  rw [isPosDefThreePIOp_iff]
  refine ⟨isThreePIOp_threePIOp 0 isSeparableKernel_expGrowthH1 isSeparableKernel_expGrowthH2,
    fun xf hxf ↦ ?_⟩
  rw [← expGrowth_H_eq_threePIOp, expGrowth_H_eq_two_TT, smul_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  have hT_nz : piTOp 0 1 expGrowthBoundaryParams xf ≠ 0 :=
    fun h0 ↦ hxf (expGrowth_piTOp_injective h0)
  exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hT_nz))

/-- Every Lyapunov LPI hypothesis holds with $R = I$ ($\alpha = 1$) and
$H = 2\mathcal{T}^*\mathcal{T} = \mathcal{P}_{\{0, 2\theta, 2s\}} \in [\Pi_3]_{1,1}^+$
($\delta = 2$, certified by `isPosDefThreePIOp_id` and `expGrowth_H_posDef`), certifying
exponential $L_2$-decay of all classical solutions via `lpi_stability_L2`. -/
theorem expGrowth_lpi_L2_decay :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧
      ∀ (x0 : SobolevState 0 1 0 1 0) (x : ℝ → SobolevState 0 1 0 1 0)
        (dx : ℝ → IntervalL2 0 1 (nxDim 0 1 0)),
        inPDEDomain expGrowthBoundaryParams x0 →
        IsClassicalPDESolution expGrowthBoundaryParams expGrowthDynamicsParams x0 x dx →
        ∀ t : ℝ, 0 ≤ t →
          ‖SobolevState.toL2 (x t)‖ ≤ M * ‖SobolevState.toL2 x0‖ * Real.exp (-γ * t) := by
  let R : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := ContinuousLinearMap.id ℝ _
  let H : IntervalL2 0 1 1 →L[ℝ] IntervalL2 0 1 1 := threePIOp 0 expGrowthH1 expGrowthH2
  have hH_coerc : ∀ xf : IntervalL2 0 1 1,
      (2 : ℝ) * ‖piTOp 0 1 expGrowthBoundaryParams xf‖ ^ 2 ≤ inner ℝ xf (H xf) := by
    intro xf
    dsimp only [H]
    rw [← expGrowth_H_eq_threePIOp, expGrowth_H_eq_two_TT, smul_apply,
      ContinuousLinearMap.comp_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  exact lpi_stability_L2 0 1 zero_lt_one isAdmissibleBC_expGrowth
    expGrowthDynamicsParams zero_lt_one (by norm_num : (0 : ℝ) < 2) R H
    (fun y ↦ by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul])
    hH_coerc expGrowth_H_eq_threePIOp.symm


end Papers.arxiv_2212_08119
