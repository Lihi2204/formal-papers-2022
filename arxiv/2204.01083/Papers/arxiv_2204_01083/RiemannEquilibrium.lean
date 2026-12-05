module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Petrella, Remi Abgrall, Siddhartha
   Mishra, "On the discrete equation model for compressible multiphase fluid flows",
   arXiv:2204.01083, https://arxiv.org/abs/2204.01083, DOI:
   https://doi.org/10.1016/j.jcp.2023.111974. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_01083.EulerEnsemble
public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Interfacial Riemann Solvers, Relaxation Residuals, and Solver-Invariant Equilibrium Varieties

Interfacial Lagrangian fluxes, the acoustic and Toro Harten–Lax–van Leer–Contact (HLLC) approximate
Riemann solvers, continuous-limit relaxation sources, and the solver-invariant equilibrium variety
and Maxwellian embeddings for one-dimensional biphasic compressible Euler flows, following Sections
2, 4, and 5 and Appendices B, C, and D of Marco Petrella, Rémi Abgrall, and Siddhartha Mishra,
*On the discrete equation model for compressible multiphase fluid flows* (`arXiv:2204.01083v1`).

## Main declarations

- **Lagrangian fluxes and 1D Euler splitting**: `Papers.«arxiv-2204.01083».lagrangianFlux`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_def`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_zero_right`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_apply`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_topological`,
  `Papers.«arxiv-2204.01083».eulerPressureDir`,
  `Papers.«arxiv-2204.01083».eulerPressureDir_def`,
  `Papers.«arxiv-2204.01083».eulerPressureDir_zero`,
  `Papers.«arxiv-2204.01083».eulerPressureDir_one`,
  `Papers.«arxiv-2204.01083».eulerPressureDir_two`,
  `Papers.«arxiv-2204.01083».eulerFlux1D_eq_splitting`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_eulerFlux1D`.
- **Acoustic interfacial Riemann solver**: `Papers.«arxiv-2204.01083».acousticImpedance`,
  `Papers.«arxiv-2204.01083».acousticImpedance_def`,
  `Papers.«arxiv-2204.01083».acousticImpedance_pos`,
  `Papers.«arxiv-2204.01083».meanInterfacialPressure`,
  `Papers.«arxiv-2204.01083».meanInterfacialPressure_def`,
  `Papers.«arxiv-2204.01083».meanInterfacialVelocity`,
  `Papers.«arxiv-2204.01083».meanInterfacialVelocity_def`,
  `Papers.«arxiv-2204.01083».meanInterfacialPressure_swap`,
  `Papers.«arxiv-2204.01083».meanInterfacialVelocity_swap`,
  `Papers.«arxiv-2204.01083».meanInterfacialPressure_self`,
  `Papers.«arxiv-2204.01083».meanInterfacialVelocity_self`,
  `Papers.«arxiv-2204.01083».meanInterfacialPressure_mem_Icc`,
  `Papers.«arxiv-2204.01083».meanInterfacialVelocity_mem_Icc`,
  `Papers.«arxiv-2204.01083».acousticSymSpeed`,
  `Papers.«arxiv-2204.01083».acousticSymSpeed_def`,
  `Papers.«arxiv-2204.01083».acousticAntiSymSpeed`,
  `Papers.«arxiv-2204.01083».acousticAntiSymSpeed_def`,
  `Papers.«arxiv-2204.01083».acousticSymSpeed_swap`,
  `Papers.«arxiv-2204.01083».acousticAntiSymSpeed_swap`,
  `Papers.«arxiv-2204.01083».acousticContactSpeed`,
  `Papers.«arxiv-2204.01083».acousticContactSpeed_def`,
  `Papers.«arxiv-2204.01083».acousticStarPressure`,
  `Papers.«arxiv-2204.01083».acousticStarPressure_def`,
  `Papers.«arxiv-2204.01083».acousticContactSpeed_add_swap`,
  `Papers.«arxiv-2204.01083».acousticContactSpeed_sub_swap`,
  `Papers.«arxiv-2204.01083».acousticStarPressure_add_swap`,
  `Papers.«arxiv-2204.01083».acousticStarPressure_sub_swap`,
  `Papers.«arxiv-2204.01083».acousticStarPressure_sub_left`,
  `Papers.«arxiv-2204.01083».acousticStarPressure_sub_right`.
- **Primitive states and Toro HLLC Riemann solver**: `Papers.«arxiv-2204.01083».EulerPrimState`,
  `Papers.«arxiv-2204.01083».EulerPrimState.totalEnergy`,
  `Papers.«arxiv-2204.01083».EulerPrimState.totalEnergy_def`,
  `Papers.«arxiv-2204.01083».EulerPrimState.consState`,
  `Papers.«arxiv-2204.01083».EulerPrimState.consState_def`,
  `Papers.«arxiv-2204.01083».EulerPrimState.consState_zero`,
  `Papers.«arxiv-2204.01083».EulerPrimState.consState_one`,
  `Papers.«arxiv-2204.01083».EulerPrimState.consState_two`,
  `Papers.«arxiv-2204.01083».EulerPrimState.physFlux`,
  `Papers.«arxiv-2204.01083».EulerPrimState.physFlux_def`,
  `Papers.«arxiv-2204.01083».EulerPrimState.physFlux_zero`,
  `Papers.«arxiv-2204.01083».EulerPrimState.physFlux_one`,
  `Papers.«arxiv-2204.01083».EulerPrimState.physFlux_two`,
  `Papers.«arxiv-2204.01083».EulerPrimState.impedance`,
  `Papers.«arxiv-2204.01083».EulerPrimState.impedance_def`,
  `Papers.«arxiv-2204.01083».EulerPrimState.impedance_pos`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState_def`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState_ρ`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState_u`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState_p`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState_e`,
  `Papers.«arxiv-2204.01083».stiffenedGasPrimState_a`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState_def`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState_ρ`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState_u`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState_p`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState_a`,
  `Papers.«arxiv-2204.01083».sec5GasPrimState_impedance`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState_def`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState_ρ`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState_u`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState_p`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState_a`,
  `Papers.«arxiv-2204.01083».sec5LiquidPrimState_impedance`,
  `Papers.«arxiv-2204.01083».acousticStarPressure_add_swap_ne_samePhase_sec5`,
  `Papers.«arxiv-2204.01083».hllcLeftSpeed`,
  `Papers.«arxiv-2204.01083».hllcLeftSpeed_def`,
  `Papers.«arxiv-2204.01083».hllcLeftSpeed_self`,
  `Papers.«arxiv-2204.01083».hllcRightSpeed`,
  `Papers.«arxiv-2204.01083».hllcRightSpeed_def`,
  `Papers.«arxiv-2204.01083».hllcRightSpeed_self`,
  `Papers.«arxiv-2204.01083».hllcLeftSpeed_lt_left`,
  `Papers.«arxiv-2204.01083».hllcLeftSpeed_lt_right`,
  `Papers.«arxiv-2204.01083».lt_hllcRightSpeed_left`,
  `Papers.«arxiv-2204.01083».lt_hllcRightSpeed_right`,
  `Papers.«arxiv-2204.01083».hllcDenom_neg`,
  `Papers.«arxiv-2204.01083».hllcContactSpeed`,
  `Papers.«arxiv-2204.01083».hllcContactSpeed_def`,
  `Papers.«arxiv-2204.01083».hllcStarPressure`,
  `Papers.«arxiv-2204.01083».hllcStarPressure_def`,
  `Papers.«arxiv-2204.01083».hllcStarPressure_eq_right`,
  `Papers.«arxiv-2204.01083».hllcStarPressure_sub_left`,
  `Papers.«arxiv-2204.01083».hllcStarPressure_sub_right`,
  `Papers.«arxiv-2204.01083».hllcStarStateSide`,
  `Papers.«arxiv-2204.01083».hllcStarStateSide_def`,
  `Papers.«arxiv-2204.01083».hllcStarStateSide_zero`,
  `Papers.«arxiv-2204.01083».hllcStarStateSide_one`,
  `Papers.«arxiv-2204.01083».hllcStarStateSide_two`,
  `Papers.«arxiv-2204.01083».hllcStarFluxSide`,
  `Papers.«arxiv-2204.01083».hllcStarFluxSide_def`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_hllcStarFluxSide`,
  `Papers.«arxiv-2204.01083».hllcFlux`,
  `Papers.«arxiv-2204.01083».hllcFlux_def`,
  `Papers.«arxiv-2204.01083».hllcState`,
  `Papers.«arxiv-2204.01083».hllcState_def`,
  `Papers.«arxiv-2204.01083».hllcLagFlux`,
  `Papers.«arxiv-2204.01083».hllcLagFlux_def`,
  `Papers.«arxiv-2204.01083».hllcLagFlux_eq_splitting_of_subsonic`,
  `Papers.«arxiv-2204.01083».hllcFlux_eq_splitting_of_subsonic`,
  `Papers.«arxiv-2204.01083».hllcContactSpeed_self`,
  `Papers.«arxiv-2204.01083».hllcStarPressure_self`,
  `Papers.«arxiv-2204.01083».hllcFlux_self`.
- **Relaxation residuals, equilibrium variety, and Maxwellians**:
  `Papers.«arxiv-2204.01083».cellRelaxResidual`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_def`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_zero`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_one`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_two`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_three`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_eq_linear_comb`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_eq_zero_iff`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_sub_of_fluxSplitting`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_of_fluxSplitting`,
  `Papers.«arxiv-2204.01083».contRelaxSource`,
  `Papers.«arxiv-2204.01083».contRelaxSource_def`,
  `Papers.«arxiv-2204.01083».contRelaxSource_zero`,
  `Papers.«arxiv-2204.01083».contRelaxSource_one`,
  `Papers.«arxiv-2204.01083».contRelaxSource_two`,
  `Papers.«arxiv-2204.01083».contRelaxSource_three`,
  `Papers.«arxiv-2204.01083».contRelaxSource_add_swap`,
  `Papers.«arxiv-2204.01083».smul_cellRelaxResidual_acoustic_eq_contRelaxSource`,
  `Papers.«arxiv-2204.01083».IsWaveConsistentContactSolver`,
  `Papers.«arxiv-2204.01083».acousticPrimContact`,
  `Papers.«arxiv-2204.01083».acousticPrimContact_def`,
  `Papers.«arxiv-2204.01083».acousticPrimStarPressure`,
  `Papers.«arxiv-2204.01083».acousticPrimStarPressure_def`,
  `Papers.«arxiv-2204.01083».instIsWaveConsistentContactSolverAcoustic`,
  `Papers.«arxiv-2204.01083».instIsWaveConsistentContactSolverHllc`,
  `Papers.«arxiv-2204.01083».eq_vel_and_pressure_of_mechEquil`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_eq_zero_iff_mechEquil`,
  `Papers.«arxiv-2204.01083».acoustic_cellRelaxResidual_eq_zero_iff`,
  `Papers.«arxiv-2204.01083».hllc_cellRelaxResidual_eq_zero_iff`,
  `Papers.«arxiv-2204.01083».stiffenedGasExactWaveFunc`,
  `Papers.«arxiv-2204.01083».stiffenedGasExactWaveFunc_def`,
  `Papers.«arxiv-2204.01083».stiffenedGasExactWaveFunc_of_lt`,
  `Papers.«arxiv-2204.01083».stiffenedGasExactWaveFunc_of_le`,
  `Papers.«arxiv-2204.01083».stiffenedGasExactWaveFunc_self`,
  `Papers.«arxiv-2204.01083».exists_pos_impedance_stiffenedGasExactWaveFunc`,
  `Papers.«arxiv-2204.01083».exactRiemann_mechEquil_of_root`,
  `Papers.«arxiv-2204.01083».exists_exactRiemann_nonEquil_witness`,
  `Papers.«arxiv-2204.01083».exists_exactRiemann_equil_witness`,
  `Papers.«arxiv-2204.01083».acousticPrimContact_sec5_ne_hllcContactSpeed_sec5`,
  `Papers.«arxiv-2204.01083».phasicMass_const_of_hasDerivWithinAt_zero`,
  `Papers.«arxiv-2204.01083».relaxedVolFrac`,
  `Papers.«arxiv-2204.01083».relaxedVolFrac_def`,
  `Papers.«arxiv-2204.01083».eq_relaxedVolFrac_of_hasDerivWithinAt_zero`,
  `Papers.«arxiv-2204.01083».primMaxwellian`,
  `Papers.«arxiv-2204.01083».primMaxwellian_def`,
  `Papers.«arxiv-2204.01083».primMaxwellian_zero`,
  `Papers.«arxiv-2204.01083».primMaxwellian_one`,
  `Papers.«arxiv-2204.01083».primMaxwellian_two`,
  `Papers.«arxiv-2204.01083».primMaxwellian_three`,
  `Papers.«arxiv-2204.01083».primMaxwellian_four`,
  `Papers.«arxiv-2204.01083».primMaxwellian_five`,
  `Papers.«arxiv-2204.01083».primMaxwellian_six`,
  `Papers.«arxiv-2204.01083».primMaxwellian_seven`,
  `Papers.«arxiv-2204.01083».consMaxwellian`,
  `Papers.«arxiv-2204.01083».consMaxwellian_def`,
  `Papers.«arxiv-2204.01083».consMaxwellian_zero`,
  `Papers.«arxiv-2204.01083».consMaxwellian_one`,
  `Papers.«arxiv-2204.01083».consMaxwellian_two`,
  `Papers.«arxiv-2204.01083».consMaxwellian_three`,
  `Papers.«arxiv-2204.01083».consMaxwellian_four`,
  `Papers.«arxiv-2204.01083».consMaxwellian_five`,
  `Papers.«arxiv-2204.01083».consMaxwellian_six`,
  `Papers.«arxiv-2204.01083».consMaxwellian_seven`,
  `Papers.«arxiv-2204.01083».maxwellianPhaseState`,
  `Papers.«arxiv-2204.01083».maxwellianPhaseState_def`,
  `Papers.«arxiv-2204.01083».maxwellianPhaseState_u`,
  `Papers.«arxiv-2204.01083».maxwellianPhaseState_p`,
  `Papers.«arxiv-2204.01083».consMaxwellian_phaseZero_block`,
  `Papers.«arxiv-2204.01083».consMaxwellian_phaseOne_block`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_maxwellianPhaseState_eq_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.01083v1`):
- `\label{Euler_chi}`, `\label{approximation}`, `\label{eq:RSassumption}`, `\label{lag_HLLC}`
  (lines 148, 297, 576, 933, 1060–1063, 1087–1090, 1970):
  `Papers.«arxiv-2204.01083».lagrangianFlux`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_topological`,
  `Papers.«arxiv-2204.01083».eulerPressureDir`,
  `Papers.«arxiv-2204.01083».eulerFlux1D_eq_splitting`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_eulerFlux1D`,
  `Papers.«arxiv-2204.01083».lagrangianFlux_hllcStarFluxSide`,
  `Papers.«arxiv-2204.01083».hllcLagFlux_eq_splitting_of_subsonic`,
  `Papers.«arxiv-2204.01083».hllcFlux_eq_splitting_of_subsonic`.
- `\label{meaninterfacials1}`, `\label{relax_pars}`, `\label{appendix:ContLimit}`,
  `\label{eq:Interfacial}`, `\label{Rel_full}`, `\label{meaninterfacials2}` (lines 874–883,
  1574–1748, 2065–2078): `Papers.«arxiv-2204.01083».acousticImpedance`,
  `Papers.«arxiv-2204.01083».meanInterfacialPressure`,
  `Papers.«arxiv-2204.01083».meanInterfacialVelocity`,
  `Papers.«arxiv-2204.01083».acousticSymSpeed`,
  `Papers.«arxiv-2204.01083».acousticAntiSymSpeed`,
  `Papers.«arxiv-2204.01083».acousticContactSpeed`,
  `Papers.«arxiv-2204.01083».acousticStarPressure`,
  `Papers.«arxiv-2204.01083».contRelaxSource`,
  `Papers.«arxiv-2204.01083».smul_cellRelaxResidual_acoustic_eq_contRelaxSource`.
- `\label{eq:EvarCond}`, `\label{appendix:variety}`, `\label{eq:conds}`, `\label{eq:condProof}`,
  `\label{eq:ConstantVF}`, `\label{Charcetrization}`, `\label{subsec:relaxproj}`,
  `\label{eq:Rreduced}` (lines 1048–1081, 1948–2053, 2155–2229):
  `Papers.«arxiv-2204.01083».cellRelaxResidual`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_of_fluxSplitting`,
  `Papers.«arxiv-2204.01083».IsWaveConsistentContactSolver`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_eq_zero_iff_mechEquil`,
  `Papers.«arxiv-2204.01083».stiffenedGasExactWaveFunc`,
  `Papers.«arxiv-2204.01083».exists_pos_impedance_stiffenedGasExactWaveFunc`,
  `Papers.«arxiv-2204.01083».exactRiemann_mechEquil_of_root`,
  `Papers.«arxiv-2204.01083».acousticPrimContact_sec5_ne_hllcContactSpeed_sec5`,
  `Papers.«arxiv-2204.01083».phasicMass_const_of_hasDerivWithinAt_zero`,
  `Papers.«arxiv-2204.01083».relaxedVolFrac`, `Papers.«arxiv-2204.01083».primMaxwellian`,
  `Papers.«arxiv-2204.01083».consMaxwellian`,
  `Papers.«arxiv-2204.01083».cellRelaxResidual_maxwellianPhaseState_eq_zero`.

## Formalization notes

- Display discrepancy in `arXiv:2204.01083v1`, Appendix B.1 (lines 1667 and 1683): the intermediate
  sum of interfacial star pressures is printed as `p^*_{lk} + p^*_{kl} = 2 (Z_k p_k + Z_l p_l) /
  (Z_l + Z_k) =: 2 p'_I` with same-phase products `Z_k p_k + Z_l p_l`, whereas
  `\label{eq:Interfacial}` (line 1600), `\label{meaninterfacials1}` (line 877), and
  `\label{meaninterfacials2}` (line 2076) give the cross-impedance average
  `p'_I = (Z_k p_l + Z_l p_k) / (Z_k + Z_l)` (`acousticStarPressure_add_swap`; Section 5 benchmark
  non-equality in `acousticStarPressure_add_swap_ne_samePhase_sec5`). Line 1620 also prints
  `AS(L, R) = -AS(L, R)` for `AS(R, L) = -AS(L, R)` (`acousticAntiSymSpeed_swap`).
-/

namespace Papers.arxiv_2204_01083

open CompressibleEuler

@[expose] public section

noncomputable section

private lemma forall_fin_three_riem {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (m : Fin 3) : P m := by fin_cases m; exacts [h0, h1, h2]

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (m : Fin 4) : P m := by fin_cases m; exacts [h0, h1, h2, h3]

/-! ### Section 1: Lagrangian Fluxes and 1D Euler Flux-Vector Splitting -/

/-- Interfacial Lagrangian flux $F^{\mathrm{lag}} = F - \sigma \cdot U$ in a real module `V`. -/
def lagrangianFlux {V : Type*} [AddCommGroup V] [Module ℝ V] (F U : V) (σ : ℝ) : V := F - σ • U
theorem lagrangianFlux_def {V : Type*} [AddCommGroup V] [Module ℝ V] (F U : V) (σ : ℝ) :
    lagrangianFlux F U σ = F - σ • U := rfl
@[simp, grind =] theorem lagrangianFlux_zero_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F U : V) : lagrangianFlux F U 0 = F := by simp [lagrangianFlux_def]
@[simp, grind =] theorem lagrangianFlux_apply {ι : Type*} (F U : ι → ℝ) (σ : ℝ) (i : ι) :
    lagrangianFlux F U σ i = F i - σ * U i := rfl

/-- Topological volume-fraction Lagrangian flux ($F = 0$, $U = 1$): `lagrangianFlux 0 1 σ = -σ`. -/
@[simp, grind =] theorem lagrangianFlux_topological (σ : ℝ) : lagrangianFlux (0 : ℝ) 1 σ = -σ := by
  simp [lagrangianFlux_def]

/-- Pressure direction vector $D^*(\sigma) = [0, 1, \sigma]^T \in \mathbb{R}^3$. -/
def eulerPressureDir (σ : ℝ) : Fin 3 → ℝ := ![0, 1, σ]
theorem eulerPressureDir_def (σ : ℝ) : eulerPressureDir σ = ![0, 1, σ] := rfl
@[simp, grind =] theorem eulerPressureDir_zero (σ : ℝ) : eulerPressureDir σ 0 = 0 := rfl
@[simp, grind =] theorem eulerPressureDir_one (σ : ℝ) : eulerPressureDir σ 1 = 1 := rfl
@[simp, grind =] theorem eulerPressureDir_two (σ : ℝ) : eulerPressureDir σ 2 = σ := rfl

/-- Exact 1D Euler flux-vector splitting $\mathbf{F} = u \mathbf{U} + p D^*(u)$. -/
theorem eulerFlux1D_eq_splitting (ρ u p E : ℝ) :
    eulerFlux1D ρ u p E = u • eulerConsState ρ u E + p • eulerPressureDir u := by
  apply funext; refine forall_fin_three_riem ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, eulerFlux1D_zero, eulerFlux1D_one,
      eulerFlux1D_two, eulerConsState_zero, eulerConsState_one, eulerConsState_two,
      eulerPressureDir_zero, eulerPressureDir_one, eulerPressureDir_two] <;> ring

/-- Evaluating `lagrangianFlux` on 1D Euler flux and state at velocity $u$ yields $p D^*(u)$. -/
theorem lagrangianFlux_eulerFlux1D (ρ u p E : ℝ) :
    lagrangianFlux (eulerFlux1D ρ u p E) (eulerConsState ρ u E) u = p • eulerPressureDir u := by
  rw [lagrangianFlux_def, eulerFlux1D_eq_splitting, add_sub_cancel_left]

/-! ### Section 2: Acoustic Interfacial Riemann Solver -/

/-- Acoustic wave impedance $Z = \rho c$ of a compressible fluid. -/
def acousticImpedance (ρ c : ℝ) : ℝ := ρ * c
theorem acousticImpedance_def (ρ c : ℝ) : acousticImpedance ρ c = ρ * c := rfl

/-- Strict positivity of `acousticImpedance` when $\rho > 0$ and $c > 0$. -/
theorem acousticImpedance_pos {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) : 0 < acousticImpedance ρ c :=
  mul_pos hρ hc

/-- Cross-impedance-weighted mean interfacial pressure $p'_I = (Z_k p_l + Z_l p_k) / (Z_k + Z_l)$.
-/
def meanInterfacialPressure (Zk Zl pk pl : ℝ) : ℝ := (Zk * pl + Zl * pk) / (Zk + Zl)
theorem meanInterfacialPressure_def (Zk Zl pk pl : ℝ) :
    meanInterfacialPressure Zk Zl pk pl = (Zk * pl + Zl * pk) / (Zk + Zl) := rfl

/-- Impedance-weighted mean interfacial velocity $u'_I = (Z_k u_k + Z_l u_l) / (Z_k + Z_l)$. -/
def meanInterfacialVelocity (Zk Zl uk ul : ℝ) : ℝ := (Zk * uk + Zl * ul) / (Zk + Zl)
theorem meanInterfacialVelocity_def (Zk Zl uk ul : ℝ) :
    meanInterfacialVelocity Zk Zl uk ul = (Zk * uk + Zl * ul) / (Zk + Zl) := rfl

/-- Phase-swap symmetry of `meanInterfacialPressure`. -/
theorem meanInterfacialPressure_swap (Zk Zl pk pl : ℝ) :
    meanInterfacialPressure Zl Zk pl pk = meanInterfacialPressure Zk Zl pk pl := by
  rw [meanInterfacialPressure_def, meanInterfacialPressure_def, add_comm Zl Zk]; ring

/-- Phase-swap symmetry of `meanInterfacialVelocity`. -/
theorem meanInterfacialVelocity_swap (Zk Zl uk ul : ℝ) :
    meanInterfacialVelocity Zl Zk ul uk = meanInterfacialVelocity Zk Zl uk ul := by
  rw [meanInterfacialVelocity_def, meanInterfacialVelocity_def, add_comm Zl Zk]; ring

/-- Equal-pressure fixed-point property of `meanInterfacialPressure` when $Z_k + Z_l \ne 0$. -/
theorem meanInterfacialPressure_self {Zk Zl : ℝ} (hZ : Zk + Zl ≠ 0) (p : ℝ) :
    meanInterfacialPressure Zk Zl p p = p := by
  rw [meanInterfacialPressure_def, ← add_mul, mul_div_cancel_left₀ p hZ]

/-- Equal-velocity fixed-point property of `meanInterfacialVelocity` when $Z_k + Z_l \ne 0$. -/
theorem meanInterfacialVelocity_self {Zk Zl : ℝ} (hZ : Zk + Zl ≠ 0) (u : ℝ) :
    meanInterfacialVelocity Zk Zl u u = u := by
  rw [meanInterfacialVelocity_def, ← add_mul, mul_div_cancel_left₀ u hZ]

/-- Convex-combination bounds for `meanInterfacialPressure` under $Z_k > 0$ and $Z_l > 0$. -/
theorem meanInterfacialPressure_mem_Icc {Zk Zl : ℝ} (hZk : 0 < Zk) (hZl : 0 < Zl) (pk pl : ℝ) :
    meanInterfacialPressure Zk Zl pk pl ∈ Set.Icc (min pk pl) (max pk pl) := by
  have hsum : 0 < Zk + Zl := add_pos hZk hZl
  rw [meanInterfacialPressure_def]
  exact ⟨(le_div_iff₀ hsum).mpr (by nlinarith [min_le_left pk pl, min_le_right pk pl]),
    (div_le_iff₀ hsum).mpr (by nlinarith [le_max_left pk pl, le_max_right pk pl])⟩

/-- Convex-combination bounds for `meanInterfacialVelocity` under $Z_k > 0$ and $Z_l > 0$. -/
theorem meanInterfacialVelocity_mem_Icc {Zk Zl : ℝ} (hZk : 0 < Zk) (hZl : 0 < Zl) (uk ul : ℝ) :
    meanInterfacialVelocity Zk Zl uk ul ∈ Set.Icc (min uk ul) (max uk ul) := by
  have hsum : 0 < Zk + Zl := add_pos hZk hZl
  rw [meanInterfacialVelocity_def]
  exact ⟨(le_div_iff₀ hsum).mpr (by nlinarith [min_le_left uk ul, min_le_right uk ul]),
    (div_le_iff₀ hsum).mpr (by nlinarith [le_max_left uk ul, le_max_right uk ul])⟩

/-- Symmetric velocity part $S(L, R)$ of the acoustic interfacial contact speed. -/
def acousticSymSpeed (ZL ZR uL uR : ℝ) : ℝ := meanInterfacialVelocity ZL ZR uL uR
theorem acousticSymSpeed_def (ZL ZR uL uR : ℝ) :
    acousticSymSpeed ZL ZR uL uR = meanInterfacialVelocity ZL ZR uL uR := rfl

/-- Antisymmetric pressure-jump part $AS(L, R) = (p_R - p_L) / (Z_L + Z_R)$ of the contact speed. -/
def acousticAntiSymSpeed (ZL ZR pL pR : ℝ) : ℝ := (pR - pL) / (ZL + ZR)
theorem acousticAntiSymSpeed_def (ZL ZR pL pR : ℝ) :
    acousticAntiSymSpeed ZL ZR pL pR = (pR - pL) / (ZL + ZR) := rfl

/-- Phase-swap symmetry $S(R, L) = S(L, R)$ of `acousticSymSpeed`. -/
theorem acousticSymSpeed_swap (ZL ZR uL uR : ℝ) :
    acousticSymSpeed ZR ZL uR uL = acousticSymSpeed ZL ZR uL uR :=
  meanInterfacialVelocity_swap ZL ZR uL uR

/-- Phase-swap antisymmetry $AS(R, L) = -AS(L, R)$ of `acousticAntiSymSpeed`. -/
theorem acousticAntiSymSpeed_swap (ZL ZR pL pR : ℝ) :
    acousticAntiSymSpeed ZR ZL pR pL = -acousticAntiSymSpeed ZL ZR pL pR := by
  rw [acousticAntiSymSpeed_def, acousticAntiSymSpeed_def, add_comm ZR ZL]; ring

/-- Acoustic interfacial contact speed $\sigma(L, R) = S(L, R) - AS(L, R)$. -/
def acousticContactSpeed (ZL ZR uL uR pL pR : ℝ) : ℝ :=
  acousticSymSpeed ZL ZR uL uR - acousticAntiSymSpeed ZL ZR pL pR
theorem acousticContactSpeed_def (ZL ZR uL uR pL pR : ℝ) :
    acousticContactSpeed ZL ZR uL uR pL pR =
      acousticSymSpeed ZL ZR uL uR - acousticAntiSymSpeed ZL ZR pL pR := rfl

/-- Acoustic interfacial star pressure $p^*(L, R) = p'_I - Z_L Z_R (u_R - u_L) / (Z_L + Z_R)$. -/
def acousticStarPressure (ZL ZR uL uR pL pR : ℝ) : ℝ :=
  meanInterfacialPressure ZL ZR pL pR - ZL * ZR * (uR - uL) / (ZL + ZR)
theorem acousticStarPressure_def (ZL ZR uL uR pL pR : ℝ) :
    acousticStarPressure ZL ZR uL uR pL pR =
      meanInterfacialPressure ZL ZR pL pR - ZL * ZR * (uR - uL) / (ZL + ZR) := rfl

/-- Symmetric sum of opposite-orientation acoustic contact speeds: $\sigma(l, k) + \sigma(k, l) =
2 u'_I$. -/
theorem acousticContactSpeed_add_swap (Zk Zl uk ul pk pl : ℝ) :
    acousticContactSpeed Zl Zk ul uk pl pk + acousticContactSpeed Zk Zl uk ul pk pl =
      2 * meanInterfacialVelocity Zk Zl uk ul := by
  rw [acousticContactSpeed_def, acousticContactSpeed_def, acousticSymSpeed_def,
    acousticSymSpeed_def, meanInterfacialVelocity_def, meanInterfacialVelocity_def,
    acousticAntiSymSpeed_def, acousticAntiSymSpeed_def, add_comm Zl Zk]; ring

/-- Antisymmetric difference $\sigma(l, k) - \sigma(k, l) = -2 (p_k - p_l) / (Z_k + Z_l)$. -/
theorem acousticContactSpeed_sub_swap (Zk Zl uk ul pk pl : ℝ) :
    acousticContactSpeed Zl Zk ul uk pl pk - acousticContactSpeed Zk Zl uk ul pk pl =
      -2 * (pk - pl) / (Zk + Zl) := by
  rw [acousticContactSpeed_def, acousticContactSpeed_def, acousticSymSpeed_def,
    acousticSymSpeed_def, meanInterfacialVelocity_def, meanInterfacialVelocity_def,
    acousticAntiSymSpeed_def, acousticAntiSymSpeed_def, add_comm Zl Zk]; ring

/-- Symmetric sum $p^*(l, k) + p^*(k, l) = 2 p'_I = 2 (Z_k p_l + Z_l p_k) / (Z_k + Z_l)$. -/
theorem acousticStarPressure_add_swap (Zk Zl uk ul pk pl : ℝ) :
    acousticStarPressure Zl Zk ul uk pl pk + acousticStarPressure Zk Zl uk ul pk pl =
      2 * meanInterfacialPressure Zk Zl pk pl := by
  rw [acousticStarPressure_def, acousticStarPressure_def, meanInterfacialPressure_def,
    meanInterfacialPressure_def, add_comm Zl Zk]; ring

/-- Antisymmetric difference $p^*(l, k) - p^*(k, l) = -2 Z_k Z_l (u_k - u_l) / (Z_k + Z_l)$. -/
theorem acousticStarPressure_sub_swap (Zk Zl uk ul pk pl : ℝ) :
    acousticStarPressure Zl Zk ul uk pl pk - acousticStarPressure Zk Zl uk ul pk pl =
      -2 * Zk * Zl * (uk - ul) / (Zk + Zl) := by
  rw [acousticStarPressure_def, acousticStarPressure_def, meanInterfacialPressure_def,
    meanInterfacialPressure_def, add_comm Zl Zk]; ring

/-- Left acoustic wave-impedance relation $p^*(L, R) - p_L = Z_L (u_L - \sigma(L, R))$ when
$Z_L + Z_R \ne 0$. -/
theorem acousticStarPressure_sub_left {ZL ZR : ℝ} (hZ : ZL + ZR ≠ 0) (uL uR pL pR : ℝ) :
    acousticStarPressure ZL ZR uL uR pL pR - pL =
      ZL * (uL - acousticContactSpeed ZL ZR uL uR pL pR) := by
  rw [acousticStarPressure_def, meanInterfacialPressure_def, acousticContactSpeed_def,
    acousticSymSpeed_def, meanInterfacialVelocity_def, acousticAntiSymSpeed_def]
  field_simp [hZ]; ring

/-- Right acoustic wave-impedance relation $p^*(L, R) - p_R = Z_R (\sigma(L, R) - u_R)$ when
$Z_L + Z_R \ne 0$. -/
theorem acousticStarPressure_sub_right {ZL ZR : ℝ} (hZ : ZL + ZR ≠ 0) (uL uR pL pR : ℝ) :
    acousticStarPressure ZL ZR uL uR pL pR - pR =
      ZR * (acousticContactSpeed ZL ZR uL uR pL pR - uR) := by
  rw [acousticStarPressure_def, meanInterfacialPressure_def, acousticContactSpeed_def,
    acousticSymSpeed_def, meanInterfacialVelocity_def, acousticAntiSymSpeed_def]
  field_simp [hZ]; ring

/-! ### Section 3: Primitive Euler States and Toro HLLC Riemann Solver -/

/-- Single-phase 1D Euler primitive thermodynamic state $(\rho, u, p, e, a)$. -/
@[ext]
structure EulerPrimState where
  /-- Mass density $\rho$. -/
  ρ : ℝ
  /-- Fluid velocity $u$. -/
  u : ℝ
  /-- Thermodynamic pressure $p$. -/
  p : ℝ
  /-- Specific internal energy $e$. -/
  e : ℝ
  /-- Local speed of sound $a$. -/
  a : ℝ

/-- Specific total energy $E = e + u^2 / 2$ of `V`. -/
def EulerPrimState.totalEnergy (V : EulerPrimState) : ℝ := specificTotalEnergy V.e V.u
theorem EulerPrimState.totalEnergy_def (V : EulerPrimState) :
    V.totalEnergy = specificTotalEnergy V.e V.u := rfl

/-- Conservative 1D Euler state vector $[\rho, \rho u, \rho E]^T$ of `V`. -/
def EulerPrimState.consState (V : EulerPrimState) : Fin 3 → ℝ :=
  eulerConsState V.ρ V.u V.totalEnergy
theorem EulerPrimState.consState_def (V : EulerPrimState) :
    V.consState = eulerConsState V.ρ V.u V.totalEnergy := rfl
@[simp, grind =] theorem EulerPrimState.consState_zero (V : EulerPrimState) :
    V.consState 0 = V.ρ := rfl
@[simp, grind =] theorem EulerPrimState.consState_one (V : EulerPrimState) :
    V.consState 1 = V.ρ * V.u := rfl
@[simp, grind =] theorem EulerPrimState.consState_two (V : EulerPrimState) :
    V.consState 2 = V.ρ * V.totalEnergy := rfl

/-- Physical 1D Euler flux vector $[\rho u, \rho u^2 + p, (\rho E + p) u]^T$ of `V`. -/
def EulerPrimState.physFlux (V : EulerPrimState) : Fin 3 → ℝ :=
  eulerFlux1D V.ρ V.u V.p V.totalEnergy
theorem EulerPrimState.physFlux_def (V : EulerPrimState) :
    V.physFlux = eulerFlux1D V.ρ V.u V.p V.totalEnergy := rfl
@[simp, grind =] theorem EulerPrimState.physFlux_zero (V : EulerPrimState) :
    V.physFlux 0 = V.ρ * V.u := rfl
@[simp, grind =] theorem EulerPrimState.physFlux_one (V : EulerPrimState) :
    V.physFlux 1 = V.ρ * V.u ^ 2 + V.p := rfl
@[simp, grind =] theorem EulerPrimState.physFlux_two (V : EulerPrimState) :
    V.physFlux 2 = (V.ρ * V.totalEnergy + V.p) * V.u := rfl

/-- Acoustic impedance $Z = \rho a$ of `V`. -/
def EulerPrimState.impedance (V : EulerPrimState) : ℝ := acousticImpedance V.ρ V.a
theorem EulerPrimState.impedance_def (V : EulerPrimState) :
    V.impedance = acousticImpedance V.ρ V.a := rfl

/-- Strict positivity of `V.impedance` when $V.\rho > 0$ and $V.a > 0$. -/
theorem EulerPrimState.impedance_pos {V : EulerPrimState} (hρ : 0 < V.ρ) (ha : 0 < V.a) :
    0 < V.impedance := acousticImpedance_pos hρ ha

/-- Primitive 1D Euler state governed by the stiffened-gas EOS $(\gamma, \pi_0)$. -/
def stiffenedGasPrimState (γ π₀ ρ u p : ℝ) : EulerPrimState :=
  ⟨ρ, u, p, stiffenedGasInternalEnergy γ π₀ ρ p, stiffenedGasSoundSpeed γ π₀ ρ p⟩
theorem stiffenedGasPrimState_def (γ π₀ ρ u p : ℝ) :
    stiffenedGasPrimState γ π₀ ρ u p =
      ⟨ρ, u, p, stiffenedGasInternalEnergy γ π₀ ρ p, stiffenedGasSoundSpeed γ π₀ ρ p⟩ := rfl
@[simp, grind =] theorem stiffenedGasPrimState_ρ (γ π₀ ρ u p : ℝ) :
    (stiffenedGasPrimState γ π₀ ρ u p).ρ = ρ := rfl
@[simp, grind =] theorem stiffenedGasPrimState_u (γ π₀ ρ u p : ℝ) :
    (stiffenedGasPrimState γ π₀ ρ u p).u = u := rfl
@[simp, grind =] theorem stiffenedGasPrimState_p (γ π₀ ρ u p : ℝ) :
    (stiffenedGasPrimState γ π₀ ρ u p).p = p := rfl
@[simp, grind =] theorem stiffenedGasPrimState_e (γ π₀ ρ u p : ℝ) :
    (stiffenedGasPrimState γ π₀ ρ u p).e = stiffenedGasInternalEnergy γ π₀ ρ p := rfl
@[simp, grind =] theorem stiffenedGasPrimState_a (γ π₀ ρ u p : ℝ) :
    (stiffenedGasPrimState γ π₀ ρ u p).a = stiffenedGasSoundSpeed γ π₀ ρ p := rfl

/-- Benchmark gas-phase primitive Euler state ($\gamma_1 = 7/5$, $\pi_1 = 0$, $\rho_1 = 50$,
$p_1 = 175000$). -/
def sec5GasPrimState (u : ℝ) : EulerPrimState :=
  stiffenedGasPrimState sec5GasGamma sec5GasPi 50 u 175000
theorem sec5GasPrimState_def (u : ℝ) :
    sec5GasPrimState u = stiffenedGasPrimState sec5GasGamma sec5GasPi 50 u 175000 := rfl
@[simp, grind =] theorem sec5GasPrimState_ρ (u : ℝ) : (sec5GasPrimState u).ρ = 50 := rfl
@[simp, grind =] theorem sec5GasPrimState_u (u : ℝ) : (sec5GasPrimState u).u = u := rfl
@[simp, grind =] theorem sec5GasPrimState_p (u : ℝ) : (sec5GasPrimState u).p = 175000 := rfl
@[simp, grind =] theorem sec5GasPrimState_a (u : ℝ) : (sec5GasPrimState u).a = 70 :=
  stiffenedGasSoundSpeed_sec5Gas_benchmark
@[simp, grind =] theorem sec5GasPrimState_impedance (u : ℝ) :
    (sec5GasPrimState u).impedance = 3500 := by
  rw [EulerPrimState.impedance_def, acousticImpedance_def, sec5GasPrimState_ρ, sec5GasPrimState_a]
  norm_num

/-- Benchmark liquid-phase primitive Euler state ($\gamma_2 = 22/5$, $\pi_2 = 6 \times 10^8$,
$\rho_2 = 1000$, $p_2 = 5 \times 10^8$). -/
def sec5LiquidPrimState (u : ℝ) : EulerPrimState :=
  stiffenedGasPrimState sec5LiquidGamma sec5LiquidPi 1000 u (5 * 10 ^ 8)
theorem sec5LiquidPrimState_def (u : ℝ) :
    sec5LiquidPrimState u =
      stiffenedGasPrimState sec5LiquidGamma sec5LiquidPi 1000 u (5 * 10 ^ 8) := rfl
@[simp, grind =] theorem sec5LiquidPrimState_ρ (u : ℝ) : (sec5LiquidPrimState u).ρ = 1000 := rfl
@[simp, grind =] theorem sec5LiquidPrimState_u (u : ℝ) : (sec5LiquidPrimState u).u = u := rfl
@[simp, grind =] theorem sec5LiquidPrimState_p (u : ℝ) :
    (sec5LiquidPrimState u).p = 5 * 10 ^ 8 := rfl
@[simp, grind =] theorem sec5LiquidPrimState_a (u : ℝ) : (sec5LiquidPrimState u).a = 2200 :=
  stiffenedGasSoundSpeed_sec5Liquid_benchmark
@[simp, grind =] theorem sec5LiquidPrimState_impedance (u : ℝ) :
    (sec5LiquidPrimState u).impedance = 2200000 := by
  rw [EulerPrimState.impedance_def, acousticImpedance_def, sec5LiquidPrimState_ρ,
    sec5LiquidPrimState_a]; norm_num

/-- Benchmark gas–liquid witness showing that $p^*(l, k) + p^*(k, l)$ differs from the same-phase
impedance quotient $2 (Z_k p_k + Z_l p_l) / (Z_l + Z_k)$. -/
theorem acousticStarPressure_add_swap_ne_samePhase_sec5 (uk ul : ℝ) :
    acousticStarPressure (sec5LiquidPrimState ul).impedance (sec5GasPrimState uk).impedance ul uk
        (sec5LiquidPrimState ul).p (sec5GasPrimState uk).p +
      acousticStarPressure (sec5GasPrimState uk).impedance (sec5LiquidPrimState ul).impedance uk ul
        (sec5GasPrimState uk).p (sec5LiquidPrimState ul).p ≠
      2 * ((sec5GasPrimState uk).impedance * (sec5GasPrimState uk).p +
        (sec5LiquidPrimState ul).impedance * (sec5LiquidPrimState ul).p) /
        ((sec5LiquidPrimState ul).impedance + (sec5GasPrimState uk).impedance) := by
  rw [acousticStarPressure_add_swap, meanInterfacialPressure_def, sec5GasPrimState_impedance,
    sec5LiquidPrimState_impedance, sec5GasPrimState_p, sec5LiquidPrimState_p]; norm_num

/-- Left Davis bounding signal speed $S_L = \min(u_L - a_L, u_R - a_R)$ of the HLLC solver. -/
def hllcLeftSpeed (L R : EulerPrimState) : ℝ := min (L.u - L.a) (R.u - R.a)
theorem hllcLeftSpeed_def (L R : EulerPrimState) :
    hllcLeftSpeed L R = min (L.u - L.a) (R.u - R.a) := rfl
@[simp, grind =] theorem hllcLeftSpeed_self (V : EulerPrimState) :
    hllcLeftSpeed V V = V.u - V.a := min_self _

/-- Right Davis bounding signal speed $S_R = \max(u_L + a_L, u_R + a_R)$ of the HLLC solver. -/
def hllcRightSpeed (L R : EulerPrimState) : ℝ := max (L.u + L.a) (R.u + R.a)
theorem hllcRightSpeed_def (L R : EulerPrimState) :
    hllcRightSpeed L R = max (L.u + L.a) (R.u + R.a) := rfl
@[simp, grind =] theorem hllcRightSpeed_self (V : EulerPrimState) :
    hllcRightSpeed V V = V.u + V.a := max_self _

/-- When $a_L > 0$, `hllcLeftSpeed L R < L.u`. -/
theorem hllcLeftSpeed_lt_left {L : EulerPrimState} (haL : 0 < L.a) (R : EulerPrimState) :
    hllcLeftSpeed L R < L.u := lt_of_le_of_lt (min_le_left _ _) (sub_lt_self L.u haL)

/-- When $a_R > 0$, `hllcLeftSpeed L R < R.u`. -/
theorem hllcLeftSpeed_lt_right (L : EulerPrimState) {R : EulerPrimState} (haR : 0 < R.a) :
    hllcLeftSpeed L R < R.u := lt_of_le_of_lt (min_le_right _ _) (sub_lt_self R.u haR)

/-- When $a_L > 0$, `L.u < hllcRightSpeed L R`. -/
theorem lt_hllcRightSpeed_left {L : EulerPrimState} (haL : 0 < L.a) (R : EulerPrimState) :
    L.u < hllcRightSpeed L R := lt_of_lt_of_le (lt_add_of_pos_right L.u haL) (le_max_left _ _)

/-- When $a_R > 0$, `R.u < hllcRightSpeed L R`. -/
theorem lt_hllcRightSpeed_right (L : EulerPrimState) {R : EulerPrimState} (haR : 0 < R.a) :
    R.u < hllcRightSpeed L R := lt_of_lt_of_le (lt_add_of_pos_right R.u haR) (le_max_right _ _)

/-- Strict negativity of $\rho_L (S_L - u_L) - \rho_R (S_R - u_R)$ when $\rho_L, \rho_R, a_L,
a_R > 0$. -/
theorem hllcDenom_neg {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    L.ρ * (hllcLeftSpeed L R - L.u) - R.ρ * (hllcRightSpeed L R - R.u) < 0 :=
  sub_neg.mpr <| (mul_neg_of_pos_of_neg hρL (sub_neg.mpr (hllcLeftSpeed_lt_left haL R))).trans
    (mul_pos hρR (sub_pos.mpr (lt_hllcRightSpeed_right L haR)))

/-- Toro HLLC intermediate contact-discontinuity wave speed $S^*_{\mathrm{HLLC}}(L, R)$. -/
def hllcContactSpeed (L R : EulerPrimState) : ℝ :=
  (R.p - L.p + L.ρ * L.u * (hllcLeftSpeed L R - L.u) -
      R.ρ * R.u * (hllcRightSpeed L R - R.u)) /
    (L.ρ * (hllcLeftSpeed L R - L.u) - R.ρ * (hllcRightSpeed L R - R.u))
theorem hllcContactSpeed_def (L R : EulerPrimState) :
    hllcContactSpeed L R = (R.p - L.p + L.ρ * L.u * (hllcLeftSpeed L R - L.u) -
      R.ρ * R.u * (hllcRightSpeed L R - R.u)) /
      (L.ρ * (hllcLeftSpeed L R - L.u) - R.ρ * (hllcRightSpeed L R - R.u)) := rfl

/-- Toro HLLC star-region pressure
$p^*_{\mathrm{HLLC}}(L, R) = p_L + \rho_L (S_L - u_L)(S^* - u_L)$. -/
def hllcStarPressure (L R : EulerPrimState) : ℝ :=
  L.p + L.ρ * (hllcLeftSpeed L R - L.u) * (hllcContactSpeed L R - L.u)
theorem hllcStarPressure_def (L R : EulerPrimState) :
    hllcStarPressure L R =
      L.p + L.ρ * (hllcLeftSpeed L R - L.u) * (hllcContactSpeed L R - L.u) := rfl

/-- Right-side symmetry of `hllcStarPressure` across the contact wave when $\rho_L, \rho_R, a_L,
a_R > 0$. -/
theorem hllcStarPressure_eq_right {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    hllcStarPressure L R =
      R.p + R.ρ * (hllcRightSpeed L R - R.u) * (hllcContactSpeed L R - R.u) := by
  have hD := (hllcDenom_neg hρL hρR haL haR).ne
  rw [hllcStarPressure_def, hllcContactSpeed_def]; field_simp [hD]; ring

/-- Left HLLC wave-impedance relation with effective impedance $m_L = \rho_L (u_L - S_L)$. -/
theorem hllcStarPressure_sub_left (L R : EulerPrimState) :
    hllcStarPressure L R - L.p =
      (L.ρ * (L.u - hllcLeftSpeed L R)) * (L.u - hllcContactSpeed L R) := by
  rw [hllcStarPressure_def]; ring

/-- Right HLLC wave-impedance relation with effective impedance $m_R = \rho_R (S_R - u_R)$ when
$\rho_L, \rho_R, a_L, a_R > 0$. -/
theorem hllcStarPressure_sub_right {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    hllcStarPressure L R - R.p =
      (R.ρ * (hllcRightSpeed L R - R.u)) * (hllcContactSpeed L R - R.u) := by
  rw [hllcStarPressure_eq_right hρL hρR haL haR]; ring

/-- Toro HLLC intermediate conservative state $U^*_K(S_K, S^*)$ on side `V`. -/
def hllcStarStateSide (V : EulerPrimState) (S Sstar : ℝ) : Fin 3 → ℝ :=
  let c := V.ρ * (S - V.u) / (S - Sstar)
  ![c, c * Sstar, c * (V.totalEnergy + (Sstar - V.u) * (Sstar + V.p / (V.ρ * (S - V.u))))]
theorem hllcStarStateSide_def (V : EulerPrimState) (S Sstar : ℝ) :
    hllcStarStateSide V S Sstar = let c := V.ρ * (S - V.u) / (S - Sstar)
      ![c, c * Sstar, c * (V.totalEnergy + (Sstar - V.u) * (Sstar + V.p / (V.ρ * (S - V.u))))] :=
  rfl
@[simp, grind =] theorem hllcStarStateSide_zero (V : EulerPrimState) (S Sstar : ℝ) :
    hllcStarStateSide V S Sstar 0 = V.ρ * (S - V.u) / (S - Sstar) := rfl
@[simp, grind =] theorem hllcStarStateSide_one (V : EulerPrimState) (S Sstar : ℝ) :
    hllcStarStateSide V S Sstar 1 = (V.ρ * (S - V.u) / (S - Sstar)) * Sstar := rfl
@[simp, grind =] theorem hllcStarStateSide_two (V : EulerPrimState) (S Sstar : ℝ) :
    hllcStarStateSide V S Sstar 2 = (V.ρ * (S - V.u) / (S - Sstar)) *
      (V.totalEnergy + (Sstar - V.u) * (Sstar + V.p / (V.ρ * (S - V.u)))) := rfl

/-- Rankine–Hugoniot star-region numerical flux $F^*_K = F_K + S_K (U^*_K - U_K)$ on side `V`. -/
def hllcStarFluxSide (V : EulerPrimState) (S Sstar : ℝ) : Fin 3 → ℝ :=
  NumericalAnalysis.FiniteVolume.hllcStarFlux S V.consState V.physFlux
    (hllcStarStateSide V S Sstar)
theorem hllcStarFluxSide_def (V : EulerPrimState) (S Sstar : ℝ) :
    hllcStarFluxSide V S Sstar = V.physFlux + S • (hllcStarStateSide V S Sstar - V.consState) :=
  NumericalAnalysis.FiniteVolume.hllcStarFlux_def S V.consState V.physFlux
    (hllcStarStateSide V S Sstar)

/-- Exact HLLC star-region Lagrangian flux splitting when $\rho \ne 0$, $S \ne u$, $S \ne S^*$. -/
theorem lagrangianFlux_hllcStarFluxSide {V : EulerPrimState} {S Sstar : ℝ}
    (hρ : V.ρ ≠ 0) (hSu : S ≠ V.u) (hSstar : S ≠ Sstar) :
    lagrangianFlux (hllcStarFluxSide V S Sstar) (hllcStarStateSide V S Sstar) Sstar =
      (V.p + V.ρ * (S - V.u) * (Sstar - V.u)) • eulerPressureDir Sstar := by
  have hSu' : S - V.u ≠ 0 := sub_ne_zero.mpr hSu
  have hSs' : S - Sstar ≠ 0 := sub_ne_zero.mpr hSstar
  apply funext; refine forall_fin_three_riem ?_ ?_ ?_ <;>
    simp only [lagrangianFlux_apply, hllcStarFluxSide_def, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, EulerPrimState.physFlux_zero, EulerPrimState.physFlux_one,
      EulerPrimState.physFlux_two, EulerPrimState.consState_zero, EulerPrimState.consState_one,
      EulerPrimState.consState_two, hllcStarStateSide_zero, hllcStarStateSide_one,
      hllcStarStateSide_two, eulerPressureDir_zero, eulerPressureDir_one, eulerPressureDir_two] <;>
    field_simp [hρ, hSu', hSs'] <;> ring

/-- Four-zone Toro HLLC numerical flux $F_{\mathrm{HLLC}}(L, R)$ across $x / t = 0$. -/
def hllcFlux (L R : EulerPrimState) : Fin 3 → ℝ :=
  NumericalAnalysis.FiniteVolume.hllcFlux
    (hllcLeftSpeed L R) (hllcContactSpeed L R) (hllcRightSpeed L R)
    L.consState R.consState L.physFlux R.physFlux
    (hllcStarStateSide L (hllcLeftSpeed L R) (hllcContactSpeed L R))
    (hllcStarStateSide R (hllcRightSpeed L R) (hllcContactSpeed L R))
theorem hllcFlux_def (L R : EulerPrimState) : hllcFlux L R =
    if 0 ≤ hllcLeftSpeed L R then L.physFlux
    else if 0 ≤ hllcContactSpeed L R then
      hllcStarFluxSide L (hllcLeftSpeed L R) (hllcContactSpeed L R)
    else if 0 ≤ hllcRightSpeed L R then
      hllcStarFluxSide R (hllcRightSpeed L R) (hllcContactSpeed L R)
    else R.physFlux := by
  dsimp only [hllcFlux]
  rw [NumericalAnalysis.FiniteVolume.hllcFlux_def]
  by_cases hL : 0 ≤ hllcLeftSpeed L R
  · simp only [hL, ↓reduceIte]
  · simp only [hL, ↓reduceIte]
    by_cases hC : 0 ≤ hllcContactSpeed L R
    · simp only [hC, ↓reduceIte]; rfl
    · simp only [hC, ↓reduceIte]
      rcases lt_trichotomy (hllcRightSpeed L R) 0 with hR | hR | hR
      · simp only [hR.le, not_le.mpr hR, ↓reduceIte]
      · simp only [hR, le_rfl, ↓reduceIte]
        exact (NumericalAnalysis.FiniteVolume.hllcStarFlux_zero_speed R.consState R.physFlux
          (hllcStarStateSide R 0 (hllcContactSpeed L R))).symm
      · simp only [not_le.mpr hR, hR.le, ↓reduceIte]; rfl

/-- Four-zone Toro HLLC Godunov state $U_{\mathrm{HLLC}}(L, R)$ along $x / t = 0$. -/
def hllcState (L R : EulerPrimState) : Fin 3 → ℝ :=
  if 0 ≤ hllcLeftSpeed L R then L.consState
  else if 0 ≤ hllcContactSpeed L R then
    hllcStarStateSide L (hllcLeftSpeed L R) (hllcContactSpeed L R)
  else if 0 ≤ hllcRightSpeed L R then
    hllcStarStateSide R (hllcRightSpeed L R) (hllcContactSpeed L R)
  else R.consState
theorem hllcState_def (L R : EulerPrimState) : hllcState L R =
    if 0 ≤ hllcLeftSpeed L R then L.consState
    else if 0 ≤ hllcContactSpeed L R then
      hllcStarStateSide L (hllcLeftSpeed L R) (hllcContactSpeed L R)
    else if 0 ≤ hllcRightSpeed L R then
      hllcStarStateSide R (hllcRightSpeed L R) (hllcContactSpeed L R)
    else R.consState := rfl

/-- HLLC interfacial Lagrangian flux $F_{\mathrm{HLLC}} - S^*_{\mathrm{HLLC}} U_{\mathrm{HLLC}}$. -/
def hllcLagFlux (L R : EulerPrimState) : Fin 3 → ℝ :=
  lagrangianFlux (hllcFlux L R) (hllcState L R) (hllcContactSpeed L R)
theorem hllcLagFlux_def (L R : EulerPrimState) :
    hllcLagFlux L R = lagrangianFlux (hllcFlux L R) (hllcState L R) (hllcContactSpeed L R) := rfl

/-- Subsonic HLLC Lagrangian flux splitting ($S_L < 0 \le S_R$, $\rho_L, \rho_R, a_L, a_R > 0$). -/
theorem hllcLagFlux_eq_splitting_of_subsonic {L R : EulerPrimState}
    (hSL : hllcLeftSpeed L R < 0) (hSR : 0 ≤ hllcRightSpeed L R)
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    hllcLagFlux L R = hllcStarPressure L R • eulerPressureDir (hllcContactSpeed L R) := by
  have hnSL : ¬ 0 ≤ hllcLeftSpeed L R := not_le.mpr hSL
  rw [hllcLagFlux_def, hllcFlux_def, hllcState_def]; simp only [hnSL, ↓reduceIte]
  by_cases hc : 0 ≤ hllcContactSpeed L R
  · simp only [hc, ↓reduceIte]
    rw [lagrangianFlux_hllcStarFluxSide hρL.ne' (hllcLeftSpeed_lt_left haL R).ne
      (lt_of_lt_of_le hSL hc).ne, ← hllcStarPressure_def]
  · simp only [hc, hSR, ↓reduceIte]
    rw [lagrangianFlux_hllcStarFluxSide hρR.ne' (lt_hllcRightSpeed_right L haR).ne'
      (lt_of_lt_of_le (not_le.mp hc) hSR).ne', ← hllcStarPressure_eq_right hρL hρR haL haR]

/-- Subsonic HLLC flux-vector splitting $F_{\mathrm{HLLC}} = S^* U_{\mathrm{HLLC}} + p^* D^*(S^*)$
($S_L < 0 \le S_R$, $\rho_L, \rho_R, a_L, a_R > 0$). -/
theorem hllcFlux_eq_splitting_of_subsonic {L R : EulerPrimState}
    (hSL : hllcLeftSpeed L R < 0) (hSR : 0 ≤ hllcRightSpeed L R)
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    hllcFlux L R =
      hllcContactSpeed L R • hllcState L R +
        hllcStarPressure L R • eulerPressureDir (hllcContactSpeed L R) := by
  have h := hllcLagFlux_eq_splitting_of_subsonic hSL hSR hρL hρR haL haR
  rwa [hllcLagFlux_def, lagrangianFlux_def, sub_eq_iff_eq_add'] at h

private lemma hllcStarStateSide_self {V : EulerPrimState} {S : ℝ} (hSu : S ≠ V.u) :
    hllcStarStateSide V S V.u = V.consState := by
  have hSu' : S - V.u ≠ 0 := sub_ne_zero.mpr hSu
  apply funext; refine forall_fin_three_riem ?_ ?_ ?_ <;>
    simp only [hllcStarStateSide_zero, hllcStarStateSide_one, hllcStarStateSide_two,
      EulerPrimState.consState_zero, EulerPrimState.consState_one, EulerPrimState.consState_two,
      mul_div_cancel_right₀ _ hSu', sub_self, zero_mul, add_zero]

/-- Identical-state consistency of `hllcContactSpeed` when $\rho > 0$ and $a > 0$. -/
theorem hllcContactSpeed_self {V : EulerPrimState} (hρ : 0 < V.ρ) (ha : 0 < V.a) :
    hllcContactSpeed V V = V.u := by
  have h2ra : -2 * V.ρ * V.a ≠ 0 := by linarith [mul_pos hρ ha]
  rw [hllcContactSpeed_def, hllcLeftSpeed_self, hllcRightSpeed_self,
    show V.p - V.p + V.ρ * V.u * (V.u - V.a - V.u) - V.ρ * V.u * (V.u + V.a - V.u) =
      (-2 * V.ρ * V.a) * V.u by ring,
    show V.ρ * (V.u - V.a - V.u) - V.ρ * (V.u + V.a - V.u) = -2 * V.ρ * V.a by ring,
    mul_div_cancel_left₀ _ h2ra]

/-- Identical-state consistency of `hllcStarPressure` when $\rho > 0$ and $a > 0$. -/
theorem hllcStarPressure_self {V : EulerPrimState} (hρ : 0 < V.ρ) (ha : 0 < V.a) :
    hllcStarPressure V V = V.p := by
  rw [hllcStarPressure_def, hllcContactSpeed_self hρ ha, sub_self, mul_zero, add_zero]

/-- Identical-state consistency of `hllcFlux` when $\rho > 0$ and $a > 0$. -/
theorem hllcFlux_self {V : EulerPrimState} (hρ : 0 < V.ρ) (ha : 0 < V.a) :
    hllcFlux V V = V.physFlux := by
  dsimp only [hllcFlux]
  rw [hllcContactSpeed_self hρ ha, hllcLeftSpeed_self, hllcRightSpeed_self,
    hllcStarStateSide_self (sub_lt_self V.u ha).ne,
    hllcStarStateSide_self (lt_add_of_pos_right V.u ha).ne']
  exact NumericalAnalysis.FiniteVolume.hllcFlux_self _ _ _ V.consState V.physFlux

/-! ### Section 4: Solver-Invariant Equilibrium Variety and Maxwellians -/

/-- Four-component cell-wise relaxation residual vector
$R_k = [\sigma_{kl} - \sigma_{lk}, 0, p^*_{lk} - p^*_{kl}, p^*_{lk} \sigma_{lk} -
p^*_{kl} \sigma_{kl}]^T$ for phase $k$. -/
def cellRelaxResidual (σkl σlk plk pkl : ℝ) : Fin 4 → ℝ :=
  ![σkl - σlk, 0, plk - pkl, plk * σlk - pkl * σkl]
theorem cellRelaxResidual_def (σkl σlk plk pkl : ℝ) :
    cellRelaxResidual σkl σlk plk pkl = ![σkl - σlk, 0, plk - pkl, plk * σlk - pkl * σkl] := rfl
@[simp, grind =] theorem cellRelaxResidual_zero (σkl σlk plk pkl : ℝ) :
    cellRelaxResidual σkl σlk plk pkl 0 = σkl - σlk := rfl
@[simp, grind =] theorem cellRelaxResidual_one (σkl σlk plk pkl : ℝ) :
    cellRelaxResidual σkl σlk plk pkl 1 = 0 := rfl
@[simp, grind =] theorem cellRelaxResidual_two (σkl σlk plk pkl : ℝ) :
    cellRelaxResidual σkl σlk plk pkl 2 = plk - pkl := rfl
@[simp, grind =] theorem cellRelaxResidual_three (σkl σlk plk pkl : ℝ) :
    cellRelaxResidual σkl σlk plk pkl 3 = plk * σlk - pkl * σkl := rfl

/-- Exact two-vector polarization decomposition of `cellRelaxResidual`. -/
theorem cellRelaxResidual_eq_linear_comb (σkl σlk plk pkl : ℝ) :
    cellRelaxResidual σkl σlk plk pkl =
      (σlk - σkl) • ![-1, 0, 0, (plk + pkl) / 2] +
        (plk - pkl) • ![0, 0, 1, (σlk + σkl) / 2] := by
  apply funext; refine forall_fin_four (by simp) (by simp) (by simp) ?_
  change plk * σlk - pkl * σkl =
    (σlk - σkl) * ((plk + pkl) / 2) + (plk - pkl) * ((σlk + σkl) / 2)
  ring

/-- Exact vanishing criterion for `cellRelaxResidual`: $\sigma_{kl} = \sigma_{lk}$ and
$p^*_{lk} = p^*_{kl}$. -/
@[simp, grind =] theorem cellRelaxResidual_eq_zero_iff {σkl σlk plk pkl : ℝ} :
    cellRelaxResidual σkl σlk plk pkl = 0 ↔ σkl = σlk ∧ plk = pkl := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have h0 := congr_fun h 0; have h2 := congr_fun h 2
    simp only [cellRelaxResidual_zero, cellRelaxResidual_two, Pi.zero_apply] at h0 h2
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h2⟩
  · subst h1 h2; apply funext; refine forall_fin_four ?_ ?_ ?_ ?_ <;> simp

/-- Lagrangian flux difference between opposite phase orientations under the flux-vector splitting
assumption (\ref{eq:RSassumption}):
$F^*_{lk} - \sigma_{lk} U^*_{lk} - (F^*_{kl} - \sigma_{kl} U^*_{kl}) =
[0, p^*_{lk} - p^*_{kl}, p^*_{lk} \sigma_{lk} - p^*_{kl} \sigma_{kl}]^T$. -/
theorem lagrangianFlux_sub_of_fluxSplitting {ι : Type*}
    {FStar UStar : ι → ι → Fin 3 → ℝ} {σ pStar : ι → ι → ℝ}
    (hsplit : ∀ p q, FStar p q = σ p q • UStar p q + pStar p q • eulerPressureDir (σ p q))
    (k l : ι) :
    lagrangianFlux (FStar l k) (UStar l k) (σ l k) -
      lagrangianFlux (FStar k l) (UStar k l) (σ k l) =
      ![0, pStar l k - pStar k l, pStar l k * σ l k - pStar k l * σ k l] := by
  rw [lagrangianFlux_def, lagrangianFlux_def, hsplit l k, hsplit k l,
    add_sub_cancel_left, add_sub_cancel_left]
  apply funext; refine forall_fin_three_riem ?_ ?_ ?_ <;>
    simp [eulerPressureDir_zero, eulerPressureDir_one, eulerPressureDir_two]

/-- Derivation of `cellRelaxResidual` directly from the interfacial flux-vector splitting
assumption (\ref{eq:RSassumption}) by pairing the topological jump $\sigma_{kl} - \sigma_{lk}$
with the three-component Lagrangian flux difference. -/
theorem cellRelaxResidual_of_fluxSplitting {ι : Type*}
    {FStar UStar : ι → ι → Fin 3 → ℝ} {σ pStar : ι → ι → ℝ}
    (hsplit : ∀ p q, FStar p q = σ p q • UStar p q + pStar p q • eulerPressureDir (σ p q))
    (k l : ι) :
    Fin.cons (σ k l - σ l k)
      (lagrangianFlux (FStar l k) (UStar l k) (σ l k) -
        lagrangianFlux (FStar k l) (UStar k l) (σ k l)) =
      cellRelaxResidual (σ k l) (σ l k) (pStar l k) (pStar k l) := by
  rw [lagrangianFlux_sub_of_fluxSplitting hsplit k l, cellRelaxResidual_def]
  apply funext; refine forall_fin_four ?_ ?_ ?_ ?_ <;> simp

/-- Continuous-limit relaxation source vector for phase $k$. -/
def contRelaxSource (μ lam pI' uI' pk pl uk ul : ℝ) : Fin 4 → ℝ :=
  ![μ * (pk - pl), 0, -lam * (uk - ul), -μ * pI' * (pk - pl) - lam * uI' * (uk - ul)]
theorem contRelaxSource_def (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxSource μ lam pI' uI' pk pl uk ul =
      ![μ * (pk - pl), 0, -lam * (uk - ul), -μ * pI' * (pk - pl) - lam * uI' * (uk - ul)] := rfl
@[simp, grind =] theorem contRelaxSource_zero (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxSource μ lam pI' uI' pk pl uk ul 0 = μ * (pk - pl) := rfl
@[simp, grind =] theorem contRelaxSource_one (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxSource μ lam pI' uI' pk pl uk ul 1 = 0 := rfl
@[simp, grind =] theorem contRelaxSource_two (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxSource μ lam pI' uI' pk pl uk ul 2 = -lam * (uk - ul) := rfl
@[simp, grind =] theorem contRelaxSource_three (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxSource μ lam pI' uI' pk pl uk ul 3 =
      -μ * pI' * (pk - pl) - lam * uI' * (uk - ul) := rfl

/-- Exact phase-swap conservation cancellation of `contRelaxSource`. -/
theorem contRelaxSource_add_swap (μ lam pI' uI' pk pl uk ul : ℝ) :
    contRelaxSource μ lam pI' uI' pk pl uk ul +
      contRelaxSource μ lam pI' uI' pl pk ul uk = 0 := by
  apply funext; refine forall_fin_four ?_ ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, Pi.zero_apply, contRelaxSource_zero, contRelaxSource_one,
      contRelaxSource_two, contRelaxSource_three] <;> ring

/-- Exact algebraic derivation of `contRelaxSource` from `cellRelaxResidual` evaluated on the
acoustic interfacial solver. -/
theorem smul_cellRelaxResidual_acoustic_eq_contRelaxSource {nIntDensity Zk Zl μ lam : ℝ}
    (hμ : μ = nIntDensity * (2 / (Zk + Zl))) (hlam : lam = Zk * Zl * μ) (pk pl uk ul : ℝ) :
    nIntDensity • cellRelaxResidual
        (acousticContactSpeed Zk Zl uk ul pk pl) (acousticContactSpeed Zl Zk ul uk pl pk)
        (acousticStarPressure Zl Zk ul uk pl pk) (acousticStarPressure Zk Zl uk ul pk pl) =
      contRelaxSource μ lam (meanInterfacialPressure Zk Zl pk pl)
        (meanInterfacialVelocity Zk Zl uk ul) pk pl uk ul := by
  subst hμ hlam
  rw [cellRelaxResidual_eq_linear_comb, acousticContactSpeed_sub_swap,
    acousticContactSpeed_add_swap, acousticStarPressure_sub_swap, acousticStarPressure_add_swap]
  apply funext; refine forall_fin_four ?_ (by simp) ?_ ?_
  · change nIntDensity * (-2 * (pk - pl) / (Zk + Zl) * -1 +
      -2 * Zk * Zl * (uk - ul) / (Zk + Zl) * 0) = nIntDensity * (2 / (Zk + Zl)) * (pk - pl)
    ring
  · change nIntDensity * (-2 * (pk - pl) / (Zk + Zl) * 0 +
      -2 * Zk * Zl * (uk - ul) / (Zk + Zl) * 1) =
      -(Zk * Zl * (nIntDensity * (2 / (Zk + Zl)))) * (uk - ul)
    ring
  · change nIntDensity * (-2 * (pk - pl) / (Zk + Zl) *
        (2 * meanInterfacialPressure Zk Zl pk pl / 2) +
      -2 * Zk * Zl * (uk - ul) / (Zk + Zl) *
        (2 * meanInterfacialVelocity Zk Zl uk ul / 2)) =
      -(nIntDensity * (2 / (Zk + Zl))) * meanInterfacialPressure Zk Zl pk pl * (pk - pl) -
        Zk * Zl * (nIntDensity * (2 / (Zk + Zl))) * meanInterfacialVelocity Zk Zl uk ul * (uk - ul)
    ring

/-- Mixin property for a contact-resolving Riemann solver $(\sigma, p^*)$ satisfying positive left
and right wave-impedance jump relations across states with positive densities and sound speeds. -/
class IsWaveConsistentContactSolver (σ pStar : EulerPrimState → EulerPrimState → ℝ) : Prop where
  /-- Existence of positive wave impedances $m_L, m_R > 0$ coupling pressure and velocity jumps. -/
  exists_pos_impedances :
    ∀ L R : EulerPrimState, 0 < L.ρ → 0 < R.ρ → 0 < L.a → 0 < R.a →
      ∃ mL > 0, ∃ mR > 0,
        pStar L R - L.p = mL * (L.u - σ L R) ∧ pStar L R - R.p = mR * (σ L R - R.u)

/-- Acoustic interfacial contact speed on `EulerPrimState`. -/
def acousticPrimContact (L R : EulerPrimState) : ℝ :=
  acousticContactSpeed L.impedance R.impedance L.u R.u L.p R.p
theorem acousticPrimContact_def (L R : EulerPrimState) :
    acousticPrimContact L R = acousticContactSpeed L.impedance R.impedance L.u R.u L.p R.p := rfl

/-- Acoustic interfacial star pressure on `EulerPrimState`. -/
def acousticPrimStarPressure (L R : EulerPrimState) : ℝ :=
  acousticStarPressure L.impedance R.impedance L.u R.u L.p R.p
theorem acousticPrimStarPressure_def (L R : EulerPrimState) :
    acousticPrimStarPressure L R =
      acousticStarPressure L.impedance R.impedance L.u R.u L.p R.p := rfl

/-- Wave-consistency instance for the acoustic interfacial Riemann solver. -/
instance instIsWaveConsistentContactSolverAcoustic :
    IsWaveConsistentContactSolver acousticPrimContact acousticPrimStarPressure where
  exists_pos_impedances L R hρL hρR haL haR := by
    have hZL := L.impedance_pos hρL haL; have hZR := R.impedance_pos hρR haR
    exact ⟨L.impedance, hZL, R.impedance, hZR,
      acousticStarPressure_sub_left (add_pos hZL hZR).ne' L.u R.u L.p R.p,
      acousticStarPressure_sub_right (add_pos hZL hZR).ne' L.u R.u L.p R.p⟩

/-- Wave-consistency instance for the Toro HLLC Riemann solver. -/
instance instIsWaveConsistentContactSolverHllc :
    IsWaveConsistentContactSolver hllcContactSpeed hllcStarPressure where
  exists_pos_impedances L R hρL hρR haL haR :=
    ⟨L.ρ * (L.u - hllcLeftSpeed L R), mul_pos hρL (sub_pos.mpr (hllcLeftSpeed_lt_left haL R)),
      R.ρ * (hllcRightSpeed L R - R.u), mul_pos hρR (sub_pos.mpr (lt_hllcRightSpeed_right L haR)),
      hllcStarPressure_sub_left L R, hllcStarPressure_sub_right hρL hρR haL haR⟩

section WaveConsistentEquilibrium

variable {σ pStar : EulerPrimState → EulerPrimState → ℝ} [IsWaveConsistentContactSolver σ pStar]

/-- At mechanical equilibrium ($u_L = u_R$, $p_L = p_R$), any wave-consistent solver satisfies
$\sigma(L, R) = u_L$ and $p^*(L, R) = p_L$ when $\rho_L, \rho_R, a_L, a_R > 0$. -/
theorem eq_vel_and_pressure_of_mechEquil {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a)
    (hu : L.u = R.u) (hp : L.p = R.p) : σ L R = L.u ∧ pStar L R = L.p := by
  rcases IsWaveConsistentContactSolver.exists_pos_impedances (σ := σ) (pStar := pStar)
      L R hρL hρR haL haR with ⟨mL, hmL, mR, hmR, hL, hR⟩
  have hσ : σ L R = L.u := by nlinarith
  exact ⟨hσ, by linarith [show mL * (L.u - σ L R) = 0 by rw [hσ, sub_self, mul_zero]]⟩

/-- Solver-invariant characterization of the relaxation equilibrium variety: `cellRelaxResidual`
vanishes if and only if $u_L = u_R$ and $p_L = p_R$. -/
theorem cellRelaxResidual_eq_zero_iff_mechEquil {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    cellRelaxResidual (σ L R) (σ R L) (pStar R L) (pStar L R) = 0 ↔ L.u = R.u ∧ L.p = R.p := by
  rw [cellRelaxResidual_eq_zero_iff]
  refine ⟨fun ⟨hσ, hpStar⟩ ↦ ?_, fun ⟨hu, hp⟩ ↦ ?_⟩
  · rcases IsWaveConsistentContactSolver.exists_pos_impedances (σ := σ) (pStar := pStar)
        L R hρL hρR haL haR with ⟨mL, hmL, mR, hmR, hLR_L, hLR_R⟩
    rcases IsWaveConsistentContactSolver.exists_pos_impedances (σ := σ) (pStar := pStar)
        R L hρR hρL haR haL with ⟨nR, hnR, nL, hnL, hRL_R, hRL_L⟩
    have huL : σ L R = L.u := by nlinarith
    have huR : σ L R = R.u := by nlinarith
    have hpL : pStar L R = L.p := by
      linarith [show mL * (L.u - σ L R) = 0 by rw [huL, sub_self, mul_zero]]
    have hpR : pStar L R = R.p := by
      linarith [show mR * (σ L R - R.u) = 0 by rw [huR, sub_self, mul_zero]]
    exact ⟨huL.symm.trans huR, hpL.symm.trans hpR⟩
  · rcases eq_vel_and_pressure_of_mechEquil (σ := σ) (pStar := pStar) hρL hρR haL haR hu hp with
      ⟨hσLR, hpLR⟩
    rcases eq_vel_and_pressure_of_mechEquil (σ := σ) (pStar := pStar)
        hρR hρL haR haL hu.symm hp.symm with ⟨hσRL, hpRL⟩
    exact ⟨by linarith, by linarith⟩

end WaveConsistentEquilibrium

/-- Mechanical-equilibrium characterization for the acoustic interfacial Riemann solver. -/
theorem acoustic_cellRelaxResidual_eq_zero_iff {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    cellRelaxResidual (acousticPrimContact L R) (acousticPrimContact R L)
        (acousticPrimStarPressure R L) (acousticPrimStarPressure L R) = 0 ↔
      L.u = R.u ∧ L.p = R.p :=
  cellRelaxResidual_eq_zero_iff_mechEquil hρL hρR haL haR

/-- Mechanical-equilibrium characterization for the Toro HLLC Riemann solver. -/
theorem hllc_cellRelaxResidual_eq_zero_iff {L R : EulerPrimState}
    (hρL : 0 < L.ρ) (hρR : 0 < R.ρ) (haL : 0 < L.a) (haR : 0 < R.a) :
    cellRelaxResidual (hllcContactSpeed L R) (hllcContactSpeed R L)
        (hllcStarPressure R L) (hllcStarPressure L R) = 0 ↔ L.u = R.u ∧ L.p = R.p :=
  cellRelaxResidual_eq_zero_iff_mechEquil hρL hρR haL haR

/-- Exact Lax–Toro pressure-velocity wave curve $f(p^*; V, \gamma, \pi_0)$ for a stiffened gas
($p < p^*$ shock branch; $p^* \le p$ rarefaction/sonic branch). -/
def stiffenedGasExactWaveFunc (γ π₀ : ℝ) (V : EulerPrimState) (pStar : ℝ) : ℝ :=
  if V.p < pStar then
    (pStar - V.p) *
      Real.sqrt ((2 / ((γ + 1) * V.ρ)) / (pStar + π₀ + ((γ - 1) / (γ + 1)) * (V.p + π₀)))
  else
    (2 * V.a / (γ - 1)) * (((pStar + π₀) / (V.p + π₀)) ^ ((γ - 1) / (2 * γ)) - 1)

theorem stiffenedGasExactWaveFunc_def (γ π₀ : ℝ) (V : EulerPrimState) (pStar : ℝ) :
    stiffenedGasExactWaveFunc γ π₀ V pStar =
      if V.p < pStar then
        (pStar - V.p) *
          Real.sqrt ((2 / ((γ + 1) * V.ρ)) / (pStar + π₀ + ((γ - 1) / (γ + 1)) * (V.p + π₀)))
      else
        (2 * V.a / (γ - 1)) * (((pStar + π₀) / (V.p + π₀)) ^ ((γ - 1) / (2 * γ)) - 1) := rfl

/-- Shock-branch evaluation ($V.p < p^*$) of `stiffenedGasExactWaveFunc`. -/
theorem stiffenedGasExactWaveFunc_of_lt {γ π₀ : ℝ} {V : EulerPrimState} {pStar : ℝ}
    (h : V.p < pStar) :
    stiffenedGasExactWaveFunc γ π₀ V pStar =
      (pStar - V.p) *
        Real.sqrt ((2 / ((γ + 1) * V.ρ)) / (pStar + π₀ + ((γ - 1) / (γ + 1)) * (V.p + π₀))) := by
  rw [stiffenedGasExactWaveFunc_def]; split_ifs; rfl

/-- Rarefaction/sonic-branch evaluation ($p^* \le V.p$) of `stiffenedGasExactWaveFunc`. -/
theorem stiffenedGasExactWaveFunc_of_le {γ π₀ : ℝ} {V : EulerPrimState} {pStar : ℝ}
    (h : pStar ≤ V.p) :
    stiffenedGasExactWaveFunc γ π₀ V pStar =
      (2 * V.a / (γ - 1)) * (((pStar + π₀) / (V.p + π₀)) ^ ((γ - 1) / (2 * γ)) - 1) := by
  rw [stiffenedGasExactWaveFunc_def]; split_ifs with hlt
  · exact (not_le.mpr hlt h).elim
  · rfl

/-- Vanishing of `stiffenedGasExactWaveFunc` at the reference state pressure $p^* = V.p$ when
$V.p + \pi_0 \ne 0$. -/
@[simp, grind =] theorem stiffenedGasExactWaveFunc_self {γ π₀ : ℝ} {V : EulerPrimState}
    (hp : V.p + π₀ ≠ 0) :
    stiffenedGasExactWaveFunc γ π₀ V V.p = 0 := by
  rw [stiffenedGasExactWaveFunc_of_le le_rfl, div_self hp, Real.one_rpow, sub_self, mul_zero]

/-- Strict positivity of the nonlinear wave impedance $m > 0$ satisfying
$p^* - V.p = m \cdot f(p^*; V, \gamma, \pi_0)$ across shock ($V.p < p^*$), sonic ($p^* = V.p$),
and rarefaction ($p^* < V.p$) regimes for a stiffened gas. -/
theorem exists_pos_impedance_stiffenedGasExactWaveFunc {γ π₀ : ℝ} {V : EulerPrimState} {pStar : ℝ}
    (hγ : 1 < γ) (hρ : 0 < V.ρ) (hp : 0 < V.p + π₀)
    (ha : V.a = stiffenedGasSoundSpeed γ π₀ V.ρ V.p) (hpStar : 0 < pStar + π₀) :
    ∃ m > 0, pStar - V.p = m * stiffenedGasExactWaveFunc γ π₀ V pStar := by
  rcases lt_trichotomy V.p pStar with hlt | rfl | hlt
  · rw [stiffenedGasExactWaveFunc_of_lt hlt]
    have hγ1 : 0 < γ + 1 := by linarith
    have hγsub : 0 < γ - 1 := sub_pos.mpr hγ
    have hrad : 0 < (2 / ((γ + 1) * V.ρ)) /
        (pStar + π₀ + ((γ - 1) / (γ + 1)) * (V.p + π₀)) := by positivity
    have hsqrt : 0 < Real.sqrt ((2 / ((γ + 1) * V.ρ)) /
        (pStar + π₀ + ((γ - 1) / (γ + 1)) * (V.p + π₀))) := Real.sqrt_pos.mpr hrad
    refine ⟨(Real.sqrt ((2 / ((γ + 1) * V.ρ)) /
      (pStar + π₀ + ((γ - 1) / (γ + 1)) * (V.p + π₀))))⁻¹, inv_pos.mpr hsqrt, ?_⟩
    rw [← mul_assoc, mul_comm _ (pStar - V.p), mul_assoc, inv_mul_cancel₀ hsqrt.ne', mul_one]
  · rw [stiffenedGasExactWaveFunc_self hp.ne']
    exact ⟨1, zero_lt_one, by ring⟩
  · rw [stiffenedGasExactWaveFunc_of_le hlt.le]
    set α : ℝ := (γ - 1) / (2 * γ)
    let g : ℝ → ℝ := fun q ↦ (q + π₀) ^ α
    have hg_deriv : ∀ q, 0 < q + π₀ → HasDerivAt g (α * (q + π₀) ^ (α - 1)) q := fun q hq ↦
      (((hasDerivAt_id q).add_const π₀).rpow (hasDerivAt_const q α) hq).congr_deriv
        (by dsimp only [id]; rw [add_comm q π₀]; ring)
    have hg_cont : ContinuousOn g (Set.Icc pStar V.p) := fun q hq ↦
      (hg_deriv q (by linarith [hq.1, hpStar])).continuousAt.continuousWithinAt
    have hg_ioo : ∀ q ∈ Set.Ioo pStar V.p, HasDerivAt g (α * (q + π₀) ^ (α - 1)) q :=
      fun q hq ↦ hg_deriv q (by linarith [hq.1, hpStar])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun q ↦ α * (q + π₀) ^ (α - 1)) hlt hg_cont hg_ioo
    have hVp_sub_ne : V.p - pStar ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hdiff : g pStar - g V.p = α * (c + π₀) ^ (α - 1) * (pStar - V.p) := by
      have h1 : α * (c + π₀) ^ (α - 1) * (V.p - pStar) = g V.p - g pStar :=
        (eq_div_iff hVp_sub_ne).mp hslope
      linarith
    have ha_pos : 0 < V.a := ha ▸ stiffenedGasSoundSpeed_pos hγ hρ hp
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ
    have hγ_sub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
    have hc_pos : 0 < c + π₀ := by linarith [hc.1, hpStar]
    have hVp_rpow_pos : 0 < (V.p + π₀) ^ α := Real.rpow_pos_of_pos hp α
    have hc_rpow_pos : 0 < (c + π₀) ^ (α - 1) := Real.rpow_pos_of_pos hc_pos (α - 1)
    set K : ℝ := (V.a / γ) * ((c + π₀) ^ (α - 1) / (V.p + π₀) ^ α)
    have hK_pos : 0 < K := by positivity
    have hwave : (2 * V.a / (γ - 1)) * (((pStar + π₀) / (V.p + π₀)) ^ α - 1) =
        K * (pStar - V.p) := by
      have hdiv_rpow : ((pStar + π₀) / (V.p + π₀)) ^ α = g pStar / g V.p :=
        Real.div_rpow hpStar.le hp.le α
      have hVp_ne : g V.p ≠ 0 := hVp_rpow_pos.ne'
      rw [hdiv_rpow, div_sub_one hVp_ne, hdiff]
      simp only [K, α, g]
      field_simp [hγ_sub, hγ_pos.ne', hVp_ne]
    refine ⟨K⁻¹, inv_pos.mpr hK_pos, ?_⟩
    rw [hwave, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]

private lemma eq_of_pos_impedances_pair {pStar σ u p m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ : pStar - p = m₁ * (u - σ)) (h₂ : pStar - p = m₂ * (σ - u)) :
    σ = u ∧ pStar = p := by
  have hσ : σ = u := by nlinarith
  exact ⟨hσ, by linarith [show m₁ * (u - σ) = 0 by rw [hσ, sub_self, mul_zero]]⟩

/-- Mechanical-equilibrium characterization for the exact stiffened-gas Riemann solver: for any
star-region solver $(\sigma_{\mathrm{exact}}, p^*_{\mathrm{exact}})$ satisfying positive-pressure
exact Riemann wave-curve jump relations across `(L, R)` and `(R, L)`, `cellRelaxResidual` vanishes
if and only if $u_L = u_R$ and $p_L = p_R$. -/
theorem exactRiemann_mechEquil_of_root {L R : EulerPrimState} {γL πL γR πR : ℝ}
    {σExact pExact : EulerPrimState → EulerPrimState → ℝ}
    (hγL : 1 < γL) (hγR : 1 < γR) (hρL : 0 < L.ρ) (hρR : 0 < R.ρ)
    (hpL : 0 < L.p + πL) (hpR : 0 < R.p + πR)
    (haL : L.a = stiffenedGasSoundSpeed γL πL L.ρ L.p)
    (haR : R.a = stiffenedGasSoundSpeed γR πR R.ρ R.p)
    (hpLR_L : 0 < pExact L R + πL) (hpLR_R : 0 < pExact L R + πR)
    (hpRL_R : 0 < pExact R L + πR) (hpRL_L : 0 < pExact R L + πL)
    (hσLR_L : σExact L R = L.u - stiffenedGasExactWaveFunc γL πL L (pExact L R))
    (hσLR_R : σExact L R = R.u + stiffenedGasExactWaveFunc γR πR R (pExact L R))
    (hσRL_R : σExact R L = R.u - stiffenedGasExactWaveFunc γR πR R (pExact R L))
    (hσRL_L : σExact R L = L.u + stiffenedGasExactWaveFunc γL πL L (pExact R L)) :
    cellRelaxResidual (σExact L R) (σExact R L) (pExact R L) (pExact L R) = 0 ↔
      L.u = R.u ∧ L.p = R.p := by
  obtain ⟨mL, hmL, hLR_L⟩ :=
    exists_pos_impedance_stiffenedGasExactWaveFunc hγL hρL hpL haL hpLR_L
  obtain ⟨mR, hmR, hLR_R⟩ :=
    exists_pos_impedance_stiffenedGasExactWaveFunc hγR hρR hpR haR hpLR_R
  obtain ⟨nR, hnR, hRL_R⟩ :=
    exists_pos_impedance_stiffenedGasExactWaveFunc hγR hρR hpR haR hpRL_R
  obtain ⟨nL, hnL, hRL_L⟩ :=
    exists_pos_impedance_stiffenedGasExactWaveFunc hγL hρL hpL haL hpRL_L
  have h1 : pExact L R - L.p = mL * (L.u - σExact L R) := by
    rw [hLR_L, hσLR_L, sub_sub_cancel]
  have h2 : pExact L R - R.p = mR * (σExact L R - R.u) := by
    rw [hLR_R, hσLR_R, add_sub_cancel_left]
  have h3 : pExact R L - R.p = nR * (R.u - σExact R L) := by
    rw [hRL_R, hσRL_R, sub_sub_cancel]
  have h4 : pExact R L - L.p = nL * (σExact R L - L.u) := by
    rw [hRL_L, hσRL_L, add_sub_cancel_left]
  rw [cellRelaxResidual_eq_zero_iff]
  refine ⟨fun ⟨hσ, hpStar⟩ ↦ ?_, fun ⟨hu, hp⟩ ↦ ?_⟩
  · have h4' : pExact L R - L.p = nL * (σExact L R - L.u) := by
      simpa only [← hσ, ← hpStar] using h4
    have h3' : pExact L R - R.p = nR * (R.u - σExact L R) := by
      simpa only [← hσ, ← hpStar] using h3
    obtain ⟨huL, hpL'⟩ := eq_of_pos_impedances_pair hmL hnL h1 h4'
    obtain ⟨huR, hpR'⟩ := eq_of_pos_impedances_pair hnR hmR h3' h2
    exact ⟨huL.symm.trans huR, hpL'.symm.trans hpR'⟩
  · have h2' : pExact L R - L.p = mR * (σExact L R - L.u) := by
      simpa only [← hu, ← hp] using h2
    have h3' : pExact R L - L.p = nR * (L.u - σExact R L) := by
      simpa only [← hu, ← hp] using h3
    have h4' : pExact R L - L.p = nL * (σExact R L - L.u) := by
      simpa only [← hu, ← hp] using h4
    obtain ⟨hσLR, hpLR⟩ := eq_of_pos_impedances_pair hmL hmR h1 h2'
    obtain ⟨hσRL, hpRL⟩ := eq_of_pos_impedances_pair hnR hnL h3' h4'
    exact ⟨hσLR.trans hσRL.symm, hpRL.trans hpLR.symm⟩

private lemma stiffenedGasExactWaveFunc_rat_shock (u : ℝ) :
    stiffenedGasExactWaveFunc 2 0 (stiffenedGasPrimState 2 0 1 u 1) (7 / 3) = 2 / 3 := by
  rw [stiffenedGasExactWaveFunc_of_lt (by norm_num)]
  simp only [stiffenedGasPrimState_ρ, stiffenedGasPrimState_p]
  have hsqrt : Real.sqrt
      ((2 / (((2 : ℝ) + 1) * 1)) / (7 / 3 + 0 + ((2 - 1) / (2 + 1)) * (1 + 0))) = 1 / 2 := by
    rw [show (2 / (((2 : ℝ) + 1) * 1)) / (7 / 3 + 0 + ((2 - 1) / (2 + 1)) * (1 + 0)) =
        (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

/-- Explicit rational non-equilibrium witness ($\gamma = 2$, $\pi_0 = 0$, $\rho = 1$, $p = 1$,
$u_L = 2/3$, $u_R = -2/3$, $p^*_{LR} = 7/3$, $\sigma^*_{LR} = 0$, and double-rarefaction reverse
pressure $p^*_{RL} = (1 - 1 / (3 \sqrt{2}))^4$) satisfying every hypothesis of
`exactRiemann_mechEquil_of_root` with nonvanishing `cellRelaxResidual` and $u_L \ne u_R$. -/
theorem exists_exactRiemann_nonEquil_witness :
    ∃ (L R : EulerPrimState) (γL πL γR πR : ℝ)
      (σExact pExact : EulerPrimState → EulerPrimState → ℝ),
      1 < γL ∧ 1 < γR ∧ 0 < L.ρ ∧ 0 < R.ρ ∧ 0 < L.p + πL ∧ 0 < R.p + πR ∧
      L.a = stiffenedGasSoundSpeed γL πL L.ρ L.p ∧
      R.a = stiffenedGasSoundSpeed γR πR R.ρ R.p ∧
      0 < pExact L R + πL ∧ 0 < pExact L R + πR ∧
      0 < pExact R L + πR ∧ 0 < pExact R L + πL ∧
      σExact L R = L.u - stiffenedGasExactWaveFunc γL πL L (pExact L R) ∧
      σExact L R = R.u + stiffenedGasExactWaveFunc γR πR R (pExact L R) ∧
      σExact R L = R.u - stiffenedGasExactWaveFunc γR πR R (pExact R L) ∧
      σExact R L = L.u + stiffenedGasExactWaveFunc γL πL L (pExact R L) ∧
      pExact L R = 7 / 3 ∧ σExact L R = 0 ∧
      cellRelaxResidual (σExact L R) (σExact R L) (pExact R L) (pExact L R) ≠ 0 ∧
      L.u ≠ R.u := by
  let L : EulerPrimState := stiffenedGasPrimState 2 0 1 (2 / 3) 1
  let R : EulerPrimState := stiffenedGasPrimState 2 0 1 (-2 / 3) 1
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h3sqrt2_gt : 1 < 3 * Real.sqrt 2 := by nlinarith
  let q : ℝ := 1 - 1 / (3 * Real.sqrt 2)
  have hq_pos : 0 < q := sub_pos.mpr ((div_lt_one (by positivity)).mpr h3sqrt2_gt)
  have hq_lt : q < 1 := sub_lt_self 1 (by positivity)
  let pRL : ℝ := q ^ 4
  have hpRL_pos : 0 < pRL := pow_pos hq_pos 4
  have hpRL_lt : pRL < 1 := pow_lt_one₀ hq_pos.le hq_lt (by norm_num)
  have hwave_raref : ∀ u : ℝ,
      stiffenedGasExactWaveFunc 2 0 (stiffenedGasPrimState 2 0 1 u 1) pRL = -2 / 3 := by
    intro u
    rw [stiffenedGasExactWaveFunc_of_le hpRL_lt.le]
    simp only [stiffenedGasPrimState_a, stiffenedGasPrimState_p, stiffenedGasSoundSpeed_def,
      stiffenedGasSoundSpeedSq_def]
    have ha_eq : Real.sqrt (2 * (1 + 0) / 1) = Real.sqrt 2 := by norm_num
    have hdiv_eq : (pRL + 0) / ((1 : ℝ) + 0) = q ^ 4 := by simp [pRL]
    have hrpow : (q ^ 4) ^ (((2 : ℝ) - 1) / (2 * 2)) = q := by
      rw [← Real.rpow_natCast q 4, ← Real.rpow_mul hq_pos.le,
        show ((4 : ℕ) : ℝ) * (((2 : ℝ) - 1) / (2 * 2)) = 1 by norm_num, Real.rpow_one]
    rw [ha_eq, hdiv_eq, hrpow]
    dsimp only [q]
    field_simp [hsqrt2_pos.ne']
    ring
  let σExact : EulerPrimState → EulerPrimState → ℝ := fun _ _ ↦ 0
  let pExact : EulerPrimState → EulerPrimState → ℝ :=
    fun V₁ V₂ ↦ if V₁.u > V₂.u then 7 / 3 else pRL
  have hpLR : pExact L R = 7 / 3 := by
    dsimp only [pExact]; split_ifs with h
    · rfl
    · exfalso; exact h (by norm_num [L, R])
  have hpRL : pExact R L = pRL := by
    dsimp only [pExact]; split_ifs with h
    · exfalso; norm_num [L, R] at h
    · rfl
  refine ⟨L, R, 2, 0, 2, 0, σExact, pExact, by norm_num, by norm_num,
    by norm_num [L], by norm_num [R], by norm_num [L], by norm_num [R],
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpLR, rfl, ?_, by norm_num [L, R]⟩
  · rw [hpLR]; norm_num
  · rw [hpLR]; norm_num
  · rw [hpRL, add_zero]; exact hpRL_pos
  · rw [hpRL, add_zero]; exact hpRL_pos
  · rw [hpLR]; dsimp only [σExact, L]; rw [stiffenedGasExactWaveFunc_rat_shock]; norm_num
  · rw [hpLR]; dsimp only [σExact, R]; rw [stiffenedGasExactWaveFunc_rat_shock]; norm_num
  · rw [hpRL]; dsimp only [σExact, R]; rw [hwave_raref]; norm_num
  · rw [hpRL]; dsimp only [σExact, L]; rw [hwave_raref]; norm_num
  · intro hres
    have hEq := ((exactRiemann_mechEquil_of_root (L := L) (R := R) (γL := 2) (πL := 0)
      (γR := 2) (πR := 0) (σExact := σExact) (pExact := pExact)
      (by norm_num) (by norm_num) (by norm_num [L]) (by norm_num [R])
      (by norm_num [L]) (by norm_num [R]) rfl rfl
      (by rw [hpLR]; norm_num) (by rw [hpLR]; norm_num)
      (by rw [hpRL, add_zero]; exact hpRL_pos) (by rw [hpRL, add_zero]; exact hpRL_pos)
      (by rw [hpLR]; dsimp only [σExact, L]; rw [stiffenedGasExactWaveFunc_rat_shock]; norm_num)
      (by rw [hpLR]; dsimp only [σExact, R]; rw [stiffenedGasExactWaveFunc_rat_shock]; norm_num)
      (by rw [hpRL]; dsimp only [σExact, R]; rw [hwave_raref]; norm_num)
      (by rw [hpRL]; dsimp only [σExact, L]; rw [hwave_raref]; norm_num)).mp hres).1
    norm_num [L, R] at hEq

/-- Explicit two-phase mechanical-equilibrium witness ($\gamma_L = 2$, $\pi_L = 0$, $\rho_L = 1$,
$\gamma_R = 7/5$, $\pi_R = 1$, $\rho_R = 5$, shared velocity $u = 2/3$, shared pressure $p = 1$,
star pressure $p^* = 1$, contact speed $\sigma^* = 2/3$) satisfying every hypothesis of
`exactRiemann_mechEquil_of_root` with vanishing `cellRelaxResidual`, $u_L = u_R$, $p_L = p_R$, and
distinct phasic densities $\rho_L \ne \rho_R$. -/
theorem exists_exactRiemann_equil_witness :
    ∃ (L R : EulerPrimState) (γL πL γR πR : ℝ)
      (σExact pExact : EulerPrimState → EulerPrimState → ℝ),
      1 < γL ∧ 1 < γR ∧ 0 < L.ρ ∧ 0 < R.ρ ∧ 0 < L.p + πL ∧ 0 < R.p + πR ∧
      L.a = stiffenedGasSoundSpeed γL πL L.ρ L.p ∧
      R.a = stiffenedGasSoundSpeed γR πR R.ρ R.p ∧
      0 < pExact L R + πL ∧ 0 < pExact L R + πR ∧
      0 < pExact R L + πR ∧ 0 < pExact R L + πL ∧
      σExact L R = L.u - stiffenedGasExactWaveFunc γL πL L (pExact L R) ∧
      σExact L R = R.u + stiffenedGasExactWaveFunc γR πR R (pExact L R) ∧
      σExact R L = R.u - stiffenedGasExactWaveFunc γR πR R (pExact R L) ∧
      σExact R L = L.u + stiffenedGasExactWaveFunc γL πL L (pExact R L) ∧
      cellRelaxResidual (σExact L R) (σExact R L) (pExact R L) (pExact L R) = 0 ∧
      L.u = R.u ∧ L.p = R.p ∧ L.ρ ≠ R.ρ := by
  let L : EulerPrimState := stiffenedGasPrimState 2 0 1 (2 / 3) 1
  let R : EulerPrimState := stiffenedGasPrimState (7 / 5) 1 5 (2 / 3) 1
  let σExact : EulerPrimState → EulerPrimState → ℝ := fun _ _ ↦ 2 / 3
  let pExact : EulerPrimState → EulerPrimState → ℝ := fun _ _ ↦ 1
  have hwL : stiffenedGasExactWaveFunc 2 0 L 1 = 0 :=
    stiffenedGasExactWaveFunc_self (by norm_num [L])
  have hwR : stiffenedGasExactWaveFunc (7 / 5) 1 R 1 = 0 :=
    stiffenedGasExactWaveFunc_self (by norm_num [R])
  refine ⟨L, R, 2, 0, 7 / 5, 1, σExact, pExact, by norm_num, by norm_num,
    by norm_num [L], by norm_num [R], by norm_num [L], by norm_num [R],
    rfl, rfl, by norm_num [pExact], by norm_num [pExact],
    by norm_num [pExact], by norm_num [pExact],
    ?_, ?_, ?_, ?_, ?_, rfl, rfl, by norm_num [L, R]⟩
  · dsimp only [σExact, pExact]; rw [hwL, sub_zero]; rfl
  · dsimp only [σExact, pExact]; rw [hwR, add_zero]; rfl
  · dsimp only [σExact, pExact]; rw [hwR, sub_zero]; rfl
  · dsimp only [σExact, pExact]; rw [hwL, add_zero]; rfl
  · rw [cellRelaxResidual_eq_zero_iff]; exact ⟨rfl, rfl⟩

/-- Benchmark gas–liquid witness showing that the acoustic and HLLC solvers share the exact same
equilibrium criterion yet predict strictly different off-equilibrium contact speeds at $u = 500$. -/
theorem acousticPrimContact_sec5_ne_hllcContactSpeed_sec5 :
    (cellRelaxResidual
        (acousticPrimContact (sec5GasPrimState 500) (sec5LiquidPrimState 500))
        (acousticPrimContact (sec5LiquidPrimState 500) (sec5GasPrimState 500))
        (acousticPrimStarPressure (sec5LiquidPrimState 500) (sec5GasPrimState 500))
        (acousticPrimStarPressure (sec5GasPrimState 500) (sec5LiquidPrimState 500)) = 0 ↔
      cellRelaxResidual
        (hllcContactSpeed (sec5GasPrimState 500) (sec5LiquidPrimState 500))
        (hllcContactSpeed (sec5LiquidPrimState 500) (sec5GasPrimState 500))
        (hllcStarPressure (sec5LiquidPrimState 500) (sec5GasPrimState 500))
        (hllcStarPressure (sec5GasPrimState 500) (sec5LiquidPrimState 500)) = 0) ∧
    acousticPrimContact (sec5GasPrimState 500) (sec5LiquidPrimState 500) ≠
      hllcContactSpeed (sec5GasPrimState 500) (sec5LiquidPrimState 500) := by
  refine ⟨(acoustic_cellRelaxResidual_eq_zero_iff (by simp) (by simp) (by simp) (by simp)).trans
    (hllc_cellRelaxResidual_eq_zero_iff (by simp) (by simp) (by simp) (by simp)).symm, ?_⟩
  rw [acousticPrimContact_def, acousticContactSpeed_def, acousticSymSpeed_def,
    meanInterfacialVelocity_def, acousticAntiSymSpeed_def, hllcContactSpeed_def,
    hllcLeftSpeed_def, hllcRightSpeed_def, sec5GasPrimState_impedance,
    sec5LiquidPrimState_impedance, sec5GasPrimState_ρ, sec5GasPrimState_u, sec5GasPrimState_p,
    sec5GasPrimState_a, sec5LiquidPrimState_ρ, sec5LiquidPrimState_u, sec5LiquidPrimState_p,
    sec5LiquidPrimState_a]; norm_num

/-- Phasic mass invariance on a preconnected time interval under zero within-set derivative. -/
theorem phasicMass_const_of_hasDerivWithinAt_zero {m : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) (hm : ∀ t ∈ s, HasDerivWithinAt m 0 s t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) : m t₁ = m t₂ := by
  have hnorm : ‖m t₁ - m t₂‖ ≤ 0 * ‖t₁ - t₂‖ :=
    hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hm (fun _ _ ↦ by simp) ht₂ ht₁
  simpa [sub_eq_zero] using hnorm

/-- Relaxed volume fraction $\alpha_k^\infty = \alpha_k^0 \rho_k^0 / \rho_k^\infty$. -/
def relaxedVolFrac (α₀ ρ₀ ρInf : ℝ) : ℝ := α₀ * ρ₀ / ρInf
theorem relaxedVolFrac_def (α₀ ρ₀ ρInf : ℝ) : relaxedVolFrac α₀ ρ₀ ρInf = α₀ * ρ₀ / ρInf := rfl

/-- Under the relaxation ODE mass equation $\frac{d}{dt}(\alpha_k \rho_k) = \lambda R_{k,1} = 0$ on
a preconnected set `s`, $\alpha(t_\infty) = \mathrm{relaxedVolFrac}(\alpha(t_0), \rho(t_0),
\rho(t_\infty))$ whenever $\rho(t_\infty) \ne 0$. -/
theorem eq_relaxedVolFrac_of_hasDerivWithinAt_zero {α ρ lam σkl σlk plk pkl : ℝ → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s)
    (hm : ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ α τ * ρ τ)
      (lam t * cellRelaxResidual (σkl t) (σlk t) (plk t) (pkl t) 1) s t)
    {t₀ tInf : ℝ} (ht₀ : t₀ ∈ s) (htInf : tInf ∈ s) (hρInf : ρ tInf ≠ 0) :
    α tInf = relaxedVolFrac (α t₀) (ρ t₀) (ρ tInf) := by
  have hconst : α tInf * ρ tInf = α t₀ * ρ t₀ :=
    phasicMass_const_of_hasDerivWithinAt_zero hs (fun t ht ↦ by simpa using hm t ht) htInf ht₀
  rw [relaxedVolFrac_def, ← hconst, mul_div_cancel_right₀ _ hρInf]

/-- Primitive Maxwellian embedding $M^{\mathbf{V}} : (\alpha_1, \rho_1, S, p, \alpha_2, \rho_2)
\mapsto (\alpha_1, \rho_1, S, p, \alpha_2, \rho_2, S, p)$. -/
def primMaxwellian (u : Fin 6 → ℝ) : Fin 8 → ℝ := ![u 0, u 1, u 2, u 3, u 4, u 5, u 2, u 3]
theorem primMaxwellian_def (u : Fin 6 → ℝ) :
    primMaxwellian u = ![u 0, u 1, u 2, u 3, u 4, u 5, u 2, u 3] := rfl
@[simp, grind =] theorem primMaxwellian_zero (u : Fin 6 → ℝ) : primMaxwellian u 0 = u 0 := rfl
@[simp, grind =] theorem primMaxwellian_one (u : Fin 6 → ℝ) : primMaxwellian u 1 = u 1 := rfl
@[simp, grind =] theorem primMaxwellian_two (u : Fin 6 → ℝ) : primMaxwellian u 2 = u 2 := rfl
@[simp, grind =] theorem primMaxwellian_three (u : Fin 6 → ℝ) : primMaxwellian u 3 = u 3 := rfl
@[simp, grind =] theorem primMaxwellian_four (u : Fin 6 → ℝ) : primMaxwellian u 4 = u 4 := rfl
@[simp, grind =] theorem primMaxwellian_five (u : Fin 6 → ℝ) : primMaxwellian u 5 = u 5 := rfl
@[simp, grind =] theorem primMaxwellian_six (u : Fin 6 → ℝ) : primMaxwellian u 6 = u 2 := rfl
@[simp, grind =] theorem primMaxwellian_seven (u : Fin 6 → ℝ) : primMaxwellian u 7 = u 3 := rfl

/-- Conservative Maxwellian embedding $M^{\mathbf{U}}$ under phase equations of state `eos`. -/
def consMaxwellian (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) : Fin 8 → ℝ :=
  ![u 0, u 0 * u 1, u 0 * u 1 * u 2, u 0 * u 1 * specificTotalEnergy (eos 0 (u 1) (u 3)) (u 2),
    u 4, u 4 * u 5, u 4 * u 5 * u 2, u 4 * u 5 * specificTotalEnergy (eos 1 (u 5) (u 3)) (u 2)]
theorem consMaxwellian_def (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) : consMaxwellian eos u =
    ![u 0, u 0 * u 1, u 0 * u 1 * u 2, u 0 * u 1 * specificTotalEnergy (eos 0 (u 1) (u 3)) (u 2),
      u 4, u 4 * u 5, u 4 * u 5 * u 2,
      u 4 * u 5 * specificTotalEnergy (eos 1 (u 5) (u 3)) (u 2)] := rfl
@[simp, grind =] theorem consMaxwellian_zero (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 0 = u 0 := rfl
@[simp, grind =] theorem consMaxwellian_one (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 1 = u 0 * u 1 := rfl
@[simp, grind =] theorem consMaxwellian_two (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 2 = u 0 * u 1 * u 2 := rfl
@[simp, grind =] theorem consMaxwellian_three (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 3 = u 0 * u 1 * specificTotalEnergy (eos 0 (u 1) (u 3)) (u 2) := rfl
@[simp, grind =] theorem consMaxwellian_four (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 4 = u 4 := rfl
@[simp, grind =] theorem consMaxwellian_five (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 5 = u 4 * u 5 := rfl
@[simp, grind =] theorem consMaxwellian_six (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 6 = u 4 * u 5 * u 2 := rfl
@[simp, grind =] theorem consMaxwellian_seven (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) :
    consMaxwellian eos u 7 = u 4 * u 5 * specificTotalEnergy (eos 1 (u 5) (u 3)) (u 2) := rfl

/-- Single-phase `EulerPrimState` of phase `k : Fin 2` induced by reduced Maxwellian variables `u`
and equations of state `eos`. -/
def maxwellianPhaseState (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) (k : Fin 2) : EulerPrimState :=
  let ρk := if k = 0 then u 1 else u 5
  ⟨ρk, u 2, u 3, eos k ρk (u 3), thermoSoundSpeed (eos k) ρk (u 3)⟩
theorem maxwellianPhaseState_def (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) (k : Fin 2) :
    maxwellianPhaseState eos u k = let ρk := if k = 0 then u 1 else u 5
      ⟨ρk, u 2, u 3, eos k ρk (u 3), thermoSoundSpeed (eos k) ρk (u 3)⟩ := rfl
@[simp, grind =] theorem maxwellianPhaseState_u (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ)
    (k : Fin 2) : (maxwellianPhaseState eos u k).u = u 2 := rfl
@[simp, grind =] theorem maxwellianPhaseState_p (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ)
    (k : Fin 2) : (maxwellianPhaseState eos u k).p = u 3 := rfl

/-- Phase `0` conservative block of `consMaxwellian` equals $\alpha_1 \mathbf{U}_1^\infty$. -/
theorem consMaxwellian_phaseZero_block (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) (m : Fin 3) :
    consMaxwellian eos u ⟨m.1 + 1, by omega⟩ =
      (u 0 • (maxwellianPhaseState eos u 0).consState) m := by
  revert m; refine forall_fin_three_riem ?_ ?_ ?_ <;>
    simp [maxwellianPhaseState_def, EulerPrimState.totalEnergy_def, mul_assoc]

/-- Phase `1` conservative block of `consMaxwellian` equals $\alpha_2 \mathbf{U}_2^\infty$. -/
theorem consMaxwellian_phaseOne_block (eos : Fin 2 → ℝ → ℝ → ℝ) (u : Fin 6 → ℝ) (m : Fin 3) :
    consMaxwellian eos u ⟨m.1 + 5, by omega⟩ =
      (u 4 • (maxwellianPhaseState eos u 1).consState) m := by
  revert m; refine forall_fin_three_riem ?_ ?_ ?_ <;>
    simp [maxwellianPhaseState_def, EulerPrimState.totalEnergy_def, mul_assoc]

/-- Exact equilibrium annihilation $R_k(M^{\mathbf{U}}(\mathbf{u})) = 0$ for every
`[IsWaveConsistentContactSolver σ pStar]`. -/
theorem cellRelaxResidual_maxwellianPhaseState_eq_zero
    {σ pStar : EulerPrimState → EulerPrimState → ℝ} [IsWaveConsistentContactSolver σ pStar]
    {eos : Fin 2 → ℝ → ℝ → ℝ} {u : Fin 6 → ℝ}
    (hρ0 : 0 < u 1) (hρ1 : 0 < u 5)
    (ha0 : 0 < thermoSoundSpeed (eos 0) (u 1) (u 3))
    (ha1 : 0 < thermoSoundSpeed (eos 1) (u 5) (u 3)) (k : Fin 2) :
    cellRelaxResidual
      (σ (maxwellianPhaseState eos u k) (maxwellianPhaseState eos u (otherPhase k)))
      (σ (maxwellianPhaseState eos u (otherPhase k)) (maxwellianPhaseState eos u k))
      (pStar (maxwellianPhaseState eos u (otherPhase k)) (maxwellianPhaseState eos u k))
      (pStar (maxwellianPhaseState eos u k) (maxwellianPhaseState eos u (otherPhase k))) = 0 := by
  fin_cases k
  · exact (cellRelaxResidual_eq_zero_iff_mechEquil (σ := σ) (pStar := pStar)
      hρ0 hρ1 ha0 ha1).mpr ⟨rfl, rfl⟩
  · exact (cellRelaxResidual_eq_zero_iff_mechEquil (σ := σ) (pStar := pStar)
      hρ1 hρ0 ha1 ha0).mpr ⟨rfl, rfl⟩

end

end

end Papers.arxiv_2204_01083
