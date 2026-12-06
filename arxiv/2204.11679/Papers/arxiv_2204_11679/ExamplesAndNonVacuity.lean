module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Pappalardi, Laura Foini, Jorge
   Kurchan, "Eigenstate Thermalization Hypothesis and Free Probability", arXiv:2204.11679 (v2),
   https://arxiv.org/abs/2204.11679, DOI: https://doi.org/10.1103/PhysRevLett.129.170603.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11679.ThermalCorrelators
public import Papers.arxiv_2204_11679.LocalUnitaryAveraging
public import Papers.arxiv_2204_11679.ThermalFreeCumulants
public import Papers.arxiv_2204_11679.GeneralizedKMS
public import Papers.arxiv_2204_11679.FrequencyDecayBounds
public import Papers.arxiv_2204_11679.ETHAndSaddlePoint
public import Papers.arxiv_2204_11679.LaplaceSaddlePoint
public import TauCeti.Analysis.CStarAlgebra.Action.Gibbs
public import TauCeti.Analysis.CStarAlgebra.Action.Inner
public import TauCeti.Analysis.CStarAlgebra.Action.KMS.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

import Papers.arxiv_2204_11679.DiagramsAndNoncrossing
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Witnesses, Canonical KMS Bridge, and Joint Non-Vacuity

This module provides non-degenerate finite-dimensional, probabilistic, and continuum witnesses for
all main hypotheses and bridges in the formalization of Pappalardi, Foini, and Kurchan
(*Eigenstate Thermalization Hypothesis and Free Probability*, `arXiv:2204.11679v2`):

1. **Canonical `TauCeti.CStarAction.IsKMSState` Bridge**: Identifies `gibbsStateOfEnergy E β`
   with the unique $\beta$-KMS state for the inner Heisenberg C*-dynamics of `hamiltonianMatrix E`.
2. **Non-Degenerate 3-Level Matrix, Fig. 1 Unitary Averaging & $R$-Transform Witnesses**:
   Concrete 3-level non-degenerate Hamiltonian `![0, 1, 3]` with a Hermitian, zero-diagonal,
   non-commuting observable having nonzero $q = 2$ loop cumulant, Fig. 1(a)-(b) phase,
   block-unitary, and full Haar unitary averaging witnesses, and Voiculescu's $R$-series and
   analytic Stieltjes transform expansion.
3. **Probabilistic ETH Ensemble Witness**: An owned finite sign-configuration probability space
   `ETHSpinSpace` and random matrix ensemble `sampleRandomETH` satisfying `SatisfiesETH2`,
   `SatisfiesETH2Cross`, `SatisfiesETHq` ($q = 2, 3$), `SatisfiesETHFactorization`, vanishing
   off-diagonal expectation, and vanishing unbalanced products.
4. **Continuum Witnesses**:
   - Concave $C^2$ entropy $s(x) = 1 - x^2$ on $[-1/2, 1/2]$ at $\beta = 1/2$ ($e_\beta = -1/4$),
     bounded observable $(1 + x^2)^{-1}$, and compactly supported Gaussian kernel jointly
     satisfying `tendsto_laplace_fourth_power_eq`, `tendsto_laplace_diag_variance_zero`, and
     `tendsto_continuumNonCactusCross`.
   - Complex Gaussian spectrum $e^{-\omega^2}$ satisfying `onShellRegCumulant_fourier_inversion`,
     `onShellThermalCumulant_fourier_inversion`, and `onShellThermalCumulant_two_kms`.
   - Symmetric exponential spectrum $e^{-|\omega|}$ satisfying
     `integrable_mul_exp_maxCyclicExponent` and `exp_decay_scale_lt_sharp_bound`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2204_11679

open MeasureTheory Filter
open scoped BigOperators Finset Topology ComplexOrder Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Canonical `TauCeti.CStarAction.IsKMSState` Bridge -/

section CanonicalKMSBridge

/-- `gibbsStateOfEnergy E β` is a $\beta$-KMS state for the inner Heisenberg dynamics of
`hamiltonianMatrix E`. -/
theorem gibbsStateOfEnergy_isKMSState {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) :
    (selfAdjoint.cstarAction ⟨hamiltonianMatrix E, isHermitian_hamiltonianMatrix E⟩).IsKMSState
      β (gibbsStateOfEnergy E β) := by
  rw [gibbsStateOfEnergy_def]
  exact (isHermitian_hamiltonianMatrix E).isKMSState_gibbsState β

/-- A state on `Matrix ι ι ℂ` is $\beta$-KMS for the inner Heisenberg dynamics of
`hamiltonianMatrix E` if and only if it equals `gibbsStateOfEnergy E β`. -/
theorem gibbsStateOfEnergy_isKMSState_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : ι → ℝ) (β : ℝ) {ω : Matrix ι ι ℂ →P[ℂ] ℂ} :
    (selfAdjoint.cstarAction ⟨hamiltonianMatrix E, isHermitian_hamiltonianMatrix E⟩).IsKMSState
      β ω ↔ ω = gibbsStateOfEnergy E β := by
  rw [gibbsStateOfEnergy_def]
  exact (isHermitian_hamiltonianMatrix E).isKMSState_iff_eq_gibbsState β

end CanonicalKMSBridge

/-! ### 2. Non-Degenerate 3-Level Matrix & Fig. 1 Phase-Averaging Witnesses -/

section FiniteMatrixWitnesses

/-- Non-degenerate 3-level energy spectrum `(0, 1, 3)`. -/
def sampleEnergies3 : Fin 3 → ℝ := ![0, 1, 3]

theorem sampleEnergies3_def : sampleEnergies3 = ![0, 1, 3] := by rw [sampleEnergies3]

@[simp]
theorem sampleEnergies3_apply (i : Fin 3) : sampleEnergies3 i = ![0, 1, 3] i := by
  rw [sampleEnergies3]

/-- Zero-diagonal Hermitian observable with all off-diagonal entries equal to `1`. -/
def sampleObs3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

theorem sampleObs3_def :
    sampleObs3 = Matrix.of (fun i j => if i = j then (0 : ℂ) else 1) := by rw [sampleObs3]

@[simp]
theorem sampleObs3_apply (i j : Fin 3) :
    sampleObs3 i j = if i = j then 0 else 1 := by rw [sampleObs3]; rfl

theorem sampleObs3_isHermitian : sampleObs3.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sampleObs3_apply, eq_comm]
  split_ifs <;> simp

theorem sampleObs3_diag_zero (i : Fin 3) : sampleObs3 i i = 0 := by simp

theorem sampleObs3_noncommute :
    hamiltonianMatrix sampleEnergies3 * sampleObs3 ≠
      sampleObs3 * hamiltonianMatrix sampleEnergies3 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three, hamiltonianMatrix_apply, sampleObs3_apply,
    sampleEnergies3_apply] at h01
  norm_num at h01

theorem sampleObs3_ethLoopCumulant_ne_zero :
    ethLoopCumulant sampleEnergies3 sampleObs3 1 (0 : Fin 2 → ℝ) ≠ 0 := by
  classical
  rw [ethLoopCumulant_apply]
  have hZpos : 0 < partitionFunction sampleEnergies3 1 :=
    partitionFunction_pos sampleEnergies3 1
  have hterm : ∀ idx ∈ Finset.univ.filter (Function.Injective : (Fin 2 → Fin 3) → Prop),
      ((Real.exp (-1 * sampleEnergies3 (idx 0)) : ℂ) *
        ∏ r : Fin 2, Complex.exp (Complex.I *
          ((omega sampleEnergies3 (idx r) (idx (r + 1)) * (0 : Fin 2 → ℝ) r : ℝ) : ℂ)) *
          sampleObs3 (idx r) (idx (r + 1))) =
      (Real.exp (-sampleEnergies3 (idx 0)) : ℂ) := by
    intro idx hidx
    have h01 : idx 0 ≠ idx 1 := (Finset.mem_filter.mp hidx).2.ne (by decide)
    simp [Fin.prod_univ_two, h01, h01.symm]
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_ne_zero]
  have hidx0 : (![0, 1] : Fin 2 → Fin 3) ∈
      Finset.univ.filter (Function.Injective : (Fin 2 → Fin 3) → Prop) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hsum_pos : 0 < ∑ idx : Fin 2 → Fin 3 with Function.Injective idx,
      Real.exp (-sampleEnergies3 (idx 0)) :=
    lt_of_lt_of_le (Real.exp_pos _) <|
      Finset.single_le_sum (fun idx _ => (Real.exp_pos _).le) hidx0
  exact mul_ne_zero (div_pos one_pos hZpos).ne' hsum_pos.ne'

/-- Non-degenerate 3-level matrix witness combining the canonical KMS property, Hermiticity,
zero diagonal, non-commutativity, and nonzero $q = 2$ ETH loop / thermal free cumulant. -/
theorem sample_eth_matrix_gibbs_kms :
    (selfAdjoint.cstarAction ⟨hamiltonianMatrix sampleEnergies3,
        isHermitian_hamiltonianMatrix sampleEnergies3⟩).IsKMSState 1
        (gibbsStateOfEnergy sampleEnergies3 1) ∧
      sampleObs3.IsHermitian ∧ (∀ i : Fin 3, sampleObs3 i i = 0) ∧
      hamiltonianMatrix sampleEnergies3 * sampleObs3 ≠
        sampleObs3 * hamiltonianMatrix sampleEnergies3 ∧
      (∀ t : Fin 2 → ℝ,
        thermalFreeCumulant sampleEnergies3 sampleObs3 1 t =
          ethLoopCumulant sampleEnergies3 sampleObs3 1 t) ∧
      ethLoopCumulant sampleEnergies3 sampleObs3 1 (0 : Fin 2 → ℝ) ≠ 0 :=
  ⟨gibbsStateOfEnergy_isKMSState sampleEnergies3 1, sampleObs3_isHermitian,
    sampleObs3_diag_zero, sampleObs3_noncommute,
    fun t => thermalFreeCumulant_fin2_eq_ethLoop_of_diag_zero sampleEnergies3
      sampleObs3_diag_zero 1 t,
    sampleObs3_ethLoopCumulant_ne_zero⟩

/-- Local phase-averaging witness: the unbalanced 3-edge product `A 0 1 * A 1 2 * A 2 1` is
nonzero before averaging yet vanishes under local phase averaging at level `0`, whereas the closed
3-cycle `A 0 1 * A 1 2 * A 2 0` is strictly invariant for all local phase choices `θ`. -/
theorem sample_phase_averaging_fig1 (θ : Fin 3 → ℝ) :
    (∏ r : Fin 3, sampleObs3 ((![0, 1, 2] : Fin 3 → Fin 3) r)
        ((![1, 2, 1] : Fin 3 → Fin 3) r)) = 1 ∧
      (∫ x in (0 : ℝ)..(2 * Real.pi),
        ∏ r : Fin 3,
          (phaseDiagonal (Function.update θ 0 x) * sampleObs3 *
            star (phaseDiagonal (Function.update θ 0 x)))
            ((![0, 1, 2] : Fin 3 → Fin 3) r) ((![1, 2, 1] : Fin 3 → Fin 3) r)) = 0 ∧
      (∏ r : Fin 3, sampleObs3 ((![0, 1, 2] : Fin 3 → Fin 3) r)
        ((![0, 1, 2] : Fin 3 → Fin 3) (r + 1))) = 1 ∧
      (∏ r : Fin 3,
        (phaseDiagonal θ * sampleObs3 * star (phaseDiagonal θ))
          ((![0, 1, 2] : Fin 3 → Fin 3) r) ((![0, 1, 2] : Fin 3 → Fin 3) (r + 1))) =
        ∏ r : Fin 3, sampleObs3 ((![0, 1, 2] : Fin 3 → Fin 3) r)
          ((![0, 1, 2] : Fin 3 → Fin 3) (r + 1)) := by
  refine ⟨by simp [Fin.prod_univ_three], ?_, by simp [Fin.prod_univ_three], ?_⟩
  · exact integral_prod_phaseDiagonal_conj_eq_zero_of_unbalanced (q := 3) θ sampleObs3
      ![0, 1, 2] ![1, 2, 1] 0 (by decide)
  · exact prod_phaseDiagonal_conj_cycle_eq θ sampleObs3 ![0, 1, 2]

/-- Two-shell energy partition `{0, 1} ⊔ {2}` on `Fin 3` for Fig. 1 block-unitary averaging. -/
def sampleBlock3 : Fin 3 → Fin 2 := ![0, 0, 1]

/-- General Haar unitary and block-diagonal energy-shell unitary averaging witness (Fig. 1):
unbalanced 3-edge matrix-element products vanish under both `blockUnitaryGroup sampleBlock3`
and full `Matrix.unitaryGroup (Fin 3) ℂ` Haar measures, while closed energy-shell loop traces
are strictly invariant under arbitrary block-diagonal local unitaries. -/
theorem sample_haar_unitary_averaging_fig1 (U : blockUnitaryGroup sampleBlock3) :
    (let H := blockUnitaryGroup sampleBlock3
     let : MeasurableSpace H := borel H
     have : BorelSpace H := ⟨rfl⟩
     have : IsTopologicalGroup H :=
       Topology.IsInducing.subtypeVal.isTopologicalGroup H.toSubgroup.subtype
     let μH : Measure H := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)
     (∫ V : H,
       ∏ r : Fin 3,
         (((V : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * sampleObs3 *
           star ((V : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ))
           ((![0, 1, 2] : Fin 3 → Fin 3) r) ((![1, 2, 1] : Fin 3 → Fin 3) r) ∂μH) = 0) ∧
    (let : MeasurableSpace (Matrix.unitaryGroup (Fin 3) ℂ) :=
       borel (Matrix.unitaryGroup (Fin 3) ℂ)
     have : BorelSpace (Matrix.unitaryGroup (Fin 3) ℂ) := ⟨rfl⟩
     let μU : Measure (Matrix.unitaryGroup (Fin 3) ℂ) :=
       Measure.haarMeasure
         (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin 3) ℂ))
     (∫ V : Matrix.unitaryGroup (Fin 3) ℂ,
       ∏ r : Fin 3,
         ((V : Matrix (Fin 3) (Fin 3) ℂ) * sampleObs3 * star (V : Matrix (Fin 3) (Fin 3) ℂ))
           ((![0, 1, 2] : Fin 3 → Fin 3) r) ((![1, 2, 1] : Fin 3 → Fin 3) r) ∂μU) = 0) ∧
    (List.ofFn fun r : Fin 3 =>
      (((U : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) * sampleObs3 *
        star ((U : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ)) *
        blockProjector sampleBlock3 ((![0, 1, 0] : Fin 3 → Fin 2) r)).prod.trace =
      (List.ofFn fun r : Fin 3 =>
        sampleObs3 * blockProjector sampleBlock3 ((![0, 1, 0] : Fin 3 → Fin 2) r)).prod.trace :=
  ⟨integral_blockUnitaryGroup_conj_eq_zero_of_unbalanced sampleBlock3 sampleObs3
      ![0, 1, 2] ![1, 2, 1] 0 (by decide),
    integral_haar_unitaryGroup_conj_eq_zero_of_unbalanced sampleObs3
      ![0, 1, 2] ![1, 2, 1] 0 (by decide),
    trace_prod_blockUnitaryGroup_conj_blockProjector_eq sampleBlock3 U sampleObs3 ![0, 1, 0]⟩

theorem sampleObs3_norm_le_three : ‖sampleObs3‖ ≤ 3 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) sampleObs3 x‖ ^ 2 ≤
      (3 * ‖x‖) ^ 2 := by
    have hLHS : ‖Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) sampleObs3 x‖ ^ 2 =
        ∑ i : Fin 3, ‖Matrix.mulVec sampleObs3 x.ofLp i‖ ^ 2 := by
      simpa [Matrix.ofLp_toEuclideanCLM] using
        EuclideanSpace.norm_sq_eq (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) sampleObs3 x)
    have hRHS : ‖x‖ ^ 2 = ∑ j : Fin 3, ‖x.ofLp j‖ ^ 2 := EuclideanSpace.norm_sq_eq x
    rw [hLHS, mul_pow, hRHS]
    have hrow : ∀ i : Fin 3,
        ‖Matrix.mulVec sampleObs3 x.ofLp i‖ ^ 2 ≤ 3 * ∑ j : Fin 3, ‖x.ofLp j‖ ^ 2 := by
      intro i
      have h1 : ‖Matrix.mulVec sampleObs3 x.ofLp i‖ ≤ ∑ j : Fin 3, ‖x.ofLp j‖ := by
        rw [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, sampleObs3_apply]
        split_ifs <;> simp
      calc ‖Matrix.mulVec sampleObs3 x.ofLp i‖ ^ 2
          ≤ (∑ j : Fin 3, ‖x.ofLp j‖) ^ 2 := by gcongr
        _ ≤ 3 * ∑ j : Fin 3, ‖x.ofLp j‖ ^ 2 := by
            rw [Fin.sum_univ_three, Fin.sum_univ_three]
            nlinarith [sq_nonneg (‖x.ofLp 0‖ - ‖x.ofLp 1‖),
              sq_nonneg (‖x.ofLp 1‖ - ‖x.ofLp 2‖), sq_nonneg (‖x.ofLp 2‖ - ‖x.ofLp 0‖)]
    calc ∑ i : Fin 3, ‖Matrix.mulVec sampleObs3 x.ofLp i‖ ^ 2
        ≤ ∑ _i : Fin 3, 3 * ∑ j : Fin 3, ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = 3 ^ 2 * ∑ j : Fin 3, ‖x.ofLp j‖ ^ 2 := by simp; ring
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) sampleObs3 x),
    norm_nonneg x]

/-- Concrete witness for Voiculescu's formal $R$-series and analytic Stieltjes transform
expansion (Eq. (13)) on `sampleEnergies3` and `sampleObs3`. -/
theorem sample_rSeries_and_stieltjes :
    PowerSeries.coeff 0 (thermalRSeries sampleEnergies3 sampleObs3 1) = 0 ∧
    PowerSeries.coeff 1 (thermalRSeries sampleEnergies3 sampleObs3 1) =
      thermalFreeCumulant sampleEnergies3 sampleObs3 1 (fun _ : Fin 2 => 0) ∧
    PowerSeries.coeff 1 (thermalRSeries sampleEnergies3 sampleObs3 1) ≠ 0 ∧
    thermalMomentSeries sampleEnergies3 sampleObs3 1 =
      1 + PowerSeries.X * thermalMomentSeries sampleEnergies3 sampleObs3 1 *
        (thermalRSeries sampleEnergies3 sampleObs3 1).subst
          (PowerSeries.X * thermalMomentSeries sampleEnergies3 sampleObs3 1) ∧
    thermalStieltjesTransform sampleEnergies3 sampleObs3 1 (10 : ℂ) =
      ∑' n : ℕ, gibbsStateOfEnergy sampleEnergies3 1 (sampleObs3 ^ n) * (10 : ℂ)⁻¹ ^ (n + 1) := by
  have hz : ‖sampleObs3‖ < ‖(10 : ℂ)‖ := by
    have h10 : ‖(10 : ℂ)‖ = 10 := by norm_num
    linarith [sampleObs3_norm_le_three]
  have hdiag0 : gibbsStateOfEnergy sampleEnergies3 1 sampleObs3 = 0 := by
    rw [gibbsStateOfEnergy_eq_trace_div]
    have htr : (Matrix.diagonal (fun i => (Real.exp (-1 * sampleEnergies3 i) : ℂ)) *
        sampleObs3).trace = 0 := by
      simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [htr, zero_div]
  have hk0 : PowerSeries.coeff 0 (thermalRSeries sampleEnergies3 sampleObs3 1) = 0 := by
    rw [thermalRSeries_def, TauCeti.coeff_rSeries,
      show (Finset.univ : Finset (Fin 1)) = {0} from rfl, TauCeti.freeCumulant_singleton]
    exact hdiag0
  have hk1_eq : PowerSeries.coeff 1 (thermalRSeries sampleEnergies3 sampleObs3 1) =
      thermalFreeCumulant sampleEnergies3 sampleObs3 1 (fun _ : Fin 2 => 0) :=
    coeff_thermalRSeries sampleEnergies3 sampleObs3 1 1
  have hk1_ne : PowerSeries.coeff 1 (thermalRSeries sampleEnergies3 sampleObs3 1) ≠ 0 := by
    rw [hk1_eq, thermalFreeCumulant_fin2_eq_ethLoop_of_diag_zero sampleEnergies3
      sampleObs3_diag_zero 1 (fun _ : Fin 2 => 0)]
    exact sampleObs3_ethLoopCumulant_ne_zero
  exact ⟨hk0, hk1_eq, hk1_ne, thermalRSeries_functional_eq sampleEnergies3 sampleObs3 1,
    thermalStieltjesTransform_eq_tsum sampleEnergies3 sampleObs3 1 (10 : ℂ) hz⟩

end FiniteMatrixWitnesses

/-! ### 3. Probabilistic ETH Ensemble Witness -/

section ProbabilisticETHWitness

/-- Owned finite sign-configuration space for the 3-level $\mathbb{Z}_2$ gauge ETH ensemble. -/
@[ext]
structure ETHSpinSpace where
  /-- Eigenstate $\mathbb{Z}_2$ sign assignment $\sigma_i \in \{\mathrm{false}, \mathrm{true}\}$. -/
  signs : Fin 3 → Bool
  deriving DecidableEq

/-- Canonical equivalence between `ETHSpinSpace` and `Fin 3 → Bool`. -/
def ethSpinSpaceEquiv : ETHSpinSpace ≃ (Fin 3 → Bool) where
  toFun := ETHSpinSpace.signs
  invFun := ETHSpinSpace.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

/-- Canonical `Fintype` instance on `ETHSpinSpace` via `ethSpinSpaceEquiv`. -/
scoped instance instFintypeETHSpinSpace : Fintype ETHSpinSpace :=
  Fintype.ofEquiv (Fin 3 → Bool) ethSpinSpaceEquiv.symm

theorem card_ethSpinSpace : Fintype.card ETHSpinSpace = 8 := by
  rw [Fintype.card_congr ethSpinSpaceEquiv]
  decide

/-- Uniform probability measure space on `ETHSpinSpace` with weight $1/8$ per configuration. -/
noncomputable scoped instance instMeasureSpaceETHSpinSpace : MeasureSpace ETHSpinSpace :=
  { (⊤ : MeasurableSpace ETHSpinSpace) with
    volume := (Fintype.card ETHSpinSpace : ENNReal)⁻¹ • @Measure.count ETHSpinSpace ⊤ }

scoped instance instMeasurableSingletonClassETHSpinSpace :
    MeasurableSingletonClass ETHSpinSpace :=
  ⟨fun _ => trivial⟩

scoped instance instIsProbabilityMeasureETHSpinSpace :
    IsProbabilityMeasure (volume : Measure ETHSpinSpace) where
  measure_univ := by
    change ((Fintype.card ETHSpinSpace : ENNReal)⁻¹ •
      @Measure.count ETHSpinSpace ⊤) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      card_ethSpinSpace]
    simp only [Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Real spin sign $\pm 1$ associated to a Boolean configuration bit. -/
def sampleSign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem sampleSign_mul_self (b : Bool) : sampleSign b * sampleSign b = 1 := by
  cases b <;> simp [sampleSign]

/-- Smooth strictly positive entropy profile $S(e) = 1 + e^2$ for the finite ETH ensemble. -/
def sampleS3 (e : ℝ) : ℝ := 1 + e ^ 2

/-- Smooth diagonal ETH profile $\mathcal{A}(e) = (1 + e^2)^{-1}$. -/
noncomputable def sampleDiag3 (e : ℝ) : ℂ := (((1 + e ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)

/-- Smooth strictly nonzero $q = 2$ off-diagonal ETH envelope $F_2(e, \omega) = (1 + e^2 +
\omega^2)^{-2}$. -/
noncomputable def sampleF2 (e ω : ℝ) : ℂ := (((1 + e ^ 2 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)

theorem sampleF2_ne_zero (e ω : ℝ) : sampleF2 e ω ≠ 0 := by
  rw [sampleF2, Complex.ofReal_ne_zero]; positivity

/-- Smooth strictly nonzero $q = 3$ loop ETH envelope matching the product of off-diagonal matrix
elements around a 3-cycle in `(e, ω₀, ω₁)` coordinates. -/
noncomputable def sampleF3 (e : ℝ) (ω : Fin 2 → ℝ) : ℂ :=
  let es := (energyToAvgFreq 3).symm (e, ω)
  ((Real.exp (2 * sampleS3 e) *
    ∏ r : Fin 3,
      Real.exp (-sampleS3 ((es r + es (r + 1)) / 2) / 2) *
        (1 + ((es r + es (r + 1)) / 2) ^ 2 + (es r - es (r + 1)) ^ 2)⁻¹ : ℝ) : ℂ)

theorem sampleF3_ne_zero (e : ℝ) (ω : Fin 2 → ℝ) : sampleF3 e ω ≠ 0 := by
  dsimp only [sampleF3]
  rw [Complex.ofReal_ne_zero]
  exact mul_ne_zero (Real.exp_pos _).ne' (Finset.prod_ne_zero_iff.mpr fun r _ =>
    mul_ne_zero (Real.exp_pos _).ne' (inv_ne_zero (by positivity)))

/-- Deterministic base ETH matrix $A_0$ in the 3-level energy eigenbasis. -/
noncomputable def sampleObsBase3 (i j : Fin 3) : ℂ :=
  if i = j then sampleDiag3 (sampleEnergies3 i)
  else
    ((Real.exp (-sampleS3 ((sampleEnergies3 i + sampleEnergies3 j) / 2) / 2) *
      (1 + ((sampleEnergies3 i + sampleEnergies3 j) / 2) ^ 2 +
        (sampleEnergies3 i - sampleEnergies3 j) ^ 2)⁻¹ : ℝ) : ℂ)

/-- Random Hermitian ETH ensemble `sampleRandomETH ω` obtained from `sampleObsBase3` by local
vertex $\mathbb{Z}_2$ gauge flips $u_i u_j (A_0)_{ij}$. -/
noncomputable def sampleRandomETH (ω : ETHSpinSpace) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => ((sampleSign (ω.signs i) * sampleSign (ω.signs j) : ℝ) : ℂ) *
    sampleObsBase3 i j

theorem sampleRandomETH_def :
    sampleRandomETH = fun ω : ETHSpinSpace =>
      Matrix.of fun i j => ((sampleSign (ω.signs i) * sampleSign (ω.signs j) : ℝ) : ℂ) *
        sampleObsBase3 i j := by
  ext ω i j; rw [sampleRandomETH, Matrix.of_apply]

@[simp]
theorem sampleRandomETH_apply (ω : ETHSpinSpace) (i j : Fin 3) :
    sampleRandomETH ω i j =
      ((sampleSign (ω.signs i) * sampleSign (ω.signs j) : ℝ) : ℂ) * sampleObsBase3 i j := by
  rw [sampleRandomETH, Matrix.of_apply]

theorem sampleRandomETH_isHermitian (ω : ETHSpinSpace) :
    (sampleRandomETH ω).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sampleRandomETH_apply, star_mul, RCLike.star_def,
    Complex.conj_ofReal]
  have hbase : star (sampleObsBase3 j i) = sampleObsBase3 i j := by
    by_cases hij : i = j
    · subst hij; simp [sampleObsBase3, sampleDiag3]
    · simp only [sampleObsBase3, ite_eq_right (Ne.symm hij), ite_eq_right hij, RCLike.star_def,
        Complex.conj_ofReal]
      congr 1
      rw [add_comm (sampleEnergies3 j),
        show (sampleEnergies3 j - sampleEnergies3 i) ^ 2 =
          (sampleEnergies3 i - sampleEnergies3 j) ^ 2 by ring]
  rw [RCLike.star_def] at hbase
  rw [hbase, mul_comm (sampleSign (ω.signs j)), mul_comm]

private lemma prod_sampleRandomETH_loop {p : ℕ} [NeZero p] (ω : ETHSpinSpace)
    (idx : Fin p → Fin 3) :
    (∏ r : Fin p, sampleRandomETH ω (idx r) (idx (r + 1))) =
      ∏ r : Fin p, sampleObsBase3 (idx r) (idx (r + 1)) := by
  simp_rw [sampleRandomETH_apply, Finset.prod_mul_distrib, Complex.ofReal_mul]
  have hshift :
      (∏ r : Fin p, (sampleSign (ω.signs (idx (r + 1))) : ℂ)) =
        ∏ r : Fin p, (sampleSign (ω.signs (idx r)) : ℂ) :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin p))
      (fun r => (sampleSign (ω.signs (idx r)) : ℂ))
  have hsigns :
      (∏ r : Fin p, (sampleSign (ω.signs (idx r)) : ℂ) *
        (sampleSign (ω.signs (idx (r + 1))) : ℂ)) = 1 := by
    rw [Finset.prod_mul_distrib, hshift, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← Complex.ofReal_mul, sampleSign_mul_self, Complex.ofReal_one]
  rw [hsigns, one_mul]

private def flipETHSpinAt (k : Fin 3) : ETHSpinSpace ≃ ETHSpinSpace where
  toFun ω := ⟨Function.update ω.signs k (!ω.signs k)⟩
  invFun ω := ⟨Function.update ω.signs k (!ω.signs k)⟩
  left_inv ω := by ext i; by_cases hi : i = k <;> simp [hi]
  right_inv ω := by ext i; by_cases hi : i = k <;> simp [hi]

private lemma sampleSign_flip_self (k : Fin 3) (ω : ETHSpinSpace) :
    sampleSign ((flipETHSpinAt k ω).signs k) = -sampleSign (ω.signs k) := by
  change sampleSign (Function.update ω.signs k (!ω.signs k) k) = -sampleSign (ω.signs k)
  rw [Function.update_self]
  cases ω.signs k <;> simp [sampleSign]

private lemma sampleSign_flip_of_ne {k i : Fin 3} (hik : i ≠ k) (ω : ETHSpinSpace) :
    sampleSign ((flipETHSpinAt k ω).signs i) = sampleSign (ω.signs i) := by
  change sampleSign (Function.update ω.signs k (!ω.signs k) i) = sampleSign (ω.signs i)
  rw [Function.update_of_ne hik]

private lemma ensembleAvg_ethSpinSpace_eq_zero_of_neg (f : ETHSpinSpace → ℂ)
    (k : Fin 3) (hneg : ∀ ω, f (flipETHSpinAt k ω) = -f ω) :
    ensembleAvg f = 0 := by
  rw [ensembleAvg_apply]
  change (∫ ω : ETHSpinSpace, f ω ∂((Fintype.card ETHSpinSpace : ENNReal)⁻¹ •
    @Measure.count ETHSpinSpace ⊤)) = 0
  rw [integral_smul_measure, integral_count]
  have hsum_neg : (∑ ω : ETHSpinSpace, f ω) = -∑ ω : ETHSpinSpace, f ω := by
    conv_lhs => rw [← Equiv.sum_comp (flipETHSpinAt k) f]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ω _ => hneg ω
  have h2 : (2 : ℂ) * ∑ ω : ETHSpinSpace, f ω = 0 := by linear_combination hsum_neg
  rw [(mul_eq_zero.mp h2).resolve_left (by norm_num), smul_zero]

theorem sampleRandomETH_satisfiesETH2 :
    SatisfiesETH2 sampleEnergies3 sampleS3 sampleDiag3 sampleF2 sampleRandomETH := by
  rw [satisfiesETH2_iff]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [show (fun ω : ETHSpinSpace => sampleRandomETH ω i i) =
        fun _ => sampleDiag3 (sampleEnergies3 i) from
      funext fun ω => by simp [sampleRandomETH_apply, sampleObsBase3], ensembleAvg_const]
  · have hpt : (fun ω : ETHSpinSpace => sampleRandomETH ω i j * sampleRandomETH ω j i) =
        fun _ => sampleF2 ((sampleEnergies3 i + sampleEnergies3 j) / 2)
          (omega sampleEnergies3 i j) *
          (Real.exp (-sampleS3 ((sampleEnergies3 i + sampleEnergies3 j) / 2)) : ℂ) := by
      ext ω
      have hsign : (sampleSign (ω.signs i) * sampleSign (ω.signs j)) *
          (sampleSign (ω.signs j) * sampleSign (ω.signs i)) = 1 := by
        rw [mul_comm (sampleSign (ω.signs j)), mul_mul_mul_comm, sampleSign_mul_self,
          sampleSign_mul_self, one_mul]
      simp only [sampleRandomETH_apply, sampleObsBase3, ite_eq_right hij, ite_eq_right hij.symm,
        sampleF2, omega_apply]
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hsign, Complex.ofReal_one, one_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hexp : Real.exp (-sampleS3 ((sampleEnergies3 i + sampleEnergies3 j) / 2) / 2) *
          Real.exp (-sampleS3 ((sampleEnergies3 i + sampleEnergies3 j) / 2) / 2) =
          Real.exp (-sampleS3 ((sampleEnergies3 i + sampleEnergies3 j) / 2)) := by
        rw [← Real.exp_add, add_halves]
      rw [show (sampleEnergies3 j + sampleEnergies3 i) / 2 =
          (sampleEnergies3 i + sampleEnergies3 j) / 2 by ring,
        show (sampleEnergies3 j - sampleEnergies3 i) ^ 2 =
          (sampleEnergies3 i - sampleEnergies3 j) ^ 2 by ring]
      linear_combination (1 + ((sampleEnergies3 i + sampleEnergies3 j) / 2) ^ 2 +
        (sampleEnergies3 i - sampleEnergies3 j) ^ 2)⁻¹ ^ 2 * hexp
    rw [hpt, ensembleAvg_const]

theorem sampleRandomETH_satisfiesETH2Cross :
    SatisfiesETH2Cross sampleEnergies3 sampleS3 sampleF2 sampleRandomETH sampleRandomETH := by
  rw [satisfiesETH2Cross_iff]
  exact ((satisfiesETH2_iff sampleEnergies3 sampleS3 sampleDiag3 sampleF2
    sampleRandomETH).mp sampleRandomETH_satisfiesETH2).2

theorem sampleRandomETH_satisfiesETHq_two :
    SatisfiesETHq (q := 2) sampleEnergies3 sampleS3
      (fun e ω => sampleF2 e (ω 0)) sampleRandomETH :=
  satisfiesETHq_two_of_satisfiesETH2 sampleRandomETH_satisfiesETH2

theorem sampleRandomETH_satisfiesETHq_three :
    SatisfiesETHq (q := 3) sampleEnergies3 sampleS3 sampleF3 sampleRandomETH := by
  rw [satisfiesETHq_iff]
  intro idx hinj
  rw [show (fun ω : ETHSpinSpace => ∏ r : Fin 3, sampleRandomETH ω (idx r) (idx (r + 1))) =
      fun _ => ∏ r : Fin 3, sampleObsBase3 (idx r) (idx (r + 1)) from
    funext fun ω => prod_sampleRandomETH_loop ω idx, ensembleAvg_const]
  have hpair : energyToAvgFreq 3 (fun r => sampleEnergies3 (idx r)) =
      (avgEnergy sampleEnergies3 idx, fun m => omega sampleEnergies3
        (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
        (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) := by
    refine Prod.ext (by rw [energyToAvgFreq_apply_fst, avgEnergy_apply]) (funext fun m => ?_)
    simp only [energyToAvgFreq_apply_snd, omega_apply]
  have hes : (energyToAvgFreq 3).symm (avgEnergy sampleEnergies3 idx,
      fun m => omega sampleEnergies3 (idx ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩)
        (idx ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩)) = fun r => sampleEnergies3 (idx r) := by
    rw [← hpair, LinearEquiv.symm_apply_apply]
  have hne : ∀ r : Fin 3, idx r ≠ idx (r + 1) := fun r h => by
    have hr : r = r + 1 := hinj h; fin_cases r <;> cases hr
  have hprod_base : (∏ r : Fin 3, sampleObsBase3 (idx r) (idx (r + 1))) =
      ((∏ r : Fin 3,
        Real.exp (-sampleS3 ((sampleEnergies3 (idx r) + sampleEnergies3 (idx (r + 1))) / 2) / 2) *
          (1 + ((sampleEnergies3 (idx r) + sampleEnergies3 (idx (r + 1))) / 2) ^ 2 +
            (sampleEnergies3 (idx r) - sampleEnergies3 (idx (r + 1))) ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun r _ => by rw [sampleObsBase3, ite_eq_right (hne r)]
  rw [hprod_base]
  dsimp only [sampleF3]
  rw [hes, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, show -((3 - 1 : ℕ) : ℝ) * sampleS3 (avgEnergy sampleEnergies3 idx) =
      -(2 * sampleS3 (avgEnergy sampleEnergies3 idx)) by norm_num, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

theorem sampleRandomETH_satisfiesETHFactorization :
    SatisfiesETHFactorization sampleRandomETH := by
  rw [satisfiesETHFactorization_iff]
  intro p₁ p₂ _ _ idx₁ idx₂ _ _ _ _
  simp_rw [prod_sampleRandomETH_loop, ensembleAvg_const]

theorem sampleRandomETH_offDiag_mean_zero {i j : Fin 3} (hij : i ≠ j) :
    ensembleAvg (fun ω : ETHSpinSpace => sampleRandomETH ω i j) = 0 := by
  refine ensembleAvg_ethSpinSpace_eq_zero_of_neg _ i fun ω => ?_
  simp only [sampleRandomETH_apply, sampleSign_flip_self, sampleSign_flip_of_ne hij.symm]
  push_cast; ring

theorem sampleRandomETH_unbalanced_prod_zero :
    ensembleAvg (fun ω : ETHSpinSpace =>
      sampleRandomETH ω 0 1 * sampleRandomETH ω 1 2) = 0 := by
  refine ensembleAvg_ethSpinSpace_eq_zero_of_neg _ 0 fun ω => ?_
  simp only [sampleRandomETH_apply, sampleSign_flip_self,
    sampleSign_flip_of_ne (by decide : (1 : Fin 3) ≠ 0),
    sampleSign_flip_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  push_cast; ring

/-- Joint non-vacuity summary for the probabilistic ETH ensemble witness. -/
theorem sample_eth_ensemble_nonvacuity :
    (∀ ω : ETHSpinSpace, (sampleRandomETH ω).IsHermitian) ∧
      SatisfiesETH2 sampleEnergies3 sampleS3 sampleDiag3 sampleF2 sampleRandomETH ∧
      SatisfiesETH2Cross sampleEnergies3 sampleS3 sampleF2 sampleRandomETH sampleRandomETH ∧
      SatisfiesETHq (q := 2) sampleEnergies3 sampleS3
        (fun e ω => sampleF2 e (ω 0)) sampleRandomETH ∧
      SatisfiesETHq (q := 3) sampleEnergies3 sampleS3 sampleF3 sampleRandomETH ∧
      SatisfiesETHFactorization sampleRandomETH ∧
      ensembleAvg (fun ω : ETHSpinSpace => sampleRandomETH ω 0 1) = 0 ∧
      ensembleAvg (fun ω : ETHSpinSpace =>
        sampleRandomETH ω 0 1 * sampleRandomETH ω 1 2) = 0 ∧
      (∀ e ω, sampleF2 e ω ≠ 0) ∧ (∀ e ω, sampleF3 e ω ≠ 0) :=
  ⟨sampleRandomETH_isHermitian, sampleRandomETH_satisfiesETH2, sampleRandomETH_satisfiesETH2Cross,
    sampleRandomETH_satisfiesETHq_two, sampleRandomETH_satisfiesETHq_three,
    sampleRandomETH_satisfiesETHFactorization, sampleRandomETH_offDiag_mean_zero (by decide),
    sampleRandomETH_unbalanced_prod_zero, sampleF2_ne_zero, sampleF3_ne_zero⟩

end ProbabilisticETHWitness

/-! ### 4. Continuum Entropy, Gaussian Fourier Inversion, and Frequency Decay Witnesses -/

section ContinuumWitnesses

/-- Concrete concave $C^2$ microcanonical entropy density $s(x) = 1 - x^2$. -/
def sampleEntropy (x : ℝ) : ℝ := 1 - x ^ 2

theorem sampleEntropy_def : sampleEntropy = fun x : ℝ => 1 - x ^ 2 := by
  ext x; rw [sampleEntropy]

@[simp]
theorem sampleEntropy_apply (x : ℝ) : sampleEntropy x = 1 - x ^ 2 := by rw [sampleEntropy]

theorem sampleEntropy_contDiff : ContDiff ℝ 2 sampleEntropy := by
  rw [sampleEntropy_def]; exact contDiff_const.sub (contDiff_id.pow 2)

theorem sampleEntropy_deriv (x : ℝ) : deriv sampleEntropy x = -2 * x := by
  have h : HasDerivAt sampleEntropy (-2 * x) x := by
    rw [sampleEntropy_def]
    exact ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  exact h.deriv

theorem sampleEntropy_iteratedDeriv_two (x : ℝ) : iteratedDeriv 2 sampleEntropy x = -2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  rw [show deriv sampleEntropy = fun t : ℝ => -2 * t from funext sampleEntropy_deriv]
  have h := ((hasDerivAt_id x).const_mul (-2 : ℝ)).deriv
  simp only [id_eq, mul_one] at h
  exact h

/-- Concrete bounded smooth diagonal observable $\mathcal{A}(x) = (1 + x^2)^{-1}$. -/
noncomputable def sampleDiagObs (x : ℝ) : ℂ := (((1 + x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ)

theorem sampleDiagObs_def :
    sampleDiagObs = fun x : ℝ => (((1 + x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
  ext x; rw [sampleDiagObs]

@[simp]
theorem sampleDiagObs_apply (x : ℝ) :
    sampleDiagObs x = (((1 + x ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) := by rw [sampleDiagObs]

theorem sampleDiagObs_measurable : Measurable sampleDiagObs := by
  rw [sampleDiagObs_def]; fun_prop

theorem sampleDiagObs_continuous : Continuous sampleDiagObs := by
  rw [sampleDiagObs_def]
  exact Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun x => by positivity)

theorem sampleDiagObs_bdd : ∃ C : ℝ, ∀ x : ℝ, ‖sampleDiagObs x‖ ≤ C := by
  refine ⟨1, fun x => ?_⟩
  rw [sampleDiagObs_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_le_one_iff₀]
  right; linarith [sq_nonneg x]

/-- Compactly supported energy-frequency ETH kernel $F_2(x, \omega) = \mathbf{1}_{[-1/2, 1/2]}(x)
e^{-\omega^2}$. -/
noncomputable def sampleKernel2 (x ω : ℝ) : ℂ :=
  if x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then Complex.exp (-((ω ^ 2 : ℝ) : ℂ)) else 0

theorem sampleKernel2_measurable : Measurable (Function.uncurry sampleKernel2) := by
  rw [show Function.uncurry sampleKernel2 = fun p : ℝ × ℝ =>
      if p.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then Complex.exp (-((p.2 ^ 2 : ℝ) : ℂ)) else 0
    from rfl]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) (by fun_prop) measurable_const

theorem sampleKernel2_supp (x ω : ℝ) (hx : x ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    sampleKernel2 x ω = 0 := by
  rw [sampleKernel2]; exact ite_eq_right hx

/-- Integrable upper envelope $G(\omega) = e^1 e^{-\omega^2}$ dominating
$\|F_2(x, \omega)\|^2 e^{-\omega/4}$. -/
noncomputable def sampleCrossBoundG (ω : ℝ) : ℝ := Real.exp 1 * Real.exp (-(1 : ℝ) * ω ^ 2)

theorem sampleCrossBoundG_integrable : Integrable sampleCrossBoundG := by
  rw [show sampleCrossBoundG = fun ω : ℝ => Real.exp 1 * Real.exp (-(1 : ℝ) * ω ^ 2) from rfl]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp 1)

theorem sampleKernel2_bound (x : ℝ) (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (ω : ℝ) :
    ‖sampleKernel2 x ω‖ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ω / 2) ≤ sampleCrossBoundG ω := by
  simp only [sampleKernel2, ite_eq_left hx, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul,
    ← Real.exp_add]
  rw [sampleCrossBoundG, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (ω + 1 / 8)])

/-- Joint non-vacuity of `tendsto_laplace_fourth_power_eq`, `tendsto_laplace_diag_variance_zero`,
and `tendsto_continuumNonCactusCross` on `sampleEntropy`, `sampleDiagObs`, `sampleKernel2`,
$e_{\min} = -1/2$, $e_\beta = -1/4$, $e_{\max} = 1/2$, $\beta = 1/2$. -/
theorem sample_continuum_saddle_and_noncactus (t : Fin 4 → ℝ) :
    (Tendsto (fun N : ℝ =>
        laplaceIntegral sampleEntropy (fun x => sampleDiagObs x ^ 4) N (1 / 2) /
          (laplacePartitionFunction sampleEntropy N (1 / 2) : ℂ))
        atTop (𝓝 (sampleDiagObs (-1 / 4) ^ 4)) ∧
      Tendsto (fun N : ℝ =>
        laplaceIntegral sampleEntropy (fun x => sampleDiagObs x ^ 4) N (1 / 2) /
          (laplacePartitionFunction sampleEntropy N (1 / 2) : ℂ) -
          (laplaceIntegral sampleEntropy sampleDiagObs N (1 / 2) /
            (laplacePartitionFunction sampleEntropy N (1 / 2) : ℂ)) ^ 4)
        atTop (𝓝 0)) ∧
    Tendsto (fun N : ℝ =>
      laplaceIntegral sampleEntropy (fun x => sampleDiagObs x ^ 2) N (1 / 2) /
        (laplacePartitionFunction sampleEntropy N (1 / 2) : ℂ) -
        (laplaceIntegral sampleEntropy sampleDiagObs N (1 / 2) /
          (laplacePartitionFunction sampleEntropy N (1 / 2) : ℂ)) ^ 2)
      atTop (𝓝 0) ∧
    (∃ C > 0, ∃ c > 0, ∀ᶠ N : ℝ in atTop,
      ‖continuumCross0213 sampleEntropy sampleKernel2 N (1 / 2) t‖ ≤ C * Real.exp (-c * N)) ∧
    Tendsto (fun N : ℝ => continuumCross0213 sampleEntropy sampleKernel2 N (1 / 2) t)
      atTop (𝓝 0) := by
  have hs := sampleEntropy_contDiff
  have hconc : ∀ x, iteratedDeriv 2 sampleEntropy x ≤ 0 := fun x => by
    rw [sampleEntropy_iteratedDeriv_two]; norm_num
  have hbeta : deriv sampleEntropy (-1 / 4) = 1 / 2 := by rw [sampleEntropy_deriv]; norm_num
  have hs'' : iteratedDeriv 2 sampleEntropy (-1 / 4) < 0 := by
    rw [sampleEntropy_iteratedDeriv_two]; norm_num
  have h4 := tendsto_laplace_fourth_power_eq hs hconc hbeta hs'' sampleDiagObs_measurable
    sampleDiagObs_continuous.continuousAt sampleDiagObs_bdd
  have h2 := tendsto_laplace_diag_variance_zero hs hconc hbeta hs'' sampleDiagObs_measurable
    sampleDiagObs_continuous.continuousAt sampleDiagObs_bdd
  have hcross := tendsto_continuumNonCactusCross hs hconc hbeta hs''
    (by norm_num : (-1 / 2 : ℝ) < -1 / 4) (by norm_num : (-1 / 4 : ℝ) < 1 / 2)
    (by norm_num [sampleEntropy]) (by norm_num [sampleEntropy])
    sampleKernel2_measurable sampleKernel2_supp sampleKernel2_bound sampleCrossBoundG_integrable t
  exact ⟨h4, h2, hcross.1, hcross.2⟩

/-- Smooth $q$-point Gaussian frequency spectrum $e^{-\|\vec{\omega}\|_2^2}$. -/
noncomputable def sampleGaussianSpectrum (q : ℕ) (ω : Fin (q - 1) → ℝ) : ℂ :=
  Complex.exp (-((∑ m : Fin (q - 1), (ω m) ^ 2 : ℝ) : ℂ))

/-- $q = 2$ Gaussian frequency spectrum $F(\omega) = e^{-\omega_0^2}$. -/
noncomputable def sampleGaussian2 (ω : Fin 1 → ℝ) : ℂ :=
  Complex.exp (-(((ω 0) ^ 2 : ℝ) : ℂ))

theorem sampleGaussianSpectrum_two_eq (ω : Fin 1 → ℝ) :
    sampleGaussianSpectrum 2 ω = sampleGaussian2 ω := by
  simp [sampleGaussianSpectrum, sampleGaussian2]

theorem sampleGaussian2_integrable_thermalSpectrum (β : ℝ) :
    Integrable (thermalSpectrum 2 sampleGaussian2 β) := by
  have mp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hcomp : thermalSpectrum 2 sampleGaussian2 β =
      (fun x : ℝ => Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + (-(β : ℂ) / 2) * (x : ℂ) + 0)) ∘
        (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    ext ω
    rw [Function.comp_apply, thermalSpectrum_two_apply, sampleGaussian2,
      MeasurableEquiv.funUnique_apply, Fin.default_eq_zero, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hcomp]
  refine (mp.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr ?_
  simpa using integrable_cexp_quadratic (b := (1 : ℂ)) (by norm_num) (-(β : ℂ) / 2) 0

theorem sampleGaussian2_onShellThermalCumulant_eq (β : ℝ) (t : Fin 1 → ℝ) :
    onShellThermalCumulant 2 sampleGaussian2 β t =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp ((-1 / 4 : ℂ) * (t 0 : ℂ) ^ 2 +
          (-Complex.I * (β : ℂ) / 4) * (t 0 : ℂ) + ((β : ℂ) ^ 2 / 16)) := by
  rw [onShellThermalCumulant_apply]
  have mp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have heq : (fun ω : Fin 1 → ℝ => sampleGaussian2 ω * Complex.exp
      (Complex.I * ((∑ m, ω m * t m : ℝ) : ℂ) -
        ((β * ∑ m, ω m * ladderShift 2 m : ℝ) : ℂ))) =
      fun ω : Fin 1 → ℝ =>
        Complex.exp ((-1 : ℂ) * ((MeasurableEquiv.funUnique (Fin 1) ℝ ω : ℝ) : ℂ) ^ 2 +
          (Complex.I * (t 0 : ℂ) - (β : ℂ) / 2) *
            ((MeasurableEquiv.funUnique (Fin 1) ℝ ω : ℝ) : ℂ) + 0) := by
    ext ω
    rw [sampleGaussian2, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero,
      Fin.sum_univ_one, Fin.sum_univ_one, ladderShift_two, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hmp := mp.integral_comp' (fun x : ℝ => Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 +
    (Complex.I * (t 0 : ℂ) - (β : ℂ) / 2) * (x : ℂ) + 0))
  rw [heq]
  refine hmp.trans ?_
  rw [integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num)
    (Complex.I * (t 0 : ℂ) - (β : ℂ) / 2) 0]
  congr 1
  · simp
  · congr 1; field_simp; ring_nf; rw [Complex.I_sq]; ring

theorem sampleGaussian2_integrable_onShellThermalCumulant (β : ℝ) :
    Integrable (onShellThermalCumulant 2 sampleGaussian2 β) := by
  have mp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hcomp : onShellThermalCumulant 2 sampleGaussian2 β =
      (fun u : ℝ => (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-((1 / 4 : ℂ) * (u : ℂ) ^ 2) +
          (-Complex.I * (β : ℂ) / 4) * (u : ℂ) + ((β : ℂ) ^ 2 / 16))) ∘
        (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    ext t
    rw [Function.comp_apply, sampleGaussian2_onShellThermalCumulant_eq,
      MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
    congr 2; ring
  rw [hcomp]
  refine (mp.integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr ?_
  simpa [neg_mul] using
    (integrable_cexp_quadratic (b := (1 / 4 : ℂ)) (by norm_num)
      (-Complex.I * (β : ℂ) / 4) ((β : ℂ) ^ 2 / 16)).const_mul ((Real.pi : ℂ) ^ (1 / 2 : ℂ))

theorem sampleGaussian2_onShellRegCumulant_eq (t : Fin 1 → ℝ) :
    onShellRegCumulant 2 sampleGaussian2 t =
      (Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp ((-1 / 4 : ℂ) * (t 0 : ℂ) ^ 2) := by
  rw [show onShellRegCumulant 2 sampleGaussian2 t = onShellThermalCumulant 2 sampleGaussian2 0 t
      by simp [onShellRegCumulant_apply, onShellThermalCumulant_apply],
    sampleGaussian2_onShellThermalCumulant_eq]
  simp

/-- Non-vacuity of regularized Fourier inversion, thermal Fourier inversion, and the $q = 2$ KMS
relation on `sampleGaussian2`. -/
theorem sample_gaussian_fourier_and_kms (β : ℝ) (ω : Fin 1 → ℝ) :
    freqFourierTransform 2 (onShellRegCumulant 2 sampleGaussian2) ω = sampleGaussian2 ω ∧
      freqFourierTransform 2 (onShellThermalCumulant 2 sampleGaussian2 β) ω =
        sampleGaussian2 ω * (Real.exp (-β * ∑ m, ω m * ladderShift 2 m) : ℂ) ∧
      freqFourierTransform 2 (onShellThermalCumulant 2 sampleGaussian2 β) (-ω) =
        (Real.exp (β * ω 0) : ℂ) *
          freqFourierTransform 2 (onShellThermalCumulant 2 sampleGaussian2 β) ω := by
  have hF0 : Integrable sampleGaussian2 :=
    (sampleGaussian2_integrable_thermalSpectrum 0).congr (.of_forall fun ω' => by simp)
  have hk0 : Integrable (onShellRegCumulant 2 sampleGaussian2) :=
    (sampleGaussian2_integrable_onShellThermalCumulant 0).congr
      (.of_forall fun t => by simp [onShellRegCumulant_apply, onShellThermalCumulant_apply])
  have hF := sampleGaussian2_integrable_thermalSpectrum β
  have hk := sampleGaussian2_integrable_onShellThermalCumulant β
  have hcont : ContinuousAt sampleGaussian2 ω :=
    (show Continuous sampleGaussian2 from by
      rw [show sampleGaussian2 = fun ω' : Fin 1 → ℝ => Complex.exp (-(((ω' 0) ^ 2 : ℝ) : ℂ))
        from rfl]
      fun_prop).continuousAt
  have heven : ∀ ω' : Fin 1 → ℝ, sampleGaussian2 (-ω') = sampleGaussian2 ω' := fun ω' => by
    simp [sampleGaussian2]
  exact ⟨onShellRegCumulant_fourier_inversion hF0 hk0 hcont,
    onShellThermalCumulant_fourier_inversion hF hk hcont,
    onShellThermalCumulant_two_kms hF hk heven hcont⟩

/-- Two-sided exponential frequency spectrum $F(\omega) = e^{-|\omega_0|}$ at $q = 2$. -/
noncomputable def sampleExpSpectrum2 (ω : Fin 1 → ℝ) : ℝ := Real.exp (-|ω 0|)

theorem sampleExpSpectrum2_nonneg (ω : Fin 1 → ℝ) : 0 ≤ sampleExpSpectrum2 ω :=
  (Real.exp_pos _).le

theorem sampleExpSpectrum2_cyclicSymmetric : IsCyclicSymmetric 2 sampleExpSpectrum2 := by
  rw [isCyclicSymmetric_iff]
  intro ω
  rw [freqCyclicShift_two, sampleExpSpectrum2, sampleExpSpectrum2, Pi.neg_apply, abs_neg]

theorem sampleExpSpectrum2_wellBehaviour :
    Integrable (fun ω : Fin 1 → ℝ =>
      sampleExpSpectrum2 ω * Real.exp (-1 * ∑ m, ω m * ladderShift 2 m)) := by
  have mp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hdom : Integrable (fun ω : Fin 1 → ℝ => Real.exp (-(1 / 2 * |ω 0|))) := by
    have hcomp : (fun ω : Fin 1 → ℝ => Real.exp (-(1 / 2 * |ω 0|))) =
        (fun x : ℝ => Real.exp (-(1 / 2 * |x|))) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
      ext ω; simp [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
    rw [hcomp]
    exact (mp.integrable_comp_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).mpr
      (TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2))
  refine hdom.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun ω => ?_)
  · rw [show (fun ω : Fin 1 → ℝ =>
        sampleExpSpectrum2 ω * Real.exp (-1 * ∑ m, ω m * ladderShift 2 m)) =
        fun ω : Fin 1 → ℝ => Real.exp (-|ω 0|) * Real.exp (-1 * ∑ m, ω m * ladderShift 2 m)
      from rfl]
    fun_prop
  · rw [sampleExpSpectrum2,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      ← Real.exp_add, Fin.sum_univ_one, ladderShift_two]
    exact Real.exp_le_exp.mpr (by nlinarith [neg_abs_le (ω 0)])

/-- Joint non-vacuity of `integrable_mul_exp_maxCyclicExponent` and
`exp_decay_scale_lt_sharp_bound` on `sampleExpSpectrum2` with $\beta = 1$, $c = 1$,
$\omega_{\max} = 1 < 2 / ((2 - 1) \cdot 1) = 2$. -/
theorem sample_exp_frequency_decay_bounds :
    Integrable (fun ω : Fin 1 → ℝ =>
        sampleExpSpectrum2 ω * Real.exp (1 * maxCyclicExponent 2 ω)) ∧
      (∫ ω : Fin 1 → ℝ, sampleExpSpectrum2 ω * Real.exp (1 * maxCyclicExponent 2 ω) ≤
        (2 : ℝ) * ∫ ω : Fin 1 → ℝ,
          sampleExpSpectrum2 ω * Real.exp (-1 * ∑ m, ω m * ladderShift 2 m)) ∧
      ((1 : ℝ) < (2 : ℝ) / (((2 - 1 : ℕ) : ℝ) * 1)) := by
  have hlower : ∀ ω : Fin 1 → ℝ, 1 * Real.exp (-‖ω‖ / 1) ≤ sampleExpSpectrum2 ω := fun ω => by
    have hnorm : ‖ω‖ = |ω 0| := by rw [Pi.norm_def]; simp
    rw [one_mul, div_one, hnorm, sampleExpSpectrum2]
  have hint := integrable_mul_exp_maxCyclicExponent sampleExpSpectrum2_nonneg
    sampleExpSpectrum2_cyclicSymmetric sampleExpSpectrum2_wellBehaviour
  have hscale := exp_decay_scale_lt_sharp_bound (q := 2) (by decide)
    sampleExpSpectrum2_nonneg sampleExpSpectrum2_cyclicSymmetric
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    sampleExpSpectrum2_wellBehaviour hlower
  exact ⟨hint.1, hint.2, hscale⟩

end ContinuumWitnesses

end Papers.arxiv_2204_11679

end
