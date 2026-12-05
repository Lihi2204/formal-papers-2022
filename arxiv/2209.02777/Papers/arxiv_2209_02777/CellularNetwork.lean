module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02777.CellFreeMutualInformation
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multi-Cell Massive MIMO Network Model and Single-Cell Specialization Bridge

This module formalizes the multi-cell massive MIMO system model, baseband signals, and canonical
single-cell embedding into `CellFreeNetwork` from Section IV and Appendix B of Anand–Murthy–Chopra
(`arXiv:2209.02777v1`).

## Main declarations

- **Uplink MMSE constants & network parameters**: `cellularMmseCoeffUp`, `cellularEstVarUp`,
  `exists_orthonormal_pilot_books_of_le`, `CellularNetwork`,
  `CellularNetwork.uniformCellularPowerControl_mem_powerConstraint`,
  `nonempty_cellularNetwork_witness`.
- **Canonical sample space & baseband signals**: `CellularSampleSpace`, `cellularMeasure`,
  `CellularNetwork.cellularChannelVecZero`, `CellularNetwork.cellularInnovVec`,
  `CellularNetwork.cellularChannelVec`, `CellularNetwork.cellularUlReceivePilot`,
  `CellularNetwork.cellularUlPilotProcessed`, `CellularNetwork.cellularChannelEstUp`,
  `CellularNetwork.cellularDlPilotMatrix`, `CellularNetwork.cellularDlReceivePilot`,
  `CellularNetwork.cellularDlPilotProcessed`, `CellularNetwork.cellularEffChannel`,
  `CellularNetwork.cellularGainEstVar`, `CellularNetwork.cellularEffChannelEst`,
  `CellularNetwork.cellularEffChannelErr`, `CellularNetwork.cellularDataSym`,
  `CellularNetwork.cellularDlDataNoise`, `CellularNetwork.cellularDataTxVec`,
  `CellularNetwork.cellularDataRx`, `CellularNetwork.cellularEffChannelAt`,
  `CellularNetwork.cellularAgingInnovEff`.
- **Single-cell embedding, Appendix B decompositions & transmit power**:
  `CellularNetwork.sum_fin_mul_eq_double_sum`, `CellularNetwork.toCellFreeNetwork`,
  `CellularNetwork.toCellFreeNetwork_mmseCoeffUp`, `CellularNetwork.toCellFreeNetwork_estVarUp`,
  `CellularNetwork.toCellFreeNetwork_channelEstUp`, `CellularNetwork.toCellFreeNetwork_effChannel`,
  `CellularNetwork.toCellFreeNetwork_effChannelAt`,
  `CellularNetwork.toCellFreeNetwork_agingInnovEff`,
  `CellularNetwork.toCellFreeNetwork_dlPilotProcessed`,
  `CellularNetwork.toCellFreeNetwork_dlGainEstVar`, `CellularNetwork.toCellFreeNetwork_dlDataRx`,
  `CellularNetwork.cellularUlPilotProcessed_eq_decomp`,
  `CellularNetwork.cellularDlPilotProcessed_eq_decomp`,
  `CellularNetwork.cellularEffChannelAt_zero`, `CellularNetwork.cellularEffChannelAt_eq_decomp`,
  `CellularNetwork.cellularEffChannelAt_self_eq_decomp`, `CellularNetwork.cellularDataRx_eq_decomp`,
  `CellularNetwork.integral_cellularDataTxVec_normSq`,
  `CellularNetwork.integral_cellularDataTxVec_normSq_le`.

## Source correspondence

- `main.tex`:
  - Section IV & Appendix B
    (, Eqs. `(47)`–`(55)`, ):
    multi-cell TDD mMIMO architecture with `L_c` cells, `M_c` antennas per BS, `K_c` UEs per cell,
    pilot reuse one, and correlated-pilot / downlink-data signal decompositions.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Nat Real

namespace Papers.arxiv_2209_02777

/-! ### 1. Uplink MMSE Constants and `CellularNetwork` Structure (Section IV) -/

/-- Uplink MMSE channel estimation combining coefficient `c_{li}^j` between BS `j` and `UE_{li}`
under pilot reuse one across `L_c` cells. -/
def cellularMmseCoeffUp (Lc Mc Kc τUp : ℕ) (snrUp : ℝ)
    (β : Fin Lc → Fin Lc → Fin Kc → ℝ) (j l : Fin Lc) (i : Fin Kc) : ℝ :=
  let _ := Mc
  Real.sqrt (τUp * snrUp) * β j l i /
    (τUp * snrUp * ∑ l' : Fin Lc, β j l' i + 1)

theorem cellularMmseCoeffUp_def (Lc Mc Kc τUp : ℕ) (snrUp : ℝ)
    (β : Fin Lc → Fin Lc → Fin Kc → ℝ) (j l : Fin Lc) (i : Fin Kc) :
    cellularMmseCoeffUp Lc Mc Kc τUp snrUp β j l i =
      Real.sqrt (τUp * snrUp) * β j l i /
        (τUp * snrUp * ∑ l' : Fin Lc, β j l' i + 1) :=
  rfl

/-- Uplink MMSE channel estimate variance `γ_{li}^j = √(τ_up E_up) c_{li}^j β_{li}^j` per BS
antenna in cellular mMIMO. -/
def cellularEstVarUp (Lc Mc Kc τUp : ℕ) (snrUp : ℝ)
    (β : Fin Lc → Fin Lc → Fin Kc → ℝ) (j l : Fin Lc) (i : Fin Kc) : ℝ :=
  Real.sqrt (τUp * snrUp) * cellularMmseCoeffUp Lc Mc Kc τUp snrUp β j l i * β j l i

theorem cellularEstVarUp_def (Lc Mc Kc τUp : ℕ) (snrUp : ℝ)
    (β : Fin Lc → Fin Lc → Fin Kc → ℝ) (j l : Fin Lc) (i : Fin Kc) :
    cellularEstVarUp Lc Mc Kc τUp snrUp β j l i =
      Real.sqrt (τUp * snrUp) * cellularMmseCoeffUp Lc Mc Kc τUp snrUp β j l i * β j l i :=
  rfl

/-- Nonnegativity of `cellularEstVarUp`. -/
theorem cellularEstVarUp_nonneg {Lc Mc Kc τUp : ℕ} {snrUp : ℝ} (hsnr : 0 ≤ snrUp)
    {β : Fin Lc → Fin Lc → Fin Kc → ℝ} (hβ : ∀ j l i, 0 ≤ β j l i)
    (j l : Fin Lc) (i : Fin Kc) :
    0 ≤ cellularEstVarUp Lc Mc Kc τUp snrUp β j l i := by
  rw [cellularEstVarUp_def, cellularMmseCoeffUp_def]
  have hsum : 0 ≤ ∑ l' : Fin Lc, β j l' i := Finset.sum_nonneg fun l' _ ↦ hβ j l' i
  have hden : 0 < τUp * snrUp * (∑ l' : Fin Lc, β j l' i) + 1 := by
    have : 0 ≤ (τUp : ℝ) * snrUp * ∑ l' : Fin Lc, β j l' i :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg τUp) hsnr) hsum
    linarith
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hβ j l i)) hden.le)) (hβ j l i)

private lemma pilotInner_stdBasis_cell {τ : ℕ} (i k : Fin τ) :
    pilotInner (fun t : Fin τ ↦ if t = i then (1 : ℂ) else 0)
      (fun t : Fin τ ↦ if t = k then (1 : ℂ) else 0) = if i = k then 1 else 0 := by
  rw [pilotInner_def]
  have hterm : ∀ t : Fin τ,
      starRingEnd ℂ (if t = i then (1 : ℂ) else 0) * (if t = k then (1 : ℂ) else 0) =
        if t = i then (if i = k then 1 else 0) else 0 := fun t ↦ by
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

/-- Combinatorial existence of intra-cell mutually orthonormal pilot sequences of length `τ`
for `K_c` UEs per cell whenever `K_c ≤ τ`. -/
theorem exists_orthonormal_pilot_books_of_le {Kc τ : ℕ} (hK : Kc ≤ τ) :
    ∃ phi : Fin Kc → Fin τ → ℂ,
      ∀ i k, pilotInner (phi i) (phi k) = if i = k then 1 else 0 := by
  let idx : Fin Kc → Fin τ := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hK⟩
  refine ⟨fun i t ↦ if t = idx i then 1 else 0, fun i k ↦ ?_⟩
  rw [pilotInner_stdBasis_cell (idx i) (idx k)]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : idx i ≠ idx k := fun h ↦ hik (Fin.ext (Fin.mk.inj h))
    simp [hik, hne]

/-- Parameters and physical constraints of a TDD multi-cell massive MIMO network with `L_c`
cells, `M_c` antennas per BS, and `K_c` mobile UEs per cell under pilot reuse one.
Here `largeScaleFading j l k` denotes `β_{lk}^j` between BS `j` and `UE_{lk}`. -/
@[ext]
structure CellularNetwork (Lc Mc Kc τUp τDp τDd : ℕ) where
  /-- System bandwidth `B` (Hz). -/
  bandwidth : ℝ
  /-- Carrier frequency `f_c` (Hz). -/
  carrierFreq : ℝ
  /-- Speed of light `c` (m/s). -/
  lightSpeed : ℝ
  /-- Maximum UE velocity `V_max` (m/s). -/
  maxVelocity : ℝ
  /-- UE velocities `v_{lk}` (m/s) for `UE_{lk}`. -/
  velocity : Fin Lc → Fin Kc → ℝ
  /-- Normalized uplink pilot SNR `E_up`. -/
  snrUp : ℝ
  /-- Normalized downlink pilot SNR `E_dp`. -/
  snrDp : ℝ
  /-- Normalized downlink data SNR `E_d`. -/
  snrData : ℝ
  /-- Large-scale fading coefficients `β_{lk}^j` between BS `j` and `UE_{lk}`. -/
  largeScaleFading : Fin Lc → Fin Lc → Fin Kc → ℝ
  /-- Downlink power control coefficients `η_{lk}` intended for `UE_{lk}`. -/
  powerControl : Fin Lc → Fin Kc → ℝ
  /-- Intra-cell orthonormal uplink pilot sequences `φ_k : Fin τUp → ℂ` (pilot reuse one). -/
  pilotUp : Fin Kc → Fin τUp → ℂ
  /-- Intra-cell orthonormal downlink pilot sequences `ψ_k : Fin τDp → ℂ` (pilot reuse one). -/
  pilotDp : Fin Kc → Fin τDp → ℂ
  /-- Strict positivity of system bandwidth `B > 0`. -/
  bandwidth_pos : 0 < bandwidth
  /-- Strict positivity of carrier frequency `f_c > 0`. -/
  carrierFreq_pos : 0 < carrierFreq
  /-- Strict positivity of speed of light `c > 0`. -/
  lightSpeed_pos : 0 < lightSpeed
  /-- Nonnegativity of maximum velocity `V_max ≥ 0`. -/
  maxVelocity_nonneg : 0 ≤ maxVelocity
  /-- Nonnegativity of UE velocities `v_{lk} ≥ 0`. -/
  velocity_nonneg : ∀ l k, 0 ≤ velocity l k
  /-- Velocity bound `v_{lk} ≤ V_max`. -/
  velocity_le_max : ∀ l k, velocity l k ≤ maxVelocity
  /-- Strict positivity of normalized uplink pilot SNR `E_up > 0`. -/
  snrUp_pos : 0 < snrUp
  /-- Strict positivity of normalized downlink pilot SNR `E_dp > 0`. -/
  snrDp_pos : 0 < snrDp
  /-- Strict positivity of normalized downlink data SNR `E_d > 0`. -/
  snrData_pos : 0 < snrData
  /-- Strict positivity of large-scale fading coefficients `β_{lk}^j > 0`. -/
  largeScaleFading_pos : ∀ j l k, 0 < largeScaleFading j l k
  /-- Nonnegativity of power control coefficients `η_{lk} ≥ 0`. -/
  powerControl_nonneg : ∀ l k, 0 ≤ powerControl l k
  /-- Intra-cell uplink pilot orthonormality `φ_iᴴ φ_k = δ_{ik}`. -/
  pilotUp_orthonormal : ∀ i k, pilotInner (pilotUp i) (pilotUp k) = if i = k then 1 else 0
  /-- Intra-cell downlink pilot orthonormality `ψ_iᴴ ψ_k = δ_{ik}`. -/
  pilotDp_orthonormal : ∀ i k, pilotInner (pilotDp i) (pilotDp k) = if i = k then 1 else 0
  /-- Per-BS downlink power constraint `∑_i η_{ji} γ_{ji}^j ≤ 1 / M_c` (Section V-A). -/
  powerControl_le : ∀ j,
    ∑ i : Fin Kc, powerControl j i *
      cellularEstVarUp Lc Mc Kc τUp snrUp largeScaleFading j j i ≤ 1 / (Mc : ℝ)

namespace CellularNetwork

/-- Total frame length `τ_frame = τ_up + τ_dp + τ_dd` under downlink training. -/
def frameLenDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (_cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : ℕ :=
  τUp + τDp + τDd

theorem frameLenDT_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.frameLenDT = τUp + τDp + τDd := rfl

/-- Total frame length `τ_frame = τ_up + τ_dd` under statistical CSI decoding. -/
def frameLenCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (_cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : ℕ :=
  τUp + τDd

theorem frameLenCSI_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.frameLenCSI = τUp + τDd := rfl

/-- Symbol duration `T_s = 1 / B`. -/
def symbolDuration {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : ℝ :=
  1 / cnet.bandwidth

theorem symbolDuration_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.symbolDuration = 1 / cnet.bandwidth := rfl

theorem symbolDuration_pos {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : 0 < cnet.symbolDuration :=
  one_div_pos.mpr cnet.bandwidth_pos

/-- Uplink MMSE combining coefficient `c_{li}^j` between BS `j` and `UE_{li}`. -/
def mmseCoeffUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) : ℝ :=
  cellularMmseCoeffUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j l i

theorem mmseCoeffUp_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) :
    cnet.mmseCoeffUp j l i =
      cellularMmseCoeffUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j l i := rfl

/-- Uplink MMSE channel estimate variance `γ_{li}^j` between BS `j` and `UE_{li}`. -/
def estVarUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) : ℝ :=
  cellularEstVarUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j l i

theorem estVarUp_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) :
    cnet.estVarUp j l i =
      cellularEstVarUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j l i := rfl

theorem estVarUp_nonneg {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) :
    0 ≤ cnet.estVarUp j l i := by
  rw [estVarUp_def]
  exact cellularEstVarUp_nonneg cnet.snrUp_pos.le
    (fun j' l' i' ↦ (cnet.largeScaleFading_pos j' l' i').le) j l i

/-- Uniform per-BS full-power allocation `η_{ji} = (M_c * ∑_{i'} γ_{ji'}^j)⁻¹` (Section V-A)
satisfies the cellular per-BS power constraint `∑_i η_{ji} γ_{ji}^j ≤ 1 / M_c`. -/
theorem uniformCellularPowerControl_mem_powerConstraint {Lc Mc Kc τUp : ℕ}
    (hMc : 0 < Mc) (hKc : 0 < Kc) (hτUp : 0 < τUp) {snrUp : ℝ} (hsnr : 0 < snrUp)
    {β : Fin Lc → Fin Lc → Fin Kc → ℝ} (hβ : ∀ j l i, 0 < β j l i) :
    let η : Fin Lc → Fin Kc → ℝ := fun j _ ↦
      ((Mc : ℝ) * ∑ i' : Fin Kc, cellularEstVarUp Lc Mc Kc τUp snrUp β j j i')⁻¹
    (∀ j i, 0 ≤ η j i) ∧
      (∀ j, ∑ i : Fin Kc, η j i * cellularEstVarUp Lc Mc Kc τUp snrUp β j j i ≤ 1 / (Mc : ℝ)) := by
  intro η
  have hγ_pos : ∀ j i, 0 < cellularEstVarUp Lc Mc Kc τUp snrUp β j j i := fun j i ↦ by
    rw [cellularEstVarUp_def, cellularMmseCoeffUp_def]
    have hsum : 0 ≤ ∑ l' : Fin Lc, β j l' i := Finset.sum_nonneg fun l' _ ↦ (hβ j l' i).le
    have hden : 0 < τUp * snrUp * (∑ l' : Fin Lc, β j l' i) + 1 := by
      have : 0 ≤ (τUp : ℝ) * snrUp * ∑ l' : Fin Lc, β j l' i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg τUp) hsnr.le) hsum
      linarith
    have hnum : 0 < Real.sqrt (τUp * snrUp) * β j j i :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hτUp) hsnr)) (hβ j j i)
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hτUp) hsnr))
      (div_pos hnum hden)) (hβ j j i)
  have hsum_pos : ∀ j, 0 < ∑ i' : Fin Kc, cellularEstVarUp Lc Mc Kc τUp snrUp β j j i' := fun j ↦
    Finset.sum_pos (fun i' _ ↦ hγ_pos j i')
      ⟨(⟨0, hKc⟩ : Fin Kc), Finset.mem_univ (⟨0, hKc⟩ : Fin Kc)⟩
  refine ⟨fun j i ↦ ?_, fun j ↦ ?_⟩
  · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg Mc) (hsum_pos j).le)
  · rw [← Finset.mul_sum]
    have hMc_ne : (Mc : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hMc).ne'
    have hs_ne : (∑ i' : Fin Kc, cellularEstVarUp Lc Mc Kc τUp snrUp β j j i') ≠ 0 :=
      (hsum_pos j).ne'
    field_simp [hMc_ne, hs_ne]
    exact le_rfl

/-- Jakes' Doppler phase `2 π v_{lk} f_c n T_s / c` for `UE_{lk}` at symbol index `n`. -/
def jakesPhase {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  2 * Real.pi * cnet.velocity l k * cnet.carrierFreq * (n : ℝ) * cnet.symbolDuration /
    cnet.lightSpeed

theorem jakesPhase_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.jakesPhase l k n =
      2 * Real.pi * cnet.velocity l k * cnet.carrierFreq * (n : ℝ) * cnet.symbolDuration /
        cnet.lightSpeed := rfl

/-- Jakes' temporal channel autocorrelation `ρ_{lk}[n] = J_0(2 π v_{lk} f_c n T_s / c)`. -/
def jakesCorr {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  Real.besselJ 0 (cnet.jakesPhase l k n)

theorem jakesCorr_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.jakesCorr l k n = Real.besselJ 0 (cnet.jakesPhase l k n) := rfl

/-- Channel-aging innovation amplitude `\bar{ρ}_{lk}[n] = √(1 - ρ_{lk}[n]^2)`. -/
def jakesInnov {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  Real.sqrt (1 - (cnet.jakesCorr l k n) ^ 2)

theorem jakesInnov_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.jakesInnov l k n = Real.sqrt (1 - (cnet.jakesCorr l k n) ^ 2) := rfl

theorem jakesCorr_sq_le_one {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    (cnet.jakesCorr l k n) ^ 2 ≤ 1 := by
  rw [jakesCorr_def, ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (by simpa using Real.abs_besselJ_int_le_one 0 _)

@[simp, grind =]
theorem jakesCorr_sq_add_jakesInnov_sq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    (cnet.jakesCorr l k n) ^ 2 + (cnet.jakesInnov l k n) ^ 2 = 1 := by
  rw [jakesInnov_def, Real.sq_sqrt (sub_nonneg.mpr (cnet.jakesCorr_sq_le_one l k n))]
  ring

@[simp, grind =]
theorem jakesCorr_zero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.jakesCorr l k 0 = 1 := by
  rw [jakesCorr_def, jakesPhase_def]
  simp [Real.besselJ_zero]

@[simp, grind =]
theorem jakesInnov_zero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.jakesInnov l k 0 = 0 := by
  rw [jakesInnov_def, jakesCorr_zero]
  simp

end CellularNetwork

/-- Non-vacuity witness for `CellularNetwork`: existence of a multi-cell network
`CellularNetwork 2 4 3 3 3 10` with pilot reuse one, intra-cell orthonormal uplink/downlink
pilots, positive velocities, and full-power per-BS allocation. -/
theorem nonempty_cellularNetwork_witness :
    Nonempty (CellularNetwork 2 4 3 3 3 10) := by
  obtain ⟨phi, hphi⟩ := exists_orthonormal_pilot_books_of_le (Kc := 3) (τ := 3) le_rfl
  obtain ⟨psi, hpsi⟩ := exists_orthonormal_pilot_books_of_le (Kc := 3) (τ := 3) le_rfl
  obtain ⟨hη_nn, hη_le⟩ := CellularNetwork.uniformCellularPowerControl_mem_powerConstraint
    (Lc := 2) (Mc := 4) (Kc := 3) (τUp := 3) (by decide) (by decide) (by decide)
    (snrUp := 1) zero_lt_one (β := fun _ _ _ ↦ 1) (fun _ _ _ ↦ zero_lt_one)
  refine ⟨{
    bandwidth := 1000000
    carrierFreq := 2000000000
    lightSpeed := 300000000
    maxVelocity := 30
    velocity := fun _ _ ↦ 15
    snrUp := 1
    snrDp := 1
    snrData := 1
    largeScaleFading := fun _ _ _ ↦ 1
    powerControl := fun j _ ↦
      ((4 : ℝ) * ∑ i' : Fin 3, cellularEstVarUp 2 4 3 3 1 (fun _ _ _ ↦ 1) j j i')⁻¹
    pilotUp := phi
    pilotDp := psi
    bandwidth_pos := by norm_num
    carrierFreq_pos := by norm_num
    lightSpeed_pos := by norm_num
    maxVelocity_nonneg := by norm_num
    velocity_nonneg := fun _ _ ↦ by norm_num
    velocity_le_max := fun _ _ ↦ by norm_num
    snrUp_pos := zero_lt_one
    snrDp_pos := zero_lt_one
    snrData_pos := zero_lt_one
    largeScaleFading_pos := fun _ _ _ ↦ zero_lt_one
    powerControl_nonneg := hη_nn
    pilotUp_orthonormal := hphi
    pilotDp_orthonormal := hpsi
    powerControl_le := hη_le
  }⟩

/-! ### 2. Canonical Probability Space and Cellular Baseband Signals -/

/-- Canonical sample space for a multi-cell network with `L_c` cells, `M_c` antennas per BS, and
`K_c` UEs per cell. -/
abbrev CellularSampleSpace (Lc Mc Kc τUp τDp τDd : ℕ) : Type :=
  CellFreeSampleSpace Lc Mc (Lc * Kc) τUp τDp τDd

/-- Canonical Gaussian probability measure on `CellularSampleSpace`. -/
def cellularMeasure (Lc Mc Kc τUp τDp τDd : ℕ) :
    Measure (CellularSampleSpace Lc Mc Kc τUp τDp τDd) :=
  cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd

theorem cellularMeasure_def (Lc Mc Kc τUp τDp τDd : ℕ) :
    cellularMeasure Lc Mc Kc τUp τDp τDd = cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd := rfl

instance instIsProbabilityMeasureCellularMeasure (Lc Mc Kc τUp τDp τDd : ℕ) :
    IsProbabilityMeasure (cellularMeasure Lc Mc Kc τUp τDp τDd) := by
  rw [cellularMeasure_def]
  infer_instance

namespace CellularNetwork

/-- Initial propagation channel vector `g_{lk}^j[0] = √(β_{lk}^j) h_{lk}^j` between BS `j` and
`UE_{lk}`. -/
def cellularChannelVecZero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) : ℂ :=
  ((Real.sqrt (cnet.largeScaleFading j l k) : ℝ) : ℂ) *
    stdMode (CellFreeNoiseIdx.initChannel j (finProdFinEquiv (l, k)) m) ω

theorem cellularChannelVecZero_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularChannelVecZero j l k ω m =
      ((Real.sqrt (cnet.largeScaleFading j l k) : ℝ) : ℂ) *
        stdMode (CellFreeNoiseIdx.initChannel j (finProdFinEquiv (l, k)) m) ω := rfl

/-- Channel-aging innovation vector `z_{lk}^j[n] ~ CN(0_{M_c}, β_{lk}^j I_{M_c})`. -/
def cellularInnovVec {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) : ℂ :=
  if hn : n < τUp + τDp + τDd then
    ((Real.sqrt (cnet.largeScaleFading j l k) : ℝ) : ℂ) *
      stdMode (CellFreeNoiseIdx.agingInnov j (finProdFinEquiv (l, k)) m ⟨n, hn⟩) ω
  else 0

theorem cellularInnovVec_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularInnovVec j l k n ω m =
      if hn : n < τUp + τDp + τDd then
        ((Real.sqrt (cnet.largeScaleFading j l k) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.agingInnov j (finProdFinEquiv (l, k)) m ⟨n, hn⟩) ω
      else 0 := rfl

/-- Time-varying cellular propagation channel `g_{lk}^j[n] = ρ_{lk}[n] g_{lk}^j[0] +`
`\bar{ρ}_{lk}[n] z_{lk}^j[n]`. -/
def cellularChannelVec {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) : ℂ :=
  (cnet.jakesCorr l k n : ℂ) * cnet.cellularChannelVecZero j l k ω m +
    (cnet.jakesInnov l k n : ℂ) * cnet.cellularInnovVec j l k n ω m

theorem cellularChannelVec_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularChannelVec j l k n ω m =
      (cnet.jakesCorr l k n : ℂ) * cnet.cellularChannelVecZero j l k ω m +
        (cnet.jakesInnov l k n : ℂ) * cnet.cellularInnovVec j l k n ω m := rfl

/-- Received uplink pilot signal `Y_{up, j}` at BS `j` (Appendix B, first equation). -/
def cellularUlReceivePilot {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : Matrix (Fin Mc) (Fin τUp) ℂ :=
  Matrix.of fun m t ↦
    ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
        (∑ l' : Fin Lc, ∑ i' : Fin Kc,
          cnet.cellularChannelVecZero j l' i' ω m * starRingEnd ℂ (cnet.pilotUp i' t)) +
      stdMode (CellFreeNoiseIdx.ulNoise j m t) ω

theorem cellularUlReceivePilot_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) (t : Fin τUp) :
    cnet.cellularUlReceivePilot j ω m t =
      ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
          (∑ l' : Fin Lc, ∑ i' : Fin Kc,
            cnet.cellularChannelVecZero j l' i' ω m * starRingEnd ℂ (cnet.pilotUp i' t)) +
        stdMode (CellFreeNoiseIdx.ulNoise j m t) ω := rfl

/-- Correlated uplink pilot observation `y_{up, jli} = Y_{up, j} φ_i` at BS `j`. -/
def cellularUlPilotProcessed {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : Fin Mc → ℂ :=
  let _ := l
  cnet.cellularUlReceivePilot j ω *ᵥ cnet.pilotUp i

theorem cellularUlPilotProcessed_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularUlPilotProcessed j l i ω m =
      (cnet.cellularUlReceivePilot j ω *ᵥ cnet.pilotUp i) m := rfl

/-- Uplink MMSE channel estimate `ĝ_{li}^j = c_{li}^j y_{up, jli}` at BS `j` for `UE_{li}`. -/
def cellularChannelEstUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) : ℂ :=
  (cnet.mmseCoeffUp j l i : ℂ) * cnet.cellularUlPilotProcessed j l i ω m

theorem cellularChannelEstUp_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularChannelEstUp j l i ω m =
      (cnet.mmseCoeffUp j l i : ℂ) * cnet.cellularUlPilotProcessed j l i ω m := rfl

/-- Downlink MR-precoded pilot matrix `X_{dp, j}` transmitted by BS `j`. -/
def cellularDlPilotMatrix {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : Matrix (Fin Mc) (Fin τDp) ℂ :=
  Matrix.of fun m t ↦
    ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
      ∑ i : Fin Kc, ((Real.sqrt (cnet.powerControl j i) : ℝ) : ℂ) *
        starRingEnd ℂ (cnet.cellularChannelEstUp j j i ω m) * starRingEnd ℂ (cnet.pilotDp i t)

theorem cellularDlPilotMatrix_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) (t : Fin τDp) :
    cnet.cellularDlPilotMatrix j ω m t =
      ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
        ∑ i : Fin Kc, ((Real.sqrt (cnet.powerControl j i) : ℝ) : ℂ) *
          starRingEnd ℂ (cnet.cellularChannelEstUp j j i ω m) *
          starRingEnd ℂ (cnet.pilotDp i t) := rfl

/-- Downlink pilot signal `y_{dp, lk}` received at `UE_{lk}` (Appendix B). -/
def cellularDlReceivePilot {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : Fin τDp → ℂ :=
  (∑ l' : Fin Lc, cnet.cellularChannelVecZero l' l k ω ᵥ* cnet.cellularDlPilotMatrix l' ω) +
    fun t ↦ stdMode (CellFreeNoiseIdx.dlNoise (finProdFinEquiv (l, k)) t) ω

theorem cellularDlReceivePilot_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDlReceivePilot l k ω =
      (∑ l' : Fin Lc, cnet.cellularChannelVecZero l' l k ω ᵥ* cnet.cellularDlPilotMatrix l' ω) +
        fun t ↦ stdMode (CellFreeNoiseIdx.dlNoise (finProdFinEquiv (l, k)) t) ω := rfl

/-- Correlated downlink pilot observation `\breve{y}_{dp, lk} = y_{dp, lk} ψ_k` at `UE_{lk}`. -/
def cellularDlPilotProcessed {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  cnet.cellularDlReceivePilot l k ω ⬝ᵥ cnet.pilotDp k

theorem cellularDlPilotProcessed_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDlPilotProcessed l k ω =
      cnet.cellularDlReceivePilot l k ω ⬝ᵥ cnet.pilotDp k := rfl

/-- Effective downlink channel `d_{lki'}^{l'} = √(η_{l'i'}) (g_{lk}^{l'})^T ĝ_{l'i'}^{l'*}`
from BS `l'` (precoding for `UE_{l'i'}`) to `UE_{lk}`. -/
def cellularEffChannel {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
    ∑ m : Fin Mc, cnet.cellularChannelVecZero l' l k ω m *
      starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m)

theorem cellularEffChannel_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannel l k l' i' ω =
      ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
        ∑ m : Fin Mc, cnet.cellularChannelVecZero l' l k ω m *
          starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m) := rfl

/-- Downlink channel estimation gain variance `κ_{lk}` at `UE_{lk}` (Proposition 2):
`κ_{lk} = τ_dp E_dp (M_c η_{lk} γ_{lk}^l β_{lk}^l)^2 /`
`(1 + τ_dp E_dp ∑_{l'} M_c η_{l'k} γ_{l'k}^{l'} β_{lk}^{l'})`. -/
def cellularGainEstVar {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  τDp * cnet.snrDp *
    ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) ^ 2 /
    (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
      (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k * cnet.largeScaleFading l' l k)

theorem cellularGainEstVar_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularGainEstVar l k =
      τDp * cnet.snrDp *
        ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) ^ 2 /
        (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
          (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
            cnet.largeScaleFading l' l k) := rfl

/-- Downlink MMSE channel estimate `d̂_{lkk}^l` of `d_{lkk}^l` at `UE_{lk}` (Appendix B):
subtracts the full multi-cell pilot-reuse-one mean
`𝔼[\breve{y}_{dp, lk}] = √(τ_dp E_dp) ∑_{l'} M_c √(η_{l'k}) γ_{l'k}^{l'}`
`· (β_{lk}^{l'} / β_{l'k}^{l'})`. -/
def cellularEffChannelEst {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  let meanDes : ℝ := (Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k
  let meanObs : ℝ :=
    Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
      (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
        (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)
  let gain : ℝ :=
    Real.sqrt (τDp * cnet.snrDp) *
      ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) /
      (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
        (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k * cnet.largeScaleFading l' l k)
  (meanDes : ℂ) + (gain : ℂ) * (cnet.cellularDlPilotProcessed l k ω - (meanObs : ℂ))

theorem cellularEffChannelEst_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannelEst l k ω =
      (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ) +
        ((Real.sqrt (τDp * cnet.snrDp) *
          ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) /
          (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
            (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
              cnet.largeScaleFading l' l k) : ℝ) : ℂ) *
          (cnet.cellularDlPilotProcessed l k ω -
            ((Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
              (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
                (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ)) :=
  rfl

/-- Downlink channel estimation error `d̃_{lkk}^l = d_{lkk}^l - d̂_{lkk}^l` at `UE_{lk}`. -/
def cellularEffChannelErr {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  cnet.cellularEffChannel l k l k ω - cnet.cellularEffChannelEst l k ω

theorem cellularEffChannelErr_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannelErr l k ω =
      cnet.cellularEffChannel l k l k ω - cnet.cellularEffChannelEst l k ω := rfl

/-- Downlink data symbol `q_{lk}[n] ~ CN(0, 1)` for `UE_{lk}` at symbol instant `n`. -/
def cellularDataSym {Lc Mc Kc τUp τDp τDd : ℕ}
    (_cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  if hn : n < τUp + τDp + τDd then
    stdMode (CellFreeNoiseIdx.dataSym (finProdFinEquiv (l, k)) ⟨n, hn⟩) ω
  else 0

theorem cellularDataSym_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDataSym l k n ω =
      if hn : n < τUp + τDp + τDd then
        stdMode (CellFreeNoiseIdx.dataSym (finProdFinEquiv (l, k)) ⟨n, hn⟩) ω
      else 0 := rfl

/-- Downlink receiver noise `w_{d, lk}[n] ~ CN(0, 1)` at `UE_{lk}` and symbol instant `n`. -/
def cellularDlDataNoise {Lc Mc Kc τUp τDp τDd : ℕ}
    (_cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  if hn : n < τUp + τDp + τDd then
    stdMode (CellFreeNoiseIdx.dataNoise (finProdFinEquiv (l, k)) ⟨n, hn⟩) ω
  else 0

theorem cellularDlDataNoise_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDlDataNoise l k n ω =
      if hn : n < τUp + τDp + τDd then
        stdMode (CellFreeNoiseIdx.dataNoise (finProdFinEquiv (l, k)) ⟨n, hn⟩) ω
      else 0 := rfl

/-- Downlink MR-precoded transmit vector
`x_j[n] = √(E_d) ∑_{i=1}^{K_c} √(η_{ji}) ĝ_{ji}^{j*} q_{ji}[n]` transmitted by BS `j`. -/
def cellularDataTxVec {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) : ℂ :=
  ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
    ∑ i : Fin Kc, ((Real.sqrt (cnet.powerControl j i) : ℝ) : ℂ) *
      starRingEnd ℂ (cnet.cellularChannelEstUp j j i ω m) * cnet.cellularDataSym j i n ω

theorem cellularDataTxVec_apply {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularDataTxVec j n ω m =
      ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
        ∑ i : Fin Kc, ((Real.sqrt (cnet.powerControl j i) : ℝ) : ℂ) *
          starRingEnd ℂ (cnet.cellularChannelEstUp j j i ω m) *
          cnet.cellularDataSym j i n ω := rfl

/-- Downlink data signal `r_{d, lk}[n]` received at `UE_{lk}` at symbol instant `n`
(Appendix B, Eq. `(55)` / ). -/
def cellularDataRx {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  (∑ l' : Fin Lc, cnet.cellularChannelVec l' l k n ω ⬝ᵥ cnet.cellularDataTxVec l' n ω) +
    cnet.cellularDlDataNoise l k n ω

theorem cellularDataRx_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDataRx l k n ω =
      (∑ l' : Fin Lc, cnet.cellularChannelVec l' l k n ω ⬝ᵥ cnet.cellularDataTxVec l' n ω) +
        cnet.cellularDlDataNoise l k n ω := rfl

/-- Time-varying effective downlink channel
`d_{lki'}^{l'}[n] = √(η_{l'i'}) (g_{lk}^{l'}[n])^T ĝ_{l'i'}^{l'*}` at symbol instant `n`. -/
def cellularEffChannelAt {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
    ∑ m : Fin Mc, cnet.cellularChannelVec l' l k n ω m *
      starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m)

theorem cellularEffChannelAt_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannelAt l k l' i' n ω =
      ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
        ∑ m : Fin Mc, cnet.cellularChannelVec l' l k n ω m *
          starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m) := rfl

/-- Channel-aging effective innovation
`z_{l l' k i'}[n] = √(η_{l'i'}) (z_{lk}^{l'}[n])^T ĝ_{l'i'}^{l'*}` at symbol instant `n`. -/
def cellularAgingInnovEff {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) : ℂ :=
  ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
    ∑ m : Fin Mc, cnet.cellularInnovVec l' l k n ω m *
      starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m)

theorem cellularAgingInnovEff_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularAgingInnovEff l k l' i' n ω =
      ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
        ∑ m : Fin Mc, cnet.cellularInnovVec l' l k n ω m *
          starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m) := rfl

/-! ### 3. Canonical Single-Cell Embedding `toCellFreeNetwork` and Signal Correspondence -/

lemma sum_fin_mul_eq_double_sum {Lc Kc : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (Lc * Kc) → M) :
    (∑ u : Fin (Lc * Kc), f u) =
      ∑ l : Fin Lc, ∑ i : Fin Kc, f (finProdFinEquiv (l, i)) := by
  rw [← Fintype.sum_equiv finProdFinEquiv _ f (fun _ ↦ rfl), Fintype.sum_prod_type]

/-- Canonical single-cell-association embedding of a multi-cell network `cnet` with `L_c` BSs of
`M_c` antennas and `K_c` UEs per cell into `CellFreeNetwork Lc Mc (Lc * Kc) τUp τDp τDd`, where BS
`j` acts as AP `j` with `η^{CF}_{j, (l, k)} = δ_{j, l} η_{lk}` and pilot reuse one. -/
def toCellFreeNetwork {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    CellFreeNetwork Lc Mc (Lc * Kc) τUp τDp τDd where
  bandwidth := cnet.bandwidth
  carrierFreq := cnet.carrierFreq
  lightSpeed := cnet.lightSpeed
  maxVelocity := cnet.maxVelocity
  velocity := fun u ↦ cnet.velocity (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  snrUp := cnet.snrUp
  snrDp := cnet.snrDp
  snrData := cnet.snrData
  largeScaleFading := fun j u ↦
    cnet.largeScaleFading j (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
  powerControl := fun j u ↦
    if j = (finProdFinEquiv.symm u).1 then
      cnet.powerControl (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2
    else 0
  pilotUp := fun u ↦ cnet.pilotUp (finProdFinEquiv.symm u).2
  pilotDp := fun u ↦ cnet.pilotDp (finProdFinEquiv.symm u).2
  bandwidth_pos := cnet.bandwidth_pos
  carrierFreq_pos := cnet.carrierFreq_pos
  lightSpeed_pos := cnet.lightSpeed_pos
  maxVelocity_nonneg := cnet.maxVelocity_nonneg
  velocity_nonneg := fun _ ↦ cnet.velocity_nonneg _ _
  velocity_le_max := fun _ ↦ cnet.velocity_le_max _ _
  snrUp_pos := cnet.snrUp_pos
  snrDp_pos := cnet.snrDp_pos
  snrData_pos := cnet.snrData_pos
  largeScaleFading_pos := fun j _ ↦ cnet.largeScaleFading_pos j _ _
  powerControl_nonneg := fun _ _ ↦ by
    split_ifs
    · exact cnet.powerControl_nonneg _ _
    · exact le_rfl
  pilotUp_norm_sq := fun u ↦ by
    simpa using cnet.pilotUp_orthonormal (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm u).2
  pilotDp_norm_sq := fun u ↦ by
    simpa using cnet.pilotDp_orthonormal (finProdFinEquiv.symm u).2 (finProdFinEquiv.symm u).2
  powerControl_le := fun j ↦ by
    have hcoeff : ∀ (l : Fin Lc) (i : Fin Kc),
        ulEstVar Lc Mc (Lc * Kc) τUp cnet.snrUp
          (fun j' u' ↦ cnet.largeScaleFading j'
            (finProdFinEquiv.symm u').1 (finProdFinEquiv.symm u').2)
          (fun u' ↦ cnet.pilotUp (finProdFinEquiv.symm u').2) j (finProdFinEquiv (l, i)) =
          cellularEstVarUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j l i := by
      intro l i
      rw [ulEstVar_def, cellularEstVarUp_def, ulMmseCoeff_def, cellularMmseCoeffUp_def]
      simp only [Equiv.symm_apply_apply]
      have hsum_eq : (∑ u' : Fin (Lc * Kc),
          cnet.largeScaleFading j (finProdFinEquiv.symm u').1 (finProdFinEquiv.symm u').2 *
            Complex.normSq (pilotInner (cnet.pilotUp (finProdFinEquiv.symm u').2)
              (cnet.pilotUp i))) = ∑ l' : Fin Lc, cnet.largeScaleFading j l' i := by
        rw [sum_fin_mul_eq_double_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        have hterm : ∀ i' : Fin Kc,
            cnet.largeScaleFading j (finProdFinEquiv.symm (finProdFinEquiv (l', i'))).1
              (finProdFinEquiv.symm (finProdFinEquiv (l', i'))).2 *
              Complex.normSq
                (pilotInner (cnet.pilotUp (finProdFinEquiv.symm (finProdFinEquiv (l', i'))).2)
                  (cnet.pilotUp i)) =
              if i' = i then cnet.largeScaleFading j l' i else 0 := fun i' ↦ by
          simp only [Equiv.symm_apply_apply, cnet.pilotUp_orthonormal i' i]
          split_ifs with hik
          · subst hik; simp
          · simp
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum_eq]
    rw [sum_fin_mul_eq_double_sum]
    have houter : (∑ l : Fin Lc, ∑ i : Fin Kc,
        (if j = (finProdFinEquiv.symm (finProdFinEquiv (l, i))).1 then
          cnet.powerControl (finProdFinEquiv.symm (finProdFinEquiv (l, i))).1
            (finProdFinEquiv.symm (finProdFinEquiv (l, i))).2 else 0) *
          ulEstVar Lc Mc (Lc * Kc) τUp cnet.snrUp
            (fun j' u' ↦ cnet.largeScaleFading j'
              (finProdFinEquiv.symm u').1 (finProdFinEquiv.symm u').2)
            (fun u' ↦ cnet.pilotUp (finProdFinEquiv.symm u').2) j (finProdFinEquiv (l, i))) =
        ∑ i : Fin Kc, cnet.powerControl j i *
          cellularEstVarUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j j i := by
      have hterm : ∀ l : Fin Lc,
          (∑ i : Fin Kc,
            (if j = (finProdFinEquiv.symm (finProdFinEquiv (l, i))).1 then
              cnet.powerControl (finProdFinEquiv.symm (finProdFinEquiv (l, i))).1
                (finProdFinEquiv.symm (finProdFinEquiv (l, i))).2 else 0) *
              ulEstVar Lc Mc (Lc * Kc) τUp cnet.snrUp
                (fun j' u' ↦ cnet.largeScaleFading j'
                  (finProdFinEquiv.symm u').1 (finProdFinEquiv.symm u').2)
                (fun u' ↦ cnet.pilotUp (finProdFinEquiv.symm u').2) j (finProdFinEquiv (l, i))) =
            if l = j then ∑ i : Fin Kc, cnet.powerControl j i *
              cellularEstVarUp Lc Mc Kc τUp cnet.snrUp cnet.largeScaleFading j j i else 0 :=
        fun l ↦ by
          by_cases hjl : j = l
          · subst hjl
            rw [ite_eq_left rfl]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Equiv.symm_apply_apply, ite_true, hcoeff j i]
          · have hlj : l ≠ j := fun h ↦ hjl h.symm
            rw [ite_eq_right hlj]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            simp [Equiv.symm_apply_apply, hjl]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [houter]
    exact cnet.powerControl_le j

@[simp]
theorem toCellFreeNetwork_snrUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.snrUp = cnet.snrUp := rfl

@[simp]
theorem toCellFreeNetwork_snrDp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.snrDp = cnet.snrDp := rfl

@[simp]
theorem toCellFreeNetwork_snrData {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.snrData = cnet.snrData := rfl

@[simp]
theorem toCellFreeNetwork_largeScaleFading {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, k)) =
      cnet.largeScaleFading j l k := by
  simp only [toCellFreeNetwork, Equiv.symm_apply_apply]

@[simp]
theorem toCellFreeNetwork_powerControl {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l, k)) =
      if j = l then cnet.powerControl l k else 0 := by
  simp only [toCellFreeNetwork, Equiv.symm_apply_apply]

@[simp]
theorem toCellFreeNetwork_pilotUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.pilotUp (finProdFinEquiv (l, k)) = cnet.pilotUp k := by
  simp only [toCellFreeNetwork, Equiv.symm_apply_apply]

@[simp]
theorem toCellFreeNetwork_pilotDp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l, k)) = cnet.pilotDp k := by
  simp only [toCellFreeNetwork, Equiv.symm_apply_apply]

theorem toCellFreeNetwork_mmseCoeffUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) :
    cnet.toCellFreeNetwork.mmseCoeffUp j (finProdFinEquiv (l, i)) = cnet.mmseCoeffUp j l i := by
  rw [CellFreeNetwork.mmseCoeffUp_def, ulMmseCoeff_def, mmseCoeffUp_def, cellularMmseCoeffUp_def]
  simp only [toCellFreeNetwork_snrUp, toCellFreeNetwork_largeScaleFading,
    toCellFreeNetwork_pilotUp]
  have hsum_eq : (∑ u' : Fin (Lc * Kc),
      cnet.toCellFreeNetwork.largeScaleFading j u' *
        Complex.normSq (pilotInner (cnet.toCellFreeNetwork.pilotUp u') (cnet.pilotUp i))) =
      ∑ l' : Fin Lc, cnet.largeScaleFading j l' i := by
    rw [sum_fin_mul_eq_double_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hterm : ∀ i' : Fin Kc,
        cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l', i')) *
          Complex.normSq (pilotInner (cnet.toCellFreeNetwork.pilotUp (finProdFinEquiv (l', i')))
            (cnet.pilotUp i)) =
          if i' = i then cnet.largeScaleFading j l' i else 0 := fun i' ↦ by
      simp only [toCellFreeNetwork_largeScaleFading, toCellFreeNetwork_pilotUp,
        cnet.pilotUp_orthonormal i' i]
      split_ifs with hik
      · subst hik; simp
      · simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum_eq]

theorem toCellFreeNetwork_estVarUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc) :
    cnet.toCellFreeNetwork.estVarUp j (finProdFinEquiv (l, i)) = cnet.estVarUp j l i := by
  rw [CellFreeNetwork.estVarUp_def, ulEstVar_def, ← CellFreeNetwork.mmseCoeffUp_def,
    cnet.toCellFreeNetwork_mmseCoeffUp, estVarUp_def, cellularEstVarUp_def, mmseCoeffUp_def]
  simp only [toCellFreeNetwork_snrUp, toCellFreeNetwork_largeScaleFading]

theorem toCellFreeNetwork_jakesCorr {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.jakesCorr (finProdFinEquiv (l, k)) n = cnet.jakesCorr l k n := by
  simp only [CellFreeNetwork.jakesCorr_def, jakesCorr_def, CellFreeNetwork.jakesPhase_def,
    jakesPhase_def, CellFreeNetwork.symbolDuration_def, symbolDuration_def, toCellFreeNetwork,
    Equiv.symm_apply_apply]

theorem toCellFreeNetwork_jakesInnov {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.jakesInnov (finProdFinEquiv (l, k)) n = cnet.jakesInnov l k n := by
  rw [CellFreeNetwork.jakesInnov_def, jakesInnov_def, cnet.toCellFreeNetwork_jakesCorr]

theorem toCellFreeNetwork_channelVecZero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.channelVecZero j (finProdFinEquiv (l, k)) ω =
      cnet.cellularChannelVecZero j l k ω := by
  ext m
  simp only [CellFreeNetwork.channelVecZero_apply, CellFreeNetwork.smallScaleChannel_apply,
    cellularChannelVecZero_apply, toCellFreeNetwork_largeScaleFading]

theorem toCellFreeNetwork_innovVec {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.innovVec j (finProdFinEquiv (l, k)) n ω =
      cnet.cellularInnovVec j l k n ω := by
  ext m
  simp only [CellFreeNetwork.innovVec_apply, cellularInnovVec_apply,
    toCellFreeNetwork_largeScaleFading]

theorem toCellFreeNetwork_channelVec {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.channelVec j (finProdFinEquiv (l, k)) n ω =
      cnet.cellularChannelVec j l k n ω := by
  ext m
  simp only [CellFreeNetwork.channelVec_apply, cellularChannelVec_apply,
    cnet.toCellFreeNetwork_jakesCorr, cnet.toCellFreeNetwork_jakesInnov,
    cnet.toCellFreeNetwork_channelVecZero, cnet.toCellFreeNetwork_innovVec]

theorem toCellFreeNetwork_channelEstUp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.channelEstUp j (finProdFinEquiv (l, i)) ω =
      cnet.cellularChannelEstUp j l i ω := by
  ext m
  rw [CellFreeNetwork.channelEstUp_apply, CellFreeNetwork.ulPilotProcessed_apply,
    CellFreeNetwork.ulReceivePilot_mulVec_pilotUp, cellularChannelEstUp_apply,
    cellularUlPilotProcessed_apply, cnet.toCellFreeNetwork_mmseCoeffUp]
  congr 1
  simp only [toCellFreeNetwork_snrUp, toCellFreeNetwork_pilotUp]
  have hsum_cf :
      ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
        cnet.toCellFreeNetwork.channelVecZero j (finProdFinEquiv (l, i)) ω m +
      ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
        ∑ u' ∈ Finset.univ.erase (finProdFinEquiv (l, i)),
          cnet.toCellFreeNetwork.channelVecZero j u' ω m *
            pilotInner (cnet.toCellFreeNetwork.pilotUp u') (cnet.pilotUp i) =
      ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
        ∑ u' : Fin (Lc * Kc),
          cnet.toCellFreeNetwork.channelVecZero j u' ω m *
            pilotInner (cnet.toCellFreeNetwork.pilotUp u') (cnet.pilotUp i) := by
    have hnorm1 : pilotInner (cnet.toCellFreeNetwork.pilotUp (finProdFinEquiv (l, i)))
        (cnet.pilotUp i) = 1 := by
      simpa using cnet.pilotUp_orthonormal i i
    rw [← mul_one (cnet.toCellFreeNetwork.channelVecZero j (finProdFinEquiv (l, i)) ω m)]
    conv_lhs => lhs; rhs; rhs; rw [← hnorm1]
    rw [← mul_add, Finset.add_sum_erase Finset.univ
      (fun u' ↦ cnet.toCellFreeNetwork.channelVecZero j u' ω m *
        pilotInner (cnet.toCellFreeNetwork.pilotUp u') (cnet.pilotUp i))
      (Finset.mem_univ _)]
  rw [hsum_cf]
  simp only [Matrix.mulVec, dotProduct, cellularUlReceivePilot_apply, add_mul,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t _ ↦ by
    simp only [CellFreeNetwork.ulNoiseMatrix_apply])
  simp only [pilotInner_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [sum_fin_mul_eq_double_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  have hcv : cnet.toCellFreeNetwork.channelVecZero j (finProdFinEquiv (l', i')) ω m =
      cnet.cellularChannelVecZero j l' i' ω m :=
    congrFun (cnet.toCellFreeNetwork_channelVecZero j l' i' ω) m
  simp only [toCellFreeNetwork_pilotUp, hcv]
  ring

theorem toCellFreeNetwork_effChannel {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.effChannel (finProdFinEquiv (l, k)) (finProdFinEquiv (l', i')) ω =
      cnet.cellularEffChannel l k l' i' ω := by
  rw [CellFreeNetwork.effChannel_def, cellularEffChannel_def]
  have hterm : ∀ j : Fin Lc,
      ((Real.sqrt (cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l', i'))) : ℝ) : ℂ) *
        ∑ m : Fin Mc,
          cnet.toCellFreeNetwork.channelVecZero j (finProdFinEquiv (l, k)) ω m *
            starRingEnd ℂ (cnet.toCellFreeNetwork.channelEstUp j (finProdFinEquiv (l', i')) ω m) =
        if j = l' then
          ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
            ∑ m : Fin Mc, cnet.cellularChannelVecZero l' l k ω m *
              starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m)
        else 0 := fun j ↦ by
    by_cases hjl : j = l'
    · subst hjl
      have hcv := congrFun (cnet.toCellFreeNetwork_channelVecZero j l k ω)
      have hce := congrFun (cnet.toCellFreeNetwork_channelEstUp j j i' ω)
      simp [toCellFreeNetwork_powerControl, hcv, hce]
    · simp [toCellFreeNetwork_powerControl, hjl]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem toCellFreeNetwork_effChannelAt {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.effChannelAt (finProdFinEquiv (l, k))
        (finProdFinEquiv (l', i')) n ω =
      cnet.cellularEffChannelAt l k l' i' n ω := by
  rw [CellFreeNetwork.effChannelAt_def, cellularEffChannelAt_def]
  have hterm : ∀ j : Fin Lc,
      ((Real.sqrt (cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l', i'))) : ℝ) : ℂ) *
        ∑ m : Fin Mc,
          cnet.toCellFreeNetwork.channelVec j (finProdFinEquiv (l, k)) n ω m *
            starRingEnd ℂ (cnet.toCellFreeNetwork.channelEstUp j (finProdFinEquiv (l', i')) ω m) =
        if j = l' then
          ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
            ∑ m : Fin Mc, cnet.cellularChannelVec l' l k n ω m *
              starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m)
        else 0 := fun j ↦ by
    by_cases hjl : j = l'
    · subst hjl
      have hcv := congrFun (cnet.toCellFreeNetwork_channelVec j l k n ω)
      have hce := congrFun (cnet.toCellFreeNetwork_channelEstUp j j i' ω)
      simp [toCellFreeNetwork_powerControl, hcv, hce]
    · simp [toCellFreeNetwork_powerControl, hjl]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem toCellFreeNetwork_agingInnovEff {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.agingInnovEff (finProdFinEquiv (l, k))
        (finProdFinEquiv (l', i')) n ω =
      cnet.cellularAgingInnovEff l k l' i' n ω := by
  rw [CellFreeNetwork.agingInnovEff_def, cellularAgingInnovEff_def]
  have hterm : ∀ j : Fin Lc,
      ((Real.sqrt (cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l', i'))) : ℝ) : ℂ) *
        ∑ m : Fin Mc,
          cnet.toCellFreeNetwork.innovVec j (finProdFinEquiv (l, k)) n ω m *
            starRingEnd ℂ (cnet.toCellFreeNetwork.channelEstUp j (finProdFinEquiv (l', i')) ω m) =
        if j = l' then
          ((Real.sqrt (cnet.powerControl l' i') : ℝ) : ℂ) *
            ∑ m : Fin Mc, cnet.cellularInnovVec l' l k n ω m *
              starRingEnd ℂ (cnet.cellularChannelEstUp l' l' i' ω m)
        else 0 := fun j ↦ by
    by_cases hjl : j = l'
    · subst hjl
      have hiv := congrFun (cnet.toCellFreeNetwork_innovVec j l k n ω)
      have hce := congrFun (cnet.toCellFreeNetwork_channelEstUp j j i' ω)
      simp [toCellFreeNetwork_powerControl, hiv, hce]
    · simp [toCellFreeNetwork_powerControl, hjl]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem toCellFreeNetwork_dlPilotProcessed {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.dlPilotProcessed (finProdFinEquiv (l, k)) ω =
      cnet.cellularDlPilotProcessed l k ω := by
  rw [CellFreeNetwork.dlPilotProcessed_def, cellularDlPilotProcessed_def,
    CellFreeNetwork.dlReceivePilot_def, cellularDlReceivePilot_def, toCellFreeNetwork_pilotDp]
  congr 1
  ext t
  simp only [Pi.add_apply, Finset.sum_apply, CellFreeNetwork.dlNoiseVec_apply]
  refine congrArg₂ (· + ·) ?_ rfl
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMul, dotProduct, CellFreeNetwork.dlPilotMatrix_apply,
    cellularDlPilotMatrix_apply, toCellFreeNetwork_snrDp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hcv := congrFun (cnet.toCellFreeNetwork_channelVecZero j l k ω) m
  rw [hcv]
  congr 2
  rw [sum_fin_mul_eq_double_sum]
  have hinner : ∀ l' : Fin Lc,
      (∑ i' : Fin Kc, ((Real.sqrt (cnet.toCellFreeNetwork.powerControl j
          (finProdFinEquiv (l', i'))) : ℝ) : ℂ) *
        starRingEnd ℂ (cnet.toCellFreeNetwork.channelEstUp j (finProdFinEquiv (l', i')) ω m) *
        starRingEnd ℂ (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l', i')) t)) =
      if l' = j then
        ∑ i' : Fin Kc, ((Real.sqrt (cnet.powerControl j i') : ℝ) : ℂ) *
          starRingEnd ℂ (cnet.cellularChannelEstUp j j i' ω m) *
          starRingEnd ℂ (cnet.pilotDp i' t)
      else 0 := fun l' ↦ by
    by_cases hlj : l' = j
    · subst hlj
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hce := congrFun (cnet.toCellFreeNetwork_channelEstUp l' l' i' ω) m
      simp [toCellFreeNetwork_powerControl, toCellFreeNetwork_pilotDp, hce]
    · have hjl : j ≠ l' := fun h ↦ hlj h.symm
      rw [ite_eq_right hlj]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      simp [toCellFreeNetwork_powerControl, hjl]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem toCellFreeNetwork_dlGainEstVar {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.dlGainEstVar (finProdFinEquiv (l, k)) =
      cnet.cellularGainEstVar l k := by
  rw [CellFreeNetwork.dlGainEstVar_def, cellularGainEstVar_def, toCellFreeNetwork_snrDp]
  have hnum : (∑ j : Fin Lc, (Mc : ℝ) *
      cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l, k)) *
      cnet.toCellFreeNetwork.estVarUp j (finProdFinEquiv (l, k)) *
      cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, k))) =
      (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k := by
    have hterm : ∀ j : Fin Lc,
        (Mc : ℝ) * cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l, k)) *
          cnet.toCellFreeNetwork.estVarUp j (finProdFinEquiv (l, k)) *
          cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, k)) =
          if j = l then
            (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k
          else 0 := fun j ↦ by
      by_cases hjl : j = l
      · subst hjl
        rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
        simp [toCellFreeNetwork_powerControl, toCellFreeNetwork_largeScaleFading]
      · simp [toCellFreeNetwork_powerControl, hjl]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hden : (∑ j : Fin Lc, ∑ u' : Fin (Lc * Kc),
      (Mc : ℝ) * cnet.toCellFreeNetwork.powerControl j u' *
        cnet.toCellFreeNetwork.estVarUp j u' *
        cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, k)) *
        Complex.normSq (pilotInner (cnet.toCellFreeNetwork.pilotDp u')
          (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l, k))))) =
      ∑ l' : Fin Lc, (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
        cnet.largeScaleFading l' l k := by
    rw [Finset.sum_comm, sum_fin_mul_eq_double_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hi : ∀ i' : Fin Kc,
        (∑ j : Fin Lc, (Mc : ℝ) *
          cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l', i')) *
          cnet.toCellFreeNetwork.estVarUp j (finProdFinEquiv (l', i')) *
          cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, k)) *
          Complex.normSq (pilotInner (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l', i')))
            (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l, k))))) =
        if i' = k then
          (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
            cnet.largeScaleFading l' l k
        else 0 := fun i' ↦ by
      by_cases hik : i' = k
      · subst hik
        rw [ite_eq_left rfl]
        have hj : ∀ j : Fin Lc,
            (Mc : ℝ) * cnet.toCellFreeNetwork.powerControl j (finProdFinEquiv (l', i')) *
              cnet.toCellFreeNetwork.estVarUp j (finProdFinEquiv (l', i')) *
              cnet.toCellFreeNetwork.largeScaleFading j (finProdFinEquiv (l, i')) *
              Complex.normSq
                (pilotInner (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l', i')))
                  (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l, i')))) =
            if j = l' then
              (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
                cnet.largeScaleFading l' l i'
            else 0 := fun j ↦ by
          by_cases hjl : j = l'
          · subst hjl
            rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
            have hnorm1 : pilotInner
                (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (j, i')))
                (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l, i'))) = 1 := by
              simpa using cnet.pilotDp_orthonormal i' i'
            rw [hnorm1, Complex.normSq_one, mul_one]
            simp [toCellFreeNetwork_powerControl, toCellFreeNetwork_largeScaleFading]
          · simp [toCellFreeNetwork_powerControl, hjl]
        simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rw [ite_eq_right hik]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hnorm0 : pilotInner
            (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l', i')))
            (cnet.toCellFreeNetwork.pilotDp (finProdFinEquiv (l, k))) = 0 := by
          rw [toCellFreeNetwork_pilotDp, toCellFreeNetwork_pilotDp,
            cnet.pilotDp_orthonormal i' k, ite_eq_right hik]
        rw [hnorm0, Complex.normSq_zero, mul_zero]
    simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hnum, hden]

theorem toCellFreeNetwork_dlDataTxVec {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.dlDataTxVec j n ω = cnet.cellularDataTxVec j n ω := by
  ext m
  rw [CellFreeNetwork.dlDataTxVec_apply, cellularDataTxVec_apply, toCellFreeNetwork_snrData]
  congr 1
  rw [sum_fin_mul_eq_double_sum]
  have hinner : ∀ l' : Fin Lc,
      (∑ i' : Fin Kc, ((Real.sqrt (cnet.toCellFreeNetwork.powerControl j
          (finProdFinEquiv (l', i'))) : ℝ) : ℂ) *
        starRingEnd ℂ (cnet.toCellFreeNetwork.channelEstUp j (finProdFinEquiv (l', i')) ω m) *
        cnet.toCellFreeNetwork.dataSym (finProdFinEquiv (l', i')) n ω) =
      if l' = j then
        ∑ i' : Fin Kc, ((Real.sqrt (cnet.powerControl j i') : ℝ) : ℂ) *
          starRingEnd ℂ (cnet.cellularChannelEstUp j j i' ω m) * cnet.cellularDataSym j i' n ω
      else 0 := fun l' ↦ by
    by_cases hlj : l' = j
    · subst hlj
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hce := congrFun (cnet.toCellFreeNetwork_channelEstUp l' l' i' ω) m
      have hds : cnet.toCellFreeNetwork.dataSym (finProdFinEquiv (l', i')) n ω =
          cnet.cellularDataSym l' i' n ω := rfl
      simp [toCellFreeNetwork_powerControl, hce, hds]
    · have hjl : j ≠ l' := fun h ↦ hlj h.symm
      rw [ite_eq_right hlj]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      simp [toCellFreeNetwork_powerControl, hjl]
  simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem toCellFreeNetwork_dlDataRx {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.toCellFreeNetwork.dlDataRx (finProdFinEquiv (l, k)) n ω =
      cnet.cellularDataRx l k n ω := by
  rw [CellFreeNetwork.dlDataRx_def, cellularDataRx_def]
  have hnoi : cnet.toCellFreeNetwork.dlDataNoise (finProdFinEquiv (l, k)) n ω =
      cnet.cellularDlDataNoise l k n ω := rfl
  rw [hnoi]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cnet.toCellFreeNetwork_channelVec j l k n ω, cnet.toCellFreeNetwork_dlDataTxVec j n ω]

/-- Expected downlink data transmit power of BS `j` at symbol `n < τUp + τDp + τDd`:
`𝔼[∑_m |x_{j, m}[n]|^2] = E_d ∑_i M_c η_{ji} γ_{ji}^j`. -/
theorem integral_cellularDataTxVec_normSq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, ∑ m : Fin Mc, Complex.normSq (cnet.cellularDataTxVec j n ω m)
      ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) =
      cnet.snrData * ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl j i * cnet.estVarUp j j i := by
  let cf := cnet.toCellFreeNetwork
  have htx : (fun ω ↦ ∑ m : Fin Mc, Complex.normSq (cnet.cellularDataTxVec j n ω m)) =
      fun ω ↦ ∑ m : Fin Mc, Complex.normSq (cf.dlDataTxVec j n ω m) := by
    ext ω; exact Finset.sum_congr rfl fun m _ ↦
      by rw [← congrFun (cnet.toCellFreeNetwork_dlDataTxVec j n ω) m]
  rw [cellularMeasure_def, htx, cf.integral_dlDataTxVec_normSq j hn, toCellFreeNetwork_snrData]
  congr 1
  rw [sum_fin_mul_eq_double_sum]
  have houter : ∀ l' : Fin Lc,
      (∑ i : Fin Kc, (Mc : ℝ) * cf.powerControl j (finProdFinEquiv (l', i)) *
        cf.estVarUp j (finProdFinEquiv (l', i))) =
      if l' = j then ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl j i * cnet.estVarUp j j i
      else 0 := fun l' ↦ by
    by_cases hlj : l' = j
    · subst hlj
      rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cnet.toCellFreeNetwork_estVarUp]
      simp [cf, toCellFreeNetwork_powerControl]
    · have hjl : j ≠ l' := fun h ↦ hlj h.symm
      rw [ite_eq_right hlj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [cf, toCellFreeNetwork_powerControl, hjl]
  simp_rw [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Per-BS downlink data transmit power bound `𝔼[‖x_j[n]‖^2] ≤ E_d` under `powerControl_le`. -/
theorem integral_cellularDataTxVec_normSq_le {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j : Fin Lc) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, ∑ m : Fin Mc, Complex.normSq (cnet.cellularDataTxVec j n ω m)
      ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) ≤ cnet.snrData := by
  let cf := cnet.toCellFreeNetwork
  have htx : (fun ω ↦ ∑ m : Fin Mc, Complex.normSq (cnet.cellularDataTxVec j n ω m)) =
      fun ω ↦ ∑ m : Fin Mc, Complex.normSq (cf.dlDataTxVec j n ω m) := by
    ext ω; exact Finset.sum_congr rfl fun m _ ↦
      by rw [← congrFun (cnet.toCellFreeNetwork_dlDataTxVec j n ω) m]
  rw [cellularMeasure_def, htx, ← cnet.toCellFreeNetwork_snrData]
  exact cf.integral_dlDataTxVec_normSq_le j hn

/-- Appendix B (Equation `(48)` of `arXiv:2209.02777v1`): under intra-cell pilot orthonormality and
pilot reuse one across cells, the correlated uplink pilot observation `y_{up, jli} = Y_{up, j} φ_i`
at BS `j` decomposes into the co-pilot sum across all cells plus projected uplink noise:
`y_{up, jli}_m = √(τ_up E_up) ∑_{l'} g_{l'i}^j[0]_m + ∑_t w_{up, j}_{m, t} φ_i(t)`. -/
theorem cellularUlPilotProcessed_eq_decomp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (j l : Fin Lc) (i : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) (m : Fin Mc) :
    cnet.cellularUlPilotProcessed j l i ω m =
      ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
        (∑ l' : Fin Lc, cnet.cellularChannelVecZero j l' i ω m) +
        ∑ t : Fin τUp, stdMode (CellFreeNoiseIdx.ulNoise j m t) ω * cnet.pilotUp i t := by
  rw [cellularUlPilotProcessed_apply]
  simp only [Matrix.mulVec, dotProduct, cellularUlReceivePilot_apply, add_mul,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ rfl
  have hswap : (∑ t : Fin τUp, (((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
      (∑ l' : Fin Lc, ∑ i' : Fin Kc,
        cnet.cellularChannelVecZero j l' i' ω m * starRingEnd ℂ (cnet.pilotUp i' t))) *
      cnet.pilotUp i t) =
      ((Real.sqrt (τUp * cnet.snrUp) : ℝ) : ℂ) *
        ∑ l' : Fin Lc, ∑ i' : Fin Kc, cnet.cellularChannelVecZero j l' i' ω m *
          pilotInner (cnet.pilotUp i') (cnet.pilotUp i) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [pilotInner_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hswap]
  congr 1
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  simp_rw [cnet.pilotUp_orthonormal _ i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Appendix B (Equations `(51)`–`(52)` of `arXiv:2209.02777v1`): under intra-cell downlink pilot
orthonormality and pilot reuse one, the correlated downlink pilot observation
`\breve{y}_{dp, lk} = y_{dp, lk} ψ_k` at `UE_{lk}` decomposes into the desired effective channel
`d_{lkk}^l`, co-pilot channels `∑_{l' ≠ l} d_{lkk}^{l'}`, and projected downlink noise. -/
theorem cellularDlPilotProcessed_eq_decomp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDlPilotProcessed l k ω =
      ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) * cnet.cellularEffChannel l k l k ω +
        ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
          (∑ l' ∈ Finset.univ.erase l, cnet.cellularEffChannel l k l' k ω) +
        ∑ t : Fin τDp,
          stdMode (CellFreeNoiseIdx.dlNoise (finProdFinEquiv (l, k)) t) ω * cnet.pilotDp k t := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  rw [← cnet.toCellFreeNetwork_dlPilotProcessed l k ω,
    congrFun (cf.dlPilotProcessed_eq_sum u) ω]
  have hnoi : (∑ t : Fin τDp, cf.pilotDp u t * cf.dlNoiseVec u ω t) =
      ∑ t : Fin τDp,
        stdMode (CellFreeNoiseIdx.dlNoise (finProdFinEquiv (l, k)) t) ω * cnet.pilotDp k t :=
    Finset.sum_congr rfl fun t _ ↦ by
      simp only [cf, u, toCellFreeNetwork_pilotDp, CellFreeNetwork.dlNoiseVec_apply, mul_comm]
  have hsig : (∑ u' : Fin (Lc * Kc), pilotInner (cf.pilotDp u') (cf.pilotDp u) *
      cf.effChannel u u' ω) =
      cnet.cellularEffChannel l k l k ω +
        ∑ l' ∈ Finset.univ.erase l, cnet.cellularEffChannel l k l' k ω := by
    rw [sum_fin_mul_eq_double_sum]
    have hl' : ∀ l' : Fin Lc,
        (∑ i' : Fin Kc, pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u) *
          cf.effChannel u (finProdFinEquiv (l', i')) ω) =
        cnet.cellularEffChannel l k l' k ω := fun l' ↦ by
      have hi' : ∀ i' : Fin Kc,
          pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u) *
            cf.effChannel u (finProdFinEquiv (l', i')) ω =
          if i' = k then cnet.cellularEffChannel l k l' k ω else 0 := fun i' ↦ by
        have hp : pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u) =
            if i' = k then 1 else 0 := by simpa [cf, u] using cnet.pilotDp_orthonormal i' k
        rw [hp]
        by_cases hik : i' = k
        · subst hik
          rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
          exact cnet.toCellFreeNetwork_effChannel l i' l' i' ω
        · rw [ite_eq_right hik, ite_eq_right hik, zero_mul]
      simp_rw [hi', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hl']
    exact (Finset.add_sum_erase Finset.univ (fun l' ↦ cnet.cellularEffChannel l k l' k ω)
      (Finset.mem_univ l)).symm
  rw [hnoi, hsig, toCellFreeNetwork_snrDp, mul_add]

/-- At symbol instant `n = 0`, the time-varying cellular effective channel coincides with the
initial effective channel: `d_{lki'}^{l'}[0] = d_{lki'}^{l'}`. -/
@[simp]
theorem cellularEffChannelAt_zero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannelAt l k l' i' 0 ω = cnet.cellularEffChannel l k l' i' ω := by
  rw [← cnet.toCellFreeNetwork_effChannelAt l k l' i' 0 ω,
    cnet.toCellFreeNetwork.effChannelAt_zero, cnet.toCellFreeNetwork_effChannel]

/-- Appendix B aged cellular effective-channel decomposition:
`d_{lki'}^{l'}[n] = ρ_{lk}[n] d_{lki'}^{l'} + \bar{ρ}_{lk}[n] z_{l l' k i'}[n]`. -/
theorem cellularEffChannelAt_eq_decomp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    (l' : Fin Lc) (i' : Fin Kc) (n : ℕ) (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannelAt l k l' i' n ω =
      (cnet.jakesCorr l k n : ℂ) * cnet.cellularEffChannel l k l' i' ω +
        (cnet.jakesInnov l k n : ℂ) * cnet.cellularAgingInnovEff l k l' i' n ω := by
  rw [← cnet.toCellFreeNetwork_effChannelAt l k l' i' n ω,
    cnet.toCellFreeNetwork.effChannelAt_eq_decomp, cnet.toCellFreeNetwork_jakesCorr,
    cnet.toCellFreeNetwork_jakesInnov, cnet.toCellFreeNetwork_effChannel,
    cnet.toCellFreeNetwork_agingInnovEff]

/-- Appendix B aged desired cellular channel decomposition into downlink MMSE estimate `d̂_{lkk}^l`,
estimation error `d̃_{lkk}^l`, and aging innovation `z_{llkk}[n]`:
`d_{lkk}^l[n] = ρ_{lk}[n] d̂_{lkk}^l + ρ_{lk}[n] d̃_{lkk}^l + \bar{ρ}_{lk}[n] z_{llkk}[n]`. -/
theorem cellularEffChannelAt_self_eq_decomp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularEffChannelAt l k l k n ω =
      (cnet.jakesCorr l k n : ℂ) * cnet.cellularEffChannelEst l k ω +
        (cnet.jakesCorr l k n : ℂ) * cnet.cellularEffChannelErr l k ω +
        (cnet.jakesInnov l k n : ℂ) * cnet.cellularAgingInnovEff l k l k n ω := by
  rw [cnet.cellularEffChannelAt_eq_decomp l k l k n ω, cellularEffChannelErr_def]
  ring

/-- Appendix B (Equation `(55)` /  of `arXiv:2209.02777v1`):
the received downlink data signal `r_{d, lk}[n]` at `UE_{lk}` decomposes into the desired signal,
intra-cell interference (`i ≠ k` in cell `l`), inter-cell interference (`l' ≠ l`), and receiver
noise `w_{d, lk}[n]`:
`r_{d, lk}[n] = √(E_d) d_{lkk}^l[n] q_{lk}[n] + √(E_d) ∑_{i ≠ k} d_{lki}^l[n] q_{li}[n] +`
`√(E_d) ∑_{l' ≠ l} ∑_i d_{lki}^{l'}[n] q_{l'i}[n] + w_{d, lk}[n]`. -/
theorem cellularDataRx_eq_decomp {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (ω : CellularSampleSpace Lc Mc Kc τUp τDp τDd) :
    cnet.cellularDataRx l k n ω =
      ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          cnet.cellularEffChannelAt l k l k n ω * cnet.cellularDataSym l k n ω +
        ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          (∑ i ∈ Finset.univ.erase k,
            cnet.cellularEffChannelAt l k l i n ω * cnet.cellularDataSym l i n ω) +
        ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          (∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
            cnet.cellularEffChannelAt l k l' i n ω * cnet.cellularDataSym l' i n ω) +
        cnet.cellularDlDataNoise l k n ω := by
  rw [cellularDataRx_def]
  refine congrArg (· + cnet.cellularDlDataNoise l k n ω) ?_
  have hcell : ∀ l' : Fin Lc,
      cnet.cellularChannelVec l' l k n ω ⬝ᵥ cnet.cellularDataTxVec l' n ω =
        ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          ∑ i : Fin Kc, cnet.cellularEffChannelAt l k l' i n ω * cnet.cellularDataSym l' i n ω :=
    fun l' ↦ by
      simp only [dotProduct, cellularDataTxVec_apply, cellularEffChannelAt_def, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hcell, ← Finset.add_sum_erase Finset.univ
    (fun l' ↦ ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
      ∑ i : Fin Kc, cnet.cellularEffChannelAt l k l' i n ω * cnet.cellularDataSym l' i n ω)
    (Finset.mem_univ l), ← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ
    (fun i ↦ cnet.cellularEffChannelAt l k l i n ω * cnet.cellularDataSym l i n ω)
    (Finset.mem_univ k)]
  ring

end CellularNetwork

end Papers.arxiv_2209_02777
end
