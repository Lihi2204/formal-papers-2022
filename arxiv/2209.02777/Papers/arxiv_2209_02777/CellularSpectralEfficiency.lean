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

public import Papers.arxiv_2209_02777.CellularMoments

/-!
# Downlink Spectral Efficiency, Propositions 2–3, and Single-Cell Specialization in Cellular mMIMO

This module formalizes the closed-form downlink SINR and spectral efficiency expressions for
multi-cell massive MIMO under both downlink training (Proposition 2, Equations `(26)`–`(27)`) and
statistical CSI (Proposition 3, Equations `(28)`–`(29)`), the exact single-cell specialization
bridges from `CellFreeNetwork`, the Appendix B receiver side-information capacity lower bound,
the unconditional Shannon mutual-information lower bound, the downlink-training vs. statistical-CSI
ordering, the static (`n = 0`) Zuo et al. 2016 baseline, and mobility degradation monotonicity from
Section IV and Appendices B–C of Anand–Murthy–Chopra (`arXiv:2209.02777v1`).

## Main declarations

- **Cellular SINR & SE definitions (Equations `(26)`–`(29)`)**:
  `CellularNetwork.cellularSinrDTNum`, `CellularNetwork.cellularSinrDTDen`,
  `CellularNetwork.cellularSinrDT`, `CellularNetwork.cellularSeDT`,
  `CellularNetwork.cellularAvgSeDT`, `CellularNetwork.cellularAvgSumSeDT`,
  `CellularNetwork.cellularSinrCSINum`, `CellularNetwork.cellularSinrCSIDen`,
  `CellularNetwork.cellularSinrCSI`, `CellularNetwork.cellularSeCSI`,
  `CellularNetwork.cellularAvgSeCSI`, `CellularNetwork.cellularAvgSumSeCSI`.
- **Positivity & single-cell specialization bridges**:
  `CellularNetwork.cellularGainEstVar_nonneg`, `CellularNetwork.cellularGainEstVar_le`,
  `CellularNetwork.cellularSinrCSIDen_pos`, `CellularNetwork.cellularSinrDTDen_pos`,
  `CellularNetwork.cellularSinrDT_nonneg`, `CellularNetwork.cellularSinrCSI_nonneg`,
  `CellularNetwork.cellularSinrDT_eq_cfSinrDT`, `CellularNetwork.cellularSinrCSI_eq_cfSinrCSI`,
  `CellularNetwork.cellularSeDT_eq_cfSeDT`, `CellularNetwork.cellularSeCSI_eq_cfSeCSI`,
  `CellularNetwork.cellularAvgSeDT_eq_cfAvgSeDT`, `CellularNetwork.cellularAvgSeCSI_eq_cfAvgSeCSI`.
- **Propositions 2 & 3, mutual-information bounds, ordering, static limit & mobility monotonicity**:
  `CellularNetwork.cellular_sideInfo_rate_le_mutualInfo`,
  `CellularNetwork.proposition_2_cellularSinrDT_eq_moments`,
  `CellularNetwork.proposition_2_cellularSeDT_eq`,
  `CellularNetwork.cellularSinrCSI_eq_moments`,
  `CellularNetwork.proposition_3_cellularSeCSI_le_mutualInfo`,
  `CellularNetwork.cellularSinrCSI_le_cellularSinrDT`,
  `CellularNetwork.cellularSinrCSI_lt_cellularSinrDT`,
  `CellularNetwork.cellularSeCSI_le_cellularSeDT`,
  `CellularNetwork.cellularSeCSI_lt_cellularSeDT`,
  `CellularNetwork.cellularSinrDT_zero`, `CellularNetwork.cellularSinrCSI_zero`,
  `CellularNetwork.cellularSinrDT_mono_jakesCorrSq`,
  `CellularNetwork.cellularSeDT_mono_jakesCorrSq`,
  `CellularNetwork.cellularSinrCSI_mono_jakesCorrSq`,
  `CellularNetwork.cellularSeCSI_mono_jakesCorrSq`.

## Source correspondence

- `main.tex`:
  - Section IV, Proposition 2
    (, , Equations `(26)`–`(27)`), Proposition 3
    (, , Equations `(28)`–`(29)`), Appendix B
    (, Equations `(55)`–`(59)`), and Appendix C
    (, Equation `(60)`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal Nat Real

namespace Papers.arxiv_2209_02777

namespace CellularNetwork

/-! ### 1. Cellular Downlink SINR and Spectral Efficiency Definitions (Equations `(26)`–`(29)`) -/

/-- Numerator of `SINR_{lk}^{cell, DT}[n]` (Proposition 2, Eq. `(27)` / ):
`ρ_{lk}^2[n] (M_c √(η_{lk}) γ_{lk}^l)^2 + ρ_{lk}^2[n] κ_{lk}`. -/
def cellularSinrDTNum {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  (cnet.jakesCorr l k n) ^ 2 *
    ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 +
    (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k

theorem cellularSinrDTNum_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrDTNum l k n =
      (cnet.jakesCorr l k n) ^ 2 *
        ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 +
        (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := rfl

/-- Denominator of `SINR_{lk}^{cell, DT}[n]` (Proposition 2, Eq. `(27)` /
):
`∑_{l'=1}^{L_c} ∑_{i=1}^{K_c} M_c η_{l'i} γ_{l'i}^{l'} β_{lk}^{l'} +`
`ρ_{lk}^2[n] ∑_{l' ≠ l} (M_c √(η_{l'k}) γ_{l'k}^{l'} (β_{lk}^{l'} / β_{l'k}^{l'}))^2 -`
`ρ_{lk}^2[n] κ_{lk} + 1 / E_d`. -/
def cellularSinrDTDen {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  (∑ l' : Fin Lc, ∑ i : Fin Kc,
    (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k) +
    (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
      ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
        (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 -
    (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k + 1 / cnet.snrData

theorem cellularSinrDTDen_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrDTDen l k n =
      (∑ l' : Fin Lc, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k) +
        (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
            (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 -
        (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k + 1 / cnet.snrData := rfl

/-- Effective downlink SINR of `UE_{lk}` at symbol instant `n` with downlink training
(Proposition 2, Eq. `(27)` / ). -/
def cellularSinrDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  cnet.cellularSinrDTNum l k n / cnet.cellularSinrDTDen l k n

theorem cellularSinrDT_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrDT l k n =
      cnet.cellularSinrDTNum l k n / cnet.cellularSinrDTDen l k n := rfl

/-- Instantaneous achievable downlink SE of `UE_{lk}` at symbol instant `n` with downlink training
in cellular mMIMO: `SE_{lk}^{cell, DT}[n] = log₂(1 + SINR_{lk}^{cell, DT}[n])`
(Proposition 2, Eq. `(26)` / ). -/
def cellularSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  Real.logb 2 (1 + cnet.cellularSinrDT l k n)

theorem cellularSeDT_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSeDT l k n = Real.logb 2 (1 + cnet.cellularSinrDT l k n) := rfl

/-- Average downlink SE of `UE_{lk}` in cellular mMIMO with downlink training across
`τ_frame = τ_up + τ_dp + τ_dd` symbols. -/
def cellularAvgSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  (1 / (cnet.frameLenDT : ℝ)) *
    ∑ n ∈ Finset.Ico (τUp + τDp) cnet.frameLenDT, cnet.cellularSeDT l k n

theorem cellularAvgSeDT_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularAvgSeDT l k =
      (1 / (cnet.frameLenDT : ℝ)) *
        ∑ n ∈ Finset.Ico (τUp + τDp) cnet.frameLenDT, cnet.cellularSeDT l k n := rfl

/-- Average sum-SE of the cellular network with downlink training. -/
def cellularAvgSumSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : ℝ :=
  ∑ l : Fin Lc, ∑ k : Fin Kc, cnet.cellularAvgSeDT l k

theorem cellularAvgSumSeDT_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.cellularAvgSumSeDT = ∑ l : Fin Lc, ∑ k : Fin Kc, cnet.cellularAvgSeDT l k := rfl

/-- Numerator of `SINR_{lk}^{cell, CSI}[n]` (Proposition 3, Eq. `(29)` /
):
`ρ_{lk}^2[n] (M_c √(η_{lk}) γ_{lk}^l)^2`. -/
def cellularSinrCSINum {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  (cnet.jakesCorr l k n) ^ 2 *
    ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2

theorem cellularSinrCSINum_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrCSINum l k n =
      (cnet.jakesCorr l k n) ^ 2 *
        ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 := rfl

/-- Denominator of `SINR_{lk}^{cell, CSI}[n]` (Proposition 3, Eq. `(29)` /
):
`∑_{l'=1}^{L_c} ∑_{i=1}^{K_c} M_c η_{l'i} γ_{l'i}^{l'} β_{lk}^{l'} +`
`ρ_{lk}^2[n] ∑_{l' ≠ l} (M_c √(η_{l'k}) γ_{l'k}^{l'} (β_{lk}^{l'} / β_{l'k}^{l'}))^2 + 1 / E_d`.
-/
def cellularSinrCSIDen {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  (∑ l' : Fin Lc, ∑ i : Fin Kc,
    (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k) +
    (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
      ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
        (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 +
    1 / cnet.snrData

theorem cellularSinrCSIDen_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrCSIDen l k n =
      (∑ l' : Fin Lc, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k) +
        (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
            (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 +
        1 / cnet.snrData := rfl

/-- Effective downlink SINR of `UE_{lk}` at symbol instant `n` with statistical CSI
(Proposition 3, Eq. `(29)` / ). -/
def cellularSinrCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  cnet.cellularSinrCSINum l k n / cnet.cellularSinrCSIDen l k n

theorem cellularSinrCSI_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrCSI l k n =
      cnet.cellularSinrCSINum l k n / cnet.cellularSinrCSIDen l k n := rfl

/-- Instantaneous achievable downlink SE of `UE_{lk}` at symbol instant `n` with statistical CSI
in cellular mMIMO: `SE_{lk}^{cell, CSI}[n] = log₂(1 + SINR_{lk}^{cell, CSI}[n])`
(Proposition 3, Eq. `(28)` / ). -/
def cellularSeCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) : ℝ :=
  Real.logb 2 (1 + cnet.cellularSinrCSI l k n)

theorem cellularSeCSI_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSeCSI l k n = Real.logb 2 (1 + cnet.cellularSinrCSI l k n) := rfl

/-- Average downlink SE of `UE_{lk}` in cellular mMIMO with statistical CSI across
`τ_frame = τ_up + τ_dd` symbols. -/
def cellularAvgSeCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) : ℝ :=
  (1 / (cnet.frameLenCSI : ℝ)) *
    ∑ n ∈ Finset.Ico τUp cnet.frameLenCSI, cnet.cellularSeCSI l k n

theorem cellularAvgSeCSI_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularAvgSeCSI l k =
      (1 / (cnet.frameLenCSI : ℝ)) *
        ∑ n ∈ Finset.Ico τUp cnet.frameLenCSI, cnet.cellularSeCSI l k n := rfl

/-- Average sum-SE of the cellular network with statistical CSI. -/
def cellularAvgSumSeCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) : ℝ :=
  ∑ l : Fin Lc, ∑ k : Fin Kc, cnet.cellularAvgSeCSI l k

theorem cellularAvgSumSeCSI_def {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) :
    cnet.cellularAvgSumSeCSI = ∑ l : Fin Lc, ∑ k : Fin Kc, cnet.cellularAvgSeCSI l k := rfl

/-! ### 2. Positivity and Single-Cell Specialization Bridges -/

theorem cellularGainEstVar_nonneg {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    0 ≤ cnet.cellularGainEstVar l k := by
  rw [← cnet.toCellFreeNetwork_dlGainEstVar l k]
  exact cnet.toCellFreeNetwork.dlGainEstVar_nonneg (finProdFinEquiv (l, k))

theorem cellularGainEstVar_le {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularGainEstVar l k ≤
      (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k := by
  rw [← cnet.toCellFreeNetwork_dlGainEstVar l k, ← cnet.toCellFreeNetwork_effChannelVar l l k k]
  exact cnet.toCellFreeNetwork.dlGainEstVar_le_effChannelVar (finProdFinEquiv (l, k))

private lemma sum_cellular_effChannelVar_nonneg {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    0 ≤ ∑ l' : Fin Lc, ∑ i : Fin Kc,
      (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k :=
  Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg Mc) (cnet.powerControl_nonneg l' i))
      (cnet.estVarUp_nonneg l' l' i)) (cnet.largeScaleFading_pos l' l k).le

theorem cellularSinrCSIDen_pos {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    0 < cnet.cellularSinrCSIDen l k n := by
  rw [cellularSinrCSIDen_def]
  have h1 := cnet.sum_cellular_effChannelVar_nonneg l k
  have h2 : 0 ≤ (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
      ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
        (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l' _ ↦ sq_nonneg _)
  have h3 : 0 < 1 / cnet.snrData := one_div_pos.mpr cnet.snrData_pos
  linarith

theorem cellularSinrDTDen_pos {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    0 < cnet.cellularSinrDTDen l k n := by
  rw [cellularSinrDTDen_def]
  set s0 : ℝ :=
    (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k
  have hs0_le_double : s0 ≤ ∑ l' : Fin Lc, ∑ i : Fin Kc,
      (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i *
        cnet.largeScaleFading l' l k := by
    have hinner : s0 ≤ ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
        cnet.largeScaleFading l l k :=
      Finset.single_le_sum
        (f := fun i ↦ (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
          cnet.largeScaleFading l l k)
        (fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg Mc)
          (cnet.powerControl_nonneg l i)) (cnet.estVarUp_nonneg l l i))
          (cnet.largeScaleFading_pos l l k).le)
        (Finset.mem_univ k)
    have houter : (∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
        cnet.largeScaleFading l l k) ≤
        ∑ l' : Fin Lc, ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l' i *
          cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k :=
      Finset.single_le_sum
        (f := fun l' ↦ ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l' i *
          cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k)
        (fun l' _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg Mc) (cnet.powerControl_nonneg l' i))
            (cnet.estVarUp_nonneg l' l' i)) (cnet.largeScaleFading_pos l' l k).le)
        (Finset.mem_univ l)
    exact hinner.trans houter
  have hgain_le : (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k ≤ s0 := by
    calc (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k
        ≤ 1 * s0 := mul_le_mul (cnet.jakesCorr_sq_le_one l k n)
          (cnet.cellularGainEstVar_le l k) (cnet.cellularGainEstVar_nonneg l k) zero_le_one
      _ = s0 := one_mul s0
  have h2 : 0 ≤ (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
      ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
        (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun l' _ ↦ sq_nonneg _)
  have h3 : 0 < 1 / cnet.snrData := one_div_pos.mpr cnet.snrData_pos
  linarith

theorem cellularSinrDT_nonneg {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    0 ≤ cnet.cellularSinrDT l k n := by
  rw [cellularSinrDT_def, cellularSinrDTNum_def]
  exact div_nonneg
    (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (cnet.cellularGainEstVar_nonneg l k)))
    (cnet.cellularSinrDTDen_pos l k n).le

theorem cellularSinrCSI_nonneg {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    0 ≤ cnet.cellularSinrCSI l k n := by
  rw [cellularSinrCSI_def, cellularSinrCSINum_def]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (cnet.cellularSinrCSIDen_pos l k n).le

private lemma cfSinrDTNum_toCellFree {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.cfSinrDTNum (finProdFinEquiv (l, k)) n =
      cnet.snrData * cnet.cellularSinrDTNum l k n := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  rw [CellFreeNetwork.cfSinrDTNum_def, cellularSinrDTNum_def,
    cnet.toCellFreeNetwork_jakesCorr, cnet.toCellFreeNetwork_dlGainEstVar]
  have hsum : (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u) * cf.estVarUp j u) =
      (Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k := by
    have hterm : ∀ j : Fin Lc,
        (Mc : ℝ) * Real.sqrt (cf.powerControl j u) * cf.estVarUp j u =
          if j = l then (Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k
          else 0 := fun j ↦ by
      by_cases hjl : j = l
      · subst hjl
        rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
        simp [cf, u]
      · simp [cf, u, hjl]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum, toCellFreeNetwork_snrData]
  ring

private lemma cfSinrDTDen_toCellFree {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.cfSinrDTDen (finProdFinEquiv (l, k)) n =
      cnet.snrData * cnet.cellularSinrDTDen l k n := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  rw [CellFreeNetwork.cfSinrDTDen_def, CellFreeNetwork.cfMuiPower_def, cellularSinrDTDen_def,
    cnet.toCellFreeNetwork_jakesCorr, cnet.toCellFreeNetwork_dlGainEstVar,
    toCellFreeNetwork_snrData]
  have hsplit : (∑ u' ∈ Finset.univ.erase u,
      (cf.effChannelVar u u' +
        (cnet.jakesCorr l k n) ^ 2 *
          (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u') * cf.estVarUp j u' *
            (cf.largeScaleFading j u / cf.largeScaleFading j u')) ^ 2 *
          Complex.normSq (pilotInner (cf.pilotUp u') (cf.pilotUp u)))) +
      cf.effChannelVar u u =
      (∑ l' : Fin Lc, ∑ i' : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
          cnet.largeScaleFading l' l k) +
      (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
        ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 := by
    rw [Finset.sum_add_distrib]
    have hvar_sum : (∑ u' ∈ Finset.univ.erase u, cf.effChannelVar u u') + cf.effChannelVar u u =
        ∑ l' : Fin Lc, ∑ i' : Fin Kc,
          (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
            cnet.largeScaleFading l' l k := by
      rw [Finset.sum_erase_add Finset.univ (fun u' ↦ cf.effChannelVar u u') (Finset.mem_univ u),
        sum_fin_mul_eq_double_sum]
      exact Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun i' _ ↦
        cnet.toCellFreeNetwork_effChannelVar l l' k i'
    have hpc_term : ∀ u' : Fin (Lc * Kc),
        (cnet.jakesCorr l k n) ^ 2 *
          (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u') * cf.estVarUp j u' *
            (cf.largeScaleFading j u / cf.largeScaleFading j u')) ^ 2 *
          Complex.normSq (pilotInner (cf.pilotUp u') (cf.pilotUp u)) =
          if (finProdFinEquiv.symm u').2 = k then
            (cnet.jakesCorr l k n) ^ 2 *
              ((Mc : ℝ) * Real.sqrt (cnet.powerControl (finProdFinEquiv.symm u').1 k) *
                cnet.estVarUp (finProdFinEquiv.symm u').1 (finProdFinEquiv.symm u').1 k *
                (cnet.largeScaleFading (finProdFinEquiv.symm u').1 l k /
                  cnet.largeScaleFading (finProdFinEquiv.symm u').1
                    (finProdFinEquiv.symm u').1 k)) ^ 2
          else 0 := fun u' ↦ by
      obtain ⟨⟨l', i'⟩, rfl⟩ := finProdFinEquiv.surjective u'
      simp only [Equiv.symm_apply_apply]
      have hp : pilotInner (cf.pilotUp (finProdFinEquiv (l', i'))) (cf.pilotUp u) =
          if i' = k then 1 else 0 := by
        simpa [cf, u] using cnet.pilotUp_orthonormal i' k
      by_cases hik : i' = k
      · subst hik
        rw [ite_eq_left rfl, hp, ite_eq_left rfl, Complex.normSq_one, mul_one]
        congr 1; congr 1
        have hj : ∀ j : Fin Lc,
            (Mc : ℝ) * Real.sqrt (cf.powerControl j (finProdFinEquiv (l', i'))) *
              cf.estVarUp j (finProdFinEquiv (l', i')) *
              (cf.largeScaleFading j u / cf.largeScaleFading j (finProdFinEquiv (l', i'))) =
              if j = l' then
                (Mc : ℝ) * Real.sqrt (cnet.powerControl l' i') * cnet.estVarUp l' l' i' *
                  (cnet.largeScaleFading l' l i' / cnet.largeScaleFading l' l' i')
              else 0 := fun j ↦ by
          by_cases hjl : j = l'
          · subst hjl
            rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
            simp [cf, u]
          · simp [cf, u, hjl]
        simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rw [ite_eq_right hik, hp, ite_eq_right hik]
        simp
    have hpc_sum : (∑ u' ∈ Finset.univ.erase u,
        (cnet.jakesCorr l k n) ^ 2 *
          (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u') * cf.estVarUp j u' *
            (cf.largeScaleFading j u / cf.largeScaleFading j u')) ^ 2 *
          Complex.normSq (pilotInner (cf.pilotUp u') (cf.pilotUp u))) =
        (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
            (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 := by
      let G : Fin (Lc * Kc) → ℝ := fun u' ↦
        if (finProdFinEquiv.symm u').2 = k then
          (cnet.jakesCorr l k n) ^ 2 *
            ((Mc : ℝ) * Real.sqrt (cnet.powerControl (finProdFinEquiv.symm u').1 k) *
              cnet.estVarUp (finProdFinEquiv.symm u').1 (finProdFinEquiv.symm u').1 k *
              (cnet.largeScaleFading (finProdFinEquiv.symm u').1 l k /
                cnet.largeScaleFading (finProdFinEquiv.symm u').1
                  (finProdFinEquiv.symm u').1 k)) ^ 2
        else 0
      rw [Finset.sum_congr rfl fun u' _ ↦ hpc_term u']
      have htotal : (∑ u' : Fin (Lc * Kc), G u') =
          ∑ l' : Fin Lc, (cnet.jakesCorr l k n) ^ 2 *
            ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
              (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 := by
        rw [sum_fin_mul_eq_double_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        have hi : ∀ i' : Fin Kc, G (finProdFinEquiv (l', i')) =
            if i' = k then
              (cnet.jakesCorr l k n) ^ 2 *
                ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
                  (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2
            else 0 := fun i' ↦ by
          simp only [G, Equiv.symm_apply_apply]
        simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hu_val : G u = (cnet.jakesCorr l k n) ^ 2 *
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k *
            (cnet.largeScaleFading l l k / cnet.largeScaleFading l l k)) ^ 2 := by
        simp only [G, u, Equiv.symm_apply_apply, ite_true]
      have herase : (∑ u' ∈ Finset.univ.erase u, G u') =
          (∑ u' : Fin (Lc * Kc), G u') - G u := by
        rw [← Finset.sum_erase_add Finset.univ G (Finset.mem_univ u), add_sub_cancel_right]
      rw [herase, htotal, hu_val, ← Finset.sum_erase_add Finset.univ
        (fun l' : Fin Lc ↦ (cnet.jakesCorr l k n) ^ 2 *
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
            (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2)
        (Finset.mem_univ l), add_sub_cancel_right, ← Finset.mul_sum]
    rw [hpc_sum]
    linarith [hvar_sum]
  have hEd_ne : cnet.snrData ≠ 0 := cnet.snrData_pos.ne'
  calc cnet.snrData * ∑ u' ∈ Finset.univ.erase u,
        (cf.effChannelVar u u' +
          (cnet.jakesCorr l k n) ^ 2 *
            (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u') * cf.estVarUp j u' *
              (cf.largeScaleFading j u / cf.largeScaleFading j u')) ^ 2 *
            Complex.normSq (pilotInner (cf.pilotUp u') (cf.pilotUp u))) +
        cnet.snrData * (cf.effChannelVar u u -
          (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k) + 1
      = cnet.snrData * ((∑ u' ∈ Finset.univ.erase u,
          (cf.effChannelVar u u' +
            (cnet.jakesCorr l k n) ^ 2 *
              (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u') * cf.estVarUp j u' *
                (cf.largeScaleFading j u / cf.largeScaleFading j u')) ^ 2 *
              Complex.normSq (pilotInner (cf.pilotUp u') (cf.pilotUp u)))) +
          cf.effChannelVar u u -
          (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k) + 1 := by ring
    _ = cnet.snrData * ((∑ l' : Fin Lc, ∑ i' : Fin Kc,
          (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
            cnet.largeScaleFading l' l k) +
          (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
            ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
              (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 -
          (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k) + 1 := by rw [hsplit]
    _ = cnet.snrData * ((∑ l' : Fin Lc, ∑ i' : Fin Kc,
          (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
            cnet.largeScaleFading l' l k) +
          (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
            ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
              (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 -
          (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k +
          1 / cnet.snrData) := by
        rw [mul_add, mul_one_div_cancel hEd_ne]

/-- **Exact Single-Cell Specialization Bridge (Downlink Training SINR)**:
under the canonical single-cell embedding `cf = cnet.toCellFreeNetwork`, the cell-free
downlink-training SINR `cf.cfSinrDT (finProdFinEquiv (l, k)) n` equals identically the
multi-cell SINR `cnet.cellularSinrDT l k n` of Proposition 2. -/
theorem cellularSinrDT_eq_cfSinrDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.cfSinrDT (finProdFinEquiv (l, k)) n =
      cnet.cellularSinrDT l k n := by
  rw [CellFreeNetwork.cfSinrDT_def, cellularSinrDT_def, cnet.cfSinrDTNum_toCellFree,
    cnet.cfSinrDTDen_toCellFree, mul_div_mul_left _ _ cnet.snrData_pos.ne']

/-- **Exact Single-Cell Specialization Bridge (Statistical CSI SINR)**:
under `cf = cnet.toCellFreeNetwork`, the cell-free statistical-CSI SINR
`cf.cfSinrCSI (finProdFinEquiv (l, k)) n` equals identically `cnet.cellularSinrCSI l k n` of
Proposition 3. -/
theorem cellularSinrCSI_eq_cfSinrCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.cfSinrCSI (finProdFinEquiv (l, k)) n =
      cnet.cellularSinrCSI l k n := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  rw [CellFreeNetwork.cfSinrCSI_def, cellularSinrCSI_def]
  have hnum : cf.cfSinrCSINum u n = cnet.snrData * cnet.cellularSinrCSINum l k n := by
    have h1 : cf.cfSinrCSINum u n =
        cf.cfSinrDTNum u n - (cf.jakesCorr u n) ^ 2 * cf.snrData * cf.dlGainEstVar u := by
      rw [CellFreeNetwork.cfSinrDTNum_def, CellFreeNetwork.cfSinrCSINum_def]; ring
    have h2 : cnet.cellularSinrCSINum l k n =
        cnet.cellularSinrDTNum l k n -
          (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := by
      rw [cellularSinrDTNum_def, cellularSinrCSINum_def]; ring
    rw [h1, h2, cnet.cfSinrDTNum_toCellFree, cnet.toCellFreeNetwork_jakesCorr,
      cnet.toCellFreeNetwork_dlGainEstVar, toCellFreeNetwork_snrData]
    ring
  have hden : cf.cfSinrCSIDen u n = cnet.snrData * cnet.cellularSinrCSIDen l k n := by
    have h1 : cf.cfSinrCSIDen u n =
        cf.cfSinrDTDen u n + cf.snrData * ((cf.jakesCorr u n) ^ 2 * cf.dlGainEstVar u) := by
      rw [CellFreeNetwork.cfSinrDTDen_def, CellFreeNetwork.cfSinrCSIDen_def]; ring
    have h2 : cnet.cellularSinrCSIDen l k n =
        cnet.cellularSinrDTDen l k n +
          (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := by
      rw [cellularSinrDTDen_def, cellularSinrCSIDen_def]; ring
    rw [h1, h2, cnet.cfSinrDTDen_toCellFree, cnet.toCellFreeNetwork_jakesCorr,
      cnet.toCellFreeNetwork_dlGainEstVar, toCellFreeNetwork_snrData]
    ring
  rw [hnum, hden, mul_div_mul_left _ _ cnet.snrData_pos.ne']

/-- **Exact Single-Cell Specialization Bridge (Downlink Training SE)**:
under `cf = cnet.toCellFreeNetwork`,
`cf.cfSeDT (finProdFinEquiv (l, k)) n = cnet.cellularSeDT l k n`. -/
theorem cellularSeDT_eq_cfSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.cfSeDT (finProdFinEquiv (l, k)) n =
      cnet.cellularSeDT l k n := by
  rw [CellFreeNetwork.cfSeDT_def, cellularSeDT_def, cnet.cellularSinrDT_eq_cfSinrDT]

/-- **Exact Single-Cell Specialization Bridge (Statistical CSI SE)**:
under `cf = cnet.toCellFreeNetwork`,
`cf.cfSeCSI (finProdFinEquiv (l, k)) n = cnet.cellularSeCSI l k n`. -/
theorem cellularSeCSI_eq_cfSeCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.toCellFreeNetwork.cfSeCSI (finProdFinEquiv (l, k)) n =
      cnet.cellularSeCSI l k n := by
  rw [CellFreeNetwork.cfSeCSI_def, cellularSeCSI_def, cnet.cellularSinrCSI_eq_cfSinrCSI]

/-- **Exact Single-Cell Specialization Bridge (Average Downlink Training SE)**. -/
theorem cellularAvgSeDT_eq_cfAvgSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.cfAvgSeDT (finProdFinEquiv (l, k)) =
      cnet.cellularAvgSeDT l k := by
  rw [CellFreeNetwork.cfAvgSeDT_def, cellularAvgSeDT_def, CellFreeNetwork.frameLenDT_def,
    frameLenDT_def]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ cnet.cellularSeDT_eq_cfSeDT l k n

/-- **Exact Single-Cell Specialization Bridge (Average Statistical CSI SE)**. -/
theorem cellularAvgSeCSI_eq_cfAvgSeCSI {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.toCellFreeNetwork.cfAvgSeCSI (finProdFinEquiv (l, k)) =
      cnet.cellularAvgSeCSI l k := by
  rw [CellFreeNetwork.cfAvgSeCSI_def, cellularAvgSeCSI_def, CellFreeNetwork.frameLenCSI_def,
    frameLenCSI_def]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ cnet.cellularSeCSI_eq_cfSeCSI l k n

/-! ### 3. Propositions 2 and 3, Mutual-Information Bounds, Ordering, and Mobility Monotonicity -/

private lemma cellularEffChannelEst_eq_cf_add_const {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    ∃ δ : ℂ, cnet.cellularEffChannelEst l k =
      fun ω ↦ cnet.toCellFreeNetwork.effChannelEst (finProdFinEquiv (l, k)) ω + δ := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  have hmDes : (∑ j : Fin Lc, (Mc : ℝ) * Real.sqrt (cf.powerControl j u) * cf.estVarUp j u) =
      (Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k := by
    have hj : ∀ j : Fin Lc,
        (Mc : ℝ) * Real.sqrt (cf.powerControl j u) * cf.estVarUp j u =
          if j = l then (Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k
          else 0 := fun j ↦ by
      by_cases hjl : j = l
      · subst hjl; rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
        simp [cf, u, toCellFreeNetwork_powerControl]
      · simp [cf, u, toCellFreeNetwork_powerControl, hjl]
    simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmNum : (∑ j : Fin Lc, (Mc : ℝ) * cf.powerControl j u * cf.estVarUp j u *
      cf.largeScaleFading j u) =
      (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k := by
    have hj : ∀ j : Fin Lc,
        (Mc : ℝ) * cf.powerControl j u * cf.estVarUp j u * cf.largeScaleFading j u =
          if j = l then
            (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k
          else 0 := fun j ↦ by
      by_cases hjl : j = l
      · subst hjl; rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
        simp [cf, u, toCellFreeNetwork_powerControl, toCellFreeNetwork_largeScaleFading]
      · simp [cf, u, toCellFreeNetwork_powerControl, hjl]
    simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hmDen : (∑ j : Fin Lc, ∑ u' : Fin (Lc * Kc),
      (Mc : ℝ) * cf.powerControl j u' * cf.estVarUp j u' * cf.largeScaleFading j u *
        Complex.normSq (pilotInner (cf.pilotDp u') (cf.pilotDp u))) =
      ∑ l' : Fin Lc, (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
        cnet.largeScaleFading l' l k := by
    rw [Finset.sum_comm, sum_fin_mul_eq_double_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hi : ∀ i' : Fin Kc,
        (∑ j : Fin Lc, (Mc : ℝ) * cf.powerControl j (finProdFinEquiv (l', i')) *
          cf.estVarUp j (finProdFinEquiv (l', i')) * cf.largeScaleFading j u *
          Complex.normSq (pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u))) =
        if i' = k then
          (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k * cnet.largeScaleFading l' l k
        else 0 := fun i' ↦ by
      by_cases hik : i' = k
      · subst hik; rw [ite_eq_left rfl]
        have hj : ∀ j : Fin Lc,
            (Mc : ℝ) * cf.powerControl j (finProdFinEquiv (l', i')) *
              cf.estVarUp j (finProdFinEquiv (l', i')) * cf.largeScaleFading j u *
              Complex.normSq
                (pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u)) =
            if j = l' then
              (Mc : ℝ) * cnet.powerControl l' i' * cnet.estVarUp l' l' i' *
                cnet.largeScaleFading l' l i'
            else 0 := fun j ↦ by
          by_cases hjl : j = l'
          · subst hjl; rw [ite_eq_left rfl, cnet.toCellFreeNetwork_estVarUp]
            have hp1 : pilotInner (cf.pilotDp (finProdFinEquiv (j, i'))) (cf.pilotDp u) = 1 := by
              simpa [cf, u] using cnet.pilotDp_orthonormal i' i'
            rw [hp1, Complex.normSq_one, mul_one]
            simp [cf, u, toCellFreeNetwork_powerControl, toCellFreeNetwork_largeScaleFading]
          · simp [cf, u, toCellFreeNetwork_powerControl, hjl]
        simp_rw [hj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rw [ite_eq_right hik]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hp0 : pilotInner (cf.pilotDp (finProdFinEquiv (l', i'))) (cf.pilotDp u) = 0 := by
          simp [cf, u, toCellFreeNetwork_pilotDp, cnet.pilotDp_orthonormal i' k, hik]
        rw [hp0, Complex.normSq_zero, mul_zero]
    simp_rw [hi, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let gain : ℂ := ((Real.sqrt (τDp * cnet.snrDp) *
    ((Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k) /
    (1 + τDp * cnet.snrDp * ∑ l' : Fin Lc,
      (Mc : ℝ) * cnet.powerControl l' k * cnet.estVarUp l' l' k *
        cnet.largeScaleFading l' l k) : ℝ) : ℂ)
  let cfMeanObs : ℂ := ((Real.sqrt (τDp * cnet.snrDp) : ℝ) : ℂ) *
    (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ)
  let cellMeanObs : ℂ := ((Real.sqrt (τDp * cnet.snrDp) * ∑ l' : Fin Lc,
    (Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
      (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k) : ℝ) : ℂ)
  refine ⟨gain * (cfMeanObs - cellMeanObs), ?_⟩
  ext ω
  rw [cellularEffChannelEst_def, cf.effChannelEst_def u, toCellFreeNetwork_snrDp, hmDes, hmNum,
    hmDen, cnet.toCellFreeNetwork_dlPilotProcessed l k ω]
  change (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ) +
      gain * (cnet.cellularDlPilotProcessed l k ω - cellMeanObs) =
    (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k : ℝ) : ℂ) +
      gain * (cnet.cellularDlPilotProcessed l k ω - cfMeanObs) +
      gain * (cfMeanObs - cellMeanObs)
  ring

/-- **Appendix B Cellular Side-Information Capacity Lower Bound (`main.tex` line 947)**:
When `UE_{lk}` has access to its downlink MMSE channel estimate `d̂_{lkk}^l` alongside the received
downlink signal `r_{d, lk}[n]`, the achievable downlink spectral efficiency per channel use
satisfies the unconditional Shannon mutual-information lower bound on `cellularMeasure`. -/
theorem cellular_sideInfo_rate_le_mutualInfo {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    ∫ ω, Real.logb 2 (1 +
        cnet.snrData *
          ‖(cellularMeasure Lc Mc Kc τUp τDp τDd)[cnet.cellularEffChannelAt l k l k n |
            MeasurableSpace.comap (cnet.cellularEffChannelEst l k) inferInstance] ω‖ ^ 2 /
        (cnet.snrData *
          (∑ l' : Fin Lc, ∑ i : Fin Kc, (cellularMeasure Lc Mc Kc τUp τDp τDd)[
            fun ω' ↦ ‖cnet.cellularEffChannelAt l k l' i n ω'‖ ^ 2 |
            MeasurableSpace.comap (cnet.cellularEffChannelEst l k) inferInstance] ω) -
          cnet.snrData *
            ‖(cellularMeasure Lc Mc Kc τUp τDp τDd)[cnet.cellularEffChannelAt l k l k n |
              MeasurableSpace.comap (cnet.cellularEffChannelEst l k) inferInstance] ω‖ ^ 2 + 1))
      ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) ≤
      (InformationTheory.mutualInfoRV (cnet.cellularDataSym l k n)
        (fun ω ↦ (cnet.cellularDataRx l k n ω, cnet.cellularEffChannelEst l k ω))
        (cellularMeasure Lc Mc Kc τUp τDp τDd)).toReal / Real.log 2 := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  obtain ⟨δ, hδ⟩ := cnet.cellularEffChannelEst_eq_cf_add_const l k
  have hcomap : MeasurableSpace.comap (cnet.cellularEffChannelEst l k) inferInstance =
      MeasurableSpace.comap (cf.effChannelEst u) inferInstance := by
    refine le_antisymm ?_ ?_
    · have h1 : cnet.cellularEffChannelEst l k = (· + δ) ∘ cf.effChannelEst u := hδ
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.add_const δ).comap_le
    · have h2 : cf.effChannelEst u = (· - δ) ∘ cnet.cellularEffChannelEst l k := by
        ext ω; simp [cf, u, hδ]
      rw [h2, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_id.sub_const δ).comap_le
  have hbound := cf.sideInfo_rate_le_mutualInfo_dlDataRx u hn
  have hQ_meas : Measurable (cf.dataSym u n) := by
    change Measurable fun ω ↦ if hn' : n < τUp + τDp + τDd then
      stdMode (CellFreeNoiseIdx.dataSym u ⟨n, hn'⟩) ω else 0
    simp only [dite_eq_left hn]; exact measurable_stdMode _
  have hRx_meas : Measurable (cf.dlDataRx u n) := by
    have hcv : ∀ j m, Measurable fun ω ↦ cf.channelVec j u n ω m := fun j m ↦ by
      change Measurable fun ω ↦
        (cf.jakesCorr u n : ℂ) * (((Real.sqrt (cf.largeScaleFading j u) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.initChannel j u m) ω) +
        (cf.jakesInnov u n : ℂ) * if hn' : n < τUp + τDp + τDd then
          ((Real.sqrt (cf.largeScaleFading j u) : ℝ) : ℂ) *
            stdMode (CellFreeNoiseIdx.agingInnov j u m ⟨n, hn'⟩) ω else 0
      simp only [dite_eq_left hn]
      exact (((measurable_stdMode _).const_mul _).const_mul _).add
        (((measurable_stdMode _).const_mul _).const_mul _)
    have hce : ∀ j u' m, Measurable fun ω ↦ cf.channelEstUp j u' ω m := fun j u' m ↦ by
      change Measurable fun ω ↦ (cf.mmseCoeffUp j u' : ℂ) * ∑ t : Fin τUp,
        (((Real.sqrt (τUp * cf.snrUp) : ℝ) : ℂ) *
          (∑ j' : Fin (Lc * Kc), (((Real.sqrt (cf.largeScaleFading j j') : ℝ) : ℂ) *
            stdMode (CellFreeNoiseIdx.initChannel j j' m) ω) *
            starRingEnd ℂ (cf.pilotUp j' t)) +
          stdMode (CellFreeNoiseIdx.ulNoise j m t) ω) * cf.pilotUp u' t
      exact Measurable.const_mul (Finset.measurable_sum _ fun t _ ↦ Measurable.mul
        (Measurable.add ((Finset.measurable_sum _ fun j' _ ↦
          ((measurable_stdMode _).const_mul _).mul_const _).const_mul _)
          (measurable_stdMode _)) measurable_const) _
    have htx : ∀ j m, Measurable fun ω ↦ cf.dlDataTxVec j n ω m := fun j m ↦ by
      change Measurable fun ω ↦ ((Real.sqrt cf.snrData : ℝ) : ℂ) *
        ∑ u' : Fin (Lc * Kc), ((Real.sqrt (cf.powerControl j u') : ℝ) : ℂ) *
          starRingEnd ℂ (cf.channelEstUp j u' ω m) * cf.dataSym u' n ω
      refine Measurable.const_mul (Finset.measurable_sum _ fun u' _ ↦ ?_) _
      have hds : Measurable (cf.dataSym u' n) := by
        change Measurable fun ω ↦ if hn' : n < τUp + τDp + τDd then
          stdMode (CellFreeNoiseIdx.dataSym u' ⟨n, hn'⟩) ω else 0
        simp only [dite_eq_left hn]; exact measurable_stdMode _
      exact ((Complex.continuous_conj.measurable.comp (hce j u' m)).const_mul _).mul hds
    have hnoi : Measurable (cf.dlDataNoise u n) := by
      change Measurable fun ω ↦ if hn' : n < τUp + τDp + τDd then
        stdMode (CellFreeNoiseIdx.dataNoise u ⟨n, hn'⟩) ω else 0
      simp only [dite_eq_left hn]; exact measurable_stdMode _
    change Measurable fun ω ↦
      (∑ j : Fin Lc, ∑ m : Fin Mc, cf.channelVec j u n ω m * cf.dlDataTxVec j n ω m) +
        cf.dlDataNoise u n ω
    exact (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun m _ ↦
      (hcv j m).mul (htx j m)).add hnoi
  have hmi_eq :
      InformationTheory.mutualInfoRV (cf.dataSym u n)
        (fun ω ↦ (cf.dlDataRx u n ω, cf.effChannelEst u ω))
        (cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd) =
      InformationTheory.mutualInfoRV (cnet.cellularDataSym l k n)
        (fun ω ↦ (cnet.cellularDataRx l k n ω, cnet.cellularEffChannelEst l k ω))
        (cellularMeasure Lc Mc Kc τUp τDp τDd) := by
    have hrx : cnet.cellularDataRx l k n = cf.dlDataRx u n :=
      funext fun ω ↦ (cnet.toCellFreeNetwork_dlDataRx l k n ω).symm
    have hsym : cnet.cellularDataSym l k n = cf.dataSym u n := rfl
    rw [cellularMeasure_def, hsym, hrx]
    refine le_antisymm ?_ ?_
    · have hc1 : (fun ω ↦ (cf.dlDataRx u n ω, cf.effChannelEst u ω)) =
          (fun p : ℂ × ℂ ↦ (p.1, p.2 - δ)) ∘
            fun ω ↦ (cf.dlDataRx u n ω, cnet.cellularEffChannelEst l k ω) := by
        ext ω <;> simp [cf, u, hδ]
      have hid : cf.dataSym u n = id ∘ cf.dataSym u n := rfl
      have hEst_meas : Measurable (cnet.cellularEffChannelEst l k) := by
        rw [hδ]; exact (cf.measurable_effChannelEst u).add_const δ
      conv_lhs => rw [hid, hc1]
      exact InformationTheory.mutualInfoRV_comp_le hQ_meas.aemeasurable
        (hRx_meas.prodMk hEst_meas).aemeasurable measurable_id
        (measurable_fst.prodMk (measurable_snd.sub_const δ))
    · have hc2 : (fun ω ↦ (cf.dlDataRx u n ω, cnet.cellularEffChannelEst l k ω)) =
          (fun p : ℂ × ℂ ↦ (p.1, p.2 + δ)) ∘
            fun ω ↦ (cf.dlDataRx u n ω, cf.effChannelEst u ω) := by
        ext ω <;> simp [cf, u, hδ]
      have hid : cf.dataSym u n = id ∘ cf.dataSym u n := rfl
      conv_lhs => rw [hid, hc2]
      exact InformationTheory.mutualInfoRV_comp_le hQ_meas.aemeasurable
        (hRx_meas.prodMk (cf.measurable_effChannelEst u)).aemeasurable measurable_id
        (measurable_fst.prodMk (measurable_snd.add_const δ))
  rw [hmi_eq] at hbound
  refine le_trans (le_of_eq ?_) hbound
  rw [cellularMeasure_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have heff_self : cnet.cellularEffChannelAt l k l k n = cf.effChannelAt u u n :=
    funext fun ω' ↦ (cnet.toCellFreeNetwork_effChannelAt l k l k n ω').symm
  have heff_all : ∀ (l' : Fin Lc) (i : Fin Kc),
      (fun ω' ↦ ‖cnet.cellularEffChannelAt l k l' i n ω'‖ ^ 2) =
        fun ω' ↦ ‖cf.effChannelAt u (finProdFinEquiv (l', i)) n ω'‖ ^ 2 :=
    fun l' i ↦ funext fun ω' ↦ by rw [cnet.toCellFreeNetwork_effChannelAt l k l' i n ω']
  simp_rw [hcomap, heff_self, heff_all]
  rw [← sum_fin_mul_eq_double_sum
    (fun u' ↦ (cellFreeMeasure Lc Mc (Lc * Kc) τUp τDp τDd)[
      fun ω' ↦ ‖cf.effChannelAt u u' n ω'‖ ^ 2 |
      MeasurableSpace.comap (cf.effChannelEst u) inferInstance] ω)]
  rfl

/-- **Proposition 2 of `arXiv:2209.02777v1` (Cellular Downlink-Training SINR, Appendix B,
Eq. `(27)` / )**:
Evaluating the inter-cell interference, intra-cell interference, downlink channel estimation error,
and channel-aging innovation second moments on `cellularMeasure` yields identically
`cnet.cellularSinrDT l k n`. -/
theorem proposition_2_cellularSinrDT_eq_moments {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    ((cnet.jakesCorr l k n) ^ 2 *
        ∫ ω, Complex.normSq (cnet.cellularEffChannelEst l k ω)
          ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) /
      ((∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
          ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l' i n ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) +
        (∑ i ∈ Finset.univ.erase k,
          ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l i n ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) +
        (cnet.jakesCorr l k n) ^ 2 *
          ∫ ω, Complex.normSq (cnet.cellularEffChannelErr l k ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) +
        (cnet.jakesInnov l k n) ^ 2 *
          ∫ ω, Complex.normSq (cnet.cellularAgingInnovEff l k l k n ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) +
        1 / cnet.snrData) =
      cnet.cellularSinrDT l k n := by
  rw [cnet.integral_normSq_cellularEffChannelEst l k,
    cnet.integral_normSq_cellularEffChannelErr l k,
    cnet.integral_normSq_cellularAgingInnovEff l l k k hn]
  have hinter : (∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
      ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l' i n ω)
         ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) =
      (∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i *
          cnet.largeScaleFading l' l k) +
      (cnet.jakesCorr l k n) ^ 2 * ∑ l' ∈ Finset.univ.erase l,
        ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
          (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 := by
    have hl' : ∀ l' ∈ Finset.univ.erase l,
        (∑ i : Fin Kc, ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l' i n ω)
          ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) =
          (∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i *
            cnet.largeScaleFading l' l k) +
          (cnet.jakesCorr l k n) ^ 2 *
            ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
              (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2 := fun l' _ ↦ by
      simp_rw [cnet.integral_normSq_cellularEffChannelAt l l' k _ hn, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl hl', Finset.sum_add_distrib, Finset.mul_sum]
  have hintra : (∑ i ∈ Finset.univ.erase k,
      ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l i n ω)
        ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) =
      ∑ i ∈ Finset.univ.erase k,
        (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i * cnet.largeScaleFading l l k := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [cnet.integral_normSq_cellularEffChannelAt l l k i hn, ite_eq_right hik, add_zero]
  set s0 : ℝ :=
    (Mc : ℝ) * cnet.powerControl l k * cnet.estVarUp l l k * cnet.largeScaleFading l l k
  have hsq : (cnet.jakesCorr l k n) ^ 2 + (cnet.jakesInnov l k n) ^ 2 = 1 :=
    cnet.jakesCorr_sq_add_jakesInnov_sq l k n
  have hself : (cnet.jakesCorr l k n) ^ 2 * (s0 - cnet.cellularGainEstVar l k) +
      (cnet.jakesInnov l k n) ^ 2 * s0 =
      s0 - (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := by
    calc (cnet.jakesCorr l k n) ^ 2 * (s0 - cnet.cellularGainEstVar l k) +
          (cnet.jakesInnov l k n) ^ 2 * s0
        = ((cnet.jakesCorr l k n) ^ 2 + (cnet.jakesInnov l k n) ^ 2) * s0 -
            (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := by ring
      _ = 1 * s0 - (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := by rw [hsq]
      _ = s0 - (cnet.jakesCorr l k n) ^ 2 * cnet.cellularGainEstVar l k := by rw [one_mul]
  have hvar_merge :
      (∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i *
          cnet.largeScaleFading l' l k) +
        (∑ i ∈ Finset.univ.erase k,
          (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
            cnet.largeScaleFading l l k) + s0 =
      ∑ l' : Fin Lc, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i *
          cnet.largeScaleFading l' l k := by
    have hl_sum : (∑ i ∈ Finset.univ.erase k,
        (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
          cnet.largeScaleFading l l k) + s0 =
        ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
          cnet.largeScaleFading l l k :=
      Finset.sum_erase_add Finset.univ
        (fun i ↦ (Mc : ℝ) * cnet.powerControl l i * cnet.estVarUp l l i *
          cnet.largeScaleFading l l k) (Finset.mem_univ k)
    rw [add_assoc, hl_sum]
    exact Finset.sum_erase_add Finset.univ
      (fun l' ↦ ∑ i : Fin Kc, (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i *
        cnet.largeScaleFading l' l k) (Finset.mem_univ l)
  rw [hinter, hintra, cellularSinrDT_def, cellularSinrDTNum_def, cellularSinrDTDen_def]
  congr 1
  · ring
  · linarith [hself, hvar_merge]

/-- **Proposition 2 of `arXiv:2209.02777v1` (Cellular Downlink-Training SE, Eq. `(26)` /
)**. -/
theorem proposition_2_cellularSeDT_eq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    Real.logb 2 (1 + ((cnet.jakesCorr l k n) ^ 2 *
        ∫ ω, Complex.normSq (cnet.cellularEffChannelEst l k ω)
          ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) /
      ((∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
          ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l' i n ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) +
        (∑ i ∈ Finset.univ.erase k,
          ∫ ω, Complex.normSq (cnet.cellularEffChannelAt l k l i n ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)) +
        (cnet.jakesCorr l k n) ^ 2 *
          ∫ ω, Complex.normSq (cnet.cellularEffChannelErr l k ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) +
        (cnet.jakesInnov l k n) ^ 2 *
          ∫ ω, Complex.normSq (cnet.cellularAgingInnovEff l k l k n ω)
            ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) +
        1 / cnet.snrData)) =
      cnet.cellularSeDT l k n := by
  rw [cnet.proposition_2_cellularSinrDT_eq_moments l k hn, cellularSeDT_def]

/-- **Proposition 3 SINR Moment Identity (Appendix C, Eqs. `(29)` & `(60)` of
`arXiv:2209.02777v1`)**:
Evaluating the channel-hardening effective SINR of `UE_{lk}` (with explicit intra-cell and
inter-cell interference from Equation `(60)`) on `cellularMeasure` yields
`cnet.cellularSinrCSI l k n`. -/
theorem cellularSinrCSI_eq_moments {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    let G := cnet.cellularEffChannelAt l k l k n
    let Wint : CellularSampleSpace Lc Mc Kc τUp τDp τDd → ℂ :=
      fun ω ↦
        ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          (∑ i ∈ Finset.univ.erase k,
            cnet.cellularEffChannelAt l k l i n ω * cnet.cellularDataSym l i n ω) +
        ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          (∑ l' ∈ Finset.univ.erase l, ∑ i : Fin Kc,
            cnet.cellularEffChannelAt l k l' i n ω * cnet.cellularDataSym l' i n ω)
    cnet.snrData * ‖∫ ω, G ω ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)‖ ^ 2 /
      (cnet.snrData * ∫ ω, ‖G ω - ∫ ω', G ω' ∂(cellularMeasure Lc Mc Kc τUp τDp τDd)‖ ^ 2
          ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) +
        ∫ ω, ‖Wint ω‖ ^ 2 ∂(cellularMeasure Lc Mc Kc τUp τDp τDd) + 1) =
      cnet.cellularSinrCSI l k n := by
  intro G Wint
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  have hG : G = cf.effChannelAt u u n :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_effChannelAt l k l k n ω).symm
  have hWint : Wint = fun ω ↦ ((Real.sqrt cf.snrData : ℝ) : ℂ) *
      ∑ u' ∈ Finset.univ.erase u, cf.effChannelAt u u' n ω * cf.dataSym u' n ω := by
    ext ω
    have hrx := cnet.toCellFreeNetwork_dlDataRx l k n ω
    rw [cf.dlDataRx_eq_effChannelAt u n ω, cnet.cellularDataRx_eq_decomp l k n ω] at hrx
    have hdes : ((Real.sqrt cf.snrData : ℝ) : ℂ) * cf.effChannelAt u u n ω * cf.dataSym u n ω =
        ((Real.sqrt cnet.snrData : ℝ) : ℂ) *
          cnet.cellularEffChannelAt l k l k n ω * cnet.cellularDataSym l k n ω := by
      rw [show cf.snrData = cnet.snrData from rfl,
        show cf.effChannelAt u u n ω = cnet.cellularEffChannelAt l k l k n ω from
          cnet.toCellFreeNetwork_effChannelAt l k l k n ω]
      rfl
    have hnoi : cf.dlDataNoise u n ω = cnet.cellularDlDataNoise l k n ω := rfl
    rw [hdes, hnoi] at hrx
    dsimp only [Wint]
    linear_combination -hrx
  rw [← cnet.cellularSinrCSI_eq_cfSinrCSI l k n, ← cf.cfSinrCSI_eq_moments u hn]
  simp only [hG, hWint, cellularMeasure_def]
  rfl

/-- **Proposition 3 of `arXiv:2209.02777v1` (Cellular Statistical CSI Mutual Information Lower
Bound, Section IV & Appendix C, Equations `(28)`–`(29)`)**:
For every cell `l : Fin Lc`, user `k : Fin Kc`, and symbol instant `n < τUp + τDp + τDd`, the
closed-form statistical-CSI spectral efficiency `cnet.cellularSeCSI l k n` is an exact,
unconditional lower bound on the Shannon mutual information per channel use
`I(q_{lk}[n]; r_{d, lk}[n]) / ln 2` on `cellularMeasure`. -/
theorem proposition_3_cellularSeCSI_le_mutualInfo {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc)
    {n : ℕ} (hn : n < τUp + τDp + τDd) :
    cnet.cellularSeCSI l k n ≤
      (InformationTheory.mutualInfoRV (cnet.cellularDataSym l k n)
        (cnet.cellularDataRx l k n) (cellularMeasure Lc Mc Kc τUp τDp τDd)).toReal /
        Real.log 2 := by
  let cf := cnet.toCellFreeNetwork
  let u := finProdFinEquiv (l, k)
  have hrx : cnet.cellularDataRx l k n = cf.dlDataRx u n :=
    funext fun ω ↦ (cnet.toCellFreeNetwork_dlDataRx l k n ω).symm
  have hsym : cnet.cellularDataSym l k n = cf.dataSym u n := rfl
  rw [← cnet.cellularSeCSI_eq_cfSeCSI l k n, cellularMeasure_def, hsym, hrx]
  exact cf.cfSeCSI_le_mutualInfo u hn

/-- Downlink training achieves at least as high an effective SINR as statistical CSI in cellular
mMIMO: `SINR_{lk}^{cell, CSI}[n] ≤ SINR_{lk}^{cell, DT}[n]`. -/
theorem cellularSinrCSI_le_cellularSinrDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSinrCSI l k n ≤ cnet.cellularSinrDT l k n := by
  rw [← cnet.cellularSinrCSI_eq_cfSinrCSI, ← cnet.cellularSinrDT_eq_cfSinrDT]
  exact cnet.toCellFreeNetwork.cfSinrCSI_le_cfSinrDT (finProdFinEquiv (l, k)) n

/-- Strict cellular SINR advantage of downlink training over statistical CSI whenever
`ρ_{lk}[n] ≠ 0` and `κ_{lk} > 0`. -/
theorem cellularSinrCSI_lt_cellularSinrDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (hrho : cnet.jakesCorr l k n ≠ 0) (hκ : 0 < cnet.cellularGainEstVar l k) :
    cnet.cellularSinrCSI l k n < cnet.cellularSinrDT l k n := by
  rw [← cnet.cellularSinrCSI_eq_cfSinrCSI, ← cnet.cellularSinrDT_eq_cfSinrDT]
  refine cnet.toCellFreeNetwork.cfSinrCSI_lt_cfSinrDT (finProdFinEquiv (l, k)) n ?_
  rw [cnet.toCellFreeNetwork_jakesCorr, toCellFreeNetwork_snrData,
    cnet.toCellFreeNetwork_dlGainEstVar]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hrho) cnet.snrData_pos) hκ

/-- Downlink training achieves at least as high an instantaneous SE as statistical CSI in cellular
mMIMO: `SE_{lk}^{cell, CSI}[n] ≤ SE_{lk}^{cell, DT}[n]`. -/
theorem cellularSeCSI_le_cellularSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ) :
    cnet.cellularSeCSI l k n ≤ cnet.cellularSeDT l k n := by
  rw [← cnet.cellularSeCSI_eq_cfSeCSI, ← cnet.cellularSeDT_eq_cfSeDT]
  exact cnet.toCellFreeNetwork.cfSeCSI_le_cfSeDT (finProdFinEquiv (l, k)) n

/-- Strict instantaneous cellular SE advantage of downlink training over statistical CSI whenever
`ρ_{lk}[n] ≠ 0` and `κ_{lk} > 0`. -/
theorem cellularSeCSI_lt_cellularSeDT {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) (n : ℕ)
    (hrho : cnet.jakesCorr l k n ≠ 0) (hκ : 0 < cnet.cellularGainEstVar l k) :
    cnet.cellularSeCSI l k n < cnet.cellularSeDT l k n := by
  rw [← cnet.cellularSeCSI_eq_cfSeCSI, ← cnet.cellularSeDT_eq_cfSeDT]
  refine cnet.toCellFreeNetwork.cfSeCSI_lt_cfSeDT (finProdFinEquiv (l, k)) n ?_
  rw [cnet.toCellFreeNetwork_jakesCorr, toCellFreeNetwork_snrData,
    cnet.toCellFreeNetwork_dlGainEstVar]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hrho) cnet.snrData_pos) hκ

/-- Static special case (`n = 0`, Zuo et al. 2016 remark in Section IV) for cellular downlink
training SINR. -/
@[simp]
theorem cellularSinrDT_zero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularSinrDT l k 0 =
      (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2 +
        cnet.cellularGainEstVar l k) /
      ((∑ l' : Fin Lc, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k) +
        (∑ l' ∈ Finset.univ.erase l,
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
            (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2) -
        cnet.cellularGainEstVar l k + 1 / cnet.snrData) := by
  simp only [cellularSinrDT_def, cellularSinrDTNum_def, cellularSinrDTDen_def,
    cnet.jakesCorr_zero, one_pow, one_mul]

/-- Static special case (`n = 0`, Zuo et al. 2016 remark in Section IV) for cellular statistical
CSI SINR. -/
@[simp]
theorem cellularSinrCSI_zero {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) :
    cnet.cellularSinrCSI l k 0 =
      (((Mc : ℝ) * Real.sqrt (cnet.powerControl l k) * cnet.estVarUp l l k) ^ 2) /
      ((∑ l' : Fin Lc, ∑ i : Fin Kc,
        (Mc : ℝ) * cnet.powerControl l' i * cnet.estVarUp l' l' i * cnet.largeScaleFading l' l k) +
        (∑ l' ∈ Finset.univ.erase l,
          ((Mc : ℝ) * Real.sqrt (cnet.powerControl l' k) * cnet.estVarUp l' l' k *
            (cnet.largeScaleFading l' l k / cnet.largeScaleFading l' l' k)) ^ 2) +
        1 / cnet.snrData) := by
  simp only [cellularSinrCSI_def, cellularSinrCSINum_def, cellularSinrCSIDen_def,
    cnet.jakesCorr_zero, one_pow, one_mul]

/-- Mobility degradation monotonicity for cellular downlink-training SINR:
whenever `ρ_{lk}[n₂]^2 ≤ ρ_{lk}[n₁]^2`, `SINR_{lk}^{cell, DT}[n₂] ≤ SINR_{lk}^{cell, DT}[n₁]`.
-/
theorem cellularSinrDT_mono_jakesCorrSq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) {n₁ n₂ : ℕ}
    (hrho : (cnet.jakesCorr l k n₂) ^ 2 ≤ (cnet.jakesCorr l k n₁) ^ 2) :
    cnet.cellularSinrDT l k n₂ ≤ cnet.cellularSinrDT l k n₁ := by
  rw [← cnet.cellularSinrDT_eq_cfSinrDT, ← cnet.cellularSinrDT_eq_cfSinrDT]
  exact cnet.toCellFreeNetwork.cfSinrDT_mono_jakesCorrSq (finProdFinEquiv (l, k))
    (by simpa [cnet.toCellFreeNetwork_jakesCorr] using hrho)

/-- Mobility degradation monotonicity for instantaneous cellular downlink-training SE:
whenever `ρ_{lk}[n₂]^2 ≤ ρ_{lk}[n₁]^2`, `SE_{lk}^{cell, DT}[n₂] ≤ SE_{lk}^{cell, DT}[n₁]`. -/
theorem cellularSeDT_mono_jakesCorrSq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) {n₁ n₂ : ℕ}
    (hrho : (cnet.jakesCorr l k n₂) ^ 2 ≤ (cnet.jakesCorr l k n₁) ^ 2) :
    cnet.cellularSeDT l k n₂ ≤ cnet.cellularSeDT l k n₁ := by
  rw [← cnet.cellularSeDT_eq_cfSeDT, ← cnet.cellularSeDT_eq_cfSeDT]
  exact cnet.toCellFreeNetwork.cfSeDT_mono_jakesCorrSq (finProdFinEquiv (l, k))
    (by simpa [cnet.toCellFreeNetwork_jakesCorr] using hrho)

/-- Mobility degradation monotonicity for cellular statistical-CSI SINR:
whenever `ρ_{lk}[n₂]^2 ≤ ρ_{lk}[n₁]^2`, `SINR_{lk}^{cell, CSI}[n₂] ≤ SINR_{lk}^{cell, CSI}[n₁]`.
-/
theorem cellularSinrCSI_mono_jakesCorrSq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) {n₁ n₂ : ℕ}
    (hrho : (cnet.jakesCorr l k n₂) ^ 2 ≤ (cnet.jakesCorr l k n₁) ^ 2) :
    cnet.cellularSinrCSI l k n₂ ≤ cnet.cellularSinrCSI l k n₁ := by
  rw [← cnet.cellularSinrCSI_eq_cfSinrCSI, ← cnet.cellularSinrCSI_eq_cfSinrCSI]
  exact cnet.toCellFreeNetwork.cfSinrCSI_mono_jakesCorrSq (finProdFinEquiv (l, k))
    (by simpa [cnet.toCellFreeNetwork_jakesCorr] using hrho)

/-- Mobility degradation monotonicity for instantaneous cellular statistical-CSI SE:
whenever `ρ_{lk}[n₂]^2 ≤ ρ_{lk}[n₁]^2`, `SE_{lk}^{cell, CSI}[n₂] ≤ SE_{lk}^{cell, CSI}[n₁]`.
-/
theorem cellularSeCSI_mono_jakesCorrSq {Lc Mc Kc τUp τDp τDd : ℕ}
    (cnet : CellularNetwork Lc Mc Kc τUp τDp τDd) (l : Fin Lc) (k : Fin Kc) {n₁ n₂ : ℕ}
    (hrho : (cnet.jakesCorr l k n₂) ^ 2 ≤ (cnet.jakesCorr l k n₁) ^ 2) :
    cnet.cellularSeCSI l k n₂ ≤ cnet.cellularSeCSI l k n₁ := by
  rw [← cnet.cellularSeCSI_eq_cfSeCSI, ← cnet.cellularSeCSI_eq_cfSeCSI]
  exact cnet.toCellFreeNetwork.cfSeCSI_mono_jakesCorrSq (finProdFinEquiv (l, k))
    (by simpa [cnet.toCellFreeNetwork_jakesCorr] using hrho)

end CellularNetwork

end Papers.arxiv_2209_02777
end
