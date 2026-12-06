module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernandez-Hernandez, Simon Cancela,
   Rafael Terris-Gallego, Gonzalo Seco-Granados, José A. López-Salcedo, C. O'Driscoll, J.
   Winkel, A. dalla Chiara, C. Sarto, Vincent Rijmen, Daniel Blonski, Javier de Blas,
   "Semi-Assisted Signal Authentication Based on Galileo ACAS", arXiv:2204.14026v1,
   https://arxiv.org/abs/2204.14026. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2204_14026.Crypto

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# E6C Snapshot Timing, E1–E6 Bias, Frequency Offset, and Annex A Residual Cancellation

Formalizes Section "ECS and Snapshot Signal Correlation" (Equations (8)–(21)) and the algebraic
pseudorange residual derivation in Annex A (`paper.md:357–365`) of *Semi-Assisted Signal
Authentication Based on Galileo ACAS* (`arXiv:2204.14026v1`).

## Main definitions

* `galileoE6ChipRate`, `galileoF1MHz`, `galileoF6MHz`: Galileo E6C chip rate and E1/E6 carrier
  frequencies (`paper.md:184, 242`).
* `satPropTerm`, `snapshotStart`, `snapshotEnd`, `allSnapshotStart`, `allSnapshotEnd`, `acqStart`,
  `acqEnd`: per-satellite a priori E6C snapshot (Eqs. (8)–(9)), multi-satellite combined snapshot
  (Eqs. (10)–(12)), and post-disclosure narrowed acquisition window (Eqs. (13)–(14)).
* `timeBiasE1E6`, `satClockOffsetE6`, `pseudorangeE1Corrected`, `ionoDelay`,
  `ionoDispersionFactor`, `ionoDiffDelay`: E1–E6 bias and ionospheric dispersion model
  (Eqs. (15)–(19)).
* `freqOffsetE6`, `freqOffsetDiffRepaired`: E1-to-E6 Doppler/oscillator frequency scaling
  (Eq. (20) and repaired additive decomposition of `paper.md:255`).
* `estimatedPseudorangeE6`, `rawPseudorangeE1`, `rawPseudorangeE6`: E6 pseudorange estimation
  (Eq. (21)) and Annex A pseudorange decomposition.

## Main results

* `satSnapshot_subset_allSnapshot`, `allSnapshot_isLeast_cover`, `allSnapshot_duration`: the
  combined all-satellite snapshot (Eqs. (10)–(11)) is the tightest interval covering every
  satellite's a priori snapshot, broadened by `max - min` of the propagation-and-bias terms.
* `acqWindow_subset_allSnapshot`, `cryptoAcqWindow_subset_allSnapshot`: every post-disclosure
  acquisition window (Eqs. (13)–(14)) with `Δτ` from Equation (6) lies inside both the
  per-satellite and all-satellite snapshots.
* `ionoDispersionFactor_galileo_bounds`, `ionoDispersionFactor_galileo_sq_lt`: for Galileo E1/E6,
  `f₁² / f₆² - 1 ∈ (0.517, 0.518)`, hence `(f₁² / f₆² - 1)² < f₁² / f₆² - 1`.
* `freqOffsetE6_eq_wavelength_ratio`, `counterexample_line255_freqOffset_sign`,
  `freqOffsetE6_eq_add_repaired`: Equation (20) verified, compiling counterexample to the literal
  sign in `paper.md:255`, and sharp repair.
* `pseudorangeResidual_eq_annexA`, `counterexample_annexA_line360_missing_satClock`: exact
  cancellation of range, receiver/satellite clock biases, modeled ionosphere, and troposphere in
  Annex A, plus counterexample showing `paper.md:360` omits `-δt_{sat,E1}^k`.
-/

public section

namespace Papers.arxiv_2204_14026

open Cslib.Crypto

/-! ### Physical Galileo E1/E6 constants -/

/-- Galileo E6C spreading code chip rate `R_c = 5.115 × 10^6` chips/s (`paper.md:184`). -/
@[expose] def galileoE6ChipRate : ℝ := 5115000

/-- Galileo E1 carrier frequency `f_1 = 1575.42` MHz (`paper.md:242`). -/
@[expose] def galileoF1MHz : ℝ := 1575.42

/-- Galileo E6 carrier frequency `f_6 = 1278.75` MHz (`paper.md:242`). -/
@[expose] def galileoF6MHz : ℝ := 1278.75

/-- Positivity of the Galileo E6C chip rate. -/
theorem galileoE6ChipRate_pos : 0 < galileoE6ChipRate := by
  unfold galileoE6ChipRate
  norm_num

/-- Positivity of the Galileo E1 carrier frequency. -/
theorem galileoF1MHz_pos : 0 < galileoF1MHz := by
  unfold galileoF1MHz
  norm_num

/-- Positivity of the Galileo E6 carrier frequency. -/
theorem galileoF6MHz_pos : 0 < galileoF6MHz := by
  unfold galileoF6MHz
  norm_num

/-- Galileo E6 carrier frequency is strictly below the E1 carrier frequency. -/
theorem galileoF6MHz_lt_galileoF1MHz : galileoF6MHz < galileoF1MHz := by
  unfold galileoF6MHz galileoF1MHz
  norm_num

/-! ### Equations (8)–(14): Per-satellite, all-satellite, and narrowed E6C snapshots -/

/-- **Equation (12)** (`paper.md:194`): composite propagation, satellite E1 clock offset, and E1–E6
bias term `τ_prop^k - δt_{sat,E1}^k + δ_{E1,E6}^k` for satellite `k`. -/
def satPropTerm (τProp δtSatE1 δE1E6 : ℝ) : ℝ :=
  τProp - δtSatE1 + δE1E6

/-- Difference of two satellites' composite propagation terms with equal clock/bias offsets equals
the difference of their propagation times. -/
theorem satPropTerm_sub_same_bias (τ₁ τ₂ δtSatE1 δE1E6 : ℝ) :
    satPropTerm τ₂ δtSatE1 δE1E6 - satPropTerm τ₁ δtSatE1 δE1E6 = τ₂ - τ₁ := by
  unfold satPropTerm
  ring

/-- **Equation (8)** (`paper.md:173`): per-satellite a priori E6C snapshot start time
`t_{start,j}^k = GST_j + δ_RECS + τ_prop^k - δt_{sat,E1}^k + δt_{rx,E1} + δ_{E1,E6}^k`. -/
def snapshotStart (gst δRecs τProp δtSatE1 δtRxE1 δE1E6 : ℝ) : ℝ :=
  gst + δRecs + τProp - δtSatE1 + δtRxE1 + δE1E6

/-- `snapshotStart` expressed via the composite term `satPropTerm` of Equation (12). -/
theorem snapshotStart_eq_satPropTerm (gst δRecs τProp δtSatE1 δtRxE1 δE1E6 : ℝ) :
    snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6 =
      gst + δRecs + satPropTerm τProp δtSatE1 δE1E6 + δtRxE1 := by
  unfold snapshotStart satPropTerm
  ring

/-- **Equation (9)** (`paper.md:181`): per-satellite a priori E6C snapshot end time
`t_{end,j}^k = t_{start,j}^k + Δτ_MAX + Nchips / R_c`. -/
noncomputable def snapshotEnd (gst δRecs τProp δtSatE1 δtRxE1 δE1E6 ΔτMax nChips chipRate : ℝ) :
    ℝ :=
  snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6 + ΔτMax + nChips / chipRate

/-- Duration of a per-satellite a priori snapshot (Eqs. (8)–(9)). -/
theorem snapshot_duration (gst δRecs τProp δtSatE1 δtRxE1 δE1E6 ΔτMax nChips chipRate : ℝ) :
    snapshotEnd gst δRecs τProp δtSatE1 δtRxE1 δE1E6 ΔτMax nChips chipRate -
      snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6 =
      ΔτMax + nChips / chipRate := by
  unfold snapshotEnd
  ring

/-- **Equation (10)** (`paper.md:187`): all-satellite combined snapshot start time
`t_{start,j}^{all} = GST_j + δ_RECS + min(τ_{sat,prop}^{all}) + δt_{rx,E1}`. -/
noncomputable def allSnapshotStart {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 : ℝ) (satProp : ι → ℝ) : ℝ :=
  gst + δRecs + Finset.univ.inf' Finset.univ_nonempty satProp + δtRxE1

/-- **Equation (11)** (`paper.md:188`): all-satellite combined snapshot end time
`t_{end,j}^{all} = GST_j + δ_RECS + max(τ_{sat,prop}^{all}) + δt_{rx,E1} + Δτ_MAX + Nchips / R_c`.
-/
noncomputable def allSnapshotEnd {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 ΔτMax nChips chipRate : ℝ) (satProp : ι → ℝ) : ℝ :=
  gst + δRecs + Finset.univ.sup' Finset.univ_nonempty satProp + δtRxE1 + ΔτMax + nChips / chipRate

/-- The combined snapshot starts no later than every individual satellite's snapshot
(`paper.md:197`). -/
theorem allSnapshotStart_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) (k : ι) :
    allSnapshotStart gst δRecs δtRxE1 (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) ≤
      snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k) := by
  rw [snapshotStart_eq_satPropTerm, allSnapshotStart]
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) ≤
      satPropTerm (τProp k) (δtSatE1 k) (δE1E6 k) :=
    Finset.inf'_le _ (Finset.mem_univ k)
  linarith

/-- The combined snapshot starts at the earliest-to-arrive satellite (`paper.md:197`). -/
theorem exists_snapshotStart_eq_allSnapshotStart {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) :
    ∃ k : ι,
      snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k) =
        allSnapshotStart gst δRecs δtRxE1
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i))
  refine ⟨k, ?_⟩
  rw [snapshotStart_eq_satPropTerm, allSnapshotStart, ← hk]

/-- The combined snapshot ends no earlier than every individual satellite's snapshot
(`paper.md:197`). -/
theorem le_allSnapshotEnd {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 ΔτMax nChips chipRate : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) (k : ι) :
    snapshotEnd gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k) ΔτMax nChips chipRate ≤
      allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate
        (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) := by
  rw [snapshotEnd, snapshotStart_eq_satPropTerm, allSnapshotEnd]
  have hsup : satPropTerm (τProp k) (δtSatE1 k) (δE1E6 k) ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) :=
    Finset.le_sup' (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) (Finset.mem_univ k)
  linarith

/-- The combined snapshot finishes at the end of the latest satellite's ECS (`paper.md:197`). -/
theorem exists_snapshotEnd_eq_allSnapshotEnd {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 ΔτMax nChips chipRate : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) :
    ∃ k : ι,
      snapshotEnd gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k) ΔτMax nChips chipRate =
        allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i))
  refine ⟨k, ?_⟩
  rw [snapshotEnd, snapshotStart_eq_satPropTerm, allSnapshotEnd, ← hk]

/-- Every satellite's a priori snapshot `[t_{start,j}^k, t_{end,j}^k)` is contained in the
all-satellite combined snapshot `[t_{start,j}^{all}, t_{end,j}^{all})` (`paper.md:184–197`). -/
theorem satSnapshot_subset_allSnapshot {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 ΔτMax nChips chipRate : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) (k : ι) :
    Set.Ico
        (snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k))
        (snapshotEnd gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k) ΔτMax nChips chipRate) ⊆
      Set.Ico
        (allSnapshotStart gst δRecs δtRxE1
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)))
        (allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i))) :=
  Set.Ico_subset_Ico
    (allSnapshotStart_le gst δRecs δtRxE1 τProp δtSatE1 δE1E6 k)
    (le_allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate τProp δtSatE1 δE1E6 k)

/-- Optimality of Equations (10)–(11): when `Δτ_MAX + Nchips / R_c > 0`, any half-open interval
`[a, b)` covering every satellite's a priori snapshot contains `[t_{start}^{all}, t_{end}^{all})`.
-/
theorem allSnapshot_isLeast_cover {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 ΔτMax nChips chipRate a b : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ)
    (hdur : 0 < ΔτMax + nChips / chipRate)
    (hcover : ∀ k : ι,
      Set.Ico
        (snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k))
        (snapshotEnd gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k) ΔτMax nChips chipRate) ⊆
      Set.Ico a b) :
    Set.Ico
        (allSnapshotStart gst δRecs δtRxE1
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)))
        (allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i))) ⊆
      Set.Ico a b := by
  obtain ⟨kMin, hkMin⟩ :=
    exists_snapshotStart_eq_allSnapshotStart gst δRecs δtRxE1 τProp δtSatE1 δE1E6
  obtain ⟨kMax, hkMax⟩ :=
    exists_snapshotEnd_eq_allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate τProp δtSatE1 δE1E6
  have ha : a ≤ allSnapshotStart gst δRecs δtRxE1
      (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) := by
    have hlt : snapshotStart gst δRecs (τProp kMin) (δtSatE1 kMin) δtRxE1 (δE1E6 kMin) <
        snapshotEnd gst δRecs (τProp kMin) (δtSatE1 kMin) δtRxE1 (δE1E6 kMin)
          ΔτMax nChips chipRate := by
      unfold snapshotEnd
      linarith
    have hmem := hcover kMin ⟨le_rfl, hlt⟩
    linarith [hmem.1, hkMin]
  have hb : allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate
      (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)) ≤ b := by
    by_contra hlt
    push Not at hlt
    set sMax := snapshotStart gst δRecs (τProp kMax) (δtSatE1 kMax) δtRxE1 (δE1E6 kMax)
    set eMax := snapshotEnd gst δRecs (τProp kMax) (δtSatE1 kMax) δtRxE1 (δE1E6 kMax)
      ΔτMax nChips chipRate
    have hse : sMax < eMax := by
      simp only [sMax, eMax, snapshotEnd]
      linarith
    have hb_lt_e : b < eMax := by linarith [hkMax]
    set x := max sMax b
    have hx_mem : x ∈ Set.Ico sMax eMax := ⟨le_max_left _ _, max_lt hse hb_lt_e⟩
    have hx_ab := hcover kMax hx_mem
    linarith [le_max_right sMax b, hx_ab.2]
  exact Set.Ico_subset_Ico ha hb

/-- Exact duration of the all-satellite combined snapshot: the per-satellite duration broadened by
the constellation propagation-and-bias spread `max - min` (`paper.md:184–190`). -/
theorem allSnapshot_duration {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 ΔτMax nChips chipRate : ℝ) (satProp : ι → ℝ) :
    allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate satProp -
      allSnapshotStart gst δRecs δtRxE1 satProp =
      (Finset.univ.sup' Finset.univ_nonempty satProp -
        Finset.univ.inf' Finset.univ_nonempty satProp) + ΔτMax + nChips / chipRate := by
  unfold allSnapshotEnd allSnapshotStart
  ring

/-- **Equation (13)** (`paper.md:202`): narrowed post-disclosure acquisition start time
`t_{acq-start,j}^k = t_{start,j}^k + Δτ_j^k`. -/
def acqStart (tStart Δτ : ℝ) : ℝ :=
  tStart + Δτ

/-- **Equation (14)** (`paper.md:203`): narrowed post-disclosure acquisition end time
`t_{acq-end,j}^k = t_{acq-start,j}^k + Nchips / R_c`. -/
noncomputable def acqEnd (tStart Δτ nChips chipRate : ℝ) : ℝ :=
  acqStart tStart Δτ + nChips / chipRate

/-- Exact duration of the narrowed post-disclosure acquisition window (Eqs. (13)–(14)). -/
theorem acqWindow_duration (tStart Δτ nChips chipRate : ℝ) :
    acqEnd tStart Δτ nChips chipRate - acqStart tStart Δτ = nChips / chipRate := by
  unfold acqEnd
  ring

/-- Whenever `0 ≤ Δτ ≤ Δτ_MAX`, the narrowed acquisition window `[t_{acq-start}, t_{acq-end})`
lies inside the per-satellite a priori snapshot `[t_{start}, t_{end})` (`paper.md:199–205`). -/
theorem acqWindow_subset_satSnapshot (gst δRecs τProp δtSatE1 δtRxE1 δE1E6 Δτ ΔτMax nChips
    chipRate : ℝ) (h0 : 0 ≤ Δτ) (hle : Δτ ≤ ΔτMax) :
    Set.Ico
        (acqStart (snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6) Δτ)
        (acqEnd (snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6) Δτ nChips chipRate) ⊆
      Set.Ico
        (snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6)
        (snapshotEnd gst δRecs τProp δtSatE1 δtRxE1 δE1E6 ΔτMax nChips chipRate) := by
  apply Set.Ico_subset_Ico
  · unfold acqStart
    linarith
  · unfold acqEnd acqStart snapshotEnd
    linarith

/-- Whenever `0 ≤ Δτ ≤ Δτ_MAX`, every satellite's narrowed acquisition window lies inside the
all-satellite combined snapshot `[t_{start}^{all}, t_{end}^{all})`. -/
theorem acqWindow_subset_allSnapshot {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 Δτ ΔτMax nChips chipRate : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) (k : ι)
    (h0 : 0 ≤ Δτ) (hle : Δτ ≤ ΔτMax) :
    Set.Ico
        (acqStart (snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k)) Δτ)
        (acqEnd (snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k)) Δτ nChips
          chipRate) ⊆
      Set.Ico
        (allSnapshotStart gst δRecs δtRxE1
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)))
        (allSnapshotEnd gst δRecs δtRxE1 ΔτMax nChips chipRate
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i))) :=
  (acqWindow_subset_satSnapshot gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k)
      Δτ ΔτMax nChips chipRate h0 hle).trans
    (satSnapshot_subset_allSnapshot gst δRecs δtRxE1 ΔτMax nChips chipRate τProp δtSatE1 δE1E6 k)

/-- **Crypto-to-snapshot integration** (Eqs. (6), (10)–(14)): for ANY randomization byte `b : Byte`
and ANY integer maximum period count `maxDelay : ℕ`, the narrowed acquisition window using the
cryptographic delay `randomDelaySeconds b maxDelay` lies inside the combined all-satellite snapshot
with maximum random delay `(8 * maxDelay) / 1000` seconds. -/
theorem cryptoAcqWindow_subset_allSnapshot {ι : Type*} [Fintype ι] [Nonempty ι]
    (gst δRecs δtRxE1 nChips chipRate : ℝ) (τProp δtSatE1 δE1E6 : ι → ℝ) (k : ι)
    (b : Byte) (maxDelay : ℕ) :
    Set.Ico
        (acqStart (snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k))
          (randomDelaySeconds b maxDelay))
        (acqEnd (snapshotStart gst δRecs (τProp k) (δtSatE1 k) δtRxE1 (δE1E6 k))
          (randomDelaySeconds b maxDelay) nChips chipRate) ⊆
      Set.Ico
        (allSnapshotStart gst δRecs δtRxE1
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i)))
        (allSnapshotEnd gst δRecs δtRxE1 (((8 * maxDelay : ℕ) : ℝ) / 1000) nChips chipRate
          (fun i => satPropTerm (τProp i) (δtSatE1 i) (δE1E6 i))) :=
  acqWindow_subset_allSnapshot gst δRecs δtRxE1 (randomDelaySeconds b maxDelay)
    (((8 * maxDelay : ℕ) : ℝ) / 1000) nChips chipRate τProp δtSatE1 δE1E6 k
    (randomDelaySeconds_nonneg b maxDelay) (randomDelaySeconds_le b maxDelay)

/-- When time randomization is disabled (`Δτ_MAX = 0` and `Δτ = 0`), the narrowed acquisition window
coincides identically with the a priori per-satellite snapshot (`paper.md:76, 103`). -/
theorem acqWindow_eq_satSnapshot_of_zero_rand (gst δRecs τProp δtSatE1 δtRxE1 δE1E6 nChips
    chipRate : ℝ) :
    acqStart (snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6) 0 =
      snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6 ∧
    acqEnd (snapshotStart gst δRecs τProp δtSatE1 δtRxE1 δE1E6) 0 nChips chipRate =
      snapshotEnd gst δRecs τProp δtSatE1 δtRxE1 δE1E6 0 nChips chipRate := by
  constructor <;> simp [acqStart, acqEnd, snapshotEnd]

/-! ### Equations (15)–(19): E1–E6 bias, BGD, and first-order ionospheric dispersion -/

/-- **Equation (15)** (`paper.md:209`): estimated time bias between E1 and E6 pseudoranges,
`δ_{E1,E6}^k = BGD̂_{sat,E1,E6}^k + δI_{E1,E6} + HWB̂_{rx,E1,E6}`. -/
def timeBiasE1E6 (bgdHat δI hwbHat : ℝ) : ℝ :=
  bgdHat + δI + hwbHat

/-- **Equation (16)** (`paper.md:217`): E6 satellite clock offset from E1 satellite clock offset
and broadcast group delay, `δt_{sat,E6}^k = δt_{sat,E1}^k - BGD̂_{sat,E1,E6}^k`. -/
def satClockOffsetE6 (δtSatE1 bgdHat : ℝ) : ℝ :=
  δtSatE1 - bgdHat

/-- **Equation (17)** (`paper.md:228`): E1 pseudorange equation in the time domain after applying
atmospheric correction models. -/
noncomputable def pseudorangeE1Corrected (range c δtRxE1 δtSatE1 εIE1 εT εMPE1 εnE1 : ℝ) : ℝ :=
  range / c + δtRxE1 - δtSatE1 + εIE1 + εT + εMPE1 + εnE1

/-- **Equation (18)** (`paper.md:234`): first-order ionospheric delay `40.3 * TEC / f²`. -/
noncomputable def ionoDelay (tec f : ℝ) : ℝ :=
  40.3 * tec / f ^ 2

/-- Dimensionless first-order ionospheric dispersion factor `f_1^2 / f_6^2 - 1` (`paper.md:246`). -/
@[expose] noncomputable def ionoDispersionFactor (f₁ f₆ : ℝ) : ℝ :=
  f₁ ^ 2 / f₆ ^ 2 - 1

/-- **Equation (19)** (`paper.md:246`): estimated differential ionospheric delay between E1 and E6,
`δI_{E1,E6} = Î_{E1} * (f_1^2 / f_6^2 - 1)`. -/
noncomputable def ionoDiffDelay (iE1Hat f₁ f₆ : ℝ) : ℝ :=
  iE1Hat * ionoDispersionFactor f₁ f₆

/-- First-order ionospheric frequency scaling identity (`paper.md:245`):
`I_{E6} = I_{E1} * (f_1^2 / f_6^2)`. -/
theorem ionoDelay_ratio (tec f₁ f₆ : ℝ) (hf₁ : f₁ ≠ 0) (hf₆ : f₆ ≠ 0) :
    ionoDelay tec f₆ = ionoDelay tec f₁ * (f₁ ^ 2 / f₆ ^ 2) := by
  unfold ionoDelay
  field_simp [hf₁, hf₆]

/-- **Equation (19)** (`paper.md:245–246`): `Î_{E1} * (f_1^2 / f_6^2) = Î_{E1} + δI_{E1,E6}`. -/
theorem ionoHatE6_eq_add_diff (iE1Hat f₁ f₆ : ℝ) :
    iE1Hat * (f₁ ^ 2 / f₆ ^ 2) = iE1Hat + ionoDiffDelay iE1Hat f₁ f₆ := by
  unfold ionoDiffDelay ionoDispersionFactor
  ring

/-- Ionospheric residual transfer: subtracting the E1 ionospheric delay and modeled differential
delay `δI_{E1,E6}` from the total E6 ionospheric delay leaves `ε_{I,E1} * (f_1^2 / f_6^2 - 1)`. -/
theorem ionoResidual_diff (iE1Hat εIE1 f₁ f₆ : ℝ) :
    (iE1Hat + εIE1) * (f₁ ^ 2 / f₆ ^ 2) - (iE1Hat + εIE1) - ionoDiffDelay iE1Hat f₁ f₆ =
      εIE1 * ionoDispersionFactor f₁ f₆ := by
  unfold ionoDiffDelay ionoDispersionFactor
  ring

/-- Exact rational bounds on the Galileo E1/E6 dispersion factor (`f_1 = 1575.42` MHz,
`f_6 = 1278.75` MHz): `0.517 < f_1^2 / f_6^2 - 1 < 0.518`. -/
theorem ionoDispersionFactor_galileo_bounds :
    (517 : ℝ) / 1000 < ionoDispersionFactor galileoF1MHz galileoF6MHz ∧
    ionoDispersionFactor galileoF1MHz galileoF6MHz < (518 : ℝ) / 1000 := by
  unfold ionoDispersionFactor galileoF1MHz galileoF6MHz
  constructor <;> norm_num

/-- Because `0 < f_1^2 / f_6^2 - 1 < 1` for Galileo E1/E6, the squared dispersion factor
`(f_1^2 / f_6^2 - 1)^2` is strictly smaller than the unsquared factor `f_1^2 / f_6^2 - 1`. -/
theorem ionoDispersionFactor_galileo_sq_lt :
    ionoDispersionFactor galileoF1MHz galileoF6MHz ^ 2 <
      ionoDispersionFactor galileoF1MHz galileoF6MHz := by
  have ⟨hlo, hhi⟩ := ionoDispersionFactor_galileo_bounds
  nlinarith

/-- Swapping E1 and E6 (`f_6 < f_1`) makes the unsquared dispersion factor strictly negative. -/
theorem ionoDispersionFactor_galileo_swap_neg :
    ionoDispersionFactor galileoF6MHz galileoF1MHz < 0 := by
  unfold ionoDispersionFactor galileoF6MHz galileoF1MHz
  norm_num

/-- For Galileo E1/E6, any positive E1 ionospheric estimate yields a strictly positive E6
differential increase (`paper.md:241`). -/
theorem ionoDiffDelay_pos_galileo {iE1Hat : ℝ} (hpos : 0 < iE1Hat) :
    0 < ionoDiffDelay iE1Hat galileoF1MHz galileoF6MHz := by
  have ⟨hlo, _⟩ := ionoDispersionFactor_galileo_bounds
  unfold ionoDiffDelay
  nlinarith

/-! ### Equation (20) & Line 255: E1 vs. E6 frequency offset, sign counterexample, and repair -/

/-- **Equation (20)** (`paper.md:252`): estimated E6 carrier frequency deviation from E1,
`Δf̂_{j,E6}^k = Δf_{j,E1}^k * (f_6 / f_1)`. -/
noncomputable def freqOffsetE6 (ΔfE1 f₁ f₆ : ℝ) : ℝ :=
  ΔfE1 * (f₆ / f₁)

/-- **Equation (20)** (`paper.md:252`): the wavelength-ratio formula `Δf_{E1} * (λ_1 / λ_6)` with
`λ_i = c / f_i` equals `Δf_{E1} * (f_6 / f_1)`. -/
theorem freqOffsetE6_eq_wavelength_ratio (ΔfE1 c f₁ f₆ : ℝ) (hc : c ≠ 0) :
    ΔfE1 * ((c / f₁) / (c / f₆)) = freqOffsetE6 ΔfE1 f₁ f₆ := by
  unfold freqOffsetE6
  rw [div_div_div_cancel_left₀ f₁ f₆ hc]

/-- Repaired additive E1–E6 frequency offset difference `Δf_{E1,E6}^k = Δf_{E1}^k * (f_6 / f_1 - 1)`
(`= Δf_{E1}^k * (λ_1 / λ_6 - 1)`), correcting the sign in `paper.md:255`. -/
noncomputable def freqOffsetDiffRepaired (ΔfE1 f₁ f₆ : ℝ) : ℝ :=
  ΔfE1 * (f₆ / f₁ - 1)

/-- Sharp repair of `paper.md:255`: `Δf̂_{j,E6}^k = Δf_{j,E1}^k + Δf_{E1,E6}^k` holds identically
with `Δf_{E1,E6}^k = Δf_{E1}^k * (λ_1 / λ_6 - 1) = Δf_{E1}^k * (f_6 / f_1 - 1)`. -/
theorem freqOffsetE6_eq_add_repaired (ΔfE1 c f₁ f₆ : ℝ) (hc : c ≠ 0) :
    freqOffsetE6 ΔfE1 f₁ f₆ = ΔfE1 + freqOffsetDiffRepaired ΔfE1 f₁ f₆ ∧
    freqOffsetDiffRepaired ΔfE1 f₁ f₆ = ΔfE1 * ((c / f₁) / (c / f₆) - 1) := by
  constructor
  · unfold freqOffsetE6 freqOffsetDiffRepaired
    ring
  · unfold freqOffsetDiffRepaired
    rw [div_div_div_cancel_left₀ f₁ f₆ hc]

/-- **Formalization Note counterexample (`paper.md:255`)**: the literal additive formula
`Δf_{E1} + Δf_{E1} * (1 - λ_1 / λ_6)` in `paper.md:255` disagrees with Equation (20)
`Δf_{E1} * (λ_1 / λ_6)` whenever `Δf_{E1} ≠ 0`, `c ≠ 0`, `f_1 ≠ 0`, and `f_1 ≠ f_6`. -/
theorem freqOffset_line255_ne_eq20 (ΔfE1 c f₁ f₆ : ℝ)
    (hΔf : ΔfE1 ≠ 0) (hc : c ≠ 0) (hf₁ : f₁ ≠ 0) (hne : f₁ ≠ f₆) :
    ΔfE1 + ΔfE1 * (1 - (c / f₁) / (c / f₆)) ≠ ΔfE1 * ((c / f₁) / (c / f₆)) := by
  rw [div_div_div_cancel_left₀ f₁ f₆ hc]
  intro heq
  have hzero : 2 * ΔfE1 * (1 - f₆ / f₁) = 0 := by linarith
  have h1 : 1 - f₆ / f₁ = 0 := by
    rcases mul_eq_zero.mp hzero with h2 | h1
    · rcases mul_eq_zero.mp h2 with h20 | hΔ
      · norm_num at h20
      · exact absurd hΔ hΔf
    · exact h1
  have hfeq : f₆ = f₁ := by
    have : f₆ / f₁ = 1 := by linarith
    exact (div_eq_one_iff_eq hf₁).mp this
  exact hne hfeq.symm

/-- Concrete Galileo E1/E6 counterexample to `paper.md:255` at `c = 299792458` m/s and
`Δf_{E1} = 1000` Hz. -/
theorem counterexample_line255_freqOffset_sign :
    let c : ℝ := 299792458
    let ΔfE1 : ℝ := 1000
    let lam₁ := c / galileoF1MHz
    let lam₆ := c / galileoF6MHz
    ΔfE1 + ΔfE1 * (1 - lam₁ / lam₆) ≠ ΔfE1 * (lam₁ / lam₆) := by
  exact freqOffset_line255_ne_eq20 1000 299792458 galileoF1MHz galileoF6MHz
    (by norm_num) (by norm_num) galileoF1MHz_pos.ne'
    galileoF6MHz_lt_galileoF1MHz.ne'

/-! ### Equation (21) & Annex A: Pseudorange residual cancellation and Line 360 counterexample -/

/-- **Equation (21)** (`paper.md:260`): E6C pseudorange estimated from E1,
`τ̂_{j,E6}^k = τ_{j,E1}^k + δ_{E1,E6}^k`. -/
def estimatedPseudorangeE6 (τE1 δE1E6 : ℝ) : ℝ :=
  τE1 + δE1E6

/-- Raw (uncorrected) E1 pseudorange before atmospheric subtraction, retaining `-δt_{sat,E1}^k` as
in Equation (17) (`paper.md:228`). -/
noncomputable def rawPseudorangeE1 (range c δtRxE1 δtSatE1 iE1Hat εIE1 tHat εT εMPE1 εnE1 : ℝ) :
    ℝ :=
  range / c + δtRxE1 - δtSatE1 + iE1Hat + εIE1 + tHat + εT + εMPE1 + εnE1

/-- Literal Annex A line 360 (`paper.md:360`) expression for `τ_{E1}^k`, which omits the satellite
clock offset `-δt_{sat,E1}^k`. -/
noncomputable def rawPseudorangeE1Line360 (range c δtRxE1 iE1Hat εIE1 tHat εT εMPE1 εnE1 : ℝ) : ℝ :=
  range / c + δtRxE1 + iE1Hat + εIE1 + tHat + εT + εMPE1 + εnE1

/-- Raw (uncorrected) E6 pseudorange from Annex A line 358 (`paper.md:358`), incorporating
`-δt_{sat,E6}^k = -δt_{sat,E1}^k + BGD_{sat,E1,E6}^k` (Eq. (16)) and dispersive ionospheric delay
`(Î_{E1} + ε_{I,E1}) * (f_1^2 / f_6^2)` (Eqs. (18)–(19)). -/
noncomputable def rawPseudorangeE6 (range c δtRxE1 hwb δtSatE1 bgd iE1Hat εIE1 f₁ f₆ tHat εT
    εMPE6 εnE6 : ℝ) : ℝ :=
  range / c + δtRxE1 + hwb - δtSatE1 + bgd + (iE1Hat + εIE1) * (f₁ ^ 2 / f₆ ^ 2) +
    tHat + εT + εMPE6 + εnE6

/-- **Annex A residual cancellation theorem** (`paper.md:357–363`): substituting Equations (15),
(16), (18), (19), and (21) cancels the geometric range `r^k / c`, receiver clock bias `δt_{rx,E1}`,
satellite clock offset `δt_{sat,E1}^k`, modeled ionospheric delay `Î_{E1}`, and total tropospheric
delay `T̂ + ε_T`, yielding the exact seven-term error residual of Annex A line 363. -/
theorem pseudorangeResidual_eq_annexA
    (range c δtRxE1 hwb hwbHat δtSatE1 bgd bgdHat iE1Hat εIE1 f₁ f₆ tHat εT
      εMPE6 εMPE1 εnE6 εnE1 : ℝ) :
    rawPseudorangeE6 range c δtRxE1 hwb δtSatE1 bgd iE1Hat εIE1 f₁ f₆ tHat εT εMPE6 εnE6 -
      estimatedPseudorangeE6
        (rawPseudorangeE1 range c δtRxE1 δtSatE1 iE1Hat εIE1 tHat εT εMPE1 εnE1)
        (timeBiasE1E6 bgdHat (ionoDiffDelay iE1Hat f₁ f₆) hwbHat) =
      (hwb - hwbHat) + (bgd - bgdHat) + εIE1 * ionoDispersionFactor f₁ f₆ +
        εMPE6 - εMPE1 + εnE6 - εnE1 := by
  unfold rawPseudorangeE6 estimatedPseudorangeE6 rawPseudorangeE1 timeBiasE1E6 ionoDiffDelay
    ionoDispersionFactor
  ring

/-- **Formalization Note counterexample (`paper.md:360`)**: using the literal Annex A line 360
expression (omitting `-δt_{sat,E1}^k`) leaves an uncancelled `-δt_{sat,E1}^k` term, so the
difference fails to match Annex A line 363 whenever `δt_{sat,E1}^k ≠ 0`. -/
theorem annexA_line360_residual_diff
    (range c δtRxE1 hwb hwbHat δtSatE1 bgd bgdHat iE1Hat εIE1 f₁ f₆ tHat εT
      εMPE6 εMPE1 εnE6 εnE1 : ℝ) :
    rawPseudorangeE6 range c δtRxE1 hwb δtSatE1 bgd iE1Hat εIE1 f₁ f₆ tHat εT εMPE6 εnE6 -
      estimatedPseudorangeE6
        (rawPseudorangeE1Line360 range c δtRxE1 iE1Hat εIE1 tHat εT εMPE1 εnE1)
        (timeBiasE1E6 bgdHat (ionoDiffDelay iE1Hat f₁ f₆) hwbHat) =
      ((hwb - hwbHat) + (bgd - bgdHat) + εIE1 * ionoDispersionFactor f₁ f₆ +
        εMPE6 - εMPE1 + εnE6 - εnE1) - δtSatE1 := by
  unfold rawPseudorangeE6 estimatedPseudorangeE6 rawPseudorangeE1Line360 timeBiasE1E6
    ionoDiffDelay ionoDispersionFactor
  ring

/-- Concrete counterexample showing Annex A line 360 disagrees with line 363 for a nonzero
satellite clock offset `δt_{sat,E1}^k = 1e-4` s. -/
theorem counterexample_annexA_line360_missing_satClock :
    rawPseudorangeE6 23222000 299792458 1e-6 2e-9 1e-4 3e-9 2e-8 1e-9
        galileoF1MHz galileoF6MHz 8e-9 5e-10 1e-9 2e-10 -
      estimatedPseudorangeE6
        (rawPseudorangeE1Line360 23222000 299792458 1e-6 2e-8 1e-9 8e-9 5e-10 1e-9 2e-10)
        (timeBiasE1E6 2.5e-9 (ionoDiffDelay 2e-8 galileoF1MHz galileoF6MHz) 1.5e-9) ≠
      (2e-9 - 1.5e-9) + (3e-9 - 2.5e-9) + 1e-9 * ionoDispersionFactor galileoF1MHz galileoF6MHz +
        1e-9 - 1e-9 + 2e-10 - 2e-10 := by
  rw [annexA_line360_residual_diff]
  norm_num

attribute [nolint defsWithUnderscore]
  acqEnd acqStart allSnapshotEnd allSnapshotStart
  estimatedPseudorangeE6 freqOffsetDiffRepaired freqOffsetE6
  galileoE6ChipRate galileoF1MHz galileoF6MHz
  ionoDelay ionoDiffDelay ionoDispersionFactor
  pseudorangeE1Corrected rawPseudorangeE1 rawPseudorangeE1Line360 rawPseudorangeE6
  satClockOffsetE6 satPropTerm snapshotEnd snapshotStart timeBiasE1E6

end Papers.arxiv_2204_14026
