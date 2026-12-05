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

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Probability.Distributions.WickComplex
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Card

/-!
# Cell-Free Massive MIMO System Model with User Mobility and Channel Aging

This module formalizes the system model, pilot contamination and disjoint pilot-pair assignment,
Jakes' channel-aging autocorrelation and monotonicity, and the canonical complex Gaussian
probability space for downlink cell-free massive MIMO networks with mobile users.

## Main declarations

* **Pilot books and disjoint pilot pairs**: `pilotInner`, `pilotInner_def`,
  `IsOrthogonalPilotBook`, `IsOrthogonalPilotBook_def`, `HasDisjointPilotPairs`,
  `HasDisjointPilotPairs_def`, `exists_disjoint_pilot_pairs_of_le_mul`.
* **Uplink MMSE estimation constants and network parameters**: `ulMmseCoeff`, `ulMmseCoeff_def`,
  `ulEstVar`, `ulEstVar_def`, `ulEstVar_nonneg`, `ulEstVar_le`, `CellFreeNetwork`,
  `CellFreeNetwork.frameLenDT`, `CellFreeNetwork.frameLenCSI`, `CellFreeNetwork.symbolDuration`,
  `CellFreeNetwork.mmseCoeffUp`, `CellFreeNetwork.estVarUp`,
  `CellFreeNetwork.uniformPowerControl_mem_powerConstraint`, `nonempty_cellFreeNetwork_witness`.
* **Jakes' channel aging and monotonicity**: `CellFreeNetwork.jakesPhase`,
  `CellFreeNetwork.jakesCorr`, `CellFreeNetwork.jakesInnov`, `CellFreeNetwork.abs_jakesCorr_le_one`,
  `CellFreeNetwork.jakesCorr_sq_le_one`, `CellFreeNetwork.jakesCorr_sq_add_jakesInnov_sq`,
  `CellFreeNetwork.jakesCorr_zero`, `CellFreeNetwork.jakesInnov_zero`,
  `CellFreeNetwork.jakesCorr_of_velocity_zero`, `besselJ_zero_strictAntiOn_firstZero`,
  `CellFreeNetwork.jakesCorr_sq_antitoneOn_firstZero`,
  `CellFreeNetwork.jakesCorr_sq_strictAntiOn_firstZero`,
  `CellFreeNetwork.jakesCorr_sq_antitone_in_velocity`.
* **Canonical probability space and baseband signals**: `CellFreeNoiseIdx`,
  `CellFreeSampleSpace`, `cellFreeMeasure`, `stdMode`, `CellFreeNetwork.smallScaleChannel`,
  `CellFreeNetwork.channelVecZero`, `CellFreeNetwork.innovVec`, `CellFreeNetwork.channelVec`,
  `CellFreeNetwork.ulNoiseMatrix`, `CellFreeNetwork.ulReceivePilot`,
  `CellFreeNetwork.ulPilotProcessed`, `CellFreeNetwork.channelEstUp`,
  `CellFreeNetwork.channelErrUp`, `CellFreeNetwork.dlPilotMatrix`, `CellFreeNetwork.dlNoiseVec`,
  `CellFreeNetwork.dlReceivePilot`, `CellFreeNetwork.dlPilotProcessed`,
  `CellFreeNetwork.effChannel`, `CellFreeNetwork.dlGainEstVar`, `CellFreeNetwork.effChannelEst`,
  `CellFreeNetwork.effChannelErr`, `CellFreeNetwork.dataSym`, `CellFreeNetwork.dlDataNoise`,
  `CellFreeNetwork.dlDataTxVec`, `CellFreeNetwork.dlDataRx`, `CellFreeNetwork.effChannelAt`,
  `CellFreeNetwork.agingInnovEff`, `CellFreeNetwork.ulReceivePilot_mulVec_pilotUp`,
  `CellFreeNetwork.dlPilotReceive_mulVec_pilotDp`, `CellFreeNetwork.effChannelAt_zero`,
  `CellFreeNetwork.effChannelAt_eq_decomp`, `CellFreeNetwork.effChannelAt_self_eq_decomp`,
  `CellFreeNetwork.dlDataRx_eq_effChannelAt`.

## Source correspondence

* `arXiv:2209.02777v1` (`main.tex`, Section II):
  - Eq. (1): `CellFreeNetwork.jakesPhase`, `CellFreeNetwork.jakesCorr`,
    `CellFreeNetwork.jakesInnov`, `CellFreeNetwork.channelVec`.
  - Eqs. (2)–(4): `CellFreeNetwork.ulReceivePilot`, `CellFreeNetwork.ulPilotProcessed`,
    `CellFreeNetwork.ulReceivePilot_mulVec_pilotUp`, `ulMmseCoeff`, `ulEstVar`,
    `CellFreeNetwork.channelEstUp`, `CellFreeNetwork.channelErrUp`.
  - Section II-B:
    `IsOrthogonalPilotBook`, `HasDisjointPilotPairs`, `exists_disjoint_pilot_pairs_of_le_mul`,
    `CellFreeNetwork.dlPilotMatrix`, `CellFreeNetwork.dlReceivePilot`,
    `CellFreeNetwork.dlPilotProcessed`, `CellFreeNetwork.dlPilotReceive_mulVec_pilotDp`,
    `CellFreeNetwork.effChannel`, `CellFreeNetwork.dlGainEstVar`, `CellFreeNetwork.effChannelEst`,
    `CellFreeNetwork.effChannelErr`.
  - Section II-C: `CellFreeNetwork.dlDataTxVec`,
    `CellFreeNetwork.dlDataRx`, `CellFreeNetwork.effChannelAt`, `CellFreeNetwork.agingInnovEff`,
    `CellFreeNetwork.effChannelAt_zero`, `CellFreeNetwork.effChannelAt_eq_decomp`,
    `CellFreeNetwork.effChannelAt_self_eq_decomp`, `CellFreeNetwork.dlDataRx_eq_effChannelAt`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Matrix
open scoped BigOperators Nat Real

namespace Papers.arxiv_2209_02777

/-! ### 1. Orthogonal Pilot Books and Disjoint Pilot-Pair Assignment -/

/-- Hermitian inner product `uᴴ v = ∑ t, conj (u t) * v t` of two complex pilot sequences. -/
def pilotInner {τ : ℕ} (u v : Fin τ → ℂ) : ℂ :=
  ∑ t : Fin τ, starRingEnd ℂ (u t) * v t

theorem pilotInner_def {τ : ℕ} (u v : Fin τ → ℂ) :
    pilotInner u v = ∑ t : Fin τ, starRingEnd ℂ (u t) * v t :=
  rfl

/-- Conjugate symmetry of `pilotInner`: `pilotInner v u = starRingEnd ℂ (pilotInner u v)`. -/
theorem pilotInner_conj_symm {τ : ℕ} (u v : Fin τ → ℂ) :
    pilotInner v u = starRingEnd ℂ (pilotInner u v) := by
  rw [pilotInner_def, pilotInner_def, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_mul, starRingEnd_self_apply, mul_comm]

/-- Squared modulus symmetry `Complex.normSq (pilotInner v u) = Complex.normSq (pilotInner u v)`. -/
theorem normSq_pilotInner_comm {τ : ℕ} (u v : Fin τ → ℂ) :
    Complex.normSq (pilotInner v u) = Complex.normSq (pilotInner u v) := by
  rw [pilotInner_conj_symm, Complex.normSq_conj]

private lemma pilotInner_stdBasis {τ : ℕ} (i j : Fin τ) :
    pilotInner (fun t : Fin τ ↦ if t = i then (1 : ℂ) else 0)
      (fun t : Fin τ ↦ if t = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
  rw [pilotInner_def]
  have hterm : ∀ t : Fin τ,
      starRingEnd ℂ (if t = i then (1 : ℂ) else 0) * (if t = j then (1 : ℂ) else 0) =
        if t = i then (if i = j then 1 else 0) else 0 := fun t ↦ by
    split_ifs <;> simp_all
  simp_rw [hterm, Finset.sum_ite_eq']
  simp

/-- An orthogonal pilot book `phi : Fin K → Fin τ → ℂ` (allowing pilot reuse) has unit-norm
sequences `phi kᴴ phi k = 1` such that any two sequences are either identical or orthogonal. -/
def IsOrthogonalPilotBook {K τ : ℕ} (phi : Fin K → Fin τ → ℂ) : Prop :=
  (∀ k, pilotInner (phi k) (phi k) = 1) ∧ ∀ k k', phi k' = phi k ∨ pilotInner (phi k') (phi k) = 0

theorem IsOrthogonalPilotBook_def {K τ : ℕ} (phi : Fin K → Fin τ → ℂ) :
    IsOrthogonalPilotBook phi ↔
      (∀ k, pilotInner (phi k) (phi k) = 1) ∧
        ∀ k k', phi k' = phi k ∨ pilotInner (phi k') (phi k) = 0 :=
  Iff.rfl

/-- Uplink and downlink pilot assignments `(phi, psi)` have disjoint pilot pairs if distinct users
sharing an uplink pilot (`k ≠ k'` and `phi k' = phi k`) receive orthogonal downlink pilots. -/
def HasDisjointPilotPairs {K τUp τDp : ℕ}
    (phi : Fin K → Fin τUp → ℂ) (psi : Fin K → Fin τDp → ℂ) : Prop :=
  ∀ k k', k ≠ k' → phi k' = phi k → pilotInner (psi k') (psi k) = 0

theorem HasDisjointPilotPairs_def {K τUp τDp : ℕ}
    (phi : Fin K → Fin τUp → ℂ) (psi : Fin K → Fin τDp → ℂ) :
    HasDisjointPilotPairs phi psi ↔
      ∀ k k', k ≠ k' → phi k' = phi k → pilotInner (psi k') (psi k) = 0 :=
  Iff.rfl

/-- Combinatorial feasibility of disjoint uplink/downlink pilot-pair assignment: whenever
`K ≤ τUp * τDp`, there exist orthogonal pilot books `phi : Fin K → Fin τUp → ℂ` and
`psi : Fin K → Fin τDp → ℂ` satisfying `HasDisjointPilotPairs phi psi`. -/
theorem exists_disjoint_pilot_pairs_of_le_mul {K τUp τDp : ℕ} (hK : K ≤ τUp * τDp) :
    ∃ (phi : Fin K → Fin τUp → ℂ) (psi : Fin K → Fin τDp → ℂ),
      IsOrthogonalPilotBook phi ∧ IsOrthogonalPilotBook psi ∧ HasDisjointPilotPairs phi psi := by
  by_cases hτDp : τDp = 0
  · subst hτDp
    have hK0 : K = 0 := by simpa using hK
    subst hK0
    refine ⟨fun k _ ↦ 0, fun k _ ↦ 0, ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩,
      ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩, fun k ↦ Fin.elim0 k⟩
  · have hτDp_pos : 0 < τDp := Nat.pos_of_ne_zero hτDp
    let i : Fin K → Fin τUp := fun k ↦
      ⟨k.1 / τDp, Nat.div_lt_of_lt_mul (lt_of_lt_of_le k.2 (by rw [mul_comm]; exact hK))⟩
    let j : Fin K → Fin τDp := fun k ↦ ⟨k.1 % τDp, Nat.mod_lt k.1 hτDp_pos⟩
    let phi : Fin K → Fin τUp → ℂ := fun k t ↦ if t = i k then 1 else 0
    let psi : Fin K → Fin τDp → ℂ := fun k t ↦ if t = j k then 1 else 0
    refine ⟨phi, psi, ?_, ?_, ?_⟩
    · refine ⟨fun k ↦ by simpa [phi] using pilotInner_stdBasis (i k) (i k), fun k k' ↦ ?_⟩
      by_cases hik : i k' = i k
      · exact Or.inl (funext fun t ↦ by simp [phi, hik])
      · exact Or.inr (by simpa [phi, hik] using pilotInner_stdBasis (i k') (i k))
    · refine ⟨fun k ↦ by simpa [psi] using pilotInner_stdBasis (j k) (j k), fun k k' ↦ ?_⟩
      by_cases hjk : j k' = j k
      · exact Or.inl (funext fun t ↦ by simp [psi, hjk])
      · exact Or.inr (by simpa [psi, hjk] using pilotInner_stdBasis (j k') (j k))
    · intro k k' hne hphi
      have hik : i k' = i k := by
        have hval := congrArg (fun f : Fin τUp → ℂ ↦ f (i k')) hphi
        by_contra hne_i
        simp [phi, hne_i] at hval
      have hjk : j k' ≠ j k := by
        intro hjk_eq
        apply hne
        ext
        have hdiv : k'.1 / τDp = k.1 / τDp := Fin.mk.inj hik
        have hmod : k'.1 % τDp = k.1 % τDp := Fin.mk.inj hjk_eq
        rw [← Nat.div_add_mod k'.1 τDp, ← Nat.div_add_mod k.1 τDp, hdiv, hmod]
      simpa [psi, hjk] using pilotInner_stdBasis (j k') (j k)

/-! ### 2. Uplink MMSE Constants and `CellFreeNetwork` Structure -/

/-- Uplink MMSE channel estimation combining coefficient `c_{mk}` between AP `m` and user `k`. -/
def ulMmseCoeff (M L K τUp : ℕ) (snrUp : ℝ) (β : Fin M → Fin K → ℝ)
    (phi : Fin K → Fin τUp → ℂ) (m : Fin M) (k : Fin K) : ℝ :=
  let _ := L
  Real.sqrt (τUp * snrUp) * β m k /
    (τUp * snrUp * ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) + 1)

theorem ulMmseCoeff_def (M L K τUp : ℕ) (snrUp : ℝ) (β : Fin M → Fin K → ℝ)
    (phi : Fin K → Fin τUp → ℂ) (m : Fin M) (k : Fin K) :
    ulMmseCoeff M L K τUp snrUp β phi m k =
      Real.sqrt (τUp * snrUp) * β m k /
        (τUp * snrUp * ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) + 1) :=
  rfl

/-- Uplink MMSE channel estimate variance `γ_{mk} = √(τ_up E_up) c_{mk} β_{mk}` per AP antenna. -/
def ulEstVar (M L K τUp : ℕ) (snrUp : ℝ) (β : Fin M → Fin K → ℝ)
    (phi : Fin K → Fin τUp → ℂ) (m : Fin M) (k : Fin K) : ℝ :=
  Real.sqrt (τUp * snrUp) * ulMmseCoeff M L K τUp snrUp β phi m k * β m k

theorem ulEstVar_def (M L K τUp : ℕ) (snrUp : ℝ) (β : Fin M → Fin K → ℝ)
    (phi : Fin K → Fin τUp → ℂ) (m : Fin M) (k : Fin K) :
    ulEstVar M L K τUp snrUp β phi m k =
      Real.sqrt (τUp * snrUp) * ulMmseCoeff M L K τUp snrUp β phi m k * β m k :=
  rfl

/-- Nonnegativity of the uplink MMSE channel estimate variance `γ_{mk}`. -/
theorem ulEstVar_nonneg {M L K τUp : ℕ} {snrUp : ℝ} (hsnr : 0 ≤ snrUp)
    {β : Fin M → Fin K → ℝ} (hβ : ∀ m k, 0 ≤ β m k)
    (phi : Fin K → Fin τUp → ℂ) (m : Fin M) (k : Fin K) :
    0 ≤ ulEstVar M L K τUp snrUp β phi m k := by
  rw [ulEstVar_def, ulMmseCoeff_def]
  have hsum : 0 ≤ ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) :=
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hβ m k') (Complex.normSq_nonneg _)
  have hprod : 0 ≤ (τUp : ℝ) * snrUp *
      ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg τUp) hsnr) hsum
  have hden : 0 < τUp * snrUp *
      (∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k))) + 1 := by
    linarith
  have hnum : 0 ≤ Real.sqrt (τUp * snrUp) * β m k :=
    mul_nonneg (Real.sqrt_nonneg _) (hβ m k)
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hnum hden.le)) (hβ m k)

/-- Upper bound `γ_{mk} ≤ β_{mk}` for unit-norm uplink pilots `phi kᴴ phi k = 1`. -/
theorem ulEstVar_le {M L K τUp : ℕ} {snrUp : ℝ} (hsnr : 0 ≤ snrUp)
    {β : Fin M → Fin K → ℝ} (hβ : ∀ m k, 0 ≤ β m k)
    {phi : Fin K → Fin τUp → ℂ} {k : Fin K} (hphi : pilotInner (phi k) (phi k) = 1)
    (m : Fin M) :
    ulEstVar M L K τUp snrUp β phi m k ≤ β m k := by
  rw [ulEstVar_def, ulMmseCoeff_def]
  have hprod_nn : 0 ≤ (τUp : ℝ) * snrUp := mul_nonneg (Nat.cast_nonneg τUp) hsnr
  have hsum_ge : β m k ≤ ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) := by
    have hsingle := Finset.single_le_sum
      (f := fun k' : Fin K ↦ β m k' * Complex.normSq (pilotInner (phi k') (phi k)))
      (fun k' _ ↦ mul_nonneg (hβ m k') (Complex.normSq_nonneg _)) (Finset.mem_univ k)
    simpa [hphi] using hsingle
  set denom : ℝ :=
    τUp * snrUp * (∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k))) + 1
  have hdenom_ge : τUp * snrUp * β m k + 1 ≤ denom := by
    dsimp only [denom]
    linarith [mul_le_mul_of_nonneg_left hsum_ge hprod_nn]
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ τUp * snrUp * β m k := mul_nonneg hprod_nn (hβ m k)
    linarith
  have hratio_le : τUp * snrUp * β m k / denom ≤ 1 := by
    rw [div_le_one hdenom_pos]
    linarith
  have hrew : Real.sqrt (τUp * snrUp) * (Real.sqrt (τUp * snrUp) * β m k / denom) * β m k =
      (τUp * snrUp * β m k / denom) * β m k := by
    rw [mul_div_assoc', ← mul_assoc, ← sq, Real.sq_sqrt hprod_nn]
  rw [hrew]
  calc (τUp * snrUp * β m k / denom) * β m k
      ≤ 1 * β m k := mul_le_mul_of_nonneg_right hratio_le (hβ m k)
    _ = β m k := one_mul _

/-- Parameters and physical constraints of a TDD cell-free massive MIMO network with `M` APs of
`L` antennas serving `K` single-antenna mobile UEs over frames with `τUp` uplink pilot symbols,
`τDp` downlink pilot symbols, and `τDd` downlink data symbols. -/
@[ext]
structure CellFreeNetwork (M L K τUp τDp τDd : ℕ) where
  /-- System bandwidth `B` (Hz). -/
  bandwidth : ℝ
  /-- Carrier frequency `f_c` (Hz). -/
  carrierFreq : ℝ
  /-- Speed of light `c` (m/s). -/
  lightSpeed : ℝ
  /-- Maximum UE velocity `V_max` (m/s). -/
  maxVelocity : ℝ
  /-- UE velocities `v_k` (m/s). -/
  velocity : Fin K → ℝ
  /-- Normalized uplink pilot SNR `E_up`. -/
  snrUp : ℝ
  /-- Normalized downlink pilot SNR `E_dp`. -/
  snrDp : ℝ
  /-- Normalized downlink data SNR `E_d`. -/
  snrData : ℝ
  /-- Large-scale fading coefficients `β_{mk}`. -/
  largeScaleFading : Fin M → Fin K → ℝ
  /-- Downlink power control coefficients `η_{mk}`. -/
  powerControl : Fin M → Fin K → ℝ
  /-- Uplink pilot sequences `phi_k : Fin τUp → ℂ`. -/
  pilotUp : Fin K → Fin τUp → ℂ
  /-- Downlink pilot sequences `psi_k : Fin τDp → ℂ`. -/
  pilotDp : Fin K → Fin τDp → ℂ
  /-- Strict positivity of system bandwidth `B > 0`. -/
  bandwidth_pos : 0 < bandwidth
  /-- Strict positivity of carrier frequency `f_c > 0`. -/
  carrierFreq_pos : 0 < carrierFreq
  /-- Strict positivity of speed of light `c > 0`. -/
  lightSpeed_pos : 0 < lightSpeed
  /-- Nonnegativity of maximum velocity `V_max ≥ 0`. -/
  maxVelocity_nonneg : 0 ≤ maxVelocity
  /-- Nonnegativity of UE velocities `v_k ≥ 0`. -/
  velocity_nonneg : ∀ k, 0 ≤ velocity k
  /-- Velocity bound `v_k ≤ V_max`. -/
  velocity_le_max : ∀ k, velocity k ≤ maxVelocity
  /-- Strict positivity of normalized uplink pilot SNR `E_up > 0`. -/
  snrUp_pos : 0 < snrUp
  /-- Strict positivity of normalized downlink pilot SNR `E_dp > 0`. -/
  snrDp_pos : 0 < snrDp
  /-- Strict positivity of normalized downlink data SNR `E_d > 0`. -/
  snrData_pos : 0 < snrData
  /-- Strict positivity of large-scale fading coefficients `β_{mk} > 0`. -/
  largeScaleFading_pos : ∀ m k, 0 < largeScaleFading m k
  /-- Nonnegativity of power control coefficients `η_{mk} ≥ 0`. -/
  powerControl_nonneg : ∀ m k, 0 ≤ powerControl m k
  /-- Unit-norm normalization `phi_kᴴ phi_k = 1` of uplink pilots. -/
  pilotUp_norm_sq : ∀ k, pilotInner (pilotUp k) (pilotUp k) = 1
  /-- Unit-norm normalization `psi_kᴴ psi_k = 1` of downlink pilots. -/
  pilotDp_norm_sq : ∀ k, pilotInner (pilotDp k) (pilotDp k) = 1
  /-- Per-AP downlink power constraint `∑_k η_{mk} γ_{mk} ≤ 1 / L`. -/
  powerControl_le : ∀ m,
    ∑ k : Fin K, powerControl m k *
      ulEstVar M L K τUp snrUp largeScaleFading pilotUp m k ≤ 1 / (L : ℝ)

namespace CellFreeNetwork

/-- Total frame length `τ_frame = τ_up + τ_dp + τ_dd` under downlink training. -/
def frameLenDT {M L K τUp τDp τDd : ℕ} (_net : CellFreeNetwork M L K τUp τDp τDd) : ℕ :=
  τUp + τDp + τDd

theorem frameLenDT_def {M L K τUp τDp τDd : ℕ} (net : CellFreeNetwork M L K τUp τDp τDd) :
    net.frameLenDT = τUp + τDp + τDd := rfl

/-- Total frame length `τ_frame = τ_up + τ_dd` under statistical CSI decoding. -/
def frameLenCSI {M L K τUp τDp τDd : ℕ} (_net : CellFreeNetwork M L K τUp τDp τDd) : ℕ :=
  τUp + τDd

theorem frameLenCSI_def {M L K τUp τDp τDd : ℕ} (net : CellFreeNetwork M L K τUp τDp τDd) :
    net.frameLenCSI = τUp + τDd := rfl

/-- Symbol duration `T_s = 1 / B`. -/
def symbolDuration {M L K τUp τDp τDd : ℕ} (net : CellFreeNetwork M L K τUp τDp τDd) : ℝ :=
  1 / net.bandwidth

theorem symbolDuration_def {M L K τUp τDp τDd : ℕ} (net : CellFreeNetwork M L K τUp τDp τDd) :
    net.symbolDuration = 1 / net.bandwidth := rfl

/-- Strict positivity of symbol duration `T_s > 0`. -/
theorem symbolDuration_pos {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) : 0 < net.symbolDuration := by
  rw [symbolDuration_def]
  exact one_div_pos.mpr net.bandwidth_pos

/-- Uplink MMSE combining coefficient `c_{mk}` of the network `net`. -/
def mmseCoeffUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) : ℝ :=
  ulMmseCoeff M L K τUp net.snrUp net.largeScaleFading net.pilotUp m k

theorem mmseCoeffUp_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) :
    net.mmseCoeffUp m k =
      ulMmseCoeff M L K τUp net.snrUp net.largeScaleFading net.pilotUp m k := rfl

/-- Uplink MMSE channel estimate variance `γ_{mk}` per AP antenna of the network `net`. -/
def estVarUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) : ℝ :=
  ulEstVar M L K τUp net.snrUp net.largeScaleFading net.pilotUp m k

theorem estVarUp_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) :
    net.estVarUp m k =
      ulEstVar M L K τUp net.snrUp net.largeScaleFading net.pilotUp m k := rfl

/-- Nonnegativity `0 ≤ net.estVarUp m k`. -/
theorem estVarUp_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) :
    0 ≤ net.estVarUp m k := by
  rw [estVarUp_def]
  exact ulEstVar_nonneg net.snrUp_pos.le (fun m' k' ↦ (net.largeScaleFading_pos m' k').le)
    net.pilotUp m k

/-- Upper bound `net.estVarUp m k ≤ net.largeScaleFading m k`. -/
theorem estVarUp_le {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) :
    net.estVarUp m k ≤ net.largeScaleFading m k := by
  rw [estVarUp_def]
  exact ulEstVar_le net.snrUp_pos.le (fun m' k' ↦ (net.largeScaleFading_pos m' k').le)
    (net.pilotUp_norm_sq k) m

/-- Uniform full-power allocation `η_{mk} = (L * ∑_{k'} γ_{mk'})⁻¹` satisfies the per-AP power
constraint `∑_k η_{mk} γ_{mk} = 1 / L ≤ 1 / L` whenever `L > 0`, `K > 0`, `τUp > 0`, `snrUp > 0`,
and `β > 0`. -/
theorem uniformPowerControl_mem_powerConstraint {M L K τUp : ℕ}
    (hL : 0 < L) (hK : 0 < K) (hτUp : 0 < τUp) {snrUp : ℝ} (hsnr : 0 < snrUp)
    {β : Fin M → Fin K → ℝ} (hβ : ∀ m k, 0 < β m k)
    (phi : Fin K → Fin τUp → ℂ) :
    let η : Fin M → Fin K → ℝ := fun m _ ↦
      ((L : ℝ) * ∑ k' : Fin K, ulEstVar M L K τUp snrUp β phi m k')⁻¹
    (∀ m k, 0 ≤ η m k) ∧
      (∀ m, ∑ k : Fin K, η m k * ulEstVar M L K τUp snrUp β phi m k ≤ 1 / (L : ℝ)) := by
  intro η
  have hγ_pos : ∀ m k, 0 < ulEstVar M L K τUp snrUp β phi m k := fun m k ↦ by
    rw [ulEstVar_def, ulMmseCoeff_def]
    have hsum : 0 ≤ ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) :=
      Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hβ m k').le (Complex.normSq_nonneg _)
    have hprod : 0 ≤ (τUp : ℝ) * snrUp *
        ∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg τUp) hsnr.le) hsum
    have hden : 0 < τUp * snrUp *
        (∑ k' : Fin K, β m k' * Complex.normSq (pilotInner (phi k') (phi k))) + 1 := by
      linarith
    have hnum : 0 < Real.sqrt (τUp * snrUp) * β m k :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hτUp) hsnr)) (hβ m k)
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hτUp) hsnr))
      (div_pos hnum hden)) (hβ m k)
  have hsum_pos : ∀ m, 0 < ∑ k' : Fin K, ulEstVar M L K τUp snrUp β phi m k' := fun m ↦
    Finset.sum_pos (fun k' _ ↦ hγ_pos m k')
      ⟨(⟨0, hK⟩ : Fin K), Finset.mem_univ (⟨0, hK⟩ : Fin K)⟩
  refine ⟨fun m k ↦ ?_, fun m ↦ ?_⟩
  · exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg L) (hsum_pos m).le)
  · rw [← Finset.mul_sum]
    have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hL).ne'
    have hs_ne : (∑ k' : Fin K, ulEstVar M L K τUp snrUp β phi m k') ≠ 0 :=
      (hsum_pos m).ne'
    field_simp [hL_ne, hs_ne]
    exact le_rfl

end CellFreeNetwork

/-- Non-vacuity witness: existence of a non-degenerate `CellFreeNetwork` with pilot reuse (`K = 3`,
`τUp = 2`, `τDp = 2`), disjoint pilot pairs, positive velocities, and full-power allocation. -/
theorem nonempty_cellFreeNetwork_witness :
    Nonempty (CellFreeNetwork 2 4 3 2 2 10) := by
  obtain ⟨phi, psi, hphi, hpsi, _⟩ :=
    exists_disjoint_pilot_pairs_of_le_mul (K := 3) (τUp := 2) (τDp := 2) (by decide)
  obtain ⟨hη_nn, hη_le⟩ := CellFreeNetwork.uniformPowerControl_mem_powerConstraint
    (M := 2) (L := 4) (K := 3) (τUp := 2) (by decide) (by decide) (by decide)
    (snrUp := 1) zero_lt_one (β := fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) phi
  let v : Fin 3 → ℝ := ![5, 15, 30]
  refine ⟨{
    bandwidth := 1000000
    carrierFreq := 2000000000
    lightSpeed := 300000000
    maxVelocity := 30
    velocity := v
    snrUp := 1
    snrDp := 2
    snrData := 2
    largeScaleFading := fun _ _ ↦ 1
    powerControl := fun m _ ↦
      ((4 : ℝ) * ∑ k' : Fin 3, ulEstVar 2 4 3 2 1 (fun _ _ ↦ 1) phi m k')⁻¹
    pilotUp := phi
    pilotDp := psi
    bandwidth_pos := by norm_num
    carrierFreq_pos := by norm_num
    lightSpeed_pos := by norm_num
    maxVelocity_nonneg := by norm_num
    velocity_nonneg := fun k ↦ by fin_cases k <;> norm_num [v]
    velocity_le_max := fun k ↦ by fin_cases k <;> norm_num [v]
    snrUp_pos := by norm_num
    snrDp_pos := by norm_num
    snrData_pos := by norm_num
    largeScaleFading_pos := fun _ _ ↦ by norm_num
    powerControl_nonneg := hη_nn
    pilotUp_norm_sq := hphi.1
    pilotDp_norm_sq := hpsi.1
    powerControl_le := hη_le
  }⟩

/-! ### 3. Jakes' Channel Aging Autocorrelation and Monotonicity -/

private lemma besselJ_one_pos_of_lt_firstZero_zero {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < Real.besselJNatZero 0 1) : 0 < Real.besselJ 1 r := by
  have h1 : Real.besselJ 1 r = (r / 2) ^ (1 : ℝ) * Real.besselJOrderReduced 1 (r ^ 2) :=
    Real.besselJ_eq_rpow_mul_besselJOrderReduced 1 r
  rw [h1]
  refine mul_pos (Real.rpow_pos_of_pos (half_pos hr0) 1) ?_
  by_contra! hle
  have h0 : 0 < Real.besselJOrderReduced 1 (0 ^ 2) := by
    rw [zero_pow two_ne_zero, Real.besselJOrderReduced_zero]
    have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by
      rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [hG, inv_one]
    exact zero_lt_one
  have hcont : ContinuousOn (fun y : ℝ ↦ Real.besselJOrderReduced 1 (y ^ 2)) (Set.Icc 0 r) :=
    ((Real.contDiff_besselJOrderReduced 1).continuous.comp (continuous_pow 2)).continuousOn
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hr0.le hcont ⟨hle, h0.le⟩
  dsimp only at hfc
  rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
  · exact h0.ne' hfc
  · have hzc : Real.besselJ (1 : ℕ) c = 0 := by
      rw [Nat.cast_one, Real.besselJ_eq_rpow_mul_besselJOrderReduced, hfc, mul_zero]
    obtain ⟨m, hm, rfl⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero 1 hc_pos).mp hzc
    have hm1 : Real.besselJNatZero 1 1 ≤ Real.besselJNatZero 1 m :=
      (Real.strictMono_besselJNatZero 1).monotone hm
    have hint : Real.besselJNatZero 0 1 < Real.besselJNatZero 1 1 :=
      (Real.besselJNatZero_lt_succ_order_lt_succ 0 le_rfl).1
    linarith [hc.2]

/-- Strict antitonicity of the zeroth-order Bessel function `J_0` on `[0, j_{0, 1}]`. -/
theorem besselJ_zero_strictAntiOn_firstZero :
    StrictAntiOn (Real.besselJ 0) (Set.Icc 0 (Real.besselJNatZero 0 1)) := by
  have hcont : ContinuousOn (Real.besselJ 0) (Set.Icc 0 (Real.besselJNatZero 0 1)) := by
    simpa using (Real.contDiff_besselJ_int 0).continuous.continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.besselJNatZero 0 1)) hcont
    fun r hr ↦ ?_
  rw [interior_Icc] at hr
  rw [Real.deriv_besselJ_zero_eq_neg_besselJ_one]
  exact neg_neg_of_pos (besselJ_one_pos_of_lt_firstZero_zero hr.1 hr.2)

private lemma besselJ_zero_nonneg_of_le_firstZero {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ Real.besselJNatZero 0 1) : 0 ≤ Real.besselJ 0 x := by
  have h01_pos : 0 < Real.besselJNatZero 0 1 := Real.besselJNatZero_pos 0 le_rfl
  have hle := besselJ_zero_strictAntiOn_firstZero.antitoneOn
    ⟨hx0, hx1⟩ ⟨h01_pos.le, le_rfl⟩ hx1
  have hz : Real.besselJ 0 (Real.besselJNatZero 0 1) = 0 := by
    simpa using Real.besselJ_besselJNatZero 0 le_rfl
  linarith

namespace CellFreeNetwork

/-- Jakes' Doppler phase `2 π v_k f_c n T_s / c` for user `k` at symbol index `n`. -/
def jakesPhase {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  2 * Real.pi * net.velocity k * net.carrierFreq * (n : ℝ) * net.symbolDuration / net.lightSpeed

theorem jakesPhase_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.jakesPhase k n =
      2 * Real.pi * net.velocity k * net.carrierFreq * (n : ℝ) * net.symbolDuration /
        net.lightSpeed :=
  rfl

/-- Jakes' temporal channel autocorrelation `ρ_k[n] = J_0(2 π v_k f_c n T_s / c)`. -/
def jakesCorr {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  Real.besselJ 0 (net.jakesPhase k n)

theorem jakesCorr_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.jakesCorr k n = Real.besselJ 0 (net.jakesPhase k n) :=
  rfl

/-- Channel-aging innovation amplitude `\bar{ρ}_k[n] = √(1 - ρ_k[n]^2)`. -/
def jakesInnov {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  Real.sqrt (1 - (net.jakesCorr k n) ^ 2)

theorem jakesInnov_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.jakesInnov k n = Real.sqrt (1 - (net.jakesCorr k n) ^ 2) :=
  rfl

/-- Nonnegativity of Jakes' Doppler phase `net.jakesPhase k n ≥ 0`. -/
theorem jakesPhase_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.jakesPhase k n := by
  rw [jakesPhase_def]
  have hv := net.velocity_nonneg k
  have hf := net.carrierFreq_pos.le
  have hT := net.symbolDuration_pos.le
  have hc := net.lightSpeed_pos.le
  positivity

/-- At symbol index `n = 0`, Jakes' Doppler phase vanishes. -/
@[simp, grind =]
theorem jakesPhase_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.jakesPhase k 0 = 0 := by
  simp [jakesPhase_def]

/-- Monotonicity of Jakes' Doppler phase in the symbol index `n`. -/
theorem jakesPhase_monotone {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    Monotone (net.jakesPhase k) := by
  intro n₁ n₂ hn
  rw [jakesPhase_def, jakesPhase_def]
  have hv := net.velocity_nonneg k
  have hf := net.carrierFreq_pos.le
  have hT := net.symbolDuration_pos.le
  have hc := net.lightSpeed_pos.le
  gcongr

/-- Strict monotonicity of Jakes' Doppler phase in `n` whenever user `k` has positive velocity. -/
theorem jakesPhase_strictMono_of_velocity_pos {M L K τUp τDp τDd : ℕ}
    {net : CellFreeNetwork M L K τUp τDp τDd} {k : Fin K} (hv : 0 < net.velocity k) :
    StrictMono (net.jakesPhase k) := by
  intro n₁ n₂ hn
  rw [jakesPhase_def, jakesPhase_def]
  have hf := net.carrierFreq_pos
  have hT := net.symbolDuration_pos
  have hc := net.lightSpeed_pos
  gcongr

/-- Uniform bound `|ρ_k[n]| ≤ 1` on Jakes' temporal correlation coefficient. -/
theorem abs_jakesCorr_le_one {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    |net.jakesCorr k n| ≤ 1 := by
  rw [jakesCorr_def]
  simpa using Real.abs_besselJ_int_le_one 0 (net.jakesPhase k n)

/-- Quadratic bound `ρ_k[n]^2 ≤ 1`. -/
theorem jakesCorr_sq_le_one {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    (net.jakesCorr k n) ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (net.abs_jakesCorr_le_one k n)

/-- Pythagorean identity `ρ_k[n]^2 + \bar{ρ}_k[n]^2 = 1`. -/
@[simp, grind =]
theorem jakesCorr_sq_add_jakesInnov_sq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    (net.jakesCorr k n) ^ 2 + (net.jakesInnov k n) ^ 2 = 1 := by
  rw [jakesInnov_def, Real.sq_sqrt (sub_nonneg.mpr (net.jakesCorr_sq_le_one k n))]
  ring

/-- Initial temporal correlation `ρ_k[0] = 1`. -/
@[simp, grind =]
theorem jakesCorr_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.jakesCorr k 0 = 1 := by
  rw [jakesCorr_def, jakesPhase_zero, Real.besselJ_zero]
  simp

/-- Initial innovation amplitude `\bar{ρ}_k[0] = 0`. -/
@[simp, grind =]
theorem jakesInnov_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.jakesInnov k 0 = 0 := by
  rw [jakesInnov_def, jakesCorr_zero]
  simp

/-- Stationary-user identity: if `v_k = 0`, then `ρ_k[n] = 1` for every `n`. -/
theorem jakesCorr_of_velocity_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) {k : Fin K} (hv : net.velocity k = 0) (n : ℕ) :
    net.jakesCorr k n = 1 := by
  rw [jakesCorr_def, jakesPhase_def, hv]
  simp [Real.besselJ_zero]

/-- Antitonicity of `ρ_k[n]^2` with respect to symbol index `n` up to the first zero `j_{0, 1}`
of `J_0`. -/
theorem jakesCorr_sq_antitoneOn_firstZero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) (hle : net.jakesPhase k n₂ ≤ Real.besselJNatZero 0 1) :
    (net.jakesCorr k n₂) ^ 2 ≤ (net.jakesCorr k n₁) ^ 2 := by
  have hx1_nn : 0 ≤ net.jakesPhase k n₁ := net.jakesPhase_nonneg k n₁
  have hx2_nn : 0 ≤ net.jakesPhase k n₂ := net.jakesPhase_nonneg k n₂
  have hx12 : net.jakesPhase k n₁ ≤ net.jakesPhase k n₂ := net.jakesPhase_monotone k hn
  have hx1_le : net.jakesPhase k n₁ ≤ Real.besselJNatZero 0 1 := hx12.trans hle
  have hJ_le : Real.besselJ 0 (net.jakesPhase k n₂) ≤ Real.besselJ 0 (net.jakesPhase k n₁) :=
    besselJ_zero_strictAntiOn_firstZero.antitoneOn ⟨hx1_nn, hx1_le⟩ ⟨hx2_nn, hle⟩ hx12
  have hJ2_nn : 0 ≤ Real.besselJ 0 (net.jakesPhase k n₂) :=
    besselJ_zero_nonneg_of_le_firstZero hx2_nn hle
  rw [jakesCorr_def, jakesCorr_def]
  exact pow_le_pow_left₀ hJ2_nn hJ_le 2

/-- Strict antitonicity of `ρ_k[n]^2` in symbol index `n` up to `j_{0, 1}` when `v_k > 0`. -/
theorem jakesCorr_sq_strictAntiOn_firstZero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) {k : Fin K} (hv : 0 < net.velocity k)
    {n₁ n₂ : ℕ} (hn : n₁ < n₂) (hle : net.jakesPhase k n₂ ≤ Real.besselJNatZero 0 1) :
    (net.jakesCorr k n₂) ^ 2 < (net.jakesCorr k n₁) ^ 2 := by
  have hx1_nn : 0 ≤ net.jakesPhase k n₁ := net.jakesPhase_nonneg k n₁
  have hx2_nn : 0 ≤ net.jakesPhase k n₂ := net.jakesPhase_nonneg k n₂
  have hx12 : net.jakesPhase k n₁ < net.jakesPhase k n₂ :=
    net.jakesPhase_strictMono_of_velocity_pos hv hn
  have hx1_le : net.jakesPhase k n₁ ≤ Real.besselJNatZero 0 1 := hx12.le.trans hle
  have hJ_lt : Real.besselJ 0 (net.jakesPhase k n₂) < Real.besselJ 0 (net.jakesPhase k n₁) :=
    besselJ_zero_strictAntiOn_firstZero ⟨hx1_nn, hx1_le⟩ ⟨hx2_nn, hle⟩ hx12
  have hJ2_nn : 0 ≤ Real.besselJ 0 (net.jakesPhase k n₂) :=
    besselJ_zero_nonneg_of_le_firstZero hx2_nn hle
  rw [jakesCorr_def, jakesCorr_def]
  exact pow_lt_pow_left₀ hJ_lt hJ2_nn two_ne_zero

/-- Antitonicity of `ρ_k[n]^2` with respect to UE velocity `v_k` when the Doppler phase stays at
or below `j_{0, 1}`. -/
theorem jakesCorr_sq_antitone_in_velocity {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) {k₁ k₂ : Fin K} (n : ℕ)
    (hv : net.velocity k₁ ≤ net.velocity k₂)
    (hle : net.jakesPhase k₂ n ≤ Real.besselJNatZero 0 1) :
    (net.jakesCorr k₂ n) ^ 2 ≤ (net.jakesCorr k₁ n) ^ 2 := by
  have hx1_nn : 0 ≤ net.jakesPhase k₁ n := net.jakesPhase_nonneg k₁ n
  have hx2_nn : 0 ≤ net.jakesPhase k₂ n := net.jakesPhase_nonneg k₂ n
  have hx12 : net.jakesPhase k₁ n ≤ net.jakesPhase k₂ n := by
    rw [jakesPhase_def, jakesPhase_def]
    have hf := net.carrierFreq_pos.le
    have hT := net.symbolDuration_pos.le
    have hc := net.lightSpeed_pos.le
    gcongr
  have hx1_le : net.jakesPhase k₁ n ≤ Real.besselJNatZero 0 1 := hx12.trans hle
  have hJ_le : Real.besselJ 0 (net.jakesPhase k₂ n) ≤ Real.besselJ 0 (net.jakesPhase k₁ n) :=
    besselJ_zero_strictAntiOn_firstZero.antitoneOn ⟨hx1_nn, hx1_le⟩ ⟨hx2_nn, hle⟩ hx12
  have hJ2_nn : 0 ≤ Real.besselJ 0 (net.jakesPhase k₂ n) :=
    besselJ_zero_nonneg_of_le_firstZero hx2_nn hle
  rw [jakesCorr_def, jakesCorr_def]
  exact pow_le_pow_left₀ hJ2_nn hJ_le 2

end CellFreeNetwork

/-! ### 4. Canonical Probability Space and Baseband Signals -/

/-- Explicit finite index type enumerating all independent `CN(0, 1)` source modes in the
cell-free massive MIMO frame:
`(a)` initial small-scale fading `(m, k, l)`,
`(b)` channel-aging innovations `(m, k, l, n)`,
`(c)` uplink pilot noise `(m, l, t)`,
`(d)` downlink pilot noise `(k, t)`,
`(e)` downlink data noise `(k, n)`, and
`(f)` downlink data symbols `(k, n)`. -/
inductive CellFreeNoiseIdx (M L K τUp τDp τDd : ℕ) : Type
  | initChannel (m : Fin M) (k : Fin K) (l : Fin L) :
      CellFreeNoiseIdx M L K τUp τDp τDd
  | agingInnov (m : Fin M) (k : Fin K) (l : Fin L) (n : Fin (τUp + τDp + τDd)) :
      CellFreeNoiseIdx M L K τUp τDp τDd
  | ulNoise (m : Fin M) (l : Fin L) (t : Fin τUp) :
      CellFreeNoiseIdx M L K τUp τDp τDd
  | dlNoise (k : Fin K) (t : Fin τDp) :
      CellFreeNoiseIdx M L K τUp τDp τDd
  | dataNoise (k : Fin K) (n : Fin (τUp + τDp + τDd)) :
      CellFreeNoiseIdx M L K τUp τDp τDd
  | dataSym (k : Fin K) (n : Fin (τUp + τDp + τDd)) :
      CellFreeNoiseIdx M L K τUp τDp τDd
  deriving DecidableEq, Fintype

/-- Canonical real Gaussian sample space `(Fin (2 * card(CellFreeNoiseIdx)) → ℝ)` providing two
independent real standard normal coordinates `(Re, Im)` for each `CN(0, 1)` mode. -/
abbrev CellFreeSampleSpace (M L K τUp τDp τDd : ℕ) : Type :=
  Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) → ℝ

theorem CellFreeSampleSpace_def (M L K τUp τDp τDd : ℕ) :
    CellFreeSampleSpace M L K τUp τDp τDd =
      (Fin (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) → ℝ) :=
  rfl

/-- Canonical standard normal product probability measure on `CellFreeSampleSpace`. -/
def cellFreeMeasure (M L K τUp τDp τDd : ℕ) :
    Measure (CellFreeSampleSpace M L K τUp τDp τDd) :=
  ProbabilityTheory.stdRealGaussianPi (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd))

theorem cellFreeMeasure_def (M L K τUp τDp τDd : ℕ) :
    cellFreeMeasure M L K τUp τDp τDd =
      ProbabilityTheory.stdRealGaussianPi
        (2 * Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)) :=
  rfl

/-- `cellFreeMeasure` is a probability measure on `CellFreeSampleSpace`. -/
instance instIsProbabilityMeasureCellFreeMeasure (M L K τUp τDp τDd : ℕ) :
    IsProbabilityMeasure (cellFreeMeasure M L K τUp τDp τDd) := by
  rw [cellFreeMeasure_def]
  infer_instance

/-- Canonical `CN(0, 1)` circularly symmetric complex normal mode
`Z_idx = (X_{2i} + I * X_{2i + 1}) / √2` associated with `idx : CellFreeNoiseIdx`. -/
def stdMode {M L K τUp τDp τDd : ℕ} (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  let i := (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1
  ((Real.sqrt 2)⁻¹ : ℝ) *
    ((ω ⟨2 * i, by have := (Fintype.equivFin _ idx).2; omega⟩ : ℂ) +
      Complex.I * (ω ⟨2 * i + 1, by have := (Fintype.equivFin _ idx).2; omega⟩ : ℂ))

theorem stdMode_def {M L K τUp τDp τDd : ℕ} (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    stdMode idx ω =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        ((ω ⟨2 * (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1,
            by have := (Fintype.equivFin _ idx).2; omega⟩ : ℂ) +
          Complex.I *
            (ω ⟨2 * (Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd) idx).1 + 1,
              by have := (Fintype.equivFin _ idx).2; omega⟩ : ℂ)) :=
  rfl

namespace CellFreeNetwork

/-- Initial small-scale i.i.d. Rayleigh fading vector `h_{mk} ~ CN(0_L, I_L)`. -/
def smallScaleChannel {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  stdMode (CellFreeNoiseIdx.initChannel m k l) ω

theorem smallScaleChannel_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.smallScaleChannel m k ω = fun l ↦ stdMode (CellFreeNoiseIdx.initChannel m k l) ω := rfl

theorem smallScaleChannel_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    net.smallScaleChannel m k ω l = stdMode (CellFreeNoiseIdx.initChannel m k l) ω := rfl

/-- Initial propagation channel vector `g_{mk}[0] = √(β_{mk}) h_{mk}` between AP `m` and UE `k`. -/
def channelVecZero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) * net.smallScaleChannel m k ω l

theorem channelVecZero_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.channelVecZero m k ω =
      fun l ↦ ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) * net.smallScaleChannel m k ω l :=
  rfl

theorem channelVecZero_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    net.channelVecZero m k ω l =
      ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) * net.smallScaleChannel m k ω l := rfl

/-- Channel-aging innovation vector `z_{mk}[n] ~ CN(0_L, β_{mk} I_L)` at symbol `n`. -/
def innovVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  if hn : n < τUp + τDp + τDd then
    ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
      stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω
  else 0

theorem innovVec_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.innovVec m k n ω = fun l ↦
      if hn : n < τUp + τDp + τDd then
        ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω
      else 0 := rfl

theorem innovVec_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    net.innovVec m k n ω l =
      if hn : n < τUp + τDp + τDd then
        ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω
      else 0 := rfl

/-- Time-varying channel vector `g_{mk}[n] = ρ_k[n] g_{mk}[0] + \bar{ρ}_k[n] z_{mk}[n]` at symbol
index `n`. -/
def channelVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  (net.jakesCorr k n : ℂ) * net.channelVecZero m k ω l +
    (net.jakesInnov k n : ℂ) * net.innovVec m k n ω l

theorem channelVec_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.channelVec m k n ω = fun l ↦
      (net.jakesCorr k n : ℂ) * net.channelVecZero m k ω l +
        (net.jakesInnov k n : ℂ) * net.innovVec m k n ω l := rfl

theorem channelVec_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    net.channelVec m k n ω l =
      (net.jakesCorr k n : ℂ) * net.channelVecZero m k ω l +
        (net.jakesInnov k n : ℂ) * net.innovVec m k n ω l := rfl

/-- At `n = 0`, `net.channelVec m k 0 ω = net.channelVecZero m k ω`. -/
@[simp, grind =]
theorem channelVec_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.channelVec m k 0 ω = net.channelVecZero m k ω := by
  ext l
  simp [channelVec_apply, jakesCorr_zero, jakesInnov_zero]

/-- Uplink pilot noise matrix `W_{up, m} ∈ Matrix (Fin L) (Fin τUp) ℂ` at AP `m`. -/
def ulNoiseMatrix {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : Matrix (Fin L) (Fin τUp) ℂ :=
  Matrix.of fun l t ↦ stdMode (CellFreeNoiseIdx.ulNoise m l t) ω

theorem ulNoiseMatrix_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.ulNoiseMatrix m ω = Matrix.of fun l t ↦ stdMode (CellFreeNoiseIdx.ulNoise m l t) ω := rfl

theorem ulNoiseMatrix_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) (t : Fin τUp) :
    net.ulNoiseMatrix m ω l t = stdMode (CellFreeNoiseIdx.ulNoise m l t) ω := rfl

/-- Received uplink pilot signal `Y_{up, m} = √(τ_up E_up) ∑_{k'} g_{mk'} φ_{k'}ᴴ + W_{up, m}` at
AP `m`. -/
def ulReceivePilot {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : Matrix (Fin L) (Fin τUp) ℂ :=
  Matrix.of fun l t ↦
    ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
        (∑ k' : Fin K, net.channelVecZero m k' ω l * starRingEnd ℂ (net.pilotUp k' t)) +
      net.ulNoiseMatrix m ω l t

theorem ulReceivePilot_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.ulReceivePilot m ω = Matrix.of fun l t ↦
      ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          (∑ k' : Fin K, net.channelVecZero m k' ω l * starRingEnd ℂ (net.pilotUp k' t)) +
        net.ulNoiseMatrix m ω l t := rfl

theorem ulReceivePilot_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) (t : Fin τUp) :
    net.ulReceivePilot m ω l t =
      ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          (∑ k' : Fin K, net.channelVecZero m k' ω l * starRingEnd ℂ (net.pilotUp k' t)) +
        net.ulNoiseMatrix m ω l t := rfl

/-- Correlated uplink pilot observation `\breve{y}_{up, mk} = Y_{up, m} φ_k` at AP `m`. -/
def ulPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : Fin L → ℂ :=
  net.ulReceivePilot m ω *ᵥ net.pilotUp k

theorem ulPilotProcessed_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.ulPilotProcessed m k ω = net.ulReceivePilot m ω *ᵥ net.pilotUp k := rfl

theorem ulPilotProcessed_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    net.ulPilotProcessed m k ω l = (net.ulReceivePilot m ω *ᵥ net.pilotUp k) l := rfl

/-- Uplink pilot correlation expansion:
`Y_{up, m} φ_k = √(τ_up E_up) g_{mk}[0] + √(τ_up E_up) ∑_{k' ≠ k} g_{mk'}[0] (φ_{k'}ᴴ φ_k) +`
`W_{up, m} φ_k`. -/
theorem ulReceivePilot_mulVec_pilotUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.ulReceivePilot m ω *ᵥ net.pilotUp k = fun l ↦
      ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) * net.channelVecZero m k ω l +
        ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          ∑ k' ∈ Finset.univ.erase k,
            net.channelVecZero m k' ω l * pilotInner (net.pilotUp k') (net.pilotUp k) +
        (net.ulNoiseMatrix m ω *ᵥ net.pilotUp k) l := by
  ext l
  simp only [Matrix.mulVec, dotProduct, ulReceivePilot_apply, add_mul, Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin τUp, ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          (∑ k' : Fin K, net.channelVecZero m k' ω l * starRingEnd ℂ (net.pilotUp k' x)) *
          net.pilotUp k x) =
        ((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          ∑ k' : Fin K,
            net.channelVecZero m k' ω l * pilotInner (net.pilotUp k') (net.pilotUp k) := by
    simp only [pilotInner_def, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), net.pilotUp_norm_sq k, mul_one, mul_add,
    add_assoc]

/-- Uplink MMSE channel estimate `ĝ_{mk} = c_{mk} \breve{y}_{up, mk}` at AP `m` for UE `k`. -/
def channelEstUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  (net.mmseCoeffUp m k : ℂ) * net.ulPilotProcessed m k ω l

theorem channelEstUp_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    channelEstUp net m k ω = fun l ↦ (net.mmseCoeffUp m k : ℂ) * net.ulPilotProcessed m k ω l :=
  rfl

theorem channelEstUp_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    channelEstUp net m k ω l = (net.mmseCoeffUp m k : ℂ) * net.ulPilotProcessed m k ω l := rfl

/-- Uplink channel estimation error `g̃_{mk} = g_{mk}[0] - ĝ_{mk}`. -/
def channelErrUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  net.channelVecZero m k ω l - net.channelEstUp m k ω l

theorem channelErrUp_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    channelErrUp net m k ω = fun l ↦ net.channelVecZero m k ω l - net.channelEstUp m k ω l := rfl

theorem channelErrUp_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    channelErrUp net m k ω l = net.channelVecZero m k ω l - net.channelEstUp m k ω l := rfl

/-- Downlink MR-precoded pilot matrix `X_{dp, m} = √(τ_dp E_dp) ∑_k √(η_{mk}) ĝ_{mk}* ψ_kᴴ`. -/
def dlPilotMatrix {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : Matrix (Fin L) (Fin τDp) ℂ :=
  Matrix.of fun l t ↦
    ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
      ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
        starRingEnd ℂ (net.channelEstUp m k ω l) * starRingEnd ℂ (net.pilotDp k t)

theorem dlPilotMatrix_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlPilotMatrix m ω = Matrix.of fun l t ↦
      ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
        ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
          starRingEnd ℂ (net.channelEstUp m k ω l) * starRingEnd ℂ (net.pilotDp k t) := rfl

theorem dlPilotMatrix_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) (t : Fin τDp) :
    net.dlPilotMatrix m ω l t =
      ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
        ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
          starRingEnd ℂ (net.channelEstUp m k ω l) * starRingEnd ℂ (net.pilotDp k t) := rfl

/-- Downlink pilot noise vector `w_{dp, k} : Fin τDp → ℂ` at UE `k`. -/
def dlNoiseVec {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (t : Fin τDp) : ℂ :=
  stdMode (CellFreeNoiseIdx.dlNoise k t) ω

theorem dlNoiseVec_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlNoiseVec k ω = fun t ↦ stdMode (CellFreeNoiseIdx.dlNoise k t) ω := rfl

theorem dlNoiseVec_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (t : Fin τDp) :
    net.dlNoiseVec k ω t = stdMode (CellFreeNoiseIdx.dlNoise k t) ω := rfl

/-- Received downlink pilot signal `y_{dp, k} = ∑_m g_{mk}ᵀ X_{dp, m} + w_{dp, k}` at UE `k`. -/
def dlReceivePilot {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : Fin τDp → ℂ :=
  (∑ m : Fin M, net.channelVecZero m k ω ᵥ* net.dlPilotMatrix m ω) + net.dlNoiseVec k ω

theorem dlReceivePilot_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlReceivePilot k ω =
      (∑ m : Fin M, net.channelVecZero m k ω ᵥ* net.dlPilotMatrix m ω) + net.dlNoiseVec k ω :=
  rfl

theorem dlReceivePilot_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (t : Fin τDp) :
    net.dlReceivePilot k ω t =
      (∑ m : Fin M, (net.channelVecZero m k ω ᵥ* net.dlPilotMatrix m ω) t) +
        net.dlNoiseVec k ω t := by
  rw [dlReceivePilot_def, Pi.add_apply, Finset.sum_apply]

/-- Correlated downlink pilot observation `\breve{y}_{dp, k} = y_{dp, k} ψ_k` at UE `k`. -/
def dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  net.dlReceivePilot k ω ⬝ᵥ net.pilotDp k

theorem dlPilotProcessed_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlPilotProcessed k ω = net.dlReceivePilot k ω ⬝ᵥ net.pilotDp k := rfl

/-- Effective downlink channel `d_{kk'} = ∑_m √(η_{mk'}) g_{mk}ᵀ ĝ_{mk'}*` between the precoder for
UE `k'` and UE `k`. -/
def effChannel {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
    ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)

theorem effChannel_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannel k k' ω =
      ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVecZero m k ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
  rfl

/-- Downlink pilot correlation expansion:
`\breve{y}_{dp, k} = √(τ_dp E_dp) d_{kk} + √(τ_dp E_dp) ∑_{k' ≠ k} d_{kk'} (ψ_{k'}ᴴ ψ_k) +`
`w_{dp, k} ψ_k`. -/
theorem dlPilotReceive_mulVec_pilotDp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlReceivePilot k ω ⬝ᵥ net.pilotDp k =
      ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) * net.effChannel k k ω +
        ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          ∑ k' ∈ Finset.univ.erase k,
            net.effChannel k k' ω * pilotInner (net.pilotDp k') (net.pilotDp k) +
        net.dlNoiseVec k ω ⬝ᵥ net.pilotDp k := by
  simp only [dlReceivePilot_def, dotProduct, Pi.add_apply, Finset.sum_apply, add_mul,
    Finset.sum_add_distrib, Matrix.vecMul, dlPilotMatrix_apply]
  have h1 :
      (∑ t : Fin τDp, (∑ m : Fin M, ∑ l : Fin L, net.channelVecZero m k ω l *
          (((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
            ∑ k' : Fin K, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
              starRingEnd ℂ (net.channelEstUp m k' ω l) * starRingEnd ℂ (net.pilotDp k' t))) *
          net.pilotDp k t) =
        ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          ∑ k' : Fin K, net.effChannel k k' ω * pilotInner (net.pilotDp k') (net.pilotDp k) := by
    simp only [effChannel_def, pilotInner_def, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    conv_lhs =>
      arg 2; ext t; arg 2; ext m
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext t
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun t _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), net.pilotDp_norm_sq k, mul_one, mul_add,
    add_assoc]

/-- Downlink channel estimation gain variance `κ_k` at UE `k`. -/
def dlGainEstVar {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) : ℝ :=
  τDp * net.snrDp *
    (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
      net.largeScaleFading m k) ^ 2 /
    (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
      (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
        Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)))

theorem dlGainEstVar_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.dlGainEstVar k =
      τDp * net.snrDp *
        (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
          net.largeScaleFading m k) ^ 2 /
        (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
          (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
            Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) := rfl

/-- Downlink MMSE channel estimate `d̂_{kk}` at UE `k`. -/
def effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  let meanEst : ℝ :=
    ∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k
  let gain : ℝ :=
    Real.sqrt (τDp * net.snrDp) *
      (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
        net.largeScaleFading m k) /
      (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
        (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
          Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k)))
  (meanEst : ℂ) + (gain : ℂ) *
    (net.dlPilotProcessed k ω - ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) * (meanEst : ℂ))

theorem effChannelEst_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannelEst k ω =
      ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) +
        ((Real.sqrt (τDp * net.snrDp) *
          (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
            net.largeScaleFading m k) /
          (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
            (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
              Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) : ℝ) : ℂ) *
          (net.dlPilotProcessed k ω - ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
            ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) :
              ℂ)) := rfl

/-- Downlink channel estimation error `d̃_{kk} = d_{kk} - d̂_{kk}` at UE `k`. -/
def effChannelErr {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  net.effChannel k k ω - net.effChannelEst k ω

theorem effChannelErr_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannelErr k ω = net.effChannel k k ω - net.effChannelEst k ω := rfl

/-- Downlink data symbol `q_k[n] ~ CN(0, 1)` for UE `k` at symbol index `n`. -/
def dataSym {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  if hn : n < τUp + τDp + τDd then stdMode (CellFreeNoiseIdx.dataSym k ⟨n, hn⟩) ω else 0

theorem dataSym_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dataSym k n ω =
      if hn : n < τUp + τDp + τDd then stdMode (CellFreeNoiseIdx.dataSym k ⟨n, hn⟩) ω else 0 :=
  rfl

/-- Downlink receiver noise `w_{d, k}[n] ~ CN(0, 1)` at UE `k` and symbol index `n`. -/
def dlDataNoise {M L K τUp τDp τDd : ℕ}
    (_net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  if hn : n < τUp + τDp + τDd then stdMode (CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩) ω else 0

theorem dlDataNoise_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlDataNoise k n ω =
      if hn : n < τUp + τDp + τDd then
        stdMode (CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩) ω
      else 0 := rfl

/-- Downlink MR-precoded transmit vector `x_m[n] = √(E_d) ∑_k √(η_{mk}) ĝ_{mk}* q_k[n]` from AP `m`
at symbol index `n`. -/
def dlDataTxVec {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) : ℂ :=
  ((Real.sqrt net.snrData : ℝ) : ℂ) *
    ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
      starRingEnd ℂ (net.channelEstUp m k ω l) * net.dataSym k n ω

theorem dlDataTxVec_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlDataTxVec m n ω = fun l ↦
      ((Real.sqrt net.snrData : ℝ) : ℂ) *
        ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
          starRingEnd ℂ (net.channelEstUp m k ω l) * net.dataSym k n ω := rfl

theorem dlDataTxVec_apply {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) (l : Fin L) :
    net.dlDataTxVec m n ω l =
      ((Real.sqrt net.snrData : ℝ) : ℂ) *
        ∑ k : Fin K, ((Real.sqrt (net.powerControl m k) : ℝ) : ℂ) *
          starRingEnd ℂ (net.channelEstUp m k ω l) * net.dataSym k n ω := rfl

/-- Downlink data signal `r_{d, k}[n] = ∑_m g_{mk}[n]ᵀ x_m[n] + w_{d, k}[n]` received at UE `k`
at symbol index `n`. -/
def dlDataRx {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  (∑ m : Fin M, net.channelVec m k n ω ⬝ᵥ net.dlDataTxVec m n ω) + net.dlDataNoise k n ω

theorem dlDataRx_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlDataRx k n ω =
      (∑ m : Fin M, net.channelVec m k n ω ⬝ᵥ net.dlDataTxVec m n ω) + net.dlDataNoise k n ω :=
  rfl

/-- Effective downlink channel `d_{kk'}[n] = ∑_m √(η_{mk'}) g_{mk}[n]ᵀ ĝ_{mk'}*` at symbol `n`. -/
def effChannelAt {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
    ∑ l : Fin L, net.channelVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)

theorem effChannelAt_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannelAt k k' n ω =
      ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.channelVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) :=
  rfl

/-- Effective downlink channel aging innovation `z_{kk'}[n] = ∑_m √(η_{mk'}) z_{mk}[n]ᵀ ĝ_{mk'}*`
at symbol `n`. -/
def agingInnovEff {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
    ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l)

theorem agingInnovEff_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.agingInnovEff k k' n ω =
      ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
        ∑ l : Fin L, net.innovVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l) := rfl

/-- Initial-instant identity `d_{kk'}[0] = d_{kk'}`. -/
@[simp, grind =]
theorem effChannelAt_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannelAt k k' 0 ω = net.effChannel k k' ω := by
  simp [effChannelAt_def, effChannel_def, channelVec_zero]

/-- Channel-aging decomposition of the effective downlink channel:
`d_{kk'}[n] = ρ_k[n] d_{kk'} + \bar{ρ}_k[n] z_{kk'}[n]`. -/
theorem effChannelAt_eq_decomp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannelAt k k' n ω =
      (net.jakesCorr k n : ℂ) * net.effChannel k k' ω +
        (net.jakesInnov k n : ℂ) * net.agingInnovEff k k' n ω := by
  simp only [effChannelAt_def, effChannel_def, agingInnovEff_def, channelVec_apply, add_mul,
    Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- Desired-user channel-aging decomposition:
`d_{kk}[n] = ρ_k[n] d̂_{kk} + ρ_k[n] d̃_{kk} + \bar{ρ}_k[n] z_{kk}[n]`. -/
theorem effChannelAt_self_eq_decomp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.effChannelAt k k n ω =
      (net.jakesCorr k n : ℂ) * net.effChannelEst k ω +
        (net.jakesCorr k n : ℂ) * net.effChannelErr k ω +
        (net.jakesInnov k n : ℂ) * net.agingInnovEff k k n ω := by
  rw [net.effChannelAt_eq_decomp k k n ω, ← mul_add, effChannelErr_def, add_sub_cancel]

/-- Received downlink data signal expressed in terms of the effective channels `d_{kk'}[n]`:
`r_{d, k}[n] = √(E_d) d_{kk}[n] q_k[n] + √(E_d) ∑_{k' ≠ k} d_{kk'}[n] q_{k'}[n] + w_{d, k}[n]`. -/
theorem dlDataRx_eq_effChannelAt {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlDataRx k n ω =
      ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k n ω * net.dataSym k n ω +
        ((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω +
        net.dlDataNoise k n ω := by
  rw [dlDataRx_def]
  have hsum :
      (∑ m : Fin M, net.channelVec m k n ω ⬝ᵥ net.dlDataTxVec m n ω) =
        ((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k' : Fin K, net.effChannelAt k k' n ω * net.dataSym k' n ω := by
    simp only [dotProduct, dlDataTxVec_apply, effChannelAt_def, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    conv_lhs =>
      arg 2; ext m
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), mul_add, mul_assoc, add_assoc]

end CellFreeNetwork

export CellFreeNetwork
  (frameLenDT frameLenCSI symbolDuration symbolDuration_pos mmseCoeffUp estVarUp
    estVarUp_nonneg estVarUp_le uniformPowerControl_mem_powerConstraint
    jakesPhase jakesCorr jakesInnov jakesPhase_nonneg jakesPhase_zero jakesPhase_monotone
    jakesPhase_strictMono_of_velocity_pos abs_jakesCorr_le_one jakesCorr_sq_le_one
    jakesCorr_sq_add_jakesInnov_sq jakesCorr_zero jakesInnov_zero jakesCorr_of_velocity_zero
    jakesCorr_sq_antitoneOn_firstZero jakesCorr_sq_strictAntiOn_firstZero
    jakesCorr_sq_antitone_in_velocity smallScaleChannel channelVecZero innovVec channelVec
    channelVec_zero ulNoiseMatrix ulReceivePilot ulPilotProcessed ulReceivePilot_mulVec_pilotUp
    channelEstUp channelErrUp dlPilotMatrix dlNoiseVec dlReceivePilot dlPilotProcessed
    effChannel dlPilotReceive_mulVec_pilotDp dlGainEstVar effChannelEst effChannelErr
    dataSym dlDataNoise dlDataTxVec dlDataRx effChannelAt agingInnovEff
    effChannelAt_zero effChannelAt_eq_decomp effChannelAt_self_eq_decomp dlDataRx_eq_effChannelAt)

end Papers.arxiv_2209_02777

end
