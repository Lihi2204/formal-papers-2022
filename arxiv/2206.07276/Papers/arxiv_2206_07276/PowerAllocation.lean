module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashuai Cao, Tiejun Lv, Wei Ni,
   "Two-Timescale Optimization for Intelligent Reflecting Surface-Assisted MIMO Transmission in
   Fast-Changing Channels", arXiv:2206.07276 (v1), https://arxiv.org/abs/2206.07276. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.Waterfilling
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2206_07276.ChannelModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Timescale Water-Filling Power Allocation

Positive definiteness of the equivalent channel Gram matrix `Φ = H̲ * H̲ᴴ`, strict positivity of
the inverse covariance diagonal entries `f_m = [Φ⁻¹]_{(m,m)}.re`, effective per-stream channel
gains, per-slot sum-rate objectives, water-filling power allocation, existence and uniqueness of
the water level and Lagrange multiplier, global optimality and uniqueness on `s` for Problem
(P2), and the closed-form optimal per-slot sum-rate identity.

## Main declarations

- `equivalentCovMatrix_posDef_of_inj`, `invCovDiag_pos_of_inj`: positive definiteness of
  `Φ = H̲ * H̲ᴴ` and strict positivity of `invCovDiag H_eq m` when `H̲ᴴ` has trivial kernel.
- `effectiveChannelGain`, `effectiveChannelGain_pos`, `streamSinr_eq_effectiveChannelGain_mul`:
  effective channel gain `g_m = (σ_n² · f_m)⁻¹` and SINR factorization `γ_m = g_m · P_m`
  (`TWC_final.tex` Problem (P2)).
- `perSlotSumRateLogb`, `perSlotSumRateLog`, `perSlotSumRateLogb_eq_div_log`: base-2 and
  natural-logarithmic per-slot sum-rates (`TWC_final.tex` Problem (P2), Eq. 15).
- `waterFillingPowerAlloc`, `waterFillingLevelOfMultiplier`,
  `waterFillingPowerAlloc_eq_waterfillingAlloc`: closed-form water-filling power allocation
  `P_m^{opt} = max(0, ν - σ_n² · f_m)` with `ν = (μ · ln 2)⁻¹` (`TWC_final.tex` Eq. 14) and
  identification with `Optimization.waterfillingAlloc`.
- `existsUnique_waterFillingLevel`, `existsUnique_waterFillingMultiplier_logb`: existence and
  uniqueness of the water level `ν > 0` and Lagrange multiplier `μ > 0` saturating the total
  transmit power budget `P_tot` (`TWC_final.tex` Problem (P2), Eq. 14).
- `waterFillingPowerAlloc_mem_feasible`, `isMaxOn_waterFillingPowerAlloc_logb`,
  `eq_on_of_isMaxOn_waterFillingPowerAlloc_logb`, `isMaxOn_waterFillingPowerAlloc_log`,
  `eq_on_of_isMaxOn_waterFillingPowerAlloc_log`: global optimality and uniqueness on `s` of the
  water-filling power allocation for Problem (P2) (`TWC_final.tex` Problem (P2), Eq. 14).
- `optimalPerSlotSumRateLogb_eq`: closed-form optimal per-slot base-2 sum-rate identity
  (`TWC_final.tex` Eq. 15).

## Source correspondence

Anchored to `TWC_final.tex` (`arXiv:2206.07276v1`, Section III-A):
- Problem (P2): `effectiveChannelGain`, `streamSinr_eq_effectiveChannelGain_mul`,
  `perSlotSumRateLogb`, `perSlotSumRateLog`, `waterFillingPowerAlloc_mem_feasible`,
  `isMaxOn_waterFillingPowerAlloc_logb`, `eq_on_of_isMaxOn_waterFillingPowerAlloc_logb`,
  `isMaxOn_waterFillingPowerAlloc_log`, `eq_on_of_isMaxOn_waterFillingPowerAlloc_log`.
- Optimal power allocation (`TWC_final.tex` Eq. 14):
  `waterFillingPowerAlloc`, `waterFillingLevelOfMultiplier`,
  `waterFillingPowerAlloc_eq_waterfillingAlloc`, `existsUnique_waterFillingLevel`,
  `existsUnique_waterFillingMultiplier_logb`.
- Closed-form optimal per-slot sum-rate (`TWC_final.tex` Eq. 15):
  `optimalPerSlotSumRateLogb_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2206_07276

/-! ### Section 1: Gram Matrix Positivity and Effective Channel Gains -/

section EffectiveChannelGain

/-- When `H_eqᴴ` has trivial kernel, the equivalent channel Gram matrix `Φ = H_eq * H_eqᴴ` is
positive definite (`TWC_final.tex` Section III-A). -/
theorem equivalentCovMatrix_posDef_of_inj {M N_r : Type*} [Fintype M] [Fintype N_r]
    {H_eq : Matrix M N_r ℂ} (hinj : ∀ v : M → ℂ, H_eqᴴ *ᵥ v = 0 → v = 0) :
    (equivalentCovMatrix H_eq).PosDef := by
  have hMulInj : Function.Injective H_eqᴴ.mulVec := by
    intro u v huv
    have hsub : H_eqᴴ *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    exact sub_eq_zero.mp (hinj (u - v) hsub)
  rw [equivalentCovMatrix_def]
  simpa using Matrix.PosDef.conjTranspose_mul_self H_eqᴴ hMulInj

/-- When `H_eqᴴ` has trivial kernel, every diagonal entry `f_m = [(H_eq * H_eqᴴ)⁻¹]_{(m,m)}.re`
is strictly positive (`TWC_final.tex` Eq. 12, Section III-A). -/
theorem invCovDiag_pos_of_inj {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {H_eq : Matrix M N_r ℂ} (hinj : ∀ v : M → ℂ, H_eqᴴ *ᵥ v = 0 → v = 0) (m : M) :
    0 < invCovDiag H_eq m :=
  invCovDiag_pos_of_posDef (equivalentCovMatrix_posDef_of_inj hinj) m

/-- Effective per-stream channel gain `g_m = (σ_n² · f_m)⁻¹` in the water-filling reformulation
of Problem (P2) (`TWC_final.tex` Problem (P2)). -/
@[nolint defsWithUnderscore]
def effectiveChannelGain {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (m : M) : ℝ :=
  (sigmaSq * invCovDiag H_eq m)⁻¹

lemma effectiveChannelGain_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) :
    effectiveChannelGain sigmaSq H_eq = fun m ↦ (sigmaSq * invCovDiag H_eq m)⁻¹ := by
  rfl

@[simp, grind =]
lemma effectiveChannelGain_apply {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (m : M) :
    effectiveChannelGain sigmaSq H_eq m = (sigmaSq * invCovDiag H_eq m)⁻¹ := by
  rfl

/-- Strict positivity of the effective per-stream channel gain `g_m = (σ_n² · f_m)⁻¹` when
`σ_n² > 0` and `Φ = H_eq * H_eqᴴ` is positive definite. -/
theorem effectiveChannelGain_pos {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {sigmaSq : ℝ} (hSigma : 0 < sigmaSq)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef) (m : M) :
    0 < effectiveChannelGain sigmaSq H_eq m :=
  inv_pos.mpr (mul_pos hSigma (invCovDiag_pos_of_posDef hPos m))

/-- Factorization of per-stream SINR as `γ_m = g_m · P_m` (`TWC_final.tex` Problem (P2)). -/
theorem streamSinr_eq_effectiveChannelGain_mul {M N_r : Type*} [Fintype M] [Fintype N_r]
    [DecidableEq M] (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (m : M) :
    streamSinr P sigmaSq H_eq m = effectiveChannelGain sigmaSq H_eq m * P m := by
  rw [streamSinr_def, effectiveChannelGain_apply, div_eq_inv_mul]

end EffectiveChannelGain

/-! ### Section 2: Per-Slot Sum-Rate Objectives -/

section PerSlotSumRate

/-- Per-slot base-2 sum-rate `∑ m, log₂(1 + γ_m)` (`TWC_final.tex` Problem (P2), Eq. 15). -/
@[nolint defsWithUnderscore]
def perSlotSumRateLogb {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) : ℝ :=
  ∑ m, Real.logb 2 (1 + streamSinr P sigmaSq H_eq m)

lemma perSlotSumRateLogb_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) :
    perSlotSumRateLogb P sigmaSq H_eq = ∑ m, Real.logb 2 (1 + streamSinr P sigmaSq H_eq m) := by
  rfl

/-- Per-slot natural-logarithmic sum-rate `∑ m, ln(1 + γ_m)`. -/
@[nolint defsWithUnderscore]
def perSlotSumRateLog {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) : ℝ :=
  ∑ m, Real.log (1 + streamSinr P sigmaSq H_eq m)

lemma perSlotSumRateLog_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) :
    perSlotSumRateLog P sigmaSq H_eq = ∑ m, Real.log (1 + streamSinr P sigmaSq H_eq m) := by
  rfl

/-- Base-2 and natural-logarithmic per-slot sum-rates differ by the constant factor `ln 2`. -/
theorem perSlotSumRateLogb_eq_div_log {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (P : M → ℝ) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) :
    perSlotSumRateLogb P sigmaSq H_eq = perSlotSumRateLog P sigmaSq H_eq / Real.log 2 := by
  simp only [perSlotSumRateLogb_def, perSlotSumRateLog_def, Real.logb, Finset.sum_div]

end PerSlotSumRate

/-! ### Section 3: Water-Filling Power Allocation and Multiplier Uniqueness -/

section WaterFillingAllocation

/-- Small-timescale water-filling power allocation `P_m^{opt} = max(0, ν - σ_n² · f_m)` at
water level `ν` (`TWC_final.tex` Eq. 14). -/
@[nolint defsWithUnderscore]
def waterFillingPowerAlloc {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (nu : ℝ) (m : M) : ℝ :=
  max 0 (nu - sigmaSq * invCovDiag H_eq m)

lemma waterFillingPowerAlloc_def {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (nu : ℝ) :
    waterFillingPowerAlloc sigmaSq H_eq nu =
      fun m ↦ max 0 (nu - sigmaSq * invCovDiag H_eq m) := by
  rfl

@[simp, grind =]
lemma waterFillingPowerAlloc_apply {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (nu : ℝ) (m : M) :
    waterFillingPowerAlloc sigmaSq H_eq nu m = max 0 (nu - sigmaSq * invCovDiag H_eq m) := by
  rfl

/-- Every coordinate of `waterFillingPowerAlloc` is nonnegative. -/
theorem waterFillingPowerAlloc_nonneg {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (nu : ℝ) (m : M) :
    0 ≤ waterFillingPowerAlloc sigmaSq H_eq nu m := by
  rw [waterFillingPowerAlloc_def]
  exact le_max_left _ _

/-- Water level `ν = (μ · ln 2)⁻¹` associated with the base-2 Lagrange multiplier `μ`
(`TWC_final.tex` Eq. 14). -/
@[nolint defsWithUnderscore]
def waterFillingLevelOfMultiplier (mu : ℝ) : ℝ :=
  (mu * Real.log 2)⁻¹

lemma waterFillingLevelOfMultiplier_def (mu : ℝ) :
    waterFillingLevelOfMultiplier mu = (mu * Real.log 2)⁻¹ := by
  rfl

/-- Positivity of the water level `ν = (μ · ln 2)⁻¹` for `μ > 0`. -/
theorem waterFillingLevelOfMultiplier_pos {mu : ℝ} (hmu : 0 < mu) :
    0 < waterFillingLevelOfMultiplier mu := by
  rw [waterFillingLevelOfMultiplier_def]
  exact inv_pos.mpr (mul_pos hmu (Real.log_pos one_lt_two))

/-- Identification of `waterFillingPowerAlloc` with `Optimization.waterfillingAlloc` at unit
weights `w = 1`, effective channel gains `g_m = (σ_n² · f_m)⁻¹`, and dual multiplier `λ = ν⁻¹`. -/
theorem waterFillingPowerAlloc_eq_waterfillingAlloc
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (nu : ℝ) (m : M) :
    waterFillingPowerAlloc sigmaSq H_eq nu m =
      Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveChannelGain sigmaSq H_eq) nu⁻¹ m := by
  simp only [waterFillingPowerAlloc_apply, Optimization.waterfillingAlloc_apply,
    effectiveChannelGain_apply, one_div, inv_inv]

private lemma waterFillingPowerAlloc_fun_eq
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) (nu : ℝ) :
    waterFillingPowerAlloc sigmaSq H_eq nu =
      Optimization.waterfillingAlloc (fun _ ↦ 1) (effectiveChannelGain sigmaSq H_eq) nu⁻¹ :=
  funext (waterFillingPowerAlloc_eq_waterfillingAlloc sigmaSq H_eq nu)

/-- Existence and uniqueness of a positive water level `ν > 0` meeting the total transmit power
budget `∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot` for nonempty `s`, `σ_n² > 0`,
`P_tot > 0`, and positive definite `Φ = H_eq * H_eqᴴ` (`TWC_final.tex` Problem (P2), Eq. 14). -/
theorem existsUnique_waterFillingLevel
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} (hs : s.Nonempty) {sigmaSq P_tot : ℝ}
    (hSigma : 0 < sigmaSq) (hP : 0 < P_tot)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef) :
    ∃! nu : ℝ, 0 < nu ∧ ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot := by
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, hlam_uniq⟩ :=
    Optimization.existsUnique_waterLevel hs (fun _ _ ↦ zero_lt_one)
      (fun m _ ↦ effectiveChannelGain_pos hSigma hPos m) hP
  have hsum_eq : ∀ nu' : ℝ, ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu' m =
      Optimization.waterLevelTotal (fun _ ↦ 1) (effectiveChannelGain sigmaSq H_eq) s nu'⁻¹ := by
    intro nu'
    simp only [waterFillingPowerAlloc_eq_waterfillingAlloc, Optimization.sum_waterfillingAlloc]
  refine ⟨lam⁻¹, ⟨inv_pos.mpr hlam_pos, ?_⟩, fun nu' ⟨hnu'_pos, hnu'_eq⟩ ↦ ?_⟩
  · rw [hsum_eq, inv_inv]
    exact hlam_eq
  · rw [hsum_eq] at hnu'_eq
    have hinv : nu'⁻¹ = lam := hlam_uniq nu'⁻¹ ⟨inv_pos.mpr hnu'_pos, hnu'_eq⟩
    calc nu' = (nu'⁻¹)⁻¹ := (inv_inv nu').symm
      _ = lam⁻¹ := by rw [hinv]

/-- Existence and uniqueness of a positive Lagrange multiplier `μ > 0` with water level
`ν = (μ · ln 2)⁻¹` satisfying the total transmit power budget (`TWC_final.tex` Eq. 14). -/
theorem existsUnique_waterFillingMultiplier_logb
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} (hs : s.Nonempty) {sigmaSq P_tot : ℝ}
    (hSigma : 0 < sigmaSq) (hP : 0 < P_tot)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef) :
    ∃! mu : ℝ, 0 < mu ∧
      ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq
        (waterFillingLevelOfMultiplier mu) m = P_tot := by
  obtain ⟨nu, ⟨hnu_pos, hnu_eq⟩, hnu_uniq⟩ :=
    existsUnique_waterFillingLevel hs hSigma hP hPos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlevel_inv : waterFillingLevelOfMultiplier (nu * Real.log 2)⁻¹ = nu := by
    rw [waterFillingLevelOfMultiplier_def]
    field_simp [hnu_pos.ne', hlog.ne']
  refine ⟨(nu * Real.log 2)⁻¹, ⟨inv_pos.mpr (mul_pos hnu_pos hlog), ?_⟩,
    fun mu' ⟨hmu'_pos, hmu'_eq⟩ ↦ ?_⟩
  · rw [hlevel_inv]
    exact hnu_eq
  · have hlevel_eq : waterFillingLevelOfMultiplier mu' = nu :=
      hnu_uniq (waterFillingLevelOfMultiplier mu')
        ⟨waterFillingLevelOfMultiplier_pos hmu'_pos, hmu'_eq⟩
    rw [waterFillingLevelOfMultiplier_def] at hlevel_eq
    have hmul : mu' * Real.log 2 = nu⁻¹ := by
      calc mu' * Real.log 2 = ((mu' * Real.log 2)⁻¹)⁻¹ := (inv_inv _).symm
        _ = nu⁻¹ := by rw [hlevel_eq]
    field_simp [hlog.ne', hnu_pos.ne'] at hmul ⊢
    exact hmul

end WaterFillingAllocation

/-! ### Section 4: Global Optimality and Closed-Form Optimal Sum-Rate (Eqs. 14–15) -/

section ProblemP2Optimality

/-- Feasibility of `waterFillingPowerAlloc` in the budget-capped nonnegative orthant
`{P | (∀ m ∈ s, 0 ≤ P m) ∧ ∑ m ∈ s, P m ≤ P_tot}` (`TWC_final.tex` Eq. 13a). -/
theorem waterFillingPowerAlloc_mem_feasible
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) {s : Finset M} {P_tot nu : ℝ}
    (htot : ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot) :
    waterFillingPowerAlloc sigmaSq H_eq nu ∈
      {P : M → ℝ | (∀ m ∈ s, 0 ≤ P m) ∧ ∑ m ∈ s, P m ≤ P_tot} :=
  ⟨fun m _ ↦ waterFillingPowerAlloc_nonneg sigmaSq H_eq nu m, htot.le⟩

private lemma waterLevelTotal_effectiveChannelGain_eq
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} {sigmaSq P_tot nu : ℝ} {H_eq : Matrix M N_r ℂ}
    (htot : ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot) :
    Optimization.waterLevelTotal (fun _ ↦ 1)
      (effectiveChannelGain sigmaSq H_eq) s nu⁻¹ = P_tot := by
  rw [← Optimization.sum_waterfillingAlloc]
  simpa only [waterFillingPowerAlloc_eq_waterfillingAlloc] using htot

private lemma sum_logb_streamSinr_eq
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (s : Finset M) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) :
    (fun P : M → ℝ ↦ ∑ m ∈ s, Real.logb 2 (1 + streamSinr P sigmaSq H_eq m)) =
      (fun P : M → ℝ ↦ ∑ m ∈ s, (1 : ℝ) * Real.logb 2
        (1 + effectiveChannelGain sigmaSq H_eq m * P m)) := by
  ext P
  simp only [streamSinr_eq_effectiveChannelGain_mul, one_mul]

private lemma sum_log_streamSinr_eq
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (s : Finset M) (sigmaSq : ℝ) (H_eq : Matrix M N_r ℂ) :
    (fun P : M → ℝ ↦ ∑ m ∈ s, Real.log (1 + streamSinr P sigmaSq H_eq m)) =
      (fun P : M → ℝ ↦ ∑ m ∈ s, (1 : ℝ) * Real.log
        (1 + effectiveChannelGain sigmaSq H_eq m * P m)) := by
  ext P
  simp only [streamSinr_eq_effectiveChannelGain_mul, one_mul]

/-- Global optimality of `waterFillingPowerAlloc` for base-2 per-slot sum-rate maximization
Problem (P2) over the budget-capped nonnegative orthant (`TWC_final.tex` Problem (P2), Eq. 14). -/
theorem isMaxOn_waterFillingPowerAlloc_logb
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} {sigmaSq P_tot nu : ℝ}
    (hSigma : 0 < sigmaSq) (hnu : 0 < nu)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef)
    (htot : ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot) :
    IsMaxOn (fun P : M → ℝ ↦ ∑ m ∈ s, Real.logb 2 (1 + streamSinr P sigmaSq H_eq m))
      {P : M → ℝ | (∀ m ∈ s, 0 ≤ P m) ∧ ∑ m ∈ s, P m ≤ P_tot}
      (waterFillingPowerAlloc sigmaSq H_eq nu) := by
  rw [sum_logb_streamSinr_eq, waterFillingPowerAlloc_fun_eq]
  exact Optimization.isMaxOn_waterfillingAlloc_logb (fun _ _ ↦ zero_lt_one)
    (fun m _ ↦ effectiveChannelGain_pos hSigma hPos m) (inv_pos.mpr hnu)
    (waterLevelTotal_effectiveChannelGain_eq htot)

/-- Uniqueness on `s` of the global maximizer for base-2 per-slot sum-rate maximization
Problem (P2) (`TWC_final.tex` Problem (P2), Eq. 14). -/
theorem eq_on_of_isMaxOn_waterFillingPowerAlloc_logb
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} {sigmaSq P_tot nu : ℝ}
    (hSigma : 0 < sigmaSq) (hnu : 0 < nu)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef)
    (htot : ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot)
    {P : M → ℝ} (hP : P ∈ {Q : M → ℝ | (∀ m ∈ s, 0 ≤ Q m) ∧ ∑ m ∈ s, Q m ≤ P_tot})
    (hmax : IsMaxOn (fun Q : M → ℝ ↦ ∑ m ∈ s, Real.logb 2 (1 + streamSinr Q sigmaSq H_eq m))
      {Q : M → ℝ | (∀ m ∈ s, 0 ≤ Q m) ∧ ∑ m ∈ s, Q m ≤ P_tot} P) :
    Set.EqOn P (waterFillingPowerAlloc sigmaSq H_eq nu) s := by
  rw [sum_logb_streamSinr_eq] at hmax
  rw [waterFillingPowerAlloc_fun_eq]
  exact Optimization.eq_on_of_isMaxOn_waterfillingAlloc_logb (fun _ _ ↦ zero_lt_one)
    (fun m _ ↦ effectiveChannelGain_pos hSigma hPos m) (inv_pos.mpr hnu)
    (waterLevelTotal_effectiveChannelGain_eq htot) hP hmax

/-- Global optimality of `waterFillingPowerAlloc` for natural-logarithmic per-slot sum-rate
maximization Problem (P2) over the budget-capped nonnegative orthant (`TWC_final.tex`
Problem (P2), Eq. 14). -/
theorem isMaxOn_waterFillingPowerAlloc_log
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} {sigmaSq P_tot nu : ℝ}
    (hSigma : 0 < sigmaSq) (hnu : 0 < nu)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef)
    (htot : ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot) :
    IsMaxOn (fun P : M → ℝ ↦ ∑ m ∈ s, Real.log (1 + streamSinr P sigmaSq H_eq m))
      {P : M → ℝ | (∀ m ∈ s, 0 ≤ P m) ∧ ∑ m ∈ s, P m ≤ P_tot}
      (waterFillingPowerAlloc sigmaSq H_eq nu) := by
  rw [sum_log_streamSinr_eq, waterFillingPowerAlloc_fun_eq]
  exact Optimization.isMaxOn_waterfillingAlloc_log (fun _ _ ↦ zero_lt_one)
    (fun m _ ↦ effectiveChannelGain_pos hSigma hPos m) (inv_pos.mpr hnu)
    (waterLevelTotal_effectiveChannelGain_eq htot)

/-- Uniqueness on `s` of the global maximizer for natural-logarithmic per-slot sum-rate
maximization Problem (P2) (`TWC_final.tex` Problem (P2), Eq. 14). -/
theorem eq_on_of_isMaxOn_waterFillingPowerAlloc_log
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    {s : Finset M} {sigmaSq P_tot nu : ℝ}
    (hSigma : 0 < sigmaSq) (hnu : 0 < nu)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef)
    (htot : ∑ m ∈ s, waterFillingPowerAlloc sigmaSq H_eq nu m = P_tot)
    {P : M → ℝ} (hP : P ∈ {Q : M → ℝ | (∀ m ∈ s, 0 ≤ Q m) ∧ ∑ m ∈ s, Q m ≤ P_tot})
    (hmax : IsMaxOn (fun Q : M → ℝ ↦ ∑ m ∈ s, Real.log (1 + streamSinr Q sigmaSq H_eq m))
      {Q : M → ℝ | (∀ m ∈ s, 0 ≤ Q m) ∧ ∑ m ∈ s, Q m ≤ P_tot} P) :
    Set.EqOn P (waterFillingPowerAlloc sigmaSq H_eq nu) s := by
  rw [sum_log_streamSinr_eq] at hmax
  rw [waterFillingPowerAlloc_fun_eq]
  exact Optimization.eq_on_of_isMaxOn_waterfillingAlloc (fun _ _ ↦ zero_lt_one)
    (fun m _ ↦ effectiveChannelGain_pos hSigma hPos m) (inv_pos.mpr hnu)
    (waterLevelTotal_effectiveChannelGain_eq htot) hP hmax

/-- Closed-form optimal per-slot base-2 sum-rate identity at Lagrange multiplier `μ > 0`
(`TWC_final.tex` Eq. 15). -/
theorem optimalPerSlotSumRateLogb_eq
    {M N_r : Type*} [Fintype M] [Fintype N_r] [DecidableEq M]
    (s : Finset M) {sigmaSq mu : ℝ} (hSigma : 0 < sigmaSq) (hmu : 0 < mu)
    {H_eq : Matrix M N_r ℂ} (hPos : (equivalentCovMatrix H_eq).PosDef) :
    ∑ m ∈ s, Real.logb 2
        (1 + streamSinr (waterFillingPowerAlloc sigmaSq H_eq (waterFillingLevelOfMultiplier mu))
          sigmaSq H_eq m) =
      ∑ m ∈ s, Real.logb 2
        (1 + sigmaSq⁻¹ * max 0 ((mu * invCovDiag H_eq m * Real.log 2)⁻¹ - sigmaSq)) := by
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hf : 0 < invCovDiag H_eq m := invCovDiag_pos_of_posDef hPos m
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hnum : max 0 ((mu * Real.log 2)⁻¹ - sigmaSq * invCovDiag H_eq m) =
      invCovDiag H_eq m * max 0 ((mu * invCovDiag H_eq m * Real.log 2)⁻¹ - sigmaSq) := by
    rw [mul_max_of_nonneg _ _ hf.le, mul_zero]
    congr 1
    field_simp [hmu.ne', hf.ne', hlog]
  congr 2
  rw [streamSinr_def, waterFillingPowerAlloc_apply, waterFillingLevelOfMultiplier_def, hnum]
  field_simp [hSigma.ne', hf.ne']

end ProblemP2Optimality

end Papers.arxiv_2206_07276
