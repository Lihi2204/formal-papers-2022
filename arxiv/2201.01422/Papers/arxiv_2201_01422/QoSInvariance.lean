module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "On the Performance of Uplink ISAC Systems", arXiv:2201.01422 (v1),
   https://arxiv.org/abs/2201.01422. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2201_01422.OutageProbability
public import Papers.arxiv_2201_01422.ErgodicRate
public import Papers.arxiv_2201_01422.SensingRate
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Reverse SIC Invariance, Radar-Free Slot QoS Invariance, and Interference Monotonicity

Formalization in Lean 4 under standard Lean axioms of reverse-order SIC sum-rate invariance,
radar-free time-slot QoS invariance, strict monotonicity of outage probabilities and strict
antitonicity of ergodic communication rates with respect to effective interference-plus-noise
variance `sigmaSq`, and strict QoS superiority of radar-free extra time slots (`M ≤ i.val`) over
the primary radar-active slot (`0`) under `canonicalOptimalWaveform` from Ouyang, Liu, and Yang,
"On the Performance of Uplink ISAC Systems" (`arXiv:2201.01422v1`).

## Main declarations
- **Reverse SIC decoding order invariance**: `sinrEdgeFirst`, `sinrNearSecond`, `rateEdgeFirst`,
  `rateNearSecond`, `one_add_sinrGroup_eq_mul_reverse`,
  `rateGroup_eq_rateEdgeFirst_add_rateNearSecond`.
- **QoS invariance & strict monotonicity in interference variance**: `outageProbNear_congr_sigmaSq`,
  `outageProbEdge_congr_sigmaSq`, `outageProbGroup_congr_sigmaSq`, `ergodicRateNear_congr_sigmaSq`,
  `ergodicRateEdge_congr_sigmaSq`, `ergodicRateGroup_congr_sigmaSq`, `ergodicSumRate_congr_sigmaSq`,
  `outageProbNear_canonicalOptimal_of_ge`, `outageProbEdge_canonicalOptimal_of_ge`,
  `outageProbGroup_canonicalOptimal_of_ge`, `ergodicRateNear_canonicalOptimal_of_ge`,
  `ergodicRateEdge_canonicalOptimal_of_ge`, `ergodicRateGroup_canonicalOptimal_of_ge`,
  `ergodicSumRate_canonicalOptimal_of_ge`, `ergodicSumRate_le_of_sigmaSq_le`,
  `ergodicRateNear_strictAnti_sigmaSq`, `ergodicRateEdge_strictAnti_sigmaSq`,
  `ergodicRateGroup_strictAnti_sigmaSq`, `ergodicSumRate_strictAnti_sigmaSq`,
  `outageProbNear_strictMono_sigmaSq`, `outageProbEdge_strictMono_sigmaSq`,
  `outageProbGroup_strictMono_sigmaSq`, `outageProbNear_canonicalOptimal_lt_zero_of_ge`,
  `outageProbEdge_canonicalOptimal_lt_zero_of_ge`,
  `outageProbGroup_canonicalOptimal_lt_zero_of_ge`,
  `ergodicRateNear_canonicalOptimal_gt_zero_of_ge`,
  `ergodicRateEdge_canonicalOptimal_gt_zero_of_ge`,
  `ergodicRateGroup_canonicalOptimal_gt_zero_of_ge`,
  `ergodicSumRate_canonicalOptimal_gt_zero_of_ge`.

## Source correspondence
- Section III-A: invariance of NOMA group sum rate under SIC decoding order
  (`rateGroup_eq_rateEdgeFirst_add_rateNearSecond`).
- Section IV, Remark 7 & Section VI (Figure 2): QoS invariance on OP and ECR in radar-free slots
  `M ≤ i.val` (`outageProb*_canonicalOptimal_of_ge`, `ergodicRate*_canonicalOptimal_of_ge`) and
  strict OP decrease / ECR increase relative to slot `0`
  (`outageProb*_canonicalOptimal_lt_zero_of_ge`, `ergodicRate*_canonicalOptimal_gt_zero_of_ge`).
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ComplexOrder ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2201_01422

/-! ### 1. Reverse SIC Decoding Order Sum-Rate Invariance -/

section ReverseSIC

/-- Cell-edge user SINR when the cell-edge user is decoded first in SIC (treating the near user as
interference). -/
def sinrEdgeFirst {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ :=
  (α' k * pc * edgeGain H k) / (α k * pc * nearGain H k + sigmaSq R_T S i)

/-- Definitional unfolding of `sinrEdgeFirst`. -/
theorem sinrEdgeFirst_def {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) :
    sinrEdgeFirst α α' R_T S pc H k i =
      (α' k * pc * edgeGain H k) / (α k * pc * nearGain H k + sigmaSq R_T S i) := by rfl

/-- Post-SIC near-user SINR when the cell-edge user has already been decoded and subtracted. -/
def sinrNearSecond {N M L K : ℕ} (α : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ :=
  (α k * pc * nearGain H k) / sigmaSq R_T S i

/-- Definitional unfolding of `sinrNearSecond`. -/
theorem sinrNearSecond_def {N M L K : ℕ} (α : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) :
    sinrNearSecond α R_T S pc H k i = (α k * pc * nearGain H k) / sigmaSq R_T S i := by rfl

/-- Achievable rate of the cell-edge user under reverse SIC decoding order. -/
def rateEdgeFirst {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ :=
  Real.logb 2 (1 + sinrEdgeFirst α α' R_T S pc H k i)

/-- Definitional unfolding of `rateEdgeFirst`. -/
theorem rateEdgeFirst_def {N M L K : ℕ} (α α' : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) :
    rateEdgeFirst α α' R_T S pc H k i =
      Real.logb 2 (1 + sinrEdgeFirst α α' R_T S pc H k i) := by rfl

/-- Achievable rate of the near user when decoded second under reverse SIC decoding order. -/
def rateNearSecond {N M L K : ℕ} (α : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) : ℝ :=
  Real.logb 2 (1 + sinrNearSecond α R_T S pc H k i)

/-- Definitional unfolding of `rateNearSecond`. -/
theorem rateNearSecond_def {N M L K : ℕ} (α : Fin K → ℝ) (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ) (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K)
    (i : Fin L) :
    rateNearSecond α R_T S pc H k i = Real.logb 2 (1 + sinrNearSecond α R_T S pc H k i) := by rfl

/-- Reverse-order SIC SINR telescoping identity
`(1 + sinrEdgeFirst) * (1 + sinrNearSecond) = 1 + sinrGroup`. -/
theorem one_add_sinrGroup_eq_mul_reverse {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hpc : 0 ≤ pc) :
    (1 + sinrEdgeFirst α α' R_T S pc H k i) * (1 + sinrNearSecond α R_T S pc H k i) =
      1 + sinrGroup α α' R_T S pc H k i := by
  rcases eq_or_lt_of_le hpc with rfl | hpc_pos
  · simp [sinrEdgeFirst_def, sinrNearSecond_def, sinrGroup_def]
  · have hσ : 0 < sigmaSq R_T S i := sigmaSq_pos R_T S i
    have hden : 0 < α k * pc * nearGain H k + sigmaSq R_T S i := by
      linarith [mul_nonneg (mul_nonneg hα hpc_pos.le) (nearGain_nonneg H k)]
    have hinv_σ : pc⁻¹ * sigmaSq R_T S i ≠ 0 := mul_ne_zero (inv_ne_zero hpc_pos.ne') hσ.ne'
    rw [sinrEdgeFirst_def, sinrNearSecond_def, sinrGroup_def, one_add_div hden.ne',
      one_add_div hσ.ne', one_add_div hinv_σ, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hden.ne' hσ.ne') hinv_σ]
    have h1 : (α k * pc * nearGain H k + sigmaSq R_T S i + α' k * pc * edgeGain H k) *
        (pc⁻¹ * sigmaSq R_T S i) =
        (pc⁻¹ * sigmaSq R_T S i + (α k * nearGain H k + α' k * edgeGain H k)) *
          sigmaSq R_T S i := by
      calc _ = ((α k * nearGain H k + α' k * edgeGain H k) * (pc * pc⁻¹) +
                pc⁻¹ * sigmaSq R_T S i) * sigmaSq R_T S i := by ring
        _ = _ := by rw [mul_inv_cancel₀ hpc_pos.ne', mul_one]; ring
    calc _ = ((α k * pc * nearGain H k + sigmaSq R_T S i + α' k * pc * edgeGain H k) *
              (pc⁻¹ * sigmaSq R_T S i)) * (sigmaSq R_T S i + α k * pc * nearGain H k) := by ring
      _ = _ := by rw [h1]; ring

/-- Invariance of the NOMA user-pair sum rate under SIC decoding order:
`rateGroup = rateEdgeFirst + rateNearSecond = rateNear + rateEdge`. -/
theorem rateGroup_eq_rateEdgeFirst_add_rateNearSecond {N M L K : ℕ} (α α' : Fin K → ℝ)
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (pc : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) (i : Fin L)
    (hα : 0 ≤ α k) (hα' : 0 ≤ α' k) (hpc : 0 ≤ pc) :
    rateGroup α α' R_T S pc H k i =
      rateEdgeFirst α α' R_T S pc H k i + rateNearSecond α R_T S pc H k i := by
  have hσ := (sigmaSq_pos R_T S i).le
  have hedge_nn : 0 ≤ sinrEdgeFirst α α' R_T S pc H k i := div_nonneg
    (mul_nonneg (mul_nonneg hα' hpc) (edgeGain_nonneg H k))
    (add_nonneg (mul_nonneg (mul_nonneg hα hpc) (nearGain_nonneg H k)) hσ)
  have hnear_nn : 0 ≤ sinrNearSecond α R_T S pc H k i :=
    div_nonneg (mul_nonneg (mul_nonneg hα hpc) (nearGain_nonneg H k)) hσ
  rw [rateGroup_def, rateEdgeFirst_def, rateNearSecond_def,
    ← one_add_sinrGroup_eq_mul_reverse α α' R_T S pc H k i hα hpc,
    Real.logb_mul (by linarith) (by linarith)]

end ReverseSIC

/-! ### 2. QoS Invariance in Radar-Free Slots and Interference Monotonicity -/

section QoSInvariance

private lemma sinr_congr_sigmaSq {N M₁ M₂ L₁ L₂ K : ℕ} (α α' : Fin K → ℝ)
    {R₁ : Matrix (Fin M₁) (Fin M₁) ℂ} {S₁ : Matrix (Fin M₁) (Fin L₁) ℂ} {i₁ : Fin L₁}
    {R₂ : Matrix (Fin M₂) (Fin M₂) ℂ} {S₂ : Matrix (Fin M₂) (Fin L₂) ℂ} {i₂ : Fin L₂}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc : ℝ)
    (H : Matrix (Fin N) (Fin (2 * K)) ℂ) (k : Fin K) :
    sinrNear α α' R₁ S₁ pc H k i₁ = sinrNear α α' R₂ S₂ pc H k i₂ ∧
      sinrEdge α' R₁ S₁ pc H k i₁ = sinrEdge α' R₂ S₂ pc H k i₂ ∧
      sinrGroup α α' R₁ S₁ pc H k i₁ = sinrGroup α α' R₂ S₂ pc H k i₂ := by
  simp only [sinrNear_def, sinrEdge_def, sinrGroup_def, hσ, and_self]

/-- Near-user outage probability depends on `(R_T, S)` at slot `i` only through `sigmaSq` (when
`M, L` are fixed) and agrees across equal `sigmaSq` on the same `(M, L)` space. -/
theorem outageProbNear_congr_sigmaSq {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc rNear : ℝ) (k : Fin K) :
    outageProbNear N α α' R₁ S₁ pc rNear k i₁ = outageProbNear N α α' R₂ S₂ pc rNear k i₂ := by
  simp only [outageProbNear_def]
  congr 2; ext ω
  simp only [(sinr_congr_sigmaSq α α' hσ pc (channelMat ω.1) k).1]

/-- Cell-edge outage probability depends on `(R_T, S, i)` only through `sigmaSq`. -/
theorem outageProbEdge_congr_sigmaSq {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc rNear rEdge : ℝ) (k : Fin K) :
    outageProbEdge N α α' R₁ S₁ pc rNear rEdge k i₁ =
      outageProbEdge N α α' R₂ S₂ pc rNear rEdge k i₂ := by
  simp only [outageProbEdge_def]
  congr 2; ext ω
  obtain ⟨h1, h2, _⟩ := sinr_congr_sigmaSq α α' hσ pc (channelMat ω.1) k
  simp only [Set.mem_ofPred_eq, h1, h2]

/-- Group outage probability depends on `(R_T, S, i)` only through `sigmaSq`. -/
theorem outageProbGroup_congr_sigmaSq {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc rGroup : ℝ) (k : Fin K) :
    outageProbGroup N α α' R₁ S₁ pc rGroup k i₁ = outageProbGroup N α α' R₂ S₂ pc rGroup k i₂ := by
  simp only [outageProbGroup_def]
  congr 2; ext ω
  simp only [(sinr_congr_sigmaSq α α' hσ pc (channelMat ω.1) k).2.2]

/-- Near-user ergodic rate depends on `(R_T, S, i)` only through `sigmaSq`. -/
theorem ergodicRateNear_congr_sigmaSq {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc : ℝ) (k : Fin K) :
    ergodicRateNear N α α' R₁ S₁ pc k i₁ = ergodicRateNear N α α' R₂ S₂ pc k i₂ := by
  simp only [ergodicRateNear_def, rateNear_def]
  congr 1; ext ω; rw [(sinr_congr_sigmaSq α α' hσ pc (channelMat ω.1) k).1]

/-- Cell-edge ergodic rate depends on `(R_T, S, i)` only through `sigmaSq`. -/
theorem ergodicRateEdge_congr_sigmaSq {N M L K : ℕ} (α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc : ℝ) (k : Fin K) :
    ergodicRateEdge N α' R₁ S₁ pc k i₁ = ergodicRateEdge N α' R₂ S₂ pc k i₂ := by
  simp only [ergodicRateEdge_def, rateEdge_def]
  congr 1; ext ω; rw [(sinr_congr_sigmaSq (fun _ ↦ 0) α' hσ pc (channelMat ω.1) k).2.1]

/-- Group ergodic rate depends on `(R_T, S, i)` only through `sigmaSq`. -/
theorem ergodicRateGroup_congr_sigmaSq {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc : ℝ) (k : Fin K) :
    ergodicRateGroup N α α' R₁ S₁ pc k i₁ = ergodicRateGroup N α α' R₂ S₂ pc k i₂ := by
  simp only [ergodicRateGroup_def, rateGroup_def]
  congr 1; ext ω; rw [(sinr_congr_sigmaSq α α' hσ pc (channelMat ω.1) k).2.2]

/-- Uplink ergodic sum communication rate depends on `(R_T, S, i)` only through `sigmaSq`. -/
theorem ergodicSumRate_congr_sigmaSq {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ = sigmaSq R₂ S₂ i₂) (pc : ℝ) :
    ergodicSumRate N α α' R₁ S₁ pc i₁ = ergodicSumRate N α α' R₂ S₂ pc i₂ := by
  simp only [ergodicSumRate_def]
  exact Finset.sum_congr rfl fun k _ ↦ ergodicRateGroup_congr_sigmaSq α α' hσ pc k

private lemma sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge {M L : ℕ} (hML : M ≤ L)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps : ℝ) {i : Fin L} (hi : M ≤ i.val) :
    sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i =
      sigmaSq (0 : Matrix (Fin M) (Fin M) ℂ) (0 : Matrix (Fin M) (Fin L) ℂ) i := by
  rw [sigmaSq_canonicalOptimalWaveform, dite_eq_right (not_lt.mpr hi), add_zero]
  simp [sigmaSq_def]

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the near-user outage
probability equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem outageProbNear_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc rNear : ℝ) (k : Fin K)
    {i : Fin L} (hi : M ≤ i.val) :
    outageProbNear N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rNear k i =
      outageProbNear N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc rNear k i :=
  outageProbNear_congr_sigmaSq α α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc rNear k

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the cell-edge outage
probability equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem outageProbEdge_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc rNear rEdge : ℝ) (k : Fin K)
    {i : Fin L} (hi : M ≤ i.val) :
    outageProbEdge N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rNear rEdge k i =
      outageProbEdge N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc rNear rEdge k i :=
  outageProbEdge_congr_sigmaSq α α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc rNear rEdge k

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the group outage
probability equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem outageProbGroup_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc rGroup : ℝ) (k : Fin K)
    {i : Fin L} (hi : M ≤ i.val) :
    outageProbGroup N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rGroup k i =
      outageProbGroup N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc rGroup k i :=
  outageProbGroup_congr_sigmaSq α α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc rGroup k

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the near-user ergodic
communication rate equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem ergodicRateNear_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc : ℝ) (k : Fin K)
    {i : Fin L} (hi : M ≤ i.val) :
    ergodicRateNear N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc k i =
      ergodicRateNear N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc k i :=
  ergodicRateNear_congr_sigmaSq α α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc k

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the cell-edge ergodic
communication rate equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem ergodicRateEdge_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc : ℝ) (k : Fin K)
    {i : Fin L} (hi : M ≤ i.val) :
    ergodicRateEdge N α' R_T (canonicalOptimalWaveform hML hRT ps) pc k i =
      ergodicRateEdge N α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc k i :=
  ergodicRateEdge_congr_sigmaSq α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc k

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the group ergodic
communication rate equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem ergodicRateGroup_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc : ℝ) (k : Fin K)
    {i : Fin L} (hi : M ≤ i.val) :
    ergodicRateGroup N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc k i =
      ergodicRateGroup N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc k i :=
  ergodicRateGroup_congr_sigmaSq α α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc k

/-- In extra time slots `M ≤ i.val`, `canonicalOptimalWaveform` leaves the uplink ergodic sum rate
equal to its radar-free (`S = 0`) value, independent of `ps`. -/
theorem ergodicSumRate_canonicalOptimal_of_ge {N M L K : ℕ} (hML : M ≤ L) (α α' : Fin K → ℝ)
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef) (ps pc : ℝ)
    {i : Fin L} (hi : M ≤ i.val) :
    ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc i =
      ergodicSumRate N α α' (0 : Matrix (Fin M) (Fin M) ℂ)
        (0 : Matrix (Fin M) (Fin L) ℂ) pc i :=
  ergodicSumRate_congr_sigmaSq α α' (sigmaSq_canonicalOptimal_eq_sigmaSq_zero_of_ge hML hRT ps hi)
    pc

/-- Antitonicity of the uplink ergodic sum rate with respect to interference-plus-noise variance
`sigmaSq`. -/
theorem ergodicSumRate_le_of_sigmaSq_le {N M L K : ℕ} (α α' : Fin K → ℝ)
    {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ} {i₁ i₂ : Fin L}
    (hσ : sigmaSq R₁ S₁ i₁ ≤ sigmaSq R₂ S₂ i₂) {pc : ℝ}
    (hα : ∀ k, 0 ≤ α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 ≤ pc) :
    ergodicSumRate N α α' R₂ S₂ pc i₂ ≤ ergodicSumRate N α α' R₁ S₁ pc i₁ := by
  simp only [ergodicSumRate_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [ergodicRateGroup_def, ergodicRateGroup_def]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω ↦ ?_)
    (integrable_rateGroup α α' R₁ S₁ pc k i₁ (hα k) (hα' k) hpc)
    (Eventually.of_forall fun ω ↦ ?_)
  · dsimp only
    rw [rateGroup_def, sinrGroup_def]
    refine Real.logb_nonneg one_lt_two ?_
    have hnum : 0 ≤ α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k :=
      add_nonneg (mul_nonneg (hα k) (nearGain_nonneg _ _))
        (mul_nonneg (hα' k) (edgeGain_nonneg _ _))
    have hden : 0 ≤ pc⁻¹ * sigmaSq R₂ S₂ i₂ :=
      mul_nonneg (inv_nonneg.mpr hpc) (sigmaSq_pos R₂ S₂ i₂).le
    linarith [div_nonneg hnum hden]
  · dsimp only
    rw [rateGroup_def, rateGroup_def]
    rcases eq_or_lt_of_le hpc with rfl | hpc_pos
    · simp [sinrGroup_def]
    · have hnum : 0 ≤ α k * nearGain (channelMat ω.1) k + α' k * edgeGain (channelMat ω.1) k :=
        add_nonneg (mul_nonneg (hα k) (nearGain_nonneg _ _))
          (mul_nonneg (hα' k) (edgeGain_nonneg _ _))
      have hd1 : 0 < pc⁻¹ * sigmaSq R₁ S₁ i₁ := mul_pos (inv_pos.mpr hpc_pos) (sigmaSq_pos R₁ S₁ i₁)
      have hd2 : pc⁻¹ * sigmaSq R₁ S₁ i₁ ≤ pc⁻¹ * sigmaSq R₂ S₂ i₂ :=
        mul_le_mul_of_nonneg_left hσ (inv_nonneg.mpr hpc_pos.le)
      have hsinr : sinrGroup α α' R₂ S₂ pc (channelMat ω.1) k i₂ ≤
          sinrGroup α α' R₁ S₁ pc (channelMat ω.1) k i₁ := by
        rw [sinrGroup_def, sinrGroup_def]
        exact div_le_div_of_nonneg_left hnum hd1 hd2
      have hpos2 : 0 < 1 + sinrGroup α α' R₂ S₂ pc (channelMat ω.1) k i₂ := by
        rw [sinrGroup_def]
        linarith [div_nonneg hnum (hd1.le.trans hd2)]
      exact (Real.logb_le_logb one_lt_two hpos2 (by linarith)).mpr (by linarith)

private lemma ae_pos_gains_isac {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N) (pc : ℝ) (k : Fin K) :
    ∀ᵐ ω ∂isacMeasure N M L K pc,
      0 < nearGain (channelMat ω.1) k ∧ 0 < edgeGain (channelMat ω.1) k := by
  have hnear : ∀ᵐ ω ∂isacMeasure N M L K pc, 0 < nearGain (channelMat ω.1) k := by
    rw [ae_iff, (hasLaw_nearGain (N := N) (M := M) (L := L) hK hN pc k).measure_eq
      (p := fun x : ℝ ↦ ¬(0 < x)) (measurableSet_lt measurable_const measurable_id).compl]
    exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _)
  have hedge : ∀ᵐ ω ∂isacMeasure N M L K pc, 0 < edgeGain (channelMat ω.1) k :=
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_edgeGain hK hN pc k)
  exact hnear.and hedge

/-- Strict antitonicity of the near-user ergodic communication rate with respect to interference
variance `sigmaSq`. -/
theorem ergodicRateNear_strictAnti_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc : ℝ} {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) (hpc : 0 < pc) :
    ergodicRateNear N α α' R₂ S₂ pc k i₂ < ergodicRateNear N α α' R₁ S₁ pc k i₁ := by
  rw [ergodicRateNear_def, ergodicRateNear_def, ← sub_pos,
    ← integral_sub (integrable_rateNear α α' R₁ S₁ pc k i₁ hα.le hα' hpc.le)
      (integrable_rateNear α α' R₂ S₂ pc k i₂ hα.le hα' hpc.le)]
  have hle_all : ∀ ω : ISACSampleSpace N M L K,
      0 ≤ rateNear α α' R₁ S₁ pc (channelMat ω.1) k i₁ -
        rateNear α α' R₂ S₂ pc (channelMat ω.1) k i₂ := fun ω ↦ by
    rw [sub_nonneg, rateNear_def, rateNear_def, sinrNear_def, sinrNear_def]
    have hnum : 0 ≤ α k * pc * nearGain (channelMat ω.1) k :=
      mul_nonneg (mul_nonneg hα.le hpc.le) (nearGain_nonneg _ _)
    have hd1 : 0 < α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₁ S₁ i₁ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα' hpc.le) (edgeGain_nonneg _ _))
        (sigmaSq_pos R₁ S₁ i₁)
    have hd2 : α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₁ S₁ i₁ ≤
        α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₂ S₂ i₂ := by linarith
    have hs := div_le_div_of_nonneg_left hnum hd1 hd2
    have hpos : 0 < 1 + (α k * pc * nearGain (channelMat ω.1) k) /
        (α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₂ S₂ i₂) := by
      linarith [div_nonneg hnum (hd1.le.trans hd2)]
    exact (Real.logb_le_logb one_lt_two hpos (by linarith)).mpr (by linarith)
  have hae_pos : ∀ᵐ ω ∂isacMeasure N M L K pc,
      0 < rateNear α α' R₁ S₁ pc (channelMat ω.1) k i₁ -
        rateNear α α' R₂ S₂ pc (channelMat ω.1) k i₂ := by
    filter_upwards [ae_pos_gains_isac (M := M) (L := L) hK hN pc k] with ω ⟨hnear, _⟩
    rw [sub_pos, rateNear_def, rateNear_def, sinrNear_def, sinrNear_def]
    have hnum : 0 < α k * pc * nearGain (channelMat ω.1) k := mul_pos (mul_pos hα hpc) hnear
    have hd1 : 0 < α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₁ S₁ i₁ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα' hpc.le) (edgeGain_nonneg _ _))
        (sigmaSq_pos R₁ S₁ i₁)
    have hd2 : α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₁ S₁ i₁ <
        α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₂ S₂ i₂ := by linarith
    have hs := div_lt_div_of_pos_left hnum hd1 hd2
    have hσ₂ : 0 < sigmaSq R₂ S₂ i₂ := sigmaSq_pos R₂ S₂ i₂
    have hedge_nn : 0 ≤ edgeGain (channelMat ω.1) k := edgeGain_nonneg _ _
    have hpos : 0 < 1 + (α k * pc * nearGain (channelMat ω.1) k) /
        (α' k * pc * edgeGain (channelMat ω.1) k + sigmaSq R₂ S₂ i₂) := by positivity
    exact Real.logb_lt_logb one_lt_two hpos (by linarith)
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hle_all)
    ((integrable_rateNear α α' R₁ S₁ pc k i₁ hα.le hα' hpc.le).sub
      (integrable_rateNear α α' R₂ S₂ pc k i₂ hα.le hα' hpc.le))]
  have hsupp : Function.support (fun ω : ISACSampleSpace N M L K ↦
      rateNear α α' R₁ S₁ pc (channelMat ω.1) k i₁ -
        rateNear α α' R₂ S₂ pc (channelMat ω.1) k i₂) =ᵐ[isacMeasure N M L K pc] univ := by
    filter_upwards [hae_pos] with ω hω; simp [Function.mem_support, hω.ne']
  rw [measure_congr hsupp, measure_univ]; exact zero_lt_one

/-- Strict antitonicity of the cell-edge ergodic communication rate with respect to interference
variance `sigmaSq`. -/
theorem ergodicRateEdge_strictAnti_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc : ℝ} {k : Fin K}
    (hα' : 0 < α' k) (hpc : 0 < pc) :
    ergodicRateEdge N α' R₂ S₂ pc k i₂ < ergodicRateEdge N α' R₁ S₁ pc k i₁ := by
  rw [ergodicRateEdge_def, ergodicRateEdge_def, ← sub_pos,
    ← integral_sub (integrable_rateEdge α' R₁ S₁ pc k i₁ hα'.le hpc.le)
      (integrable_rateEdge α' R₂ S₂ pc k i₂ hα'.le hpc.le)]
  have hle_all : ∀ ω : ISACSampleSpace N M L K,
      0 ≤ rateEdge α' R₁ S₁ pc (channelMat ω.1) k i₁ -
        rateEdge α' R₂ S₂ pc (channelMat ω.1) k i₂ := fun ω ↦ by
    rw [sub_nonneg, rateEdge_def, rateEdge_def, sinrEdge_def, sinrEdge_def]
    have hnum : 0 ≤ α' k * pc * edgeGain (channelMat ω.1) k :=
      mul_nonneg (mul_nonneg hα'.le hpc.le) (edgeGain_nonneg _ _)
    have hs := div_le_div_of_nonneg_left hnum (sigmaSq_pos R₁ S₁ i₁) hσ.le
    have hpos : 0 < 1 + (α' k * pc * edgeGain (channelMat ω.1) k) / sigmaSq R₂ S₂ i₂ := by
      linarith [div_nonneg hnum (sigmaSq_pos R₂ S₂ i₂).le]
    exact (Real.logb_le_logb one_lt_two hpos (by linarith)).mpr (by linarith)
  have hae_pos : ∀ᵐ ω ∂isacMeasure N M L K pc,
      0 < rateEdge α' R₁ S₁ pc (channelMat ω.1) k i₁ -
        rateEdge α' R₂ S₂ pc (channelMat ω.1) k i₂ := by
    filter_upwards [ae_pos_gains_isac (M := M) (L := L) hK hN pc k] with ω ⟨_, hedge⟩
    rw [sub_pos, rateEdge_def, rateEdge_def, sinrEdge_def, sinrEdge_def]
    have hnum : 0 < α' k * pc * edgeGain (channelMat ω.1) k := mul_pos (mul_pos hα' hpc) hedge
    have hs := div_lt_div_of_pos_left hnum (sigmaSq_pos R₁ S₁ i₁) hσ
    have hσ₂ : 0 < sigmaSq R₂ S₂ i₂ := sigmaSq_pos R₂ S₂ i₂
    have hpos : 0 < 1 + (α' k * pc * edgeGain (channelMat ω.1) k) / sigmaSq R₂ S₂ i₂ := by
      positivity
    exact Real.logb_lt_logb one_lt_two hpos (by linarith)
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hle_all)
    ((integrable_rateEdge α' R₁ S₁ pc k i₁ hα'.le hpc.le).sub
      (integrable_rateEdge α' R₂ S₂ pc k i₂ hα'.le hpc.le))]
  have hsupp : Function.support (fun ω : ISACSampleSpace N M L K ↦
      rateEdge α' R₁ S₁ pc (channelMat ω.1) k i₁ -
        rateEdge α' R₂ S₂ pc (channelMat ω.1) k i₂) =ᵐ[isacMeasure N M L K pc] univ := by
    filter_upwards [hae_pos] with ω hω; simp [Function.mem_support, hω.ne']
  rw [measure_congr hsupp, measure_univ]; exact zero_lt_one

/-- Strict antitonicity of the group ergodic communication rate with respect to interference
variance `sigmaSq`. -/
theorem ergodicRateGroup_strictAnti_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc : ℝ} {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) (hpc : 0 < pc) :
    ergodicRateGroup N α α' R₂ S₂ pc k i₂ < ergodicRateGroup N α α' R₁ S₁ pc k i₁ := by
  rw [ergodicRateGroup_eq_add α α' R₂ S₂ pc k i₂ hα.le hα' hpc.le,
    ergodicRateGroup_eq_add α α' R₁ S₁ pc k i₁ hα.le hα' hpc.le]
  have hnear := ergodicRateNear_strictAnti_sigmaSq (N := N) hK hN α α' hσ hα hα' hpc
  rcases eq_or_lt_of_le hα' with h0 | hpos
  · rw [ergodicRateEdge_eq_zero_of_zero α' R₂ S₂ pc k i₂ h0.symm,
      ergodicRateEdge_eq_zero_of_zero α' R₁ S₁ pc k i₁ h0.symm, add_zero, add_zero]
    exact hnear
  · exact add_lt_add hnear (ergodicRateEdge_strictAnti_sigmaSq hK hN α' hσ hpos hpc)

/-- Strict antitonicity of the uplink ergodic sum rate with respect to interference variance
`sigmaSq`. -/
theorem ergodicSumRate_strictAnti_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc : ℝ}
    (hα : ∀ k, 0 < α k) (hα' : ∀ k, 0 ≤ α' k) (hpc : 0 < pc) :
    ergodicSumRate N α α' R₂ S₂ pc i₂ < ergodicSumRate N α α' R₁ S₁ pc i₁ := by
  rw [ergodicSumRate_def, ergodicSumRate_def]
  exact Finset.sum_lt_sum
    (fun k _ ↦ (ergodicRateGroup_strictAnti_sigmaSq hK hN α α' hσ (hα k) (hα' k) hpc).le)
    ⟨⟨0, hK⟩, Finset.mem_univ _,
      ergodicRateGroup_strictAnti_sigmaSq hK hN α α' hσ (hα ⟨0, hK⟩) (hα' ⟨0, hK⟩) hpc⟩

private lemma ae_pos_prod_gamma_exp (N K : ℕ) :
    ∀ᵐ z ∂(gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1),
      z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
  have ha : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have _ := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have h1 := MeasureTheory.measurePreserving_fst (μ := gammaMeasure (antennaExcessSucc N K : ℝ) 1)
    (ν := expMeasure (1 : ℝ))
  have h2 := MeasureTheory.measurePreserving_snd (μ := gammaMeasure (antennaExcessSucc N K : ℝ) 1)
    (ν := expMeasure (1 : ℝ))
  exact (h1.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_gammaMeasure _ _)).and
    (h2.quasiMeasurePreserving.ae (TauCeti.Probability.ae_pos_expMeasure _))

private lemma measureReal_prod_gamma_exp_pos_of_open_nonempty {N K : ℕ} {U : Set (ℝ × ℝ)}
    (hU_open : IsOpen U) (hU_sub : U ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (hU_ne : U.Nonempty) :
    0 < ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real U := by
  open TauCeti TauCeti.Probability in
  have ha : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := hU_ne
  obtain ⟨u, v, hu_open, hx₀_u, hv_open, hy₀_v, huv_sub⟩ :=
    mem_nhds_prod_iff'.mp (hU_open.mem_nhds hxy₀)
  obtain ⟨a₁, b₁, hab₁, hIoo₁⟩ :=
    (hu_open.inter isOpen_Ioi).exists_Ioo_subset ⟨x₀, hx₀_u, (hU_sub hxy₀).1⟩
  obtain ⟨a₂, b₂, hab₂, hIoo₂⟩ :=
    (hv_open.inter isOpen_Ioi).exists_Ioo_subset ⟨y₀, hy₀_v, (hU_sub hxy₀).2⟩
  have ha₁_nn : 0 ≤ a₁ := le_of_not_gt fun hneg ↦ by
    have hm : (a₁ + min 0 b₁) / 2 ∈ Set.Ioo a₁ b₁ := ⟨by linarith [lt_min hneg hab₁],
      by linarith [min_le_right (0 : ℝ) b₁]⟩
    have hpos : (0 : ℝ) < (a₁ + min 0 b₁) / 2 := (hIoo₁ hm).2
    linarith [min_le_left (0 : ℝ) b₁]
  have ha₂_nn : 0 ≤ a₂ := le_of_not_gt fun hneg ↦ by
    have hm : (a₂ + min 0 b₂) / 2 ∈ Set.Ioo a₂ b₂ := ⟨by linarith [lt_min hneg hab₂],
      by linarith [min_le_right (0 : ℝ) b₂]⟩
    have hpos : (0 : ℝ) < (a₂ + min 0 b₂) / 2 := (hIoo₂ hm).2
    linarith [min_le_left (0 : ℝ) b₂]
  have hrect_sub : Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ ⊆ U := fun z hz ↦
    huv_sub ⟨(hIoo₁ hz.1).1, (hIoo₂ hz.2).1⟩
  have hgam_pos : 0 < (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real (Set.Ioo a₁ b₁) := by
    have hsing : (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real {b₁} = 0 := by
      simp [measureReal_def]
    have hunion : Set.Ioo a₁ b₁ ∪ {b₁} = Set.Ioc a₁ b₁ := by
      ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.le⟩) (fun h2 ↦ ⟨h2 ▸ hab₁, h2.le⟩),
        fun h ↦ (eq_or_lt_of_le h.2).elim Or.inr (fun hlt ↦ Or.inl ⟨h.1, hlt⟩)⟩
    have hIoc := measureReal_Ioc_gammaMeasure ha zero_lt_one (x := b₁) hab₁.le
    have hdisj₁ : Disjoint (Set.Ioo a₁ b₁) {b₁} :=
      Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl b₁ h.2
    have hadd₁ : (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real (Set.Ioo a₁ b₁ ∪ {b₁}) =
        (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real (Set.Ioo a₁ b₁) +
          (gammaMeasure (antennaExcessSucc N K : ℝ) 1).real {b₁} :=
      measureReal_union hdisj₁ (measurableSet_singleton b₁)
    rw [← hunion, hadd₁, hsing, add_zero, one_mul, one_mul] at hIoc
    rw [hIoc, sub_pos]
    exact strictMonoOn_regularizedGamma ha ha₁_nn (ha₁_nn.trans hab₁.le) hab₁
  have hexp_pos : 0 < (expMeasure 1).real (Set.Ioo a₂ b₂) := by
    have hsing : (expMeasure 1).real {b₂} = 0 := by simp [measureReal_def]
    have hunion : Set.Ioo a₂ b₂ ∪ {b₂} = Set.Ioi a₂ \ Set.Ioi b₂ := by
      ext t; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_sdiff,
        Set.mem_Ioi, not_lt]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.le⟩) (fun h2 ↦ ⟨h2 ▸ hab₂, h2.le⟩),
        fun h ↦ (eq_or_lt_of_le h.2).elim Or.inr (fun hlt ↦ Or.inl ⟨h.1, hlt⟩)⟩
    have hsplit : Set.Ioi b₂ ∪ (Set.Ioi a₂ \ Set.Ioi b₂) = Set.Ioi a₂ :=
      union_sdiff_cancel (Ioi_subset_Ioi hab₂.le)
    have hsum := measureReal_union (μ := expMeasure 1) (s₁ := Set.Ioi b₂)
      (s₂ := Set.Ioi a₂ \ Set.Ioi b₂) disjoint_sdiff_self_right
      (measurableSet_Ioi.diff measurableSet_Ioi)
    have hdisj₂ : Disjoint (Set.Ioo a₂ b₂) {b₂} :=
      Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl b₂ h.2
    have hadd₂ : (expMeasure 1).real (Set.Ioo a₂ b₂ ∪ {b₂}) =
        (expMeasure 1).real (Set.Ioo a₂ b₂) + (expMeasure 1).real {b₂} :=
      measureReal_union hdisj₂ (measurableSet_singleton b₂)
    rw [hsplit, measureReal_Ioi_expMeasure zero_lt_one a₂,
      measureReal_Ioi_expMeasure zero_lt_one b₂, ite_eq_left ha₂_nn,
      ite_eq_left (ha₂_nn.trans hab₂.le), one_mul, one_mul, ← hunion, hadd₂, hsing, add_zero]
      at hsum
    have hlt : Real.exp (-b₂) < Real.exp (-a₂) := Real.exp_lt_exp.mpr (neg_lt_neg hab₂)
    linarith
  have hprod_pos : 0 < ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real
      (Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂) := by
    rw [measureReal_prod_prod]; exact mul_pos hgam_pos hexp_pos
  exact hprod_pos.trans_le (measureReal_mono hrect_sub)

/-- Strict monotonicity of the near-user outage probability with respect to interference variance
`sigmaSq` when `0 < rNear`. -/
theorem outageProbNear_strictMono_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc rNear : ℝ} {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) (hpc : 0 < pc) (hr : 0 < rNear) :
    outageProbNear N α α' R₁ S₁ pc rNear k i₁ < outageProbNear N α α' R₂ S₂ pc rNear k i₂ := by
  let σ₁ := sigmaSq R₁ S₁ i₁; let σ₂ := sigmaSq R₂ S₂ i₂; let γ := targetSINR rNear
  have hσ₁ : 0 < σ₁ := sigmaSq_pos R₁ S₁ i₁
  have hσ₂ : 0 < σ₂ := sigmaSq_pos R₂ S₂ i₂
  have hγ : 0 < γ := targetSINR_pos hr
  have hpair₁ := (indepFun_nearGain_edgeGain (N := N) (M := M) (L := L) hK hN pc k).hasLaw_prod
    (hasLaw_nearGain hK hN pc k) (hasLaw_edgeGain hK hN pc k)
  let A₁ : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    (α k * pc * z.1) / (α' k * pc * z.2 + σ₁) < γ}
  let A₂ : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    (α k * pc * z.1) / (α' k * pc * z.2 + σ₂) < γ}
  have hmeas_q (σ : ℝ) : Measurable (fun z : ℝ × ℝ ↦ (α k * pc * z.1) / (α' k * pc * z.2 + σ)) :=
    (measurable_const.mul measurable_fst).div
      ((measurable_const.mul measurable_snd).add measurable_const)
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_Ioi.prod measurableSet_Ioi).inter
      (measurableSet_lt (hmeas_q σ₁) measurable_const)
  have hA₂_meas : MeasurableSet A₂ :=
    (measurableSet_Ioi.prod measurableSet_Ioi).inter
      (measurableSet_lt (hmeas_q σ₂) measurable_const)
  have hae_Ioi : ∀ᵐ z ∂(gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1),
      z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ae_pos_prod_gamma_exp N K
  have heq₁ : outageProbNear N α α' R₁ S₁ pc rNear k i₁ =
      ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real A₁ := by
    let B₁ : Set (ℝ × ℝ) := {z | (α k * pc * z.1) / (α' k * pc * z.2 + σ₁) < γ}
    have hB₁_meas : MeasurableSet B₁ := measurableSet_lt (hmeas_q σ₁) measurable_const
    rw [outageProbNear_def, show {ω : ISACSampleSpace N M L K |
        sinrNear α α' R₁ S₁ pc (channelMat ω.1) k i₁ < targetSINR rNear} =
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ B₁} by
        ext ω; simp [B₁, σ₁, γ, sinrNear_def],
      hpair₁.measureReal_eq (p := fun z ↦ z ∈ B₁) hB₁_meas]
    simp only [measureReal_def]
    congr 1; refine measure_congr ?_
    filter_upwards [hae_Ioi] with z hz; exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have heq₂ : outageProbNear N α α' R₂ S₂ pc rNear k i₂ =
      ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real A₂ := by
    let B₂ : Set (ℝ × ℝ) := {z | (α k * pc * z.1) / (α' k * pc * z.2 + σ₂) < γ}
    have hB₂_meas : MeasurableSet B₂ := measurableSet_lt (hmeas_q σ₂) measurable_const
    rw [outageProbNear_def, show {ω : ISACSampleSpace N M L K |
        sinrNear α α' R₂ S₂ pc (channelMat ω.1) k i₂ < targetSINR rNear} =
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ B₂} by
        ext ω; simp [B₂, σ₂, γ, sinrNear_def],
      hpair₁.measureReal_eq (p := fun z ↦ z ∈ B₂) hB₂_meas]
    simp only [measureReal_def]
    congr 1; refine measure_congr ?_
    filter_upwards [hae_Ioi] with z hz; exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have hsub : A₁ ⊆ A₂ := fun z ⟨hz, hlt⟩ ↦ ⟨hz, by
    have hnum : 0 < α k * pc * z.1 := mul_pos (mul_pos hα hpc) hz.1
    have hd1 : 0 < α' k * pc * z.2 + σ₁ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα' hpc.le) hz.2.le) hσ₁
    exact (div_lt_div_of_pos_left hnum hd1 (by linarith [hσ])).trans hlt⟩
  let U : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    γ * (α' k * pc * z.2 + σ₁) < α k * pc * z.1 ∧
    α k * pc * z.1 < γ * (α' k * pc * z.2 + σ₂)}
  have hU_sub_diff : U ⊆ A₂ \ A₁ := fun z ⟨hz, h1, h2⟩ ↦ by
    have hd1 : 0 < α' k * pc * z.2 + σ₁ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα' hpc.le) hz.2.le) hσ₁
    have hd2 : 0 < α' k * pc * z.2 + σ₂ :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα' hpc.le) hz.2.le) hσ₂
    exact ⟨⟨hz, (div_lt_iff₀ hd2).mpr h2⟩,
      fun hA₁ ↦ not_lt_of_ge ((div_lt_iff₀ hd1).mp hA₁.2).le h1⟩
  have hU_open : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).inter
    ((isOpen_lt (continuous_const.mul ((continuous_const.mul continuous_snd).add continuous_const))
      (continuous_const.mul continuous_fst)).inter
      (isOpen_lt (continuous_const.mul continuous_fst)
        (continuous_const.mul ((continuous_const.mul continuous_snd).add continuous_const))))
  have hU_ne : U.Nonempty := by
    let y₀ : ℝ := 1
    let x₀ : ℝ := (γ * (α' k * pc * y₀ + (σ₁ + σ₂) / 2)) / (α k * pc)
    have hαpc : 0 < α k * pc := mul_pos hα hpc
    have hx₀_pos : 0 < x₀ := div_pos (mul_pos hγ (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hα' hpc.le) zero_le_one) (by linarith))) hαpc
    refine ⟨(x₀, y₀), ⟨hx₀_pos, zero_lt_one⟩, ?_, ?_⟩ <;>
    · dsimp only [x₀, y₀]; rw [mul_div_cancel₀ _ hαpc.ne']; nlinarith
  have ha : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hU_pos := measureReal_prod_gamma_exp_pos_of_open_nonempty (N := N) (K := K)
    hU_open (fun z hz ↦ hz.1) hU_ne
  have hdiff_pos : 0 < ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real
      (A₂ \ A₁) := hU_pos.trans_le (measureReal_mono hU_sub_diff)
  have hunion := measureReal_union
    (μ := (gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1))
    (s₁ := A₁) (s₂ := A₂ \ A₁) disjoint_sdiff_self_right (hA₂_meas.diff hA₁_meas)
  rw [union_sdiff_cancel hsub] at hunion
  rw [heq₁, heq₂]; linarith

/-- Strict monotonicity of the cell-edge outage probability with respect to interference variance
`sigmaSq` when `0 < α' k` and at least one target rate is positive (`0 < rNear ∨ 0 < rEdge`). -/
theorem outageProbEdge_strictMono_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc rNear rEdge : ℝ} {k : Fin K}
    (hα : 0 < α k) (hα' : 0 < α' k) (hpc : 0 < pc) (hrNear : 0 ≤ rNear) (hrEdge : 0 ≤ rEdge)
    (hr_pos : 0 < rNear ∨ 0 < rEdge) :
    outageProbEdge N α α' R₁ S₁ pc rNear rEdge k i₁ <
      outageProbEdge N α α' R₂ S₂ pc rNear rEdge k i₂ := by
  let σ₁ := sigmaSq R₁ S₁ i₁; let σ₂ := sigmaSq R₂ S₂ i₂
  let γ := targetSINR rNear; let γ' := targetSINR rEdge
  have hσ₁ : 0 < σ₁ := sigmaSq_pos R₁ S₁ i₁
  have hσ₂ : 0 < σ₂ := sigmaSq_pos R₂ S₂ i₂
  have hpair := (indepFun_nearGain_edgeGain (N := N) (M := M) (L := L) hK hN pc k).hasLaw_prod
    (hasLaw_nearGain hK hN pc k) (hasLaw_edgeGain hK hN pc k)
  let G₁ : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    γ < (α k * pc * z.1) / (α' k * pc * z.2 + σ₁) ∧ γ' < (α' k * pc * z.2) / σ₁}
  let G₂ : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    γ < (α k * pc * z.1) / (α' k * pc * z.2 + σ₂) ∧ γ' < (α' k * pc * z.2) / σ₂}
  have hmeas_n (σ : ℝ) : Measurable (fun z : ℝ × ℝ ↦ (α k * pc * z.1) / (α' k * pc * z.2 + σ)) :=
    (measurable_const.mul measurable_fst).div
      ((measurable_const.mul measurable_snd).add measurable_const)
  have hmeas_e (σ : ℝ) : Measurable (fun z : ℝ × ℝ ↦ (α' k * pc * z.2) / σ) :=
    (measurable_const.mul measurable_snd).div measurable_const
  have hG₁_meas : MeasurableSet G₁ := (measurableSet_Ioi.prod measurableSet_Ioi).inter
    ((measurableSet_lt measurable_const (hmeas_n σ₁)).inter
      (measurableSet_lt measurable_const (hmeas_e σ₁)))
  have hG₂_meas : MeasurableSet G₂ := (measurableSet_Ioi.prod measurableSet_Ioi).inter
    ((measurableSet_lt measurable_const (hmeas_n σ₂)).inter
      (measurableSet_lt measurable_const (hmeas_e σ₂)))
  have hae_Ioi : ∀ᵐ z ∂(gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1),
      z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ae_pos_prod_gamma_exp N K
  have heq₁ : outageProbEdge N α α' R₁ S₁ pc rNear rEdge k i₁ =
      1 - ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real G₁ := by
    let B₁ : Set (ℝ × ℝ) := {z | γ < (α k * pc * z.1) / (α' k * pc * z.2 + σ₁) ∧
      γ' < (α' k * pc * z.2) / σ₁}
    have hB₁_meas : MeasurableSet B₁ := (measurableSet_lt measurable_const (hmeas_n σ₁)).inter
      (measurableSet_lt measurable_const (hmeas_e σ₁))
    rw [outageProbEdge_def, show {ω : ISACSampleSpace N M L K |
        targetSINR rNear < sinrNear α α' R₁ S₁ pc (channelMat ω.1) k i₁ ∧
          targetSINR rEdge < sinrEdge α' R₁ S₁ pc (channelMat ω.1) k i₁} =
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ B₁} by
        ext ω; simp [B₁, σ₁, γ, γ', sinrNear_def, sinrEdge_def],
      hpair.measureReal_eq (p := fun z ↦ z ∈ B₁) hB₁_meas]
    congr 1; simp only [measureReal_def]; congr 1; refine measure_congr ?_
    filter_upwards [hae_Ioi] with z hz; exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have heq₂ : outageProbEdge N α α' R₂ S₂ pc rNear rEdge k i₂ =
      1 - ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real G₂ := by
    let B₂ : Set (ℝ × ℝ) := {z | γ < (α k * pc * z.1) / (α' k * pc * z.2 + σ₂) ∧
      γ' < (α' k * pc * z.2) / σ₂}
    have hB₂_meas : MeasurableSet B₂ := (measurableSet_lt measurable_const (hmeas_n σ₂)).inter
      (measurableSet_lt measurable_const (hmeas_e σ₂))
    rw [outageProbEdge_def, show {ω : ISACSampleSpace N M L K |
        targetSINR rNear < sinrNear α α' R₂ S₂ pc (channelMat ω.1) k i₂ ∧
          targetSINR rEdge < sinrEdge α' R₂ S₂ pc (channelMat ω.1) k i₂} =
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ B₂} by
        ext ω; simp [B₂, σ₂, γ, γ', sinrNear_def, sinrEdge_def],
      hpair.measureReal_eq (p := fun z ↦ z ∈ B₂) hB₂_meas]
    congr 1; simp only [measureReal_def]; congr 1; refine measure_congr ?_
    filter_upwards [hae_Ioi] with z hz; exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have hsub : G₂ ⊆ G₁ := fun z ⟨hz, hn, he⟩ ↦ ⟨hz,
    hn.trans (div_lt_div_of_pos_left (mul_pos (mul_pos hα hpc) hz.1)
      (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα'.le hpc.le) hz.2.le) hσ₁)
      (by linarith [hσ])),
    he.trans (div_lt_div_of_pos_left (mul_pos (mul_pos hα' hpc) hz.2) hσ₁ hσ)⟩
  have ha : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hdiff_pos : 0 < ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real
      (G₁ \ G₂) := by
    rcases hr_pos with hrN | hrE
    · have hγ_pos : 0 < γ := targetSINR_pos hrN
      have hγ'_nn : 0 ≤ γ' := targetSINR_nonneg hrEdge
      let U : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
        γ' * σ₂ < α' k * pc * z.2 ∧
        γ * (α' k * pc * z.2 + σ₁) < α k * pc * z.1 ∧
        α k * pc * z.1 < γ * (α' k * pc * z.2 + σ₂)}
      have hU_sub : U ⊆ G₁ \ G₂ := fun z ⟨hz, hy, hx1, hx2⟩ ↦ by
        have hd1 : 0 < α' k * pc * z.2 + σ₁ :=
          add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα'.le hpc.le) hz.2.le) hσ₁
        have hd2 : 0 < α' k * pc * z.2 + σ₂ :=
          add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα'.le hpc.le) hz.2.le) hσ₂
        have hy1 : γ' < (α' k * pc * z.2) / σ₁ := (lt_div_iff₀ hσ₁).mpr
          ((mul_le_mul_of_nonneg_left hσ.le hγ'_nn).trans_lt hy)
        exact ⟨⟨hz, (lt_div_iff₀ hd1).mpr hx1, hy1⟩,
          fun h2 ↦ not_lt_of_ge ((lt_div_iff₀ hd2).mp h2.2.1).le hx2⟩
      have hU_open : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).inter
        ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
          ((isOpen_lt
            (continuous_const.mul ((continuous_const.mul continuous_snd).add continuous_const))
            (continuous_const.mul continuous_fst)).inter
            (isOpen_lt (continuous_const.mul continuous_fst)
              (continuous_const.mul ((continuous_const.mul continuous_snd).add continuous_const)))))
      have hU_ne : U.Nonempty := by
        let y₀ : ℝ := (γ' * σ₂ + 1) / (α' k * pc)
        let x₀ : ℝ := (γ * (α' k * pc * y₀ + (σ₁ + σ₂) / 2)) / (α k * pc)
        have hα'pc : 0 < α' k * pc := mul_pos hα' hpc
        have hαpc : 0 < α k * pc := mul_pos hα hpc
        have hy₀_pos : 0 < y₀ := div_pos (by positivity) hα'pc
        have hx₀_pos : 0 < x₀ := div_pos (mul_pos hγ_pos (by positivity)) hαpc
        refine ⟨(x₀, y₀), ⟨hx₀_pos, hy₀_pos⟩, ?_, ?_, ?_⟩
        · dsimp only [y₀]; rw [mul_div_cancel₀ _ hα'pc.ne']; linarith
        · dsimp only [x₀]; rw [mul_div_cancel₀ _ hαpc.ne']; nlinarith
        · dsimp only [x₀]; rw [mul_div_cancel₀ _ hαpc.ne']; nlinarith
      exact (measureReal_prod_gamma_exp_pos_of_open_nonempty (N := N) (K := K)
        hU_open (fun z hz ↦ hz.1) hU_ne).trans_le (measureReal_mono hU_sub)
    · have hγ'_pos : 0 < γ' := targetSINR_pos hrE
      have hγ_nn : 0 ≤ γ := targetSINR_nonneg hrNear
      let U : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
        γ' * σ₁ < α' k * pc * z.2 ∧ α' k * pc * z.2 < γ' * σ₂ ∧
        γ * (α' k * pc * z.2 + σ₂) < α k * pc * z.1}
      have hU_sub : U ⊆ G₁ \ G₂ := fun z ⟨hz, hy1, hy2, hx⟩ ↦ by
        have hd1 : 0 < α' k * pc * z.2 + σ₁ :=
          add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hα'.le hpc.le) hz.2.le) hσ₁
        have hx1 : γ * (α' k * pc * z.2 + σ₁) < α k * pc * z.1 :=
          (mul_le_mul_of_nonneg_left (by linarith [hσ]) hγ_nn).trans_lt hx
        exact ⟨⟨hz, (lt_div_iff₀ hd1).mpr hx1, (lt_div_iff₀ hσ₁).mpr hy1⟩,
          fun h2 ↦ not_lt_of_ge ((lt_div_iff₀ hσ₂).mp h2.2.2).le hy2⟩
      have hU_open : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).inter
        ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
          ((isOpen_lt (continuous_const.mul continuous_snd) continuous_const).inter
            (isOpen_lt
              (continuous_const.mul ((continuous_const.mul continuous_snd).add continuous_const))
              (continuous_const.mul continuous_fst))))
      have hU_ne : U.Nonempty := by
        let y₀ : ℝ := (γ' * ((σ₁ + σ₂) / 2)) / (α' k * pc)
        let x₀ : ℝ := (γ * (α' k * pc * y₀ + σ₂) + 1) / (α k * pc)
        have hα'pc : 0 < α' k * pc := mul_pos hα' hpc
        have hαpc : 0 < α k * pc := mul_pos hα hpc
        have hy₀_pos : 0 < y₀ := div_pos (mul_pos hγ'_pos (by linarith)) hα'pc
        have hx₀_pos : 0 < x₀ := div_pos (by positivity) hαpc
        refine ⟨(x₀, y₀), ⟨hx₀_pos, hy₀_pos⟩, ?_, ?_, ?_⟩
        · dsimp only [y₀]; rw [mul_div_cancel₀ _ hα'pc.ne']; nlinarith
        · dsimp only [y₀]; rw [mul_div_cancel₀ _ hα'pc.ne']; nlinarith
        · dsimp only [x₀]; rw [mul_div_cancel₀ _ hαpc.ne']; linarith
      exact (measureReal_prod_gamma_exp_pos_of_open_nonempty (N := N) (K := K)
        hU_open (fun z hz ↦ hz.1) hU_ne).trans_le (measureReal_mono hU_sub)
  have hunion := measureReal_union
    (μ := (gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1))
    (s₁ := G₂) (s₂ := G₁ \ G₂) disjoint_sdiff_self_right (hG₁_meas.diff hG₂_meas)
  rw [union_sdiff_cancel hsub] at hunion
  rw [heq₁, heq₂]; linarith

/-- Strict monotonicity of the group outage probability with respect to interference variance
`sigmaSq` when `0 < rGroup`. -/
theorem outageProbGroup_strictMono_sigmaSq {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (α α' : Fin K → ℝ) {R₁ R₂ : Matrix (Fin M) (Fin M) ℂ} {S₁ S₂ : Matrix (Fin M) (Fin L) ℂ}
    {i₁ i₂ : Fin L} (hσ : sigmaSq R₁ S₁ i₁ < sigmaSq R₂ S₂ i₂) {pc rGroup : ℝ} {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) (hpc : 0 < pc) (hr : 0 < rGroup) :
    outageProbGroup N α α' R₁ S₁ pc rGroup k i₁ < outageProbGroup N α α' R₂ S₂ pc rGroup k i₂ := by
  let σ₁ := sigmaSq R₁ S₁ i₁; let σ₂ := sigmaSq R₂ S₂ i₂; let γ := targetSINR rGroup
  have hσ₁ : 0 < σ₁ := sigmaSq_pos R₁ S₁ i₁
  have hσ₂ : 0 < σ₂ := sigmaSq_pos R₂ S₂ i₂
  have hγ : 0 < γ := targetSINR_pos hr
  have hpair := (indepFun_nearGain_edgeGain (N := N) (M := M) (L := L) hK hN pc k).hasLaw_prod
    (hasLaw_nearGain hK hN pc k) (hasLaw_edgeGain hK hN pc k)
  let A₁ : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    (α k * z.1 + α' k * z.2) / (pc⁻¹ * σ₁) < γ}
  let A₂ : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    (α k * z.1 + α' k * z.2) / (pc⁻¹ * σ₂) < γ}
  have hmeas_g (σ : ℝ) : Measurable (fun z : ℝ × ℝ ↦ (α k * z.1 + α' k * z.2) / (pc⁻¹ * σ)) :=
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)).div
      measurable_const
  have hA₁_meas : MeasurableSet A₁ :=
    (measurableSet_Ioi.prod measurableSet_Ioi).inter
      (measurableSet_lt (hmeas_g σ₁) measurable_const)
  have hA₂_meas : MeasurableSet A₂ :=
    (measurableSet_Ioi.prod measurableSet_Ioi).inter
      (measurableSet_lt (hmeas_g σ₂) measurable_const)
  have hae_Ioi : ∀ᵐ z ∂(gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1),
      z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) :=
    ae_pos_prod_gamma_exp N K
  have heq₁ : outageProbGroup N α α' R₁ S₁ pc rGroup k i₁ =
      ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real A₁ := by
    let B₁ : Set (ℝ × ℝ) := {z | (α k * z.1 + α' k * z.2) / (pc⁻¹ * σ₁) < γ}
    have hB₁_meas : MeasurableSet B₁ := measurableSet_lt (hmeas_g σ₁) measurable_const
    rw [outageProbGroup_def, show {ω : ISACSampleSpace N M L K |
        sinrGroup α α' R₁ S₁ pc (channelMat ω.1) k i₁ < targetSINR rGroup} =
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ B₁} by
        ext ω; simp [B₁, σ₁, γ, sinrGroup_def],
      hpair.measureReal_eq (p := fun z ↦ z ∈ B₁) hB₁_meas]
    simp only [measureReal_def]; congr 1; refine measure_congr ?_
    filter_upwards [hae_Ioi] with z hz; exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have heq₂ : outageProbGroup N α α' R₂ S₂ pc rGroup k i₂ =
      ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real A₂ := by
    let B₂ : Set (ℝ × ℝ) := {z | (α k * z.1 + α' k * z.2) / (pc⁻¹ * σ₂) < γ}
    have hB₂_meas : MeasurableSet B₂ := measurableSet_lt (hmeas_g σ₂) measurable_const
    rw [outageProbGroup_def, show {ω : ISACSampleSpace N M L K |
        sinrGroup α α' R₂ S₂ pc (channelMat ω.1) k i₂ < targetSINR rGroup} =
        {ω | (nearGain (channelMat ω.1) k, edgeGain (channelMat ω.1) k) ∈ B₂} by
        ext ω; simp [B₂, σ₂, γ, sinrGroup_def],
      hpair.measureReal_eq (p := fun z ↦ z ∈ B₂) hB₂_meas]
    simp only [measureReal_def]; congr 1; refine measure_congr ?_
    filter_upwards [hae_Ioi] with z hz; exact ⟨fun h ↦ ⟨hz, h⟩, fun h ↦ h.2⟩
  have hd1_pos : 0 < pc⁻¹ * σ₁ := mul_pos (inv_pos.mpr hpc) hσ₁
  have hd2_pos : 0 < pc⁻¹ * σ₂ := mul_pos (inv_pos.mpr hpc) hσ₂
  have hd_lt : pc⁻¹ * σ₁ < pc⁻¹ * σ₂ := mul_lt_mul_of_pos_left hσ (inv_pos.mpr hpc)
  have hsub : A₁ ⊆ A₂ := fun z ⟨hz, hlt⟩ ↦ ⟨hz, by
    have hnum : 0 < α k * z.1 + α' k * z.2 :=
      add_pos_of_pos_of_nonneg (mul_pos hα hz.1) (mul_nonneg hα' hz.2.le)
    exact (div_lt_div_of_pos_left hnum hd1_pos hd_lt).trans hlt⟩
  let U : Set (ℝ × ℝ) := {z | z ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ∧
    γ * (pc⁻¹ * σ₁) < α k * z.1 + α' k * z.2 ∧
    α k * z.1 + α' k * z.2 < γ * (pc⁻¹ * σ₂)}
  have hU_sub : U ⊆ A₂ \ A₁ := fun z ⟨hz, h1, h2⟩ ↦
    ⟨⟨hz, (div_lt_iff₀ hd2_pos).mpr h2⟩,
      fun hA₁ ↦ not_lt_of_ge ((div_lt_iff₀ hd1_pos).mp hA₁.2).le h1⟩
  have hU_open : IsOpen U := (isOpen_Ioi.prod isOpen_Ioi).inter
    ((isOpen_lt continuous_const
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).inter
      (isOpen_lt ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
        continuous_const))
  have hU_ne : U.Nonempty := by
    let mid : ℝ := γ * (pc⁻¹ * ((σ₁ + σ₂) / 2))
    have hmid_pos : 0 < mid := mul_pos hγ (mul_pos (inv_pos.mpr hpc) (by linarith))
    rcases eq_or_lt_of_le hα' with h0 | hα'_pos
    · refine ⟨(mid / α k, 1), ⟨div_pos hmid_pos hα, zero_lt_one⟩, ?_, ?_⟩ <;>
      · dsimp only [mid]; rw [← h0, zero_mul, add_zero, mul_div_cancel₀ _ hα.ne']; nlinarith
    · refine ⟨(mid / (2 * α k), mid / (2 * α' k)),
        ⟨div_pos hmid_pos (by positivity), div_pos hmid_pos (by positivity)⟩, ?_, ?_⟩
      · have hsum_mid : α k * (mid / (2 * α k)) + α' k * (mid / (2 * α' k)) = mid := by
          field_simp [hα.ne', hα'_pos.ne']; ring
        rw [hsum_mid]; dsimp only [mid]; nlinarith [inv_pos.mpr hpc]
      · have hsum_mid : α k * (mid / (2 * α k)) + α' k * (mid / (2 * α' k)) = mid := by
          field_simp [hα.ne', hα'_pos.ne']; ring
        rw [hsum_mid]; dsimp only [mid]; nlinarith [inv_pos.mpr hpc]
  have ha : (0 : ℝ) < (antennaExcessSucc N K : ℝ) := by rw [antennaExcessSucc_def]; positivity
  have _ := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have _ := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  have hdiff_pos : 0 < ((gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1)).real
      (A₂ \ A₁) :=
    (measureReal_prod_gamma_exp_pos_of_open_nonempty (N := N) (K := K)
      hU_open (fun z hz ↦ hz.1) hU_ne).trans_le (measureReal_mono hU_sub)
  have hunion := measureReal_union
    (μ := (gammaMeasure (antennaExcessSucc N K : ℝ) 1).prod (expMeasure 1))
    (s₁ := A₁) (s₂ := A₂ \ A₁) disjoint_sdiff_self_right (hA₂_meas.diff hA₁_meas)
  rw [union_sdiff_cancel hsub] at hunion
  rw [heq₁, heq₂]; linarith

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly lower near-user outage probability than slot `0`. -/
theorem outageProbNear_canonicalOptimal_lt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc rNear : ℝ} (hps : 0 < ps) (hpc : 0 < pc) {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) (hr : 0 < rNear) {i : Fin L} (hi : M ≤ i.val) :
    outageProbNear N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rNear k i <
      outageProbNear N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rNear k
        ⟨0, lt_of_lt_of_le hM hML⟩ := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc k i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact outageProbNear_strictMono_sigmaSq hK hN α α' (hσ_i.trans_lt hσ_0) hα hα' hpc hr

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly lower cell-edge outage probability than slot `0`. -/
theorem outageProbEdge_canonicalOptimal_lt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc rNear rEdge : ℝ} (hps : 0 < ps) (hpc : 0 < pc) {k : Fin K}
    (hα : 0 < α k) (hα' : 0 < α' k) (hrNear : 0 ≤ rNear) (hrEdge : 0 ≤ rEdge)
    (hr_pos : 0 < rNear ∨ 0 < rEdge) {i : Fin L} (hi : M ≤ i.val) :
    outageProbEdge N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rNear rEdge k i <
      outageProbEdge N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rNear rEdge k
        ⟨0, lt_of_lt_of_le hM hML⟩ := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc k i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact outageProbEdge_strictMono_sigmaSq hK hN α α' (hσ_i.trans_lt hσ_0) hα hα' hpc
    hrNear hrEdge hr_pos

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly lower group outage probability than slot `0`. -/
theorem outageProbGroup_canonicalOptimal_lt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc rGroup : ℝ} (hps : 0 < ps) (hpc : 0 < pc) {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) (hr : 0 < rGroup) {i : Fin L} (hi : M ≤ i.val) :
    outageProbGroup N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rGroup k i <
      outageProbGroup N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc rGroup k
        ⟨0, lt_of_lt_of_le hM hML⟩ := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc k i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact outageProbGroup_strictMono_sigmaSq hK hN α α' (hσ_i.trans_lt hσ_0) hα hα' hpc hr

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly higher near-user ergodic communication rate than slot `0`. -/
theorem ergodicRateNear_canonicalOptimal_gt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc : ℝ} (hps : 0 < ps) (hpc : 0 < pc) {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) {i : Fin L} (hi : M ≤ i.val) :
    ergodicRateNear N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc k
        ⟨0, lt_of_lt_of_le hM hML⟩ <
      ergodicRateNear N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc k i := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc k i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact ergodicRateNear_strictAnti_sigmaSq hK hN α α' (hσ_i.trans_lt hσ_0) hα hα' hpc

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly higher cell-edge ergodic communication rate than slot `0`. -/
theorem ergodicRateEdge_canonicalOptimal_gt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc : ℝ} (hps : 0 < ps) (hpc : 0 < pc) {k : Fin K}
    (hα' : 0 < α' k) {i : Fin L} (hi : M ≤ i.val) :
    ergodicRateEdge N α' R_T (canonicalOptimalWaveform hML hRT ps) pc k
        ⟨0, lt_of_lt_of_le hM hML⟩ <
      ergodicRateEdge N α' R_T (canonicalOptimalWaveform hML hRT ps) pc k i := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc k i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact ergodicRateEdge_strictAnti_sigmaSq hK hN α' (hσ_i.trans_lt hσ_0) hα' hpc

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly higher group ergodic communication rate than slot `0`. -/
theorem ergodicRateGroup_canonicalOptimal_gt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc : ℝ} (hps : 0 < ps) (hpc : 0 < pc) {k : Fin K}
    (hα : 0 < α k) (hα' : 0 ≤ α' k) {i : Fin L} (hi : M ≤ i.val) :
    ergodicRateGroup N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc k
        ⟨0, lt_of_lt_of_le hM hML⟩ <
      ergodicRateGroup N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc k i := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc k i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact ergodicRateGroup_strictAnti_sigmaSq hK hN α α' (hσ_i.trans_lt hσ_0) hα hα' hpc

/-- Under `canonicalOptimalWaveform` (`0 < M < L`, `0 < ps`), any radar-free slot `M ≤ i.val`
achieves strictly higher uplink ergodic sum rate than slot `0`. -/
theorem ergodicSumRate_canonicalOptimal_gt_zero_of_ge {N M L K : ℕ} (hK : 0 < K) (hN : 2 * K ≤ N)
    (hM : 0 < M) (hML : M ≤ L) (α α' : Fin K → ℝ) {R_T : Matrix (Fin M) (Fin M) ℂ}
    (hRT : R_T.PosDef) {ps pc : ℝ} (hps : 0 < ps) (hpc : 0 < pc)
    (hα : ∀ k, 0 < α k) (hα' : ∀ k, 0 ≤ α' k) {i : Fin L} (hi : M ≤ i.val) :
    ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc
        ⟨0, lt_of_lt_of_le hM hML⟩ <
      ergodicSumRate N α α' R_T (canonicalOptimalWaveform hML hRT ps) pc i := by
  have hσ_i : sigmaSq R_T (canonicalOptimalWaveform hML hRT ps) i = 1 :=
    (optimal_radar_interference_canonical_eq_zero_of_ge hK hN hML hRT ps pc ⟨0, hK⟩ i hi).2
  have hσ_0 := one_lt_sigmaSq_canonicalOptimal_zero hM hML hRT hps
  exact ergodicSumRate_strictAnti_sigmaSq hK hN α α' (hσ_i.trans_lt hσ_0) hα hα' hpc

end QoSInvariance

end Papers.arxiv_2201_01422
