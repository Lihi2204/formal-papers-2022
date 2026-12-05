module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Prodromos Vasileios
   Mekikis, Sotiris A Tegos, Panagiotis D Diamantoulakis, Christos K Liaskos, George K
   Karagiannidis, "Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection",
   arXiv:2208.06016 (v1), https://arxiv.org/abs/2208.06016. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2208_06016.ChannelModel
public import Papers.arxiv_2208_06016.CodeCombiningRound
public import Papers.arxiv_2208_06016.CombinatorialIdentities
public import Papers.arxiv_2208_06016.CoverageProbability
public import Papers.arxiv_2208_06016.EnergyModel
public import Papers.arxiv_2208_06016.SlottedAlohaMac

import Mathlib.Tactic

/-!
# Single-Round Slotted ALOHA Comparison and End-to-End Flight Data Optimization

This module formalizes the unconditioned vs. conditioned single-round Slotted ALOHA comparison
(Remark 3), the `N`-dependent Gamma scale and rounded integer shape parameters (`risScaleParam`,
`roundedShapeParam`), MAC probability/expectation range bounds, existence of an energy-optimal RIS
element count maximizing expected data collected per flight (both for fixed channel parameters and
for the full `N`-varying RIS fading law), and the simultaneous Table I + Table II physical
benchmark instantiation from Sections II, III-C, III-D, and IV of Tyrovolas et al.,
*"Energy-Aware Design of UAV-mounted RIS Networks for IoT Data Collection"* (`arXiv:2208.06016v1`).

## Main declarations

Under `namespace Papers.arxiv_2208_06016`:

* **Single-round unconditioned Slotted ALOHA comparison (Remark 3)**: `packetDecoded_one_eq`,
  `unconditionedSlotMeasure`, `isProbabilityMeasure_unconditionedSlotMeasure`,
  `unconditionedSlotSuccess_eq`, and `unconditionedSlotSuccess_lt_packetDecoded_one`.
* **`N`-dependent Gamma scale and rounded shape parameters**: `risScaleParam`,
  `risScaleParam_pos_of_le_one`, `roundedShapeParam`, `one_le_roundedShapeParam`, and
  `roundedShapeParam_eq_floor`.
* **MAC probability and expected transmission bounds**: `roundTerminationProb_nonneg`,
  `one_le_macAvgTransmissions`, `macSuccessProb_nonneg`, and `macSuccessProb_le_one`.
* **End-to-end RIS optimization and physical benchmark**: `exists_optimal_ris_size_mac_varying`,
  `exists_optimal_ris_size_mac`, `exists_optimal_ris_size_risParams`, and
  `intendedDomain_joint_witness`.

## Source correspondence (`arXiv:2208.06016v1`)

* Section II, Eq. (6) & Section III-A, Proposition 1: `risScaleParam` and `roundedShapeParam`.
* Section III-C, Remark 3: `packetDecoded_one_eq`, `unconditionedSlotMeasure`,
  `unconditionedSlotSuccess_eq`, and `unconditionedSlotSuccess_lt_packetDecoded_one`.
* Section III-D, Eq. (38) & Section IV (`\label{numres}`, Tables I–II):
  `exists_optimal_ris_size_mac_varying`, `exists_optimal_ris_size_mac`,
  `exists_optimal_ris_size_risParams`, and `intendedDomain_joint_witness`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset

namespace Papers.arxiv_2208_06016

/-! ### 1. Single-Round Unconditioned Slotted ALOHA Comparison (Remark 3) -/

/-- Remark 3 (conditioned single-slot decoding): for `L = 1`, given that the tagged sensor
transmits, its decoding probability on `macChannelMeasure` equals
`(1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat`. -/
theorem packetDecoded_one_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (macChannelMeasure R S 1 kHat θ ρ hρ0 hρ1).real
        {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} =
      (1 - ρ) ^ (S - 1) *
        coverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) kHat := by
  rw [measureReal_packetDecoded_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 le_rfl hk hN,
    macSuccessProb_def]
  have h1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [h1, Finset.sum_singleton, h1, Finset.sum_singleton]
  simp [ccRoundSuccessFormulaRepaired_one]

/-- Unconditioned single-slot Slotted ALOHA probability space: the first coordinate (`Bool`)
indicates whether the tagged sensor activates in the slot (with probability `ρ`), and the second
coordinate is the `L = 1` MAC-channel probability space `macChannelMeasure`. -/
def unconditionedSlotMeasure (R : ℝ) (S kHat : ℕ) (θ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Measure (Bool × ((Fin 1 → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ)))) :=
  (ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩).prod
    (macChannelMeasure R S 1 kHat θ ρ hρ0 hρ1)

/-- Definitional unfolding of `unconditionedSlotMeasure`. -/
theorem unconditionedSlotMeasure_def (R : ℝ) (S kHat : ℕ) (θ ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    unconditionedSlotMeasure R S kHat θ ρ hρ0 hρ1 =
      (ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩).prod
        (macChannelMeasure R S 1 kHat θ ρ hρ0 hρ1) := rfl

/-- `unconditionedSlotMeasure` is a probability measure for `0 < R`, `1 ≤ kHat`, `0 < θ`, and
`0 ≤ ρ ≤ 1`. -/
theorem isProbabilityMeasure_unconditionedSlotMeasure
    (R : ℝ) (S kHat : ℕ) (θ ρ : ℝ)
    (hR : 0 < R) (hk : 1 ≤ kHat) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (unconditionedSlotMeasure R S kHat θ ρ hρ0 hρ1) := by
  have h1 : IsProbabilityMeasure
      (ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩) := inferInstance
  have h2 := isProbabilityMeasure_macChannelMeasure R S 1 kHat θ ρ hR hk hθ hρ0 hρ1
  rw [unconditionedSlotMeasure_def]; infer_instance

/-- Remark 3 (unconditioned single-slot success): when the tagged sensor activates with
probability `ρ`, the unconditioned single-slot decoding probability equals
`ρ * (1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat`. -/
theorem unconditionedSlotSuccess_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (unconditionedSlotMeasure R S kHat θ ρ hρ0 hρ1).real
        {z | z.1 = true ∧ packetDecoded γthr γt C0 G N d0 d2 h z.2 = true} =
      ρ * (1 - ρ) ^ (S - 1) *
        coverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) kHat := by
  have hprob1 : IsProbabilityMeasure
      (ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩) := inferInstance
  have hprob2 := isProbabilityMeasure_macChannelMeasure R S 1 kHat θ ρ hR hk hθ hρ0 hρ1
  have hset :
      {z : Bool × ((Fin 1 → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ))) |
          z.1 = true ∧ packetDecoded γthr γt C0 G N d0 d2 h z.2 = true} =
        ({true} : Set Bool) ×ˢ {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} := by
    ext z; simp
  rw [unconditionedSlotMeasure_def, hset, measureReal_prod_prod,
    packetDecoded_one_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hk hN]
  simp [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem, mul_assoc]

/-- Strict comparison for Remark 3: for `0 < ρ < 1`, the unconditioned single-slot decoding
probability is strictly less than the conditioned single-slot decoding probability. -/
theorem unconditionedSlotSuccess_lt_packetDecoded_one
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (unconditionedSlotMeasure R S kHat θ ρ hρ0.le hρ1.le).real
        {z | z.1 = true ∧ packetDecoded γthr γt C0 G N d0 d2 h z.2 = true} <
      (macChannelMeasure R S 1 kHat θ ρ hρ0.le hρ1.le).real
        {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} := by
  rw [unconditionedSlotSuccess_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0.le hρ1.le hk hN,
    packetDecoded_one_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0.le hρ1.le hk hN]
  let w := snrThresholdParam γthr d2 γt d0 C0 G N
  have hw : 0 < w := by dsimp only [w]; rw [snrThresholdParam_def]; positivity
  have hpos : 0 < (1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat :=
    mul_pos (pow_pos (sub_pos.mpr hρ1) (S - 1)) (coverageProbFormula_pos h hR hθ hw hk)
  calc ρ * (1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat
      = ρ * ((1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat) := by ring
    _ < 1 * ((1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat) :=
        mul_lt_mul_of_pos_right hρ1 hpos
    _ = (1 - ρ) ^ (S - 1) * coverageProbFormula R h θ w kHat := one_mul _

/-! ### 2. End-to-End RIS Optimization and Table I / Table II Intended-Domain Witness -/

/-- Nonnegativity of `roundTerminationProb q pc ps L i` for `0 ≤ q ≤ 1` and monotone `pc` in
`[0, 1]` with `pc 0 = 0`. -/
theorem roundTerminationProb_nonneg {q : ℝ} {pc ps : ℕ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hmono : Monotone pc) (hpc1 : ∀ m, pc m ≤ 1)
    (hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1)) (L i : ℕ) :
    0 ≤ roundTerminationProb q pc ps L i := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  by_cases hi : i < L
  · rw [roundTerminationProb_of_lt hi]
    exact Finset.sum_nonneg fun j hj ↦ by
      have hpsj : 0 ≤ ps j := by
        rw [hps j (Finset.mem_Icc.mp hj).1]; exact sub_nonneg.mpr (hmono (Nat.sub_le j 1))
      positivity
  · rw [roundTerminationProb_of_le (Nat.not_lt.mp hi)]
    exact Finset.sum_nonneg fun m _ ↦ by
      have h1p : 0 ≤ 1 - pc m := sub_nonneg.mpr (hpc1 m)
      positivity

/-- Lower bound `1 ≤ macAvgTransmissions q pc ps L` for `1 ≤ L`, `0 ≤ q ≤ 1`, and valid
cumulative decoding probabilities `pc`. -/
theorem one_le_macAvgTransmissions {q : ℝ} {pc ps : ℕ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpc0 : pc 0 = 0) (hmono : Monotone pc)
    (hpc1 : ∀ m, pc m ≤ 1) (hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1))
    {L : ℕ} (hL : 1 ≤ L) :
    1 ≤ macAvgTransmissions q pc ps L := by
  rw [macAvgTransmissions_def, ← sum_roundTerminationProb_eq_one q pc ps hpc0 hps hL]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_real : (1 : ℝ) ≤ i := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hi).1
  have hterm := roundTerminationProb_nonneg hq0 hq1 hmono hpc1 hps L i
  calc roundTerminationProb q pc ps L i = 1 * roundTerminationProb q pc ps L i := (one_mul _).symm
    _ ≤ (i : ℝ) * roundTerminationProb q pc ps L i := mul_le_mul_of_nonneg_right hi_real hterm

/-- Nonnegativity of `macSuccessProb q ps L` when `0 ≤ q ≤ 1` and incremental probabilities
`ps j` are nonnegative. -/
theorem macSuccessProb_nonneg {q : ℝ} {ps : ℕ → ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hps : ∀ j, 1 ≤ j → 0 ≤ ps j) (L : ℕ) :
    0 ≤ macSuccessProb q ps L := by
  rw [macSuccessProb_def]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
  have hpsj : 0 ≤ ps j := hps j (Finset.mem_Icc.mp hj).1
  positivity

/-- Upper bound `macSuccessProb q ps L ≤ 1` for `1 ≤ L`, `0 ≤ q ≤ 1`, and valid cumulative
decoding probabilities `pc`. -/
theorem macSuccessProb_le_one {q : ℝ} {pc ps : ℕ → ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpc0 : pc 0 = 0) (hpc1 : ∀ m, pc m ≤ 1)
    (hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1)) {L : ℕ} (hL : 1 ≤ L) :
    macSuccessProb q ps L ≤ 1 := by
  have hall := macSuccessProb_add_allFail_eq_one q pc ps hpc0 hps hL
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hrem : 0 ≤ ∑ m ∈ Finset.range (L + 1),
      (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m * (1 - pc m) :=
    Finset.sum_nonneg fun m _ ↦ by
      have h1p : 0 ≤ 1 - pc m := sub_nonneg.mpr (hpc1 m)
      positivity
  linarith

private lemma macSuccessProb_zero_of_q_eq_zero (ps : ℕ → ℝ) (L : ℕ) :
    macSuccessProb 0 ps L = 0 := by
  rw [macSuccessProb_def]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
    simp [Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1]

private lemma macSuccessProb_pos_of_pos {q : ℝ} {ps : ℕ → ℝ}
    (hq_pos : 0 < q) (hq1 : q ≤ 1) (hps_nn : ∀ j, 1 ≤ j → 0 ≤ ps j)
    (hps1_pos : 0 < ps 1) {L : ℕ} (hL : 1 ≤ L) :
    0 < macSuccessProb q ps L := by
  rw [macSuccessProb_def]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, ?_⟩
  · have hpsj := hps_nn j (Finset.mem_Icc.mp hj).1; positivity
  · refine Finset.sum_pos' (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, ?_⟩
    · have hpsj := hps_nn j (Finset.mem_Icc.mp hj).1; positivity
    · simp [hq_pos, hps1_pos]

private lemma avgData_mac_pos_of_pos
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hq_pos : 0 < (1 - ρ) ^ (S - 1)) (hρ1 : ρ ≤ 1)
    (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N)
    {Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ}
    (hBc : 0 < Bc) (hB : 0 < B)
    (hPtot : 0 < totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N) :
    let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
    0 < avgDataPerFlightFormula Bc B γthr
      (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂μ)
      (μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true})
      (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N) := by
  dsimp only
  rw [avgDataPerFlightOfN_mac_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2
    hρ0 hρ1 hL hk hN Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc]
  let q : ℝ := (1 - ρ) ^ (S - 1)
  let w := snrThresholdParam γthr d2 γt d0 C0 G N
  let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
  let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
  have hq0 : 0 ≤ q := macNoCollisionProb_nonneg hρ1
  have hq1 : q ≤ 1 := macNoCollisionProb_le_one hρ0 hρ1
  have hw : 0 < w := by dsimp only [w]; rw [snrThresholdParam_def]; positivity
  have hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1) :=
    fun _ hj ↦ ccRoundSuccessFormulaRepaired_eq_sub hj hk hR hθ hw
  have hpc_mono : Monotone pc := fun _ _ hab ↦ ccCoverageProbFormula_mono_round hR hθ hw hab
  have hps1_pos : 0 < ps 1 := by
    simp only [ps, ccRoundSuccessFormulaRepaired_one]
    exact coverageProbFormula_pos h hR hθ hw hk
  have hTr_pos : 0 < macAvgTransmissions q pc ps L :=
    lt_of_lt_of_le zero_lt_one (one_le_macAvgTransmissions hq0 hq1
      (ccCoverageProbFormula_zero R h θ w kHat) hpc_mono
      (fun _ ↦ ccCoverageProbFormula_le_one hR hh hθ hw) hps hL)
  have hPsuc_pos : 0 < macSuccessProb q ps L := macSuccessProb_pos_of_pos hq_pos hq1
    (fun j hj ↦ by rw [hps j hj]; exact sub_nonneg.mpr (hpc_mono (Nat.sub_le j 1))) hps1_pos hL
  have hlog_pos : 0 < Real.logb 2 (1 + γthr) := Real.logb_pos (by norm_num) (by linarith)
  rw [← thrustPower_def, ← totalUavPower_def, ← totalUavPowerOfN_def]
  positivity

/-- Effective Gamma scale parameter `θ(N) = Ω̃ / m̃(N)` of `H̃²` from Section II, Eq. (6). -/
def risScaleParam (N : ℕ) (m Ω κ : ℝ) : ℝ :=
  risSpreadParam m Ω κ / risShapeParam N m Ω κ

/-- Definitional unfolding of `risScaleParam`. -/
theorem risScaleParam_def (N : ℕ) (m Ω κ : ℝ) :
    risScaleParam N m Ω κ = risSpreadParam m Ω κ / risShapeParam N m Ω κ := rfl

/-- Strict positivity of `risScaleParam N m Ω κ` for `1 ≤ N`, `0 < m`, `0 < Ω ≤ 1`, and `0 < κ`. -/
theorem risScaleParam_pos_of_le_one {N : ℕ} {m Ω κ : ℝ}
    (hN : 1 ≤ N) (hm : 0 < m) (hΩ0 : 0 < Ω) (hΩ1 : Ω ≤ 1) (hκ : 0 < κ) :
    0 < risScaleParam N m Ω κ :=
  div_pos (risSpreadParam_pos hm hΩ0 hκ) (risShapeParam_pos_of_le_one hN hm hΩ0 hΩ1 hκ)

/-- Rounded positive-integer Gamma shape parameter `k̂(N) = max 1 ⌊m̃(N) + 1/2⌋₊` used in
Proposition 1 (Section III-A). -/
def roundedShapeParam (N : ℕ) (m Ω κ : ℝ) : ℕ :=
  max 1 ⌊risShapeParam N m Ω κ + 1 / 2⌋₊

/-- Definitional unfolding of `roundedShapeParam`. -/
theorem roundedShapeParam_def (N : ℕ) (m Ω κ : ℝ) :
    roundedShapeParam N m Ω κ = max 1 ⌊risShapeParam N m Ω κ + 1 / 2⌋₊ := rfl

/-- Lower bound `1 ≤ roundedShapeParam N m Ω κ`. -/
@[simp]
theorem one_le_roundedShapeParam (N : ℕ) (m Ω κ : ℝ) :
    1 ≤ roundedShapeParam N m Ω κ :=
  le_max_left 1 _

/-- Whenever `1 / 2 ≤ risShapeParam N m Ω κ`, `roundedShapeParam N m Ω κ` coincides with
nearest-integer rounding `⌊risShapeParam N m Ω κ + 1 / 2⌋₊`. -/
theorem roundedShapeParam_eq_floor {N : ℕ} {m Ω κ : ℝ}
    (h : (1 : ℝ) / 2 ≤ risShapeParam N m Ω κ) :
    roundedShapeParam N m Ω κ = ⌊risShapeParam N m Ω κ + 1 / 2⌋₊ :=
  max_eq_right (Nat.le_floor (by norm_num; linarith))

/-- Existence of an optimal RIS element count `Nstar ≥ 1` maximizing end-to-end average data per
flight across `1 ≤ N` when the integer Gamma shape `kHat N` and scale `θ N` vary arbitrarily with
`N` (satisfying `1 ≤ kHat N` and `0 < θ N` for all `1 ≤ N`). -/
theorem exists_optimal_ris_size_mac_varying
    {R h γthr γt C0 G d0 d2 ρ : ℝ} {S L : ℕ} {kHat : ℕ → ℕ} {θ : ℕ → ℝ}
    (hR : 0 < R) (hh : 0 < h) (hθ : ∀ N, 1 ≤ N → 0 < θ N)
    (hγthr : 0 < γthr) (hγt : 0 < γt) (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : ∀ N, 1 ≤ N → 1 ≤ kHat N)
    {Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ}
    (hBc : 0 < Bc) (hB : 0 < B)
    (hbase : 0 ≤ baseWeight Uw Bw Tmax vUav Smax)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g)
    (hP0 : 0 < totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc 0) :
    let μ : ℕ → Measure ((Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :=
      fun N ↦ macChannelMeasure R S L (kHat N) (θ N) ρ hρ0 hρ1
    let avgData : ℕ → ℝ := fun N ↦
      avgDataPerFlightFormula Bc B γthr
        (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂(μ N))
        ((μ N).real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true})
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N)
    ∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N : ℕ, 1 ≤ N → avgData N ≤ avgData Nstar := by
  intro μ avgData
  let q : ℝ := (1 - ρ) ^ (S - 1)
  have hq0 : 0 ≤ q := macNoCollisionProb_nonneg hρ1
  rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
  · have hzero : ∀ N : ℕ, 1 ≤ N → avgData N = 0 := fun N hN ↦ by
      dsimp only [avgData, μ]
      rw [avgDataPerFlightOfN_mac_eq hR hh (hθ N hN) hγthr hγt hC0 hG hd0 hd2
        hρ0 hρ1 hL (hk N hN) hN Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc]
      change _ * macSuccessProb q _ L = 0
      rw [← hq_zero, macSuccessProb_zero_of_q_eq_zero, mul_zero]
    exact ⟨1, le_rfl, fun N hN ↦ by rw [hzero N hN, hzero 1 le_rfl]⟩
  · let Psuc' : ℕ → ℝ := fun N ↦
      if 1 ≤ N then (μ N).real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} else 0
    let Tr' : ℕ → ℝ := fun N ↦
      if 1 ≤ N then ∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂(μ N) else 1
    have hPsuc0 : ∀ N, 0 ≤ Psuc' N := fun N ↦ by
      dsimp only [Psuc']; split_ifs; exacts [measureReal_nonneg, le_rfl]
    have hPsuc1 : ∀ N, Psuc' N ≤ 1 := fun N ↦ by
      dsimp only [Psuc']
      split_ifs with hN
      · have hprob : IsProbabilityMeasure (μ N) :=
          isProbabilityMeasure_macChannelMeasure R S L (kHat N) (θ N) ρ
            hR (hk N hN) (hθ N hN) hρ0 hρ1
        exact measureReal_le_one
      · exact zero_le_one
    have hTr : ∀ N, 1 ≤ Tr' N := fun N ↦ by
      dsimp only [Tr']
      split_ifs with hN
      · have hprob : IsProbabilityMeasure (μ N) :=
          isProbabilityMeasure_macChannelMeasure R S L (kHat N) (θ N) ρ
            hR (hk N hN) (hθ N hN) hρ0 hρ1
        rw [show (1 : ℝ) = ∫ _ : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)),
          (1 : ℝ) ∂(μ N) by simp]
        exact integral_mono_ae (integrable_const (1 : ℝ))
          (integrable_transmissionRounds R S L (kHat N) (θ N) ρ hρ0 hρ1 hR (hk N hN) (hθ N hN)
            γthr γt C0 G N d0 d2 h)
          (ae_of_all _ fun ω ↦ Nat.one_le_cast.mpr (one_le_transmissionRounds _ _ _ _ _ _ _ _ ω))
      · exact le_rfl
    have htend0 := tendsto_avgDataPerFlight_atTop Bc B γthr Uw Bw Ew Tmax vUav Smax rhoAir va Cd
      elemArea g Ptxrx Pcirc Psuc' Tr' hPsuc0 hPsuc1 hTr hBc.le hB.le hγthr.le hslope
    have htend : Filter.Tendsto avgData Filter.atTop (nhds 0) :=
      htend0.congr' ((Filter.eventually_ge_atTop 1).mono fun N hN ↦ by
        dsimp only [avgData, Psuc', Tr']; rw [ite_eq_left hN, ite_eq_left hN])
    have hpos1 : 0 < avgData 1 := avgData_mac_pos_of_pos hR hh (hθ 1 le_rfl) hγthr hγt hC0 hG hd0
      hd2 hρ0 hq_pos hρ1 hL (hk 1 le_rfl) le_rfl hBc hB
      (lt_trans hP0 (totalUavPowerOfN_strictMono hbase hslope zero_lt_one))
    exact exists_maximizer_of_tendsto_zero htend ⟨1, le_rfl, hpos1⟩

/-- Existence of an optimal RIS element count `Nstar ≥ 1` maximizing the end-to-end average
data per flight across `1 ≤ N` under fixed integer shape `kHat` and scale `θ`. -/
theorem exists_optimal_ris_size_mac
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat)
    {Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ}
    (hBc : 0 < Bc) (hB : 0 < B)
    (hbase : 0 ≤ baseWeight Uw Bw Tmax vUav Smax)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g)
    (hP0 : 0 < totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc 0) :
    let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
    let avgData : ℕ → ℝ := fun N ↦
      avgDataPerFlightFormula Bc B γthr
        (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂μ)
        (μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true})
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N)
    ∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N : ℕ, 1 ≤ N → avgData N ≤ avgData Nstar :=
  exists_optimal_ris_size_mac_varying (kHat := fun _ ↦ kHat) (θ := fun _ ↦ θ)
    hR hh (fun _ _ ↦ hθ) hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL (fun _ _ ↦ hk)
    hBc hB hbase hslope hP0

/-- Existence of an optimal RIS element count `Nstar ≥ 1` maximizing end-to-end average data per
flight when both the rounded Nakagami-Gamma shape `roundedShapeParam N m Ω κ`, the scale
`risScaleParam N m Ω κ`, the received SNR gain `N²`, and the UAV thrust power vary jointly with
`N` (`0 < m`, `0 < Ω ≤ 1`, `0 < κ`). -/
theorem exists_optimal_ris_size_risParams
    {R h m Ω κ γthr γt C0 G d0 d2 ρ : ℝ} {S L : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hm : 0 < m) (hΩ0 : 0 < Ω) (hΩ1 : Ω ≤ 1) (hκ : 0 < κ)
    (hγthr : 0 < γthr) (hγt : 0 < γt) (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L)
    {Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ}
    (hBc : 0 < Bc) (hB : 0 < B)
    (hbase : 0 ≤ baseWeight Uw Bw Tmax vUav Smax)
    (hslope : 0 < slopeWeight Ew vUav Smax rhoAir va Cd elemArea g)
    (hP0 : 0 < totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc 0) :
    let μ : ℕ → Measure ((Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :=
      fun N ↦ macChannelMeasure R S L (roundedShapeParam N m Ω κ) (risScaleParam N m Ω κ) ρ
        hρ0 hρ1
    let avgData : ℕ → ℝ := fun N ↦
      avgDataPerFlightFormula Bc B γthr
        (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂(μ N))
        ((μ N).real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true})
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N)
    ∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N : ℕ, 1 ≤ N → avgData N ≤ avgData Nstar :=
  exists_optimal_ris_size_mac_varying
    (kHat := fun N ↦ roundedShapeParam N m Ω κ) (θ := fun N ↦ risScaleParam N m Ω κ)
    hR hh (fun _ hN ↦ risScaleParam_pos_of_le_one hN hm hΩ0 hΩ1 hκ)
    hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL (fun N _ ↦ one_le_roundedShapeParam N m Ω κ)
    hBc hB hbase hslope hP0

/-- Simultaneous Table I and Table II physical benchmark instantiation (`Uw = 3.25`,
`Ew = 7.66e-3`, `Bw = 1.35`, `Bc = 180`, `Pcirc = 0`, `Ptxrx = 1`, `Tmax = 17`, `Smax = 62`,
`rhoAir = 1.225`, `va = 2.5`, `Cd = 0.005`, `g = 9.8`, `h = 50`, `R = 20`, `d0 = 1`, `d2 = 250`,
`B = 125000` (`125` kHz), `γt = 10 ^ (95 / 10)` (`95` dB), `γthr = 1` (`0` dB), `G = 1` (`0` dB),
`C0 = 1e-6` (`-60` dB), `m = 3`, `Ω = 1`, `κ = 1`, `N = 400`, `S = 10`, `ρ = 1 / 10`, `L = 3`,
`kHat N = roundedShapeParam N 3 1 1`, `θ N = risScaleParam N 3 1 1`): proves that the joint
MAC-channel space is a probability space, the Nakagami-Gamma parameters, coverage probabilities,
decoding probability, UAV flight lifetime, and average collected data per flight are strictly
positive, the expected transmission count is at least `1`, and a global optimal RIS size
`Nstar ≥ 1` exists for the full `N`-varying objective. -/
theorem intendedDomain_joint_witness :
    let γt : ℝ := (10 : ℝ) ^ ((95 : ℝ) / 10)
    let kHat : ℕ → ℕ := fun N ↦ roundedShapeParam N 3 1 1
    let θ : ℕ → ℝ := fun N ↦ risScaleParam N 3 1 1
    let w : ℝ := snrThresholdParam 1 250 γt 1 1e-6 1 400
    let μ : ℕ → Measure ((Fin 3 → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin 3 → ℝ))) :=
      fun N ↦ macChannelMeasure 20 10 3 (kHat N) (θ N) (1 / 10) (by norm_num) (by norm_num)
    let Ptot : ℕ → ℝ := fun N ↦
      totalUavPowerOfN 3.25 1.35 7.66e-3 17 0 62 1.225 2.5 0.005 ((0.1 : ℝ) ^ 2 / 100) 9.8 1 0 N
    IsProbabilityMeasure (μ 400) ∧
      0 < risSpreadParam 3 1 1 ∧ 0 < risShapeParam 400 3 1 1 ∧ 0 < θ 400 ∧
      0 < coverageProbFormula 20 50 (θ 400) w (kHat 400) ∧
      0 < ccCoverageProbFormula 20 50 (θ 400) w 3 (kHat 400) ∧
      1 ≤ ∫ ω, (transmissionRounds 1 γt 1e-6 1 400 1 250 50 ω : ℝ) ∂(μ 400) ∧
      0 < (μ 400).real {ω | packetDecoded 1 γt 1e-6 1 400 1 250 50 ω = true} ∧
      0 < uavLifetime 180 (Ptot 400) ∧
      0 < avgDataPerFlightFormula 180 125000 1
        (∫ ω, (transmissionRounds 1 γt 1e-6 1 400 1 250 50 ω : ℝ) ∂(μ 400))
        ((μ 400).real {ω | packetDecoded 1 γt 1e-6 1 400 1 250 50 ω = true}) (Ptot 400) ∧
      (∃ Nstar : ℕ, 1 ≤ Nstar ∧ ∀ N' : ℕ, 1 ≤ N' →
        avgDataPerFlightFormula 180 125000 1
          (∫ ω, (transmissionRounds 1 γt 1e-6 1 N' 1 250 50 ω : ℝ) ∂(μ N'))
          ((μ N').real {ω | packetDecoded 1 γt 1e-6 1 N' 1 250 50 ω = true})
          (Ptot N') ≤
        avgDataPerFlightFormula 180 125000 1
          (∫ ω, (transmissionRounds 1 γt 1e-6 1 Nstar 1 250 50 ω : ℝ) ∂(μ Nstar))
          ((μ Nstar).real {ω | packetDecoded 1 γt 1e-6 1 Nstar 1 250 50 ω = true})
          (Ptot Nstar)) := by
  intro γt kHat θ w μ Ptot
  have h20 : (0 : ℝ) < 20 := by norm_num
  have h50 : (0 : ℝ) < 50 := by norm_num
  have hγt : 0 < γt := Real.rpow_pos_of_pos (by norm_num) _
  have hrho0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hrho1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have hq0 : (0 : ℝ) < (1 - 1 / 10 : ℝ) ^ (10 - 1) := by norm_num
  have hq1 : ((1 - 1 / 10 : ℝ) ^ (10 - 1)) ≤ 1 := by norm_num
  have hspread : 0 < risSpreadParam 3 1 1 :=
    risSpreadParam_pos (by norm_num) zero_lt_one zero_lt_one
  have hshape : 0 < risShapeParam 400 3 1 1 :=
    risShapeParam_pos_of_unit (by omega) (by norm_num) rfl zero_lt_one
  have hθ400 : 0 < θ 400 := div_pos hspread hshape
  have hk400 : 1 ≤ kHat 400 := one_le_roundedShapeParam 400 3 1 1
  have hw : 0 < w := by dsimp only [w]; rw [snrThresholdParam_def]; positivity
  have hprob : IsProbabilityMeasure (μ 400) :=
    isProbabilityMeasure_macChannelMeasure 20 10 3 (kHat 400) (θ 400) (1 / 10)
      h20 hk400 hθ400 hrho0 hrho1
  let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula 20 50 (θ 400) w j (kHat 400)
  let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired 20 50 (θ 400) w j (kHat 400)
  have hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1) :=
    fun _ hj ↦ ccRoundSuccessFormulaRepaired_eq_sub hj hk400 h20 hθ400 hw
  have hpc_mono : Monotone pc := fun _ _ hab ↦ ccCoverageProbFormula_mono_round h20 hθ400 hw hab
  have hps1_pos : 0 < ps 1 := by
    simp only [ps, ccRoundSuccessFormulaRepaired_one]
    exact coverageProbFormula_pos 50 h20 hθ400 hw hk400
  have hint_eq := integral_transmissionRounds_eq
    (R := 20) (h := 50) (θ := θ 400) (γthr := 1) (γt := γt) (C0 := 1e-6) (G := 1)
    (d0 := 1) (d2 := 250) (ρ := 1 / 10) (S := 10) (L := 3) (kHat := kHat 400) (N := 400)
    h20 h50 hθ400 zero_lt_one hγt (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    hrho0 hrho1 (by omega) hk400 (by omega)
  have hdec_eq := measureReal_packetDecoded_eq
    (R := 20) (h := 50) (θ := θ 400) (γthr := 1) (γt := γt) (C0 := 1e-6) (G := 1)
    (d0 := 1) (d2 := 250) (ρ := 1 / 10) (S := 10) (L := 3) (kHat := kHat 400) (N := 400)
    h20 h50 hθ400 zero_lt_one hγt (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    hrho0 hrho1 (by omega) hk400 (by omega)
  have hPtot_pos : 0 < Ptot 400 := lt_trans tableI_totalUavPowerOfN_zero_pos
    (totalUavPowerOfN_strictMono tableI_baseWeight_pos.le tableI_slopeWeight_pos (by omega))
  exact ⟨hprob, hspread, hshape, hθ400,
    coverageProbFormula_pos 50 h20 hθ400 hw hk400,
    ccCoverageProbFormula_pos 50 h20 hθ400 hw (by omega) hk400,
    hint_eq ▸ one_le_macAvgTransmissions (L := 3) (pc := pc) (ps := ps) hq0.le hq1
      (ccCoverageProbFormula_zero 20 50 (θ 400) w (kHat 400)) hpc_mono
      (fun _ ↦ ccCoverageProbFormula_le_one h20 h50 hθ400 hw) hps (by omega),
    hdec_eq ▸ macSuccessProb_pos_of_pos (L := 3) (ps := ps) hq0 hq1
      (fun j hj ↦ by rw [hps j hj]; exact sub_nonneg.mpr (hpc_mono (Nat.sub_le j 1)))
      hps1_pos (by omega),
    by rw [uavLifetime_def]; positivity,
    avgData_mac_pos_of_pos
      (R := 20) (h := 50) (θ := θ 400) (γthr := 1) (γt := γt) (C0 := 1e-6) (G := 1)
      (d0 := 1) (d2 := 250) (ρ := 1 / 10) (S := 10) (L := 3) (kHat := kHat 400) (N := 400)
      h20 h50 hθ400 zero_lt_one hγt (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) hrho0 hq0 hrho1
      (by omega) hk400 (by omega) (by norm_num) (by norm_num) hPtot_pos,
    exists_optimal_ris_size_risParams
      (R := 20) (h := 50) (m := 3) (Ω := 1) (κ := 1) (γthr := 1) (γt := γt) (C0 := 1e-6)
      (G := 1) (d0 := 1) (d2 := 250) (ρ := 1 / 10) (S := 10) (L := 3)
      h20 h50 (by norm_num) zero_lt_one le_rfl zero_lt_one zero_lt_one hγt (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) hrho0 hrho1 (by omega) (by norm_num) (by norm_num)
      tableI_baseWeight_pos.le tableI_slopeWeight_pos tableI_totalUavPowerOfN_zero_pos⟩

end Papers.arxiv_2208_06016
