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

import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Slotted ALOHA and Truncated Code Combining MAC Protocol Analysis

This module formalizes the joint Slotted ALOHA and truncated Code Combining (CC) medium access
control (MAC) protocol, its exact round-termination and packet-decoding laws, the repaired
binomial-weighted throughput and average data per flight formulas, and small-horizon agreement and
probabilistic counterexamples for Tyrovolas et al., *"Energy-Aware Design of UAV-mounted RIS
Networks for IoT Data Collection"* (`arXiv:2208.06016v1`).

## Main declarations

Under `namespace Papers.arxiv_2208_06016`:

* **Joint MAC-channel probability space & observables**: `macNoCollisionProb`,
  `interferingSensorsMeasure`, `map_noCollision_interferingSensorsMeasure`,
  `map_slotNoCollision_pi_interferingSensorsMeasure`, `macChannelMeasure`,
  `isProbabilityMeasure_macChannelMeasure`, `map_fullSensors_eq_macChannelMeasure`,
  `decodedByRound`, `packetDecoded`, and `transmissionRounds`.
* **Exact MAC termination law, throughput, and flight data**: `measureReal_transmissionRounds_eq`,
  `integral_transmissionRounds_eq`, `transmissionRounds_one`, `avgTransmissions_one`,
  `paperAvgTransmissions_one`, `measureReal_packetDecoded_eq`, `avgThroughput_mac_eq`,
  `avgDataPerFlight_mac_eq`, and `avgDataPerFlightOfN_mac_eq`.
* **Horizon `L ≤ 2` agreement and `L = 3` probabilistic counterexamples**:
  `coverageProbFormula_pos`, `coverageProbFormula_lt_one`,
  `coverageProbFormula_strictMono_shape`, `ccCoverageProbFormula_pos`,
  `ccCoverageProbFormula_lt_one`, `paperAvgTransmissions_eq_integral_of_le_two`,
  `paperSuccessProb_eq_measureReal_of_le_two`, and
  `exists_genuine_counterexample_propositions_3_4`.

## Source correspondence (`arXiv:2208.06016v1`)

* Section II-A: `macNoCollisionProb`, `interferingSensorsMeasure`, `macChannelMeasure`,
  `map_fullSensors_eq_macChannelMeasure`, `decodedByRound`, `packetDecoded`, and
  `transmissionRounds`.
* Section III-C, Eqs. (33)–(37): `measureReal_transmissionRounds_eq`,
  `integral_transmissionRounds_eq`, `transmissionRounds_one`, `avgTransmissions_one`,
  `paperAvgTransmissions_one`, `measureReal_packetDecoded_eq`, and `avgThroughput_mac_eq`.
* Section III-D, Eq. (38): `avgDataPerFlight_mac_eq` and `avgDataPerFlightOfN_mac_eq`.

## Formalization notes

* In Section III-C, Eqs. (33)–(37), the binomial coefficients counting the positions of
  collision-free slots across rounds are omitted. For `L ≤ 2` the un-binomialed formulas match
  the true joint MAC-channel expectations and probabilities
  (`paperAvgTransmissions_eq_integral_of_le_two`, `paperSuccessProb_eq_measureReal_of_le_two`),
  whereas for `L = 3` (`exists_genuine_counterexample_propositions_3_4`) the un-binomialed
  round-termination weights sum to strictly less than `1` and strictly underestimate both
  expected transmissions and packet decoding success probability on `macChannelMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Finset

namespace Papers.arxiv_2208_06016

/-! ### 1. Joint Slotted ALOHA and Truncated Code Combining Probability Space -/

/-- Probability `q = (1 - ρ) ^ (S - 1)` that none of the other `S - 1` sensors transmit in a
time slot when each sensor activates independently with probability `ρ`. -/
def macNoCollisionProb (S : ℕ) (ρ : ℝ) : ℝ :=
  (1 - ρ) ^ (S - 1)

/-- Definitional unfolding of `macNoCollisionProb`. -/
theorem macNoCollisionProb_def (S : ℕ) (ρ : ℝ) :
    macNoCollisionProb S ρ = (1 - ρ) ^ (S - 1) := rfl

/-- Nonnegativity of `macNoCollisionProb` for `ρ ≤ 1`. -/
theorem macNoCollisionProb_nonneg {S : ℕ} {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    0 ≤ macNoCollisionProb S ρ :=
  pow_nonneg (sub_nonneg.mpr hρ1) (S - 1)

/-- Upper bound `macNoCollisionProb ≤ 1` for `0 ≤ ρ ≤ 1`. -/
theorem macNoCollisionProb_le_one {S : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    macNoCollisionProb S ρ ≤ 1 :=
  pow_le_one₀ (sub_nonneg.mpr hρ1) (sub_le_self 1 hρ0)

/-- For a single-sensor network (`S = 1`), no interfering sensors exist and `q = 1`. -/
@[simp, grind =]
theorem macNoCollisionProb_one (ρ : ℝ) : macNoCollisionProb 1 ρ = 1 := by
  simp [macNoCollisionProb_def]

/-- Single-slot joint activity measure of `S - 1` interfering sensors (`Fin (S - 1) → Bool`),
each independently active (`true`) with probability `ρ` and idle (`false`) with probability
`1 - ρ`. -/
def interferingSensorsMeasure (S : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Measure (Fin (S - 1) → Bool) :=
  Measure.pi fun _ : Fin (S - 1) ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩

/-- Definitional unfolding of `interferingSensorsMeasure`. -/
theorem interferingSensorsMeasure_def (S : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    interferingSensorsMeasure S ρ hρ0 hρ1 =
      Measure.pi fun _ : Fin (S - 1) ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩ := rfl

/-- `interferingSensorsMeasure S ρ hρ0 hρ1` is a probability measure. -/
theorem isProbabilityMeasure_interferingSensorsMeasure
    (S : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (interferingSensorsMeasure S ρ hρ0 hρ1) := by
  rw [interferingSensorsMeasure_def]; infer_instance

/-- Pushing forward the i.i.d. activity law of `S - 1` interfering sensors under the
no-collision predicate `fun s ↦ decide (∀ u, s u = false)` recovers a Bernoulli law with
parameter `macNoCollisionProb S ρ = (1 - ρ) ^ (S - 1)`. -/
theorem map_noCollision_interferingSensorsMeasure
    (S : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (interferingSensorsMeasure S ρ hρ0 hρ1).map
        (fun s : Fin (S - 1) → Bool ↦ decide (∀ u, s u = false)) =
      ProbabilityTheory.bernoulliMeasure true false
        ⟨macNoCollisionProb S ρ,
          ⟨macNoCollisionProb_nonneg hρ1, macNoCollisionProb_le_one hρ0 hρ1⟩⟩ := by
  let f : (Fin (S - 1) → Bool) → Bool := fun s ↦ decide (∀ u, s u = false)
  let μ₁ : Measure Bool := (interferingSensorsMeasure S ρ hρ0 hρ1).map f
  let μ₂ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false
    ⟨macNoCollisionProb S ρ, ⟨macNoCollisionProb_nonneg hρ1, macNoCollisionProb_le_one hρ0 hρ1⟩⟩
  have hf : Measurable f := Measurable.of_discrete
  have hprobI := isProbabilityMeasure_interferingSensorsMeasure S ρ hρ0 hρ1
  have hprob1 : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hprobI
  have htrue : μ₁ {true} = μ₂ {true} := by
    have hpre : f ⁻¹' {true} = {(fun _ : Fin (S - 1) ↦ false)} := by
      ext s; simp [f, funext_iff]
    rw [Measure.map_apply hf (measurableSet_singleton true), hpre, interferingSensorsMeasure_def,
      Measure.pi_singleton]
    have hbern :
        ProbabilityTheory.bernoulliMeasure true false ⟨ρ, ⟨hρ0, hρ1⟩⟩ {false} =
          ENNReal.ofReal (1 - ρ) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
          ⟨ρ, ⟨hρ0, hρ1⟩⟩ (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
    have hbern2 : μ₂ {true} = ENNReal.ofReal (macNoCollisionProb S ρ) := by
      dsimp only [μ₂]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ {true}), ← measureReal_def,
        ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
          ⟨macNoCollisionProb S ρ,
            ⟨macNoCollisionProb_nonneg hρ1, macNoCollisionProb_le_one hρ0 hρ1⟩⟩
          (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
    simp_rw [hbern, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hρ1), hbern2, macNoCollisionProb_def]
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  cases b
  · have hcompl : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext x; cases x <;> simp
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  · exact htrue

/-- Across `L` independent slots, pushing forward the product of `L` copies of
`interferingSensorsMeasure` under slotwise absence of interference recovers
`slotCleanMeasure L (macNoCollisionProb S ρ)`. -/
theorem map_slotNoCollision_pi_interferingSensorsMeasure
    (S L : ℕ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (Measure.pi fun _ : Fin L ↦ interferingSensorsMeasure S ρ hρ0 hρ1).map
        (fun traj : Fin L → Fin (S - 1) → Bool ↦
          fun t ↦ decide (∀ u, traj t u = false)) =
      slotCleanMeasure L (macNoCollisionProb S ρ)
        (macNoCollisionProb_nonneg hρ1) (macNoCollisionProb_le_one hρ0 hρ1) := by
  let f : (Fin (S - 1) → Bool) → Bool := fun s ↦ decide (∀ u, s u = false)
  have hsf : ∀ _ : Fin L, SigmaFinite ((interferingSensorsMeasure S ρ hρ0 hρ1).map f) := fun _ ↦ by
    dsimp only [f]
    rw [map_noCollision_interferingSensorsMeasure S ρ hρ0 hρ1]
    infer_instance
  change (Measure.pi fun _ : Fin L ↦ interferingSensorsMeasure S ρ hρ0 hρ1).map
    (fun traj t ↦ f (traj t)) = _
  rw [@Measure.pi_map_pi _ _ _ _ _ _ _ (fun _ ↦ f) hsf
    (fun _ ↦ Measurable.of_discrete.aemeasurable), slotCleanMeasure_def]
  congr 1; funext t
  exact map_noCollision_interferingSensorsMeasure S ρ hρ0 hρ1

/-- Joint Slotted ALOHA and truncated Code Combining probability space over `L` transmission
rounds: the first coordinate (`Fin L → Bool`) records collision-free slots with probability
`q = (1 - ρ) ^ (S - 1)`, and the second coordinate (`EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)`)
records the tagged sensor's disk location and `L` i.i.d. Gamma(`kHat`, `θ⁻¹`) per-round effective
RIS fading power gains. -/
def macChannelMeasure (R : ℝ) (S L kHat : ℕ) (θ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Measure ((Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :=
  (slotCleanMeasure L (macNoCollisionProb S ρ)
      (macNoCollisionProb_nonneg hρ1) (macNoCollisionProb_le_one hρ0 hρ1)).prod
    (risChannelMeasure R L kHat θ)

/-- Definitional unfolding of `macChannelMeasure`. -/
theorem macChannelMeasure_def (R : ℝ) (S L kHat : ℕ) (θ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    macChannelMeasure R S L kHat θ ρ hρ0 hρ1 =
      (slotCleanMeasure L (macNoCollisionProb S ρ)
          (macNoCollisionProb_nonneg hρ1) (macNoCollisionProb_le_one hρ0 hρ1)).prod
        (risChannelMeasure R L kHat θ) := rfl

/-- `macChannelMeasure R S L kHat θ ρ hρ0 hρ1` is a probability measure for `0 < R`, `1 ≤ kHat`,
`0 < θ`, and `0 ≤ ρ ≤ 1`. -/
theorem isProbabilityMeasure_macChannelMeasure
    (R : ℝ) (S L kHat : ℕ) (θ ρ : ℝ)
    (hR : 0 < R) (hk : 1 ≤ kHat) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsProbabilityMeasure (macChannelMeasure R S L kHat θ ρ hρ0 hρ1) := by
  have h1 := isProbabilityMeasure_slotCleanMeasure L (macNoCollisionProb S ρ)
    (macNoCollisionProb_nonneg hρ1) (macNoCollisionProb_le_one hρ0 hρ1)
  have h2 := isProbabilityMeasure_risChannelMeasure (L := L) hR hk hθ
  rw [macChannelMeasure_def]; infer_instance

/-- Pushing forward the full multi-sensor interference trajectory and RIS fading channel product
measure under slotwise absence of interference and the identity on the channel coordinate recovers
`macChannelMeasure`. -/
theorem map_fullSensors_eq_macChannelMeasure
    (R : ℝ) (S L kHat : ℕ) (θ ρ : ℝ)
    (hR : 0 < R) (hk : 1 ≤ kHat) (hθ : 0 < θ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (((Measure.pi fun _ : Fin L ↦ interferingSensorsMeasure S ρ hρ0 hρ1)).prod
        (risChannelMeasure R L kHat θ)).map
      (Prod.map (fun traj : Fin L → Fin (S - 1) → Bool ↦
        fun t ↦ decide (∀ u, traj t u = false)) id) =
      macChannelMeasure R S L kHat θ ρ hρ0 hρ1 := by
  have h2 := isProbabilityMeasure_risChannelMeasure (L := L) hR hk hθ
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id,
    map_slotNoCollision_pi_interferingSensorsMeasure S L ρ hρ0 hρ1, Measure.map_id,
    macChannelMeasure_def]

/-- Indicator (`Bool`) that the tagged sensor's packet has been successfully decoded by the end
of round `t`: at least one collision-free slot occurred in the first `t` slots and the Code
Combining SNR over those `m = cleanPrefixCount ω.1 t` clean slots is at least `γthr`. -/
def decodedByRound (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ} (t : ℕ)
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) : Bool :=
  let m := cleanPrefixCount ω.1 t
  decide (1 ≤ m ∧ γthr ≤ ccInstSNR γt C0 G N d0 d2 h m ω.2)

/-- Definitional unfolding of `decodedByRound`. -/
theorem decodedByRound_def (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ} (t : ℕ)
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    decodedByRound γthr γt C0 G N d0 d2 h t ω =
      let m := cleanPrefixCount ω.1 t
      decide (1 ≤ m ∧ γthr ≤ ccInstSNR γt C0 G N d0 d2 h m ω.2) := rfl

/-- At round `0`, no packet has been decoded. -/
@[simp, grind =]
theorem decodedByRound_zero (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    decodedByRound γthr γt C0 G N d0 d2 h 0 ω = false := by
  simp [decodedByRound_def]

/-- Boolean equivalence for `decodedByRound ... t ω = true`. -/
@[simp]
theorem decodedByRound_eq_true_iff (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ} (t : ℕ)
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    decodedByRound γthr γt C0 G N d0 d2 h t ω = true ↔
      1 ≤ cleanPrefixCount ω.1 t ∧
        γthr ≤ ccInstSNR γt C0 G N d0 d2 h (cleanPrefixCount ω.1 t) ω.2 := by
  rw [decodedByRound_def, decide_eq_true_eq]

private lemma ccInstSNR_prefix_eq_sum_range (γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ)
    {L : ℕ} (t : ℕ) (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    ccInstSNR γt C0 G N d0 d2 h (cleanPrefixCount ω.1 t) ω.2 =
      ∑ m ∈ Finset.range (L + 1),
        if cleanPrefixCount ω.1 t = m then ccInstSNR γt C0 G N d0 d2 h m ω.2 else 0 := by
  symm
  refine (Finset.sum_eq_single (cleanPrefixCount ω.1 t)
    (fun m _ hm ↦ ite_eq_right (fun h ↦ hm h.symm))
    (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin L)))) hmem)).trans ?_
  simp

/-- Measurability of `decodedByRound γthr γt C0 G N d0 d2 h t` on the joint MAC-channel space. -/
@[fun_prop]
theorem measurable_decodedByRound (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) (t L : ℕ) :
    Measurable (decodedByRound γthr γt C0 G N d0 d2 h t (L := L)) := by
  refine measurable_to_bool ?_
  change MeasurableSet {ω | decodedByRound γthr γt C0 G N d0 d2 h t ω = true}
  have hsub :
      {ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) |
          decodedByRound γthr γt C0 G N d0 d2 h t ω = true} =
        ({c : Fin L → Bool | 1 ≤ cleanPrefixCount c t} ×ˢ Set.univ) ∩
          {ω | γthr ≤ ccInstSNR γt C0 G N d0 d2 h (cleanPrefixCount ω.1 t) ω.2} := by
    ext ω; simp [decodedByRound_eq_true_iff]
  rw [hsub]
  refine MeasurableSet.inter (MeasurableSet.of_discrete.prod MeasurableSet.univ)
    (measurableSet_le measurable_const ?_)
  simp_rw [ccInstSNR_prefix_eq_sum_range]
  exact Finset.measurable_sum (Finset.range (L + 1)) fun m _ ↦ Measurable.ite
    (measurable_fst (MeasurableSet.of_discrete : MeasurableSet {c | cleanPrefixCount c t = m}))
    ((measurable_ccInstSNR γt C0 G N d0 d2 h m L).comp measurable_snd) measurable_const

/-- Indicator (`Bool`) that the tagged sensor's packet is successfully decoded within the
maximum `L` transmission rounds of truncated Code Combining. -/
def packetDecoded (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) : Bool :=
  decodedByRound γthr γt C0 G N d0 d2 h L ω

/-- Definitional unfolding of `packetDecoded`. -/
theorem packetDecoded_def (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    packetDecoded γthr γt C0 G N d0 d2 h ω = decodedByRound γthr γt C0 G N d0 d2 h L ω := rfl

/-- Boolean equivalence for `packetDecoded ... ω = true`. -/
@[simp]
theorem packetDecoded_eq_true_iff (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    packetDecoded γthr γt C0 G N d0 d2 h ω = true ↔
      1 ≤ cleanPrefixCount ω.1 L ∧
        γthr ≤ ccInstSNR γt C0 G N d0 d2 h (cleanPrefixCount ω.1 L) ω.2 := by
  rw [packetDecoded_def, decodedByRound_eq_true_iff]

/-- Measurability of `packetDecoded` on the joint MAC-channel space. -/
@[fun_prop]
theorem measurable_packetDecoded (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) (L : ℕ) :
    Measurable (packetDecoded γthr γt C0 G N d0 d2 h (L := L)) :=
  measurable_decodedByRound γthr γt C0 G N d0 d2 h L L

/-- Number of transmission rounds `T_r ∈ {1, ..., L}` executed before the packet decoding
procedure terminates (either upon successful decoding or upon reaching the truncation limit
`L`). -/
def transmissionRounds (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) : ℕ :=
  1 + #{t ∈ Finset.Ico 1 L | decodedByRound γthr γt C0 G N d0 d2 h t ω = false}

/-- Definitional unfolding of `transmissionRounds`. -/
theorem transmissionRounds_def (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    transmissionRounds γthr γt C0 G N d0 d2 h ω =
      1 + #{t ∈ Finset.Ico 1 L | decodedByRound γthr γt C0 G N d0 d2 h t ω = false} := rfl

/-- Lower bound `1 ≤ transmissionRounds ... ω` on the number of transmission rounds. -/
theorem one_le_transmissionRounds (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    1 ≤ transmissionRounds γthr γt C0 G N d0 d2 h ω :=
  Nat.le_add_right 1 _

/-- Upper bound `transmissionRounds ... ω ≤ L` for `1 ≤ L`. -/
theorem transmissionRounds_le (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ} (hL : 1 ≤ L)
    (ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :
    transmissionRounds γthr γt C0 G N d0 d2 h ω ≤ L := by
  rw [transmissionRounds_def]
  have hcard := (Finset.card_filter_le (Finset.Ico 1 L)
    (fun t ↦ decodedByRound γthr γt C0 G N d0 d2 h t ω = false)).trans_eq (Nat.card_Ico 1 L)
  omega

/-- Measurability of `transmissionRounds` on the joint MAC-channel space. -/
@[fun_prop]
theorem measurable_transmissionRounds (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) (L : ℕ) :
    Measurable (transmissionRounds γthr γt C0 G N d0 d2 h (L := L)) := by
  have hrew :
      transmissionRounds γthr γt C0 G N d0 d2 h (L := L) =
      fun ω ↦ 1 + ∑ t ∈ Finset.Ico 1 L,
        if decodedByRound γthr γt C0 G N d0 d2 h t ω = false then 1 else 0 := by
    ext ω; rw [transmissionRounds_def, Finset.card_filter]
  rw [hrew]
  exact Measurable.const_add (Finset.measurable_sum (Finset.Ico 1 L) fun t _ ↦
    Measurable.ite
      ((measurable_decodedByRound γthr γt C0 G N d0 d2 h t L) (measurableSet_singleton false))
      measurable_const measurable_const) 1

/-- Integrability of `(transmissionRounds ... ω : ℝ)` under `macChannelMeasure`. -/
theorem integrable_transmissionRounds (R : ℝ) (S L kHat : ℕ) (θ ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hR : 0 < R) (hk : 1 ≤ kHat) (hθ : 0 < θ)
    (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ) :
    Integrable
      (fun ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) ↦
        (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ))
      (macChannelMeasure R S L kHat θ ρ hρ0 hρ1) := by
  have hprob := isProbabilityMeasure_macChannelMeasure R S L kHat θ ρ hR hk hθ hρ0 hρ1
  refine Integrable.of_bound
    (measurable_from_nat.comp
      (measurable_transmissionRounds γthr γt C0 G N d0 d2 h L)).aestronglyMeasurable
    (1 + (Finset.Ico 1 L).card : ℝ) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_natCast, transmissionRounds_def, Nat.cast_add, Nat.cast_one]
  have hcard : (#{t ∈ Finset.Ico 1 L |
      decodedByRound γthr γt C0 G N d0 d2 h t ω = false} : ℝ) ≤ (Finset.Ico 1 L).card :=
    Nat.cast_le.mpr (Finset.card_filter_le _ _)
  linarith

/-! ### 2. Exact Round-Termination Law, Repaired Throughput, and Flight Data -/

private lemma ae_eq_set_of_inter_eq {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {E F G : Set α} (hG : ∀ᵐ x ∂μ, x ∈ G) (hEF : E ∩ G = F ∩ G) :
    E =ᵐ[μ] F := by
  filter_upwards [hG] with x hx
  exact ⟨fun hE ↦ ((Set.ext_iff.mp hEF x).mp ⟨hE, hx⟩).1,
    fun hF ↦ ((Set.ext_iff.mp hEF x).mpr ⟨hF, hx⟩).1⟩

private lemma cleanPrefixCount_mono {L : ℕ} (c : Fin L → Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    cleanPrefixCount c t₁ ≤ cleanPrefixCount c t₂ := by
  rw [cleanPrefixCount_def, cleanPrefixCount_def]
  exact Finset.card_le_card fun s hs ↦ by
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.1.trans_le ht, hs.2.2⟩

private lemma cleanPrefixCount_le {L : ℕ} (c : Fin L → Bool) (t : ℕ) :
    cleanPrefixCount c t ≤ t := by
  rw [cleanPrefixCount_def]
  calc
    #{s : Fin L | s.1 < t ∧ c s = true} ≤ #{s : Fin L | s.1 < t} :=
      Finset.card_le_card fun s hs ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩
    _ ≤ (Finset.range t).card :=
      Finset.card_le_card_of_injOn (fun s ↦ s.1)
        (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
        (fun _ _ _ _ h12 ↦ Fin.ext h12)
    _ = t := Finset.card_range t

private lemma cleanPrefixCount_succ_eq {L : ℕ} (c : Fin L → Bool) (t : ℕ) :
    cleanPrefixCount c (t + 1) =
      cleanPrefixCount c t + if ht : t < L then (if c ⟨t, ht⟩ = true then 1 else 0) else 0 := by
  rw [cleanPrefixCount_def, cleanPrefixCount_def]
  by_cases ht : t < L
  · rw [dite_eq_left ht]
    let s₀ : Fin L := ⟨t, ht⟩
    have hsplit : (Finset.univ.filter fun s : Fin L ↦ s.1 < t + 1 ∧ c s = true) =
        (Finset.univ.filter fun s : Fin L ↦ s.1 < t ∧ c s = true) ∪
          (if c s₀ = true then {s₀} else ∅) := by
      ext s
      split_ifs with hcs <;>
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.notMem_empty, or_false, Nat.lt_succ_iff_lt_or_eq,
          Fin.ext_iff, s₀]
      · exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hl ↦ Or.inl ⟨hl, h2⟩) Or.inr,
          fun h ↦ h.elim (fun ⟨hl, h2⟩ ↦ ⟨Or.inl hl, h2⟩)
            fun he ↦ ⟨Or.inr he, (Fin.ext he : s = s₀).symm ▸ hcs⟩⟩
      · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_right fun he ↦ hcs ((Fin.ext he : s = s₀) ▸ h2), h2⟩,
          fun ⟨hl, h2⟩ ↦ ⟨Or.inl hl, h2⟩⟩
    rw [hsplit, Finset.card_union_of_disjoint (by split_ifs <;> simp [s₀])]
    split_ifs <;> simp
  · rw [dite_eq_right ht, add_zero]
    congr 1
    ext s
    have hsL : s.1 < t := lt_of_lt_of_le s.isLt (Nat.not_lt.mp ht)
    simp [hsL, hsL.le]

private lemma ae_nonneg_risChannelMeasure {R : ℝ} (hR : 0 < R) {L kHat : ℕ} (hk : 1 ≤ kHat)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ v ∂risChannelMeasure R L kHat θ, ∀ s : Fin L, 0 ≤ v.2 s := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let _ : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hk) (inv_pos.mpr hθ)
  rw [risChannelMeasure_def]
  refine (measurePreserving_snd (μ := P)
    (ν := Measure.pi fun _ : Fin L ↦
      ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹)).quasiMeasurePreserving.ae
    (p := fun y : Fin L → ℝ ↦ ∀ s : Fin L, 0 ≤ y s) ?_
  rw [ae_all_iff]
  intro s
  exact (measurePreserving_eval (fun _ : Fin L ↦ ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹) s
    |>.quasiMeasurePreserving.ae (p := fun x : ℝ ↦ 0 ≤ x)
    ((TauCeti.Probability.ae_pos_gammaMeasure (kHat : ℝ) θ⁻¹).mono fun _ hx ↦ hx.le))

private lemma ccInstSNR_mono_of_nonneg {γt C0 G : ℝ} (hγt : 0 ≤ γt) (hC0 : 0 ≤ C0)
    (hG : 0 ≤ G) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    {v : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)} (hv : ∀ s : Fin L, 0 ≤ v.2 s)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ccInstSNR γt C0 G N d0 d2 h m₁ v ≤ ccInstSNR γt C0 G N d0 d2 h m₂ v := by
  rw [ccInstSNR_def, ccInstSNR_def, instSNR_def, instSNR_def]
  have hpref : 0 ≤ γt * C0 * G * (N : ℝ) ^ 2 * (d0 / (sensorUavDist h v.1 * d2)) ^ 2 := by
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hpref
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iio_subset_Iio hm) fun i _ _ ↦ ?_
  split_ifs
  · exact hv _
  · exact le_rfl

private lemma decodedByRound_mono_of_nonneg {γthr γt C0 G : ℝ} (hγt : 0 ≤ γt) (hC0 : 0 ≤ C0)
    (hG : 0 ≤ G) (N : ℕ) (d0 d2 h : ℝ) {L : ℕ}
    {ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))}
    (hω : ∀ s : Fin L, 0 ≤ ω.2.2 s) :
    Monotone (fun t ↦ decodedByRound γthr γt C0 G N d0 d2 h t ω) := by
  intro t₁ t₂ ht
  rw [Bool.le_iff_imp, decodedByRound_eq_true_iff, decodedByRound_eq_true_iff]
  rintro ⟨hm₁, hsnr₁⟩
  have hm : cleanPrefixCount ω.1 t₁ ≤ cleanPrefixCount ω.1 t₂ := cleanPrefixCount_mono ω.1 ht
  exact ⟨hm₁.trans hm,
    hsnr₁.trans (ccInstSNR_mono_of_nonneg hγt hC0 hG N d0 d2 h hω hm)⟩

private lemma one_add_card_filter_Ico_eq_iff {f : ℕ → Bool}
    (hf_mono : Monotone f) (hf0 : f 0 = false) {i L : ℕ} (hi1 : 1 ≤ i) (hiL : i < L) :
    1 + #{t ∈ Finset.Ico 1 L | f t = false} = i ↔ f (i - 1) = false ∧ f i = true := by
  have hmono_imp : ∀ {a b : ℕ}, a ≤ b → f a = true → f b = true :=
    fun hab ha ↦ Bool.le_iff_imp.mp (hf_mono hab) ha
  constructor
  · intro hcard
    let S : Finset ℕ := (Finset.Ico 1 L).filter (fun t ↦ f t = false)
    have hScard : S.card = i - 1 := by dsimp [S]; omega
    have hprev : f (i - 1) = false := by
      by_contra hnot
      have htrue : f (i - 1) = true := Bool.eq_true_of_not_eq_false hnot
      have hi2 : 2 ≤ i := by
        rcases eq_or_lt_of_le hi1 with rfl | hgt
        · simp [hf0] at htrue
        · exact hgt
      have hsub : S ⊆ Finset.Ico 1 (i - 1) := fun t ht ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at ht
        exact Finset.mem_Ico.mpr ⟨ht.1.1, not_le.mp fun hle ↦
          absurd (ht.2.symm.trans (hmono_imp hle htrue)) (by decide)⟩
      have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico 1 (i - 1))
      omega
    have hcur : f i = true := by
      by_contra hnot
      have hfalse : f i = false := Bool.eq_false_of_not_eq_true hnot
      have hsub : Finset.Ico 1 (i + 1) ⊆ S := fun t ht ↦ by
        rw [Finset.mem_Ico] at ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht.1, by omega⟩,
          Bool.eq_false_iff.mpr fun hft ↦
            absurd ((hmono_imp (Nat.lt_succ_iff.mp ht.2) hft).symm.trans hfalse) (by decide)⟩
      have hle := (Nat.card_Ico 1 (i + 1)).symm.trans_le (Finset.card_le_card hsub)
      omega
    exact ⟨hprev, hcur⟩
  · rintro ⟨hprev, hcur⟩
    have hfilt : (Finset.Ico 1 L).filter (fun t ↦ f t = false) = Finset.Ico 1 i := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨fun ⟨⟨ht1, _⟩, hft⟩ ↦
          ⟨ht1, not_le.mp fun hti ↦ absurd (hft.symm.trans (hmono_imp hti hcur)) (by decide)⟩,
        fun ⟨ht1, hti⟩ ↦ ⟨⟨ht1, lt_trans hti hiL⟩, Bool.eq_false_iff.mpr fun hft ↦
          absurd ((hmono_imp (Nat.le_sub_one_of_lt hti) hft).symm.trans hprev) (by decide)⟩⟩
    rw [hfilt, Nat.card_Ico]
    omega

private lemma transmissionRounds_eq_iff_of_nonneg
    {γthr γt C0 G : ℝ} (hγthr : 0 < γthr) (hγt : 0 ≤ γt) (hC0 : 0 ≤ C0)
    (hG : 0 ≤ G) (N : ℕ) (d0 d2 h : ℝ) {L i : ℕ}
    (hi1 : 1 ≤ i) (hiL : i < L)
    {ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))}
    (hω : ∀ s : Fin L, 0 ≤ ω.2.2 s) :
    transmissionRounds γthr γt C0 G N d0 d2 h ω = i ↔
      ∃ j ∈ Finset.Icc 1 i,
        (cleanPrefixCount ω.1 (i - 1) = j - 1 ∧ ω.1 ⟨i - 1, by omega⟩ = true) ∧
        (ccInstSNR γt C0 G N d0 d2 h (j - 1) ω.2 < γthr ∧
          γthr ≤ ccInstSNR γt C0 G N d0 d2 h j ω.2) := by
  rw [transmissionRounds_def,
    one_add_card_filter_Ico_eq_iff
      (decodedByRound_mono_of_nonneg hγt hC0 hG N d0 d2 h hω)
      (decodedByRound_zero γthr γt C0 G N d0 d2 h ω) hi1 hiL]
  have hi_eq : (i - 1) + 1 = i := Nat.sub_add_cancel hi1
  have hcnt := cleanPrefixCount_succ_eq ω.1 (i - 1)
  rw [hi_eq, dite_eq_left (by omega : i - 1 < L)] at hcnt
  constructor
  · rintro ⟨hprev, hcur⟩
    obtain ⟨hj1, hsnr_j⟩ := (decodedByRound_eq_true_iff γthr γt C0 G N d0 d2 h i ω).mp hcur
    let j := cleanPrefixCount ω.1 i
    have hjL : j ≤ i := cleanPrefixCount_le ω.1 i
    have hslot : ω.1 ⟨i - 1, by omega⟩ = true := by
      by_contra hnot
      have hfalse : ω.1 ⟨i - 1, by omega⟩ = false := Bool.eq_false_of_not_eq_true hnot
      rw [ite_eq_right (by rw [hfalse]; decide), add_zero] at hcnt
      have hsame : decodedByRound γthr γt C0 G N d0 d2 h i ω =
          decodedByRound γthr γt C0 G N d0 d2 h (i - 1) ω := by
        simp [decodedByRound_def, hcnt]
      rw [hsame, hprev] at hcur
      exact absurd hcur (by decide)
    rw [ite_eq_left hslot] at hcnt
    have hj_prev : cleanPrefixCount ω.1 (i - 1) = j - 1 := by dsimp [j]; omega
    have hsnr_prev : ccInstSNR γt C0 G N d0 d2 h (j - 1) ω.2 < γthr := by
      rcases eq_or_lt_of_le hj1 with hj_eq | hj2
      · rw [show j - 1 = 0 by dsimp [j]; omega]; simp [hγthr]
      · by_contra hnot
        have htrue : decodedByRound γthr γt C0 G N d0 d2 h (i - 1) ω = true := by
          rw [decodedByRound_eq_true_iff, hj_prev]; exact ⟨by omega, le_of_not_gt hnot⟩
        exact absurd (hprev.symm.trans htrue) (by decide)
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjL⟩, ⟨hj_prev, hslot⟩, hsnr_prev, hsnr_j⟩
  · rintro ⟨j, hjmem, ⟨hj_prev, hslot⟩, hsnr_prev, hsnr_j⟩
    rw [Finset.mem_Icc] at hjmem
    rw [ite_eq_left hslot, hj_prev, Nat.sub_add_cancel hjmem.1] at hcnt
    refine ⟨?_, ?_⟩
    · rw [Bool.eq_false_iff, ne_eq, decodedByRound_eq_true_iff, hj_prev]
      rintro ⟨_, hle⟩; exact not_lt_of_ge hle hsnr_prev
    · rw [decodedByRound_eq_true_iff, hcnt]; exact ⟨hjmem.1, hsnr_j⟩

private lemma measureReal_ccDiff_eq {R h θ γthr γt C0 G d0 d2 : ℝ} {L j kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hj1 : 1 ≤ j) (hjL : j ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    (risChannelMeasure R L kHat θ).real
        {v | ccInstSNR γt C0 G N d0 d2 h (j - 1) v < γthr ∧
          γthr ≤ ccInstSNR γt C0 G N d0 d2 h j v} =
      ccCoverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) j kHat -
        ccCoverageProbFormula R h θ (snrThresholdParam γthr d2 γt d0 C0 G N) (j - 1) kHat := by
  have hprob := isProbabilityMeasure_risChannelMeasure (L := L) hR hk hθ
  rcases eq_or_lt_of_le hj1 with rfl | hj2
  · simp only [Nat.sub_self, ccInstSNR_zero, hγthr, true_and, ccCoverageProbFormula_zero, sub_zero]
    exact ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 le_rfl hjL hk hN
  · let E₁ : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
      {v | γthr ≤ ccInstSNR γt C0 G N d0 d2 h (j - 1) v}
    let E₂ : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) :=
      {v | γthr ≤ ccInstSNR γt C0 G N d0 d2 h j v}
    let Gset : Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) := {v | ∀ s : Fin L, 0 ≤ v.2 s}
    have hE₁_meas : MeasurableSet E₁ :=
      measurableSet_le measurable_const (measurable_ccInstSNR γt C0 G N d0 d2 h (j - 1) L)
    have hG_meas : MeasurableSet Gset := by
      have hG_eq : Gset = ⋂ s : Fin L, {v | 0 ≤ v.2 s} := by ext v; simp [Gset]
      rw [hG_eq]
      exact MeasurableSet.iInter fun s ↦
        measurableSet_le measurable_const ((measurable_pi_apply s).comp measurable_snd)
    have hB_eq :
        {v : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) |
            ccInstSNR γt C0 G N d0 d2 h (j - 1) v < γthr ∧
            γthr ≤ ccInstSNR γt C0 G N d0 d2 h j v} = E₂ \ E₁ := by
      ext v; simp [E₁, E₂, not_le, and_comm]
    have hsub : E₁ ∩ Gset ⊆ E₂ ∩ Gset := fun v ⟨hv₁, hvG⟩ ↦
      ⟨hv₁.trans (ccInstSNR_mono_of_nonneg hγt.le hC0.le hG.le N d0 d2 h hvG
        (Nat.sub_le j 1)), hvG⟩
    have hdiff_eq : (E₂ \ E₁) ∩ Gset = ((E₂ ∩ Gset) \ (E₁ ∩ Gset)) ∩ Gset := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have haeG : ∀ᵐ v ∂risChannelMeasure R L kHat θ, v ∈ Gset :=
      ae_nonneg_risChannelMeasure hR hk hθ (L := L)
    rw [hB_eq, measureReal_congr (ae_eq_set_of_inter_eq haeG hdiff_eq),
      @measureReal_sdiff _ _ (risChannelMeasure R L kHat θ) _ _
        hsub (hE₁_meas.inter hG_meas) (measure_ne_top _ _),
      measureReal_congr (ae_eq_set_of_inter_eq (E := E₂ ∩ Gset) (F := E₂) haeG
        (by rw [Set.inter_assoc, Set.inter_self])),
      measureReal_congr (ae_eq_set_of_inter_eq (E := E₁ ∩ Gset) (F := E₁) haeG
        (by rw [Set.inter_assoc, Set.inter_self])),
      ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hj1 hjL hk hN,
      ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 (by omega) (by omega) hk hN]

/-- Exact round-termination probability at slot `i` (`1 ≤ i ≤ L`) on `macChannelMeasure`:
`(macChannelMeasure R S L kHat θ ρ hρ0 hρ1).real {ω | transmissionRounds ... ω = i}` equals
`roundTerminationProb ((1 - ρ) ^ (S - 1)) pc ps L i`, where
`pc j = ccCoverageProbFormula R h θ w j kHat` and
`ps j = ccRoundSuccessFormulaRepaired R h θ w j kHat` (Theorem 1). -/
theorem measureReal_transmissionRounds_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N i : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N)
    (hi1 : 1 ≤ i) (hiL : i ≤ L) :
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    (macChannelMeasure R S L kHat θ ρ hρ0 hρ1).real
        {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = i} =
      roundTerminationProb ((1 - ρ) ^ (S - 1)) pc ps L i := by
  intro w pc ps
  have hw : 0 < w := by dsimp only [w]; rw [snrThresholdParam_def]; positivity
  have hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1) :=
    fun _ hj ↦ ccRoundSuccessFormulaRepaired_eq_sub hj hk hR hθ hw
  let q : ℝ := macNoCollisionProb S ρ
  let μSlot := slotCleanMeasure L q (macNoCollisionProb_nonneg hρ1)
    (macNoCollisionProb_le_one hρ0 hρ1)
  let μChan := risChannelMeasure R L kHat θ
  let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
  have hprobSlot : IsProbabilityMeasure μSlot := isProbabilityMeasure_slotCleanMeasure L q
    (macNoCollisionProb_nonneg hρ1) (macNoCollisionProb_le_one hρ0 hρ1)
  have hprobChan : IsProbabilityMeasure μChan :=
    isProbabilityMeasure_risChannelMeasure (L := L) hR hk hθ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_macChannelMeasure R S L kHat θ ρ hR hk hθ hρ0 hρ1
  have hinterior : ∀ k ∈ Finset.Ico 1 L,
      μ.real {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = k} =
        roundTerminationProb q pc ps L k := by
    intro k hkmem
    rcases Finset.mem_Ico.mp hkmem with ⟨hk1, hkL⟩
    let A : ℕ → Set (Fin L → Bool) := fun j ↦
      {c | cleanPrefixCount c (k - 1) = j - 1 ∧ c ⟨k - 1, by omega⟩ = true}
    let B : ℕ → Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) := fun j ↦
      {v | ccInstSNR γt C0 G N d0 d2 h (j - 1) v < γthr ∧
        γthr ≤ ccInstSNR γt C0 G N d0 d2 h j v}
    let Gset : Set ((Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :=
      {ω | ∀ s : Fin L, 0 ≤ ω.2.2 s}
    have haeG : ∀ᵐ ω ∂μ, ω ∈ Gset :=
      measurePreserving_snd.quasiMeasurePreserving.ae
        (p := fun v : EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ) ↦ ∀ s : Fin L, 0 ≤ v.2 s)
        (ae_nonneg_risChannelMeasure hR hk hθ)
    have hinter_eq :
        {ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) |
            transmissionRounds γthr γt C0 G N d0 d2 h ω = k} ∩ Gset =
          (⋃ j ∈ Finset.Icc 1 k, A j ×ˢ B j) ∩ Gset := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod,
        Finset.mem_Icc, Gset, A, B]
      exact ⟨fun ⟨htr, hωG⟩ ↦
          let ⟨j, hj, hA, hB⟩ := (transmissionRounds_eq_iff_of_nonneg hγthr hγt.le hC0.le hG.le
            N d0 d2 h hk1 hkL hωG).mp htr
          ⟨⟨j, Finset.mem_Icc.mp hj, hA, hB⟩, hωG⟩,
        fun ⟨⟨j, hj, hA, hB⟩, hωG⟩ ↦
          ⟨(transmissionRounds_eq_iff_of_nonneg hγthr hγt.le hC0.le hG.le
            N d0 d2 h hk1 hkL hωG).mpr ⟨j, Finset.mem_Icc.mpr hj, hA, hB⟩, hωG⟩⟩
    have hdisj : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint (fun j ↦ A j ×ˢ B j) :=
      fun j₁ hj₁ j₂ hj₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ by
        have hj₁' : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
        have hj₂' : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
        have hA₁ : cleanPrefixCount ω.1 (k - 1) = j₁ - 1 := h₁.1.1
        have hA₂ : cleanPrefixCount ω.1 (k - 1) = j₂ - 1 := h₂.1.1
        omega
    have hmeas : ∀ j ∈ Finset.Icc 1 k, MeasurableSet (A j ×ˢ B j) := fun j _ ↦
      MeasurableSet.prod MeasurableSet.of_discrete
        ((measurableSet_lt (measurable_ccInstSNR γt C0 G N d0 d2 h (j - 1) L)
          measurable_const).inter
          (measurableSet_le measurable_const (measurable_ccInstSNR γt C0 G N d0 d2 h j L)))
    rw [measureReal_congr (ae_eq_set_of_inter_eq haeG hinter_eq),
      measureReal_biUnion_finset (μ := μ) (f := fun j ↦ A j ×ˢ B j) hdisj hmeas
        (fun _ _ ↦ measure_ne_top μ _),
      roundTerminationProb_of_lt hkL]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    change (μSlot.prod μChan).real (A j ×ˢ B j) = _
    rw [measureReal_prod_prod,
      measureReal_cleanHitting_eq (macNoCollisionProb_nonneg hρ1)
        (macNoCollisionProb_le_one hρ0 hρ1) hk1 hkL.le hj.1 hj.2,
      measureReal_ccDiff_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hj.1 (hj.2.trans hkL.le) hk hN,
      hps j hj.1]
  rcases eq_or_lt_of_le hiL with hi_eq | hi_lt
  · rw [hi_eq]
    have huniv :
        (Set.univ : Set ((Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)))) =
          ⋃ k ∈ Finset.Icc 1 L, {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = k} := by
      ext ω
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_Icc, true_iff]
      exact ⟨_, ⟨one_le_transmissionRounds _ _ _ _ _ _ _ _ ω,
        transmissionRounds_le _ _ _ _ _ _ _ _ hL ω⟩, rfl⟩
    have hsum_meas :
        (∑ k ∈ Finset.Icc 1 L,
          μ.real {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = k}) = 1 := by
      rw [← measureReal_biUnion_finset (μ := μ)
        (f := fun k ↦ {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = k})
        (fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂))
        (fun k _ ↦ (measurable_transmissionRounds γthr γt C0 G N d0 d2 h L)
          (measurableSet_singleton k))
        (fun _ _ ↦ measure_ne_top μ _), ← huniv, probReal_univ]
    have hsum_comb := sum_roundTerminationProb_eq_one q pc ps
      (ccCoverageProbFormula_zero R h θ w kHat) hps hL
    have hIcc_split : Finset.Icc 1 L = insert L (Finset.Ico 1 L) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIcc_split, Finset.sum_insert (by simp)] at hsum_meas hsum_comb
    have hpref := Finset.sum_congr rfl hinterior
    change μ.real {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = L} =
      roundTerminationProb q pc ps L L
    linarith
  · exact hinterior i (Finset.mem_Ico.mpr ⟨hi1, hi_lt⟩)

/-- Repaired Proposition 3: the expected number of transmissions
`∫ ω, (transmissionRounds ... ω : ℝ) ∂(macChannelMeasure ...)` equals
`macAvgTransmissions ((1 - ρ) ^ (S - 1)) pc ps L` with
`ps j = ccRoundSuccessFormulaRepaired R h θ w j kHat` from Theorem 1. -/
theorem integral_transmissionRounds_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    ∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ)
        ∂(macChannelMeasure R S L kHat θ ρ hρ0 hρ1) =
      macAvgTransmissions ((1 - ρ) ^ (S - 1)) pc ps L := by
  intro w pc ps
  let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_macChannelMeasure R S L kHat θ ρ hR hk hθ hρ0 hρ1
  let E : ℕ → Set ((Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ))) :=
    fun i ↦ {ω | transmissionRounds γthr γt C0 G N d0 d2 h ω = i}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (measurable_transmissionRounds γthr γt C0 G N d0 d2 h L) (measurableSet_singleton i)
  have hdecomp :
      (fun ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) ↦
        (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ)) =
      fun ω ↦ ∑ i ∈ Finset.Icc 1 L, (i : ℝ) * (E i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω
    let k := transmissionRounds γthr γt C0 G N d0 d2 h ω
    have hkmem : k ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr
      ⟨one_le_transmissionRounds _ _ _ _ _ _ _ _ ω,
       transmissionRounds_le _ _ _ _ _ _ _ _ hL ω⟩
    symm
    refine (Finset.sum_eq_single k (fun i _ hik ↦ by simp [show ω ∉ E i from fun h ↦ hik h.symm])
      (fun hk_abs ↦ absurd hkmem hk_abs)).trans ?_
    have hmem : ω ∈ E k := rfl
    simp [hmem, k]
  have hint : ∀ i ∈ Finset.Icc 1 L,
      Integrable (fun ω ↦ (i : ℝ) * (E i).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    fun i _ ↦ ((integrable_const (1 : ℝ)).indicator (hE_meas i)).const_mul (i : ℝ)
  rw [hdecomp, integral_finsetSum (Finset.Icc 1 L) hint, macAvgTransmissions_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hE_meas i), smul_eq_mul, mul_one,
    measureReal_transmissionRounds_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL hk hN
      hi.1 hi.2]

/-- Remark 2 (pathwise): without Code Combining (`L = 1`), every packet terminates after
`1` transmission round identically across the sample space. -/
@[simp]
theorem transmissionRounds_one (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ)
    (ω : (Fin 1 → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ))) :
    transmissionRounds γthr γt C0 G N d0 d2 h ω = 1 := by
  simp [transmissionRounds_def]

/-- Remark 2 (probabilistic): without Code Combining (`L = 1`), the expected number of
transmissions on `macChannelMeasure` equals `1`. -/
theorem avgTransmissions_one (R : ℝ) (S kHat : ℕ) (θ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γthr γt C0 G : ℝ) (N : ℕ) (d0 d2 h : ℝ)
    (hR : 0 < R) (hk : 1 ≤ kHat) (hθ : 0 < θ) :
    ∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ)
        ∂(macChannelMeasure R S 1 kHat θ ρ hρ0 hρ1) = 1 := by
  have hprob := isProbabilityMeasure_macChannelMeasure R S 1 kHat θ ρ hR hk hθ hρ0 hρ1
  simp [transmissionRounds_one]

/-- Remark 2 (formula): at `L = 1`, `paperMacAvgTransmissions q pc ps 1 = 1` whenever `pc 0 = 0`. -/
theorem paperAvgTransmissions_one (q : ℝ) (pc ps : ℕ → ℝ) (hpc0 : pc 0 = 0) :
    paperMacAvgTransmissions q pc ps 1 = 1 := by
  rw [paperMacAvgTransmissions_def]
  have h1 : (Finset.Icc 1 1 : Finset ℕ) = {1} := by decide
  rw [h1, Finset.sum_singleton, paperRoundTerminationProb_of_le le_rfl]
  simp [hpc0]

/-- Repaired Proposition 4 (packet decoding probability): on `macChannelMeasure`, the packet
decoding probability equals `macSuccessProb ((1 - ρ) ^ (S - 1)) ps L` with
`ps j = ccRoundSuccessFormulaRepaired R h θ w j kHat` from Theorem 1. -/
theorem measureReal_packetDecoded_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    (macChannelMeasure R S L kHat θ ρ hρ0 hρ1).real
        {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} =
      macSuccessProb ((1 - ρ) ^ (S - 1)) ps L := by
  intro w ps
  let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
  have hw : 0 < w := by dsimp only [w]; rw [snrThresholdParam_def]; positivity
  have hps : ∀ j, 1 ≤ j → ps j = pc j - pc (j - 1) :=
    fun _ hj ↦ ccRoundSuccessFormulaRepaired_eq_sub hj hk hR hθ hw
  let q : ℝ := macNoCollisionProb S ρ
  let μSlot := slotCleanMeasure L q (macNoCollisionProb_nonneg hρ1)
    (macNoCollisionProb_le_one hρ0 hρ1)
  let μChan := risChannelMeasure R L kHat θ
  let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
  have hprobSlot : IsProbabilityMeasure μSlot := isProbabilityMeasure_slotCleanMeasure L q
    (macNoCollisionProb_nonneg hρ1) (macNoCollisionProb_le_one hρ0 hρ1)
  have hprobChan : IsProbabilityMeasure μChan :=
    isProbabilityMeasure_risChannelMeasure (L := L) hR hk hθ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_macChannelMeasure R S L kHat θ ρ hR hk hθ hρ0 hρ1
  let A : ℕ → Set (Fin L → Bool) := fun m ↦ {c | cleanPrefixCount c L = m}
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) := fun m ↦
    {v | γthr ≤ ccInstSNR γt C0 G N d0 d2 h m v}
  have hset :
      {ω : (Fin L → Bool) × (EuclideanSpace ℝ (Fin 2) × (Fin L → ℝ)) |
          packetDecoded γthr γt C0 G N d0 d2 h ω = true} =
        ⋃ m ∈ Finset.Icc 1 L, A m ×ˢ B m := by
    ext ω
    simp only [Set.mem_ofPred_eq, packetDecoded_eq_true_iff, Set.mem_iUnion, Set.mem_prod,
      Finset.mem_Icc, A, B]
    exact ⟨fun ⟨hm1, hs⟩ ↦ ⟨cleanPrefixCount ω.1 L, ⟨hm1, cleanPrefixCount_le ω.1 L⟩, rfl, hs⟩,
      fun ⟨_, ⟨hm1, _⟩, rfl, hs⟩ ↦ ⟨hm1, hs⟩⟩
  have hsum_icc :
      μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} =
        ∑ m ∈ Finset.range (L + 1),
          (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m * pc m := by
    rw [hset, measureReal_biUnion_finset (μ := μ) (f := fun m ↦ A m ×ˢ B m)
      (fun m₁ _ m₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1))
      (fun m _ ↦ MeasurableSet.prod MeasurableSet.of_discrete
        (measurableSet_le measurable_const (measurable_ccInstSNR γt C0 G N d0 d2 h m L)))
      (fun _ _ ↦ measure_ne_top μ _)]
    have hico : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := rfl
    rw [hico, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos L)]
    dsimp only [pc]
    rw [ccCoverageProbFormula_zero R h θ w kHat, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    change (μSlot.prod μChan).real (A m ×ˢ B m) = _
    rw [measureReal_prod_prod,
      measureReal_cleanPrefixCount_eq (macNoCollisionProb_nonneg hρ1)
        (macNoCollisionProb_le_one hρ0 hρ1) le_rfl (Nat.lt_succ_iff.mp hm.2),
      ccCoverageProb_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hm.1 (Nat.lt_succ_iff.mp hm.2) hk hN]
  have hbin_one :
      (∑ m ∈ Finset.range (L + 1), (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m) = 1 := by
    calc (∑ m ∈ Finset.range (L + 1), (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m)
        = ∑ m ∈ Finset.range (L + 1), q ^ m * (1 - q) ^ (L - m) * (L.choose m : ℝ) :=
          Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (q + (1 - q)) ^ L := (add_pow q (1 - q) L).symm
      _ = 1 := by simp
  have hall_fail := macSuccessProb_add_allFail_eq_one q pc ps
    (ccCoverageProbFormula_zero R h θ w kHat) hps hL
  have hsplit :
      (∑ m ∈ Finset.range (L + 1),
          (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m * (1 - pc m)) =
        (∑ m ∈ Finset.range (L + 1), (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m) -
          ∑ m ∈ Finset.range (L + 1), (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m * pc m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum_icc]
  change (∑ m ∈ Finset.range (L + 1),
    (L.choose m : ℝ) * (1 - q) ^ (L - m) * q ^ m * pc m) = macSuccessProb q ps L
  linarith

/-- Repaired Proposition 4 (average throughput, Eq. (36)): expresses `avgThroughputFormula`
evaluated on the actual `macChannelMeasure` expectation and decoding probability in terms of
`macAvgTransmissions`, `macSuccessProb`, and `ccRoundSuccessFormulaRepaired` (Theorem 1). -/
theorem avgThroughput_mac_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N)
    (B : ℝ) :
    let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    avgThroughputFormula B γthr
        (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂μ)
        (μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true}) =
      avgThroughputFormula B γthr
        (macAvgTransmissions ((1 - ρ) ^ (S - 1)) pc ps L)
        (macSuccessProb ((1 - ρ) ^ (S - 1)) ps L) := by
  dsimp only
  rw [integral_transmissionRounds_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL hk hN,
    measureReal_packetDecoded_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL hk hN]

/-- Repaired Proposition 5 (average data per flight, Eq. (38)): end-to-end closed-form
expression for average data per flight in terms of total equivalent UAV weight `W`,
`macAvgTransmissions`, `macSuccessProb`, and `ccRoundSuccessFormulaRepaired` (Theorem 1). -/
theorem avgDataPerFlight_mac_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N)
    (Bc B W Ptxrx Pcirc : ℝ) :
    let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    avgDataPerFlightFormula Bc B γthr
        (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂μ)
        (μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true})
        (totalUavPower (thrustPower W) Ptxrx Pcirc) =
      (Bc * B * Real.logb 2 (1 + γthr)) /
        (macAvgTransmissions ((1 - ρ) ^ (S - 1)) pc ps L *
          (4 * W ^ 2 + 86 * W - 21.2 + Ptxrx + Pcirc)) *
        macSuccessProb ((1 - ρ) ^ (S - 1)) ps L := by
  dsimp only
  rw [integral_transmissionRounds_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL hk hN,
    measureReal_packetDecoded_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL hk hN]
  exact avgDataPerFlight_eq Bc B γthr _ _ W Ptxrx Pcirc

/-- End-to-end closed-form expression for average data per flight parameterized directly by the
RIS element count `N`, UAV physical parameters, and `ccRoundSuccessFormulaRepaired` (Theorem 1). -/
theorem avgDataPerFlightOfN_mac_eq
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL : 1 ≤ L) (hk : 1 ≤ kHat) (hN : 1 ≤ N)
    (Bc B Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc : ℝ) :
    let μ := macChannelMeasure R S L kHat θ ρ hρ0 hρ1
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    avgDataPerFlightFormula Bc B γthr
        (∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂μ)
        (μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true})
        (totalUavPowerOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g Ptxrx Pcirc N) =
      (Bc * B * Real.logb 2 (1 + γthr)) /
        (macAvgTransmissions ((1 - ρ) ^ (S - 1)) pc ps L *
          (4 * (totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N) ^ 2 +
            86 * totalUavWeightOfN Uw Bw Ew Tmax vUav Smax rhoAir va Cd elemArea g N -
            21.2 + Ptxrx + Pcirc)) *
        macSuccessProb ((1 - ρ) ^ (S - 1)) ps L := by
  dsimp only
  rw [totalUavPowerOfN_def]
  exact avgDataPerFlight_mac_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL hk hN
    Bc B _ Ptxrx Pcirc

/-! ### 3. Agreement for `L ≤ 2` and Probabilistic Counterexamples for `L = 3` -/

private lemma coverageProbTerm_pos {R : ℝ} (hR : 0 < R) (h : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {w : ℝ} (hw : 0 < w) (i : ℕ) :
    0 < (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
      TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ) := by
  have hi1 : (0 : ℝ) < (i + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  have hx0 : 0 ≤ h ^ 2 / θ * w := by positivity
  have hlt : h ^ 2 / θ * w < (h ^ 2 + R ^ 2) / θ * w := by
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hθ) hw
  have hmono := TauCeti.strictMonoOn_lowerIncompleteGamma hi1 hx0 (hx0.trans hlt.le) hlt
  exact div_pos (sub_pos.mpr hmono) (Nat.cast_pos.mpr (Nat.factorial_pos i))

/-- Strict positivity of `coverageProbFormula` for positive system parameters and `1 ≤ kHat`. -/
theorem coverageProbFormula_pos {R : ℝ} (h : ℝ) {θ w : ℝ} {kHat : ℕ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) (hk : 1 ≤ kHat) :
    0 < coverageProbFormula R h θ w kHat := by
  rw [coverageProbFormula_def]
  have hpref : 0 < θ / (R ^ 2 * w) := by positivity
  have hsum :
      0 < ∑ i ∈ Finset.range kHat,
        (TauCeti.lowerIncompleteGamma (i + 1 : ℕ) ((h ^ 2 + R ^ 2) / θ * w) -
          TauCeti.lowerIncompleteGamma (i + 1 : ℕ) (h ^ 2 / θ * w)) / (i.factorial : ℝ) :=
    Finset.sum_pos' (fun i _ ↦ (coverageProbTerm_pos hR h hθ hw i).le)
      ⟨0, Finset.mem_range.mpr hk, coverageProbTerm_pos hR h hθ hw 0⟩
  exact mul_pos hpref hsum

/-- Strict upper bound `coverageProbFormula < 1` for positive system parameters and `1 ≤ kHat`. -/
theorem coverageProbFormula_lt_one {R h θ w : ℝ} {kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) (hk : 1 ≤ kHat) :
    coverageProbFormula R h θ w kHat < 1 := by
  let P := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 2)) R
  let Q := ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹
  have hprobP : IsProbabilityMeasure P :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure hR.le
  have hkpos : (0 : ℝ) < kHat := Nat.cast_pos.mpr hk
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hprobQ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hkpos hθinv
  rw [← gammaDiskCoverage_eq hR hh hθ hw hk]
  have hsub :
      {ω : EuclideanSpace ℝ (Fin 2) × ℝ | w ≤ (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2} ⊆
        Set.univ ×ˢ Set.Ici (w * h ^ 2) := by
    rintro ω hω
    have hω' : w ≤ (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2 := hω
    refine ⟨Set.mem_univ _, ?_⟩
    have hinv_le : (sensorUavDist h ω.1)⁻¹ ^ 2 ≤ (h ^ 2)⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hh)
        (sq_le_sq' (by linarith [le_sensorUavDist hh.le ω.1]) (le_sensorUavDist hh.le ω.1))
    have hω2_pos : 0 < ω.2 := by
      by_contra hnot
      have hle0 : (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hnot)
      linarith
    have hle : w ≤ (h ^ 2)⁻¹ * ω.2 :=
      hω'.trans (mul_le_mul_of_nonneg_right hinv_le hω2_pos.le)
    rw [← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hh)] at hle
    exact hle
  have hQ_Ici : Q.real (Set.Ici (w * h ^ 2)) = Q.real (Set.Ioi (w * h ^ 2)) := by
    have hIci_eq : Set.Ici (w * h ^ 2) = Set.Ioi (w * h ^ 2) ∪ {w * h ^ 2} := by
      ext z; simp [le_iff_lt_or_eq, or_comm]
    rw [measureReal_def, measureReal_def, hIci_eq,
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl _)) (measurableSet_singleton _),
      measure_singleton, add_zero]
  have hmono := measureReal_mono (μ := P.prod Q) hsub
  rw [measureReal_prod_prod, probReal_univ, one_mul, hQ_Ici] at hmono
  change (P.prod Q).real {ω | w ≤ (sensorUavDist h ω.1)⁻¹ ^ 2 * ω.2} ≤
    (ProbabilityTheory.gammaMeasure (kHat : ℝ) θ⁻¹).real (Set.Ioi (w * h ^ 2)) at hmono
  rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure hkpos hθinv (w * h ^ 2)] at hmono
  have hreg_pos : 0 < TauCeti.regularizedGamma (kHat : ℝ) (θ⁻¹ * (w * h ^ 2)) :=
    TauCeti.regularizedGamma_pos hkpos (by positivity)
  linarith

/-- Strict monotonicity of `coverageProbFormula` in the integer shape parameter `K`. -/
theorem coverageProbFormula_strictMono_shape {R : ℝ} (h : ℝ) {θ w : ℝ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) {K₁ K₂ : ℕ} (hK : K₁ < K₂) :
    coverageProbFormula R h θ w K₁ < coverageProbFormula R h θ w K₂ := by
  rw [coverageProbFormula_def, coverageProbFormula_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact Finset.sum_lt_sum_of_subset (Finset.range_mono hK.le)
    (Finset.mem_range.mpr hK) (Finset.notMem_range_self)
    (coverageProbTerm_pos hR h hθ hw K₁)
    (fun i _ _ ↦ (coverageProbTerm_pos hR h hθ hw i).le)

/-- Strict positivity of `ccCoverageProbFormula` for positive parameters, `1 ≤ l`, and `1 ≤ kHat`.
-/
theorem ccCoverageProbFormula_pos {R : ℝ} (h : ℝ) {θ w : ℝ} {l kHat : ℕ}
    (hR : 0 < R) (hθ : 0 < θ) (hw : 0 < w) (hl : 1 ≤ l) (hk : 1 ≤ kHat) :
    0 < ccCoverageProbFormula R h θ w l kHat := by
  rw [ccCoverageProbFormula_def]
  exact coverageProbFormula_pos h hR hθ hw (Nat.mul_pos hl hk)

/-- Strict upper bound `ccCoverageProbFormula < 1` for positive parameters, `1 ≤ l`, and
`1 ≤ kHat`. -/
theorem ccCoverageProbFormula_lt_one {R h θ w : ℝ} {l kHat : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hw : 0 < w) (hl : 1 ≤ l) (hk : 1 ≤ kHat) :
    ccCoverageProbFormula R h θ w l kHat < 1 := by
  rw [ccCoverageProbFormula_def]
  exact coverageProbFormula_lt_one hR hh hθ hw (Nat.mul_pos hl hk)

/-- Agreement of the paper's un-binomialed average transmission formula with the true expected
transmission count on `macChannelMeasure` for `L ≤ 2`. -/
theorem paperAvgTransmissions_eq_integral_of_le_two
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL1 : 1 ≤ L) (hL2 : L ≤ 2)
    (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    paperMacAvgTransmissions ((1 - ρ) ^ (S - 1)) pc ps L =
      ∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ)
        ∂(macChannelMeasure R S L kHat θ ρ hρ0 hρ1) := by
  dsimp only
  rw [integral_transmissionRounds_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL1 hk hN,
    paperMacAvgTransmissions_eq_of_le_two hL2]

/-- Agreement of the paper's un-binomialed decoding probability formula with the true decoding
probability on `macChannelMeasure` for `L ≤ 2`. -/
theorem paperSuccessProb_eq_measureReal_of_le_two
    {R h θ γthr γt C0 G d0 d2 ρ : ℝ} {S L kHat N : ℕ}
    (hR : 0 < R) (hh : 0 < h) (hθ : 0 < θ) (hγthr : 0 < γthr) (hγt : 0 < γt)
    (hC0 : 0 < C0) (hG : 0 < G) (hd0 : 0 < d0) (hd2 : 0 < d2)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hL1 : 1 ≤ L) (hL2 : L ≤ 2)
    (hk : 1 ≤ kHat) (hN : 1 ≤ N) :
    let w := snrThresholdParam γthr d2 γt d0 C0 G N
    let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
    paperMacSuccessProb ((1 - ρ) ^ (S - 1)) ps L =
      (macChannelMeasure R S L kHat θ ρ hρ0 hρ1).real
        {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} := by
  dsimp only
  rw [measureReal_packetDecoded_eq hR hh hθ hγthr hγt hC0 hG hd0 hd2 hρ0 hρ1 hL1 hk hN,
    paperMacSuccessProb_eq_of_le_two hL2]

private lemma sum_paperRoundTerminationProb_three_sub (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) (hps1 : ps 1 = pc 1 - pc 0) (hps2 : ps 2 = pc 2 - pc 1) :
    1 - ∑ i ∈ Finset.Icc 1 3, paperRoundTerminationProb q pc ps 3 i =
      (1 - q) * q * (1 - pc 1) := by
  simp_rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    paperRoundTerminationProb_of_lt (by omega : 1 < 3),
    paperRoundTerminationProb_of_lt (by omega : 2 < 3),
    paperRoundTerminationProb_of_le (by omega : 3 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hps1, hps2]
  rw [hpc0]; ring

private lemma paperMacAvgTransmissions_three_sub (q : ℝ) (pc ps : ℕ → ℝ)
    (hpc0 : pc 0 = 0) (hps1 : ps 1 = pc 1 - pc 0) (hps2 : ps 2 = pc 2 - pc 1) :
    macAvgTransmissions q pc ps 3 - paperMacAvgTransmissions q pc ps 3 =
      3 * (1 - q) * q * (1 - pc 1) := by
  simp_rw [macAvgTransmissions_def, paperMacAvgTransmissions_def,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    roundTerminationProb_of_lt (by omega : 1 < 3),
    roundTerminationProb_of_lt (by omega : 2 < 3),
    roundTerminationProb_of_le (by omega : 3 ≤ 3),
    paperRoundTerminationProb_of_lt (by omega : 1 < 3),
    paperRoundTerminationProb_of_lt (by omega : 2 < 3),
    paperRoundTerminationProb_of_le (by omega : 3 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hps1, hps2]
  rw [hpc0]; norm_num; ring

private lemma paperMacSuccessProb_three_sub (q : ℝ) (ps : ℕ → ℝ) :
    macSuccessProb q ps 3 - paperMacSuccessProb q ps 3 = (1 - q) * q ^ 2 * ps 2 := by
  simp_rw [macSuccessProb_def, paperMacSuccessProb_def,
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
  norm_num; ring

/-- Genuine probabilistic counterexample at `L = 3` on `macChannelMeasure` (`S = 2`, `ρ = 1 / 2`,
`R = 1`, `h = 1`, `θ = 1`, `γthr = 1`, `γt = 1`, `C0 = 1`, `G = 1`, `N = 1`, `d0 = 1`, `d2 = 1`,
`kHat = 1`): proves that `0 < pc 1 < 1` and simultaneously that the paper's un-binomialed
formulas strictly underestimate the true expected transmissions and decoding probability on
`macChannelMeasure` while failing to sum to `1`. -/
theorem exists_genuine_counterexample_propositions_3_4 :
    ∃ (R h θ γthr γt C0 G d0 d2 ρ : ℝ) (S kHat N : ℕ)
      (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1),
      0 < R ∧ 0 < h ∧ 0 < θ ∧ 0 < γthr ∧ 0 < γt ∧ 0 < C0 ∧ 0 < G ∧ 0 < d0 ∧ 0 < d2 ∧
      1 ≤ S ∧ 1 ≤ kHat ∧ 1 ≤ N ∧
      let μ := macChannelMeasure R S 3 kHat θ ρ hρ0 hρ1
      let q := (1 - ρ) ^ (S - 1)
      let w := snrThresholdParam γthr d2 γt d0 C0 G N
      let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula R h θ w j kHat
      let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired R h θ w j kHat
      0 < pc 1 ∧ pc 1 < 1 ∧
      paperMacAvgTransmissions q pc ps 3 <
        ∫ ω, (transmissionRounds γthr γt C0 G N d0 d2 h ω : ℝ) ∂μ ∧
      paperMacSuccessProb q ps 3 <
        μ.real {ω | packetDecoded γthr γt C0 G N d0 d2 h ω = true} ∧
      (∑ i ∈ Finset.Icc 1 3, paperRoundTerminationProb q pc ps 3 i) < 1 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine ⟨1, 1, 1, 1, 1, 1, 1, 1, 1, 1 / 2, 2, 1, 1, h0, h1,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, zero_lt_one, by omega, by omega, by omega, ?_⟩
  dsimp only
  let w : ℝ := snrThresholdParam 1 1 1 1 1 1 1
  let pc : ℕ → ℝ := fun j ↦ ccCoverageProbFormula 1 1 1 w j 1
  let ps : ℕ → ℝ := fun j ↦ ccRoundSuccessFormulaRepaired 1 1 1 w j 1
  have hw_pos : 0 < w := by dsimp only [w]; rw [snrThresholdParam_def]; norm_num
  have hps1_eq : ps 1 = pc 1 - pc 0 :=
    ccRoundSuccessFormulaRepaired_eq_sub le_rfl le_rfl zero_lt_one zero_lt_one hw_pos
  have hps2_eq : ps 2 = pc 2 - pc 1 :=
    ccRoundSuccessFormulaRepaired_eq_sub (by omega : 1 ≤ 2) le_rfl zero_lt_one zero_lt_one hw_pos
  have hpc1_pos : 0 < pc 1 :=
    ccCoverageProbFormula_pos 1 zero_lt_one zero_lt_one hw_pos le_rfl le_rfl
  have hpc1_lt : pc 1 < 1 :=
    ccCoverageProbFormula_lt_one zero_lt_one zero_lt_one zero_lt_one hw_pos le_rfl le_rfl
  have hps2_pos : 0 < ps 2 := by
    rw [hps2_eq]
    dsimp only [pc]
    rw [ccCoverageProbFormula_def, ccCoverageProbFormula_def]
    exact sub_pos.mpr (coverageProbFormula_strictMono_shape 1
      zero_lt_one zero_lt_one hw_pos (by omega : 1 * 1 < 2 * 1))
  have hint_eq := integral_transmissionRounds_eq
    (R := 1) (h := 1) (θ := 1) (γthr := 1) (γt := 1) (C0 := 1) (G := 1)
    (d0 := 1) (d2 := 1) (ρ := 1 / 2) (S := 2) (L := 3) (kHat := 1) (N := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one h0 h1 (by omega) (by omega) (by omega)
  have hdec_eq := measureReal_packetDecoded_eq
    (R := 1) (h := 1) (θ := 1) (γthr := 1) (γt := 1) (C0 := 1) (G := 1)
    (d0 := 1) (d2 := 1) (ρ := 1 / 2) (S := 2) (L := 3) (kHat := 1) (N := 1)
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one h0 h1 (by omega) (by omega) (by omega)
  have hsub1 := sum_paperRoundTerminationProb_three_sub ((1 - (1 / 2 : ℝ)) ^ (2 - 1)) pc ps
    (ccCoverageProbFormula_zero 1 1 1 w 1) hps1_eq hps2_eq
  have hsub2 := paperMacAvgTransmissions_three_sub ((1 - (1 / 2 : ℝ)) ^ (2 - 1)) pc ps
    (ccCoverageProbFormula_zero 1 1 1 w 1) hps1_eq hps2_eq
  have hsub3 := paperMacSuccessProb_three_sub ((1 - (1 / 2 : ℝ)) ^ (2 - 1)) ps
  norm_num at hsub1 hsub2 hsub3
  change 0 < pc 1 ∧ pc 1 < 1 ∧
    paperMacAvgTransmissions ((1 - (1 / 2 : ℝ)) ^ (2 - 1)) pc ps 3 < _ ∧
    paperMacSuccessProb ((1 - (1 / 2 : ℝ)) ^ (2 - 1)) ps 3 < _ ∧
    (∑ i ∈ Finset.Icc 1 3,
      paperRoundTerminationProb ((1 - (1 / 2 : ℝ)) ^ (2 - 1)) pc ps 3 i) < 1
  rw [hint_eq, hdec_eq]; norm_num
  have hps2_pos' : 0 < ps 2 := hps2_pos
  dsimp only [w, pc, ps] at hsub1 hsub2 hsub3 hpc1_pos hpc1_lt hps2_pos' ⊢
  simp only [snrThresholdParam_one] at hsub1 hsub2 hsub3 hpc1_pos hpc1_lt hps2_pos' ⊢
  exact ⟨hpc1_pos, hpc1_lt, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2208_06016
