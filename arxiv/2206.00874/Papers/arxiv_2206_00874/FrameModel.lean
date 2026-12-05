module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang, He Chen, "Age of Information in
   Reservation Multi-Access Networks with Stochastic Arrivals", arXiv:2206.00874 (v1),
   https://arxiv.org/abs/2206.00874. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2206_00874.Occupancy
public import Papers.arxiv_2206_00874.SystemModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Frame FSA-RD Probability Model, Lemma 1, and Corollary 1

This module formalizes the single-frame probabilistic model of Frame Slotted ALOHA with Reservation
and Data slots (FSA-RD) under standard Lean axioms.

Given `N` symmetric users, frame length `M`, `V` contention mini-slots, per-slot Bernoulli status
arrival probability `ρ`, and reservation probability `γ`, we build `FrameOutcome N M V` with
`frameMeasure`, define the protocol observables (`hasPacket`, `reserves`, `singletonMiniSlots`,
`miniSlotRank`, `succeeds`, `transmissionOffset`, `generationAge`, `serviceTime`), prove
`lemma1_successProb`, `corollary1_dataSlotProb`, `sum_dataSlotProb_eq_successProb`, and
`successProbFormula_pos`, and connect `FrameOutcome` and `frameMeasure` directly to `SystemModel`
(`packetAvailProb_eq_frameArrivalProb`, `userArrWeight_eq_slotConfigProb`,
`prob_hasPacket_eq_slotArrivalMeasure`, `prob_reserves_eq_frameReserveProb`,
`card_succeeds_eq_assignedUsers`, `card_succeeds_le_dataSlotCount`, and
`card_succeeds_add_wastedDataSlots`).
-/

public section

namespace Papers.arxiv_2206_00874

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

/-! ### Single-Frame Sample Space and Probability Measure -/

/-- Single-frame sample space for `N` users, frame length `M`, and `V` contention mini-slots:
`(arrivals, reservationCoins, miniSlotChoices)`. -/
abbrev FrameOutcome (N M V : ℕ) :=
  (Fin N → Fin M → Bool) × (Fin N → Bool) × (Fin N → Fin V)

/-- Bernoulli probability measure on `Bool` assigning mass `q` to `true` and `1 - q` to `false`. -/
noncomputable def bernoulliBoolMeasure (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨q, hq0, hq1⟩

/-- Definitional unfolding of `bernoulliBoolMeasure`. -/
lemma bernoulliBoolMeasure_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliBoolMeasure q hq0 hq1 =
      ProbabilityTheory.bernoulliMeasure true false ⟨q, hq0, hq1⟩ := by
  rfl

/-- `bernoulliBoolMeasure` is a probability measure. -/
instance isProbabilityMeasure_bernoulliBoolMeasure (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q hq0 hq1) := by
  unfold bernoulliBoolMeasure
  infer_instance

/-- The real probability mass of `{true}` under `bernoulliBoolMeasure q` is `q`. -/
theorem bernoulliBoolMeasure_real_true (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliBoolMeasure q hq0 hq1).real {true} = q := by
  simp [bernoulliBoolMeasure]

/-- The real probability mass of `{false}` under `bernoulliBoolMeasure q` is `1 - q`. -/
theorem bernoulliBoolMeasure_real_false (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliBoolMeasure q hq0 hq1).real {false} = 1 - q := by
  simp [bernoulliBoolMeasure]

private lemma isProbabilityMeasure_uniformFin {V : ℕ} (hV : 1 ≤ V) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin V))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  have hVne : (V : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : V ≠ 0)
  simp [ENNReal.div_self hVne (ENNReal.natCast_ne_top V)]

/-- Product probability measure on `FrameOutcome N M V` modeling i.i.d. Bernoulli(`ρ`) status
arrivals across `(Fin N, Fin M)`, i.i.d. Bernoulli(`γ`) reservation coin flips across `Fin N`,
and i.i.d. uniform mini-slot choices in `Fin V` across `Fin N`. -/
noncomputable def frameMeasure (N M V : ℕ) (_hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : Measure (FrameOutcome N M V) :=
  (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin M ↦ bernoulliBoolMeasure ρ hρ0 hρ1).prod
    ((Measure.pi fun _ : Fin N ↦ bernoulliBoolMeasure γ hγ0 hγ1).prod
      (Measure.pi fun _ : Fin N ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin V))))

/-- Definitional unfolding of `frameMeasure`. -/
lemma frameMeasure_def (N M V : ℕ) (hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 =
      (Measure.pi fun _ : Fin N ↦
          Measure.pi fun _ : Fin M ↦ bernoulliBoolMeasure ρ hρ0 hρ1).prod
        ((Measure.pi fun _ : Fin N ↦ bernoulliBoolMeasure γ hγ0 hγ1).prod
          (Measure.pi fun _ : Fin N ↦
            Measure.uniformOfFinset (Finset.univ : Finset (Fin V)))) := by
  rfl

/-- `frameMeasure` is a probability measure whenever `1 ≤ V` and `ρ, γ ∈ [0, 1]`. -/
instance isProbabilityMeasure_frameMeasure (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsProbabilityMeasure (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin V))) :=
    isProbabilityMeasure_uniformFin hV
  unfold frameMeasure
  infer_instance

private lemma real_pi_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i) : (Measure.pi μ).real {f} = ∏ i, (μ i).real {f i} := by
  have hs : ({f} : Set (∀ i, α i)) = Set.univ.pi fun i ↦ {f i} := by ext g; simp [funext_iff]
  rw [measureReal_def, hs, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- Exact singleton probability mass under `frameMeasure`. -/
theorem frameMeasure_real_singleton (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ω : FrameOutcome N M V) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω} =
      (∏ u : Fin N, ∏ s : Fin M, if ω.1 u s = true then ρ else 1 - ρ) *
      (∏ u : Fin N, if ω.2.1 u = true then γ else 1 - γ) *
      ((V : ℝ)⁻¹) ^ N := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin V))) :=
    isProbabilityMeasure_uniformFin hV
  rcases ω with ⟨a, b, c⟩
  have hprod : ({(a, (b, c))} : Set (FrameOutcome N M V)) = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨a', b', c'⟩; simp
  unfold frameMeasure
  rw [hprod, measureReal_def, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  change (Measure.pi _).real {a} * ((Measure.pi _).real {b} * (Measure.pi _).real {c}) = _
  rw [real_pi_singleton, real_pi_singleton, real_pi_singleton]
  have hA :
      (∏ u : Fin N, (Measure.pi fun _ : Fin M ↦ bernoulliBoolMeasure ρ hρ0 hρ1).real {a u}) =
      ∏ u : Fin N, ∏ s : Fin M, if a u s = true then ρ else 1 - ρ :=
    Finset.prod_congr rfl fun u _ ↦ by
      rw [real_pi_singleton]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      cases a u s <;> simp [bernoulliBoolMeasure_real_false, bernoulliBoolMeasure_real_true]
  have hB :
      (∏ u : Fin N, (bernoulliBoolMeasure γ hγ0 hγ1).real {b u}) =
      ∏ u : Fin N, if b u = true then γ else 1 - γ :=
    Finset.prod_congr rfl fun u _ ↦ by
      cases b u <;> simp [bernoulliBoolMeasure_real_false, bernoulliBoolMeasure_real_true]
  have hC :
      (∏ u : Fin N, (Measure.uniformOfFinset (Finset.univ : Finset (Fin V))).real {c u}) =
      ((V : ℝ)⁻¹) ^ N := by
    have h1 : ∀ u : Fin N,
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin V))).real {c u} = (V : ℝ)⁻¹ := by
      intro u
      rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _)]
      simp [ENNReal.toReal_inv]
    simp [h1]
  rw [hA, hB, hC, mul_assoc]

/-! ### Exact FSA-RD Protocol Observables -/

/-- Indicator `I_u`: `true` iff user `u` generated at least one status update during the frame. -/
def hasPacket {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) : Bool :=
  decide (∃ s : Fin M, ω.1 u s = true)

/-- Indicator `J_u`: `true` iff user `u` has a packet and decides to make a reservation. -/
def reserves {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) : Bool :=
  hasPacket ω u && ω.2.1 u

/-- The finset of contention mini-slots chosen by exactly one reserving user. -/
def singletonMiniSlots {N M V : ℕ} (ω : FrameOutcome N M V) : Finset (Fin V) :=
  Finset.univ.filter fun v ↦
    (Finset.univ.filter fun u : Fin N ↦ reserves ω u = true ∧ ω.2.2 u = v).card = 1

/-- Zero-based order rank of mini-slot `v` among the collision-free (singleton) mini-slots. -/
def miniSlotRank {N M V : ℕ} (ω : FrameOutcome N M V) (v : Fin V) : ℕ :=
  ((singletonMiniSlots ω).filter (· < v)).card

/-- Indicator `I_a^u`: `true` iff user `u` reserves a collision-free mini-slot whose rank is
strictly below the number `M - 1` of data slots. -/
def succeeds {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) : Bool :=
  decide (reserves ω u = true ∧ ω.2.2 u ∈ singletonMiniSlots ω ∧
    miniSlotRank ω (ω.2.2 u) < M - 1)

/-- Transmission offset `α_u ∈ {2, …, M}` within the transmission frame. -/
def transmissionOffset {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) : ℕ :=
  miniSlotRank ω (ω.2.2 u) + 2

/-- Generation age `l_u ∈ {1, …, M}` from the latest arrival in the generation frame until the
end of that frame, or `0` if no packet arrived. -/
def generationAge {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) : ℕ :=
  if h : (Finset.univ.filter fun s : Fin M ↦ ω.1 u s = true).Nonempty then
    M - ((Finset.univ.filter fun s : Fin M ↦ ω.1 u s = true).max' h).val
  else 0

/-- Total service time `S_u = l_u + α_u` of user `u`'s status update. -/
def serviceTime {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) : ℕ :=
  generationAge ω u + transmissionOffset ω u

/-- Definitional unfolding of `hasPacket`. -/
lemma hasPacket_def {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    hasPacket ω u = decide (∃ s : Fin M, ω.1 u s = true) := by rfl

/-- Definitional unfolding of `reserves`. -/
lemma reserves_def {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    reserves ω u = (hasPacket ω u && ω.2.1 u) := by rfl

/-- Definitional unfolding of `singletonMiniSlots`. -/
lemma singletonMiniSlots_def {N M V : ℕ} (ω : FrameOutcome N M V) :
    singletonMiniSlots ω = Finset.univ.filter fun v ↦
      (Finset.univ.filter fun u : Fin N ↦ reserves ω u = true ∧ ω.2.2 u = v).card = 1 := by rfl

/-- Definitional unfolding of `miniSlotRank`. -/
lemma miniSlotRank_def {N M V : ℕ} (ω : FrameOutcome N M V) (v : Fin V) :
    miniSlotRank ω v = ((singletonMiniSlots ω).filter (· < v)).card := by rfl

/-- Definitional unfolding of `succeeds`. -/
lemma succeeds_def {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    succeeds ω u = decide (reserves ω u = true ∧ ω.2.2 u ∈ singletonMiniSlots ω ∧
      miniSlotRank ω (ω.2.2 u) < M - 1) := by rfl

/-- Definitional unfolding of `transmissionOffset`. -/
lemma transmissionOffset_def {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    transmissionOffset ω u = miniSlotRank ω (ω.2.2 u) + 2 := by rfl

/-- Definitional unfolding of `generationAge`. -/
lemma generationAge_def {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    generationAge ω u =
      if h : (Finset.univ.filter fun s : Fin M ↦ ω.1 u s = true).Nonempty then
        M - ((Finset.univ.filter fun s : Fin M ↦ ω.1 u s = true).max' h).val
      else 0 := by rfl

/-- Definitional unfolding of `serviceTime`. -/
lemma serviceTime_def {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    serviceTime ω u = generationAge ω u + transmissionOffset ω u := by rfl

/-- Successful transmission requires making a reservation. -/
lemma succeeds_implies_reserves {N M V : ℕ} {ω : FrameOutcome N M V} {u : Fin N}
    (h : succeeds ω u = true) : reserves ω u = true := by
  simp only [succeeds, decide_eq_true_eq] at h; exact h.1

/-- Making a reservation requires having a packet to transmit. -/
lemma reserves_implies_hasPacket {N M V : ℕ} {ω : FrameOutcome N M V} {u : Fin N}
    (h : reserves ω u = true) : hasPacket ω u = true := by
  simp only [reserves, Bool.and_eq_true] at h; exact h.1

/-- The reservation event `{reserves ω u = true}` coincides with the joint event
`{reserves ω u = true ∧ hasPacket ω u = true}`. -/
lemma set_reserves_eq_inter_hasPacket {N M V : ℕ} (u : Fin N) :
    {ω : FrameOutcome N M V | reserves ω u = true} =
      {ω | reserves ω u = true ∧ hasPacket ω u = true} := by
  ext ω
  exact ⟨fun h ↦ ⟨h, reserves_implies_hasPacket h⟩, fun h ↦ h.1⟩

/-- Whenever user `u` has a packet, its generation age lies in `{1, …, M}`. -/
lemma generationAge_mem_Icc {N M V : ℕ} {ω : FrameOutcome N M V} {u : Fin N}
    (h : hasPacket ω u = true) : 1 ≤ generationAge ω u ∧ generationAge ω u ≤ M := by
  simp only [hasPacket, decide_eq_true_eq] at h
  rcases h with ⟨s, hs⟩
  have hne : (Finset.univ.filter fun s : Fin M ↦ ω.1 u s = true).Nonempty :=
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
  simp only [generationAge, hne, ↓reduceDIte]
  have hlt := ((Finset.univ.filter fun s : Fin M ↦ ω.1 u s = true).max' hne).isLt
  omega

/-- Whenever user `u` succeeds in transmission, its transmission offset lies in `{2, …, M}`. -/
lemma transmissionOffset_mem_Icc {N M V : ℕ} {ω : FrameOutcome N M V} {u : Fin N}
    (h : succeeds ω u = true) : 2 ≤ transmissionOffset ω u ∧ transmissionOffset ω u ≤ M := by
  simp only [succeeds, decide_eq_true_eq] at h
  simp only [transmissionOffset]; omega

/-! ### Closed-Form Analytical Formulas -/

/-- Probability `p = 1 - (1 - ρ)^M` that a user generates at least one packet in a frame. -/
def packetAvailProb (M : ℕ) (ρ : ℝ) : ℝ :=
  1 - (1 - ρ) ^ M

/-- Definitional unfolding of `packetAvailProb`. -/
lemma packetAvailProb_def (M : ℕ) (ρ : ℝ) :
    packetAvailProb M ρ = 1 - (1 - ρ) ^ M := by rfl

/-- Closed-form conditional probability `p_s` that a reserving user successfully transmits its
status update in a frame. -/
noncomputable def successProbFormula (N M V : ℕ) (ρ γ : ℝ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 0 (N - 1),
    ∑ n₂ ∈ Finset.Icc 0 n₁,
      ∑ n₃ ∈ Finset.Icc 1 (min V (n₂ + 1)),
        ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
          (packetAvailProb M ρ) ^ n₁ *
        (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
        ((min n₃ (M - 1) : ℕ) : ℝ) / ((n₂ + 1 : ℕ) : ℝ) *
        szpankowskiProb (n₂ + 1) V n₃

/-- Definitional unfolding of `successProbFormula`. -/
lemma successProbFormula_def (N M V : ℕ) (ρ γ : ℝ) :
    successProbFormula N M V ρ γ =
      ∑ n₁ ∈ Finset.Icc 0 (N - 1),
        ∑ n₂ ∈ Finset.Icc 0 n₁,
          ∑ n₃ ∈ Finset.Icc 1 (min V (n₂ + 1)),
            ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
              (packetAvailProb M ρ) ^ n₁ *
            (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
            ((min n₃ (M - 1) : ℕ) : ℝ) / ((n₂ + 1 : ℕ) : ℝ) *
            szpankowskiProb (n₂ + 1) V n₃ := by rfl

/-- Closed-form conditional probability `φ_α` that a reserving user successfully transmits its
status update in data slot `α - 1` (`α ∈ {2, …, M}`). -/
noncomputable def dataSlotProbFormula (N M V : ℕ) (ρ γ : ℝ) (α : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 0 (N - 1),
    ∑ n₂ ∈ Finset.Icc 0 n₁,
      ∑ n₃ ∈ Finset.Icc (α - 1) (min V (n₂ + 1)),
        ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
          (packetAvailProb M ρ) ^ n₁ *
        (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
        (1 / ((n₂ + 1 : ℕ) : ℝ)) *
        szpankowskiProb (n₂ + 1) V n₃

/-- Definitional unfolding of `dataSlotProbFormula`. -/
lemma dataSlotProbFormula_def (N M V : ℕ) (ρ γ : ℝ) (α : ℕ) :
    dataSlotProbFormula N M V ρ γ α =
      ∑ n₁ ∈ Finset.Icc 0 (N - 1),
        ∑ n₂ ∈ Finset.Icc 0 n₁,
          ∑ n₃ ∈ Finset.Icc (α - 1) (min V (n₂ + 1)),
            ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
              (packetAvailProb M ρ) ^ n₁ *
            (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
            (1 / ((n₂ + 1 : ℕ) : ℝ)) *
            szpankowskiProb (n₂ + 1) V n₃ := by rfl

/-! ### Weight Factorization Helpers -/

/-- Bernoulli single-slot probability weight (`q` for `true`, `1 - q` for `false`). -/
def slotWeight (q : ℝ) (b : Bool) : ℝ := if b = true then q else 1 - q

/-- Definitional unfolding of `slotWeight`. -/
lemma slotWeight_def (q : ℝ) (b : Bool) :
    slotWeight q b = if b = true then q else 1 - q := by rfl

/-- Arrival-pattern probability weight for a single user across `M` slots. -/
def userArrWeight {M : ℕ} (ρ : ℝ) (f : Fin M → Bool) : ℝ :=
  ∏ s : Fin M, slotWeight ρ (f s)

/-- Definitional unfolding of `userArrWeight`. -/
lemma userArrWeight_def {M : ℕ} (ρ : ℝ) (f : Fin M → Bool) :
    userArrWeight ρ f = ∏ s : Fin M, slotWeight ρ (f s) := by rfl

/-- Joint arrival-pattern probability weight across all `N` users. -/
def arrWeight {N M : ℕ} (ρ : ℝ) (a : Fin N → Fin M → Bool) : ℝ :=
  ∏ i : Fin N, userArrWeight ρ (a i)

/-- Definitional unfolding of `arrWeight`. -/
lemma arrWeight_def {N M : ℕ} (ρ : ℝ) (a : Fin N → Fin M → Bool) :
    arrWeight ρ a = ∏ i : Fin N, userArrWeight ρ (a i) := by rfl

/-- Joint reservation-coin probability weight across all `N` users. -/
def coinWeight {N : ℕ} (γ : ℝ) (b : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, slotWeight γ (b i)

/-- Definitional unfolding of `coinWeight`. -/
lemma coinWeight_def {N : ℕ} (γ : ℝ) (b : Fin N → Bool) :
    coinWeight γ b = ∏ i : Fin N, slotWeight γ (b i) := by rfl

/-- Single-user packet-availability indicator on an arrival vector `f : Fin M → Bool`. -/
def hasPacketArr {M : ℕ} (f : Fin M → Bool) : Bool :=
  decide (∃ s : Fin M, f s = true)

/-- Definitional unfolding of `hasPacketArr`. -/
lemma hasPacketArr_def {M : ℕ} (f : Fin M → Bool) :
    hasPacketArr f = decide (∃ s : Fin M, f s = true) := by rfl

/-- Single-user generation age on an arrival vector `f : Fin M → Bool`. -/
def genAgeArr {M : ℕ} (f : Fin M → Bool) : ℕ :=
  if h : (Finset.univ.filter fun s : Fin M ↦ f s = true).Nonempty then
    M - ((Finset.univ.filter fun s : Fin M ↦ f s = true).max' h).val
  else 0

/-- Definitional unfolding of `genAgeArr`. -/
lemma genAgeArr_def {M : ℕ} (f : Fin M → Bool) :
    genAgeArr f =
      if h : (Finset.univ.filter fun s : Fin M ↦ f s = true).Nonempty then
        M - ((Finset.univ.filter fun s : Fin M ↦ f s = true).max' h).val
      else 0 := by rfl

/-- `hasPacket ω u` equals `hasPacketArr (ω.1 u)`. -/
lemma hasPacket_eq_hasPacketArr {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    hasPacket ω u = hasPacketArr (ω.1 u) := by rfl

/-- `generationAge ω u` equals `genAgeArr (ω.1 u)`. -/
lemma generationAge_eq_genAgeArr {N M V : ℕ} (ω : FrameOutcome N M V) (u : Fin N) :
    generationAge ω u = genAgeArr (ω.1 u) := by rfl

private lemma sum_slotWeight (q : ℝ) : ∑ b : Bool, slotWeight q b = 1 := by
  simp [slotWeight]

private lemma sum_userArrWeight (M : ℕ) (ρ : ℝ) :
    ∑ f : Fin M → Bool, userArrWeight ρ f = 1 := by
  simp only [userArrWeight]; rw [← Fintype.prod_sum]; simp_rw [sum_slotWeight]; simp

private lemma sum_arrWeight (N M : ℕ) (ρ : ℝ) :
    ∑ a : Fin N → Fin M → Bool, arrWeight ρ a = 1 := by
  simp only [arrWeight]; rw [← Fintype.prod_sum]; simp_rw [sum_userArrWeight]; simp

private lemma sum_coinWeight (N : ℕ) (γ : ℝ) :
    ∑ b : Fin N → Bool, coinWeight γ b = 1 := by
  simp only [coinWeight]; rw [← Fintype.prod_sum]; simp_rw [sum_slotWeight]; simp

/-- Real measure of an event in a finite discrete space as a sum of singleton masses. -/
lemma measureReal_eq_sum_ind {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (S : Set Ω) :
    μ.real S = ∑ ω : Ω, S.indicator (fun ω ↦ μ.real {ω}) ω := by
  classical
  let s : Finset Ω := Finset.univ.filter (· ∈ S)
  have hS : S = ⋃ ω ∈ s, ({ω} : Set Ω) := by ext ω; simp [s]
  calc μ.real S
      = (μ (⋃ ω ∈ s, ({ω} : Set Ω))).toReal := by rw [measureReal_def, ← hS]
    _ = (∑ ω ∈ s, μ {ω}).toReal := by
        rw [measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun _ _ ↦ MeasurableSet.of_discrete)]
    _ = ∑ ω ∈ s, μ.real {ω} := ENNReal.toReal_sum (fun ω _ ↦ measure_ne_top μ {ω})
    _ = ∑ ω : Ω, S.indicator (fun ω ↦ μ.real {ω}) ω := by
        simp only [s, Finset.sum_filter, Set.indicator]

/-- Real measure of any event under `frameMeasure` as a triple sum over `(a, b, c)`. -/
lemma frameMeasure_real_eq_triple_sum (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (S : Set (FrameOutcome N M V)) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real S =
      ∑ a : Fin N → Fin M → Bool, ∑ b : Fin N → Bool, ∑ c : Fin N → Fin V,
        S.indicator (fun _ ↦ arrWeight ρ a * coinWeight γ b * ((V : ℝ)⁻¹) ^ N) (a, b, c) := by
  rw [measureReal_eq_sum_ind]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : (a, b, c) ∈ S
  · simp only [Set.indicator_of_mem h]
    exact frameMeasure_real_singleton N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 (a, b, c)
  · simp [Set.indicator_of_notMem h]

private lemma sum_powerset_card_Icc {α : Type*} (T : Finset α) (g : ℕ → ℝ) :
    ∑ S ∈ T.powerset, g S.card = ∑ k ∈ Finset.Icc 0 T.card, (T.card.choose k : ℝ) * g k := by
  classical
  have hpart : T.powerset = (Finset.Icc 0 T.card).biUnion (fun k ↦ T.powersetCard k) := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, ⟨Nat.zero_le _, Finset.card_le_card h⟩, h, rfl⟩,
      fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 T.card : Set ℕ) (T.powersetCard ·) := by
    intro k₁ _ k₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_powersetCard]
    exact fun S h₁ h₂ ↦ hne (h₁.2.symm.trans h₂.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private lemma sum_prod_filter_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : α → ℝ) (hw : ∑ x : α, w x = 1) (P : α → Bool) (T S : Finset ι) (hST : S ⊆ T) :
    ∑ f : ι → α,
      (if T.filter (fun i ↦ P (f i) = true) = S then ∏ i : ι, w (f i) else 0) =
      (∑ x : α, if P x = true then w x else 0) ^ S.card *
      (1 - ∑ x : α, if P x = true then w x else 0) ^ (T.card - S.card) := by
  let q : ℝ := ∑ x : α, if P x = true then w x else 0
  have hq_compl : (∑ x : α, if P x = false then w x else 0) = 1 - q := by
    have hadd : (∑ x : α, if P x = true then w x else 0) +
        (∑ x : α, if P x = false then w x else 0) = ∑ x : α, w x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by cases P x <;> simp
    linarith
  let mask : ι → α → ℝ := fun i x ↦
    if i ∈ S then (if P x = true then w x else 0)
    else if i ∈ T then (if P x = false then w x else 0)
    else w x
  have hpoint : ∀ f : ι → α,
      (if T.filter (fun i ↦ P (f i) = true) = S then ∏ i : ι, w (f i) else 0) =
      ∏ i : ι, mask i (f i) := by
    intro f
    by_cases hEq : T.filter (fun i ↦ P (f i) = true) = S
    · simp only [hEq, ↓reduceIte]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hiS : i ∈ S
      · have hm : i ∈ T.filter (fun j ↦ P (f j) = true) := by rwa [hEq]
        simp [mask, hiS, (Finset.mem_filter.mp hm).2]
      · by_cases hiT : i ∈ T
        · have hP : P (f i) = false := by
            cases hPi : P (f i)
            · rfl
            · exact absurd (hEq ▸ Finset.mem_filter.mpr ⟨hiT, hPi⟩) hiS
          simp [mask, hiS, hiT, hP]
        · simp [mask, hiS, hiT]
    · simp only [hEq, ↓reduceIte]
      symm
      apply Finset.prod_eq_zero_iff.mpr
      have hne : ∃ i, (i ∈ T ∧ P (f i) = true) ≠ (i ∈ S) := by
        by_contra hall; push Not at hall
        apply hEq; ext i; simpa [Finset.mem_filter] using eq_iff_iff.mp (hall i)
      rcases hne with ⟨i, hi⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      by_cases hiS : i ∈ S
      · have hPf : P (f i) ≠ true := fun hP ↦ hi (by simp [hST hiS, hiS, hP])
        simp [mask, hiS, hPf]
      · have hiT : i ∈ T := by by_contra hnotT; exact hi (by simp [hnotT, hiS])
        have hPt : P (f i) = true := by by_contra hnotP; exact hi (by simp [hiT, hiS, hnotP])
        simp [mask, hiS, hiT, hPt]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hfac : ∀ i : ι, (∑ x : α, mask i x) = if i ∈ S then q else if i ∈ T then 1 - q else 1 := by
    intro i
    by_cases hiS : i ∈ S
    · simp [mask, hiS, q]
    · by_cases hiT : i ∈ T
      · simp [mask, hiS, hiT, hq_compl]
      · simp [mask, hiS, hiT, hw]
  simp_rw [hfac]
  rw [← Finset.prod_mul_prod_compl T]
  have hcompl : ∏ i ∈ Tᶜ, (if i ∈ S then q else if i ∈ T then 1 - q else 1) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hiT : i ∉ T := Finset.mem_compl.mp hi
      simp [show i ∉ S from fun h ↦ hiT (hST h), hiT]
  rw [hcompl, mul_one, ← Finset.prod_sdiff hST]
  have hS_prod : ∏ i ∈ S, (if i ∈ S then q else if i ∈ T then 1 - q else 1) = q ^ S.card :=
    (Finset.prod_congr rfl fun i hi ↦ by simp [hi]).trans (Finset.prod_const q)
  have hTS_prod :
      ∏ i ∈ T \ S, (if i ∈ S then q else if i ∈ T then 1 - q else 1) =
        (1 - q) ^ (T.card - S.card) := by
    calc ∏ i ∈ T \ S, (if i ∈ S then q else if i ∈ T then 1 - q else 1)
        = ∏ _i ∈ T \ S, (1 - q) := Finset.prod_congr rfl fun i hi ↦ by
            rcases Finset.mem_sdiff.mp hi with ⟨hiT, hiS⟩; simp [hiS, hiT]
      _ = (1 - q) ^ (T.card - S.card) := by
            rw [Finset.prod_const, Finset.card_sdiff_of_subset hST]
  rw [hS_prod, hTS_prod, mul_comm]

/-- Total arrival weight of single-user arrival vectors with at least one packet equals
`packetAvailProb M ρ`. -/
lemma sum_hasPacketArr (M : ℕ) (ρ : ℝ) :
    ∑ f : Fin M → Bool, (if hasPacketArr f = true then userArrWeight ρ f else 0) =
      packetAvailProb M ρ := by
  have h0 := sum_prod_filter_eq (slotWeight ρ) (sum_slotWeight ρ) id
    (Finset.univ : Finset (Fin M)) ∅ (Finset.empty_subset _)
  have hq : (∑ x : Bool, if id x = true then slotWeight ρ x else 0) = ρ := by simp [slotWeight]
  rw [hq] at h0
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_univ, Fintype.card_fin,
    Nat.sub_zero] at h0
  have hsplit :
      (∑ f : Fin M → Bool, if hasPacketArr f = true then userArrWeight ρ f else 0) +
      (∑ f : Fin M → Bool, if Finset.univ.filter (fun s : Fin M ↦ id (f s) = true) = ∅
        then ∏ s : Fin M, slotWeight ρ (f s) else 0) = 1 := by
    rw [← sum_userArrWeight M ρ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : hasPacketArr f = true
    · have hne : Finset.univ.filter (fun s : Fin M ↦ id (f s) = true) ≠ ∅ := by
        simp only [hasPacketArr, decide_eq_true_eq] at hf
        rcases hf with ⟨s, hs⟩
        exact Finset.Nonempty.ne_empty ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
      simp only [hf, hne, ↓reduceIte, add_zero]
    · have he : Finset.univ.filter (fun s : Fin M ↦ id (f s) = true) = ∅ := by
        have hnot : ∀ s : Fin M, ¬ f s = true := by
          simpa only [hasPacketArr, decide_eq_true_eq, not_exists] using hf
        rw [Finset.filter_eq_empty_iff]; exact fun s _ ↦ hnot s
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf), ite_eq_left_iff.mpr (fun h ↦ absurd he h),
        zero_add, userArrWeight]
  rw [h0] at hsplit
  rw [packetAvailProb]; linarith

/-- `packetAvailProb M ρ = 1 - (1 - ρ)^M` is strictly positive for `1 ≤ M` and `0 < ρ ≤ 1`. -/
lemma packetAvailProb_pos {M : ℕ} {ρ : ℝ} (hM : 1 ≤ M) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    0 < packetAvailProb M ρ := by
  rw [packetAvailProb, sub_pos]
  calc (1 - ρ) ^ M ≤ (1 - ρ) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hM
    _ < 1 := by simp; linarith

/-- Total arrival weight of single-user arrival vectors having a packet with generation age
`l ∈ {1, …, M}` equals `ρ * (1 - ρ)^(l - 1)`. -/
lemma sum_genAgeArr (M : ℕ) (ρ : ℝ) {l : ℕ} (hl : l ∈ Finset.Icc 1 M) :
    ∑ f : Fin M → Bool,
      (if hasPacketArr f = true ∧ genAgeArr f = l then userArrWeight ρ f else 0) =
      ρ * (1 - ρ) ^ (l - 1) := by
  rw [Finset.mem_Icc] at hl
  let s₀ : Fin M := ⟨M - l, by omega⟩
  let T : Finset (Fin M) := Finset.univ.filter fun s : Fin M ↦ M - l ≤ s.1
  have hs₀T : ({s₀} : Finset (Fin M)) ⊆ T := by
    intro s hs; rw [Finset.mem_singleton] at hs; subst hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
  have hTcard : T.card = l := by
    rw [← Finset.card_range l]
    refine Finset.card_bij (fun s _ ↦ s.1 - (M - l)) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ h; rw [Finset.mem_filter] at hs₁ hs₂; exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨⟨M - l + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
        (dsimp only; omega)
  have hequiv : ∀ f : Fin M → Bool,
      (hasPacketArr f = true ∧ genAgeArr f = l) ↔
        T.filter (fun s ↦ id (f s) = true) = {s₀} := by
    intro f
    constructor
    · rintro ⟨hp, hage⟩
      simp only [hasPacketArr, decide_eq_true_eq] at hp
      rcases hp with ⟨s₁, hs₁⟩
      have hne : (Finset.univ.filter fun s : Fin M ↦ f s = true).Nonempty :=
        ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ s₁, hs₁⟩⟩
      simp only [genAgeArr, hne, ↓reduceDIte] at hage
      set m := (Finset.univ.filter fun s : Fin M ↦ f s = true).max' hne
      have hm_val : m.1 = M - l := by have := m.isLt; omega
      have hm_eq : m = s₀ := Fin.ext hm_val
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, id_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hfs⟩
        have hsm : s ≤ m := Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hfs⟩)
        have hsm' : s.1 ≤ m.1 := hsm
        exact Fin.ext (by dsimp only [s₀]; omega)
      · rintro rfl
        have hmem := Finset.max'_mem (Finset.univ.filter fun s : Fin M ↦ f s = true) hne
        change m ∈ _ at hmem
        rw [hm_eq] at hmem
        exact ⟨le_rfl, (Finset.mem_filter.mp hmem).2⟩
    · intro hfilt
      have hs₀_true : f s₀ = true := by
        have hm : s₀ ∈ T.filter (fun s ↦ id (f s) = true) := by
          rw [hfilt]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp hm).2
      have hne : (Finset.univ.filter fun s : Fin M ↦ f s = true).Nonempty :=
        ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀_true⟩⟩
      refine ⟨by simp only [hasPacketArr, decide_eq_true_eq]; exact ⟨s₀, hs₀_true⟩, ?_⟩
      simp only [genAgeArr, hne, ↓reduceDIte]
      have hmax : (Finset.univ.filter fun s : Fin M ↦ f s = true).max' hne = s₀ := by
        apply le_antisymm
        · apply Finset.max'_le
          intro s hs
          by_contra hlt
          have hle : M - l ≤ s.1 := by change ¬ s.1 ≤ M - l at hlt; omega
          have hm : s ∈ T.filter (fun s ↦ id (f s) = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩,
              (Finset.mem_filter.mp hs).2⟩
          rw [hfilt, Finset.mem_singleton] at hm
          subst hm; exact hlt le_rfl
        · exact Finset.le_max' _ s₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hs₀_true⟩)
      rw [hmax]; dsimp only [s₀]; omega
  have hsum := sum_prod_filter_eq (slotWeight ρ) (sum_slotWeight ρ) id T {s₀} hs₀T
  have hq : (∑ x : Bool, if id x = true then slotWeight ρ x else 0) = ρ := by simp [slotWeight]
  rw [hq, Finset.card_singleton, pow_one, hTcard] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl fun f _ ↦ by simp [hequiv f, userArrWeight]

private lemma prob_user_arr_and_coin (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N)
    (P : (Fin M → Bool) → Bool) (Q : Bool → Bool) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real
        {ω | P (ω.1 u) = true ∧ Q (ω.2.1 u) = true} =
      (∑ f : Fin M → Bool, if P f = true then userArrWeight ρ f else 0) *
      (∑ x : Bool, if Q x = true then slotWeight γ x else 0) := by
  rw [frameMeasure_real_eq_triple_sum]
  have hVne : (V : ℝ) ≠ 0 := by exact_mod_cast (by omega : V ≠ 0)
  have hC : ∑ _c : Fin N → Fin V, ((V : ℝ)⁻¹) ^ N = 1 := by
    simp [Finset.sum_const, Fintype.card_pi, hVne]
  have hstep :
      (∑ a : Fin N → Fin M → Bool, ∑ b : Fin N → Bool, ∑ c : Fin N → Fin V,
        ({ω : FrameOutcome N M V | P (ω.1 u) = true ∧ Q (ω.2.1 u) = true}).indicator
          (fun _ ↦ arrWeight ρ a * coinWeight γ b * ((V : ℝ)⁻¹) ^ N) (a, b, c)) =
      (∑ a : Fin N → Fin M → Bool, if P (a u) = true then arrWeight ρ a else 0) *
      (∑ b : Fin N → Bool, if Q (b u) = true then coinWeight γ b else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases ha : P (a u) = true <;> by_cases hb : Q (b u) = true
    · simp only [Set.indicator, Set.mem_ofPred_eq, ha, hb, and_self, ↓reduceIte,
        ← Finset.mul_sum, hC, mul_one]
    · simp [Set.indicator, ha, hb]
    · simp [Set.indicator, ha, hb]
    · simp [Set.indicator, ha, hb]
  rw [hstep]
  have hsingle : ∀ {α : Type} [Fintype α] (w : α → ℝ) (hw : ∑ x, w x = 1) (R : α → Bool),
      (∑ f : Fin N → α, if R (f u) = true then ∏ i : Fin N, w (f i) else 0) =
      ∑ x : α, if R x = true then w x else 0 := by
    intro α _ w hw R
    have hsub := sum_prod_filter_eq w hw R ({u} : Finset (Fin N)) ({u} : Finset (Fin N))
      (Finset.Subset.refl _)
    simp only [Finset.card_singleton, pow_one, Nat.sub_self, pow_zero, mul_one] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hiff : ({u} : Finset (Fin N)).filter (fun i ↦ R (f i) = true) = {u} ↔ R (f u) = true := by
      constructor
      · intro h
        have hm : u ∈ ({u} : Finset (Fin N)).filter (fun i ↦ R (f i) = true) := by
          rw [h]; exact Finset.mem_singleton_self u
        exact (Finset.mem_filter.mp hm).2
      · intro h; ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, hi ▸ h⟩⟩
    simp [hiff]
  have hA : (∑ a : Fin N → Fin M → Bool, if P (a u) = true then arrWeight ρ a else 0) =
      ∑ f : Fin M → Bool, if P f = true then userArrWeight ρ f else 0 := by
    simpa only [arrWeight] using hsingle (userArrWeight ρ) (sum_userArrWeight M ρ) P
  have hB : (∑ b : Fin N → Bool, if Q (b u) = true then coinWeight γ b else 0) =
      ∑ x : Bool, if Q x = true then slotWeight γ x else 0 := by
    simpa only [coinWeight] using hsingle (slotWeight γ) (sum_slotWeight γ) Q
  rw [hA, hB]

/-! ### Marginal Probabilities for Packet Availability, Reservation, and Generation Age -/

/-- The probability that user `u` has a packet to transmit in a frame equals
`packetAvailProb M ρ = 1 - (1 - ρ)^M`. -/
theorem prob_hasPacket (N M V : ℕ) (hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | hasPacket ω u = true} =
      packetAvailProb M ρ := by
  have h := prob_user_arr_and_coin N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u hasPacketArr (fun _ ↦ true)
  have hset : {ω : FrameOutcome N M V | hasPacketArr (ω.1 u) = true ∧ true = true} =
      {ω | hasPacket ω u = true} := by
    ext ω; simp [hasPacket, hasPacketArr]
  have h1 : (∑ x : Bool, if (true : Bool) = true then slotWeight γ x else 0) = 1 := by
    simpa using sum_slotWeight γ
  rw [hset, sum_hasPacketArr, h1, mul_one] at h
  exact h

/-- The probability that user `u` makes a reservation in a frame equals
`packetAvailProb M ρ * γ`. -/
theorem prob_reserves (N M V : ℕ) (hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | reserves ω u = true} =
      packetAvailProb M ρ * γ := by
  have h := prob_user_arr_and_coin N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u hasPacketArr id
  have hset : {ω : FrameOutcome N M V | hasPacketArr (ω.1 u) = true ∧ id (ω.2.1 u) = true} =
      {ω | reserves ω u = true} := by
    ext ω; simp [reserves, hasPacket, hasPacketArr, Bool.and_eq_true]
  have hq : (∑ x : Bool, if id x = true then slotWeight γ x else 0) = γ := by simp [slotWeight]
  rw [hset, sum_hasPacketArr, hq] at h
  exact h

/-- Real conditional probability formula `(μ[|s]).real t = μ.real (s ∩ t) / μ.real s` on a
discrete measure space. -/
lemma cond_measureReal_apply {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) (s t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, ProbabilityTheory.cond_apply (MeasurableSet.of_discrete) μ t,
    ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

/-- Conditional on having a packet, user `u` makes a reservation with probability `γ`. -/
theorem condProb_reserves_given_hasPacket (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1)[| {ω | hasPacket ω u = true}]).real
        {ω | reserves ω u = true} = γ := by
  rw [cond_measureReal_apply]
  have hinter : {ω : FrameOutcome N M V | hasPacket ω u = true} ∩ {ω | reserves ω u = true} =
      {ω | reserves ω u = true} := by
    ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨reserves_implies_hasPacket h, h⟩⟩
  rw [hinter, prob_reserves, prob_hasPacket]
  have hp_ne : packetAvailProb M ρ ≠ 0 := (packetAvailProb_pos hM hρ0 hρ1).ne'
  field_simp

/-- Probability that user `u` has a packet with generation age `l ∈ {1, …, M}` equals
`ρ * (1 - ρ)^(l - 1)`. -/
theorem prob_generationAge (N M V : ℕ) (hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) {l : ℕ} (hl : l ∈ Finset.Icc 1 M) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real
        {ω | hasPacket ω u = true ∧ generationAge ω u = l} =
      ρ * (1 - ρ) ^ (l - 1) := by
  let P : (Fin M → Bool) → Bool := fun f ↦ decide (hasPacketArr f = true ∧ genAgeArr f = l)
  have h := prob_user_arr_and_coin N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u P (fun _ ↦ true)
  have hq : (∑ f : Fin M → Bool, if P f = true then userArrWeight ρ f else 0) =
      ρ * (1 - ρ) ^ (l - 1) := by simpa [P] using sum_genAgeArr M ρ hl
  have hset : {ω : FrameOutcome N M V | P (ω.1 u) = true ∧ true = true} =
      {ω | hasPacket ω u = true ∧ generationAge ω u = l} := by
    ext ω; simp [P, hasPacket, hasPacketArr, generationAge, genAgeArr]
  have h1 : (∑ x : Bool, if (true : Bool) = true then slotWeight γ x else 0) = 1 := by
    simpa using sum_slotWeight γ
  rw [hset, hq, h1, mul_one] at h
  exact h

/-! ### Contention Conditioning and Lemma 1 / Corollary 1 -/

private lemma card_filter_restrict_subset {N V r : ℕ} (S : Finset (Fin N)) (hcard : S.card = r)
    (e : Fin r ≃ {i : Fin N // i ∈ S}) (Q : (Fin r → Fin V) → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun c : Fin N → Fin V ↦ Q (fun j ↦ c (e j).1)).card =
      (Finset.univ.filter fun f : Fin r → Fin V ↦ Q f).card * V ^ (N - r) := by
  let splitEquiv : (Fin N → Fin V) ≃ (Fin r → Fin V) × ({i : Fin N // i ∉ S} → Fin V) :=
    { toFun := fun c ↦ (fun j ↦ c (e j).1, fun i ↦ c i.1)
      invFun := fun p i ↦ if hi : i ∈ S then p.1 (e.symm ⟨i, hi⟩) else p.2 ⟨i, hi⟩
      left_inv := fun c ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨f, g⟩ ↦ by ext j <;> [simp [(e j).2]; simp [j.2]] }
  have hbij :
      (Finset.univ.filter fun c : Fin N → Fin V ↦ Q (fun j ↦ c (e j).1)).card =
      ((Finset.univ.filter fun f : Fin r → Fin V ↦ Q f) ×ˢ
        (Finset.univ : Finset ({i : Fin N // i ∉ S} → Fin V))).card := by
    refine Finset.card_bij (fun c _ ↦ splitEquiv c)
      (fun c hc ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ splitEquiv.injective h) (fun p hp ↦ ?_)
    rw [Finset.mem_product, Finset.mem_filter] at hp
    refine ⟨splitEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      splitEquiv.apply_symm_apply p⟩
    have hfst : (splitEquiv (splitEquiv.symm p)).1 = p.1 := congrArg Prod.fst
      (splitEquiv.apply_symm_apply p)
    simpa [splitEquiv] using hfst.symm ▸ hp.1.2
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hcard]

private lemma singletonMiniSlots_eq_singletonBins {N M V r : ℕ} (ω : FrameOutcome N M V)
    (S : Finset (Fin N)) (hS : Finset.univ.filter (fun i : Fin N ↦ reserves ω i = true) = S)
    (e : Fin r ≃ {i : Fin N // i ∈ S}) :
    singletonMiniSlots ω = singletonBins (fun j : Fin r ↦ ω.2.2 (e j).1) := by
  ext v
  simp only [singletonMiniSlots, mem_singletonBins_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hmemS : ∀ {i : Fin N}, reserves ω i = true → i ∈ S := fun {i} hi ↦ by
    rw [← hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hcard :
      (Finset.univ.filter fun i : Fin N ↦ reserves ω i = true ∧ ω.2.2 i = v).card =
      (Finset.univ.filter fun j : Fin r ↦ ω.2.2 (e j).1 = v).card :=
    Finset.card_bij (fun i hi ↦ e.symm ⟨i, hmemS (Finset.mem_filter.mp hi).2.1⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hi).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
      (fun j hj ↦ by
        have hm : (e j).1 ∈ Finset.univ.filter (fun i : Fin N ↦ reserves ω i = true) := by
          rw [hS]; exact (e j).2
        exact ⟨(e j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2,
          (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [hcard]

private lemma sum_contention_event (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N)
    (E : FrameOutcome N M V → Prop)
    (F : (r : ℕ) → Fin r → (Fin r → Fin V) → Prop) [∀ r u', DecidablePred (F r u')]
    (val : ℕ → ℝ)
    (hval : ∀ (r : ℕ) (u' : Fin r),
      ((Finset.univ.filter fun f : Fin r → Fin V ↦ F r u' f).card : ℝ) / (V : ℝ) ^ r = val r)
    (hmatch : ∀ (ω : FrameOutcome N M V) (S : Finset (Fin N)) (r : ℕ)
      (e : Fin r ≃ {i : Fin N // i ∈ S}) (huS : u ∈ S),
      Finset.univ.filter (fun i : Fin N ↦ reserves ω i = true) = S →
      (E ω ↔ F r (e.symm ⟨u, huS⟩) (fun j ↦ ω.2.2 (e j).1))) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | reserves ω u = true ∧ E ω} =
      packetAvailProb M ρ * γ *
        ∑ n₁ ∈ Finset.Icc 0 (N - 1),
          ∑ n₂ ∈ Finset.Icc 0 n₁,
            ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
              (packetAvailProb M ρ) ^ n₁ *
            (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ *
            val (n₂ + 1) := by
  classical
  rw [frameMeasure_real_eq_triple_sum]
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  let p := packetAvailProb M ρ
  let U : Finset (Fin N) := Finset.univ.erase u
  have hUcard : U.card = N - 1 := by simp [U]
  let gOf : (Fin N → Fin M → Bool) → Finset (Fin N) :=
    fun a ↦ U.filter fun i ↦ hasPacketArr (a i) = true
  let rOf : (Fin N → Fin M → Bool) → (Fin N → Bool) → Finset (Fin N) :=
    fun a b ↦ (gOf a).filter fun i ↦ b i = true
  have hsum_c : ∀ (a : Fin N → Fin M → Bool) (b : Fin N → Bool),
      hasPacketArr (a u) = true → b u = true →
      (∑ c : Fin N → Fin V,
        if reserves (a, b, c) u = true ∧ E (a, b, c) then ((V : ℝ)⁻¹) ^ N else 0) =
        val ((rOf a b).card + 1) := by
    intro a b hau hbu
    let R := rOf a b
    let S := insert u R
    have huR : u ∉ R := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp h).1).1).1 rfl
    have hScard : S.card = R.card + 1 := Finset.card_insert_of_notMem huR
    have hScard_le : R.card + 1 ≤ N := by
      have := Finset.card_le_univ S; simpa [hScard] using this
    let e : Fin (R.card + 1) ≃ {i : Fin N // i ∈ S} := (S.equivFinOfCardEq hScard).symm
    have huS : u ∈ S := Finset.mem_insert_self u R
    have hres_set : ∀ c : Fin N → Fin V,
        Finset.univ.filter (fun i : Fin N ↦ reserves (a, b, c) i = true) = S := by
      intro c; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, reserves, Bool.and_eq_true,
        S, Finset.mem_insert, R, rOf, gOf, U, Finset.mem_erase]
      by_cases hi : i = u
      · subst hi
        have hau' : hasPacket (a, b, c) i = true := hau
        simp [hau', hbu]
      · simp only [hi, false_or, ne_eq, not_false_eq_true, true_and]; rfl
    have hpred : ∀ c : Fin N → Fin V,
        (reserves (a, b, c) u = true ∧ E (a, b, c)) ↔
          F (R.card + 1) (e.symm ⟨u, huS⟩) (fun j ↦ c (e j).1) := by
      intro c
      have hru : reserves (a, b, c) u = true := by
        simp only [reserves, Bool.and_eq_true, hbu, and_true]; exact hau
      simp only [hru, true_and]
      exact hmatch (a, b, c) S (R.card + 1) e huS (hres_set c)
    simp_rw [hpred, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_restrict_subset S hScard e (F (R.card + 1) (e.symm ⟨u, huS⟩))]
    rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, ← hval (R.card + 1) (e.symm ⟨u, huS⟩)]
    have hVN : (V : ℝ) ^ N = (V : ℝ) ^ (R.card + 1) * (V : ℝ) ^ (N - (R.card + 1)) := by
      rw [← pow_add, Nat.add_sub_cancel' hScard_le]
    rw [inv_pow, hVN, div_eq_mul_inv]; field_simp
  have hinner :
      (∑ a : Fin N → Fin M → Bool, ∑ b : Fin N → Bool, ∑ c : Fin N → Fin V,
        ({ω : FrameOutcome N M V | reserves ω u = true ∧ E ω}).indicator
          (fun _ ↦ arrWeight ρ a * coinWeight γ b * ((V : ℝ)⁻¹) ^ N) (a, b, c)) =
      ∑ a : Fin N → Fin M → Bool, ∑ b : Fin N → Bool,
        if hasPacketArr (a u) = true ∧ b u = true then
          arrWeight ρ a * coinWeight γ b * val ((rOf a b).card + 1) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : hasPacketArr (a u) = true ∧ b u = true
    · simp only [hab, and_self, ↓reduceIte]
      have hrew : ∀ c : Fin N → Fin V,
          ({ω : FrameOutcome N M V | reserves ω u = true ∧ E ω}).indicator
            (fun _ ↦ arrWeight ρ a * coinWeight γ b * ((V : ℝ)⁻¹) ^ N) (a, b, c) =
          (arrWeight ρ a * coinWeight γ b) *
            (if reserves (a, b, c) u = true ∧ E (a, b, c) then ((V : ℝ)⁻¹) ^ N else 0) :=
        fun c ↦ by simp only [Set.indicator, Set.mem_ofPred_eq]; split_ifs <;> ring
      simp_rw [hrew, ← Finset.mul_sum, hsum_c a b hab.1 hab.2]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hnr : reserves (a, b, c) u ≠ true := fun hr ↦ by
        simp only [reserves, Bool.and_eq_true] at hr; exact hab hr
      simp [Set.indicator, hnr]
  rw [hinner]
  have hgroup_b : ∀ a : Fin N → Fin M → Bool, hasPacketArr (a u) = true →
      (∑ b : Fin N → Bool,
        if hasPacketArr (a u) = true ∧ b u = true then
          arrWeight ρ a * coinWeight γ b * val ((rOf a b).card + 1) else 0) =
      arrWeight ρ a * γ * ∑ n₂ ∈ Finset.Icc 0 (gOf a).card,
        ((gOf a).card.choose n₂ : ℝ) * (1 - γ) ^ ((gOf a).card - n₂) * γ ^ n₂ * val (n₂ + 1) := by
    intro a hau
    have hfib :
        (∑ b : Fin N → Bool, if hasPacketArr (a u) = true ∧ b u = true then
          arrWeight ρ a * coinWeight γ b * val ((rOf a b).card + 1) else 0) =
        ∑ R ∈ (gOf a).powerset, ∑ b : Fin N → Bool,
          if rOf a b = R ∧ b u = true then
            arrWeight ρ a * coinWeight γ b * val (R.card + 1) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (rOf a b)]
      · simp [hau]
      · intro R _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hnot
    rw [hfib]
    have hRval : ∀ R ∈ (gOf a).powerset,
        (∑ b : Fin N → Bool, if rOf a b = R ∧ b u = true then
          arrWeight ρ a * coinWeight γ b * val (R.card + 1) else 0) =
        arrWeight ρ a * γ *
          ((1 - γ) ^ ((gOf a).card - R.card) * γ ^ R.card * val (R.card + 1)) := by
      intro R hR
      have hRG : R ⊆ gOf a := Finset.mem_powerset.mp hR
      have huG : u ∉ gOf a := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have huR : u ∉ R := fun h ↦ huG (hRG h)
      have hsub := sum_prod_filter_eq (slotWeight γ) (sum_slotWeight γ) id
        (insert u (gOf a)) (insert u R) (Finset.insert_subset_insert u hRG)
      have hq : (∑ x : Bool, if id x = true then slotWeight γ x else 0) = γ := by simp [slotWeight]
      rw [hq, Finset.card_insert_of_notMem huR, Finset.card_insert_of_notMem huG,
        Nat.add_sub_add_right] at hsub
      have hiff : ∀ b : Fin N → Bool,
          (rOf a b = R ∧ b u = true) ↔
            (insert u (gOf a)).filter (fun i ↦ id (b i) = true) = insert u R := by
        intro b; constructor
        · rintro ⟨hr, hbu⟩; ext i
          simp only [Finset.mem_filter, Finset.mem_insert, id_eq]
          by_cases hi : i = u
          · subst hi; simp [hbu]
          · simp only [hi, false_or]; rw [← hr]; simp [rOf]
        · intro h
          have hbu : b u = true := by
            have hm : u ∈ (insert u (gOf a)).filter (fun i ↦ id (b i) = true) := by
              rw [h]; exact Finset.mem_insert_self u R
            exact (Finset.mem_filter.mp hm).2
          refine ⟨?_, hbu⟩; ext i; simp only [rOf, Finset.mem_filter]
          constructor
          · rintro ⟨hiG, hbi⟩
            have hm : i ∈ insert u R :=
              h ▸ Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hiG, hbi⟩
            rcases Finset.mem_insert.mp hm with rfl | hiR
            · exact absurd hiG huG
            · exact hiR
          · intro hiR
            have hm : i ∈ (insert u (gOf a)).filter (fun j ↦ id (b j) = true) := by
              rw [h]; exact Finset.mem_insert_of_mem hiR
            exact ⟨hRG hiR, (Finset.mem_filter.mp hm).2⟩
      have hrew : ∀ b : Fin N → Bool,
          (if rOf a b = R ∧ b u = true then
            arrWeight ρ a * coinWeight γ b * val (R.card + 1) else 0) =
          (arrWeight ρ a * val (R.card + 1)) *
            (if (insert u (gOf a)).filter (fun i ↦ id (b i) = true) = insert u R then
              ∏ i : Fin N, slotWeight γ (b i) else 0) := by
        intro b
        by_cases hb : rOf a b = R ∧ b u = true
        · have hb' := (hiff b).mp hb
          simp only [hb, hb', and_self, ↓reduceIte, coinWeight]; ring
        · have hb' : ¬ ((insert u (gOf a)).filter (fun i ↦ id (b i) = true) = insert u R) :=
            fun h ↦ hb ((hiff b).mpr h)
          simp only [hb, hb', ↓reduceIte, mul_zero]
      simp_rw [hrew, ← Finset.mul_sum, hsub]; rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hRval, ← Finset.mul_sum,
      sum_powerset_card_Icc (gOf a)
        (fun n₂ ↦ (1 - γ) ^ ((gOf a).card - n₂) * γ ^ n₂ * val (n₂ + 1))]
    congr 1; exact Finset.sum_congr rfl fun n₂ _ ↦ by ring
  have houter :
      (∑ a : Fin N → Fin M → Bool, ∑ b : Fin N → Bool,
        if hasPacketArr (a u) = true ∧ b u = true then
          arrWeight ρ a * coinWeight γ b * val ((rOf a b).card + 1) else 0) =
      ∑ a : Fin N → Fin M → Bool, if hasPacketArr (a u) = true then
        arrWeight ρ a * γ * ∑ n₂ ∈ Finset.Icc 0 (gOf a).card,
          ((gOf a).card.choose n₂ : ℝ) * (1 - γ) ^ ((gOf a).card - n₂) * γ ^ n₂ * val (n₂ + 1)
        else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hau : hasPacketArr (a u) = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hau h]; exact hgroup_b a hau
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hau]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hau]
  rw [houter]
  let innerOf : ℕ → ℝ := fun n₁ ↦
    ∑ n₂ ∈ Finset.Icc 0 n₁, (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂ * val (n₂ + 1)
  have hfib_a :
      (∑ a : Fin N → Fin M → Bool,
        if hasPacketArr (a u) = true then arrWeight ρ a * γ * innerOf (gOf a).card else 0) =
      ∑ G ∈ U.powerset, ∑ a : Fin N → Fin M → Bool,
        if gOf a = G ∧ hasPacketArr (a u) = true then
          arrWeight ρ a * γ * innerOf G.card else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (gOf a)]
    · by_cases hau : hasPacketArr (a u) = true <;> simp [hau]
    · intro G _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hnot
  rw [hfib_a]
  have hGval : ∀ G ∈ U.powerset,
      (∑ a : Fin N → Fin M → Bool,
        if gOf a = G ∧ hasPacketArr (a u) = true then arrWeight ρ a * γ * innerOf G.card else 0) =
      p * γ * ((1 - p) ^ (N - 1 - G.card) * p ^ G.card * innerOf G.card) := by
    intro G hG
    have hGU : G ⊆ U := Finset.mem_powerset.mp hG
    have huG : u ∉ G := fun h ↦ (Finset.mem_erase.mp (hGU h)).1 rfl
    have hsub := sum_prod_filter_eq (userArrWeight ρ) (sum_userArrWeight M ρ) hasPacketArr
      Finset.univ (insert u G) (Finset.subset_univ _)
    rw [sum_hasPacketArr, Finset.card_insert_of_notMem huG, Finset.card_univ,
      Fintype.card_fin, show N - (G.card + 1) = N - 1 - G.card by omega] at hsub
    have hiff : ∀ a : Fin N → Fin M → Bool,
        (gOf a = G ∧ hasPacketArr (a u) = true) ↔
          Finset.univ.filter (fun i : Fin N ↦ hasPacketArr (a i) = true) = insert u G := by
      intro a; constructor
      · rintro ⟨hg, hau⟩; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hi : i = u
        · subst hi; simp [hau]
        · simp only [hi, false_or]; rw [← hg]; simp [gOf, U, hi]
      · intro h
        have hau : hasPacketArr (a u) = true := by
          have hm : u ∈ Finset.univ.filter (fun i : Fin N ↦ hasPacketArr (a i) = true) := by
            rw [h]; exact Finset.mem_insert_self u G
          exact (Finset.mem_filter.mp hm).2
        refine ⟨?_, hau⟩; ext i
        simp only [gOf, U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hiu, hai⟩
          have hm : i ∈ insert u G := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
          rcases Finset.mem_insert.mp hm with rfl | hiG
          · exact absurd rfl hiu
          · exact hiG
        · intro hiG
          have hm : i ∈ Finset.univ.filter (fun j : Fin N ↦ hasPacketArr (a j) = true) := by
            rw [h]; exact Finset.mem_insert_of_mem hiG
          exact ⟨fun h' ↦ huG (h' ▸ hiG), (Finset.mem_filter.mp hm).2⟩
    have hrew : ∀ a : Fin N → Fin M → Bool,
        (if gOf a = G ∧ hasPacketArr (a u) = true then arrWeight ρ a * γ * innerOf G.card else 0) =
        (γ * innerOf G.card) *
          (if Finset.univ.filter (fun i : Fin N ↦ hasPacketArr (a i) = true) = insert u G then
            ∏ i : Fin N, userArrWeight ρ (a i) else 0) := by
      intro a
      by_cases ha : gOf a = G ∧ hasPacketArr (a u) = true
      · have ha' := (hiff a).mp ha
        simp only [ha, ha', and_self, ↓reduceIte, arrWeight]; ring
      · have ha' : ¬ (Finset.univ.filter (fun i : Fin N ↦ hasPacketArr (a i) = true) =
            insert u G) := fun h ↦ ha ((hiff a).mpr h)
        simp only [ha, ha', ↓reduceIte, mul_zero]
    simp_rw [hrew, ← Finset.mul_sum, hsub]
    change (γ * innerOf G.card) * (p ^ (G.card + 1) * (1 - p) ^ (N - 1 - G.card)) = _
    rw [pow_succ]; ring
  rw [Finset.sum_congr rfl hGval, ← Finset.mul_sum,
    sum_powerset_card_Icc U (fun n₁ ↦ (1 - p) ^ (N - 1 - n₁) * p ^ n₁ * innerOf n₁), hUcard]
  congr 1
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  simp only [innerOf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n₂ _ ↦ by ring

/-- Exact unconditional probability that user `u` successfully transmits a status update. -/
theorem prob_succeeds (N M V : ℕ) (hV : 1 ≤ V) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | succeeds ω u = true} =
      packetAvailProb M ρ * γ * successProbFormula N M V ρ γ := by
  have heq : {ω : FrameOutcome N M V | succeeds ω u = true} =
      {ω | reserves ω u = true ∧ succeeds ω u = true} := by
    ext ω; exact ⟨fun h ↦ ⟨succeeds_implies_reserves h, h⟩, fun h ↦ h.2⟩
  rw [heq]
  have h := sum_contention_event N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u
    (fun ω ↦ succeeds ω u = true)
    (fun r u' f ↦ winsTopK f u' (M - 1))
    (fun r ↦ ∑ n₃ ∈ Finset.Icc 1 (min V r),
      ((min n₃ (M - 1) : ℕ) : ℝ) / (r : ℝ) * szpankowskiProb r V n₃)
    (fun r u' ↦ card_winsTopK r V (M - 1) u' hV)
    (fun ω S r e huS hS ↦ by
      have hm : u ∈ Finset.univ.filter (fun i : Fin N ↦ reserves ω i = true) := by rwa [hS]
      have hres : reserves ω u = true := (Finset.mem_filter.mp hm).2
      have hsing := singletonMiniSlots_eq_singletonBins ω S hS e
      have hfu : (fun j : Fin r ↦ ω.2.2 (e j).1) (e.symm ⟨u, huS⟩) = ω.2.2 u := by simp
      simp only [succeeds, decide_eq_true_eq, hres, true_and, winsTopK_iff, miniSlotRank,
        miniSlotRankOf_def, hsing, hfu])
  rw [h, successProbFormula]; congr 1
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n₃ _ ↦ by ring

/-- Lemma 1: Conditional on making a reservation, the probability that user `u` successfully
transmits its status update equals `successProbFormula N M V ρ γ`. -/
theorem lemma1_successProb (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| {ω | reserves ω u = true}]).real
        {ω | succeeds ω u = true} = successProbFormula N M V ρ γ := by
  rw [cond_measureReal_apply]
  have hinter : {ω : FrameOutcome N M V | reserves ω u = true} ∩ {ω | succeeds ω u = true} =
      {ω | succeeds ω u = true} := by
    ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨succeeds_implies_reserves h, h⟩⟩
  rw [hinter, prob_succeeds, prob_reserves]
  have hp_ne : packetAvailProb M ρ ≠ 0 := (packetAvailProb_pos (by omega) hρ0 hρ1).ne'
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  field_simp

/-- Exact unconditional probability that user `u` successfully transmits in data slot `α - 1`
(`α ∈ {2, …, M}`). -/
lemma prob_succeeds_and_offset (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) {α : ℕ} (hα : α ∈ Finset.Icc 2 M) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real
        {ω | succeeds ω u = true ∧ transmissionOffset ω u = α} =
      packetAvailProb M ρ * γ * dataSlotProbFormula N M V ρ γ α := by
  rw [Finset.mem_Icc] at hα
  have heq : {ω : FrameOutcome N M V | succeeds ω u = true ∧ transmissionOffset ω u = α} =
      {ω | reserves ω u = true ∧ (succeeds ω u = true ∧ transmissionOffset ω u = α)} := by
    ext ω; exact ⟨fun h ↦ ⟨succeeds_implies_reserves h.1, h⟩, fun h ↦ h.2⟩
  rw [heq]
  have h := sum_contention_event N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u
    (fun ω ↦ succeeds ω u = true ∧ transmissionOffset ω u = α)
    (fun r u' f ↦ winsRank f u' (α - 2))
    (fun r ↦ ∑ n₃ ∈ Finset.Icc (α - 1) (min V r), ((1 : ℝ) / (r : ℝ)) * szpankowskiProb r V n₃)
    (fun r u' ↦ by
      have hsub : α - 2 + 1 = α - 1 := by omega
      simpa [hsub] using card_winsRank r V (α - 2) u' hV)
    (fun ω S r e huS hS ↦ by
      have hm : u ∈ Finset.univ.filter (fun i : Fin N ↦ reserves ω i = true) := by rwa [hS]
      have hres : reserves ω u = true := (Finset.mem_filter.mp hm).2
      have hsing := singletonMiniSlots_eq_singletonBins ω S hS e
      have hfu : (fun j : Fin r ↦ ω.2.2 (e j).1) (e.symm ⟨u, huS⟩) = ω.2.2 u := by simp
      simp only [succeeds, decide_eq_true_eq, hres, true_and, transmissionOffset, winsRank_iff,
        miniSlotRank, miniSlotRankOf_def, hsing, hfu]
      exact ⟨fun ⟨⟨hm', _⟩, hoff⟩ ↦ ⟨hm', by omega⟩, fun ⟨hm', hrk⟩ ↦ ⟨⟨hm', by omega⟩, by omega⟩⟩)
  rw [h, dataSlotProbFormula]; congr 1
  refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n₃ _ ↦ by ring

/-- Corollary 1: Conditional on making a reservation, the probability that user `u` successfully
transmits in data slot `α - 1` (`α ∈ {2, …, M}`) equals `dataSlotProbFormula N M V ρ γ α`. -/
theorem corollary1_dataSlotProb (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (u : Fin N) {α : ℕ} (hα : α ∈ Finset.Icc 2 M) :
    ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)[| {ω | reserves ω u = true}]).real
        {ω | succeeds ω u = true ∧ transmissionOffset ω u = α} =
      dataSlotProbFormula N M V ρ γ α := by
  have hM : 1 ≤ M := by rw [Finset.mem_Icc] at hα; omega
  rw [cond_measureReal_apply]
  have hinter :
      {ω : FrameOutcome N M V | reserves ω u = true} ∩
        {ω | succeeds ω u = true ∧ transmissionOffset ω u = α} =
      {ω | succeeds ω u = true ∧ transmissionOffset ω u = α} := by
    ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨succeeds_implies_reserves h.1, h⟩⟩
  rw [hinter, prob_succeeds_and_offset N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u hα, prob_reserves]
  have hp_ne : packetAvailProb M ρ ≠ 0 := (packetAvailProb_pos hM hρ0 hρ1).ne'
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  field_simp

/-- The per-data-slot probabilities `dataSlotProbFormula` sum over `α ∈ {2, …, M}` to
`successProbFormula`. -/
theorem sum_dataSlotProb_eq_successProb (N M V : ℕ) (hM : 2 ≤ M) (ρ γ : ℝ) :
    ∑ α ∈ Finset.Icc 2 M, dataSlotProbFormula N M V ρ γ α =
      successProbFormula N M V ρ γ := by
  simp only [dataSlotProbFormula, successProbFormula]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  set c := ((N - 1).choose n₁ : ℝ) * (1 - packetAvailProb M ρ) ^ (N - 1 - n₁) *
      (packetAvailProb M ρ) ^ n₁ * (n₁.choose n₂ : ℝ) * (1 - γ) ^ (n₁ - n₂) * γ ^ n₂
  have hswap :
      ∑ α ∈ Finset.Icc 2 M, ∑ n₃ ∈ Finset.Icc (α - 1) (min V (n₂ + 1)),
        c * (1 / ((n₂ + 1 : ℕ) : ℝ)) * szpankowskiProb (n₂ + 1) V n₃ =
      ∑ n₃ ∈ Finset.Icc 1 (min V (n₂ + 1)), ∑ α ∈ Finset.Icc 2 (min (n₃ + 1) M),
        c * (1 / ((n₂ + 1 : ℕ) : ℝ)) * szpankowskiProb (n₂ + 1) V n₃ := by
    have hl : ∀ α ∈ Finset.Icc 2 M,
        ∑ n₃ ∈ Finset.Icc (α - 1) (min V (n₂ + 1)),
          c * (1 / ((n₂ + 1 : ℕ) : ℝ)) * szpankowskiProb (n₂ + 1) V n₃ =
        ∑ n₃ ∈ Finset.Icc 1 (min V (n₂ + 1)), if α - 1 ≤ n₃ then
          c * (1 / ((n₂ + 1 : ℕ) : ℝ)) * szpankowskiProb (n₂ + 1) V n₃ else 0 := by
      intro α hα; rw [Finset.mem_Icc] at hα; rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n₃; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl hl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₃ hn₃ ↦ ?_
    rw [Finset.mem_Icc] at hn₃; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext α; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hswap]
  refine Finset.sum_congr rfl fun n₃ hn₃ ↦ ?_
  rw [Finset.mem_Icc] at hn₃
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show min (n₃ + 1) M + 1 - 2 = min n₃ (M - 1) by
    omega]
  ring

/-- `successProbFormula` is strictly positive whenever `1 ≤ N`, `2 ≤ M`, `1 ≤ V`, `0 < ρ ≤ 1`,
`0 < γ ≤ 1`, and at least one non-degeneracy condition holds (`2 ≤ V ∨ N = 1 ∨ ρ < 1 ∨ γ < 1`). -/
theorem successProbFormula_pos (N M V : ℕ) (hN : 1 ≤ N) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hnd : 2 ≤ V ∨ N = 1 ∨ ρ < 1 ∨ γ < 1) :
    0 < successProbFormula N M V ρ γ := by
  let u : Fin N := ⟨0, by omega⟩
  have hps := prob_succeeds N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u
  have hpγ : 0 < packetAvailProb M ρ * γ := mul_pos (packetAvailProb_pos (by omega) hρ0 hρ1) hγ0
  suffices hpos : 0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real
      {ω | succeeds ω u = true} by nlinarith
  have hVpos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV
  have hwit : ∀ ω₀ : FrameOutcome N M V,
      reserves ω₀ u = true → ω₀.2.2 u = ⟨0, by omega⟩ →
      (∀ i : Fin N, reserves ω₀ i = true → ω₀.2.2 i = ω₀.2.2 u → i = u) →
      (∀ i s, 0 < if ω₀.1 i s = true then ρ else 1 - ρ) →
      (∀ i, 0 < if ω₀.2.1 i = true then γ else 1 - γ) →
      0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real {ω | succeeds ω u = true} := by
    intro ω₀ hru h0 huniq hA hB
    have hsing : ω₀.2.2 u ∈ singletonMiniSlots ω₀ := by
      simp only [singletonMiniSlots, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.card_eq_one]
      refine ⟨u, ?_⟩; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hri, hci⟩ ↦ huniq i hri hci, by rintro rfl; exact ⟨hru, rfl⟩⟩
    have hrank : miniSlotRank ω₀ (ω₀.2.2 u) < M - 1 := by
      have hz : miniSlotRank ω₀ (ω₀.2.2 u) = 0 := by
        rw [miniSlotRank, h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _; change ¬ v.1 < 0; omega
      omega
    have hsucc : succeeds ω₀ u = true := by
      simp only [succeeds, decide_eq_true_eq]; exact ⟨hru, hsing, hrank⟩
    have hmass : 0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real {ω₀} := by
      rw [frameMeasure_real_singleton]
      have h1 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦
        Finset.prod_pos fun s (_ : s ∈ Finset.univ) ↦ hA i s
      have h2 := Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦ hB i
      positivity
    rw [measureReal_eq_sum_ind]
    refine lt_of_lt_of_le hmass ?_
    have hle := Finset.single_le_sum (s := Finset.univ)
      (f := fun ω ↦ ({ω : FrameOutcome N M V | succeeds ω u = true}).indicator
        (fun ω ↦ (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real {ω}) ω)
      (fun ω _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) ω) (Finset.mem_univ ω₀)
    simpa [Set.indicator, hsucc] using hle
  rcases hnd with hV2 | hN1 | hρlt | hγlt
  · refine hwit
      (fun _ _ ↦ true, fun _ ↦ true, fun i ↦ if i = u then ⟨0, by omega⟩ else ⟨1, by omega⟩)
      (by simp only [reserves, hasPacket, decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨⟨⟨0, by omega⟩, trivial⟩, trivial⟩)
      (by simp) (fun i _ hci ↦ by by_contra hne; simp [hne] at hci)
      (fun _ _ ↦ by simpa using hρ0) (fun _ ↦ by simpa using hγ0)
  · refine hwit (fun _ _ ↦ true, fun _ ↦ true, fun _ ↦ ⟨0, by omega⟩)
      (by simp only [reserves, hasPacket, decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨⟨⟨0, by omega⟩, trivial⟩, trivial⟩)
      rfl (fun i _ _ ↦ Fin.ext (by omega))
      (fun _ _ ↦ by simpa using hρ0) (fun _ ↦ by simpa using hγ0)
  · refine hwit (fun i _ ↦ decide (i = u), fun _ ↦ true, fun _ ↦ ⟨0, by omega⟩)
      (by simp only [reserves, hasPacket, decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨⟨⟨0, by omega⟩, by simp⟩, trivial⟩)
      rfl (fun i hri _ ↦ by
        have hp := reserves_implies_hasPacket hri
        simp only [hasPacket, decide_eq_true_eq] at hp; rcases hp with ⟨_, hs⟩; simpa using hs)
      (fun i _ ↦ by by_cases hi : i = u <;> simp [hi] <;> linarith)
      (fun _ ↦ by simpa using hγ0)
  · refine hwit (fun _ _ ↦ true, fun i ↦ decide (i = u), fun _ ↦ ⟨0, by omega⟩)
      (by simp only [reserves, hasPacket, decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨⟨⟨0, by omega⟩, trivial⟩, by simp⟩)
      rfl (fun i hri _ ↦ by simp only [reserves, Bool.and_eq_true, decide_eq_true_eq] at hri
                            exact hri.2)
      (fun _ _ ↦ by simpa using hρ0)
      (fun i ↦ by by_cases hi : i = u <;> simp [hi] <;> linarith)

/-! ### Connection to `SystemModel` -/

/-- `packetAvailProb M ρ` agrees with `frameArrivalProb M ρ` from `SystemModel`. -/
theorem packetAvailProb_eq_frameArrivalProb (M : ℕ) (ρ : ℝ) :
    packetAvailProb M ρ = frameArrivalProb M ρ := by
  rw [packetAvailProb_def, frameArrivalProb_def]

/-- Single-user arrival weight `userArrWeight ρ f` equals `slotConfigProb M ρ f`. -/
theorem userArrWeight_eq_slotConfigProb {M : ℕ} (ρ : ℝ) (f : Fin M → Bool) :
    userArrWeight ρ f = slotConfigProb M ρ f := by
  rw [userArrWeight_def, slotConfigProb_def]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [slotWeight_def]

/-- Under `frameMeasure`, the probability that user `u` has a packet coincides with the
`slotArrivalMeasure` probability that at least one of the `M` slots has an arrival. -/
theorem prob_hasPacket_eq_slotArrivalMeasure (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : unitInterval) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    (frameMeasure N M V hV (ρ : ℝ) ρ.2.1 ρ.2.2 γ hγ0 hγ1).real
        {ω | hasPacket ω u = true} =
      (slotArrivalMeasure M ρ).real {s : Fin M → Bool | ∃ t : Fin M, s t = true} := by
  rw [prob_hasPacket, packetAvailProb_eq_frameArrivalProb, slotArrivalMeasure_hasArrival]

/-- Under `frameMeasure`, the unconditional probability that user `u` makes a reservation equals
`frameReserveProb M ρ γ` from `SystemModel`. -/
theorem prob_reserves_eq_frameReserveProb (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | reserves ω u = true} =
      frameReserveProb M ρ γ := by
  rw [prob_reserves, frameReserveProb_def, packetAvailProb_eq_frameArrivalProb, mul_comm]

private lemma card_filter_rank_lt {α : Type*} [LinearOrder α] (S : Finset α) (K : ℕ) :
    (S.filter fun v ↦ (S.filter (· < v)).card < K).card = min S.card K := by
  let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
  have hrank : ∀ k : Fin S.card, (S.filter (· < (e k).1)).card = k.1 := by
    intro k
    rw [← Finset.card_range k.1]
    refine Finset.card_bij (fun w hw ↦ (e.symm ⟨w, (Finset.mem_filter.mp hw).1⟩).1) ?_ ?_ ?_
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hwlt⟩
      rw [Finset.mem_range]
      have hlt : e.symm ⟨w, hwS⟩ < k := by
        rw [← e.lt_iff_lt, e.apply_symm_apply]
        exact hwlt
      exact hlt
    · intro w₁ hw₁ w₂ hw₂ hval
      have heq : e.symm ⟨w₁, (Finset.mem_filter.mp hw₁).1⟩ =
          e.symm ⟨w₂, (Finset.mem_filter.mp hw₂).1⟩ := Fin.ext hval
      exact congrArg Subtype.val (e.symm.injective heq)
    · intro j hj
      rw [Finset.mem_range] at hj
      let j' : Fin S.card := ⟨j, lt_trans hj k.isLt⟩
      refine ⟨(e j').1, Finset.mem_filter.mpr ⟨(e j').2, ?_⟩, ?_⟩
      · exact e.strictMono (show j' < k from hj)
      · simp [j']
  rw [← Finset.card_range (min S.card K)]
  refine Finset.card_bij (fun v hv ↦ (e.symm ⟨v, (Finset.mem_filter.mp hv).1⟩).1) ?_ ?_ ?_
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS, hlt⟩
    rw [Finset.mem_range, lt_min_iff]
    refine ⟨(e.symm ⟨v, hvS⟩).isLt, ?_⟩
    have hrv : (S.filter (· < v)).card = (e.symm ⟨v, hvS⟩).1 := by
      simpa only [e.apply_symm_apply] using hrank (e.symm ⟨v, hvS⟩)
    omega
  · intro v₁ hv₁ v₂ hv₂ hval
    have heq : e.symm ⟨v₁, (Finset.mem_filter.mp hv₁).1⟩ =
        e.symm ⟨v₂, (Finset.mem_filter.mp hv₂).1⟩ := Fin.ext hval
    exact congrArg Subtype.val (e.symm.injective heq)
  · intro j hj
    rw [Finset.mem_range, lt_min_iff] at hj
    let j' : Fin S.card := ⟨j, hj.1⟩
    refine ⟨(e j').1, Finset.mem_filter.mpr ⟨(e j').2, ?_⟩, ?_⟩
    · rw [hrank j']; exact hj.2
    · simp [j']

/-- In any single-frame realization `ω`, the number of successfully transmitting users equals
`assignedUsers M (singletonMiniSlots ω).card = min (singletonMiniSlots ω).card (M - 1)`. -/
theorem card_succeeds_eq_assignedUsers {N M V : ℕ} (ω : FrameOutcome N M V) :
    (Finset.univ.filter fun u : Fin N ↦ succeeds ω u = true).card =
      assignedUsers M (singletonMiniSlots ω).card := by
  rw [assignedUsers_def, ← card_filter_rank_lt (singletonMiniSlots ω) (M - 1)]
  refine Finset.card_bij (fun u _ ↦ ω.2.2 u) ?_ ?_ ?_
  · intro u hu
    have hsucc := (Finset.mem_filter.mp hu).2
    simp only [succeeds_def, decide_eq_true_eq] at hsucc
    exact Finset.mem_filter.mpr ⟨hsucc.2.1, by simpa only [miniSlotRank_def] using hsucc.2.2⟩
  · intro u₁ hu₁ u₂ hu₂ hval
    have hs₁ := (Finset.mem_filter.mp hu₁).2
    have hs₂ := (Finset.mem_filter.mp hu₂).2
    simp only [succeeds_def, decide_eq_true_eq] at hs₁ hs₂
    have hcard :
        (Finset.univ.filter fun u : Fin N ↦
          reserves ω u = true ∧ ω.2.2 u = ω.2.2 u₁).card = 1 := by
      have hm := hs₁.2.1
      simp only [singletonMiniSlots_def, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    exact Finset.card_le_one.mp hcard.le
      u₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hs₁.1, rfl⟩)
      u₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, hs₂.1, hval.symm⟩)
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS, hrank⟩
    have hcard :
        (Finset.univ.filter fun u : Fin N ↦ reserves ω u = true ∧ ω.2.2 u = v).card = 1 := by
      simp only [singletonMiniSlots_def, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
      exact hvS
    rcases Finset.card_eq_one.mp hcard with ⟨u, hu_eq⟩
    have hum : u ∈ Finset.univ.filter fun u : Fin N ↦ reserves ω u = true ∧ ω.2.2 u = v := by
      rw [hu_eq]; exact Finset.mem_singleton_self u
    rcases (Finset.mem_filter.mp hum).2 with ⟨hres, hval⟩
    refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩, hval⟩
    simp only [succeeds_def, decide_eq_true_eq, hval, miniSlotRank_def]
    exact ⟨hres, hvS, hrank⟩

/-- In any single-frame realization `ω`, at most `dataSlotCount M = M - 1` users successfully
transmit. -/
theorem card_succeeds_le_dataSlotCount {N M V : ℕ} (ω : FrameOutcome N M V) :
    (Finset.univ.filter fun u : Fin N ↦ succeeds ω u = true).card ≤ dataSlotCount M := by
  rw [card_succeeds_eq_assignedUsers]
  exact assignedUsers_le_dataSlotCount M (singletonMiniSlots ω).card

/-- In any single-frame realization `ω`, the successfully transmitting users and the wasted data
slots partition the `dataSlotCount M = M - 1` data slots of the frame. -/
theorem card_succeeds_add_wastedDataSlots {N M V : ℕ} (ω : FrameOutcome N M V) :
    (Finset.univ.filter fun u : Fin N ↦ succeeds ω u = true).card +
      wastedDataSlots M (singletonMiniSlots ω).card = dataSlotCount M := by
  rw [card_succeeds_eq_assignedUsers]
  exact assignedUsers_add_wastedDataSlots M (singletonMiniSlots ω).card

end Papers.arxiv_2206_00874
