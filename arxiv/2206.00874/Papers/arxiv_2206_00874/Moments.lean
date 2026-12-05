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

public import PaperLib.Probability.MarkovProcess.DiscreteStoppingShift
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2206_00874.Renewal
public import Papers.arxiv_2206_00874.ServiceTime

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite-Frame FSA-RD Process and Inter-Frame Time Moments

This module formalizes the infinite-frame FSA-RD probability space `NetworkOmega` /
`networkMeasure`, recalls the canonical stopping-time shift infrastructure from
`PaperLib.Probability.MarkovProcess.DiscreteStoppingShift`, and formalizes the Sec. II.A
i.i.d. frame-level arrival indicators, the frame-level renewal variables `W_i`, `K_i`,
`Y_i = W_i + K_i`, and Eqs. (1), (2), and (11)–(17) of Wang and Chen (`arXiv:2206.00874v1`)
under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function ProbabilityTheory

namespace Papers.arxiv_2206_00874

/-! ### Stopping-Time Shift Infrastructure on Countable I.I.D. Spaces -/

section StoppingShift

variable {E : Type*}

/-- Post-stopping-time shifted sequence `m ↦ ω (T ω + 1 + m)`. -/
abbrev shiftAfter (T : (ℕ → E) → ℕ) (ω : ℕ → E) : ℕ → E :=
  ProbabilityTheory.shiftAfter T ω

/-- Definitional unfolding of `shiftAfter`. -/
theorem shiftAfter_apply (T : (ℕ → E) → ℕ) (ω : ℕ → E) (m : ℕ) :
    shiftAfter T ω m = ω (T ω + 1 + m) :=
  ProbabilityTheory.shiftAfter_apply T ω m

/-- Exact discrete-time stopping-time condition: `{T = n}` depends only on coordinates `0, …, n`. -/
abbrev IsStoppingTime (T : (ℕ → E) → ℕ) : Prop :=
  ProbabilityTheory.IsDiscreteStoppingTime T

/-- Unfolding characterization of `IsStoppingTime`. -/
theorem isStoppingTime_iff (T : (ℕ → E) → ℕ) :
    IsStoppingTime T ↔
      ∀ n : ℕ, ∃ B : Set (Fin (n + 1) → E),
        {ω : ℕ → E | T ω = n} = (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B :=
  ProbabilityTheory.isDiscreteStoppingTime_iff T

variable [MeasurableSpace E]

/-- Almost-everywhere discrete-time stopping-time condition: `T` is measurable and `{T = n}`
agrees `P`-a.e. with a prefix event on coordinates `0, …, n`. -/
abbrev IsAEStoppingTime (P : Measure (ℕ → E)) (T : (ℕ → E) → ℕ) : Prop :=
  ProbabilityTheory.IsAEDiscreteStoppingTime P T

/-- Unfolding characterization of `IsAEStoppingTime`. -/
theorem isAEStoppingTime_iff (P : Measure (ℕ → E)) (T : (ℕ → E) → ℕ) :
    IsAEStoppingTime P T ↔
      Measurable T ∧ ∀ n : ℕ, ∃ B : Set (Fin (n + 1) → E),
        {ω : ℕ → E | T ω = n} =ᵐ[P] (fun ω (j : Fin (n + 1)) ↦ ω j.1) ⁻¹' B :=
  ProbabilityTheory.isAEDiscreteStoppingTime_iff P T

/-- The post-stopping-time shift `shiftAfter T` is measurable whenever `T` is measurable. -/
theorem measurable_shiftAfter {T : (ℕ → E) → ℕ} (hT : Measurable T) : Measurable (shiftAfter T) :=
  ProbabilityTheory.measurable_shiftAfter hT

variable [DiscreteMeasurableSpace E] [Countable E]

/-- Every exact stopping time is measurable and an a.e. stopping time for any measure `P`. -/
theorem IsStoppingTime.isAEStoppingTime {P : Measure (ℕ → E)} {T : (ℕ → E) → ℕ}
    (hT : IsStoppingTime T) : IsAEStoppingTime P T :=
  ProbabilityTheory.IsDiscreteStoppingTime.isAEDiscreteStoppingTime hT

/-- Strong Markov stationarity: shifting an i.i.d. sequence after any a.e. stopping time `T`
preserves `Measure.infinitePi (fun _ ↦ μ)`. -/
theorem map_shiftAfter_eq {μ : Measure E} [IsProbabilityMeasure μ]
    {T : (ℕ → E) → ℕ} (hT : IsAEStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) T) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (shiftAfter T) =
      Measure.infinitePi (fun _ : ℕ ↦ μ) :=
  ProbabilityTheory.map_shiftAfter_eq hT

/-- Strong Markov independence: for any a.e. stopping time `T`, `shiftAfter T` is independent of
`(T, ω (T ω))`. -/
theorem indepFun_stopping_shiftAfter {μ : Measure E} [IsProbabilityMeasure μ]
    {T : (ℕ → E) → ℕ} (hT : IsAEStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) T) :
    IndepFun (fun ω ↦ (T ω, ω (T ω))) (shiftAfter T) (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ProbabilityTheory.indepFun_stopping_shiftAfter hT

omit [Countable E] in
/-- Every `i`-th hitting time `hitTime A · i` is an a.e. stopping time under
`Measure.infinitePi (fun _ ↦ μ)`. -/
theorem isAEStoppingTime_hitTime {μ : Measure E} [IsProbabilityMeasure μ] (A : Set E) (i : ℕ) :
    IsAEStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) (fun ω ↦ hitTime A ω i) :=
  ProbabilityTheory.isAEDiscreteStoppingTime_hitTime A i

omit [Countable E] in
/-- The first hitting time `firstHitFrom A · 0` is an a.e. stopping time under
`Measure.infinitePi (fun _ ↦ μ)`. -/
theorem isAEStoppingTime_firstHitFrom_zero {μ : Measure E} [IsProbabilityMeasure μ] (A : Set E) :
    IsAEStoppingTime (Measure.infinitePi (fun _ : ℕ ↦ μ)) (fun ω ↦ firstHitFrom A ω 0) :=
  ProbabilityTheory.isAEDiscreteStoppingTime_firstHitFrom_zero A

end StoppingShift

/-! ### Infinite-Frame FSA-RD Probability Space and Renewal Variables -/

section NetworkSpace

/-- Infinite-frame sample space for `N` users, frame length `M`, and `V` mini-slots. -/
abbrev NetworkOmega (N M V : ℕ) := ℕ → FrameOutcome N M V

/-- Infinite i.i.d. product probability measure on `NetworkOmega N M V`. -/
noncomputable def networkMeasure (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Measure (NetworkOmega N M V) :=
  Measure.infinitePi (fun _ : ℕ ↦ frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)

/-- Definitional unfolding of `networkMeasure`. -/
theorem networkMeasure_def (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 =
      Measure.infinitePi (fun _ : ℕ ↦ frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) := by rfl

/-- `networkMeasure` is a probability measure. -/
instance isProbabilityMeasure_networkMeasure (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsProbabilityMeasure (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) := by
  rw [networkMeasure_def]; infer_instance

/-- Under `networkMeasure`, the frame-level packet-arrival indicators `k ↦ hasPacket (ω k) u` are
mutually independent across frames `k : ℕ`. -/
theorem iIndepFun_hasPacket_frames (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    ProbabilityTheory.iIndepFun (fun k (ω : NetworkOmega N M V) ↦ hasPacket (ω k) u)
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) := by
  rw [networkMeasure_def]
  exact ProbabilityTheory.iIndepFun_infinitePi
    (X := fun _ (x : FrameOutcome N M V) ↦ hasPacket x u) fun _ _ _ ↦ MeasurableSet.of_discrete

/-- Under `networkMeasure`, the marginal probability that user `u` generates at least one status
update in frame `k` equals `frameArrivalProb M ρ = 1 - (1 - ρ)^M`. -/
theorem prob_hasPacket_frame (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (k : ℕ) :
    (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real {ω | hasPacket (ω k) u = true} =
      frameArrivalProb M ρ := by
  have hmap : (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).map (fun ω ↦ ω k) =
      frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 := by
    rw [networkMeasure_def]
    exact Measure.infinitePi_map_eval
      (fun _ : ℕ ↦ frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) k
  have hmeas : Measurable (fun ω : NetworkOmega N M V ↦ ω k) := measurable_pi_apply k
  have hset : {ω : NetworkOmega N M V | hasPacket (ω k) u = true} =
      (fun ω ↦ ω k) ⁻¹' {x : FrameOutcome N M V | hasPacket x u = true} := rfl
  rw [measureReal_def, hset, ← Measure.map_apply hmeas MeasurableSet.of_discrete, hmap,
    ← measureReal_def, prob_hasPacket, packetAvailProb_eq_frameArrivalProb]

/-- Single-frame event that user `u` successfully transmits its status update. -/
def succEvent {N M V : ℕ} (u : Fin N) : Set (FrameOutcome N M V) := {x | succeeds x u = true}

/-- Definitional unfolding of `succEvent`. -/
theorem succEvent_def {N M V : ℕ} (u : Fin N) :
    succEvent (M := M) (V := V) u = {x | succeeds x u = true} := by rfl

/-- Membership characterization of `succEvent`. -/
@[simp] theorem mem_succEvent_iff {N M V : ℕ} (u : Fin N) (x : FrameOutcome N M V) :
    x ∈ succEvent u ↔ succeeds x u = true := by rfl

/-- Single-frame event that user `u` generates at least one status update. -/
def pktEvent {N M V : ℕ} (u : Fin N) : Set (FrameOutcome N M V) := {x | hasPacket x u = true}

/-- Definitional unfolding of `pktEvent`. -/
theorem pktEvent_def {N M V : ℕ} (u : Fin N) :
    pktEvent (M := M) (V := V) u = {x | hasPacket x u = true} := by rfl

/-- Membership characterization of `pktEvent`. -/
@[simp] theorem mem_pktEvent_iff {N M V : ℕ} (u : Fin N) (x : FrameOutcome N M V) :
    x ∈ pktEvent u ↔ hasPacket x u = true := by rfl

/-- Successful transmission in a frame implies having a packet in that frame. -/
theorem succEvent_subset_pktEvent {N M V : ℕ} (u : Fin N) :
    succEvent (M := M) (V := V) u ⊆ pktEvent u :=
  fun _ hx ↦ reserves_implies_hasPacket (succeeds_implies_reserves hx)

/-- Index of the `i`-th frame in which user `u` successfully transmits. -/
noncomputable def succFrame {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  hitTime (succEvent u) ω i

/-- End slot `t_i^* = (succFrame u ω i + 2) * M` of user `u`'s `i`-th transmission frame
(frame `succFrame u ω i + 1`, since updates arriving in frame `k` are transmitted in
frame `k + 1`). -/
noncomputable def frameEnd {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  (succFrame u ω i + 2) * M

/-- Initial waiting frames before the first frame where user `u` has a packet. -/
noncomputable def waitFrames0 {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) : ℕ :=
  firstHitFrom (pktEvent u) ω 0

/-- Initial waiting time `W_0 = waitFrames0 * M` (in slots). -/
noncomputable def waitTime0 {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) : ℕ :=
  waitFrames0 u ω * M

/-- Initial inter-frame time `Y_0 = (firstHitFrom (succEvent u) ω 0 + 1) * M` (in slots). -/
noncomputable def interFrameTime0 {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) : ℕ :=
  (firstHitFrom (succEvent u) ω 0 + 1) * M

/-- Initial active time `K_0 = Y_0 - W_0` (in slots). -/
noncomputable def activeTime0 {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) : ℕ :=
  interFrameTime0 u ω - waitTime0 u ω

/-- Cycle-`i` start slot `G_{i+1}` of the first frame after `t_i^*` where user `u` has a packet. -/
noncomputable def availStart {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  frameEnd u ω i + waitTime0 u (shiftAfter (succFrame u · i) ω)

/-- Cycle-`i` waiting time `W_{i+1} = G_{i+1} - t_i^*` (in slots). -/
noncomputable def waitingTime {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  waitTime0 u (shiftAfter (succFrame u · i) ω)

/-- Cycle-`i` active time `K_{i+1} = t_{i+1}^* - G_{i+1}` (in slots). -/
noncomputable def activeTime {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  activeTime0 u (shiftAfter (succFrame u · i) ω)

/-- Cycle-`i` inter-frame time `Y_{i+1} = t_{i+1}^* - t_i^*` (in slots). -/
noncomputable def interFrameTime {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  interFrameTime0 u (shiftAfter (succFrame u · i) ω)

/-- Definitional unfolding of `succFrame`. -/
theorem succFrame_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    succFrame u ω i = hitTime (succEvent u) ω i := by rfl

/-- Definitional unfolding of `frameEnd`. -/
theorem frameEnd_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    frameEnd u ω i = (succFrame u ω i + 2) * M := by rfl

/-- Definitional unfolding of `waitFrames0`. -/
theorem waitFrames0_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) :
    waitFrames0 u ω = firstHitFrom (pktEvent u) ω 0 := by rfl

/-- Definitional unfolding of `waitTime0`. -/
theorem waitTime0_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) :
    waitTime0 u ω = waitFrames0 u ω * M := by rfl

/-- Definitional unfolding of `interFrameTime0`. -/
theorem interFrameTime0_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) :
    interFrameTime0 u ω = (firstHitFrom (succEvent u) ω 0 + 1) * M := by rfl

/-- Definitional unfolding of `activeTime0`. -/
theorem activeTime0_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) :
    activeTime0 u ω = interFrameTime0 u ω - waitTime0 u ω := by rfl

/-- Definitional unfolding of `availStart`. -/
theorem availStart_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    availStart u ω i = frameEnd u ω i + waitingTime u ω i := by rfl

/-- Definitional unfolding of `waitingTime`. -/
theorem waitingTime_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    waitingTime u ω i = waitTime0 u (shiftAfter (succFrame u · i) ω) := by rfl

/-- Definitional unfolding of `activeTime`. -/
theorem activeTime_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    activeTime u ω i = activeTime0 u (shiftAfter (succFrame u · i) ω) := by rfl

/-- Definitional unfolding of `interFrameTime`. -/
theorem interFrameTime_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    interFrameTime u ω i = interFrameTime0 u (shiftAfter (succFrame u · i) ω) := by rfl

/-- Along any path visiting `succEvent u` infinitely often, the first packet-availability frame
occurs no later than the first successful frame. -/
theorem waitFrames0_le_firstHitFrom_succEvent {N M V : ℕ} (u : Fin N)
    {ω : NetworkOmega N M V} (hω : ω ∈ infinitelyOften (succEvent u)) :
    waitFrames0 u ω ≤ firstHitFrom (succEvent u) ω 0 := by
  classical
  have hs : ∃ d : ℕ, ω (0 + d) ∈ succEvent u :=
    let ⟨k, _, hk⟩ := (mem_infinitelyOften_iff.mp hω) 0; ⟨k, by simpa using hk⟩
  have hp : ∃ d : ℕ, ω (0 + d) ∈ pktEvent u :=
    let ⟨d, hd⟩ := hs; ⟨d, succEvent_subset_pktEvent u hd⟩
  rw [waitFrames0_def, firstHitFrom_eq_find hp, firstHitFrom_eq_find hs]
  exact Nat.find_min' hp (succEvent_subset_pktEvent u (Nat.find_spec hs))

/-- Initial-cycle decomposition `W_0 + K_0 = Y_0` on paths visiting `succEvent u` infinitely
often. -/
theorem waitTime0_add_activeTime0 {N M V : ℕ} (u : Fin N)
    {ω : NetworkOmega N M V} (hω : ω ∈ infinitelyOften (succEvent u)) :
    waitTime0 u ω + activeTime0 u ω = interFrameTime0 u ω :=
  Nat.add_sub_of_le (Nat.mul_le_mul_right M
    (Nat.le_succ_of_le (waitFrames0_le_firstHitFrom_succEvent u hω)))

/-- Cycle-`i` inter-frame time equals `(renewalGap (succEvent u) ω (i + 1) + 1) * M`. -/
theorem interFrameTime_eq_renewalGap {N M V : ℕ} (u : Fin N)
    (ω : NetworkOmega N M V) (i : ℕ) :
    interFrameTime u ω i = (renewalGap (succEvent u) ω (i + 1) + 1) * M := by
  have hsh : firstHitFrom (succEvent u) (shiftAfter (succFrame u · i) ω) 0 =
      firstHitFrom (succEvent u) ω (succFrame u ω i + 1) :=
    ProbabilityTheory.firstHitFrom_shiftAfter_zero (succEvent u) (succFrame u · i) ω
  rw [interFrameTime_def, interFrameTime0_def, hsh, succFrame_def, ← renewalGap_succ]

/-- Pathwise frame-end recursion `t_i^* + Y_{i+1} = t_{i+1}^*`. -/
theorem frameEnd_add_interFrameTime {N M V : ℕ} (u : Fin N)
    (ω : NetworkOmega N M V) (i : ℕ) :
    frameEnd u ω i + interFrameTime u ω i = frameEnd u ω (i + 1) := by
  rw [frameEnd_def, frameEnd_def, interFrameTime_eq_renewalGap, succFrame_def, succFrame_def,
    hitTime_succ_eq]; ring

/-- Cycle-`i` decomposition `W_{i+1} + K_{i+1} = Y_{i+1}` on paths visiting `succEvent u`
infinitely often. -/
theorem waitingTime_add_activeTime {N M V : ℕ} (u : Fin N)
    {ω : NetworkOmega N M V} (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    waitingTime u ω i + activeTime u ω i = interFrameTime u ω i :=
  waitTime0_add_activeTime0 u
    (ProbabilityTheory.shiftAfter_mem_infinitelyOften (succFrame u · i) hω)

/-- Pathwise active-time identity `G_{i+1} + K_{i+1} = t_{i+1}^*` on paths visiting `succEvent u`
infinitely often. -/
theorem availStart_add_activeTime {N M V : ℕ} (u : Fin N)
    {ω : NetworkOmega N M V} (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    availStart u ω i + activeTime u ω i = frameEnd u ω (i + 1) := by
  rw [availStart_def, add_assoc, waitingTime_add_activeTime u hω i, frameEnd_add_interFrameTime]

/-- Pathwise renewal recursion for `K_0` on paths visiting `succEvent u` infinitely often. -/
theorem activeTime0_recursion {N M V : ℕ} (u : Fin N)
    {ω : NetworkOmega N M V} (hω : ω ∈ infinitelyOften (succEvent u)) :
    activeTime0 u ω =
      if succeeds (ω (waitFrames0 u ω)) u = true then M
      else M + waitTime0 u (shiftAfter (waitFrames0 u) ω) +
        activeTime0 u (shiftAfter (waitFrames0 u) ω) := by
  classical
  have hs : ∃ d : ℕ, ω (0 + d) ∈ succEvent u :=
    let ⟨k, _, hk⟩ := (mem_infinitelyOften_iff.mp hω) 0; ⟨k, by simpa using hk⟩
  have hle := waitFrames0_le_firstHitFrom_succEvent u hω
  have hs_eq : firstHitFrom (succEvent u) ω 0 = Nat.find hs := firstHitFrom_eq_find hs
  have hs_mem : ω (firstHitFrom (succEvent u) ω 0) ∈ succEvent u := by
    rw [hs_eq]; simpa using Nat.find_spec hs
  have hs_min : ∀ k < firstHitFrom (succEvent u) ω 0, ω k ∉ succEvent u := fun k hk ↦ by
    rw [hs_eq] at hk; simpa using Nat.find_min hs hk
  by_cases hsucc : succeeds (ω (waitFrames0 u ω)) u = true
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsucc h]
    have hge : firstHitFrom (succEvent u) ω 0 ≤ waitFrames0 u ω := by
      rw [hs_eq]; exact Nat.find_min' hs (by simpa using hsucc)
    rw [activeTime0_def, interFrameTime0_def, waitTime0_def, le_antisymm hge hle,
      Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsucc]
    have hlt : waitFrames0 u ω < firstHitFrom (succEvent u) ω 0 :=
      lt_of_le_of_ne hle fun heq ↦ hsucc (heq ▸ hs_mem)
    have hle' : waitFrames0 u ω + 1 ≤ firstHitFrom (succEvent u) ω 0 := by omega
    have hpost_ex : ∃ d : ℕ, ω (waitFrames0 u ω + 1 + d) ∈ succEvent u :=
      ⟨firstHitFrom (succEvent u) ω 0 - (waitFrames0 u ω + 1), by rwa [Nat.add_sub_of_le hle']⟩
    have hpost_eq : firstHitFrom (succEvent u) (shiftAfter (waitFrames0 u) ω) 0 =
        firstHitFrom (succEvent u) ω 0 - (waitFrames0 u ω + 1) := by
      have hsh : firstHitFrom (succEvent u) (shiftAfter (waitFrames0 u) ω) 0 =
          firstHitFrom (succEvent u) ω (waitFrames0 u ω + 1) :=
        ProbabilityTheory.firstHitFrom_shiftAfter_zero (succEvent u) (waitFrames0 u) ω
      rw [hsh, firstHitFrom_eq_find hpost_ex]
      exact (Nat.find_eq_iff hpost_ex).mpr
        ⟨by rwa [Nat.add_sub_of_le hle'], fun m hm ↦ hs_min _ (by omega)⟩
    have hsum_post := waitTime0_add_activeTime0 u
      (ProbabilityTheory.shiftAfter_mem_infinitelyOften (waitFrames0 u) hω)
    rw [add_assoc, hsum_post, interFrameTime0_def, hpost_eq, activeTime0_def,
      interFrameTime0_def, waitTime0_def, ← Nat.sub_mul]
    have hnum : firstHitFrom (succEvent u) ω 0 + 1 - waitFrames0 u ω =
        1 + (firstHitFrom (succEvent u) ω 0 - (waitFrames0 u ω + 1) + 1) := by omega
    rw [hnum, Nat.add_mul, one_mul]

private lemma measurable_waitFrames0 {N M V : ℕ} (u : Fin N) :
    Measurable (waitFrames0 (M := M) (V := V) u) := measurable_firstHitFrom (pktEvent u) 0

private lemma measurable_waitTime0 {N M V : ℕ} (u : Fin N) :
    Measurable (waitTime0 (M := M) (V := V) u) := (measurable_waitFrames0 u).mul_const M

private lemma measurable_interFrameTime0 {N M V : ℕ} (u : Fin N) :
    Measurable (interFrameTime0 (M := M) (V := V) u) :=
  ((measurable_firstHitFrom (succEvent u) 0).add_const 1).mul_const M

private lemma measurable_activeTime0 {N M V : ℕ} (u : Fin N) :
    Measurable (activeTime0 (M := M) (V := V) u) :=
  (measurable_interFrameTime0 u).sub (measurable_waitTime0 u)

/-- Same-law transfer: for every cycle `i`, `(W_{i+1}, K_{i+1}, Y_{i+1})` has the same joint law
as `(W_0, K_0, Y_0)`. -/
theorem identDistrib_cycle_triple (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    IdentDistrib
      (fun ω ↦ (waitingTime u ω i, activeTime u ω i, interFrameTime u ω i))
      (fun ω ↦ (waitTime0 u ω, activeTime0 u ω, interFrameTime0 u ω))
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) := by
  have hshift_stop : IsAEStoppingTime (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)
      (succFrame u · i) := isAEStoppingTime_hitTime (succEvent u) i
  have hshift_meas := measurable_shiftAfter hshift_stop.measurable
  have htriple_meas : Measurable
      (fun ω : NetworkOmega N M V ↦ (waitTime0 u ω, activeTime0 u ω, interFrameTime0 u ω)) :=
    (measurable_waitTime0 u).prodMk ((measurable_activeTime0 u).prodMk
      (measurable_interFrameTime0 u))
  refine ⟨(htriple_meas.comp hshift_meas).aemeasurable, htriple_meas.aemeasurable, ?_⟩
  change (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).map
      ((fun ω ↦ (waitTime0 u ω, activeTime0 u ω, interFrameTime0 u ω)) ∘
        shiftAfter (succFrame u · i)) = _
  rw [← Measure.map_map htriple_meas hshift_meas, networkMeasure_def, map_shiftAfter_eq hshift_stop]

end NetworkSpace

/-! ### Distributions, Independence, `L²` Integrability, and Moments (Eqs. (1)–(2), (11)–(17)) -/

section Moments

private lemma prob_pktEvent_pos (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (u : Fin N) :
    0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u) := by
  change 0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real {ω | hasPacket ω u = true}
  rw [prob_hasPacket]; exact packetAvailProb_pos hM hρ0 hρ1

private lemma prob_succEvent_pos (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u) := by
  change 0 < (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real {ω | succeeds ω u = true}
  rw [prob_succeeds]; have hp := packetAvailProb_pos hM hρ0 hρ1; positivity

private lemma unitInterval_ne_zero_of_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hpos : 0 < x) :
    (⟨x, hx0, hx1⟩ : unitInterval) ≠ 0 := fun h0 ↦ by
  have hv : x = 0 := congrArg Subtype.val h0
  linarith

private lemma indepFun_congr_right {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {X : Ω → α} {Y Y' : Ω → β}
    (h : IndepFun X Y μ) (hae : Y =ᵐ[μ] Y') : IndepFun X Y' μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  have hpre : Y ⁻¹' t =ᵐ[μ] Y' ⁻¹' t := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_preimage, hω]
  have hint : X ⁻¹' s ∩ Y ⁻¹' t =ᵐ[μ] X ⁻¹' s ∩ Y' ⁻¹' t := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_inter_iff, Set.mem_preimage, hω]
  rw [← measure_congr hint, ← measure_congr hpre]
  exact h s t hs ht

private lemma hasLaw_firstHit_event (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {A : Set (FrameOutcome N M V)}
    (hA : 0 < (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real A) :
    HasLaw (fun ω : NetworkOmega N M V ↦ firstHitFrom A ω 0)
      (ProbabilityTheory.geometricMeasure
        ⟨(frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real A,
          measureReal_nonneg, measureReal_le_one⟩)
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) := by
  have hblock := hasLaw_renewalBlock (μ := frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) hA 0
  have : IsProbabilityMeasure ((frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)[| A]) :=
    ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ by
      have : (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real A = 0 := by
        simp [measureReal_def, h0]
      linarith
  refine ⟨(measurable_firstHitFrom A 0).aemeasurable, ?_⟩
  have hcomp : (fun ω : NetworkOmega N M V ↦ firstHitFrom A ω 0) =
      Prod.fst ∘ (fun ω ↦ renewalBlock A ω 0) := by
    funext ω; simp [renewalBlock_def, renewalGap_zero]
  rw [hcomp, networkMeasure_def, ← Measure.map_map measurable_fst (measurable_renewalBlock A 0),
    hblock.map_eq, cycleMeasure_def, Measure.map_fst_prod]; simp

private lemma identDistrib_firstHit_comp (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {A : Set (FrameOutcome N M V)}
    (hA : 0 < (frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real A) (g : ℕ → ℝ) :
    IdentDistrib (fun ω : NetworkOmega N M V ↦ g (firstHitFrom A ω 0)) g
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)
      (ProbabilityTheory.geometricMeasure
        ⟨(frameMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1).real A,
          measureReal_nonneg, measureReal_le_one⟩) := by
  have hlaw := hasLaw_firstHit_event N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 hA
  exact ⟨(measurable_from_top.comp (measurable_firstHitFrom A 0)).aemeasurable,
    measurable_from_top.aemeasurable, by
      rw [show (fun ω ↦ g (firstHitFrom A ω 0)) = g ∘ (fun ω ↦ firstHitFrom A ω 0) from rfl,
        ← Measure.map_map measurable_from_top (measurable_firstHitFrom A 0), hlaw.map_eq]⟩

private lemma identDistrib_waitingTime (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) (f : ℕ → ℝ) :
    IdentDistrib (fun ω ↦ f (waitingTime u ω i)) (fun ω ↦ f (waitTime0 u ω))
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) :=
  ((identDistrib_cycle_triple N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).comp measurable_fst).comp
    (measurable_from_top (f := f))

private lemma identDistrib_activeTime (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) (f : ℕ → ℝ) :
    IdentDistrib (fun ω ↦ f (activeTime u ω i)) (fun ω ↦ f (activeTime0 u ω))
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) :=
  ((identDistrib_cycle_triple N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).comp
    (measurable_fst.comp measurable_snd)).comp (measurable_from_top (f := f))

private lemma identDistrib_interFrameTime (N M V : ℕ) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) (f : ℕ → ℝ) :
    IdentDistrib (fun ω ↦ f (interFrameTime u ω i)) (fun ω ↦ f (interFrameTime0 u ω))
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1)
      (networkMeasure N M V hV ρ hρ0 hρ1 γ hγ0 hγ1) :=
  ((identDistrib_cycle_triple N M V hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).comp
    (measurable_snd.comp measurable_snd)).comp (measurable_from_top (f := f))

/-- Probability mass function of the waiting time `W_{i+1}`:
`P(W_{i+1} = x M) = (1 - p)^x p` where `p = packetAvailProb M ρ`. -/
theorem prob_waitingTime (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i x : ℕ) :
    (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real {ω | waitingTime u ω i = x * M} =
      (1 - packetAvailProb M ρ) ^ x * packetAvailProb M ρ := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1
  have h1 : P {ω | waitingTime u ω i = x * M} = P {ω | waitTime0 u ω = x * M} :=
    ((identDistrib_cycle_triple N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u i).comp
      measurable_fst).measure_mem_eq (MeasurableSet.singleton (x * M))
  have h2 : {ω : NetworkOmega N M V | waitTime0 u ω = x * M} = waitFrames0 u ⁻¹' {x} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, waitTime0_def]
    exact Nat.mul_left_inj (by omega : M ≠ 0)
  have hA := prob_pktEvent_pos N M V hM hV hρ0 hρ1 hγ0 hγ1 u
  have hlaw := hasLaw_firstHit_event N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 hA
  have hp_val : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u) =
      packetAvailProb M ρ := prob_hasPacket N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u
  have hp_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hwf : waitFrames0 u = fun ω : NetworkOmega N M V ↦ firstHitFrom (pktEvent u) ω 0 :=
    funext fun ω ↦ waitFrames0_def u ω
  have h3 : P (waitFrames0 u ⁻¹' {x}) = ProbabilityTheory.geometricMeasure
      ⟨(frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u),
        measureReal_nonneg, measureReal_le_one⟩ {x} := by
    rw [hwf, ← Measure.map_apply (measurable_firstHitFrom _ 0) (MeasurableSet.singleton x)]
    exact congrArg (fun ν : Measure ℕ ↦ ν {x}) hlaw.map_eq
  have hle1 : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u) ≤ 1 :=
    measureReal_le_one
  have hnn : 0 ≤ (1 - (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u)) ^ x *
      (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hle1) x) hA.le
  rw [measureReal_def, h1, h2, h3, geometricMeasure_singleton hp_ne, ENNReal.toReal_ofReal hnn]
  simp [hp_val]

/-- The waiting time `waitingTime u · i` belongs to `L²` under `networkMeasure`. -/
theorem memLp_two_waitingTime (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    MemLp (fun ω ↦ (waitingTime u ω i : ℝ)) 2
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1) := by
  have hA := prob_pktEvent_pos N M V hM hV hρ0 hρ1 hγ0 hγ1 u
  have hid0 := identDistrib_firstHit_comp N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 hA
    (fun n : ℕ ↦ (n : ℝ) * (M : ℝ))
  have hp_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hcast : (fun ω : NetworkOmega N M V ↦ (waitTime0 u ω : ℝ)) =
      fun ω ↦ (firstHitFrom (pktEvent u) ω 0 : ℝ) * (M : ℝ) := by
    ext ω; simp [waitTime0_def, waitFrames0_def]
  exact (identDistrib_waitingTime N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u i
    (fun n ↦ (n : ℝ))).memLp_iff.mpr (by
      rw [hcast]; exact hid0.memLp_iff.mpr ((memLp_two_geometricMeasure_cast _ hp_ne).mul_const _))

/-- The waiting time `waitingTime u · i` is integrable under `networkMeasure`. -/
theorem integrable_waitingTime (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    Integrable (fun ω ↦ (waitingTime u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1) :=
  (memLp_two_waitingTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 u i).integrable one_le_two

/-- Eq. (1): Expected waiting time `E[W_{i+1}] = (1 - p) M / p`. -/
theorem expected_waitingTime (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    ∫ ω, (waitingTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1) =
      (1 - packetAvailProb M ρ) * (M : ℝ) / packetAvailProb M ρ := by
  have hA := prob_pktEvent_pos N M V hM hV hρ0 hρ1 hγ0 hγ1 u
  have hp_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hp_val : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u) =
      packetAvailProb M ρ := prob_hasPacket N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u
  rw [(identDistrib_waitingTime N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u i (fun n ↦ (n : ℝ))).integral_eq]
  have hcast : (fun ω : NetworkOmega N M V ↦ (waitTime0 u ω : ℝ)) =
      fun ω ↦ (firstHitFrom (pktEvent u) ω 0 : ℝ) * (M : ℝ) := by
    ext ω; simp [waitTime0_def, waitFrames0_def]
  rw [hcast, (identDistrib_firstHit_comp N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 hA
      (fun n : ℕ ↦ (n : ℝ) * (M : ℝ))).integral_eq,
    integral_mul_const, integral_geometricMeasure_cast _ hp_ne, div_mul_eq_mul_div]
  simp [hp_val]

/-- Eq. (2): Second moment of waiting time `E[W_{i+1}^2] = (p^2 - 3p + 2) M^2 / p^2`. -/
theorem expected_waitingTime_sq (N M V : ℕ) (hM : 1 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (u : Fin N) (i : ℕ) :
    ∫ ω, ((waitingTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1) =
      ((packetAvailProb M ρ) ^ 2 - 3 * packetAvailProb M ρ + 2) * (M : ℝ) ^ 2 /
        (packetAvailProb M ρ) ^ 2 := by
  have hA := prob_pktEvent_pos N M V hM hV hρ0 hρ1 hγ0 hγ1 u
  have hp_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hp_val : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1).real (pktEvent u) =
      packetAvailProb M ρ := prob_hasPacket N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u
  rw [(identDistrib_waitingTime N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 u i
    (fun n ↦ (n : ℝ) ^ 2)).integral_eq]
  have hcast : (fun ω : NetworkOmega N M V ↦ (waitTime0 u ω : ℝ) ^ 2) =
      fun ω ↦ (firstHitFrom (pktEvent u) ω 0 : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
    ext ω; simp [waitTime0_def, waitFrames0_def, mul_pow]
  rw [hcast, (identDistrib_firstHit_comp N M V hV ρ hρ0.le hρ1 γ hγ0 hγ1 hA
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * (M : ℝ) ^ 2)).integral_eq,
    integral_mul_const, integral_geometricMeasure_sq _ hp_ne, div_mul_eq_mul_div]
  simp [hp_val]

/-- The inter-frame time `interFrameTime u · i` belongs to `L²` under `networkMeasure`. -/
theorem memLp_two_interFrameTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    MemLp (fun ω ↦ (interFrameTime u ω i : ℝ)) 2
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hA := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  have hq_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hid0 := identDistrib_firstHit_comp N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 hA
    (fun n : ℕ ↦ ((n : ℝ) + 1) * (M : ℝ))
  have hcast : (fun ω : NetworkOmega N M V ↦ (interFrameTime0 u ω : ℝ)) =
      fun ω ↦ ((firstHitFrom (succEvent u) ω 0 : ℝ) + 1) * (M : ℝ) := by
    ext ω; simp [interFrameTime0_def]
  exact (identDistrib_interFrameTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ))).memLp_iff.mpr (by
      rw [hcast]; exact hid0.memLp_iff.mpr
        (((memLp_two_geometricMeasure_cast _ hq_ne).add (memLp_const 1)).mul_const _))

/-- The inter-frame time `interFrameTime u · i` is integrable under `networkMeasure`. -/
theorem integrable_interFrameTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    Integrable (fun ω ↦ (interFrameTime u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) :=
  (memLp_two_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i).integrable one_le_two

/-- The active time `activeTime u · i` belongs to `L²` under `networkMeasure`. -/
theorem memLp_two_activeTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    MemLp (fun ω ↦ (activeTime u ω i : ℝ)) 2
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hmeas : Measurable (fun ω : NetworkOmega N M V ↦ (activeTime u ω i : ℝ)) :=
    (measurable_from_top.comp (measurable_activeTime0 u)).comp
      (measurable_shiftAfter (measurable_hitTime (succEvent u) i))
  refine (memLp_two_interFrameTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Nat.sub_le (interFrameTime0 u (shiftAfter (succFrame u · i) ω)) _

/-- The active time `activeTime u · i` is integrable under `networkMeasure`. -/
theorem integrable_activeTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    Integrable (fun ω ↦ (activeTime u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) :=
  (memLp_two_activeTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i).integrable one_le_two

private lemma indepFun_waitTime0_activeTime0 (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) :
    IndepFun (fun ω ↦ (waitTime0 u ω : ℝ)) (fun ω ↦ (activeTime0 u ω : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hpkt := prob_pktEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0.le hγ1 u
  have hsucc := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  have hind0 := ProbabilityTheory.indepFun_firstHit_and_state_shift
    (μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) hpkt
  let ψ : FrameOutcome N M V × NetworkOmega N M V → ℝ := fun p ↦
    if succeeds p.1 u = true then (M : ℝ)
    else (M : ℝ) + (waitTime0 u p.2 : ℝ) + (activeTime0 u p.2 : ℝ)
  have hψ_meas : Measurable ψ := Measurable.ite
    (measurable_fst (MeasurableSet.of_discrete (s := succEvent u))) measurable_const
    ((measurable_const.add ((measurable_from_top.comp (measurable_waitTime0 u)).comp
      measurable_snd)).add ((measurable_from_top.comp (measurable_activeTime0 u)).comp
      measurable_snd))
  have hind1 : IndepFun (fun ω ↦ (waitTime0 u ω : ℝ))
      (fun ω ↦ ψ (ω (waitFrames0 u ω), shiftAfter (waitFrames0 u) ω))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) :=
    hind0.comp (measurable_from_top (f := fun n : ℕ ↦ ((n * M : ℕ) : ℝ))) hψ_meas
  refine indepFun_congr_right hind1 ?_
  filter_upwards [ae_infinitelyOften (μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
    hsucc] with ω hω
  rw [activeTime0_recursion u hω]; dsimp only [ψ]; split_ifs <;> push_cast <;> rfl

/-- Waiting time `W_{i+1}` and active time `K_{i+1}` are independent random variables. -/
theorem indepFun_waitingTime_activeTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    IndepFun (fun ω ↦ (waitingTime u ω i : ℝ)) (fun ω ↦ (activeTime u ω i : ℝ))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  have hind0 := indepFun_waitTime0_activeTime0 N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u
  have hstop : IsAEStoppingTime (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      (succFrame u · i) := isAEStoppingTime_hitTime (succEvent u) i
  have hshift_meas := measurable_shiftAfter hstop.measurable
  have hmap : (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).map
      (shiftAfter (succFrame u · i)) = networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 := by
    rw [networkMeasure_def]; exact map_shiftAfter_eq hstop
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind0 ⊢
  intro s t hs ht
  have hms : MeasurableSet ((fun ω : NetworkOmega N M V ↦ (waitTime0 u ω : ℝ)) ⁻¹' s) :=
    (measurable_from_top.comp (measurable_waitTime0 u)) hs
  have hmt : MeasurableSet ((fun ω : NetworkOmega N M V ↦ (activeTime0 u ω : ℝ)) ⁻¹' t) :=
    (measurable_from_top.comp (measurable_activeTime0 u)) ht
  change (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      (shiftAfter (succFrame u · i) ⁻¹'
        (((fun ω ↦ (waitTime0 u ω : ℝ)) ⁻¹' s) ∩ ((fun ω ↦ (activeTime0 u ω : ℝ)) ⁻¹' t))) = _
  rw [← Measure.map_apply hshift_meas (hms.inter hmt), hmap, hind0 s t hs ht]
  congr 1
  · conv_lhs => rw [← hmap, Measure.map_apply hshift_meas hms]
    rfl
  · conv_lhs => rw [← hmap, Measure.map_apply hshift_meas hmt]
    rfl

/-- Eq. (11): `E[Y_{i+1}] = E[W_{i+1}] + E[K_{i+1}]`. -/
theorem expected_interFrameTime_eq_add (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (interFrameTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (∫ ω, (waitingTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
        (∫ ω, (activeTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) := by
  have hsucc := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  have hae : (fun ω ↦ (interFrameTime u ω i : ℝ)) =ᵐ[
      networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1]
      (fun ω ↦ (waitingTime u ω i : ℝ) + (activeTime u ω i : ℝ)) := by
    filter_upwards [ae_infinitelyOften (μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      hsucc] with ω hω
    exact_mod_cast (waitingTime_add_activeTime u hω i).symm
  rw [integral_congr_ae hae, integral_add
    (integrable_waitingTime N M V (by omega) hV ρ hρ0 hρ1 γ hγ0.le hγ1 u i)
    (integrable_activeTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)]

/-- Eq. (12): `E[Y_{i+1}^2] = E[W_{i+1}^2] + E[K_{i+1}^2] + 2 E[W_{i+1}] E[K_{i+1}]`. -/
theorem expected_interFrameTime_sq_eq_expand (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, ((interFrameTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (∫ ω, ((waitingTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
      (∫ ω, ((activeTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
      2 * (∫ ω, (waitingTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) *
        (∫ ω, (activeTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hsucc := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  have hW2 := memLp_two_waitingTime N M V (by omega) hV ρ hρ0 hρ1 γ hγ0.le hγ1 u i
  have hK2 := memLp_two_activeTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hWsq : Integrable (fun ω ↦ (waitingTime u ω i : ℝ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hW2.aestronglyMeasurable).mp hW2
  have hKsq : Integrable (fun ω ↦ (activeTime u ω i : ℝ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hK2.aestronglyMeasurable).mp hK2
  have hsum : Integrable (fun ω ↦ (waitingTime u ω i : ℝ) ^ 2 + (activeTime u ω i : ℝ) ^ 2) P :=
    hWsq.add hKsq
  have hWK : Integrable (fun ω ↦ (waitingTime u ω i : ℝ) * (activeTime u ω i : ℝ)) P :=
    hW2.integrable_mul hK2
  have hind := indepFun_waitingTime_activeTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  have hae : (fun ω ↦ (interFrameTime u ω i : ℝ) ^ 2) =ᵐ[P]
      (fun ω ↦ ((waitingTime u ω i : ℝ) ^ 2 + (activeTime u ω i : ℝ) ^ 2) +
        2 * ((waitingTime u ω i : ℝ) * (activeTime u ω i : ℝ))) := by
    filter_upwards [ae_infinitelyOften (μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)
      hsucc] with ω hω
    have hadd : (interFrameTime u ω i : ℝ) = (waitingTime u ω i : ℝ) + (activeTime u ω i : ℝ) := by
      exact_mod_cast (waitingTime_add_activeTime u hω i).symm
    rw [hadd]; ring
  have hmul : ∫ ω, (waitingTime u ω i : ℝ) * (activeTime u ω i : ℝ) ∂P =
      (∫ ω, (waitingTime u ω i : ℝ) ∂P) * (∫ ω, (activeTime u ω i : ℝ) ∂P) :=
    hind.integral_mul_eq_mul_integral hW2.aestronglyMeasurable hK2.aestronglyMeasurable
  rw [integral_congr_ae hae, integral_add hsum (hWK.const_mul 2), integral_add hWsq hKsq,
    integral_const_mul, hmul, mul_assoc]

private lemma expected_activeTime0_recursion_gen (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (f : ℝ → ℝ) (hf : Measurable f)
    (hf_int : Integrable (fun ω ↦ f ((M : ℝ) + (waitTime0 u ω : ℝ) + (activeTime0 u ω : ℝ)))
      (networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) :
    ∫ ω, f (activeTime0 u ω : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      γ * successProbFormula N M V ρ γ * f (M : ℝ) +
        (1 - γ * successProbFormula N M V ρ γ) *
          ∫ ω, f ((M : ℝ) + (waitTime0 u ω : ℝ) + (activeTime0 u ω : ℝ))
            ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) := by
  let μ := frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hpkt := prob_pktEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0.le hγ1 u
  have hsucc := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  let I : NetworkOmega N M V → ℝ :=
    fun ω ↦ if succeeds (ω (waitFrames0 u ω)) u = true then 1 else 0
  let R : NetworkOmega N M V → ℝ :=
    fun ω ↦ f ((M : ℝ) + (waitTime0 u ω : ℝ) + (activeTime0 u ω : ℝ))
  let σ : NetworkOmega N M V → NetworkOmega N M V := shiftAfter (waitFrames0 u)
  have hstop : IsAEStoppingTime P (waitFrames0 u) := isAEStoppingTime_firstHitFrom_zero (pktEvent u)
  have hσ_meas : Measurable σ := measurable_shiftAfter hstop.measurable
  have hσ_map : P.map σ = P := map_shiftAfter_eq hstop
  have hstate_meas : Measurable (fun ω : NetworkOmega N M V ↦ ω (waitFrames0 u ω)) :=
    ProbabilityTheory.measurable_eval_at (fun n ↦ measurable_pi_apply n) (measurable_waitFrames0 u)
  have hI_meas : Measurable I := Measurable.ite
    (hstate_meas (MeasurableSet.of_discrete (s := succEvent u))) measurable_const measurable_const
  have hR_meas : Measurable R := hf.comp
    ((measurable_const.add (measurable_from_top.comp (measurable_waitTime0 u))).add
      (measurable_from_top.comp (measurable_activeTime0 u)))
  have hRσ_id : IdentDistrib (R ∘ σ) R P P :=
    ⟨(hR_meas.comp hσ_meas).aemeasurable, hR_meas.aemeasurable, by
      rw [← Measure.map_map hR_meas hσ_meas, hσ_map]⟩
  have hRσ_int : Integrable (fun ω ↦ R (σ ω)) P := hRσ_id.integrable_iff.mpr hf_int
  have hI_int : Integrable I P := Integrable.of_bound hI_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only [I]; split_ifs <;> norm_num)
  have h1mI_int : Integrable (fun ω ↦ 1 - I ω) P := (integrable_const (1 : ℝ)).sub hI_int
  have hprod_int : Integrable (fun ω ↦ (1 - I ω) * R (σ ω)) P := by
    refine hRσ_int.mono
      ((measurable_const.sub hI_meas).mul (hR_meas.comp hσ_meas)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    have hle1 : ‖1 - I ω‖ ≤ 1 := by dsimp only [I]; split_ifs <;> norm_num
    nlinarith [norm_nonneg (R (σ ω))]
  have hI_val : ∫ ω, I ω ∂P = γ * successProbFormula N M V ρ γ := by
    have hblock := hasLaw_renewalBlock (μ := μ) hpkt 0
    have hlaw_state : P.map (fun ω ↦ ω (waitFrames0 u ω)) = μ[| pktEvent u] := by
      have hcomp : (fun ω : NetworkOmega N M V ↦ ω (waitFrames0 u ω)) =
          Prod.snd ∘ (fun ω ↦ renewalBlock (pktEvent u) ω 0) := by
        funext ω; simp [waitFrames0_def, renewalBlock_def, hitTime_zero]
      rw [hcomp, ← Measure.map_map measurable_snd (measurable_renewalBlock _ 0),
        show P = Measure.infinitePi (fun _ : ℕ ↦ μ) from rfl, hblock.map_eq,
        cycleMeasure_def, Measure.map_snd_prod]; simp
    have hind_eq : I = ((fun ω ↦ ω (waitFrames0 u ω)) ⁻¹' succEvent u).indicator 1 := by
      ext ω; simp [I, Set.indicator]
    rw [hind_eq, integral_indicator_one (hstate_meas MeasurableSet.of_discrete), measureReal_def,
      ← Measure.map_apply hstate_meas MeasurableSet.of_discrete, hlaw_state]
    change (μ[| pktEvent u]).real (succEvent u) = _
    rw [cond_measureReal_apply, Set.inter_eq_right.mpr (succEvent_subset_pktEvent u)]
    change μ.real {ω | succeeds ω u = true} / μ.real {ω | hasPacket ω u = true} = _
    rw [prob_succeeds, prob_hasPacket]
    have hp_ne : packetAvailProb M ρ ≠ 0 := (packetAvailProb_pos (by omega) hρ0 hρ1).ne'
    field_simp
  have h1mI_val : ∫ ω, (1 - I ω) ∂P = 1 - γ * successProbFormula N M V ρ γ := by
    rw [integral_sub (integrable_const _) hI_int, integral_const, probReal_univ, one_smul, hI_val]
  have hφ : Measurable (fun p : ℕ × FrameOutcome N M V ↦
      (1 : ℝ) - if succeeds p.2 u = true then 1 else 0) :=
    measurable_const.sub (Measurable.ite
      (measurable_snd (MeasurableSet.of_discrete (s := succEvent u)))
      measurable_const measurable_const)
  have hind : IndepFun (fun ω ↦ 1 - I ω) (fun ω ↦ R (σ ω)) P :=
    (indepFun_stopping_shiftAfter hstop).comp hφ hR_meas
  have hmul : ∫ ω, (1 - I ω) * R (σ ω) ∂P = (∫ ω, (1 - I ω) ∂P) * (∫ ω, R (σ ω) ∂P) :=
    ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
      h1mI_int.aestronglyMeasurable hRσ_int.aestronglyMeasurable
  have hae : (fun ω ↦ f (activeTime0 u ω : ℝ)) =ᵐ[P]
      (fun ω ↦ I ω * f (M : ℝ) + (1 - I ω) * R (σ ω)) := by
    filter_upwards [ae_infinitelyOften (μ := μ) hsucc] with ω hω
    rw [activeTime0_recursion u hω]; dsimp only [I, R, σ]; split_ifs <;> push_cast <;> ring
  rw [integral_congr_ae hae, integral_add (hI_int.mul_const _) hprod_int, integral_mul_const,
    hI_val, hmul, h1mI_val]
  exact congrArg (fun t ↦ γ * successProbFormula N M V ρ γ * f (M : ℝ) +
    (1 - γ * successProbFormula N M V ρ γ) * t) hRσ_id.integral_eq

/-- Eq. (13): First-moment renewal recursion for the active time `K_{i+1}`. -/
theorem expected_activeTime_recursion (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (activeTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      γ * successProbFormula N M V ρ γ * (M : ℝ) +
        (1 - γ * successProbFormula N M V ρ γ) *
          ((M : ℝ) +
            (∫ ω, (waitingTime u ω i : ℝ)
              ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
            (∫ ω, (activeTime u ω i : ℝ)
              ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1))) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hW_id := identDistrib_waitingTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ))
  have hK_id := identDistrib_activeTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ))
  have hW0_int : Integrable (fun ω ↦ (waitTime0 u ω : ℝ)) P :=
    hW_id.integrable_iff.mp (integrable_waitingTime N M V (by omega) hV ρ hρ0 hρ1 γ hγ0.le hγ1 u i)
  have hK0_int : Integrable (fun ω ↦ (activeTime0 u ω : ℝ)) P :=
    hK_id.integrable_iff.mp (integrable_activeTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
  have hMW : Integrable (fun ω ↦ (M : ℝ) + (waitTime0 u ω : ℝ)) P :=
    (integrable_const (M : ℝ)).add hW0_int
  have hrec := expected_activeTime0_recursion_gen N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u id
    measurable_id (hMW.add hK0_int)
  simp only [id_eq] at hrec
  rw [hW_id.integral_eq, hK_id.integral_eq]
  conv_lhs => change ∫ ω, (activeTime0 u ω : ℝ) ∂P; rw [hrec]
  congr 2
  change ∫ ω, ((M : ℝ) + (waitTime0 u ω : ℝ)) + (activeTime0 u ω : ℝ) ∂P = _
  rw [integral_add hMW hK0_int, integral_add (integrable_const _) hW0_int, integral_const,
    probReal_univ, one_smul]

/-- Eq. (14): Closed-form expected active time
`E[K_{i+1}] = (M + (1 - γ p_s) E[W_{i+1}]) / (γ p_s)`. -/
theorem expected_activeTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (activeTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      ((M : ℝ) + (1 - γ * successProbFormula N M V ρ γ) *
          (∫ ω, (waitingTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1))) /
        (γ * successProbFormula N M V ρ γ) := by
  have hrec := expected_activeTime_recursion N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  rw [eq_div_iff (mul_pos hγ0 hps).ne']; linarith

/-- Simplified closed-form expected inter-frame time
`E[Y_{i+1}] = M / (γ p_s (1 - (1 - ρ)^M))`. -/
theorem expected_interFrameTime_simplified (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (interFrameTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (M : ℝ) / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) := by
  have hA := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  have hq_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hq_val : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u) =
      (1 - (1 - ρ) ^ M) * γ * successProbFormula N M V ρ γ := by
    change (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real {ω | succeeds ω u = true} = _
    rw [prob_succeeds, packetAvailProb_def]
  rw [(identDistrib_interFrameTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ))).integral_eq]
  have hcast : (fun ω : NetworkOmega N M V ↦ (interFrameTime0 u ω : ℝ)) =
      fun ω ↦ ((firstHitFrom (succEvent u) ω 0 + 1 : ℕ) : ℝ) * (M : ℝ) := by
    ext ω; simp [interFrameTime0_def]
  rw [hcast, (identDistrib_firstHit_comp N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 hA
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (M : ℝ))).integral_eq,
    integral_mul_const, integral_geometricMeasure_succ _ hq_ne, div_mul_eq_mul_div, one_mul]
  change (M : ℝ) / (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u) = _
  rw [hq_val]; congr 1; ring

/-- Eq. (15): Expected inter-frame time
`E[Y_{i+1}] = M / (γ p_s) + M (1 - ρ)^M / (γ p_s (1 - (1 - ρ)^M))`. -/
theorem expected_interFrameTime (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, (interFrameTime u ω i : ℝ) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (M : ℝ) / (γ * successProbFormula N M V ρ γ) +
        (M : ℝ) * (1 - ρ) ^ M / (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) := by
  rw [expected_interFrameTime_simplified N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i]
  have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := by
    rw [← packetAvailProb_def]; exact (packetAvailProb_pos (by omega) hρ0 hρ1).ne'
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hps_ne : successProbFormula N M V ρ γ ≠ 0 := hps.ne'
  field_simp; ring

/-- Eq. (16): Second-moment renewal recursion for the active time `K_{i+1}`. -/
theorem expected_activeTime_sq_recursion (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, ((activeTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      γ * successProbFormula N M V ρ γ * (M : ℝ) ^ 2 +
        (1 - γ * successProbFormula N M V ρ γ) *
          ((M : ℝ) ^ 2 +
            (∫ ω, ((activeTime u ω i : ℝ) ^ 2)
              ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
            (∫ ω, ((waitingTime u ω i : ℝ) ^ 2)
              ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1))) +
        (1 - γ * successProbFormula N M V ρ γ) *
          (2 * (∫ ω, (activeTime u ω i : ℝ)
                ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) *
              (∫ ω, (waitingTime u ω i : ℝ)
                ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
            2 * (M : ℝ) *
              ((∫ ω, (activeTime u ω i : ℝ)
                  ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
                (∫ ω, (waitingTime u ω i : ℝ)
                  ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)))) := by
  let P := networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1
  have hW_id := identDistrib_waitingTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i (fun n ↦ (n : ℝ))
  have hK_id := identDistrib_activeTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i (fun n ↦ (n : ℝ))
  have hW2_id := identDistrib_waitingTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ) ^ 2)
  have hK2_id := identDistrib_activeTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ) ^ 2)
  have hW0_L2 : MemLp (fun ω ↦ (waitTime0 u ω : ℝ)) 2 P :=
    hW_id.memLp_iff.mp (memLp_two_waitingTime N M V (by omega) hV ρ hρ0 hρ1 γ hγ0.le hγ1 u i)
  have hK0_L2 : MemLp (fun ω ↦ (activeTime0 u ω : ℝ)) 2 P :=
    hK_id.memLp_iff.mp (memLp_two_activeTime N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i)
  have hW0_int : Integrable (fun ω ↦ (waitTime0 u ω : ℝ)) P := hW0_L2.integrable one_le_two
  have hK0_int : Integrable (fun ω ↦ (activeTime0 u ω : ℝ)) P := hK0_L2.integrable one_le_two
  have hW0_sq : Integrable (fun ω ↦ (waitTime0 u ω : ℝ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hW0_L2.aestronglyMeasurable).mp hW0_L2
  have hK0_sq : Integrable (fun ω ↦ (activeTime0 u ω : ℝ) ^ 2) P :=
    (memLp_two_iff_integrable_sq hK0_L2.aestronglyMeasurable).mp hK0_L2
  have hK0W0 : Integrable (fun ω ↦ (activeTime0 u ω : ℝ) * (waitTime0 u ω : ℝ)) P :=
    hK0_L2.integrable_mul hW0_L2
  have h1 : Integrable (fun ω ↦ (M : ℝ) ^ 2 + (activeTime0 u ω : ℝ) ^ 2) P :=
    (integrable_const _).add hK0_sq
  have h2 : Integrable (fun ω ↦ ((M : ℝ) ^ 2 + (activeTime0 u ω : ℝ) ^ 2) +
      (waitTime0 u ω : ℝ) ^ 2) P := h1.add hW0_sq
  have h3 : Integrable (fun ω ↦ (((M : ℝ) ^ 2 + (activeTime0 u ω : ℝ) ^ 2) +
      (waitTime0 u ω : ℝ) ^ 2) + 2 * ((activeTime0 u ω : ℝ) * (waitTime0 u ω : ℝ))) P :=
    h2.add (hK0W0.const_mul 2)
  have h4 : Integrable (fun ω ↦ 2 * (M : ℝ) * ((activeTime0 u ω : ℝ) + (waitTime0 u ω : ℝ))) P :=
    (hK0_int.add hW0_int).const_mul (2 * (M : ℝ))
  have hexp : (fun ω : NetworkOmega N M V ↦
        ((M : ℝ) + (waitTime0 u ω : ℝ) + (activeTime0 u ω : ℝ)) ^ 2) =
      fun ω ↦ ((((M : ℝ) ^ 2 + (activeTime0 u ω : ℝ) ^ 2) + (waitTime0 u ω : ℝ) ^ 2) +
        2 * ((activeTime0 u ω : ℝ) * (waitTime0 u ω : ℝ))) +
        2 * (M : ℝ) * ((activeTime0 u ω : ℝ) + (waitTime0 u ω : ℝ)) := by ext ω; ring
  have hrec := expected_activeTime0_recursion_gen N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u
    (· ^ 2) (measurable_id.pow_const 2) (by rw [hexp]; exact h3.add h4)
  have hKW_mul : ∫ ω, (activeTime0 u ω : ℝ) * (waitTime0 u ω : ℝ) ∂P =
      (∫ ω, (activeTime0 u ω : ℝ) ∂P) * (∫ ω, (waitTime0 u ω : ℝ) ∂P) :=
    (indepFun_waitTime0_activeTime0 N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u).symm
      |>.integral_mul_eq_mul_integral hK0_L2.aestronglyMeasurable hW0_L2.aestronglyMeasurable
  rw [hW_id.integral_eq, hK_id.integral_eq, hW2_id.integral_eq, hK2_id.integral_eq]
  conv_lhs => change ∫ ω, (activeTime0 u ω : ℝ) ^ 2 ∂P; rw [hrec]
  rw [hexp, integral_add h3 h4, integral_add h2 (hK0W0.const_mul 2), integral_add h1 hW0_sq,
    integral_add (integrable_const _) hK0_sq, integral_const, probReal_univ, one_smul,
    integral_const_mul, hKW_mul, integral_const_mul, integral_add hK0_int hW0_int]
  ring

/-- Eq. (16): Closed-form second moment of the active time `K_{i+1}`, solved from the renewal
recursion `expected_activeTime_sq_recursion`. -/
theorem expected_activeTime_sq (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, ((activeTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      ((M : ℝ) ^ 2 + (1 - γ * successProbFormula N M V ρ γ) *
        ((∫ ω, ((waitingTime u ω i : ℝ) ^ 2)
            ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
          2 * (∫ ω, (activeTime u ω i : ℝ)
              ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) *
            (∫ ω, (waitingTime u ω i : ℝ)
              ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
          2 * (M : ℝ) *
            ((∫ ω, (activeTime u ω i : ℝ)
                ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1)) +
              (∫ ω, (waitingTime u ω i : ℝ)
                ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1))))) /
        (γ * successProbFormula N M V ρ γ) := by
  have hrec := expected_activeTime_sq_recursion N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i
  rw [eq_div_iff (mul_pos hγ0 hps).ne']; linarith

/-- Simplified closed-form second moment of the inter-frame time:
`E[Y_{i+1}^2] = M^2 (2 - γ p_s (1 - (1 - ρ)^M)) / (γ p_s (1 - (1 - ρ)^M))^2`. -/
theorem expected_interFrameTime_sq_simplified (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, ((interFrameTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (M : ℝ) ^ 2 * (2 - γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) /
        (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) ^ 2 := by
  have hA := prob_succEvent_pos N M V (by omega) hV hρ0 hρ1 hγ0 hγ1 hps u
  have hq_ne := unitInterval_ne_zero_of_pos measureReal_nonneg measureReal_le_one hA
  have hq_val : (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u) =
      (1 - (1 - ρ) ^ M) * γ * successProbFormula N M V ρ γ := by
    change (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real {ω | succeeds ω u = true} = _
    rw [prob_succeeds, packetAvailProb_def]
  rw [(identDistrib_interFrameTime N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 u i
    (fun n ↦ (n : ℝ) ^ 2)).integral_eq]
  have hcast : (fun ω : NetworkOmega N M V ↦ (interFrameTime0 u ω : ℝ) ^ 2) =
      fun ω ↦ ((firstHitFrom (succEvent u) ω 0 + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
    ext ω; simp [interFrameTime0_def, mul_pow]
  rw [hcast, (identDistrib_firstHit_comp N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1 hA
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) ^ 2)).integral_eq,
    integral_mul_const, integral_geometricMeasure_succ_sq _ hq_ne, div_mul_eq_mul_div]
  change (2 - (frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u)) * (M : ℝ) ^ 2 /
      ((frameMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1).real (succEvent u)) ^ 2 = _
  rw [hq_val]; congr 1 <;> ring

/-- Eq. (17): Second moment of the inter-frame time `E[Y_{i+1}^2]`. -/
theorem expected_interFrameTime_sq (N M V : ℕ) (hM : 2 ≤ M) (hV : 1 ≤ V)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hps : 0 < successProbFormula N M V ρ γ) (u : Fin N) (i : ℕ) :
    ∫ ω, ((interFrameTime u ω i : ℝ) ^ 2) ∂(networkMeasure N M V hV ρ hρ0.le hρ1 γ hγ0.le hγ1) =
      (M : ℝ) ^ 2 / (γ * successProbFormula N M V ρ γ) +
        2 * (M : ℝ) ^ 2 * (1 / (γ * successProbFormula N M V ρ γ) - (1 - (1 - ρ) ^ M)) /
          (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M) ^ 2) +
        (M : ℝ) ^ 2 * (1 - ρ) ^ M /
          (γ * successProbFormula N M V ρ γ * (1 - (1 - ρ) ^ M)) := by
  rw [expected_interFrameTime_sq_simplified N M V hM hV ρ hρ0 hρ1 γ hγ0 hγ1 hps u i]
  have hp_ne : 1 - (1 - ρ) ^ M ≠ 0 := by
    rw [← packetAvailProb_def]; exact (packetAvailProb_pos (by omega) hρ0 hρ1).ne'
  have hγ_ne : γ ≠ 0 := hγ0.ne'
  have hps_ne : successProbFormula N M V ρ γ ≠ 0 := hps.ne'
  field_simp; ring

end Moments

end Papers.arxiv_2206_00874
