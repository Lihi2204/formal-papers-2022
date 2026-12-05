module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Discrete Age
   of Information of Infinite Size Status Updating System", arXiv:2204.11532 (v1),
   https://arxiv.org/abs/2204.11532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain

/-!
# Definitions for the Infinite-Size $Ber/Geo/1/\infty$ Age Process

Core sample-path and Markov-chain carriers for the discrete-time status updating system with
infinite buffer capacity, Bernoulli arrivals of rate $p$, geometric service completions of
intensity $\gamma$, and First-Come First-Served (FCFS) discipline:

- Sample-path Age of Information (AoI) one-slot update recursion, multi-slot trajectory, finite
  horizon maximum, level-set slot counts, and empirical slot frequencies.
- Two-dimensional state space `AoIState` representing pairs $(n, m)$ with $n > m \ge 0$, where $n$
  is the destination's real-time AoI and $m$ is the age of the packet currently in service ($m = 0$
  when both server and buffer are empty), together with canonical equivalences to
  `{ x : ℕ × ℕ // x.2 < x.1 }` and `Σ _ : ℕ, ℕ`.
- One-step transition probabilities `aoiInfTransition`, row normalization, probability mass
  functions `aoiInfPMF`, Markov transition kernel `aoiInfKernel`, Ionescu–Tulcea path measure
  `aoiInfPathLaw`, and the four-family stationary balance predicate `SatisfiesAoIStationaryEqns`.

## Main declarations

- `Papers.arxiv_2204_11532.aoiNextSlot`, `Papers.arxiv_2204_11532.aoiTrajectory`,
  `Papers.arxiv_2204_11532.aoiMaxOverHorizon`, `Papers.arxiv_2204_11532.aoiSlotCount`,
  `Papers.arxiv_2204_11532.aoiEmpiricalFreq`: sample-path AoI evolution and empirical frequency
  definitions.
- `Papers.arxiv_2204_11532.AoIState`, `Papers.arxiv_2204_11532.aoiStateEquiv`,
  `Papers.arxiv_2204_11532.aoiStateSigmaEquiv`, `Papers.arxiv_2204_11532.AoIState.mkEmpty`,
  `Papers.arxiv_2204_11532.AoIState.mkBusy`: two-dimensional age state vector $(n, m)$ with
  $n > m \ge 0$.
- `Papers.arxiv_2204_11532.aoiInfTransition`, `Papers.arxiv_2204_11532.hasSum_aoiInfTransition`,
  `Papers.arxiv_2204_11532.aoiInfPMF`, `Papers.arxiv_2204_11532.aoiInfKernel`,
  `Papers.arxiv_2204_11532.aoiInfPathLaw`: one-step transition probabilities, row PMF, Markov
  kernel, and path law of $AoI^{(\infty)}$.
- `Papers.arxiv_2204_11532.SatisfiesAoIStationaryEqns`: four-family stationary balance equations
  for $\pi_{(n,m)}$.

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- `\label{sec2}` (`\label{E1}`–`\label{E4}`): `Papers.arxiv_2204_11532.aoiNextSlot`,
  `Papers.arxiv_2204_11532.aoiTrajectory`, `Papers.arxiv_2204_11532.aoiMaxOverHorizon`,
  `Papers.arxiv_2204_11532.aoiSlotCount`, `Papers.arxiv_2204_11532.aoiEmpiricalFreq`.
- `\label{sec3}`:
  `Papers.arxiv_2204_11532.AoIState`, `Papers.arxiv_2204_11532.aoiInfTransition`,
  `Papers.arxiv_2204_11532.hasSum_aoiInfTransition`, `Papers.arxiv_2204_11532.aoiInfPMF`,
  `Papers.arxiv_2204_11532.aoiInfKernel`, `Papers.arxiv_2204_11532.aoiInfPathLaw`,
  `Papers.arxiv_2204_11532.SatisfiesAoIStationaryEqns`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section SamplePathDefs

/-- One-slot Age of Information update rule: if no packet arrives (`arrived = false`) then AoI
increases by `1`; if a packet arrives with interarrival time `interarrival`, then AoI resets to
`a + 1 - interarrival`. -/
def aoiNextSlot (a interarrival : ℕ) (arrived : Bool) : ℕ :=
  if arrived then a + 1 - interarrival else a + 1

/-- Definitional equation for `aoiNextSlot`. -/
lemma aoiNextSlot_def (a interarrival : ℕ) (arrived : Bool) :
    aoiNextSlot a interarrival arrived = if arrived then a + 1 - interarrival else a + 1 := rfl

/-- When no packet arrives in a time slot, AoI increases by `1`. -/
@[simp, grind =]
lemma aoiNextSlot_false (a interarrival : ℕ) :
    aoiNextSlot a interarrival false = a + 1 := rfl

/-- When a packet arrives with interarrival time `interarrival`, AoI updates to
`a + 1 - interarrival`. -/
@[simp, grind =]
lemma aoiNextSlot_true (a interarrival : ℕ) :
    aoiNextSlot a interarrival true = a + 1 - interarrival := rfl

/-- Multi-slot sample-path AoI trajectory starting from `a₀` driven by per-slot delivery events
`arrivals : ℕ → Option ℕ` (`none` when no packet is delivered in slot `k + 1`, `some Y` when a
packet is delivered with interarrival time `Y`). -/
def aoiTrajectory (a₀ : ℕ) (arrivals : ℕ → Option ℕ) : ℕ → ℕ
  | 0 => a₀
  | k + 1 =>
    match arrivals k with
    | none => aoiNextSlot (aoiTrajectory a₀ arrivals k) 0 false
    | some Y => aoiNextSlot (aoiTrajectory a₀ arrivals k) Y true

/-- Initial value of `aoiTrajectory`. -/
@[simp, grind =]
lemma aoiTrajectory_zero (a₀ : ℕ) (arrivals : ℕ → Option ℕ) :
    aoiTrajectory a₀ arrivals 0 = a₀ := rfl

/-- One-step recursion of `aoiTrajectory` at `k + 1`. -/
@[simp]
lemma aoiTrajectory_succ (a₀ : ℕ) (arrivals : ℕ → Option ℕ) (k : ℕ) :
    aoiTrajectory a₀ arrivals (k + 1) =
      match arrivals k with
      | none => aoiNextSlot (aoiTrajectory a₀ arrivals k) 0 false
      | some Y => aoiNextSlot (aoiTrajectory a₀ arrivals k) Y true := rfl

/-- One-step recursion of `aoiTrajectory` when no packet arrives (`arrivals k = none`). -/
lemma aoiTrajectory_succ_none (a₀ : ℕ) (arrivals : ℕ → Option ℕ) (k : ℕ)
    (h : arrivals k = none) :
    aoiTrajectory a₀ arrivals (k + 1) = aoiTrajectory a₀ arrivals k + 1 := by
  simp [h]

/-- One-step recursion of `aoiTrajectory` when a packet arrives with interarrival time `Y`
(`arrivals k = some Y`). -/
lemma aoiTrajectory_succ_some (a₀ : ℕ) (arrivals : ℕ → Option ℕ) (k Y : ℕ)
    (h : arrivals k = some Y) :
    aoiTrajectory a₀ arrivals (k + 1) = aoiTrajectory a₀ arrivals k + 1 - Y := by
  simp [h]

/-- Maximum AoI observed over the discrete horizon `1 ≤ k ≤ T`. -/
def aoiMaxOverHorizon (a : ℕ → ℕ) (T : ℕ) : ℕ :=
  (Finset.Icc 1 T).sup a

/-- Definitional equation for `aoiMaxOverHorizon`. -/
lemma aoiMaxOverHorizon_def (a : ℕ → ℕ) (T : ℕ) :
    aoiMaxOverHorizon a T = (Finset.Icc 1 T).sup a := rfl

/-- Number of time slots `1 ≤ k ≤ T` in which the AoI trajectory takes value `i`. -/
def aoiSlotCount (a : ℕ → ℕ) (T i : ℕ) : ℕ :=
  ((Finset.Icc 1 T).filter (fun k ↦ a k = i)).card

/-- Definitional equation for `aoiSlotCount`. -/
lemma aoiSlotCount_def (a : ℕ → ℕ) (T i : ℕ) :
    aoiSlotCount a T i = ((Finset.Icc 1 T).filter (fun k ↦ a k = i)).card := rfl

/-- Empirical fraction of slots in `1 ≤ k ≤ T` where the AoI takes value `i`. -/
noncomputable def aoiEmpiricalFreq (a : ℕ → ℕ) (T i : ℕ) : ℝ :=
  (aoiSlotCount a T i : ℝ) / T

/-- Definitional equation for `aoiEmpiricalFreq`. -/
lemma aoiEmpiricalFreq_def (a : ℕ → ℕ) (T i : ℕ) :
    aoiEmpiricalFreq a T i = (aoiSlotCount a T i : ℝ) / T := rfl

end SamplePathDefs

section AoIStateSpace

/-- Two-dimensional state vector `(n, m)` of the infinite-size status updating system, where `n`
is the receiver's current Age of Information (`n ≥ 1`) and `m` is the age of the packet currently
in service (`0 ≤ m < n`, with `m = 0` denoting an empty server and buffer). -/
@[ext]
structure AoIState where
  /-- Current Age of Information `n ≥ 1` at the destination. -/
  aoi : ℕ
  /-- Current age `m` of the packet in the server (`0` when the system is empty). -/
  serviceAge : ℕ
  /-- Strict invariant `m < n` ensuring the packet in service is strictly fresher than the last
  delivered packet. -/
  serviceAge_lt_aoi : serviceAge < aoi
  deriving DecidableEq

/-- Canonical equivalence between `AoIState` and `{ x : ℕ × ℕ // x.2 < x.1 }`. -/
def aoiStateEquiv : AoIState ≃ { x : ℕ × ℕ // x.2 < x.1 } where
  toFun s := ⟨(s.aoi, s.serviceAge), s.serviceAge_lt_aoi⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv s := by cases s; rfl
  right_inv x := by rcases x with ⟨⟨a, b⟩, h⟩; rfl

/-- Forward evaluation of `aoiStateEquiv`. -/
@[simp, grind =]
lemma aoiStateEquiv_apply (s : AoIState) :
    aoiStateEquiv s = ⟨(s.aoi, s.serviceAge), s.serviceAge_lt_aoi⟩ := rfl

/-- Inverse evaluation of `aoiStateEquiv`. -/
@[simp, grind =]
lemma aoiStateEquiv_symm_apply (x : { x : ℕ × ℕ // x.2 < x.1 }) :
    aoiStateEquiv.symm x = ⟨x.1.1, x.1.2, x.2⟩ := rfl

/-- Canonical equivalence decomposing `AoIState` into column index `m : ℕ` and vertical offset
`k : ℕ` (`n = k + m + 1`). -/
def aoiStateSigmaEquiv : AoIState ≃ Σ _ : ℕ, ℕ where
  toFun x := ⟨x.serviceAge, x.aoi - x.serviceAge - 1⟩
  invFun p := ⟨p.2 + p.1 + 1, p.1, by omega⟩
  left_inv x := by
    rcases x with ⟨xa, _, hxm⟩
    exact AoIState.ext (by dsimp only; omega) rfl
  right_inv p := by
    rcases p with ⟨_, k⟩
    dsimp only
    congr 1
    omega

/-- Forward evaluation of `aoiStateSigmaEquiv`. -/
@[simp, grind =]
lemma aoiStateSigmaEquiv_apply (x : AoIState) :
    aoiStateSigmaEquiv x = ⟨x.serviceAge, x.aoi - x.serviceAge - 1⟩ := rfl

/-- Inverse evaluation of `aoiStateSigmaEquiv` on `⟨m, k⟩`. -/
@[simp, grind =]
lemma aoiStateSigmaEquiv_symm_mk (m k : ℕ) :
    aoiStateSigmaEquiv.symm ⟨m, k⟩ = ⟨k + m + 1, m, by omega⟩ := rfl

/-- `AoIState` is countable via `aoiStateEquiv`. -/
instance instCountableAoIState : Countable AoIState :=
  Countable.of_equiv _ aoiStateEquiv.symm

/-- Discrete measurable space structure on `AoIState`. -/
instance instMeasurableSpaceAoIState : MeasurableSpace AoIState := ⊤

/-- Every singleton in `AoIState` is measurable. -/
instance instMeasurableSingletonClassAoIState : MeasurableSingletonClass AoIState :=
  ⟨fun _ ↦ trivial⟩

namespace AoIState

/-- Every `AoIState` satisfies `1 ≤ x.aoi`. -/
lemma one_le_aoi (x : AoIState) : 1 ≤ x.aoi :=
  lt_of_le_of_lt (Nat.zero_le _) x.serviceAge_lt_aoi

/-- Empty-system state `(n, 0)` with current AoI `n ≥ 1`. -/
def mkEmpty (n : ℕ) (hn : 1 ≤ n) : AoIState :=
  ⟨n, 0, hn⟩

/-- Definitional equation for `AoIState.mkEmpty`. -/
lemma mkEmpty_def (n : ℕ) (hn : 1 ≤ n) : mkEmpty n hn = ⟨n, 0, hn⟩ := rfl

@[simp, grind =]
lemma mkEmpty_aoi (n : ℕ) (hn : 1 ≤ n) : (mkEmpty n hn).aoi = n := rfl

@[simp, grind =]
lemma mkEmpty_serviceAge (n : ℕ) (hn : 1 ≤ n) : (mkEmpty n hn).serviceAge = 0 := rfl

/-- Busy-server state `(n, m)` with AoI `n` and packet-in-service age `m` (`m < n`). -/
def mkBusy (n m : ℕ) (hmn : m < n) : AoIState :=
  ⟨n, m, hmn⟩

/-- Definitional equation for `AoIState.mkBusy`. -/
lemma mkBusy_def (n m : ℕ) (hmn : m < n) : mkBusy n m hmn = ⟨n, m, hmn⟩ := rfl

@[simp, grind =]
lemma mkBusy_aoi (n m : ℕ) (hmn : m < n) : (mkBusy n m hmn).aoi = n := rfl

@[simp, grind =]
lemma mkBusy_serviceAge (n m : ℕ) (hmn : m < n) : (mkBusy n m hmn).serviceAge = m := rfl

end AoIState

end AoIStateSpace

section TransitionKernel

/-- One-step transition probabilities `P((n, m) → (n', m'))` of the infinite-size $Ber/Geo/1/\infty$
age process with Bernoulli arrival rate `p` and geometric service rate `γ`. -/
noncomputable def aoiInfTransition (p γ : ℝ) (x y : AoIState) : ℝ :=
  if x.serviceAge = 0 then
    if y.aoi = x.aoi + 1 ∧ y.serviceAge = 0 then 1 - p
    else if y.aoi = x.aoi + 1 ∧ y.serviceAge = 1 then p * (1 - γ)
    else if y.aoi = 1 ∧ y.serviceAge = 0 then p * γ
    else 0
  else
    if y.aoi = x.aoi + 1 ∧ y.serviceAge = x.serviceAge + 1 then 1 - γ
    else if y.aoi = x.serviceAge + 1 ∧ 1 ≤ y.serviceAge ∧ y.serviceAge ≤ x.serviceAge then
      p * γ * (1 - p) ^ (x.serviceAge - y.serviceAge)
    else if y.aoi = x.serviceAge + 1 ∧ y.serviceAge = 0 then
      γ * (1 - p) ^ x.serviceAge
    else 0

/-- Definitional equation for `aoiInfTransition`. -/
lemma aoiInfTransition_def (p γ : ℝ) (x y : AoIState) :
    aoiInfTransition p γ x y =
      if x.serviceAge = 0 then
        if y.aoi = x.aoi + 1 ∧ y.serviceAge = 0 then 1 - p
        else if y.aoi = x.aoi + 1 ∧ y.serviceAge = 1 then p * (1 - γ)
        else if y.aoi = 1 ∧ y.serviceAge = 0 then p * γ
        else 0
      else
        if y.aoi = x.aoi + 1 ∧ y.serviceAge = x.serviceAge + 1 then 1 - γ
        else if y.aoi = x.serviceAge + 1 ∧ 1 ≤ y.serviceAge ∧ y.serviceAge ≤ x.serviceAge then
          p * γ * (1 - p) ^ (x.serviceAge - y.serviceAge)
        else if y.aoi = x.serviceAge + 1 ∧ y.serviceAge = 0 then
          γ * (1 - p) ^ x.serviceAge
        else 0 := rfl

/-- Coordinatewise evaluation of `aoiInfTransition` on explicit constructor states. -/
lemma aoiInfTransition_mk (p γ : ℝ) (xa xm : ℕ) (hxm : xm < xa) (ya ym : ℕ) (hym : ym < ya) :
    aoiInfTransition p γ ⟨xa, xm, hxm⟩ ⟨ya, ym, hym⟩ =
      if xm = 0 then
        if ya = xa + 1 ∧ ym = 0 then 1 - p
        else if ya = xa + 1 ∧ ym = 1 then p * (1 - γ)
        else if ya = 1 ∧ ym = 0 then p * γ
        else 0
      else
        if ya = xa + 1 ∧ ym = xm + 1 then 1 - γ
        else if ya = xm + 1 ∧ 1 ≤ ym ∧ ym ≤ xm then p * γ * (1 - p) ^ (xm - ym)
        else if ya = xm + 1 ∧ ym = 0 then γ * (1 - p) ^ xm
        else 0 := rfl

/-- Transition from an empty state `(n, 0)` when no packet arrives (`(n, 0) → (n + 1, 0)`). -/
@[simp, grind =]
lemma aoiInfTransition_empty_idle (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    aoiInfTransition p γ ⟨n, 0, hn⟩ ⟨n + 1, 0, by omega⟩ = 1 - p := by
  simp [aoiInfTransition_def]

/-- Transition from an empty state `(n, 0)` when a packet arrives and stays in service
(`(n, 0) → (n + 1, 1)`). -/
@[simp, grind =]
lemma aoiInfTransition_empty_arrive_stay (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    aoiInfTransition p γ ⟨n, 0, hn⟩ ⟨n + 1, 1, by omega⟩ = p * (1 - γ) := by
  simp [aoiInfTransition_def]

/-- Transition from an empty state `(n, 0)` when a packet arrives and finishes service in one slot
(`(n, 0) → (1, 0)`). -/
@[simp, grind =]
lemma aoiInfTransition_empty_arrive_serve (p γ : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    aoiInfTransition p γ ⟨n, 0, hn⟩ ⟨1, 0, by omega⟩ = p * γ := by
  rw [aoiInfTransition_def]
  simp only [↓reduceIte, show (1 : ℕ) ≠ n + 1 by omega, false_and, and_self]

/-- Transition from a busy state `(n, m)` (`1 ≤ m < n`) when service does not complete
(`(n, m) → (n + 1, m + 1)`). -/
@[simp, grind =]
lemma aoiInfTransition_busy_stay (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    aoiInfTransition p γ ⟨n, m, hmn⟩ ⟨n + 1, m + 1, by omega⟩ = 1 - γ := by
  rw [aoiInfTransition_def]
  simp only [show m ≠ 0 by omega, ↓reduceIte, and_self]

/-- Transition from a busy state `(n, m)` (`1 ≤ m < n`) when service completes and the next queued
packet has age `k` (`1 ≤ k ≤ m`), i.e., `(n, m) → (m + 1, k)`. -/
@[simp, grind =]
lemma aoiInfTransition_busy_serve_busy (p γ : ℝ) {n m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hmn : m < n) :
    aoiInfTransition p γ ⟨n, m, hmn⟩ ⟨m + 1, k, by omega⟩ = p * γ * (1 - p) ^ (m - k) := by
  rw [aoiInfTransition_def]
  simp only [show (m : ℕ) ≠ 0 by omega, ↓reduceIte,
    show ¬ (m + 1 = n + 1 ∧ k = m + 1) by omega, hk1, hkm, and_self]

/-- Transition from a busy state `(n, m)` (`1 ≤ m < n`) when service completes and the system
becomes empty (`(n, m) → (m + 1, 0)`). -/
@[simp, grind =]
lemma aoiInfTransition_busy_serve_empty (p γ : ℝ) {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    aoiInfTransition p γ ⟨n, m, hmn⟩ ⟨m + 1, 0, by omega⟩ = γ * (1 - p) ^ m := by
  rw [aoiInfTransition_def]
  simp [show m ≠ 0 by omega]

/-- Nonnegativity of `aoiInfTransition` when `p, γ ∈ [0, 1]`. -/
theorem aoiInfTransition_nonneg {p γ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : γ ∈ Set.Icc (0 : ℝ) 1) (x y : AoIState) :
    0 ≤ aoiInfTransition p γ x y := by
  rcases hp with ⟨hp0, hp1⟩
  rcases hq with ⟨hq0, hq1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1q : 0 ≤ 1 - γ := sub_nonneg.mpr hq1
  rw [aoiInfTransition_def]
  split_ifs <;> positivity

private lemma aoiInfTransition_empty_eq_zero {p γ : ℝ} {x y : AoIState} (hx : x.serviceAge = 0)
    (hy1 : y ≠ ⟨x.aoi + 1, 0, Nat.succ_pos x.aoi⟩)
    (hy2 : y ≠ ⟨x.aoi + 1, 1, Nat.succ_lt_succ x.one_le_aoi⟩)
    (hy3 : y ≠ ⟨1, 0, Nat.one_pos⟩) :
    aoiInfTransition p γ x y = 0 := by
  rw [aoiInfTransition_def]
  simp only [hx, ↓reduceIte]
  have h1 : ¬ (y.aoi = x.aoi + 1 ∧ y.serviceAge = 0) := fun ⟨ha, hs⟩ ↦
    hy1 (AoIState.ext ha hs)
  have h2 : ¬ (y.aoi = x.aoi + 1 ∧ y.serviceAge = 1) := fun ⟨ha, hs⟩ ↦
    hy2 (AoIState.ext ha hs)
  have h3 : ¬ (y.aoi = 1 ∧ y.serviceAge = 0) := fun ⟨ha, hs⟩ ↦
    hy3 (AoIState.ext ha hs)
  simp [h1, h2, h3]

private lemma aoiInfTransition_busy_eq_zero {p γ : ℝ} {x y : AoIState} (hx : x.serviceAge ≠ 0)
    (hy1 : y ≠ ⟨x.aoi + 1, x.serviceAge + 1, Nat.succ_lt_succ x.serviceAge_lt_aoi⟩)
    (hy2 : ∀ k (hk : k ∈ Finset.Icc 1 x.serviceAge),
      y ≠ ⟨x.serviceAge + 1, k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩)
    (hy3 : y ≠ ⟨x.serviceAge + 1, 0, Nat.succ_pos x.serviceAge⟩) :
    aoiInfTransition p γ x y = 0 := by
  rw [aoiInfTransition_def]
  simp only [hx, ↓reduceIte]
  have h1 : ¬ (y.aoi = x.aoi + 1 ∧ y.serviceAge = x.serviceAge + 1) := fun ⟨ha, hs⟩ ↦
    hy1 (AoIState.ext ha hs)
  have h2 : ¬ (y.aoi = x.serviceAge + 1 ∧ 1 ≤ y.serviceAge ∧ y.serviceAge ≤ x.serviceAge) := by
    rintro ⟨ha, hs1, hs2⟩
    exact hy2 y.serviceAge (Finset.mem_Icc.mpr ⟨hs1, hs2⟩) (AoIState.ext ha rfl)
  have h3 : ¬ (y.aoi = x.serviceAge + 1 ∧ y.serviceAge = 0) := fun ⟨ha, hs⟩ ↦
    hy3 (AoIState.ext ha hs)
  simp [h1, h2, h3]

private lemma sum_geom_busy_weights (p γ : ℝ) (m : ℕ) :
    (∑ k ∈ Finset.Icc 1 m, p * γ * (1 - p) ^ (m - k)) + γ * (1 - p) ^ m = γ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, mul_one]
    have hshift : (∑ k ∈ Finset.Icc 1 m, p * γ * (1 - p) ^ (m + 1 - k)) =
        (1 - p) * ∑ k ∈ Finset.Icc 1 m, p * γ * (1 - p) ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      ring
    rw [hshift]
    have ih' : (∑ k ∈ Finset.Icc 1 m, p * γ * (1 - p) ^ (m - k)) = γ - γ * (1 - p) ^ m := by
      linarith
    rw [ih', pow_succ]
    ring

/-- Every row of `aoiInfTransition` sums to `1`. -/
theorem hasSum_aoiInfTransition (p γ : ℝ) (x : AoIState) :
    HasSum (aoiInfTransition p γ x) 1 := by
  rcases x with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · let y1 : AoIState := ⟨n + 1, 0, by omega⟩
    let y2 : AoIState := ⟨n + 1, 1, by omega⟩
    let y3 : AoIState := ⟨1, 0, by omega⟩
    have hn1 : 1 ≤ n := hmn
    have h12 : y1 ≠ y2 := by
      intro h; have hs := congrArg AoIState.serviceAge h; dsimp only [y1, y2] at hs; omega
    have h13 : y1 ≠ y3 := by
      intro h; have ha := congrArg AoIState.aoi h; dsimp only [y1, y3] at ha; omega
    have h23 : y2 ≠ y3 := by
      intro h; have ha := congrArg AoIState.aoi h; dsimp only [y2, y3] at ha; omega
    have hsum : (∑ y ∈ ({y1, y2, y3} : Finset AoIState),
        aoiInfTransition p γ ⟨n, 0, hmn⟩ y) = 1 := by
      rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      simp only [y1, y2, y3, aoiInfTransition_empty_idle, aoiInfTransition_empty_arrive_stay,
        aoiInfTransition_empty_arrive_serve]
      ring
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact aoiInfTransition_empty_eq_zero rfl hy.1 hy.2.1 hy.2.2
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let yStay : AoIState := ⟨n + 1, m + 1, by omega⟩
    let yEmpty : AoIState := ⟨m + 1, 0, by omega⟩
    let fBusy : ℕ → AoIState := fun k ↦
      ⟨m + 1, min k m, Nat.lt_succ_of_le (min_le_right k m)⟩
    let SBusy : Finset AoIState := (Finset.Icc 1 m).image fBusy
    have hinj : Set.InjOn fBusy (Finset.Icc 1 m) := by
      intro k1 hk1 k2 hk2 heq
      have h1 : (fBusy k1).serviceAge = k1 := Nat.min_eq_left (Finset.mem_Icc.mp hk1).2
      have h2 : (fBusy k2).serviceAge = k2 := Nat.min_eq_left (Finset.mem_Icc.mp hk2).2
      rw [← h1, ← h2, heq]
    have hnotStay : yStay ∉ insert yEmpty SBusy := by
      rw [Finset.mem_insert, not_or]
      refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
      · have hs := congrArg AoIState.serviceAge h; dsimp only [yStay, yEmpty] at hs; omega
      · rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
        have ha := congrArg AoIState.aoi heq
        dsimp only [fBusy, yStay] at ha
        omega
    have hnotEmpty : yEmpty ∉ SBusy := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hs := congrArg AoIState.serviceAge heq
      dsimp only [fBusy, yEmpty] at hs
      rw [Nat.min_eq_left hkm] at hs
      omega
    have hsumBusy : (∑ y ∈ SBusy, aoiInfTransition p γ ⟨n, m, hmn⟩ y) =
        ∑ k ∈ Finset.Icc 1 m, p * γ * (1 - p) ^ (m - k) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkm⟩
      have hf : fBusy k = ⟨m + 1, k, by omega⟩ :=
        AoIState.ext rfl (Nat.min_eq_left hkm)
      rw [hf]
      exact aoiInfTransition_busy_serve_busy p γ hk1 hkm hmn
    have hsum : (∑ y ∈ insert yStay (insert yEmpty SBusy),
        aoiInfTransition p γ ⟨n, m, hmn⟩ y) = 1 := by
      rw [Finset.sum_insert hnotStay, Finset.sum_insert hnotEmpty, hsumBusy]
      simp only [yStay, yEmpty, aoiInfTransition_busy_stay p γ hm1 hmn,
        aoiInfTransition_busy_serve_empty p γ hm1 hmn]
      have hgeom := sum_geom_busy_weights p γ m
      linarith
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or] at hy
    refine aoiInfTransition_busy_eq_zero hm0 hy.1 (fun k hk heq ↦ ?_) hy.2.1
    refine hy.2.2 (Finset.mem_image.mpr ⟨k, hk, ?_⟩)
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hf : fBusy k = ⟨m + 1, k, by omega⟩ :=
      AoIState.ext rfl (Nat.min_eq_left hkm)
    exact hf.trans heq.symm

/-- Each row of `aoiInfTransition` has `tsum` equal to `1`. -/
@[simp]
theorem tsum_aoiInfTransition (p γ : ℝ) (x : AoIState) :
    (∑' y : AoIState, aoiInfTransition p γ x y) = 1 :=
  (hasSum_aoiInfTransition p γ x).tsum_eq

/-- Row `PMF AoIState` of the infinite-size $Ber/Geo/1/\infty$ age process at state `x`. -/
noncomputable def aoiInfPMF (p γ : unitInterval) (x : AoIState) : PMF AoIState :=
  ⟨fun y ↦ ENNReal.ofReal (aoiInfTransition p γ x y),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (aoiInfTransition_nonneg p.2 γ.2 x)
        (hasSum_aoiInfTransition p γ x).summable,
        tsum_aoiInfTransition, ENNReal.ofReal_one])⟩

/-- Underlying function of `aoiInfPMF`. -/
lemma aoiInfPMF_def (p γ : unitInterval) (x : AoIState) :
    (aoiInfPMF p γ x : AoIState → ℝ≥0∞) = fun y ↦ ENNReal.ofReal (aoiInfTransition p γ x y) := rfl

/-- Pointwise evaluation of `aoiInfPMF`. -/
@[simp, grind =]
lemma aoiInfPMF_apply (p γ : unitInterval) (x y : AoIState) :
    aoiInfPMF p γ x y = ENNReal.ofReal (aoiInfTransition p γ x y) := rfl

/-- Canonical Markov transition kernel `Kernel AoIState AoIState` of the infinite-size
$Ber/Geo/1/\infty$ two-dimensional age process. -/
noncomputable def aoiInfKernel (p γ : unitInterval) : Kernel AoIState AoIState :=
  Kernel.ofPMF (aoiInfPMF p γ)

/-- Definitional equation for `aoiInfKernel`. -/
lemma aoiInfKernel_def (p γ : unitInterval) :
    aoiInfKernel p γ = Kernel.ofPMF (aoiInfPMF p γ) := rfl

/-- `aoiInfKernel p γ` is a Markov kernel. -/
instance instIsMarkovKernelAoIInfKernel (p γ : unitInterval) :
    IsMarkovKernel (aoiInfKernel p γ) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Singleton extended-real mass of `aoiInfKernel` at `(x, {y})`. -/
@[simp, grind =]
theorem aoiInfKernel_apply_singleton (p γ : unitInterval) (x y : AoIState) :
    aoiInfKernel p γ x {y} = ENNReal.ofReal (aoiInfTransition p γ x y) := by
  rw [aoiInfKernel_def, Kernel.ofPMF_apply_singleton, aoiInfPMF_apply]

/-- Singleton real mass of `aoiInfKernel` at `(x, {y})`. -/
@[simp, grind =]
theorem aoiInfKernel_real_singleton (p γ : unitInterval) (x y : AoIState) :
    (aoiInfKernel p γ x).real {y} = aoiInfTransition p γ x y := by
  rw [measureReal_def, aoiInfKernel_apply_singleton,
    ENNReal.toReal_ofReal (aoiInfTransition_nonneg p.2 γ.2 x y)]

/-- Path law of the infinite-size two-dimensional age process `AoI^(∞) = {(n_k, m_k) : k ∈ ℕ}`
started from initial distribution `ν`. -/
noncomputable def aoiInfPathLaw (ν : Measure AoIState) (p γ : unitInterval) :
    Measure (ℕ → AoIState) :=
  markovChainLaw ν (aoiInfKernel p γ)

/-- Definitional equation for `aoiInfPathLaw`. -/
lemma aoiInfPathLaw_def (ν : Measure AoIState) (p γ : unitInterval) :
    aoiInfPathLaw ν p γ = markovChainLaw ν (aoiInfKernel p γ) := rfl

/-- The four-family stationary balance equations for the infinite-size $Ber/Geo/1/\infty$ age
process:
1. For `n > m ≥ 2`:
   `π(n, m) = π(n - 1, m - 1)(1 - γ) + ∑' k, π(k + n, n - 1) p γ (1 - p)^(n - m - 1)`.
2. For `n ≥ 2`:
   `π(n, 1) = π(n - 1, 0) p (1 - γ) + ∑' k, π(k + n, n - 1) p γ (1 - p)^(n - 2)`.
3. For `n ≥ 2`:
   `π(n, 0) = π(n - 1, 0) (1 - p) + ∑' k, π(k + n, n - 1) γ (1 - p)^(n - 1)`.
4. At `(1, 0)`: `π(1, 0) = ∑' k, π(k + 1, 0) p γ`. -/
def SatisfiesAoIStationaryEqns (p γ : ℝ) (π : AoIState → ℝ) : Prop :=
  (∀ n m (hm : 2 ≤ m) (hmn : m < n),
    π ⟨n, m, hmn⟩ = π ⟨n - 1, m - 1, by omega⟩ * (1 - γ) +
      ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * p * γ * (1 - p) ^ (n - m - 1)) ∧
  (∀ n (hn : 2 ≤ n),
    π ⟨n, 1, by omega⟩ = π ⟨n - 1, 0, by omega⟩ * p * (1 - γ) +
      ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * p * γ * (1 - p) ^ (n - 2)) ∧
  (∀ n (hn : 2 ≤ n),
    π ⟨n, 0, by omega⟩ = π ⟨n - 1, 0, by omega⟩ * (1 - p) +
      ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * γ * (1 - p) ^ (n - 1)) ∧
  (π ⟨1, 0, by omega⟩ = ∑' k : ℕ, π ⟨k + 1, 0, by omega⟩ * p * γ)

/-- Definitional equivalence for `SatisfiesAoIStationaryEqns`. -/
lemma satisfiesAoIStationaryEqns_def (p γ : ℝ) (π : AoIState → ℝ) :
    SatisfiesAoIStationaryEqns p γ π ↔
      (∀ n m (hm : 2 ≤ m) (hmn : m < n),
        π ⟨n, m, hmn⟩ = π ⟨n - 1, m - 1, by omega⟩ * (1 - γ) +
          ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * p * γ * (1 - p) ^ (n - m - 1)) ∧
      (∀ n (hn : 2 ≤ n),
        π ⟨n, 1, by omega⟩ = π ⟨n - 1, 0, by omega⟩ * p * (1 - γ) +
          ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * p * γ * (1 - p) ^ (n - 2)) ∧
      (∀ n (hn : 2 ≤ n),
        π ⟨n, 0, by omega⟩ = π ⟨n - 1, 0, by omega⟩ * (1 - p) +
          ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * γ * (1 - p) ^ (n - 1)) ∧
      (π ⟨1, 0, by omega⟩ = ∑' k : ℕ, π ⟨k + 1, 0, by omega⟩ * p * γ) :=
  Iff.rfl

end TransitionKernel

end Papers.arxiv_2204_11532
