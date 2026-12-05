module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Markus Leinonen, Marian
   Codreanu, Roy D. Yates, "Status Update Control and Analysis under Two-Way Delay",
   arXiv:2208.06177 (v1), https://arxiv.org/abs/2208.06177. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sample-Path Age of Information Dynamics and Geometric Service Laws

This module formalizes the foundational definitions and sample-path / stochastic identities for
slotted status updating under two-way delay (`arXiv:2208.06177v1`):

1. Discrete sample-path Age of Information (AoI) dynamics, one-step AoI evolution, polygon and
   inscribed-trapezoid decompositions of the finite-horizon average AoI, and the ergodic average
   AoI limit formula.
2. The `1`-shifted geometric service distribution on `{1, 2, ...}` (tail law, series integral,
   first and second moments) and the canonical two-channel i.i.d. product probability space for
   request and status-update service times, together with finite-coordinate joint pushforward laws.
3. The age-clipping operator `[ξ]^barΔ = min (ξ + 1) barΔ` used in the finite-state Markov
   decision process formulations.

## Main declarations

* `Papers.«arxiv-2208.06177».IsValidUpdateSchedule`: monotone sampler timestamps and strictly
  monotone sink reception timestamps anchored at `0` with causal delivery `tSamp i ≤ tSink i`.
* `Papers.«arxiv-2208.06177».latestPacket`, `latestTimestamp`, `discreteAoI`, `timeAvgAoI`:
  index of the latest delivered packet, its generation timestamp, instantaneous AoI, and
  finite-horizon time-average AoI.
* `Papers.«arxiv-2208.06177».discreteAoI_evolution`, `timeAvgAoI_eq_polygon_decomp`,
  `timeAvgAoI_eq_trapezoid_decomp`, `trapQ_eq`, `tendsto_timeAvgAoI_of_ergodic`: sample-path
  staircase evolution, polygon/trapezoid decompositions, and ergodic limit formula.
* `Papers.«arxiv-2208.06177».IsServiceRate`, `IsNontrivialRatePair`, `geomServiceMeasure`,
  `ServiceOmega`, `serviceProb`, `reqServ`, `updServ`: geometric service distribution and
  two-channel i.i.d. sequence space with joint marginal pushforward laws.
* `Papers.«arxiv-2208.06177».ageLimit`: bounded age-increment operator `min (ξ + 1) barΔ`.

## Source correspondence

* Section III-B, `\label{mnb00}`: `latestPacket`, `isGreatest_latestPacket`.
* Section III-B, `\label{eq_age_evo}`: `discreteAoI`, `discreteAoI_evolution`, `discreteAoI_succ`.
* Section III-B, `\label{oointr}`: `timeAvgAoI`.
* Section III-B, `\label{oointr01}`: `timeAvgAoI_eq_polygon_sum`, `timeAvgAoI_eq_polygon_decomp`.
* Section III-B, `\label{oointr02}`: `timeAvgAoI_eq_trapezoid_decomp`.
* Section III-B, `\label{QplusDefn}`: `trapQ`, `trapQ_eq`.
* Section III-B, `\label{A_AoI_Main}`: `ergodicAvgAoI`, `tendsto_timeAvgAoI_of_ergodic`.
* Section III-A & Section V: `IsServiceRate`, `geomServiceMeasure`, `serviceProb`, `reqServ`,
  `updServ`.
* Section IV-A, `main.tex:433`: `ageLimit`.
-/

public section

namespace Papers.arxiv_2208_06177

open Filter Finset MeasureTheory ProbabilityTheory Set Topology

/-! ### Section 1: Discrete Sample-Path AoI Dynamics -/

/-- Causal timestamp conditions for a discrete-time status update sample path: dummy initial anchor
`tSamp 0 = 0` and `tSink 0 = 0`, strictly increasing sink arrival slots `tSink`, causal delivery
`tSamp i ≤ tSink i`, and nondecreasing sampler generation slots `tSamp`. -/
def IsValidUpdateSchedule (tSamp tSink : ℕ → ℕ) : Prop :=
  tSamp 0 = 0 ∧ tSink 0 = 0 ∧ StrictMono tSink ∧ (∀ i, tSamp i ≤ tSink i) ∧ Monotone tSamp

theorem isValidUpdateSchedule_def (tSamp tSink : ℕ → ℕ) :
    IsValidUpdateSchedule tSamp tSink ↔
      tSamp 0 = 0 ∧ tSink 0 = 0 ∧ StrictMono tSink ∧ (∀ i, tSamp i ≤ tSink i) ∧ Monotone tSamp := by
  rfl

@[simp]
theorem isValidUpdateSchedule_iff {tSamp tSink : ℕ → ℕ} :
    IsValidUpdateSchedule tSamp tSink ↔
      tSamp 0 = 0 ∧ tSink 0 = 0 ∧ StrictMono tSink ∧ (∀ i, tSamp i ≤ tSink i) ∧ Monotone tSamp := by
  rfl

/-- Concrete non-degenerate update schedule with `tSamp i = 2 * i` and positive unit service delay
for every packet `i ≥ 1`. -/
theorem isValidUpdateSchedule_twoMul :
    IsValidUpdateSchedule (fun i ↦ 2 * i) (fun i ↦ 2 * i + if i = 0 then 0 else 1) := by
  rw [isValidUpdateSchedule_iff]
  refine ⟨rfl, rfl, ?_, fun i ↦ Nat.le_add_right _ _, fun i j hij ↦ by dsimp; omega⟩
  intro i j hij
  dsimp
  split_ifs <;> omega

namespace IsValidUpdateSchedule

theorem tSamp_zero {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) : tSamp 0 = 0 := by
  exact h.1

theorem tSink_zero {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) : tSink 0 = 0 := by
  exact h.2.1

theorem strictMono_tSink {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) :
    StrictMono tSink := by
  exact h.2.2.1

theorem tSamp_le_tSink {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) (i : ℕ) :
    tSamp i ≤ tSink i := by
  exact h.2.2.2.1 i

theorem monotone_tSamp {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) :
    Monotone tSamp := by
  exact h.2.2.2.2

theorem le_tSink {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) (i : ℕ) :
    i ≤ tSink i :=
  h.strictMono_tSink.id_le i

theorem one_le_tSink_one {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) :
    1 ≤ tSink 1 :=
  h.le_tSink 1

end IsValidUpdateSchedule

/-- Index `N(τ)` of the most recently delivered status update packet at time slot `τ`, defined as
the maximum packet index `i ≤ τ` with `tSink i ≤ τ`. -/
def latestPacket (tSink : ℕ → ℕ) (τ : ℕ) : ℕ :=
  ((Finset.range (τ + 1)).filter (fun i ↦ tSink i ≤ τ)).sup id

theorem latestPacket_def (tSink : ℕ → ℕ) (τ : ℕ) :
    latestPacket tSink τ = ((Finset.range (τ + 1)).filter (fun i ↦ tSink i ≤ τ)).sup id := by
  rfl

@[simp]
theorem latestPacket_zero (tSink : ℕ → ℕ) : latestPacket tSink 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [latestPacket_def]
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range, id_eq] at hi ⊢
  omega

/-- The latest packet index at slot `τ` never exceeds `τ`. -/
theorem latestPacket_le_self (tSink : ℕ → ℕ) (τ : ℕ) : latestPacket tSink τ ≤ τ := by
  rw [latestPacket_def]
  apply Finset.sup_le
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range, id_eq] at hi ⊢
  omega

/-- When `tSink 0 = 0`, the packet indexed by `latestPacket tSink τ` has arrived by slot `τ`. -/
theorem tSink_latestPacket_le {tSink : ℕ → ℕ} (ht0 : tSink 0 = 0) (τ : ℕ) :
    tSink (latestPacket tSink τ) ≤ τ := by
  let s := (Finset.range (τ + 1)).filter (fun i ↦ tSink i ≤ τ)
  have h0 : 0 ∈ s := by simp [s, ht0]
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup s ⟨0, h0⟩ id
  have hlp : latestPacket tSink τ = m := by simpa [latestPacket_def, s] using hsup
  rw [hlp]
  exact (Finset.mem_filter.mp hm).2

/-- Under strictly increasing sink reception times, every packet arriving by slot `τ` has index at
most `latestPacket tSink τ`. -/
theorem le_latestPacket_of_tSink_le {tSink : ℕ → ℕ} (hmono : StrictMono tSink) {τ i : ℕ}
    (hi : tSink i ≤ τ) : i ≤ latestPacket tSink τ := by
  have hi_le : i ≤ tSink i := hmono.id_le i
  have hmem : i ∈ (Finset.range (τ + 1)).filter (fun j ↦ tSink j ≤ τ) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hi⟩
  rw [latestPacket_def]
  exact Finset.le_sup (f := id) hmem

/-- Order-galois characterization of `latestPacket`: `i ≤ N(τ)` iff `tSink i ≤ τ`. -/
theorem le_latestPacket_iff {tSink : ℕ → ℕ} (ht0 : tSink 0 = 0) (hmono : StrictMono tSink)
    {τ i : ℕ} : i ≤ latestPacket tSink τ ↔ tSink i ≤ τ :=
  ⟨fun h ↦ (hmono.monotone h).trans (tSink_latestPacket_le ht0 τ),
    le_latestPacket_of_tSink_le hmono⟩

/-- Greatest-element characterization `N(τ) = max {i | tSink i ≤ τ}`. -/
theorem isGreatest_latestPacket {tSink : ℕ → ℕ} (ht0 : tSink 0 = 0) (hmono : StrictMono tSink)
    (τ : ℕ) : IsGreatest { i : ℕ | tSink i ≤ τ } (latestPacket tSink τ) :=
  ⟨tSink_latestPacket_le ht0 τ, fun _ hi ↦ le_latestPacket_of_tSink_le hmono hi⟩

/-- Monotonicity of the delivered packet count `τ ↦ N(τ)`. -/
theorem monotone_latestPacket {tSink : ℕ → ℕ} (ht0 : tSink 0 = 0) (hmono : StrictMono tSink) :
    Monotone (latestPacket tSink) := by
  intro τ₁ τ₂ hτ
  exact le_latestPacket_of_tSink_le hmono ((tSink_latestPacket_le ht0 τ₁).trans hτ)

/-- Exact reception slot evaluation `N(tSink i) = i`. -/
theorem latestPacket_tSink {tSink : ℕ → ℕ} (ht0 : tSink 0 = 0) (hmono : StrictMono tSink)
    (i : ℕ) : latestPacket tSink (tSink i) = i := by
  apply le_antisymm
  · rw [← not_lt]
    intro hlt
    have h1 : i + 1 ≤ latestPacket tSink (tSink i) := hlt
    have h2 : tSink (i + 1) ≤ tSink i := (le_latestPacket_iff ht0 hmono).mp h1
    exact absurd (hmono (Nat.lt_succ_self i)) (not_lt_of_ge h2)
  · exact le_latestPacket_of_tSink_le hmono le_rfl

/-- Characterization of `latestPacket tSink τ = i` by the reception interval
`[tSink i, tSink (i + 1))`. -/
theorem latestPacket_eq_iff {tSink : ℕ → ℕ} (ht0 : tSink 0 = 0) (hmono : StrictMono tSink)
    {τ i : ℕ} : latestPacket tSink τ = i ↔ tSink i ≤ τ ∧ τ < tSink (i + 1) := by
  constructor
  · rintro rfl
    refine ⟨tSink_latestPacket_le ht0 τ, ?_⟩
    by_contra! hle
    have := le_latestPacket_of_tSink_le hmono hle
    omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · by_contra! hlt
      have h3 : tSink (i + 1) ≤ τ := (le_latestPacket_iff ht0 hmono).mp hlt
      omega
    · exact le_latestPacket_of_tSink_le hmono h1

/-- Generation timestamp `U^τ = t'_{N(τ)}` of the most recently received status update at `τ`. -/
def latestTimestamp (tSamp tSink : ℕ → ℕ) (τ : ℕ) : ℕ :=
  tSamp (latestPacket tSink τ)

theorem latestTimestamp_def (tSamp tSink : ℕ → ℕ) (τ : ℕ) :
    latestTimestamp tSamp tSink τ = tSamp (latestPacket tSink τ) := by
  rfl

/-- Under a valid update schedule, the generation timestamp of the latest received packet never
exceeds the current slot `t`. -/
theorem latestTimestamp_le {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) (t : ℕ) :
    latestTimestamp tSamp tSink t ≤ t := by
  rw [latestTimestamp_def]
  exact (h.tSamp_le_tSink (latestPacket tSink t)).trans (tSink_latestPacket_le h.tSink_zero t)

/-- Instantaneous discrete Age of Information `δ^t = t - U^t` at the sink at slot `t`. -/
def discreteAoI (tSamp tSink : ℕ → ℕ) (t : ℕ) : ℕ :=
  t - latestTimestamp tSamp tSink t

theorem discreteAoI_def (tSamp tSink : ℕ → ℕ) (t : ℕ) :
    discreteAoI tSamp tSink t = t - latestTimestamp tSamp tSink t := by
  rfl

@[simp]
theorem discreteAoI_zero (tSamp tSink : ℕ → ℕ) : discreteAoI tSamp tSink 0 = 0 := by
  simp [discreteAoI_def]

/-- One-step evolution of the discrete AoI for `t ≥ 1`: upon packet reception at slot `t`, the age
resets to `t - t'_{N(t)}`; otherwise it increments by `1`. -/
theorem discreteAoI_evolution {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink)
    {t : ℕ} (ht : 1 ≤ t) :
    discreteAoI tSamp tSink t =
      if t = tSink (latestPacket tSink t) then t - tSamp (latestPacket tSink t)
      else discreteAoI tSamp tSink (t - 1) + 1 := by
  split_ifs with heq
  · rfl
  · have hle : tSink (latestPacket tSink t) ≤ t := tSink_latestPacket_le h.tSink_zero t
    have hlt : tSink (latestPacket tSink t) ≤ t - 1 := by omega
    have hN : latestPacket tSink (t - 1) = latestPacket tSink t :=
      le_antisymm (monotone_latestPacket h.tSink_zero h.strictMono_tSink (by omega))
        (le_latestPacket_of_tSink_le h.strictMono_tSink hlt)
    have hts : tSamp (latestPacket tSink t) ≤ t - 1 :=
      (h.tSamp_le_tSink _).trans hlt
    simp only [discreteAoI_def, latestTimestamp_def, hN]
    omega

/-- Successor-slot form of the discrete AoI one-step recursion. -/
theorem discreteAoI_succ {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) (t : ℕ) :
    discreteAoI tSamp tSink (t + 1) =
      if t + 1 = tSink (latestPacket tSink (t + 1)) then
        t + 1 - tSamp (latestPacket tSink (t + 1))
      else discreteAoI tSamp tSink t + 1 :=
  discreteAoI_evolution h (Nat.le_add_left 1 t)

/-- Finite-horizon time-average Age of Information `Δ_τ = (1 / τ) * ∑_{t=1}^τ δ^t`. -/
noncomputable def timeAvgAoI (tSamp tSink : ℕ → ℕ) (τ : ℕ) : ℝ :=
  (1 / (τ : ℝ)) * ∑ t ∈ Finset.Icc 1 τ, (discreteAoI tSamp tSink t : ℝ)

theorem timeAvgAoI_def (tSamp tSink : ℕ → ℕ) (τ : ℕ) :
    timeAvgAoI tSamp tSink τ =
      (1 / (τ : ℝ)) * ∑ t ∈ Finset.Icc 1 τ, (discreteAoI tSamp tSink t : ℝ) := by
  rfl

/-- System time `T_i = tSink i - tSamp i` of status update packet `i`. -/
def sysTime (tSamp tSink : ℕ → ℕ) (i : ℕ) : ℕ :=
  tSink i - tSamp i

theorem sysTime_def (tSamp tSink : ℕ → ℕ) (i : ℕ) :
    sysTime tSamp tSink i = tSink i - tSamp i := by
  rfl

/-- Interarrival time `I_i = tSamp i - tSamp (i - 1)` between status update packets `i - 1` and `i`
at the sampler server. -/
def interArrival (tSamp : ℕ → ℕ) (i : ℕ) : ℕ :=
  tSamp i - tSamp (i - 1)

theorem interArrival_def (tSamp : ℕ → ℕ) (i : ℕ) :
    interArrival tSamp i = tSamp i - tSamp (i - 1) := by
  rfl

/-- Discrete staircase triangle area `∑_{m=0}^{n-1} m = n * (n - 1) / 2`. -/
noncomputable def stairTri (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (m : ℝ)

theorem stairTri_def (n : ℕ) : stairTri n = ∑ m ∈ Finset.range n, (m : ℝ) := by
  rfl

/-- Closed-form quadratic evaluation of `stairTri`. -/
theorem stairTri_eq (n : ℕ) : stairTri n = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [stairTri_def]
  | succ k ih =>
    rw [stairTri_def, Finset.sum_range_succ, ← stairTri_def, ih]
    push_cast
    ring

/-- Continuous isosceles right-triangle area `n^2 / 2` of leg length `n`. -/
noncomputable def isoTri (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / 2

theorem isoTri_def (n : ℕ) : isoTri n = (n : ℝ) ^ 2 / 2 := by
  rfl

/-- Difference between the continuous right-triangle area and inscribed staircase area: `n` unit
triangles of area `1 / 2`. -/
theorem isoTri_sub_stairTri (n : ℕ) : isoTri n - stairTri n = (n : ℝ) / 2 := by
  rw [isoTri_def, stairTri_eq]
  ring

/-- Staircase polygon area `Q_i` associated with packet `i`. -/
noncomputable def polyQ (tSamp tSink : ℕ → ℕ) (i : ℕ) : ℝ :=
  stairTri (interArrival tSamp i + sysTime tSamp tSink i) - stairTri (sysTime tSamp tSink i)

theorem polyQ_def (tSamp tSink : ℕ → ℕ) (i : ℕ) :
    polyQ tSamp tSink i =
      stairTri (interArrival tSamp i + sysTime tSamp tSink i) -
        stairTri (sysTime tSamp tSink i) := by
  rfl

/-- Initial boundary staircase polygon area `\underline{Q}` prior to first delivery `tSink 1`. -/
noncomputable def polyUnder (tSamp tSink : ℕ → ℕ) : ℝ :=
  (∑ t ∈ Finset.Ico 1 (tSink 1), (discreteAoI tSamp tSink t : ℝ)) -
    stairTri (sysTime tSamp tSink 1)

theorem polyUnder_def (tSamp tSink : ℕ → ℕ) :
    polyUnder tSamp tSink =
      (∑ t ∈ Finset.Ico 1 (tSink 1), (discreteAoI tSamp tSink t : ℝ)) -
        stairTri (sysTime tSamp tSink 1) := by
  rfl

/-- Terminal boundary staircase polygon area `\bar{Q}` from slot `tSink N(τ)` through `τ`. -/
noncomputable def polyOver (tSamp tSink : ℕ → ℕ) (τ : ℕ) : ℝ :=
  stairTri (sysTime tSamp tSink (latestPacket tSink τ)) +
    ∑ t ∈ Finset.Icc (tSink (latestPacket tSink τ)) τ, (discreteAoI tSamp tSink t : ℝ)

theorem polyOver_def (tSamp tSink : ℕ → ℕ) (τ : ℕ) :
    polyOver tSamp tSink τ =
      stairTri (sysTime tSamp tSink (latestPacket tSink τ)) +
        ∑ t ∈ Finset.Icc (tSink (latestPacket tSink τ)) τ, (discreteAoI tSamp tSink t : ℝ) := by
  rfl

/-- Inscribed continuous trapezoid area `Q^+_i` obtained by subtracting the isosceles right triangle
of side `T_i` from the isosceles right triangle of side `I_i + T_i`. -/
noncomputable def trapQ (tSamp tSink : ℕ → ℕ) (i : ℕ) : ℝ :=
  isoTri (interArrival tSamp i + sysTime tSamp tSink i) - isoTri (sysTime tSamp tSink i)

theorem trapQ_def (tSamp tSink : ℕ → ℕ) (i : ℕ) :
    trapQ tSamp tSink i =
      isoTri (interArrival tSamp i + sysTime tSamp tSink i) - isoTri (sysTime tSamp tSink i) := by
  rfl

/-- Initial boundary trapezoid area `\underline{Q}^+` inscribing `\underline{Q}`. -/
noncomputable def trapUnder (tSamp tSink : ℕ → ℕ) : ℝ :=
  polyUnder tSamp tSink + (tSamp 1 : ℝ) / 2

theorem trapUnder_def (tSamp tSink : ℕ → ℕ) :
    trapUnder tSamp tSink = polyUnder tSamp tSink + (tSamp 1 : ℝ) / 2 := by
  rfl

/-- Terminal boundary trapezoid area `\bar{Q}^+` inscribing `\bar{Q}` up to horizon `τ`. -/
noncomputable def trapOver (tSamp tSink : ℕ → ℕ) (τ : ℕ) : ℝ :=
  polyOver tSamp tSink τ + ((τ : ℝ) - (tSamp (latestPacket tSink τ) : ℝ)) / 2

theorem trapOver_def (tSamp tSink : ℕ → ℕ) (τ : ℕ) :
    trapOver tSamp tSink τ =
      polyOver tSamp tSink τ + ((τ : ℝ) - (tSamp (latestPacket tSink τ) : ℝ)) / 2 := by
  rfl

private lemma monotone_stairTri : Monotone stairTri := by
  intro m n hmn
  rw [stairTri_def, stairTri_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun k _ _ ↦ Nat.cast_nonneg k)

private lemma sum_Ico_One_tSink_one_eq_stairTri {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) :
    (∑ t ∈ Finset.Ico 1 (tSink 1), (discreteAoI tSamp tSink t : ℝ)) = stairTri (tSink 1) := by
  have h1 : 1 ≤ tSink 1 := h.one_le_tSink_one
  have hcongr : ∑ t ∈ Finset.Ico 1 (tSink 1), (discreteAoI tSamp tSink t : ℝ) =
      ∑ t ∈ Finset.Ico 1 (tSink 1), (t : ℝ) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Ico] at ht
    have hN0 : latestPacket tSink t = 0 :=
      (latestPacket_eq_iff h.tSink_zero h.strictMono_tSink).mpr ⟨by simp [h.tSink_zero], ht.2⟩
    simp [discreteAoI_def, latestTimestamp_def, hN0, h.tSamp_zero]
  rw [hcongr, stairTri_def]
  have hrange : Finset.range (tSink 1) = insert 0 (Finset.Ico 1 (tSink 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp

/-- Nonnegativity of the initial staircase polygon area `\underline{Q}` under any valid schedule. -/
theorem polyUnder_nonneg {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) :
    0 ≤ polyUnder tSamp tSink := by
  rw [polyUnder_def, sum_Ico_One_tSink_one_eq_stairTri h, sub_nonneg]
  exact monotone_stairTri (Nat.sub_le _ _)

/-- Geometric triangle-difference formula for `\underline{Q}^+`. -/
theorem trapUnder_eq_isoTri_sub {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink) :
    trapUnder tSamp tSink = isoTri (tSink 1) - isoTri (sysTime tSamp tSink 1) := by
  have hle : tSamp 1 ≤ tSink 1 := h.tSamp_le_tSink 1
  have h1 := isoTri_sub_stairTri (tSink 1)
  have h2 := isoTri_sub_stairTri (sysTime tSamp tSink 1)
  have hsys : (sysTime tSamp tSink 1 : ℝ) = (tSink 1 : ℝ) - (tSamp 1 : ℝ) := by
    rw [sysTime_def, Nat.cast_sub hle]
  rw [trapUnder_def, polyUnder_def, sum_Ico_One_tSink_one_eq_stairTri h]
  linarith

private lemma sum_discreteAoI_Ico_tSink {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) (i : ℕ) :
    (∑ t ∈ Finset.Ico (tSink i) (tSink (i + 1)), (discreteAoI tSamp tSink t : ℝ)) =
      stairTri (interArrival tSamp (i + 1) + sysTime tSamp tSink (i + 1)) -
        stairTri (sysTime tSamp tSink i) := by
  have hts_i : tSamp i ≤ tSink i := h.tSamp_le_tSink i
  have hts_succ : tSamp (i + 1) ≤ tSink (i + 1) := h.tSamp_le_tSink (i + 1)
  have hmono : tSamp i ≤ tSamp (i + 1) := h.monotone_tSamp (Nat.le_succ i)
  have hlen : interArrival tSamp (i + 1) + sysTime tSamp tSink (i + 1) =
      tSink (i + 1) - tSamp i := by
    simp only [interArrival_def, sysTime_def, Nat.add_sub_cancel]
    omega
  have hcongr : (∑ t ∈ Finset.Ico (tSink i) (tSink (i + 1)), (discreteAoI tSamp tSink t : ℝ)) =
      ∑ t ∈ Finset.Ico (tSink i) (tSink (i + 1)), ((t - tSamp i : ℕ) : ℝ) := by
    apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_Ico] at ht
    have hNi : latestPacket tSink t = i :=
      (latestPacket_eq_iff h.tSink_zero h.strictMono_tSink).mpr ht
    simp [discreteAoI_def, latestTimestamp_def, hNi]
  rw [hcongr, hlen, sysTime_def]
  have hbij : (∑ t ∈ Finset.Ico (tSink i) (tSink (i + 1)), ((t - tSamp i : ℕ) : ℝ)) =
      ∑ m ∈ Finset.Ico (tSink i - tSamp i) (tSink (i + 1) - tSamp i), (m : ℝ) := by
    apply Finset.sum_bij (fun t _ ↦ t - tSamp i)
    · intro t ht
      simp only [Finset.mem_Ico] at ht ⊢
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_Ico] at ht₁ ht₂
      omega
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      exact ⟨m + tSamp i, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro _ _
      rfl
  rw [hbij, stairTri_def, stairTri_def]
  have hle_sub : tSink i - tSamp i ≤ tSink (i + 1) - tSamp i :=
    Nat.sub_le_sub_right (h.strictMono_tSink (Nat.lt_succ_self i)).le _
  exact eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun m : ℕ ↦ (m : ℝ)) hle_sub)

/-- Exact decomposition of the cumulative discrete AoI sum `∑_{t=1}^τ δ^t` into the boundary
polygons `\underline{Q}`, `\bar{Q}` and interior polygons `Q_2, ..., Q_{N(τ)}`. -/
theorem sum_discreteAoI_eq_polygon_sum {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) {τ : ℕ} (hN : 1 ≤ latestPacket tSink τ) :
    (∑ t ∈ Finset.Icc 1 τ, (discreteAoI tSamp tSink t : ℝ)) =
      polyUnder tSamp tSink +
        (∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), polyQ tSamp tSink i) +
        polyOver tSamp tSink τ := by
  let N := latestPacket tSink τ
  have ht1 : 1 ≤ tSink 1 := h.one_le_tSink_one
  have ht1N : tSink 1 ≤ tSink N := h.strictMono_tSink.monotone hN
  have htNτ : tSink N ≤ τ := tSink_latestPacket_le h.tSink_zero τ
  have hsplit1 : Finset.Icc 1 τ = Finset.Ico 1 (tSink N) ∪ Finset.Icc (tSink N) τ := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.Ico 1 (tSink N)) (Finset.Icc (tSink N) τ) := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [Finset.mem_Ico, Finset.mem_Icc] at htA htB
    omega
  have hsplit2 : Finset.Ico 1 (tSink N) =
      Finset.Ico 1 (tSink 1) ∪ Finset.Ico (tSink 1) (tSink N) :=
    (Finset.Ico_union_Ico_eq_Ico ht1 ht1N).symm
  have hdisj2 : Disjoint (Finset.Ico 1 (tSink 1)) (Finset.Ico (tSink 1) (tSink N)) := by
    rw [Finset.disjoint_left]
    intro t htA htB
    simp only [Finset.mem_Ico] at htA htB
    omega
  rw [hsplit1, Finset.sum_union hdisj1, hsplit2, Finset.sum_union hdisj2]
  have hmid : ∀ n : ℕ, 1 ≤ n →
      (∑ t ∈ Finset.Ico (tSink 1) (tSink n), (discreteAoI tSamp tSink t : ℝ)) =
        (∑ i ∈ Finset.Icc 2 n, polyQ tSamp tSink i) +
          stairTri (sysTime tSamp tSink n) - stairTri (sysTime tSamp tSink 1) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ m ih =>
      have hm1 : tSink 1 ≤ tSink (m + 1) := h.strictMono_tSink.monotone (by omega)
      have hm2 : tSink (m + 1) ≤ tSink (m + 2) :=
        h.strictMono_tSink.monotone (Nat.le_succ (m + 1))
      rw [← Finset.Ico_union_Ico_eq_Ico hm1 hm2,
        Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro t htA htB
          simp only [Finset.mem_Ico] at htA htB
          omega),
        ih (by omega), sum_discreteAoI_Ico_tSink h (m + 1)]
      have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), polyQ_def]
      ring
  rw [hmid N hN, polyUnder_def, polyOver_def]
  ring

/-- First form of the polygon decomposition of `Δ_τ`:
`Δ_τ = (1 / τ) * (\underline{Q} + ∑ Q_i + \bar{Q})`. -/
theorem timeAvgAoI_eq_polygon_sum {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) {τ : ℕ} (hN : 1 ≤ latestPacket tSink τ) :
    timeAvgAoI tSamp tSink τ =
      (1 / (τ : ℝ)) *
        (polyUnder tSamp tSink +
          (∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), polyQ tSamp tSink i) +
          polyOver tSamp tSink τ) := by
  rw [timeAvgAoI_def, sum_discreteAoI_eq_polygon_sum h hN]

/-- Factored polygon decomposition of the finite-horizon average AoI `Δ_τ` for `N(τ) ≥ 2`. -/
theorem timeAvgAoI_eq_polygon_decomp {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) {τ : ℕ} (hN : 2 ≤ latestPacket tSink τ) :
    timeAvgAoI tSamp tSink τ =
      (polyUnder tSamp tSink + polyOver tSamp tSink τ) / (τ : ℝ) +
        (((latestPacket tSink τ : ℝ) - 1) / (τ : ℝ)) *
          ((1 / ((latestPacket tSink τ : ℝ) - 1)) *
            ∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), polyQ tSamp tSink i) := by
  have hN1 : 1 ≤ latestPacket tSink τ := by omega
  have hτ : (τ : ℝ) ≠ 0 := by
    have : 1 ≤ τ := (h.one_le_tSink_one.trans (h.strictMono_tSink.monotone hN1)).trans
      (tSink_latestPacket_le h.tSink_zero τ)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (latestPacket tSink τ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (latestPacket tSink τ : ℝ) := by exact_mod_cast hN
    linarith
  rw [timeAvgAoI_eq_polygon_sum h hN1]
  field_simp
  ring

/-- Difference between each inscribed trapezoid `Q^+_i` and staircase polygon `Q_i`. -/
theorem trapQ_sub_polyQ (tSamp tSink : ℕ → ℕ) (i : ℕ) :
    trapQ tSamp tSink i - polyQ tSamp tSink i = (interArrival tSamp i : ℝ) / 2 := by
  have h1 := isoTri_sub_stairTri (interArrival tSamp i + sysTime tSamp tSink i)
  have h2 := isoTri_sub_stairTri (sysTime tSamp tSink i)
  rw [trapQ_def, polyQ_def]
  push_cast at h1
  linarith

/-- Total area added by inscribing the staircase polygons inside continuous trapezoids over slots
`1, ..., τ` equals `(τ : ℝ) / 2` identically (`1 / 2` per time slot). -/
theorem trap_sub_poly_sum {tSamp tSink : ℕ → ℕ} (h : IsValidUpdateSchedule tSamp tSink)
    {τ : ℕ} (hN : 1 ≤ latestPacket tSink τ) :
    (trapUnder tSamp tSink - polyUnder tSamp tSink) +
      (∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), (trapQ tSamp tSink i - polyQ tSamp tSink i)) +
      (trapOver tSamp tSink τ - polyOver tSamp tSink τ) = (τ : ℝ) / 2 := by
  have htel : ∀ n : ℕ, 1 ≤ n →
      (∑ i ∈ Finset.Icc 2 n, (trapQ tSamp tSink i - polyQ tSamp tSink i)) =
        ((tSamp n : ℝ) - (tSamp 1 : ℝ)) / 2 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hle : tSamp (m + 1) ≤ tSamp (m + 2) := h.monotone_tSamp (Nat.le_succ (m + 1))
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega), trapQ_sub_polyQ, interArrival_def]
      change ((tSamp (m + 2) - tSamp (m + 1) : ℕ) : ℝ) / 2 +
          ((tSamp (m + 1) : ℝ) - (tSamp 1 : ℝ)) / 2 =
        ((tSamp (m + 2) : ℝ) - (tSamp 1 : ℝ)) / 2
      rw [Nat.cast_sub hle]
      ring
  rw [trapUnder_def, trapOver_def, htel (latestPacket tSink τ) hN]
  ring

/-- Inscribed-trapezoid decomposition of the finite-horizon average AoI `Δ_τ`, subtracting the
per-slot triangle area `1 / 2`. -/
theorem timeAvgAoI_eq_trapezoid_decomp {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) {τ : ℕ} (hN : 2 ≤ latestPacket tSink τ) :
    timeAvgAoI tSamp tSink τ =
      (trapUnder tSamp tSink + trapOver tSamp tSink τ) / (τ : ℝ) +
        (((latestPacket tSink τ : ℝ) - 1) / (τ : ℝ)) *
          ((1 / ((latestPacket tSink τ : ℝ) - 1)) *
            ∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), trapQ tSamp tSink i) -
        1 / 2 := by
  have hN1 : 1 ≤ latestPacket tSink τ := by omega
  have hτ : (τ : ℝ) ≠ 0 := by
    have : 1 ≤ τ := (h.one_le_tSink_one.trans (h.strictMono_tSink.monotone hN1)).trans
      (tSink_latestPacket_le h.tSink_zero τ)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (latestPacket tSink τ : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (latestPacket tSink τ : ℝ) := by exact_mod_cast hN
    linarith
  have hdiff := trap_sub_poly_sum h hN1
  have hsum : (∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), polyQ tSamp tSink i) =
      (∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), trapQ tSamp tSink i) -
        ((τ : ℝ) / 2 - (trapUnder tSamp tSink - polyUnder tSamp tSink) -
          (trapOver tSamp tSink τ - polyOver tSamp tSink τ)) := by
    rw [Finset.sum_sub_distrib] at hdiff
    linarith
  rw [timeAvgAoI_eq_polygon_sum h hN1, hsum]
  field_simp
  ring

/-- Closed-form quadratic formula `Q^+_i = (1 / 2) * I_i^2 + I_i * T_i` for the inscribed trapezoid
area associated with packet `i`. -/
theorem trapQ_eq (tSamp tSink : ℕ → ℕ) (i : ℕ) :
    trapQ tSamp tSink i =
      (1 / 2 : ℝ) * (interArrival tSamp i : ℝ) ^ 2 +
        (interArrival tSamp i : ℝ) * (sysTime tSamp tSink i : ℝ) := by
  rw [trapQ_def, isoTri_def, isoTri_def]
  push_cast
  ring

/-- Stationary ergodic average AoI formula
`Δ = (1 / E[I]) * ((1 / 2) * E[I^2] + E[I * T]) - 1 / 2`. -/
noncomputable def ergodicAvgAoI (meanI meanI2 meanIT : ℝ) : ℝ :=
  (1 / meanI) * ((1 / 2 : ℝ) * meanI2 + meanIT) - 1 / 2

theorem ergodicAvgAoI_def (meanI meanI2 meanIT : ℝ) :
    ergodicAvgAoI meanI meanI2 meanIT =
      (1 / meanI) * ((1 / 2 : ℝ) * meanI2 + meanIT) - 1 / 2 := by
  rfl

/-- Ergodic limit theorem for the time-average AoI: if the empirical packet rate
`(N(τ) - 1) / τ` converges to `1 / meanI` (`meanI > 0`), the empirical trapezoid average converges
to `(1 / 2) * meanI2 + meanIT`, and the boundary contribution `(trapUnder + trapOver τ) / τ`
vanishes as `τ → ∞`, then `timeAvgAoI tSamp tSink τ` converges to `ergodicAvgAoI`. -/
theorem tendsto_timeAvgAoI_of_ergodic {tSamp tSink : ℕ → ℕ}
    (h : IsValidUpdateSchedule tSamp tSink) {meanI meanI2 meanIT : ℝ}
    (hmeanI : 0 < meanI)
    (hrate : Tendsto (fun τ : ℕ ↦ ((latestPacket tSink τ : ℝ) - 1) / (τ : ℝ))
      atTop (nhds (1 / meanI)))
    (htrap : Tendsto (fun τ : ℕ ↦ (1 / ((latestPacket tSink τ : ℝ) - 1)) *
        ∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), trapQ tSamp tSink i)
      atTop (nhds ((1 / 2 : ℝ) * meanI2 + meanIT)))
    (hbdry : Tendsto (fun τ : ℕ ↦ (trapUnder tSamp tSink + trapOver tSamp tSink τ) / (τ : ℝ))
      atTop (nhds 0)) :
    Tendsto (timeAvgAoI tSamp tSink) atTop (nhds (ergodicAvgAoI meanI meanI2 meanIT)) := by
  have hhalf_lt : (1 / meanI) / 2 < 1 / meanI := half_lt_self (one_div_pos.mpr hmeanI)
  have hev_rate := hrate.eventually (Ioi_mem_nhds hhalf_lt)
  obtain ⟨τ₀, hτ₀⟩ := exists_nat_gt (2 * meanI)
  have hN_ev : ∀ᶠ τ in atTop, 2 ≤ latestPacket tSink τ := by
    filter_upwards [hev_rate, eventually_ge_atTop (max τ₀ 1)] with τ hτ_rate hτ_ge
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := by
      have : 1 ≤ τ := le_trans (le_max_right τ₀ 1) hτ_ge
      exact_mod_cast (by omega : 0 < τ)
    have hτ_gt : 2 * meanI < (τ : ℝ) :=
      hτ₀.trans_le (by exact_mod_cast le_trans (le_max_left τ₀ 1) hτ_ge)
    have hmul : ((1 / meanI) / 2) * (τ : ℝ) < (latestPacket tSink τ : ℝ) - 1 :=
      (lt_div_iff₀ hτ_pos).mp hτ_rate
    have h1 : 1 < ((1 / meanI) / 2) * (τ : ℝ) := by
      have hm_ne : meanI ≠ 0 := hmeanI.ne'
      have : ((1 / meanI) / 2) * (2 * meanI) = 1 := by field_simp
      nlinarith [one_div_pos.mpr hmeanI]
    have h2 : (2 : ℝ) < (latestPacket tSink τ : ℝ) := by linarith
    have h2_nat : 2 < latestPacket tSink τ := by exact_mod_cast h2
    omega
  have hlim : Tendsto (fun τ : ℕ ↦
      (trapUnder tSamp tSink + trapOver tSamp tSink τ) / (τ : ℝ) +
        (((latestPacket tSink τ : ℝ) - 1) / (τ : ℝ)) *
          ((1 / ((latestPacket tSink τ : ℝ) - 1)) *
            ∑ i ∈ Finset.Icc 2 (latestPacket tSink τ), trapQ tSamp tSink i) -
        1 / 2) atTop (nhds (ergodicAvgAoI meanI meanI2 meanIT)) := by
    have htarget : 0 + (1 / meanI) * ((1 / 2 : ℝ) * meanI2 + meanIT) - 1 / 2 =
        ergodicAvgAoI meanI meanI2 meanIT := by rw [ergodicAvgAoI_def, zero_add]
    rw [← htarget]
    exact (hbdry.add (hrate.mul htrap)).sub tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [hN_ev] with τ hτN
  exact (timeAvgAoI_eq_trapezoid_decomp h hτN).symm

/-! ### Section 2: 1-Shifted Geometric Service Distribution & Two-Channel i.i.d. Space -/

/-- Valid geometric service rate parameter `p ∈ (0, 1]`. -/
def IsServiceRate (p : ℝ) : Prop :=
  0 < p ∧ p ≤ 1

theorem isServiceRate_def (p : ℝ) : IsServiceRate p ↔ 0 < p ∧ p ≤ 1 := by
  rfl

@[simp]
theorem isServiceRate_iff {p : ℝ} : IsServiceRate p ↔ 0 < p ∧ p ≤ 1 := by
  rfl

namespace IsServiceRate

theorem pos {p : ℝ} (hp : IsServiceRate p) : 0 < p := by
  exact hp.1

theorem le_one {p : ℝ} (hp : IsServiceRate p) : p ≤ 1 := by
  exact hp.2

theorem ne_zero {p : ℝ} (hp : IsServiceRate p) : p ≠ 0 :=
  hp.pos.ne'

theorem sub_nonneg {p : ℝ} (hp : IsServiceRate p) : 0 ≤ 1 - p := by
  linarith [hp.le_one]

theorem sub_lt_one {p : ℝ} (hp : IsServiceRate p) : 1 - p < 1 := by
  linarith [hp.pos]

end IsServiceRate

/-- Non-deterministic service rate pair `(μ, γ) ∈ (0, 1]^2 \ {(1, 1)}`. -/
def IsNontrivialRatePair (μ γ : ℝ) : Prop :=
  IsServiceRate μ ∧ IsServiceRate γ ∧ (μ, γ) ≠ (1, 1)

theorem isNontrivialRatePair_def (μ γ : ℝ) :
    IsNontrivialRatePair μ γ ↔ IsServiceRate μ ∧ IsServiceRate γ ∧ (μ, γ) ≠ (1, 1) := by
  rfl

@[simp]
theorem isNontrivialRatePair_iff {μ γ : ℝ} :
    IsNontrivialRatePair μ γ ↔ IsServiceRate μ ∧ IsServiceRate γ ∧ (μ, γ) ≠ (1, 1) := by
  rfl

/-- Concrete non-degenerate inhabitant `(μ, γ) = (1 / 2, 1 / 2)` of `IsNontrivialRatePair`. -/
theorem isNontrivialRatePair_half : IsNontrivialRatePair (1 / 2) (1 / 2) := by
  simp only [isNontrivialRatePair_iff, isServiceRate_iff, ne_eq, Prod.mk.injEq]
  norm_num

/-- Clamping projection of a real parameter `p` into `[0, 1]` (`unitInterval`), agreeing with `p`
on `[0, 1]`. -/
def toUnitInterval (p : ℝ) : unitInterval :=
  ⟨min (max p 0) 1, ⟨by positivity, min_le_right _ _⟩⟩

theorem toUnitInterval_def (p : ℝ) :
    toUnitInterval p = ⟨min (max p 0) 1, ⟨by positivity, min_le_right _ _⟩⟩ := by
  rfl

theorem coe_toUnitInterval_of_isServiceRate {p : ℝ} (hp : IsServiceRate p) :
    (toUnitInterval p : ℝ) = p := by
  simp [toUnitInterval_def, max_eq_left hp.pos.le, min_eq_left hp.le_one]

/-- A positive service rate `p ∈ (0, 1]` maps to a nonzero element of `unitInterval`. -/
theorem toUnitInterval_ne_zero {p : ℝ} (hp : IsServiceRate p) : toUnitInterval p ≠ 0 := by
  intro h
  have hval : (toUnitInterval p : ℝ) = ((0 : unitInterval) : ℝ) := congr_arg Subtype.val h
  rw [coe_toUnitInterval_of_isServiceRate hp] at hval
  exact hp.ne_zero hval

/-- `1`-shifted geometric probability distribution `\mathrm{Geo}(p)` supported on `{1, 2, ...}` with
mean `1 / p`, obtained by pushing `ProbabilityTheory.geometricMeasure` forward along `(· + 1)`. -/
noncomputable def geomServiceMeasure (p : ℝ) : Measure ℕ :=
  (geometricMeasure (toUnitInterval p)).map (· + 1)

theorem geomServiceMeasure_def (p : ℝ) :
    geomServiceMeasure p = (geometricMeasure (toUnitInterval p)).map (· + 1) := by
  rfl

/-- `geomServiceMeasure p` is a probability measure on `ℕ`. -/
instance isProbabilityMeasure_geomServiceMeasure (p : ℝ) :
    IsProbabilityMeasure (geomServiceMeasure p) := by
  rw [geomServiceMeasure_def]
  exact ⟨by rw [Measure.map_apply (measurable_add_const 1) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

@[simp]
theorem geomServiceMeasure_zero_singleton (p : ℝ) : geomServiceMeasure p {0} = 0 := by
  rw [geomServiceMeasure_def,
    Measure.map_apply (measurable_add_const 1) (MeasurableSet.singleton 0)]
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' {0} = ∅ := by
    ext n
    simp
  simp [hpre]

@[simp]
theorem geomServiceMeasure_real_zero (p : ℝ) : (geomServiceMeasure p).real {0} = 0 := by
  simp [Measure.real]

/-- Point mass formula `(geomServiceMeasure p).real {n + 1} = (1 - p)^n * p` for `p ∈ (0, 1]`. -/
theorem geomServiceMeasure_real_succ {p : ℝ} (hp : IsServiceRate p) (n : ℕ) :
    (geomServiceMeasure p).real {n + 1} = (1 - p) ^ n * p := by
  have hq : toUnitInterval p ≠ 0 := toUnitInterval_ne_zero hp
  have hpre : (fun k : ℕ ↦ k + 1) ⁻¹' {n + 1} = {n} := by
    ext k
    simp
  rw [Measure.real, geomServiceMeasure_def,
    Measure.map_apply (measurable_add_const 1) (MeasurableSet.singleton (n + 1)), hpre,
    ← Measure.real, geometricMeasure_real_singleton hq n, coe_toUnitInterval_of_isServiceRate hp]

/-- Point mass formula `(geomServiceMeasure p).real {j} = (1 - p)^(j - 1) * p` for `j ≥ 1`. -/
theorem geomServiceMeasure_real_singleton {p : ℝ} (hp : IsServiceRate p) {j : ℕ} (hj : 1 ≤ j) :
    (geomServiceMeasure p).real {j} = (1 - p) ^ (j - 1) * p := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simpa using geomServiceMeasure_real_succ hp n

/-- Tail probability `P(X > k) = (1 - p)^k` of `geomServiceMeasure p`. -/
theorem geomServiceMeasure_real_Ioi {p : ℝ} (hp : IsServiceRate p) (k : ℕ) :
    (geomServiceMeasure p).real {j : ℕ | k < j} = (1 - p) ^ k := by
  have hq : toUnitInterval p ≠ 0 := toUnitInterval_ne_zero hp
  have hpre : (fun n : ℕ ↦ n + 1) ⁻¹' {j : ℕ | k < j} = {n : ℕ | k ≤ n} := by
    ext n
    simp only [Set.mem_preimage]
    exact Nat.lt_succ_iff.trans (by simp)
  rw [Measure.real, geomServiceMeasure_def,
    Measure.map_apply (measurable_add_const 1) MeasurableSet.of_discrete, hpre, ← Measure.real,
    TauCeti.Probability.geometricMeasure_real_Ici hq k, coe_toUnitInterval_of_isServiceRate hp]

/-- Cumulative distribution `P(X ≤ k) = 1 - (1 - p)^k` of `geomServiceMeasure p`. -/
theorem geomServiceMeasure_real_Iic {p : ℝ} (hp : IsServiceRate p) (k : ℕ) :
    (geomServiceMeasure p).real {j : ℕ | j ≤ k} = 1 - (1 - p) ^ k := by
  have hcompl : ({j : ℕ | k < j} : Set ℕ)ᶜ = {j : ℕ | j ≤ k} := by
    ext j
    simp
  rw [← hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ,
    geomServiceMeasure_real_Ioi hp k]

/-- Series representation `∫ n, f n ∂(geomServiceMeasure p) = ∑' n, ((1 - p)^n * p) * f (n + 1)`
for any real-valued observable `f : ℕ → ℝ`. -/
theorem integral_geomServiceMeasure {p : ℝ} (hp : IsServiceRate p) (f : ℕ → ℝ) :
    ∫ n, f n ∂(geomServiceMeasure p) = ∑' n : ℕ, ((1 - p) ^ n * p) * f (n + 1) := by
  have hq : toUnitInterval p ≠ 0 := toUnitInterval_ne_zero hp
  rw [geomServiceMeasure_def,
    integral_map (measurable_add_const 1).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable,
    integral_geometricMeasure hq (fun n ↦ f (n + 1)), coe_toUnitInterval_of_isServiceRate hp]
  rfl

/-- Integrability criterion for `f : ℕ → ℝ` under `geomServiceMeasure p`. -/
theorem integrable_geomServiceMeasure_iff {p : ℝ} (hp : IsServiceRate p) {f : ℕ → ℝ} :
    Integrable f (geomServiceMeasure p) ↔
      Summable (fun n : ℕ ↦ (1 - p) ^ n * p * ‖f (n + 1)‖) := by
  have hq : toUnitInterval p ≠ 0 := toUnitInterval_ne_zero hp
  rw [geomServiceMeasure_def,
    integrable_map_measure (Measurable.of_discrete (f := f)).aestronglyMeasurable
      (measurable_add_const 1).aemeasurable]
  change Integrable (fun n ↦ f (n + 1)) (geometricMeasure (toUnitInterval p)) ↔ _
  rw [integrable_geometricMeasure_iff hq, coe_toUnitInterval_of_isServiceRate hp]

/-- First-moment integrability `E[X] < ∞` for `X ~ geomServiceMeasure p`. -/
theorem integrable_natCast_geomServiceMeasure {p : ℝ} (hp : IsServiceRate p) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (geomServiceMeasure p) := by
  let _ := hp
  rw [geomServiceMeasure_def,
    integrable_map_measure (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable
      (measurable_add_const 1).aemeasurable]
  have hfun : ((fun n : ℕ ↦ (n : ℝ)) ∘ fun n : ℕ ↦ n + 1) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [hfun]
  exact TauCeti.Probability.integrable_cast_geometricMeasure.add (integrable_const 1)

private lemma integral_cast_geometricMeasure {q : unitInterval} :
    ∫ n, (n : ℝ) ∂(geometricMeasure q) = (1 - (q : ℝ)) / (q : ℝ) := by
  have h1 := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := q)
  have hmap : ∫ x : ℝ, x ∂((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) =
      ∫ n : ℕ, (n : ℝ) ∂(geometricMeasure q) :=
    integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      (continuous_id.aestronglyMeasurable)
  exact hmap.symm.trans h1

/-- Mean `E[X] = 1 / p` of `X ~ geomServiceMeasure p` for `p ∈ (0, 1]`. -/
theorem integral_natCast_geomServiceMeasure {p : ℝ} (hp : IsServiceRate p) :
    ∫ n, (n : ℝ) ∂(geomServiceMeasure p) = 1 / p := by
  let q := toUnitInterval p
  have hcast : ∫ n, (n : ℝ) ∂(geometricMeasure q) = (1 - p) / p := by
    simpa [q, coe_toUnitInterval_of_isServiceRate hp] using integral_cast_geometricMeasure (q := q)
  rw [geomServiceMeasure_def,
    integral_map (measurable_add_const 1).aemeasurable
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable]
  have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 1 := by
    ext n
    push_cast
    rfl
  simp only [hfun]
  rw [integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    hcast, integral_const]
  have hp0 : p ≠ 0 := hp.ne_zero
  simp only [probReal_univ, one_smul]
  field_simp
  ring

private lemma integrable_sq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (geometricMeasure p) := by
  have hp0 : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hmem : MemLp id 2 ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one p hp]
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hp0 p.2.2
    exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  have hint_map : Integrable (fun x : ℝ ↦ x ^ 2)
      ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := hmem.integrable_sq
  exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
    (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp hint_map

/-- Second-moment integrability `E[X^2] < ∞` for `X ~ geomServiceMeasure p`. -/
theorem integrable_sq_geomServiceMeasure {p : ℝ} (hp : IsServiceRate p) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (geomServiceMeasure p) := by
  have hq : toUnitInterval p ≠ 0 := toUnitInterval_ne_zero hp
  rw [geomServiceMeasure_def,
    integrable_map_measure
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable
      (measurable_add_const 1).aemeasurable]
  have hfun : ((fun n : ℕ ↦ (n : ℝ) ^ 2) ∘ fun n : ℕ ↦ n + 1) =
      fun n : ℕ ↦ (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by
    ext n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  rw [hfun]
  exact ((integrable_sq_geometricMeasure hq).add
    (TauCeti.Probability.integrable_cast_geometricMeasure.const_mul 2)).add (integrable_const 1)

/-- Second moment `E[X^2] = (2 - p) / p^2` of `X ~ geomServiceMeasure p` for `p ∈ (0, 1]`. -/
theorem integral_sq_geomServiceMeasure {p : ℝ} (hp : IsServiceRate p) :
    ∫ n, (n : ℝ) ^ 2 ∂(geomServiceMeasure p) = (2 - p) / p ^ 2 := by
  let q := toUnitInterval p
  have hq : q ≠ 0 := toUnitInterval_ne_zero hp
  have hp0 : 0 < (q : ℝ) := by simpa [q, coe_toUnitInterval_of_isServiceRate hp] using hp.pos
  have hmem : MemLp id 2 ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) := by
    rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one q hq]
    let _ := TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hp0 q.2.2
    exact TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  have hvar := TauCeti.Probability.variance_id_map_cast_geometricMeasure (p := q)
  rw [variance_eq_sub hmem] at hvar
  have hmean := TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := q)
  have hsq_map : ∫ x : ℝ, x ^ 2 ∂((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) =
      (1 - p) / p ^ 2 + ((1 - p) / p) ^ 2 := by
    have hv : (∫ x : ℝ, (id ^ 2) x ∂((geometricMeasure q).map (Nat.cast : ℕ → ℝ))) -
        (∫ x : ℝ, x ∂((geometricMeasure q).map (Nat.cast : ℕ → ℝ))) ^ 2 =
        (1 - (q : ℝ)) / (q : ℝ) ^ 2 := hvar
    simp only [Pi.pow_apply, id_eq, hmean, q, coe_toUnitInterval_of_isServiceRate hp] at hv
    linarith
  have hsq : ∫ n, (n : ℝ) ^ 2 ∂(geometricMeasure q) =
      (1 - p) / p ^ 2 + ((1 - p) / p) ^ 2 := by
    have hmap : ∫ x : ℝ, x ^ 2 ∂((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) =
        ∫ n : ℕ, (n : ℝ) ^ 2 ∂(geometricMeasure q) :=
      integral_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
        (continuous_pow 2).aestronglyMeasurable
    exact hmap.symm.trans hsq_map
  have hcast : ∫ n, (n : ℝ) ∂(geometricMeasure q) = (1 - p) / p := by
    simpa [q, coe_toUnitInterval_of_isServiceRate hp] using integral_cast_geometricMeasure (q := q)
  rw [geomServiceMeasure_def,
    integral_map (measurable_add_const 1).aemeasurable
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ) ^ 2)).aestronglyMeasurable]
  have hi2 := integrable_sq_geometricMeasure hq
  have hi1 := TauCeti.Probability.integrable_cast_geometricMeasure (p := q)
  have hi21 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2 + 2 * (n : ℝ)) (geometricMeasure q) :=
    hi2.add (hi1.const_mul 2)
  have hfun : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) =
      fun n : ℕ ↦ ((n : ℝ) ^ 2 + 2 * (n : ℝ)) + 1 := by
    ext n
    push_cast
    ring
  simp only [hfun]
  rw [integral_add hi21 (integrable_const 1), integral_add hi2 (hi1.const_mul 2),
    integral_const_mul, integral_const, hsq, hcast]
  have hp_ne : p ≠ 0 := hp.ne_zero
  simp only [probReal_univ, one_smul]
  field_simp
  ring

/-- Canonical sample space `(ℕ → ℕ) × (ℕ → ℕ)` carrying the sequence of controller request service
times `ω.1` and sampler status-update service times `ω.2`. -/
abbrev ServiceOmega : Type := (ℕ → ℕ) × (ℕ → ℕ)

/-- Product probability measure on `ServiceOmega` under which request service times are i.i.d.
`geomServiceMeasure γ`, status-update service times are i.i.d. `geomServiceMeasure μ`, and the two
channels are mutually independent. -/
noncomputable def serviceProb (μ γ : ℝ) : Measure ServiceOmega :=
  (Measure.infinitePi fun _ : ℕ ↦ geomServiceMeasure γ).prod
    (Measure.infinitePi fun _ : ℕ ↦ geomServiceMeasure μ)

theorem serviceProb_def (μ γ : ℝ) :
    serviceProb μ γ =
      (Measure.infinitePi fun _ : ℕ ↦ geomServiceMeasure γ).prod
        (Measure.infinitePi fun _ : ℕ ↦ geomServiceMeasure μ) := by
  rfl

/-- `serviceProb μ γ` is a probability measure on `ServiceOmega`. -/
instance isProbabilityMeasure_serviceProb (μ γ : ℝ) :
    IsProbabilityMeasure (serviceProb μ γ) := by
  rw [serviceProb_def]
  infer_instance

/-- Service time `X_i` (in slots) of the `i`-th request packet at the controller server. -/
def reqServ (i : ℕ) (ω : ServiceOmega) : ℕ :=
  ω.1 i

theorem reqServ_def (i : ℕ) (ω : ServiceOmega) : reqServ i ω = ω.1 i := by
  rfl

@[simp]
theorem reqServ_mk (i : ℕ) (x y : ℕ → ℕ) : reqServ i (x, y) = x i := by
  rfl

/-- Service time `Y_i` (in slots) of the `i`-th status update packet at the sampler server. -/
def updServ (i : ℕ) (ω : ServiceOmega) : ℕ :=
  ω.2 i

theorem updServ_def (i : ℕ) (ω : ServiceOmega) : updServ i ω = ω.2 i := by
  rfl

@[simp]
theorem updServ_mk (i : ℕ) (x y : ℕ → ℕ) : updServ i (x, y) = y i := by
  rfl

/-- Measurability of the `i`-th request service time coordinate `reqServ i`. -/
theorem measurable_reqServ (i : ℕ) : Measurable (reqServ i) := by
  exact (measurable_pi_apply i).comp measurable_fst

/-- Measurability of the `i`-th status-update service time coordinate `updServ i`. -/
theorem measurable_updServ (i : ℕ) : Measurable (updServ i) := by
  exact (measurable_pi_apply i).comp measurable_snd

/-- Marginal law of `reqServ i` under `serviceProb μ γ`. -/
theorem map_reqServ_serviceProb (μ γ : ℝ) (i : ℕ) :
    (serviceProb μ γ).map (reqServ i) = geomServiceMeasure γ := by
  have hcomp : reqServ i = (fun x : ℕ → ℕ ↦ x i) ∘ Prod.fst := by rfl
  rw [serviceProb_def, hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst,
    ← Measure.fst, Measure.fst_prod, Measure.infinitePi_map_eval]

/-- Marginal law of `updServ i` under `serviceProb μ γ`. -/
theorem map_updServ_serviceProb (μ γ : ℝ) (i : ℕ) :
    (serviceProb μ γ).map (updServ i) = geomServiceMeasure μ := by
  have hcomp : updServ i = (fun y : ℕ → ℕ ↦ y i) ∘ Prod.snd := by rfl
  rw [serviceProb_def, hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd,
    ← Measure.snd, Measure.snd_prod, Measure.infinitePi_map_eval]

/-- Almost surely under `serviceProb μ γ`, every request service time `reqServ k ω` is at least
`1` slot. -/
theorem ae_one_le_reqServ (μ γ : ℝ) :
    ∀ᵐ ω ∂(serviceProb μ γ), ∀ k, 1 ≤ reqServ k ω := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have hset : {ω : ServiceOmega | ¬ 1 ≤ reqServ k ω} = reqServ k ⁻¹' ({0} : Set ℕ) := by
    ext ω
    simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hset, ← Measure.map_apply (measurable_reqServ k) (MeasurableSet.singleton 0),
    map_reqServ_serviceProb, geomServiceMeasure_zero_singleton]

/-- Almost surely under `serviceProb μ γ`, every status-update service time `updServ k ω` is at
least `1` slot. -/
theorem ae_one_le_updServ (μ γ : ℝ) :
    ∀ᵐ ω ∂(serviceProb μ γ), ∀ k, 1 ≤ updServ k ω := by
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  have hset : {ω : ServiceOmega | ¬ 1 ≤ updServ k ω} = updServ k ⁻¹' ({0} : Set ℕ) := by
    ext ω
    simp only [Set.mem_ofPred, Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [hset, ← Measure.map_apply (measurable_updServ k) (MeasurableSet.singleton 0),
    map_updServ_serviceProb, geomServiceMeasure_zero_singleton]

/-- Joint product law of `(reqServ i, updServ j)` under `serviceProb μ γ` for any `i, j : ℕ`. -/
theorem map_reqServ_updServ_serviceProb (μ γ : ℝ) (i j : ℕ) :
    (serviceProb μ γ).map (fun ω ↦ (reqServ i ω, updServ j ω)) =
      (geomServiceMeasure γ).prod (geomServiceMeasure μ) := by
  have hfg : (fun ω : ServiceOmega ↦ (reqServ i ω, updServ j ω)) =
      Prod.map (fun x : ℕ → ℕ ↦ x i) (fun y : ℕ → ℕ ↦ y j) := by rfl
  rw [serviceProb_def, hfg, ← Measure.map_prod_map _ _ (measurable_pi_apply i)
      (measurable_pi_apply j), Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- Joint 3-tuple law of `(reqServ i, updServ j, updServ i)` for distinct indices `i ≠ j`. -/
theorem map_reqServ_updServ_pair_serviceProb (μ γ : ℝ) {i j : ℕ} (hij : i ≠ j) :
    (serviceProb μ γ).map (fun ω ↦ (reqServ i ω, updServ j ω, updServ i ω)) =
      (geomServiceMeasure γ).prod ((geomServiceMeasure μ).prod (geomServiceMeasure μ)) := by
  have hfg : (fun ω : ServiceOmega ↦ (reqServ i ω, updServ j ω, updServ i ω)) =
      Prod.map (fun x : ℕ → ℕ ↦ x i) (fun y : ℕ → ℕ ↦ (y j, y i)) := by rfl
  have hm2 : Measurable (fun y : ℕ → ℕ ↦ (y j, y i)) :=
    (measurable_pi_apply j).prodMk (measurable_pi_apply i)
  rw [serviceProb_def, hfg, ← Measure.map_prod_map _ _ (measurable_pi_apply i) hm2,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval_prod hij.symm]

private lemma infinitePi_map_eval_triple {P : ℕ → Measure ℕ} [∀ n, IsProbabilityMeasure (P n)]
    {j k m : ℕ} (hjk : j ≠ k) (hkm : k ≠ m) (hjm : j ≠ m) :
    (Measure.infinitePi P).map (fun y : ℕ → ℕ ↦ (y j, y k, y m)) =
      (P j).prod ((P k).prod (P m)) := by
  let S : Set ℕ := {j}
  let T : Set ℕ := {k, m}
  have hST : Disjoint S T := by
    simp [S, T, hjk, hjm]
  have hφ : Measurable (fun u : S → ℕ ↦ u ⟨j, Set.mem_singleton j⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun v : T → ℕ ↦
      (v ⟨k, Set.mem_insert k {m}⟩, v ⟨m, Set.mem_insert_of_mem k (Set.mem_singleton m)⟩)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind : IndepFun (fun y : ℕ → ℕ ↦ y j) (fun y : ℕ → ℕ ↦ (y k, y m))
      (Measure.infinitePi P) :=
    (TauCeti.Probability.indepFun_domRestrict_infinitePi P hST).comp hφ hψ
  rw [hind.map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
    ((measurable_pi_apply k).prodMk (measurable_pi_apply m)).aemeasurable,
    Measure.infinitePi_map_eval, Measure.infinitePi_map_eval_prod hkm]

/-- Joint 5-tuple product law of `(reqServ a, reqServ b, updServ j, updServ k, updServ m)` for
distinct request indices `a ≠ b` and pairwise distinct update indices `j, k, m`. -/
theorem map_reqServ_pair_updServ_triple_serviceProb (μ γ : ℝ) {a b j k m : ℕ}
    (hab : a ≠ b) (hjk : j ≠ k) (hkm : k ≠ m) (hjm : j ≠ m) :
    (serviceProb μ γ).map
        (fun ω ↦ (reqServ a ω, reqServ b ω, updServ j ω, updServ k ω, updServ m ω)) =
      (geomServiceMeasure γ).prod
        ((geomServiceMeasure γ).prod
          ((geomServiceMeasure μ).prod
            ((geomServiceMeasure μ).prod (geomServiceMeasure μ)))) := by
  have hcomp : (fun ω : ServiceOmega ↦
        (reqServ a ω, reqServ b ω, updServ j ω, updServ k ω, updServ m ω)) =
      (MeasurableEquiv.prodAssoc : (ℕ × ℕ) × (ℕ × ℕ × ℕ) ≃ᵐ ℕ × ℕ × ℕ × ℕ × ℕ) ∘
        Prod.map (fun x : ℕ → ℕ ↦ (x a, x b)) (fun y : ℕ → ℕ ↦ (y j, y k, y m)) := by rfl
  have hmX : Measurable (fun x : ℕ → ℕ ↦ (x a, x b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have hmY : Measurable (fun y : ℕ → ℕ ↦ (y j, y k, y m)) :=
    (measurable_pi_apply j).prodMk ((measurable_pi_apply k).prodMk (measurable_pi_apply m))
  rw [serviceProb_def, hcomp,
    ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hmX.prodMap hmY),
    ← Measure.map_prod_map _ _ hmX hmY,
    Measure.infinitePi_map_eval_prod hab,
    infinitePi_map_eval_triple hjk hkm hjm,
    Measure.prodAssoc_prod]

/-- Expectation of `f (reqServ i ω)` under `serviceProb μ γ` reduces to `geomServiceMeasure γ`. -/
theorem integral_reqServ_serviceProb (μ γ : ℝ) (i : ℕ) (f : ℕ → ℝ) :
    ∫ ω, f (reqServ i ω) ∂(serviceProb μ γ) = ∫ x, f x ∂(geomServiceMeasure γ) := by
  rw [← map_reqServ_serviceProb μ γ i,
    integral_map (measurable_reqServ i).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable]

/-- Expectation of `f (updServ i ω)` under `serviceProb μ γ` reduces to `geomServiceMeasure μ`. -/
theorem integral_updServ_serviceProb (μ γ : ℝ) (i : ℕ) (f : ℕ → ℝ) :
    ∫ ω, f (updServ i ω) ∂(serviceProb μ γ) = ∫ y, f y ∂(geomServiceMeasure μ) := by
  rw [← map_updServ_serviceProb μ γ i,
    integral_map (measurable_updServ i).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable]

/-- Expectation of `f (reqServ i ω, updServ j ω)` under `serviceProb μ γ` reduces to the product
measure `(geomServiceMeasure γ).prod (geomServiceMeasure μ)`. -/
theorem integral_reqServ_updServ_serviceProb (μ γ : ℝ) (i j : ℕ) (f : ℕ × ℕ → ℝ) :
    ∫ ω, f (reqServ i ω, updServ j ω) ∂(serviceProb μ γ) =
      ∫ p, f p ∂((geomServiceMeasure γ).prod (geomServiceMeasure μ)) := by
  rw [← map_reqServ_updServ_serviceProb μ γ i j,
    integral_map ((measurable_reqServ i).prodMk (measurable_updServ j)).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable]

/-- Expectation of `f (reqServ i ω, updServ j ω, updServ i ω)` for `i ≠ j` reduces to the 3-fold
product measure. -/
theorem integral_reqServ_updServ_pair_serviceProb (μ γ : ℝ) {i j : ℕ} (hij : i ≠ j)
    (f : ℕ × ℕ × ℕ → ℝ) :
    ∫ ω, f (reqServ i ω, updServ j ω, updServ i ω) ∂(serviceProb μ γ) =
      ∫ p, f p ∂((geomServiceMeasure γ).prod
        ((geomServiceMeasure μ).prod (geomServiceMeasure μ))) := by
  rw [← map_reqServ_updServ_pair_serviceProb μ γ hij,
    integral_map ((measurable_reqServ i).prodMk
      ((measurable_updServ j).prodMk (measurable_updServ i))).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable]

/-- Expectation of `f (reqServ a ω, reqServ b ω, updServ j ω, updServ k ω, updServ m ω)` for
`a ≠ b` and pairwise distinct `j, k, m` reduces to the 5-fold product measure. -/
theorem integral_reqServ_pair_updServ_triple_serviceProb (μ γ : ℝ) {a b j k m : ℕ}
    (hab : a ≠ b) (hjk : j ≠ k) (hkm : k ≠ m) (hjm : j ≠ m)
    (f : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ) :
    ∫ ω, f (reqServ a ω, reqServ b ω, updServ j ω, updServ k ω, updServ m ω)
        ∂(serviceProb μ γ) =
      ∫ p, f p ∂((geomServiceMeasure γ).prod
        ((geomServiceMeasure γ).prod
          ((geomServiceMeasure μ).prod
            ((geomServiceMeasure μ).prod (geomServiceMeasure μ))))) := by
  have hm : Measurable
      (fun ω : ServiceOmega ↦
        (reqServ a ω, reqServ b ω, updServ j ω, updServ k ω, updServ m ω)) :=
    (measurable_reqServ a).prodMk ((measurable_reqServ b).prodMk
      ((measurable_updServ j).prodMk ((measurable_updServ k).prodMk (measurable_updServ m))))
  rw [← map_reqServ_pair_updServ_triple_serviceProb μ γ hab hjk hkm hjm,
    integral_map hm.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable]

/-! ### Section 3: Age-Clipping Operator (`ageLimit`) -/

/-- Bounded age-increment operator `[ξ]^barΔ = min (ξ + 1) barΔ` capping incremented age values at
the finite AoI truncation bound `barΔ`. -/
def ageLimit (barΔ ξ : ℕ) : ℕ :=
  min (ξ + 1) barΔ

theorem ageLimit_def (barΔ ξ : ℕ) : ageLimit barΔ ξ = min (ξ + 1) barΔ := by
  rfl

@[simp]
theorem ageLimit_zero_left (ξ : ℕ) : ageLimit 0 ξ = 0 := by
  simp [ageLimit_def]

@[simp]
theorem ageLimit_self (barΔ : ℕ) : ageLimit barΔ barΔ = barΔ := by
  simp [ageLimit_def]

theorem ageLimit_of_lt {barΔ ξ : ℕ} (h : ξ < barΔ) : ageLimit barΔ ξ = ξ + 1 := by
  rw [ageLimit_def]
  exact min_eq_left h

theorem ageLimit_of_le {barΔ ξ : ℕ} (h : barΔ ≤ ξ) : ageLimit barΔ ξ = barΔ := by
  rw [ageLimit_def]
  exact min_eq_right (by omega)

/-- Evaluating `ageLimit barΔ 0` gives `1` whenever `1 ≤ barΔ`. -/
theorem ageLimit_zero_right {barΔ : ℕ} (h : 1 ≤ barΔ) : ageLimit barΔ 0 = 1 :=
  ageLimit_of_lt h

/-- `ageLimit barΔ ξ` lies in `{1, ..., barΔ}` whenever `1 ≤ barΔ`. -/
theorem one_le_ageLimit {barΔ : ℕ} (h : 1 ≤ barΔ) (ξ : ℕ) : 1 ≤ ageLimit barΔ ξ := by
  rw [ageLimit_def]
  exact le_min (Nat.le_add_left 1 ξ) h

/-- Upper bound `ageLimit barΔ ξ ≤ barΔ`. -/
theorem ageLimit_le (barΔ ξ : ℕ) : ageLimit barΔ ξ ≤ barΔ := by
  rw [ageLimit_def]
  exact min_le_right _ _

/-- Monotonicity of `ξ ↦ ageLimit barΔ ξ`. -/
theorem monotone_ageLimit (barΔ : ℕ) : Monotone (ageLimit barΔ) := by
  intro ξ₁ ξ₂ hξ
  rw [ageLimit_def, ageLimit_def]
  exact min_le_min_right barΔ (Nat.add_le_add_right hξ 1)

end Papers.arxiv_2208_06177
