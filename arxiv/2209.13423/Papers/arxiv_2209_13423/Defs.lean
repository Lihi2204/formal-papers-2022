module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianluca De Marco, Dariusz R. Kowalski,
   Grzegorz Stachowiak, "Deterministic non-adaptive contention resolution on a shared channel",
   arXiv:2209.13423 (v2), https://arxiv.org/abs/2209.13423v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Shared Channel Contention Resolution Model

This module formalizes the multiple-access shared channel model with asynchronous start and
no global clock from Section 1.1 (`\subsection{The Model}`) of De Marco,
Kowalski, and Stachowiak (`arXiv:2209.13423v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_13423.Schedule`: deterministic non-adaptive transmission schedules
  `Fin N → ℕ → Bool`.
* `Papers.arxiv_2209_13423.WakeUpPattern`: adversarial wake-up patterns consisting of a finite
  subset of activated stations `active : Finset (Fin N)` and activation times
  `wakeTime : Fin N → ℕ`.
* `Papers.arxiv_2209_13423.WakeUpPattern.localRound`,
  `Papers.arxiv_2209_13423.WakeUpPattern.shift`: 1-indexed local clock round and global time
  translation of a wake-up pattern.
* `Papers.arxiv_2209_13423.isActiveNoAck`, `Papers.arxiv_2209_13423.transmitsNoAck`,
  `Papers.arxiv_2209_13423.transmittingNoAck`, `Papers.arxiv_2209_13423.succeedsAtNoAck`,
  `Papers.arxiv_2209_13423.succeedsWithinNoAck`, `Papers.arxiv_2209_13423.resolvesWithinNoAck`,
  `Papers.arxiv_2209_13423.IsContentionResolutionNoAck`: execution semantics and worst-case
  latency guarantees without acknowledgments (`no-ack`).
* `Papers.arxiv_2209_13423.succeededBeforeAck`, `Papers.arxiv_2209_13423.isActiveAck`,
  `Papers.arxiv_2209_13423.activeStationsAck`, `Papers.arxiv_2209_13423.transmitsAck`,
  `Papers.arxiv_2209_13423.transmittingAck`, `Papers.arxiv_2209_13423.succeedsAtAck`,
  `Papers.arxiv_2209_13423.succeedsWithinAck`, `Papers.arxiv_2209_13423.resolvesWithinAck`,
  `Papers.arxiv_2209_13423.IsContentionResolutionAck`: execution semantics and worst-case
  latency guarantees with acknowledgments (`ack`), where stations switch off immediately after
  their first successful transmission.
* `Papers.arxiv_2209_13423.IsContentionResolutionNoAck.isContentionResolutionAck`: every
  schedule resolving contention without acknowledgments also resolves contention within the same
  latency bound with acknowledgments.
* `Papers.arxiv_2209_13423.scheduledTransmissionCount`,
  `Papers.arxiv_2209_13423.channelUtilization`: per-station scheduled transmission count and
  channel utilization ratio `k / L`.
* `Papers.arxiv_2209_13423.exists_nontrivial_ack_separation_witness`: concrete non-vacuity
  witness on `N = 3, k = 2` separating acknowledgment-based and no-acknowledgment executions.

## Source correspondence

* Section 1.1 (`\subsection{The Model}`): `Schedule`, `WakeUpPattern`,
  `IsContentionResolutionNoAck`, `IsContentionResolutionAck`, `scheduledTransmissionCount`,
  `channelUtilization`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2209_13423

/-! ### Schedules, wake-up patterns, and local clocks -/

/-- A deterministic non-adaptive transmission schedule for `N` stations with IDs in `Fin N`:
`S v r` is `true` when station `v` transmits at round `r` (`r ≥ 1`) of its own local clock. -/
abbrev Schedule (N : ℕ) : Type := Fin N → ℕ → Bool

/-- An adversarial wake-up pattern for `N` stations, specifying the subset `active` of stations
that wake up during the execution and the global round `wakeTime v` at which each station `v`
becomes active and starts its local clock at round `1`. -/
@[ext]
structure WakeUpPattern (N : ℕ) where
  /-- The set of stations that become active during the execution. -/
  active : Finset (Fin N)
  /-- The activation time (in global reference rounds) of each station. -/
  wakeTime : Fin N → ℕ
  deriving DecidableEq

/-- The 1-indexed local clock round of station `v` at global reference round `t`. When
`W.wakeTime v ≤ t`, station `v` is in local round `t - W.wakeTime v + 1 ≥ 1`. -/
def WakeUpPattern.localRound {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : ℕ :=
  t - W.wakeTime v + 1

theorem WakeUpPattern.localRound_def {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    W.localRound v t = t - W.wakeTime v + 1 := by rfl

@[simp, grind =]
theorem WakeUpPattern.localRound_wakeTime {N : ℕ} (W : WakeUpPattern N) (v : Fin N) :
    W.localRound v (W.wakeTime v) = 1 := by
  simp [WakeUpPattern.localRound]

@[simp, grind =]
theorem WakeUpPattern.localRound_add {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (d : ℕ) :
    W.localRound v (W.wakeTime v + d) = d + 1 := by
  simp [WakeUpPattern.localRound]

/-- Every local clock round `W.localRound v t` is strictly positive. -/
theorem WakeUpPattern.localRound_pos {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    0 < W.localRound v t :=
  Nat.succ_pos _

/-- When `W.wakeTime v ≤ t`, bounding `W.localRound v t ≤ L` is equivalent to
`t + 1 ≤ W.wakeTime v + L`. -/
theorem WakeUpPattern.localRound_le_iff {N : ℕ} {W : WakeUpPattern N} {v : Fin N} {t L : ℕ}
    (h : W.wakeTime v ≤ t) :
    W.localRound v t ≤ L ↔ t + 1 ≤ W.wakeTime v + L := by
  rw [WakeUpPattern.localRound_def]
  omega

/-- Shift all station activation times in a wake-up pattern forward by `Δ` global rounds. -/
def WakeUpPattern.shift {N : ℕ} (W : WakeUpPattern N) (Δ : ℕ) : WakeUpPattern N where
  active := W.active
  wakeTime v := W.wakeTime v + Δ

theorem WakeUpPattern.shift_def {N : ℕ} (W : WakeUpPattern N) (Δ : ℕ) :
    W.shift Δ = ⟨W.active, fun v ↦ W.wakeTime v + Δ⟩ := by rfl

@[simp, grind =]
theorem WakeUpPattern.shift_active {N : ℕ} (W : WakeUpPattern N) (Δ : ℕ) :
    (W.shift Δ).active = W.active := by rfl

@[simp, grind =]
theorem WakeUpPattern.shift_wakeTime {N : ℕ} (W : WakeUpPattern N) (Δ : ℕ) (v : Fin N) :
    (W.shift Δ).wakeTime v = W.wakeTime v + Δ := by rfl

@[simp, grind =]
theorem WakeUpPattern.localRound_shift {N : ℕ} (W : WakeUpPattern N) (Δ : ℕ) (v : Fin N)
    (t : ℕ) :
    (W.shift Δ).localRound v (t + Δ) = W.localRound v t := by
  simp [WakeUpPattern.localRound, Nat.add_sub_add_right]

/-! ### No-acknowledgment (`no-ack`) execution semantics -/

/-- In the no-acknowledgment setting, a station `v` is active at global round `t` if and only if
it belongs to `W.active` and has woken up by round `t` (`W.wakeTime v ≤ t`). -/
def isActiveNoAck {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : Prop :=
  v ∈ W.active ∧ W.wakeTime v ≤ t

/-- Decidability of `isActiveNoAck`. -/
instance instDecidableIsActiveNoAck {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    Decidable (isActiveNoAck W v t) :=
  inferInstanceAs (Decidable (v ∈ W.active ∧ W.wakeTime v ≤ t))

theorem isActiveNoAck_def {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    isActiveNoAck W v t = (v ∈ W.active ∧ W.wakeTime v ≤ t) := by rfl

@[simp, grind =]
theorem isActiveNoAck_iff {N : ℕ} (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    isActiveNoAck W v t ↔ v ∈ W.active ∧ W.wakeTime v ≤ t := by rfl

/-- Shifting all wake-up times by `Δ` preserves `isActiveNoAck` at global round `t + Δ`. -/
theorem isActiveNoAck_shift {N : ℕ} (W : WakeUpPattern N) (Δ : ℕ) (v : Fin N) (t : ℕ) :
    isActiveNoAck (W.shift Δ) v (t + Δ) ↔ isActiveNoAck W v t := by
  simp [isActiveNoAck]

/-- In the no-acknowledgment setting, station `v` transmits at global round `t` if and only if it
is active at round `t` and its schedule `S v` specifies a transmission at its current local round
`W.localRound v t`. -/
def transmitsNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : Prop :=
  isActiveNoAck W v t ∧ S v (W.localRound v t) = true

/-- Decidability of `transmitsNoAck`. -/
instance instDecidableTransmitsNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) : Decidable (transmitsNoAck S W v t) :=
  inferInstanceAs (Decidable (isActiveNoAck W v t ∧ S v (W.localRound v t) = true))

theorem transmitsNoAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    transmitsNoAck S W v t = (isActiveNoAck W v t ∧ S v (W.localRound v t) = true) := by rfl

@[simp, grind =]
theorem transmitsNoAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    transmitsNoAck S W v t ↔
      (v ∈ W.active ∧ W.wakeTime v ≤ t) ∧ S v (W.localRound v t) = true := by rfl

/-- Shifting all wake-up times by `Δ` preserves `transmitsNoAck` at global round `t + Δ`. -/
theorem transmitsNoAck_shift {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (Δ : ℕ) (v : Fin N)
    (t : ℕ) :
    transmitsNoAck S (W.shift Δ) v (t + Δ) ↔ transmitsNoAck S W v t := by
  simp [transmitsNoAck]

/-- The finite set of stations transmitting at global round `t` in the no-acknowledgment setting. -/
def transmittingNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) : Finset (Fin N) :=
  W.active.filter fun v ↦ W.wakeTime v ≤ t ∧ S v (W.localRound v t) = true

theorem transmittingNoAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    transmittingNoAck S W t =
      W.active.filter fun v ↦ W.wakeTime v ≤ t ∧ S v (W.localRound v t) = true := by rfl

@[simp, grind =]
theorem mem_transmittingNoAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ)
    (v : Fin N) :
    v ∈ transmittingNoAck S W t ↔ transmitsNoAck S W v t := by
  simp [transmittingNoAck, transmitsNoAck, isActiveNoAck, and_assoc]

@[simp, grind =]
theorem transmittingNoAck_shift {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (Δ : ℕ) (t : ℕ) :
    transmittingNoAck S (W.shift Δ) (t + Δ) = transmittingNoAck S W t := by
  ext v
  simp

/-- Station `v` transmits successfully at global round `t` in the no-acknowledgment setting if and
only if `v` is the unique station transmitting at round `t`. -/
def succeedsAtNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : Prop :=
  transmittingNoAck S W t = {v}

/-- Decidability of `succeedsAtNoAck`. -/
instance instDecidableSucceedsAtNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) : Decidable (succeedsAtNoAck S W v t) :=
  inferInstanceAs (Decidable (transmittingNoAck S W t = {v}))

theorem succeedsAtNoAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    succeedsAtNoAck S W v t = (transmittingNoAck S W t = {v}) := by rfl

/-- In the no-acknowledgment setting, station `v` succeeds at round `t` if and only if `v`
transmits at round `t` and every other station `w ≠ v` remains silent at round `t`. -/
theorem succeedsAtNoAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    succeedsAtNoAck S W v t ↔
      transmitsNoAck S W v t ∧ ∀ w ≠ v, ¬ transmitsNoAck S W w t := by
  rw [succeedsAtNoAck_def, Finset.eq_singleton_iff_unique_mem, mem_transmittingNoAck_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw htw ↦ hw (h w (by simpa using htw)),
    fun h w htw ↦ by_contra fun hw ↦ h w hw (by simpa using htw)⟩

/-- At most one station can transmit successfully at any single round `t` in the no-acknowledgment
setting. -/
theorem succeedsAtNoAck_unique {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {v w : Fin N}
    {t : ℕ} (hv : succeedsAtNoAck S W v t) (hw : succeedsAtNoAck S W w t) : v = w := by
  rw [succeedsAtNoAck_def] at hv hw
  exact Finset.singleton_inj.mp (hv.symm.trans hw)

@[simp, grind =]
theorem succeedsAtNoAck_shift {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (Δ : ℕ) (v : Fin N)
    (t : ℕ) :
    succeedsAtNoAck S (W.shift Δ) v (t + Δ) ↔ succeedsAtNoAck S W v t := by
  simp [succeedsAtNoAck]

/-- Station `v` succeeds within latency `L` in the no-acknowledgment setting if it achieves a
successful transmission at some global round `t ≥ W.wakeTime v` within the first `L` rounds of its
local clock (`W.localRound v t ≤ L`). -/
def succeedsWithinNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (L : ℕ) :
    Prop :=
  ∃ t, W.wakeTime v ≤ t ∧ W.localRound v t ≤ L ∧ succeedsAtNoAck S W v t

theorem succeedsWithinNoAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (L : ℕ) :
    succeedsWithinNoAck S W v L =
      (∃ t, W.wakeTime v ≤ t ∧ W.localRound v t ≤ L ∧ succeedsAtNoAck S W v t) := by rfl

@[simp, grind =]
theorem succeedsWithinNoAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (L : ℕ) :
    succeedsWithinNoAck S W v L ↔
      ∃ t, W.wakeTime v ≤ t ∧ W.localRound v t ≤ L ∧ succeedsAtNoAck S W v t := by rfl

/-- Characterization of `succeedsWithinNoAck` in terms of elapsed rounds `d < L` since activation
of station `v`. -/
theorem succeedsWithinNoAck_iff_exists_lt {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (v : Fin N) (L : ℕ) :
    succeedsWithinNoAck S W v L ↔ ∃ d < L, succeedsAtNoAck S W v (W.wakeTime v + d) := by
  constructor
  · rintro ⟨t, hwt, hlr, hs⟩
    refine ⟨t - W.wakeTime v, ?_, ?_⟩
    · rw [WakeUpPattern.localRound_def] at hlr; omega
    · rwa [Nat.add_sub_of_le hwt]
  · rintro ⟨d, hd, hs⟩
    refine ⟨W.wakeTime v + d, Nat.le_add_right _ _, ?_, hs⟩
    rw [WakeUpPattern.localRound_add]; omega

/-- Decidability of `succeedsWithinNoAck`. -/
instance instDecidableSucceedsWithinNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (v : Fin N) (L : ℕ) : Decidable (succeedsWithinNoAck S W v L) :=
  decidable_of_iff (∃ d ∈ Finset.range L, succeedsAtNoAck S W v (W.wakeTime v + d)) <| by
    rw [succeedsWithinNoAck_iff_exists_lt]; simp

/-- Monotonicity of `succeedsWithinNoAck` in the latency bound `L`. -/
theorem succeedsWithinNoAck_mono {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {v : Fin N}
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (h : succeedsWithinNoAck S W v L₁) :
    succeedsWithinNoAck S W v L₂ := by
  rcases h with ⟨t, hwt, hlr, hs⟩
  exact ⟨t, hwt, hlr.trans hL, hs⟩

/-- Shifting all wake-up times by `Δ` preserves `succeedsWithinNoAck`. -/
theorem succeedsWithinNoAck_shift {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (Δ : ℕ)
    (v : Fin N) (L : ℕ) :
    succeedsWithinNoAck S (W.shift Δ) v L ↔ succeedsWithinNoAck S W v L := by
  rw [succeedsWithinNoAck_iff_exists_lt, succeedsWithinNoAck_iff_exists_lt]
  refine exists_congr fun d ↦ and_congr_right fun _ ↦ ?_
  have hEq : (W.shift Δ).wakeTime v + d = (W.wakeTime v + d) + Δ := by
    simp [Nat.add_right_comm]
  rw [hEq, succeedsAtNoAck_shift]

/-- Schedule `S` resolves wake-up pattern `W` within latency `L` in the no-acknowledgment setting
if every activated station `v ∈ W.active` succeeds within `L` local rounds from its activation. -/
def resolvesWithinNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (L : ℕ) : Prop :=
  ∀ v ∈ W.active, succeedsWithinNoAck S W v L

/-- Decidability of `resolvesWithinNoAck`. -/
instance instDecidableResolvesWithinNoAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (L : ℕ) : Decidable (resolvesWithinNoAck S W L) :=
  inferInstanceAs (Decidable (∀ v ∈ W.active, succeedsWithinNoAck S W v L))

theorem resolvesWithinNoAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (L : ℕ) :
    resolvesWithinNoAck S W L = (∀ v ∈ W.active, succeedsWithinNoAck S W v L) := by rfl

@[simp, grind =]
theorem resolvesWithinNoAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (L : ℕ) :
    resolvesWithinNoAck S W L ↔ ∀ v ∈ W.active, succeedsWithinNoAck S W v L := by rfl

/-- Monotonicity of `resolvesWithinNoAck` in the latency bound `L`. -/
theorem resolvesWithinNoAck_mono {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (h : resolvesWithinNoAck S W L₁) :
    resolvesWithinNoAck S W L₂ :=
  fun v hv ↦ succeedsWithinNoAck_mono hL (h v hv)

/-- Shifting all wake-up times by `Δ` preserves `resolvesWithinNoAck`. -/
theorem resolvesWithinNoAck_shift {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (Δ : ℕ)
    (L : ℕ) :
    resolvesWithinNoAck S (W.shift Δ) L ↔ resolvesWithinNoAck S W L := by
  simp only [resolvesWithinNoAck_def, WakeUpPattern.shift_active, succeedsWithinNoAck_shift]

/-- A schedule `S` solves the contention resolution problem without acknowledgments for contention
size `k` with maximum latency `L` if it resolves every wake-up pattern of at most `k` active
stations within `L` rounds of each station's activation. -/
def IsContentionResolutionNoAck {N : ℕ} (S : Schedule N) (k L : ℕ) : Prop :=
  ∀ W : WakeUpPattern N, W.active.card ≤ k → resolvesWithinNoAck S W L

theorem IsContentionResolutionNoAck_def {N : ℕ} (S : Schedule N) (k L : ℕ) :
    IsContentionResolutionNoAck S k L =
      (∀ W : WakeUpPattern N, W.active.card ≤ k → resolvesWithinNoAck S W L) := by rfl

@[simp, grind =]
theorem isContentionResolutionNoAck_iff {N : ℕ} (S : Schedule N) (k L : ℕ) :
    IsContentionResolutionNoAck S k L ↔
      ∀ W : WakeUpPattern N, W.active.card ≤ k → resolvesWithinNoAck S W L := by rfl

/-! ### Acknowledgment (`ack`) execution semantics -/

/-- The finite set of stations that have already transmitted successfully strictly before global
round `t` in the acknowledgment setting (where a station switches off immediately after its first
successful transmission). -/
def succeededBeforeAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) : ℕ → Finset (Fin N)
  | 0 => ∅
  | t + 1 =>
    let tx := W.active.filter fun v ↦
      W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t ∧ S v (W.localRound v t) = true
    if tx.card = 1 then succeededBeforeAck S W t ∪ tx else succeededBeforeAck S W t

@[simp, grind =]
theorem succeededBeforeAck_zero {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) :
    succeededBeforeAck S W 0 = ∅ := by rfl

theorem succeededBeforeAck_succ {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    succeededBeforeAck S W (t + 1) =
      let tx := W.active.filter fun v ↦
        W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t ∧ S v (W.localRound v t) = true
      if tx.card = 1 then succeededBeforeAck S W t ∪ tx else succeededBeforeAck S W t := by rfl

/-- In the acknowledgment setting, a station `v` is active at global round `t` if and only if it
belongs to `W.active`, has woken up by round `t`, and has not already succeeded before round `t`. -/
def isActiveAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : Prop :=
  v ∈ W.active ∧ W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t

/-- Decidability of `isActiveAck`. -/
instance instDecidableIsActiveAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) : Decidable (isActiveAck S W v t) :=
  inferInstanceAs (Decidable (v ∈ W.active ∧ W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t))

theorem isActiveAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    isActiveAck S W v t =
      (v ∈ W.active ∧ W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t) := by rfl

@[simp, grind =]
theorem isActiveAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    isActiveAck S W v t ↔
      v ∈ W.active ∧ W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t := by rfl

/-- The finite set of stations currently active at global round `t` in the acknowledgment
setting. -/
def activeStationsAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) : Finset (Fin N) :=
  W.active.filter fun v ↦ isActiveAck S W v t

theorem activeStationsAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    activeStationsAck S W t = W.active.filter fun v ↦ isActiveAck S W v t := by rfl

@[simp, grind =]
theorem mem_activeStationsAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ)
    (v : Fin N) : v ∈ activeStationsAck S W t ↔ isActiveAck S W v t := by
  rw [activeStationsAck_def, Finset.mem_filter, and_iff_right_of_imp]
  intro h; exact ((isActiveAck_iff S W v t).mp h).1

/-- Every station in `activeStationsAck S W t` belongs to `W.active`. -/
theorem activeStationsAck_subset_active {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    activeStationsAck S W t ⊆ W.active := Finset.filter_subset _ _

/-- The number of stations active at round `t` is at most `W.active.card`. -/
theorem card_activeStationsAck_le {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    (activeStationsAck S W t).card ≤ W.active.card :=
  Finset.card_le_card (activeStationsAck_subset_active S W t)

/-- In the acknowledgment setting, station `v` transmits at global round `t` if and only if it is
still active at round `t` and its schedule `S v` specifies a transmission at its current local
round `W.localRound v t`. -/
def transmitsAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : Prop :=
  isActiveAck S W v t ∧ S v (W.localRound v t) = true

/-- Decidability of `transmitsAck`. -/
instance instDecidableTransmitsAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) : Decidable (transmitsAck S W v t) :=
  inferInstanceAs (Decidable (isActiveAck S W v t ∧ S v (W.localRound v t) = true))

theorem transmitsAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    transmitsAck S W v t = (isActiveAck S W v t ∧ S v (W.localRound v t) = true) := by rfl

@[simp, grind =]
theorem transmitsAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    transmitsAck S W v t ↔
      (v ∈ W.active ∧ W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t) ∧
        S v (W.localRound v t) = true := by rfl

/-- Every transmission in the acknowledgment setting is also a transmission in the
no-acknowledgment setting. -/
theorem transmitsNoAck_of_transmitsAck {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {v : Fin N}
    {t : ℕ} (h : transmitsAck S W v t) : transmitsNoAck S W v t := by
  rw [transmitsAck_iff] at h
  rw [transmitsNoAck_iff]
  exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-- The finite set of stations transmitting at global round `t` in the acknowledgment setting. -/
def transmittingAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) : Finset (Fin N) :=
  W.active.filter fun v ↦
    W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t ∧ S v (W.localRound v t) = true

theorem transmittingAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    transmittingAck S W t =
      W.active.filter fun v ↦
        W.wakeTime v ≤ t ∧ v ∉ succeededBeforeAck S W t ∧ S v (W.localRound v t) = true := by rfl

@[simp, grind =]
theorem mem_transmittingAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ)
    (v : Fin N) :
    v ∈ transmittingAck S W t ↔ transmitsAck S W v t := by
  simp [transmittingAck, transmitsAck, isActiveAck, and_assoc]

/-- Station `v` transmits successfully at global round `t` in the acknowledgment setting if and
only if `v` is the unique station transmitting at round `t`. -/
def succeedsAtAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) : Prop :=
  transmittingAck S W t = {v}

/-- Decidability of `succeedsAtAck`. -/
instance instDecidableSucceedsAtAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) : Decidable (succeedsAtAck S W v t) :=
  inferInstanceAs (Decidable (transmittingAck S W t = {v}))

theorem succeedsAtAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    succeedsAtAck S W v t = (transmittingAck S W t = {v}) := by rfl

/-- In the acknowledgment setting, station `v` succeeds at round `t` if and only if `v` transmits
at round `t` and every other station `w ≠ v` does not transmit at round `t`. -/
theorem succeedsAtAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (t : ℕ) :
    succeedsAtAck S W v t ↔
      transmitsAck S W v t ∧ ∀ w ≠ v, ¬ transmitsAck S W w t := by
  rw [succeedsAtAck_def, Finset.eq_singleton_iff_unique_mem, mem_transmittingAck_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw htw ↦ hw (h w (by simpa using htw)),
    fun h w htw ↦ by_contra fun hw ↦ h w hw (by simpa using htw)⟩

/-- At most one station can transmit successfully at any single round `t` in the acknowledgment
setting. -/
theorem succeedsAtAck_unique {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {v w : Fin N}
    {t : ℕ} (hv : succeedsAtAck S W v t) (hw : succeedsAtAck S W w t) : v = w := by
  rw [succeedsAtAck_def] at hv hw
  exact Finset.singleton_inj.mp (hv.symm.trans hw)

/-- Step characterization of membership in `succeededBeforeAck S W (t + 1)`. -/
theorem mem_succeededBeforeAck_succ_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (v : Fin N) (t : ℕ) :
    v ∈ succeededBeforeAck S W (t + 1) ↔
      v ∈ succeededBeforeAck S W t ∨ succeedsAtAck S W v t := by
  change v ∈ (if (transmittingAck S W t).card = 1 then
      succeededBeforeAck S W t ∪ transmittingAck S W t else succeededBeforeAck S W t) ↔ _
  split_ifs with hcard
  · rw [Finset.mem_union]
    rcases Finset.card_eq_one.mp hcard with ⟨u, hu⟩
    rw [succeedsAtAck_def, hu, Finset.mem_singleton, Finset.singleton_inj, eq_comm]
  · refine ⟨Or.inl, fun h ↦ h.elim id fun hs ↦ ?_⟩
    rw [succeedsAtAck_def] at hs
    exact False.elim (hcard (by simp [hs]))

/-- A station belongs to `succeededBeforeAck S W t` if and only if it has transmitted successfully
at some earlier round `t' < t`. -/
@[simp, grind =]
theorem mem_succeededBeforeAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N)
    (t : ℕ) :
    v ∈ succeededBeforeAck S W t ↔ ∃ t' < t, succeedsAtAck S W v t' := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [mem_succeededBeforeAck_succ_iff, ih]
    constructor
    · rintro (⟨t', ht', hs⟩ | hs)
      · exact ⟨t', Nat.lt_succ_of_lt ht', hs⟩
      · exact ⟨t, Nat.lt_succ_self t, hs⟩
    · rintro ⟨t', ht', hs⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
      · exact Or.inl ⟨t', hlt, hs⟩
      · exact Or.inr hs

/-- If a station `v` is active at round `t` in the acknowledgment setting and was already activated
by round `t₀ ≤ t`, then `v` was also active at round `t₀`. -/
theorem mem_activeStationsAck_of_le {N : ℕ} {S : Schedule N} {W : WakeUpPattern N}
    {t₀ t : ℕ} {v : Fin N} (ht : t₀ ≤ t) (hv : v ∈ activeStationsAck S W t)
    (hwt : W.wakeTime v ≤ t₀) : v ∈ activeStationsAck S W t₀ := by
  rw [mem_activeStationsAck_iff, isActiveAck_iff] at hv ⊢
  refine ⟨hv.1, hwt, fun hmem ↦ hv.2.2 ?_⟩
  rcases (mem_succeededBeforeAck_iff S W v t₀).mp hmem with ⟨t', ht', hs⟩
  exact (mem_succeededBeforeAck_iff S W v t).mpr ⟨t', lt_of_lt_of_le ht' ht, hs⟩

/-- Once a station succeeds at round `t₁` in the acknowledgment setting, it switches off and is no
longer active at any later round `t₂ > t₁`. -/
theorem not_isActiveAck_of_lt_of_succeedsAtAck {N : ℕ} {S : Schedule N} {W : WakeUpPattern N}
    {v : Fin N} {t₁ t₂ : ℕ} (hs : succeedsAtAck S W v t₁) (hlt : t₁ < t₂) :
    ¬ isActiveAck S W v t₂ := by
  rw [isActiveAck_iff, mem_succeededBeforeAck_iff]
  rintro ⟨_, _, hnot⟩
  exact hnot ⟨t₁, hlt, hs⟩

/-- In the acknowledgment setting, each station can succeed at most once across the entire
execution. -/
theorem succeedsAtAck_time_unique {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {v : Fin N}
    {t₁ t₂ : ℕ} (h₁ : succeedsAtAck S W v t₁) (h₂ : succeedsAtAck S W v t₂) :
    t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · have hact : isActiveAck S W v t₂ := ((succeedsAtAck_iff S W v t₂).mp h₂).1.1
    exact False.elim (not_isActiveAck_of_lt_of_succeedsAtAck h₁ hlt hact)
  · rfl
  · have hact : isActiveAck S W v t₁ := ((succeedsAtAck_iff S W v t₁).mp h₁).1.1
    exact False.elim (not_isActiveAck_of_lt_of_succeedsAtAck h₂ hgt hact)

/-- Every station in `succeededBeforeAck S W t` is an activated station in `W.active`. -/
theorem succeededBeforeAck_subset_active {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    succeededBeforeAck S W t ⊆ W.active := by
  intro v hv
  rcases (mem_succeededBeforeAck_iff S W v t).mp hv with ⟨t', _, hs⟩
  exact ((succeedsAtAck_iff S W v t').mp hs).1.1.1

/-- The number of stations that have succeeded before round `t` is at most `W.active.card`. -/
theorem card_succeededBeforeAck_le {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (t : ℕ) :
    (succeededBeforeAck S W t).card ≤ W.active.card :=
  Finset.card_le_card (succeededBeforeAck_subset_active S W t)

/-- Across any finite set `s` of global rounds, the number of rounds in `s` at which some station
succeeds in the acknowledgment setting is at most `W.active.card`. -/
theorem card_filter_exists_succeedsAtAck_le {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (s : Finset ℕ) :
    (s.filter fun t ↦ ∃ v, succeedsAtAck S W v t).card ≤ W.active.card := by
  have hsub :
      (s.filter fun t ↦ ∃ v, succeedsAtAck S W v t) ⊆
        W.active.biUnion fun v ↦ s.filter fun t ↦ succeedsAtAck S W v t := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rcases ht with ⟨hts, v, hsv⟩
    rw [Finset.mem_biUnion]
    have hv : v ∈ W.active := ((succeedsAtAck_iff S W v t).mp hsv).1.1.1
    exact ⟨v, hv, Finset.mem_filter.mpr ⟨hts, hsv⟩⟩
  calc
    (s.filter fun t ↦ ∃ v, succeedsAtAck S W v t).card
        ≤ (W.active.biUnion fun v ↦ s.filter fun t ↦ succeedsAtAck S W v t).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ W.active, (s.filter fun t ↦ succeedsAtAck S W v t).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ W.active, 1 := by
      refine Finset.sum_le_sum fun v _ ↦ Finset.card_le_one.mpr ?_
      intro t₁ ht₁ t₂ ht₂
      exact succeedsAtAck_time_unique (Finset.mem_filter.mp ht₁).2 (Finset.mem_filter.mp ht₂).2
    _ = W.active.card := by simp

/-- If no station has succeeded strictly before round `t`, then transmission at round `t` in the
acknowledgment setting coincides with transmission in the no-acknowledgment setting. -/
theorem transmitsAck_iff_transmitsNoAck_of_no_prior_success {N : ℕ} {S : Schedule N}
    {W : WakeUpPattern N} {v : Fin N} {t : ℕ}
    (h : ∀ t' < t, ∀ u, ¬ succeedsAtAck S W u t') :
    transmitsAck S W v t ↔ transmitsNoAck S W v t := by
  have hnot : v ∉ succeededBeforeAck S W t := by
    rw [mem_succeededBeforeAck_iff]
    rintro ⟨t', ht', hs⟩
    exact h t' ht' v hs
  simp [transmitsAck_iff, transmitsNoAck_iff, hnot]

/-- If no station has succeeded strictly before round `t`, then successful transmission at round
`t` in the acknowledgment setting coincides with successful transmission in the no-acknowledgment
setting. -/
theorem succeedsAtAck_iff_succeedsAtNoAck_of_no_prior_success {N : ℕ} {S : Schedule N}
    {W : WakeUpPattern N} {v : Fin N} {t : ℕ}
    (h : ∀ t' < t, ∀ u, ¬ succeedsAtAck S W u t') :
    succeedsAtAck S W v t ↔ succeedsAtNoAck S W v t := by
  rw [succeedsAtAck_iff, succeedsAtNoAck_iff,
    transmitsAck_iff_transmitsNoAck_of_no_prior_success h]
  refine and_congr_right fun _ ↦ forall_congr' fun w ↦ imp_congr_right fun _ ↦ not_congr ?_
  exact transmitsAck_iff_transmitsNoAck_of_no_prior_success h

/-- Station `v` succeeds within latency `L` in the acknowledgment setting if it achieves a
successful transmission at some global round `t ≥ W.wakeTime v` within the first `L` rounds of its
local clock (`W.localRound v t ≤ L`). -/
def succeedsWithinAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (L : ℕ) : Prop :=
  ∃ t, W.wakeTime v ≤ t ∧ W.localRound v t ≤ L ∧ succeedsAtAck S W v t

theorem succeedsWithinAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (L : ℕ) :
    succeedsWithinAck S W v L =
      (∃ t, W.wakeTime v ≤ t ∧ W.localRound v t ≤ L ∧ succeedsAtAck S W v t) := by rfl

@[simp, grind =]
theorem succeedsWithinAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (v : Fin N) (L : ℕ) :
    succeedsWithinAck S W v L ↔
      ∃ t, W.wakeTime v ≤ t ∧ W.localRound v t ≤ L ∧ succeedsAtAck S W v t := by rfl

/-- Characterization of `succeedsWithinAck` in terms of elapsed rounds `d < L` since activation of
station `v`. -/
theorem succeedsWithinAck_iff_exists_lt {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (v : Fin N) (L : ℕ) :
    succeedsWithinAck S W v L ↔ ∃ d < L, succeedsAtAck S W v (W.wakeTime v + d) := by
  constructor
  · rintro ⟨t, hwt, hlr, hs⟩
    refine ⟨t - W.wakeTime v, ?_, ?_⟩
    · rw [WakeUpPattern.localRound_def] at hlr; omega
    · rwa [Nat.add_sub_of_le hwt]
  · rintro ⟨d, hd, hs⟩
    refine ⟨W.wakeTime v + d, Nat.le_add_right _ _, ?_, hs⟩
    rw [WakeUpPattern.localRound_add]; omega

/-- Decidability of `succeedsWithinAck`. -/
instance instDecidableSucceedsWithinAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (v : Fin N) (L : ℕ) : Decidable (succeedsWithinAck S W v L) :=
  decidable_of_iff (∃ d ∈ Finset.range L, succeedsAtAck S W v (W.wakeTime v + d)) <| by
    rw [succeedsWithinAck_iff_exists_lt]; simp

/-- Monotonicity of `succeedsWithinAck` in the latency bound `L`. -/
theorem succeedsWithinAck_mono {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {v : Fin N}
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (h : succeedsWithinAck S W v L₁) :
    succeedsWithinAck S W v L₂ := by
  rcases h with ⟨t, hwt, hlr, hs⟩
  exact ⟨t, hwt, hlr.trans hL, hs⟩

/-- Schedule `S` resolves wake-up pattern `W` within latency `L` in the acknowledgment setting if
every activated station `v ∈ W.active` succeeds within `L` local rounds from its activation. -/
def resolvesWithinAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (L : ℕ) : Prop :=
  ∀ v ∈ W.active, succeedsWithinAck S W v L

/-- Decidability of `resolvesWithinAck`. -/
instance instDecidableResolvesWithinAck {N : ℕ} (S : Schedule N) (W : WakeUpPattern N)
    (L : ℕ) : Decidable (resolvesWithinAck S W L) :=
  inferInstanceAs (Decidable (∀ v ∈ W.active, succeedsWithinAck S W v L))

theorem resolvesWithinAck_def {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (L : ℕ) :
    resolvesWithinAck S W L = (∀ v ∈ W.active, succeedsWithinAck S W v L) := by rfl

@[simp, grind =]
theorem resolvesWithinAck_iff {N : ℕ} (S : Schedule N) (W : WakeUpPattern N) (L : ℕ) :
    resolvesWithinAck S W L ↔ ∀ v ∈ W.active, succeedsWithinAck S W v L := by rfl

/-- Monotonicity of `resolvesWithinAck` in the latency bound `L`. -/
theorem resolvesWithinAck_mono {N : ℕ} {S : Schedule N} {W : WakeUpPattern N} {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) (h : resolvesWithinAck S W L₁) :
    resolvesWithinAck S W L₂ :=
  fun v hv ↦ succeedsWithinAck_mono hL (h v hv)

/-- A schedule `S` solves the contention resolution problem with acknowledgments for contention
size `k` with maximum latency `L` if it resolves every wake-up pattern of at most `k` active
stations within `L` rounds of each station's activation. -/
def IsContentionResolutionAck {N : ℕ} (S : Schedule N) (k L : ℕ) : Prop :=
  ∀ W : WakeUpPattern N, W.active.card ≤ k → resolvesWithinAck S W L

theorem IsContentionResolutionAck_def {N : ℕ} (S : Schedule N) (k L : ℕ) :
    IsContentionResolutionAck S k L =
      (∀ W : WakeUpPattern N, W.active.card ≤ k → resolvesWithinAck S W L) := by rfl

@[simp, grind =]
theorem isContentionResolutionAck_iff {N : ℕ} (S : Schedule N) (k L : ℕ) :
    IsContentionResolutionAck S k L ↔
      ∀ W : WakeUpPattern N, W.active.card ≤ k → resolvesWithinAck S W L := by rfl

/-! ### Monotone transfer from `no-ack` success to `ack` success -/

/-- If station `v` succeeds within `L` local rounds in the no-acknowledgment setting, then `v` also
succeeds within `L` local rounds in the acknowledgment setting (either at an earlier round or at
that same uncollided round). -/
theorem succeedsWithinNoAck.succeedsWithinAck {N : ℕ} {S : Schedule N} {W : WakeUpPattern N}
    {v : Fin N} {L : ℕ} (h : succeedsWithinNoAck S W v L) :
    succeedsWithinAck S W v L := by
  rcases h with ⟨t, hwt, hlr, hs⟩
  rw [succeedsAtNoAck_iff] at hs
  by_cases hprev : v ∈ succeededBeforeAck S W t
  · rcases (mem_succeededBeforeAck_iff S W v t).mp hprev with ⟨t', ht', hs'⟩
    have hwt' : W.wakeTime v ≤ t' := ((succeedsAtAck_iff S W v t').mp hs').1.1.2.1
    have hlr' : W.localRound v t' ≤ L := by
      refine le_trans ?_ hlr
      rw [WakeUpPattern.localRound_def, WakeUpPattern.localRound_def]; omega
    exact ⟨t', hwt', hlr', hs'⟩
  · refine ⟨t, hwt, hlr, (succeedsAtAck_iff S W v t).mpr ⟨?_, ?_⟩⟩
    · rw [transmitsAck_iff]
      rcases (transmitsNoAck_iff S W v t).mp hs.1 with ⟨⟨hv, _⟩, hSv⟩
      exact ⟨⟨hv, hwt, hprev⟩, hSv⟩
    · intro w hw htx_ack
      exact hs.2 w hw (transmitsNoAck_of_transmitsAck htx_ack)

/-- Resolving a wake-up pattern within `L` rounds without acknowledgments implies resolving it
within `L` rounds with acknowledgments. -/
theorem resolvesWithinNoAck.resolvesWithinAck {N : ℕ} {S : Schedule N} {W : WakeUpPattern N}
    {L : ℕ} (h : resolvesWithinNoAck S W L) :
    resolvesWithinAck S W L :=
  fun v hv ↦ (h v hv).succeedsWithinAck

/-- Any schedule solving contention resolution without acknowledgments also solves contention
resolution with acknowledgments for the same contention bound `k` and latency `L`. -/
theorem IsContentionResolutionNoAck.isContentionResolutionAck {N : ℕ} {S : Schedule N} {k L : ℕ}
    (h : IsContentionResolutionNoAck S k L) :
    IsContentionResolutionAck S k L :=
  fun W hW ↦ (h W hW).resolvesWithinAck

/-! ### Transmission count, channel utilization, and model separation witness -/

/-- The number of local rounds in `[1, L]` at which schedule `S` instructs station `v` to
transmit. -/
def scheduledTransmissionCount {N : ℕ} (S : Schedule N) (v : Fin N) (L : ℕ) : ℕ :=
  ((Finset.Icc 1 L).filter fun r ↦ S v r = true).card

theorem scheduledTransmissionCount_def {N : ℕ} (S : Schedule N) (v : Fin N) (L : ℕ) :
    scheduledTransmissionCount S v L =
      ((Finset.Icc 1 L).filter fun r ↦ S v r = true).card := by rfl

@[simp, grind =]
theorem scheduledTransmissionCount_zero {N : ℕ} (S : Schedule N) (v : Fin N) :
    scheduledTransmissionCount S v 0 = 0 := by
  simp [scheduledTransmissionCount]

/-- Monotonicity of `scheduledTransmissionCount` in the window length `L`. -/
theorem scheduledTransmissionCount_mono {N : ℕ} (S : Schedule N) (v : Fin N) {L₁ L₂ : ℕ}
    (hL : L₁ ≤ L₂) :
    scheduledTransmissionCount S v L₁ ≤ scheduledTransmissionCount S v L₂ := by
  rw [scheduledTransmissionCount_def, scheduledTransmissionCount_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hL))

/-- The channel utilization ratio `k / L` for contention size `k` and maximum latency `L`, guarded
to `0` when `L = 0`. -/
noncomputable def channelUtilization (k L : ℕ) : ℝ :=
  if L = 0 then 0 else (k : ℝ) / (L : ℝ)

theorem channelUtilization_def (k L : ℕ) :
    channelUtilization k L = if L = 0 then 0 else (k : ℝ) / (L : ℝ) := by rfl

@[simp, grind =]
theorem channelUtilization_zero_right (k : ℕ) :
    channelUtilization k 0 = 0 := by
  simp [channelUtilization]

/-- When `L ≠ 0`, `channelUtilization k L` equals `(k : ℝ) / (L : ℝ)`. -/
theorem channelUtilization_of_ne_zero (k : ℕ) {L : ℕ} (hL : L ≠ 0) :
    channelUtilization k L = (k : ℝ) / (L : ℝ) := by
  simp [channelUtilization, hL]

/-- Nonnegativity of `channelUtilization`. -/
theorem channelUtilization_nonneg (k L : ℕ) :
    0 ≤ channelUtilization k L := by
  by_cases hL : L = 0
  · simp [hL]
  · rw [channelUtilization_of_ne_zero k hL]; positivity

/-- A concrete schedule on `N = 3` stations and a wake-up pattern of `k = 2` active stations
demonstrating the operational difference between the acknowledgment (`ack`) and no-acknowledgment
(`no-ack`) models: station `0` succeeds alone at round `1` and switches off under `ack`, allowing
station `1` to succeed at round `2` without colliding with station `0`'s second scheduled
transmission. -/
theorem exists_nontrivial_ack_separation_witness :
    ∃ (S : Schedule 3) (W : WakeUpPattern 3),
      W.active.card = 2 ∧
      resolvesWithinAck S W 2 ∧
      ¬ resolvesWithinNoAck S W 2 := by
  let S : Schedule 3 := fun v r ↦
    if v = 0 then decide (r = 1 ∨ r = 2)
    else if v = 1 then decide (r = 2)
    else false
  let W : WakeUpPattern 3 := ⟨{0, 1}, fun _ ↦ 0⟩
  refine ⟨S, W, ?_⟩
  decide

end Papers.arxiv_2209_13423
end
