module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Lenzen, Julian Loss, "Optimal
   Clock Synchronization with Signatures", arXiv:2203.02553, https://arxiv.org/abs/2203.02553.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2203_02553.Model

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous-Time Execution Model for the Skew Lower Bound (`sec:lower`)

This module formalizes the continuous-time message-passing protocol model, Property `P` execution
triples `(Ex^0, Ex^1, Ex^2)` (`main.tex:485-493`), constructive epoch-based execution semantics,
causal message/signature availability (all four sender/recipient cases of `main.tex:515-529`),
and **Lemma `lemma:lbinduction1`** (`main.tex:496-530`) of Lenzen and Loss (`arXiv:2203.02553`).

Because every message between honest nodes in a Property `P` execution incurs real-time delay `d`
while honest clocks deviate from real time by at most `2 * uTilde / 3`, every honest-to-honest
message strictly increases local time by at least `Δ := d - 2 * uTilde / 3 > 0`. This yields a
completely constructive, zero-axiom execution semantics by induction on epochs `m * Δ`.
-/

public section

namespace Papers.arxiv_2203_02553

/-! ### Continuous-time message events and deterministic protocols -/

/-- A message reception event observed by a node at local time `localTime`. -/
@[ext]
structure RecvEvent (P Msg : Type*) where
  /-- Local clock reading at reception. -/
  localTime : ℝ
  /-- Authenticated sender node. -/
  src : P
  /-- Message payload. -/
  msg : Msg

/-- A message transmission event emitted by a node at local time `localTime`. -/
@[ext]
structure SendEvent (P Msg : Type*) where
  /-- Local clock reading at transmission. -/
  localTime : ℝ
  /-- Destination node. -/
  dst : P
  /-- Message payload. -/
  msg : Msg

/-- Restriction of a reception history to events arriving strictly before local time `h`. -/
def histLt {P Msg : Type*} (hist : Set (RecvEvent P Msg)) (h : ℝ) : Set (RecvEvent P Msg) :=
  {e ∈ hist | e.localTime < h}

/-- Membership characterization for `histLt`. -/
@[simp] theorem mem_histLt_iff {P Msg : Type*} {hist : Set (RecvEvent P Msg)} {h : ℝ}
    {e : RecvEvent P Msg} : e ∈ histLt hist h ↔ e ∈ hist ∧ e.localTime < h :=
  Iff.rfl

/-- Restriction of a reception history to events arriving at or before local time `h`. -/
def histLe {P Msg : Type*} (hist : Set (RecvEvent P Msg)) (h : ℝ) : Set (RecvEvent P Msg) :=
  {e ∈ hist | e.localTime ≤ h}

/-- Membership characterization for `histLe`. -/
@[simp] theorem mem_histLe_iff {P Msg : Type*} {hist : Set (RecvEvent P Msg)} {h : ℝ}
    {e : RecvEvent P Msg} : e ∈ histLe hist h ↔ e ∈ hist ∧ e.localTime ≤ h :=
  Iff.rfl

/-- A reception history is locally finite if only finitely many messages arrive by any finite
local time `B` (`main.tex:223`). -/
def LocallyFiniteRecv {P Msg : Type*} (hist : Set (RecvEvent P Msg)) : Prop :=
  ∀ B : ℝ, (histLe hist B).Finite

/-- Local finiteness is inherited by subsets. -/
theorem LocallyFiniteRecv.subset {P Msg : Type*} {s t : Set (RecvEvent P Msg)}
    (ht : LocallyFiniteRecv t) (hst : s ⊆ t) : LocallyFiniteRecv s :=
  fun B ↦ (ht B).subset fun _ he ↦ ⟨hst he.1, he.2⟩

/-- The empty reception history is locally finite. -/
theorem locallyFiniteRecv_empty {P Msg : Type*} :
    LocallyFiniteRecv (∅ : Set (RecvEvent P Msg)) :=
  fun _ ↦ Set.finite_empty.subset fun _ he ↦ he.1

/-- Union of two locally finite reception histories is locally finite. -/
theorem LocallyFiniteRecv.union {P Msg : Type*} {s t : Set (RecvEvent P Msg)}
    (hs : LocallyFiniteRecv s) (ht : LocallyFiniteRecv t) : LocallyFiniteRecv (s ∪ t) :=
  fun B ↦ ((hs B).union (ht B)).subset fun _ ⟨h1, h2⟩ ↦ h1.imp (fun h ↦ ⟨h, h2⟩) (fun h ↦ ⟨h, h2⟩)

/-- Local finiteness from a family of finite upper bounds on `histLe`. -/
theorem locallyFiniteRecv_of_forall_finite {P Msg : Type*} {hist : Set (RecvEvent P Msg)}
    (h : ∀ B : ℝ, (histLe hist B).Finite) : LocallyFiniteRecv hist :=
  h

/-- Extract finiteness of `histLe hist B` from `LocallyFiniteRecv hist`. -/
theorem LocallyFiniteRecv.finite_histLe {P Msg : Type*} {hist : Set (RecvEvent P Msg)}
    (h : LocallyFiniteRecv hist) (B : ℝ) : (histLe hist B).Finite :=
  h B

/-- A deterministic continuous-time message-passing pulse synchronization protocol (`main.tex:223`,
`225`, `479`): each node's outgoing sends and pulse local times are causally determined by its
local reception history, and only finitely many messages are sent in finite time. -/
structure DetPulseProtocol (P Msg : Type*) where
  /-- Set of outgoing messages emitted by node `v` given its local reception history. -/
  sends : P → Set (RecvEvent P Msg) → Set (SendEvent P Msg)
  /-- Local time at which node `v` outputs its `(r + 1)`-th pulse (`r : ℕ`). -/
  pulseLocalTime : P → Set (RecvEvent P Msg) → ℕ → ℝ
  /-- All sends occur at nonnegative local times. -/
  sends_nonneg : ∀ v hist s, s ∈ sends v hist → 0 ≤ s.localTime
  /-- All pulses occur at nonnegative local times. -/
  pulse_nonneg : ∀ v hist r, 0 ≤ pulseLocalTime v hist r
  /-- Causality of sends: sends at local time `≤ h` depend only on receptions at local time
  `≤ h`. -/
  sends_causal : ∀ v hist₁ hist₂ h,
    histLe hist₁ h = histLe hist₂ h →
    ∀ s, s.localTime ≤ h → (s ∈ sends v hist₁ ↔ s ∈ sends v hist₂)
  /-- Causality of sends (strict prefix): sends at local time `< h` depend only on receptions
  at local time `< h`. -/
  sends_causal_lt : ∀ v hist₁ hist₂ h,
    histLt hist₁ h = histLt hist₂ h →
    ∀ s, s.localTime < h → (s ∈ sends v hist₁ ↔ s ∈ sends v hist₂)
  /-- Finite messages in finite time: for any locally finite reception history, only finitely
  many messages are sent by any finite local time `B`. -/
  sends_finite : ∀ v hist, LocallyFiniteRecv hist →
    ∀ B : ℝ, {s ∈ sends v hist | s.localTime ≤ B}.Finite

/-! ### Property `P` clocks and 3-node geometry (`main.tex:485-493`) -/

/-- Any `x : Fin 3` distinct from `i` equals `i + 1` or `i + 2`. -/
theorem fin3_eq_add_one_or_add_two {i x : Fin 3} (h : x ≠ i) :
    x = i + 1 ∨ x = i + 2 := by
  fin_cases i <;> fin_cases x <;> simp_all

/-- Honest set `H^i = [3] \ {i}` in execution `Ex^i` (`main.tex:487`). -/
def lbHonest (i : Fin 3) : Finset (Fin 3) :=
  Finset.univ.erase i

/-- Membership in `lbHonest i` is equivalent to `v ≠ i`. -/
@[simp] theorem mem_lbHonest_iff {i v : Fin 3} : v ∈ lbHonest i ↔ v ≠ i := by
  simp only [lbHonest, Finset.mem_erase, Finset.mem_univ, and_true]

/-- `i + 1` is honest in `Ex^i`. -/
theorem add_one_mem_lbHonest (i : Fin 3) : i + 1 ∈ lbHonest i := by
  fin_cases i <;> decide

/-- `i + 2` is honest in `Ex^i`. -/
theorem add_two_mem_lbHonest (i : Fin 3) : i + 2 ∈ lbHonest i := by
  fin_cases i <;> decide

/-- `lbHonest i` is nonempty. -/
theorem lbHonest_nonempty (i : Fin 3) : (lbHonest i).Nonempty :=
  ⟨i + 1, add_one_mem_lbHonest i⟩

/-- In `Ex^i`, the number of corrupted nodes is `1 = thirdFaultBound 3`. -/
theorem lbCorrupted_card (i : Fin 3) : (Finset.univ \ lbHonest i).card = 1 := by
  fin_cases i <;> decide

/-- Hardware clock `H^i_j` of node `j` in execution `Ex^i` (`main.tex:490-491`):
`H^i_{i+1}(t) = t` and `H^i_{i+2}(t) = min (ϑ * t) (t + 2 * uTilde / 3)`. -/
noncomputable def lbClock (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i j : Fin 3) : HardwareClock ϑ :=
  if j = i + 2 then
    HardwareClock.driftCap (2 * uTilde / 3) hϑ (by linarith)
  else
    HardwareClock.identity hϑ

/-- `H^i_{i+1}(t) = t`. -/
@[simp] theorem lbClock_add_one (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) (t : ℝ) : lbClock ϑ uTilde hϑ hu i (i + 1) t = t := by
  have hne : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp only [lbClock, hne, ↓reduceIte, HardwareClock.identity_apply]

/-- `H^{i+1}_{i+2}(t) = t` (since `i + 2 = (i + 1) + 1` in `Fin 3`). -/
@[simp] theorem lbClock_add_one_add_two (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) (t : ℝ) : lbClock ϑ uTilde hϑ hu (i + 1) (i + 2) t = t := by
  have hne : i + 2 ≠ (i + 1) + 2 := by fin_cases i <;> decide
  simp only [lbClock, hne, ↓reduceIte, HardwareClock.identity_apply]

/-- `H^{i+2}_{i}(t) = t` (since `i = (i + 2) + 1` in `Fin 3`). -/
@[simp] theorem lbClock_add_two_self (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) (t : ℝ) : lbClock ϑ uTilde hϑ hu (i + 2) i t = t := by
  have hne : i ≠ (i + 2) + 2 := by fin_cases i <;> decide
  simp only [lbClock, hne, ↓reduceIte, HardwareClock.identity_apply]

/-- `H^i_{i+2}(t) = min (ϑ * t) (t + 2 * uTilde / 3)`. -/
@[simp] theorem lbClock_add_two (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) (t : ℝ) :
    lbClock ϑ uTilde hϑ hu i (i + 2) t = min (ϑ * t) (t + 2 * uTilde / 3) := by
  simp only [lbClock, ↓reduceIte, HardwareClock.driftCap_apply]

/-- `H^{i+1}_{i}(t) = min (ϑ * t) (t + 2 * uTilde / 3)` (since `i = (i + 1) + 2` in `Fin 3`). -/
@[simp] theorem lbClock_add_one_self (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) (t : ℝ) :
    lbClock ϑ uTilde hϑ hu (i + 1) i t = min (ϑ * t) (t + 2 * uTilde / 3) := by
  have heq : i = (i + 1) + 2 := by fin_cases i <;> decide
  unfold lbClock
  split_ifs with h
  · exact HardwareClock.driftCap_apply _ _ _ _
  · exact absurd heq h

/-- Every Property `P` hardware clock starts at `0`: `H^i_j(0) = 0`. -/
@[simp] theorem lbClock_zero (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde) (i j : Fin 3) :
    lbClock ϑ uTilde hϑ hu i j 0 = 0 := by
  unfold lbClock
  split_ifs
  · simp only [HardwareClock.driftCap_apply, mul_zero, zero_add]
    exact min_eq_left (by linarith)
  · simp only [HardwareClock.identity_apply]

/-- Every Property `P` hardware clock satisfies `t ≤ H^i_j(t) ≤ t + 2 * uTilde / 3` for `t ≥ 0`. -/
theorem lbClock_bounds (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde) (i j : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) :
    t ≤ lbClock ϑ uTilde hϑ hu i j t ∧
      lbClock ϑ uTilde hϑ hu i j t ≤ t + 2 * uTilde / 3 := by
  unfold lbClock
  split_ifs
  · exact HardwareClock.driftCap_bounds (2 * uTilde / 3) hϑ (by linarith) ht
  · simp only [HardwareClock.identity_apply]
    exact ⟨le_refl t, by linarith⟩

/-- Inverse clock bounds for Property `P`: for `h ≥ 0`,
`h - 2 * uTilde / 3 ≤ (H^i_j)⁻¹(h) ≤ h`. -/
theorem lbClock_inv_bounds (ϑ uTilde : ℝ) (hϑ : 1 < ϑ) (hu : 0 ≤ uTilde) (i j : Fin 3)
    {h : ℝ} (hh : 0 ≤ h) :
    h - 2 * uTilde / 3 ≤ (lbClock ϑ uTilde (le_of_lt hϑ) hu i j).inv h ∧
      (lbClock ϑ uTilde (le_of_lt hϑ) hu i j).inv h ≤ h := by
  let H := lbClock ϑ uTilde (le_of_lt hϑ) hu i j
  have hH0 : H 0 ≤ h := by
    change lbClock ϑ uTilde (le_of_lt hϑ) hu i j 0 ≤ h
    rw [lbClock_zero]; exact hh
  have happ : H (H.inv h) = h := H.apply_inv (by linarith) hH0
  have hb := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu i j (H.inv_nonneg h)
  change H.inv h ≤ H (H.inv h) ∧ H (H.inv h) ≤ H.inv h + 2 * uTilde / 3 at hb
  rw [happ] at hb
  exact ⟨by linarith, hb.1⟩

/-- Inverse of `H^i_{i+1}` is the identity on `[0, ∞)`. -/
theorem lbClock_add_one_inv (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) {h : ℝ} (hh : 0 ≤ h) :
    (lbClock ϑ uTilde hϑ hu i (i + 1)).inv h = h := by
  have h1 : lbClock ϑ uTilde hϑ hu i (i + 1) h = h := lbClock_add_one ϑ uTilde hϑ hu i h
  conv_lhs => rw [← h1]
  exact (lbClock ϑ uTilde hϑ hu i (i + 1)).inv_apply hh

/-- Inverse of `H^{i+1}_{i+2}` is the identity on `[0, ∞)`. -/
theorem lbClock_add_one_add_two_inv (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) {h : ℝ} (hh : 0 ≤ h) :
    (lbClock ϑ uTilde hϑ hu (i + 1) (i + 2)).inv h = h := by
  have h1 : lbClock ϑ uTilde hϑ hu (i + 1) (i + 2) h = h :=
    lbClock_add_one_add_two ϑ uTilde hϑ hu i h
  conv_lhs => rw [← h1]
  exact (lbClock ϑ uTilde hϑ hu (i + 1) (i + 2)).inv_apply hh

/-- Inverse of `H^{i+2}_{i}` is the identity on `[0, ∞)`. -/
theorem lbClock_add_two_self_inv (ϑ uTilde : ℝ) (hϑ : 1 ≤ ϑ) (hu : 0 ≤ uTilde)
    (i : Fin 3) {h : ℝ} (hh : 0 ≤ h) :
    (lbClock ϑ uTilde hϑ hu (i + 2) i).inv h = h := by
  have h1 : lbClock ϑ uTilde hϑ hu (i + 2) i h = h := lbClock_add_two_self ϑ uTilde hϑ hu i h
  conv_lhs => rw [← h1]
  exact (lbClock ϑ uTilde hϑ hu (i + 2) i).inv_apply hh

/-- The minimum local-time advance `Δ = d - 2 * uTilde / 3 > 0` across any honest-to-honest
message with real delay `d` under Property `P`. -/
noncomputable def lbEpochStep (d uTilde : ℝ) : ℝ :=
  d - 2 * uTilde / 3

/-- `0 < lbEpochStep d uTilde` whenever `0 < d` and `uTilde ≤ d`. -/
theorem lbEpochStep_pos {d uTilde : ℝ} (hd : 0 < d) (hu : uTilde ≤ d) :
    0 < lbEpochStep d uTilde := by
  unfold lbEpochStep
  linarith

/-- Any honest-to-honest message sent at local time `h_s ≥ 0` with real delay `d` arrives at
local time `h_r ≥ h_s + lbEpochStep d uTilde`. -/
theorem lbClock_honest_arrival_ge (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hd : 0 < d)
    (hu0 : 0 ≤ uTilde) (i a b : Fin 3) {h_s : ℝ} (hhs : 0 ≤ h_s) :
    h_s + lbEpochStep d uTilde ≤
      lbClock ϑ uTilde (le_of_lt hϑ) hu0 i b
        ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 i a).inv h_s + d) := by
  have hinv := lbClock_inv_bounds ϑ uTilde hϑ hu0 i a hhs
  have ht_nonneg : 0 ≤ (lbClock ϑ uTilde (le_of_lt hϑ) hu0 i a).inv h_s + d :=
    add_nonneg (HardwareClock.inv_nonneg _ _) (le_of_lt hd)
  have hclk := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu0 i b ht_nonneg
  unfold lbEpochStep
  linarith

/-! ### Constructive epoch-based execution semantics for Property `P` -/

/-- A faulty delivery schedule for execution `Ex^i`: specifies the set of reception events
originating from faulty node `i` that arrive at each honest node `v ∈ lbHonest i`. -/
abbrev FaultySchedule (Msg : Type*) : Type _ :=
  Fin 3 → Set (RecvEvent (Fin 3) Msg)

/-- A faulty schedule for `Ex^i` is valid if all scheduled events have sender `i`, nonnegative
local reception time, and local finiteness. -/
structure ValidFaultySchedule {Msg : Type*} (i : Fin 3) (adv : FaultySchedule Msg) : Prop where
  /-- Every faulty event has authenticated sender `i`. -/
  src_eq : ∀ v, ∀ e ∈ adv v, e.src = i
  /-- Every faulty event arrives at nonnegative local time. -/
  nonneg : ∀ v, ∀ e ∈ adv v, 0 ≤ e.localTime
  /-- Faulty arrivals at each recipient are locally finite. -/
  locallyFinite : ∀ v, LocallyFiniteRecv (adv v)

/-- Honest-to-honest delivery mapping: converts an outgoing send event from honest node `a` to
honest node `b` in execution `Ex^i` (with delay `d`) into the resulting `RecvEvent` at `b`. -/
noncomputable def lbDeliver {Msg : Type*} (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i a : Fin 3) (s : SendEvent (Fin 3) Msg) : RecvEvent (Fin 3) Msg :=
  { localTime := lbClock ϑ uTilde (le_of_lt hϑ) hu0 i s.dst
      ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 i a).inv s.localTime + d)
    src := a
    msg := s.msg }

/-- Local reception time of `lbDeliver`. -/
@[simp] theorem lbDeliver_localTime {Msg : Type*} (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i a : Fin 3) (s : SendEvent (Fin 3) Msg) :
    (lbDeliver ϑ d uTilde hϑ hu0 i a s).localTime =
      lbClock ϑ uTilde (le_of_lt hϑ) hu0 i s.dst
        ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 i a).inv s.localTime + d) := by
  rfl

/-- Authenticated sender of `lbDeliver`. -/
@[simp] theorem lbDeliver_src {Msg : Type*} (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i a : Fin 3) (s : SendEvent (Fin 3) Msg) :
    (lbDeliver ϑ d uTilde hϑ hu0 i a s).src = a := by
  rfl

/-- Message payload of `lbDeliver`. -/
@[simp] theorem lbDeliver_msg {Msg : Type*} (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)
    (i a : Fin 3) (s : SendEvent (Fin 3) Msg) :
    (lbDeliver ϑ d uTilde hϑ hu0 i a s).msg = s.msg := by
  rfl

/-- Honest deliveries to node `v` in `Ex^i` generated from a given history profile `hists`. -/
noncomputable def lbHonestDeliveries {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (hists : Fin 3 → Set (RecvEvent (Fin 3) Msg)) (v : Fin 3) : Set (RecvEvent (Fin 3) Msg) :=
  {e | ∃ a ∈ lbHonest i, ∃ s ∈ proto.sends a (hists a),
    s.dst = v ∧ a ≠ v ∧ e = lbDeliver ϑ d uTilde hϑ hu0 i a s}

/-- Membership characterization for `lbHonestDeliveries`. -/
theorem mem_lbHonestDeliveries_iff {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (hists : Fin 3 → Set (RecvEvent (Fin 3) Msg)) (v : Fin 3) (e : RecvEvent (Fin 3) Msg) :
    e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i hists v ↔
      ∃ a ∈ lbHonest i, ∃ s ∈ proto.sends a (hists a),
        s.dst = v ∧ a ≠ v ∧ e = lbDeliver ϑ d uTilde hϑ hu0 i a s :=
  Iff.rfl

/-- Epoch-`m` reception history for execution `Ex^i`: exact set of receptions arriving strictly
before local time `(m + 1) * lbEpochStep d uTilde`. -/
noncomputable def lbEpochHist {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (adv : FaultySchedule Msg) : ℕ → Fin 3 → Set (RecvEvent (Fin 3) Msg)
  | 0, v => histLt (adv v) (lbEpochStep d uTilde)
  | m + 1, v =>
    histLt (adv v ∪ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
      (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m) v)
      (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde)

/-- Base equation for `lbEpochHist` at epoch `0`. -/
theorem lbEpochHist_zero {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (adv : FaultySchedule Msg) (v : Fin 3) :
    lbEpochHist proto ϑ d uTilde hϑ hu0 i adv 0 v = histLt (adv v) (lbEpochStep d uTilde) := by
  rfl

/-- Step equation for `lbEpochHist` at epoch `m + 1`. -/
theorem lbEpochHist_succ {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (adv : FaultySchedule Msg) (m : ℕ) (v : Fin 3) :
    lbEpochHist proto ϑ d uTilde hϑ hu0 i adv (m + 1) v =
      histLt (adv v ∪ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
        (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m) v)
        (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
  rfl

/-- Full reception history `execHist` of execution `Ex^i` generated constructively as the union of
all epochs. -/
noncomputable def lbExecHist {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (adv : FaultySchedule Msg) (v : Fin 3) : Set (RecvEvent (Fin 3) Msg) :=
  ⋃ m : ℕ, lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m v

/-- Membership in `lbExecHist` as existence of a containing epoch. -/
theorem mem_lbExecHist_iff_exists_epoch {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
    (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde) (i : Fin 3)
    (adv : FaultySchedule Msg) (v : Fin 3) (e : RecvEvent (Fin 3) Msg) :
    e ∈ lbExecHist proto ϑ d uTilde hϑ hu0 i adv v ↔
      ∃ m : ℕ, e ∈ lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m v :=
  Set.mem_iUnion

section EpochTheory

variable {Msg : Type*} (proto : DetPulseProtocol (Fin 3) Msg)
  (ϑ d uTilde : ℝ) (hϑ : 1 < ϑ) (hu0 : 0 ≤ uTilde)

/-- Every event in `lbEpochHist m v` has `localTime < (m + 1) * Δ`. -/
theorem lbEpochHist_lt (i : Fin 3) (adv : FaultySchedule Msg) (m : ℕ) (v : Fin 3)
    {e : RecvEvent (Fin 3) Msg} (he : e ∈ lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m v) :
    e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
  cases m with
  | zero =>
    simp only [lbEpochHist, histLt, Set.mem_ofPred_eq] at he
    have h1 : ((0 + 1 : ℕ) : ℝ) * lbEpochStep d uTilde = lbEpochStep d uTilde := by
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
    rw [h1]; exact he.2
  | succ m =>
    simp only [lbEpochHist, histLt, Set.mem_ofPred_eq] at he
    exact he.2

/-- Prefix agreement of `lbEpochHist`: `lbEpochHist (m + 1)` agrees with `lbEpochHist m` on all
events arriving before `(m + 1) * Δ`. -/
theorem lbEpochHist_succ_histLt (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv : FaultySchedule Msg) (m : ℕ) :
    ∀ v, histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv (m + 1) v)
        (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
      lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m v := by
  have hΔ : 0 < lbEpochStep d uTilde := lbEpochStep_pos hd hud
  induction m with
  | zero =>
    intro v
    ext e
    simp only [histLt, lbEpochHist, Set.mem_ofPred_eq, Set.mem_union]
    have h01 : ((0 + 1 : ℕ) : ℝ) * lbEpochStep d uTilde = lbEpochStep d uTilde := by
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
    have h02 : ((0 + 2 : ℕ) : ℝ) * lbEpochStep d uTilde = 2 * lbEpochStep d uTilde := by
      norm_num
    rw [h01, h02]
    constructor
    · rintro ⟨⟨hadv | ⟨a, _, s, hs, _, _, rfl⟩, _⟩, hlt⟩
      · exact ⟨hadv, hlt⟩
      · exfalso
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
        simp only [lbDeliver] at hlt
        linarith
    · rintro ⟨hadv, hlt⟩
      exact ⟨⟨Or.inl hadv, by linarith⟩, hlt⟩
  | succ m ih =>
    intro v
    ext e
    simp only [histLt, lbEpochHist, Set.mem_ofPred_eq, Set.mem_union]
    have hstep_le : ((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde <
        ((m + 3 : ℕ) : ℝ) * lbEpochStep d uTilde := by
      push_cast; linarith
    constructor
    · rintro ⟨⟨hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩, _⟩, hlt⟩
      · exact ⟨Or.inl hadv, hlt⟩
      · refine ⟨Or.inr ⟨a, ha, s, ?_, hdst, hne, rfl⟩, hlt⟩
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
        simp only [lbDeliver] at hlt
        have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
          push_cast at hlt ⊢; linarith
        have heq_a : histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv (m + 1) a)
            (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
            histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m a)
            (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
          rw [ih a]
          ext x
          simp only [histLt, Set.mem_ofPred_eq]
          exact ⟨fun hx ↦ ⟨hx, lbEpochHist_lt proto ϑ d uTilde hϑ hu0 i adv m a hx⟩, fun hx ↦ hx.1⟩
        exact (proto.sends_causal_lt a _ _ _ heq_a s hslt).mp hs
    · rintro ⟨hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩, hlt⟩
      · exact ⟨⟨Or.inl hadv, hlt.trans hstep_le⟩, hlt⟩
      · refine ⟨⟨Or.inr ⟨a, ha, s, ?_, hdst, hne, rfl⟩, hlt.trans hstep_le⟩, hlt⟩
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
        simp only [lbDeliver] at hlt
        have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
          push_cast at hlt ⊢; linarith
        have heq_a : histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv (m + 1) a)
            (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
            histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m a)
            (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
          rw [ih a]
          ext x
          simp only [histLt, Set.mem_ofPred_eq]
          exact ⟨fun hx ↦ ⟨hx, lbEpochHist_lt proto ϑ d uTilde hϑ hu0 i adv m a hx⟩, fun hx ↦ hx.1⟩
        exact (proto.sends_causal_lt a _ _ _ heq_a s hslt).mpr hs

/-- Monotonicity of `lbEpochHist` in the epoch index `m`. -/
theorem lbEpochHist_mono (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv : FaultySchedule Msg) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (v : Fin 3) :
    lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m₁ v ⊆
      lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m₂ v := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro e he
    have hmem := ih he
    rw [← lbEpochHist_succ_histLt proto ϑ d uTilde hϑ hu0 hd hud i adv _ v] at hmem
    exact hmem.1

/-- `lbExecHist` agrees with `lbEpochHist m` on all events arriving before `(m + 1) * Δ`. -/
theorem histLt_lbExecHist_eq_epoch (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv : FaultySchedule Msg) (m : ℕ) (v : Fin 3) :
    histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv v)
        (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
      lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m v := by
  ext e
  simp only [histLt, lbExecHist, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨k, hk⟩, hlt⟩
    rcases le_total k m with hkm | hmk
    · exact lbEpochHist_mono proto ϑ d uTilde hϑ hu0 hd hud i adv hkm v hk
    · induction hmk with
      | refl => exact hk
      | @step k' hmk' ih =>
        have hΔ := le_of_lt (lbEpochStep_pos hd hud)
        have hcast : ((m + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_le_add_right hmk' 1
        have hk' : e ∈ histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv (k' + 1) v)
            (((k' + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) :=
          ⟨hk, lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hcast hΔ)⟩
        rw [lbEpochHist_succ_histLt proto ϑ d uTilde hϑ hu0 hd hud i adv k' v] at hk'
        exact ih hk'
  · intro hm
    exact ⟨⟨m, hm⟩, lbEpochHist_lt proto ϑ d uTilde hϑ hu0 i adv m v hm⟩

/-- **Exact fixpoint characterization of `lbExecHist`**: `e ∈ lbExecHist v` iff either `e` is
delivered by the faulty node (`e ∈ adv v`) or `e` is delivered from an honest node `a ∈ lbHonest i`
that emitted `s ∈ proto.sends a (lbExecHist a)` with destination `v ≠ a`. -/
theorem mem_lbExecHist_iff (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv : FaultySchedule Msg) (v : Fin 3) (e : RecvEvent (Fin 3) Msg) :
    e ∈ lbExecHist proto ϑ d uTilde hϑ hu0 i adv v ↔
      e ∈ adv v ∨ e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
        (lbExecHist proto ϑ d uTilde hϑ hu0 i adv) v := by
  have hΔ : 0 < lbEpochStep d uTilde := lbEpochStep_pos hd hud
  obtain ⟨m, hm⟩ : ∃ m : ℕ, e.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
    obtain ⟨n, hn⟩ := exists_nat_gt (e.localTime / lbEpochStep d uTilde)
    refine ⟨n, ?_⟩
    have h1 := (div_lt_iff₀ hΔ).mp hn
    push_cast; linarith
  have hlt2 : e.localTime < ((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde := by
    push_cast at hm ⊢; linarith
  have hmem_iff : e ∈ lbExecHist proto ϑ d uTilde hϑ hu0 i adv v ↔
      e ∈ lbEpochHist proto ϑ d uTilde hϑ hu0 i adv (m + 1) v := by
    rw [← histLt_lbExecHist_eq_epoch proto ϑ d uTilde hϑ hu0 hd hud i adv (m + 1) v]
    simp only [histLt, Set.mem_ofPred_eq, hlt2, and_true]
  rw [hmem_iff]
  simp only [lbEpochHist, histLt, Set.mem_ofPred_eq, Set.mem_union, hlt2, and_true]
  constructor
  · rintro (hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩)
    · exact Or.inl hadv
    · right
      refine ⟨a, ha, s, ?_, hdst, hne, rfl⟩
      have hs0 := proto.sends_nonneg a _ s hs
      have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
      simp only [lbDeliver] at hlt2
      have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
        push_cast at hlt2 ⊢; linarith
      have heq_a : histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
          histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
        rw [histLt_lbExecHist_eq_epoch proto ϑ d uTilde hϑ hu0 hd hud i adv m a]
        ext x
        simp only [histLt, Set.mem_ofPred_eq]
        exact ⟨fun hx ↦ ⟨hx, lbEpochHist_lt proto ϑ d uTilde hϑ hu0 i adv m a hx⟩, fun hx ↦ hx.1⟩
      exact (proto.sends_causal_lt a _ _ _ heq_a s hslt).mpr hs
  · rintro (hadv | ⟨a, ha, s, hs, hdst, hne, rfl⟩)
    · exact Or.inl hadv
    · right
      refine ⟨a, ha, s, ?_, hdst, hne, rfl⟩
      have hs0 := proto.sends_nonneg a _ s hs
      have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
      simp only [lbDeliver] at hlt2
      have hslt : s.localTime < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
        push_cast at hlt2 ⊢; linarith
      have heq_a : histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) =
          histLt (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m a)
          (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) := by
        rw [histLt_lbExecHist_eq_epoch proto ϑ d uTilde hϑ hu0 hd hud i adv m a]
        ext x
        simp only [histLt, Set.mem_ofPred_eq]
        exact ⟨fun hx ↦ ⟨hx, lbEpochHist_lt proto ϑ d uTilde hϑ hu0 i adv m a hx⟩, fun hx ↦ hx.1⟩
      exact (proto.sends_causal_lt a _ _ _ heq_a s hslt).mp hs

/-- Every epoch history `lbEpochHist m v` is finite whenever `adv` is locally finite. -/
theorem lbEpochHist_finite (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv : FaultySchedule Msg)
    (hadv : ∀ v, LocallyFiniteRecv (adv v)) (m : ℕ) :
    ∀ v, (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m v).Finite := by
  have hΔ : 0 < lbEpochStep d uTilde := lbEpochStep_pos hd hud
  induction m with
  | zero =>
    intro v
    exact (hadv v (lbEpochStep d uTilde)).subset fun e he ↦ ⟨he.1, le_of_lt he.2⟩
  | succ m ih =>
    intro v
    have hlf : ∀ a, LocallyFiniteRecv (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m a) :=
      fun a _ ↦ (ih a).subset fun _ hx ↦ hx.1
    have hB : (histLt (adv v) (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde)).Finite :=
      (hadv v (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde)).subset fun e he ↦ ⟨he.1, le_of_lt he.2⟩
    have hH : (histLt (lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
        (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m) v)
        (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde)).Finite := by
      have hsub : histLt (lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
          (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m) v)
          (((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde) ⊆
          ⋃ a : Fin 3, (lbDeliver ϑ d uTilde hϑ hu0 i a) ''
            {s ∈ proto.sends a (lbEpochHist proto ϑ d uTilde hϑ hu0 i adv m a) |
              s.localTime ≤ ((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde} := by
        rintro e ⟨⟨a, _, s, hs, _, _, rfl⟩, hlt⟩
        rw [Set.mem_iUnion]
        refine ⟨a, s, ⟨hs, ?_⟩, rfl⟩
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
        simp only [lbDeliver] at hlt
        linarith
      refine (Set.finite_iUnion fun a ↦ ?_).subset hsub
      exact (proto.sends_finite a _ (hlf a) _).image _
    refine (hB.union hH).subset ?_
    rintro e ⟨h1 | h2, hlt⟩
    · exact Or.inl ⟨h1, hlt⟩
    · exact Or.inr ⟨h2, hlt⟩

/-- `lbExecHist` is locally finite whenever `adv` is locally finite. -/
theorem lbExecHist_locallyFinite (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv : FaultySchedule Msg)
    (hadv : ∀ v, LocallyFiniteRecv (adv v)) (v : Fin 3) :
    LocallyFiniteRecv (lbExecHist proto ϑ d uTilde hϑ hu0 i adv v) := by
  intro B
  have hΔ : 0 < lbEpochStep d uTilde := lbEpochStep_pos hd hud
  obtain ⟨m, hm⟩ : ∃ m : ℕ, B < ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
    obtain ⟨n, hn⟩ := exists_nat_gt (B / lbEpochStep d uTilde)
    refine ⟨n, ?_⟩
    have h1 := (div_lt_iff₀ hΔ).mp hn
    push_cast; linarith
  refine (lbEpochHist_finite proto ϑ d uTilde hϑ hu0 hd hud i adv hadv m v).subset ?_
  intro e ⟨he, hle⟩
  rw [← histLt_lbExecHist_eq_epoch proto ϑ d uTilde hϑ hu0 hd hud i adv m v]
  exact ⟨he, lt_of_le_of_lt hle hm⟩

/-- **Prefix preservation (strict `< h`)**: if two faulty schedules `adv₁, adv₂` agree strictly
before local time `h` at every honest node, then the resulting executions `lbExecHist` agree
strictly before local time `h` at every honest node (`main.tex:506-512`). -/
theorem lbExecHist_histLt_eq_of_adv_eq (hd : 0 < d) (hud : uTilde ≤ d)
    (i : Fin 3) (adv₁ adv₂ : FaultySchedule Msg) (h : ℝ)
    (hadv : ∀ v ∈ lbHonest i, histLt (adv₁ v) h = histLt (adv₂ v) h) :
    ∀ v ∈ lbHonest i,
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv₁ v) h =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv₂ v) h := by
  have hΔ : 0 < lbEpochStep d uTilde := lbEpochStep_pos hd hud
  suffices hstep : ∀ m : ℕ, ∀ v ∈ lbHonest i,
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv₁ v)
          (min h (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde)) =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i adv₂ v)
          (min h (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde)) by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, h ≤ ((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde := by
      obtain ⟨n, hn⟩ := exists_nat_gt (h / lbEpochStep d uTilde)
      refine ⟨n, ?_⟩
      have h1 := (div_lt_iff₀ hΔ).mp hn
      push_cast; linarith
    intro v hv
    have hmin : min h (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) = h := min_eq_left hm
    simpa only [hmin] using hstep m v hv
  intro m
  induction m with
  | zero =>
    intro v hv
    ext e
    have h01 : ((0 + 1 : ℕ) : ℝ) * lbEpochStep d uTilde = lbEpochStep d uTilde := by
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
    rw [h01]
    simp only [histLt, Set.mem_ofPred_eq, mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud,
      lt_min_iff]
    have hno : ∀ (adv : FaultySchedule Msg), e.localTime < lbEpochStep d uTilde →
        e ∉ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
          (lbExecHist proto ϑ d uTilde hϑ hu0 i adv) v := by
      rintro adv hlt ⟨a, _, s, hs, _, _, rfl⟩
      have hs0 := proto.sends_nonneg a _ s hs
      have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
      simp only [lbDeliver] at hlt
      linarith
    have hadv_e : e.localTime < h → (e ∈ adv₁ v ↔ e ∈ adv₂ v) := fun hlt ↦ by
      have hmem := Set.ext_iff.mp (hadv v hv) e
      simp only [histLt, Set.mem_ofPred_eq, hlt, and_true] at hmem
      exact hmem
    constructor
    · rintro ⟨h1 | h2, hlt_h, hlt_Δ⟩
      · exact ⟨Or.inl ((hadv_e hlt_h).mp h1), hlt_h, hlt_Δ⟩
      · exact absurd h2 (hno adv₁ hlt_Δ)
    · rintro ⟨h1 | h2, hlt_h, hlt_Δ⟩
      · exact ⟨Or.inl ((hadv_e hlt_h).mpr h1), hlt_h, hlt_Δ⟩
      · exact absurd h2 (hno adv₂ hlt_Δ)
  | succ m ih =>
    intro v hv
    ext e
    simp only [histLt, Set.mem_ofPred_eq, mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud,
      lt_min_iff]
    have hadv_e : e.localTime < h → (e ∈ adv₁ v ↔ e ∈ adv₂ v) := fun hlt ↦ by
      have hmem := Set.ext_iff.mp (hadv v hv) e
      simp only [histLt, Set.mem_ofPred_eq, hlt, and_true] at hmem
      exact hmem
    have hhon_iff : e.localTime < h → e.localTime < ((m + 2 : ℕ) : ℝ) * lbEpochStep d uTilde →
        (e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
            (lbExecHist proto ϑ d uTilde hϑ hu0 i adv₁) v ↔
         e ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
            (lbExecHist proto ϑ d uTilde hϑ hu0 i adv₂) v) := by
      intro hlt_h hlt_m
      constructor
      · rintro ⟨a, ha, s, hs, hdst, hne, rfl⟩
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
        simp only [lbDeliver] at hlt_h hlt_m
        have hslt : s.localTime < min h (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) :=
          lt_min (by linarith) (by push_cast at hlt_m ⊢; linarith)
        exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (ih a ha) s hslt).mp hs, hdst, hne, rfl⟩
      · rintro ⟨a, ha, s, hs, hdst, hne, rfl⟩
        have hs0 := proto.sends_nonneg a _ s hs
        have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
        simp only [lbDeliver] at hlt_h hlt_m
        have hslt : s.localTime < min h (((m + 1 : ℕ) : ℝ) * lbEpochStep d uTilde) :=
          lt_min (by linarith) (by push_cast at hlt_m ⊢; linarith)
        exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ _ (ih a ha) s hslt).mpr hs, hdst, hne, rfl⟩
    constructor
    · rintro ⟨h1 | h2, hlt_h, hlt_m⟩
      · exact ⟨Or.inl ((hadv_e hlt_h).mp h1), hlt_h, hlt_m⟩
      · exact ⟨Or.inr ((hhon_iff hlt_h hlt_m).mp h2), hlt_h, hlt_m⟩
    · rintro ⟨h1 | h2, hlt_h, hlt_m⟩
      · exact ⟨Or.inl ((hadv_e hlt_h).mpr h1), hlt_h, hlt_m⟩
      · exact ⟨Or.inr ((hhon_iff hlt_h hlt_m).mpr h2), hlt_h, hlt_m⟩

/-! ### Causal message / signature well-definedness (`main.tex:234`, `515-529`, `566`) -/

/-- Real reception time at faulty node `i` in `Ex^i` of a message sent by honest node
`s ∈ lbHonest i` at local time `h_s` (using faulty-link delay `d - uTilde`). -/
noncomputable def lbFaultyRecvTime (i s : Fin 3) (h_s : ℝ) : ℝ :=
  (lbClock ϑ uTilde (le_of_lt hϑ) hu0 i s).inv h_s + (d - uTilde)

/-- Real send time at which faulty node `i` must transmit a message in `Ex^i` so that honest node
`r ∈ lbHonest i` receives it at local time `h_r` (with faulty-link delay `d - uTilde`). -/
noncomputable def lbFaultySendTime (i r : Fin 3) (h_r : ℝ) : ℝ :=
  (lbClock ϑ uTilde (le_of_lt hϑ) hu0 i r).inv h_r - (d - uTilde)

/-- **Causal well-definedness of a faulty message (`main.tex:234`, `515-529`, `566`)**:
for a message `(h_r, i, m)` delivered by faulty node `i` to honest node `r ∈ {i + 1, i + 2}`
in `Ex^i`:
1. Faulty node `i`'s real send time `t_send = (H^i_r)⁻¹(h_r) - (d - uTilde)` is nonnegative.
2. In the reference execution `Ex^{k}` where `i` and `r` are both honest (`k = i + 1` if
   `r = i + 2`, `k = i + 2` if `r = i + 1`), `i` honestly sends `m` to `r` arriving at local time
   `h_r`, AND every message `m'` received by `i` in `Ex^k` at or before `i`'s send time is
   received by faulty node `i` in `Ex^i` from its honest sender at real time `≤ t_send`. -/
def FaultyMsgCausallyValid (adv : Fin 3 → FaultySchedule Msg) (i r : Fin 3)
    (e : RecvEvent (Fin 3) Msg) : Prop :=
  0 ≤ lbFaultySendTime ϑ d uTilde hϑ hu0 i r e.localTime ∧
  let k : Fin 3 := if r = i + 2 then i + 1 else i + 2
  ∃ s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k (adv k) i),
    s.dst = r ∧ s.msg = e.msg ∧
    lbClock ϑ uTilde (le_of_lt hϑ) hu0 k r
      ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k i).inv s.localTime + d) = e.localTime ∧
    ∀ e' ∈ lbExecHist proto ϑ d uTilde hϑ hu0 k (adv k) i,
      e'.localTime ≤ s.localTime →
      ∃ s' ∈ proto.sends e'.src (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) e'.src),
        e'.src ∈ lbHonest i ∧
        s'.dst = i ∧ s'.msg = e'.msg ∧
        lbFaultyRecvTime ϑ d uTilde hϑ hu0 i e'.src s'.localTime ≤
          lbFaultySendTime ϑ d uTilde hϑ hu0 i r e.localTime

/-- **Core causal-availability theorem (all 4 sender/recipient cases of `main.tex:515-529`)**:
under prefix indistinguishability strictly before `h`, every faulty message `e` with
`e.localTime ≤ h` originating from an honest send of `i` in the complementary execution is
`FaultyMsgCausallyValid`. -/
theorem faultyMsg_causallyValid_of_indist (hd : 0 < d) (hud : uTilde ≤ d)
    (adv : Fin 3 → FaultySchedule Msg) (h : ℝ)
    (hind : ∀ j : Fin 3,
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j) h =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) h)
    (hadv_src : ∀ i r, ∀ e ∈ adv i r, e.src = i)
    {i r : Fin 3} (hr : r ∈ lbHonest i) {e : RecvEvent (Fin 3) Msg}
    (he_le : e.localTime ≤ h)
    (horig :
      let k : Fin 3 := if r = i + 2 then i + 1 else i + 2
      ∃ s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k (adv k) i),
        s.dst = r ∧ s.msg = e.msg ∧
        lbClock ϑ uTilde (le_of_lt hϑ) hu0 k r
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k i).inv s.localTime + d) = e.localTime) :
    FaultyMsgCausallyValid proto ϑ d uTilde hϑ hu0 adv i r e := by
  have hΔ : 0 < lbEpochStep d uTilde := lbEpochStep_pos hd hud
  have hr_ne : r ≠ i := by
    simp only [lbHonest, Finset.mem_erase, ne_eq] at hr
    exact hr.1
  have hr_cases := fin3_eq_add_one_or_add_two hr_ne
  have hind_mem : ∀ (j : Fin 3) (x : RecvEvent (Fin 3) Msg), x.localTime < h →
      (x ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j ↔
       x ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) := fun j x hx ↦ by
    have hmem := Set.ext_iff.mp (hind j) x
    simp only [histLt, Set.mem_ofPred_eq, hx, and_true] at hmem
    exact hmem
  have hind_send : ∀ (j : Fin 3) (s : SendEvent (Fin 3) Msg), s.localTime < h →
      (s ∈ proto.sends j (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j) ↔
       s ∈ proto.sends j (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j)) :=
    fun j s hs ↦ proto.sends_causal_lt j _ _ h (hind j) s hs
  have hhon_recv_origin : ∀ (k v : Fin 3) (e' : RecvEvent (Fin 3) Msg),
      e' ∈ lbExecHist proto ϑ d uTilde hϑ hu0 k (adv k) v → e'.src ≠ k →
      ∃ s' ∈ proto.sends e'.src (lbExecHist proto ϑ d uTilde hϑ hu0 k (adv k) e'.src),
        s'.dst = v ∧ s'.msg = e'.msg ∧
        lbClock ϑ uTilde (le_of_lt hϑ) hu0 k v
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k e'.src).inv s'.localTime + d) =
          e'.localTime := by
    intro k v e' he' hne
    rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at he'
    rcases he' with hadv' | ⟨a, _, s', hs', hdst', _, heq⟩
    · exact absurd (hadv_src k v e' hadv') hne
    · subst heq
      subst hdst'
      exact ⟨s', hs', rfl, rfl, rfl⟩
  rcases hr_cases with rfl | rfl
  · -- Recipient r = i + 1; reference execution is k = i + 2
    have hne12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    simp only [FaultyMsgCausallyValid, hne12, ↓reduceIte] at horig ⊢
    obtain ⟨s, hs, hdst, hmsg, hloc⟩ := horig
    have hs0 : 0 ≤ s.localTime := proto.sends_nonneg i _ s hs
    have hs_inv_eq := lbClock_add_two_self_inv ϑ uTilde (le_of_lt hϑ) hu0 i hs0
    have hbar_ge : s.localTime + d ≤ e.localTime := by
      have hclk := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) (i + 1)
        (by linarith : 0 ≤ s.localTime + d)
      rw [hs_inv_eq] at hloc
      linarith
    have hbar0 : 0 ≤ e.localTime := by linarith
    have htsend_eq : lbFaultySendTime ϑ d uTilde hϑ hu0 i (i + 1) e.localTime =
        e.localTime - d + uTilde := by
      unfold lbFaultySendTime
      rw [lbClock_add_one_inv ϑ uTilde (le_of_lt hϑ) hu0 i hbar0]
      ring
    refine ⟨by linarith, s, hs, hdst, hmsg, hloc, ?_⟩
    intro e' he'_mem he'_le
    have he'_src_ne_i : e'.src ≠ i := by
      rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at he'_mem
      rcases he'_mem with hadv' | ⟨a, _, _, _, _, hne', heq⟩
      · rw [hadv_src (i + 2) i e' hadv']; fin_cases i <;> decide
      · subst heq; exact hne'
    have hsrc_cases := fin3_eq_add_one_or_add_two he'_src_ne_i
    have he'_lt_h : e'.localTime < h := by linarith
    rcases hsrc_cases with hsrc1 | hsrc2
    · -- CASE 2 (main.tex:525-528): r = i + 1, sender e'.src = i + 1
      have hne_i2 : e'.src ≠ i + 2 := by rw [hsrc1]; fin_cases i <;> decide
      obtain ⟨s', hs'_i2, hdst', hmsg', hloc'⟩ :=
        hhon_recv_origin (i + 2) i e' he'_mem hne_i2
      have hs'0 : 0 ≤ s'.localTime := proto.sends_nonneg e'.src _ s' hs'_i2
      have hs'_inv0 : 0 ≤ (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src).inv s'.localTime :=
        HardwareClock.inv_nonneg _ _
      have he'_real :
          (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src).inv s'.localTime + d =
          e'.localTime := by
        rwa [lbClock_add_two_self] at hloc'
      have hs'_ub : s'.localTime ≤ e'.localTime - d + 2 * uTilde / 3 := by
        have hclk := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src hs'_inv0
        have happ : lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src
            ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src).inv s'.localTime) = s'.localTime :=
          HardwareClock.apply_inv _ (by linarith) (by rw [lbClock_zero]; exact hs'0)
        linarith
      have hs'_lt_h : s'.localTime < h := by unfold lbEpochStep at hΔ; linarith
      have hs'_in_i : s' ∈ proto.sends e'.src
          (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) e'.src) := by
        rw [hsrc1] at hs'_i2 ⊢
        have h1 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
        have h2 : (i + 1) + 2 = i := by fin_cases i <;> decide
        have htr := hind_send (i + 1) s' hs'_lt_h
        rw [h1, h2] at htr
        exact htr.mp hs'_i2
      refine ⟨s', hs'_in_i, hsrc1 ▸ add_one_mem_lbHonest i, hdst', hmsg', ?_⟩
      unfold lbFaultyRecvTime
      rw [hsrc1, lbClock_add_one_inv ϑ uTilde (le_of_lt hϑ) hu0 i hs'0, htsend_eq]
      linarith
    · -- CASE 3: r = i + 1, sender e'.src = i + 2
      have he'_in_i1 : e' ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (i + 1) (adv (i + 1)) i :=
        (hind_mem i e' he'_lt_h).mpr he'_mem
      have hne_i1 : e'.src ≠ i + 1 := by rw [hsrc2]; fin_cases i <;> decide
      obtain ⟨s', hs'_i1, hdst', hmsg', hloc'⟩ :=
        hhon_recv_origin (i + 1) i e' he'_in_i1 hne_i1
      have hs'0 : 0 ≤ s'.localTime := proto.sends_nonneg e'.src _ s' hs'_i1
      have hs'_inv_eq :
          (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) e'.src).inv s'.localTime = s'.localTime := by
        rw [hsrc2]; exact lbClock_add_one_add_two_inv ϑ uTilde (le_of_lt hϑ) hu0 i hs'0
      have hs'_ub : s'.localTime + d ≤ e'.localTime := by
        have hclk := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i
          (by linarith : 0 ≤ s'.localTime + d)
        rw [hs'_inv_eq] at hloc'
        linarith
      have hs'_lt_h : s'.localTime < h := by linarith
      have hs'_in_i : s' ∈ proto.sends e'.src
          (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) e'.src) := by
        rw [hsrc2] at hs'_i1 ⊢
        have h1 : (i + 2) + 1 = i := by fin_cases i <;> decide
        have h2 : (i + 2) + 2 = i + 1 := by fin_cases i <;> decide
        have htr := hind_send (i + 2) s' hs'_lt_h
        rw [h1, h2] at htr
        exact htr.mpr hs'_i1
      refine ⟨s', hs'_in_i, hsrc2 ▸ add_two_mem_lbHonest i, hdst', hmsg', ?_⟩
      unfold lbFaultyRecvTime
      have hinv_s' := lbClock_inv_bounds ϑ uTilde hϑ hu0 i e'.src hs'0
      linarith
  · -- Recipient r = i + 2; reference execution is k = i + 1
    simp only [FaultyMsgCausallyValid, ↓reduceIte] at horig ⊢
    obtain ⟨s, hs, hdst, hmsg, hloc⟩ := horig
    have hs0 : 0 ≤ s.localTime := proto.sends_nonneg i _ s hs
    have hti0 : 0 ≤ (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i).inv s.localTime :=
      HardwareClock.inv_nonneg _ _
    have hbar_eq : (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i).inv s.localTime + d =
        e.localTime := by
      rwa [lbClock_add_one_add_two] at hloc
    have hbar_ge_d : d ≤ e.localTime := by linarith
    have hinv_r := lbClock_inv_bounds ϑ uTilde hϑ hu0 i (i + 2) (h := e.localTime) (by linarith)
    have htsend_ge : e.localTime - d + uTilde / 3 ≤
        lbFaultySendTime ϑ d uTilde hϑ hu0 i (i + 2) e.localTime := by
      unfold lbFaultySendTime
      linarith
    refine ⟨by linarith, s, hs, hdst, hmsg, hloc, ?_⟩
    intro e' he'_mem he'_le
    have he'_src_ne_i : e'.src ≠ i := by
      rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at he'_mem
      rcases he'_mem with hadv' | ⟨a, _, _, _, _, hne', heq⟩
      · rw [hadv_src (i + 1) i e' hadv']; fin_cases i <;> decide
      · subst heq; exact hne'
    have hsrc_cases := fin3_eq_add_one_or_add_two he'_src_ne_i
    have hi_inv_s : (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i).inv s.localTime =
        e.localTime - d := by linarith
    have hs_ub : s.localTime ≤ e.localTime - d + 2 * uTilde / 3 := by
      have hclk_s := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i hti0
      have happ : lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i).inv s.localTime) = s.localTime :=
        HardwareClock.apply_inv _ (by linarith) (by rw [lbClock_zero]; exact hs0)
      linarith
    have he'_lt_h : e'.localTime < h := by unfold lbEpochStep at hΔ; linarith
    rcases hsrc_cases with hsrc1 | hsrc2
    · -- CASE 1 (main.tex:520-524): r = i + 2, sender e'.src = i + 1
      have he'_in_i2 : e' ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (i + 2) (adv (i + 2)) i :=
        (hind_mem i e' he'_lt_h).mp he'_mem
      have hne_i2 : e'.src ≠ i + 2 := by rw [hsrc1]; fin_cases i <;> decide
      obtain ⟨s', hs'_i2, hdst', hmsg', hloc'⟩ :=
        hhon_recv_origin (i + 2) i e' he'_in_i2 hne_i2
      have he'_real_i2 :
          (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src).inv s'.localTime + d =
          e'.localTime := by
        rwa [lbClock_add_two_self] at hloc'
      have hs'0 : 0 ≤ s'.localTime := proto.sends_nonneg e'.src _ s' hs'_i2
      have hs'_inv0 : 0 ≤ (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src).inv s'.localTime :=
        HardwareClock.inv_nonneg _ _
      have hs'_ub : s'.localTime ≤ e'.localTime - d + 2 * uTilde / 3 := by
        have hclk := lbClock_bounds ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src hs'_inv0
        have happ : lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src
            ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 2) e'.src).inv s'.localTime) = s'.localTime :=
          HardwareClock.apply_inv _ (by linarith) (by rw [lbClock_zero]; exact hs'0)
        linarith
      have hs'_lt_h : s'.localTime < h := by unfold lbEpochStep at hΔ; linarith
      have hs'_in_i : s' ∈ proto.sends e'.src
          (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) e'.src) := by
        rw [hsrc1] at hs'_i2 ⊢
        have h1 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
        have h2 : (i + 1) + 2 = i := by fin_cases i <;> decide
        have htr := hind_send (i + 1) s' hs'_lt_h
        rw [h1, h2] at htr
        exact htr.mp hs'_i2
      refine ⟨s', hs'_in_i, hsrc1 ▸ add_one_mem_lbHonest i, hdst', hmsg', ?_⟩
      unfold lbFaultyRecvTime
      rw [hsrc1, lbClock_add_one_inv ϑ uTilde (le_of_lt hϑ) hu0 i hs'0]
      linarith
    · -- CASE 4: r = i + 2, sender e'.src = i + 2
      have hne_i1 : e'.src ≠ i + 1 := by rw [hsrc2]; fin_cases i <;> decide
      obtain ⟨s', hs'_i1, hdst', hmsg', hloc'⟩ :=
        hhon_recv_origin (i + 1) i e' he'_mem hne_i1
      have hs'0 : 0 ≤ s'.localTime := proto.sends_nonneg e'.src _ s' hs'_i1
      have hs'_inv_eq :
          (lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) e'.src).inv s'.localTime = s'.localTime := by
        rw [hsrc2]; exact lbClock_add_one_add_two_inv ϑ uTilde (le_of_lt hϑ) hu0 i hs'0
      have hreal_le : s'.localTime + d ≤ e.localTime - d := by
        let Hclk := lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i
        have h1 : Hclk (s'.localTime + d) = e'.localTime := by
          change lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i (s'.localTime + d) = e'.localTime
          rwa [hs'_inv_eq] at hloc'
        have h2 : Hclk (e.localTime - d) = s.localTime := by
          change lbClock ϑ uTilde (le_of_lt hϑ) hu0 (i + 1) i (e.localTime - d) = s.localTime
          rw [← hi_inv_s]
          exact HardwareClock.apply_inv _ (by linarith) (by rw [lbClock_zero]; exact hs0)
        exact Hclk.le_of_apply_le (by linarith) (by linarith) (by linarith)
      have hs'_lt_h : s'.localTime < h := by linarith
      have hs'_in_i : s' ∈ proto.sends e'.src
          (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) e'.src) := by
        rw [hsrc2] at hs'_i1 ⊢
        have h1 : (i + 2) + 1 = i := by fin_cases i <;> decide
        have h2 : (i + 2) + 2 = i + 1 := by fin_cases i <;> decide
        have htr := hind_send (i + 2) s' hs'_lt_h
        rw [h1, h2] at htr
        exact htr.mpr hs'_i1
      refine ⟨s', hs'_in_i, hsrc2 ▸ add_two_mem_lbHonest i, hdst', hmsg', ?_⟩
      unfold lbFaultyRecvTime
      have hinv_s' := lbClock_inv_bounds ϑ uTilde hϑ hu0 i e'.src hs'0
      linarith

/-! ### Lemma `lemma:lbinduction1` (`main.tex:496-530`) -/

/-- A triple of finite faulty schedules `adv : Fin 3 → FaultySchedule Msg` representing the
inductive state in Lemma `lemma:lbinduction1` (`main.tex:496-502`). -/
structure FiniteTripleState (k : ℕ) (hStar : ℝ) (adv : Fin 3 → FaultySchedule Msg) : Prop where
  /-- Every faulty schedule only schedules messages from the faulty node `i` to honest nodes
  `r ∈ lbHonest i` with `0 ≤ localTime ≤ hStar`. -/
  valid_events : ∀ i r, ∀ e ∈ adv i r,
    r ∈ lbHonest i ∧ e.src = i ∧ 0 ≤ e.localTime ∧ e.localTime ≤ hStar
  /-- Total count of faulty messages across all 3 executions is `k`. -/
  finite_count : ∃ S : Finset (Fin 3 × Fin 3 × RecvEvent (Fin 3) Msg),
    S.card = k ∧ ∀ i r e, (i, r, e) ∈ S ↔ e ∈ adv i r
  /-- Every faulty message originates from an honest send in the corresponding reference
  execution. -/
  from_honest_origin : ∀ i r, ∀ e ∈ adv i r,
    let k_ref : Fin 3 := if r = i + 2 then i + 1 else i + 2
    ∃ s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k_ref (adv k_ref) i),
      s.dst = r ∧ s.msg = e.msg ∧
      lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref r
        ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref i).inv s.localTime + d) = e.localTime
  /-- Honest node `j` cannot distinguish `Ex^{j+1}` and `Ex^{j+2}` up to local time `hStar`. -/
  indist_le : ∀ j : Fin 3,
    histLe (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j) hStar =
      histLe (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) hStar

/-- **Lemma `lemma:lbinduction1` (`main.tex:496-530`)**: given a triple of Property `P` executions
with `k` faulty messages arriving by local time `hStar` (indistinguishable up to `hStar`) and a
minimum local time `h > hStar` at which a unique distinguishing message `e` arrives at some node
`j₀` in one of `Ex^{j₀+1}, Ex^{j₀+2}` (under the paper's distinct-local-reception-time assumption,
`main.tex:483`), adding `e` to the complementary faulty schedule yields a triple `adv'` with:
1. `k + 1` total faulty messages, max local time `≤ h`,
2. indistinguishability up to local time `h`,
3. causal well-definedness (`FaultyMsgCausallyValid`) for every faulty message in `adv'`, and
4. prefix indistinguishability between `adv'` and `adv` strictly before local time `h`. -/
theorem lemma_lbinduction1 (hd : 0 < d) (hud : uTilde ≤ d)
    {k : ℕ} {hStar h : ℝ} {adv : Fin 3 → FaultySchedule Msg}
    (hst : FiniteTripleState proto ϑ d uTilde hϑ hu0 k hStar adv) (hh : hStar < h)
    (hmin : ∀ j : Fin 3,
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j) h =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) h)
    {j₀ : Fin 3} {e : RecvEvent (Fin 3) Msg} (he_time : e.localTime = h)
    (he_src_ne : e.src ≠ j₀)
    (he_in_ref :
      let k_ref : Fin 3 := if j₀ = e.src + 2 then e.src + 1 else e.src + 2
      e ∈ lbExecHist proto ϑ d uTilde hϑ hu0 k_ref (adv k_ref) j₀)
    (he_not_in_tgt : e ∉ lbExecHist proto ϑ d uTilde hϑ hu0 e.src (adv e.src) j₀)
    (hunique : ∀ j : Fin 3, ∀ x : RecvEvent (Fin 3) Msg, x.localTime = h →
      (x ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j ↔
       x ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) ∨
      (j = j₀ ∧ x = e)) :
    ∃ adv' : Fin 3 → FaultySchedule Msg,
      FiniteTripleState proto ϑ d uTilde hϑ hu0 (k + 1) h adv' ∧
      (∀ i r, ∀ x ∈ adv' i r, FaultyMsgCausallyValid proto ϑ d uTilde hϑ hu0 adv' i r x) ∧
      (∀ i v, v ∈ lbHonest i →
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv' i) v) h =
          histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) v) h) := by
  classical
  let adv' : Fin 3 → FaultySchedule Msg := fun i r ↦
    if i = e.src ∧ r = j₀ then insert e (adv i r) else adv i r
  have hj₀_hon : j₀ ∈ lbHonest e.src := by
    simp only [lbHonest, Finset.mem_erase, Finset.mem_univ, and_true]
    exact he_src_ne.symm
  have hadv_lt : ∀ i v, histLt (adv' i v) h = histLt (adv i v) h := by
    intro i v
    ext x
    simp only [adv', histLt, Set.mem_ofPred_eq]
    split_ifs
    · simp only [Set.mem_insert_iff]
      constructor
      · rintro ⟨rfl | hx, hlt⟩
        · exact absurd he_time (ne_of_lt hlt)
        · exact ⟨hx, hlt⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨Or.inr hx, hlt⟩
    · rfl
  have hpref : ∀ i v, v ∈ lbHonest i →
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv' i) v) h =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i) v) h := fun i v hv ↦
    lbExecHist_histLt_eq_of_adv_eq proto ϑ d uTilde hϑ hu0 hd hud i (adv' i) (adv i) h
      (fun w _ ↦ hadv_lt i w) v hv
  have hhon_le : ∀ i v, v ∈ lbHonest i → ∀ x : RecvEvent (Fin 3) Msg, x.localTime ≤ h →
      (x ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
          (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv' i)) v ↔
       x ∈ lbHonestDeliveries proto ϑ d uTilde hϑ hu0 i
          (lbExecHist proto ϑ d uTilde hϑ hu0 i (adv i)) v) := by
    intro i v _ x hxle
    have hΔ := lbEpochStep_pos hd hud
    constructor
    · rintro ⟨a, ha, s, hs, hdst, hne, rfl⟩
      have hs0 := proto.sends_nonneg a _ s hs
      have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
      simp only [lbDeliver] at hxle
      have hslt : s.localTime < h := by linarith
      exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ h (hpref i a ha) s hslt).mp hs, hdst, hne, rfl⟩
    · rintro ⟨a, ha, s, hs, hdst, hne, rfl⟩
      have hs0 := proto.sends_nonneg a _ s hs
      have harr := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 i a s.dst hs0
      simp only [lbDeliver] at hxle
      have hslt : s.localTime < h := by linarith
      exact ⟨a, ha, s, (proto.sends_causal_lt a _ _ h (hpref i a ha) s hslt).mpr hs, hdst, hne, rfl⟩
  have hind_le' : ∀ j : Fin 3,
      histLe (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv' (j + 1)) j) h =
        histLe (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv' (j + 2)) j) h := by
    intro j
    have hj1 : j ∈ lbHonest (j + 1) := by fin_cases j <;> decide
    have hj2 : j ∈ lbHonest (j + 2) := by fin_cases j <;> decide
    ext x
    simp only [histLe, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hx, hxle⟩
    · rcases lt_or_eq_of_le hxle with hlt | heq_h
      · have hx1 : x ∈ histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j) h := by
          rw [← hpref (j + 1) j hj1]; exact ⟨hx, hlt⟩
        rw [hmin j, ← hpref (j + 2) j hj2] at hx1
        exact ⟨hx1.1, hxle⟩
      · rcases hunique j x heq_h with hiff | ⟨hj_eq, hx_eq⟩
        · rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at hx ⊢
          refine ⟨?_, hxle⟩
          have hnot_new1 : ¬ (j + 1 = e.src ∧ j = j₀ ∧ x = e) := by
            rintro ⟨hsrc1, rfl, rfl⟩
            have hnot_adv : x ∉ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j := by
              rwa [hsrc1]
            have hne_ref : (if j = x.src + 2 then x.src + 1 else x.src + 2) = j + 2 := by
              rw [← hsrc1]; fin_cases j <;> decide
            rw [hne_ref] at he_in_ref
            exact hnot_adv (hiff.mpr he_in_ref)
          have hmem_adv1 : x ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv (j + 1)) j := by
            rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud]
            rcases hx with hadv' | hhon'
            · left
              simp only [adv'] at hadv'
              split_ifs at hadv' with hcond
              · rcases Set.mem_insert_iff.mp hadv' with rfl | hmem
                · exact absurd ⟨hcond.1, hcond.2, rfl⟩ hnot_new1
                · exact hmem
              · exact hadv'
            · exact Or.inr ((hhon_le (j + 1) j hj1 x hxle).mp hhon')
          have hmem_adv2 := hiff.mp hmem_adv1
          rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at hmem_adv2
          rcases hmem_adv2 with hadv2 | hhon2
          · left
            simp only [adv']
            split_ifs
            · exact Set.mem_insert_of_mem e hadv2
            · exact hadv2
          · exact Or.inr ((hhon_le (j + 2) j hj2 x hxle).mpr hhon2)
        · subst hj_eq; subst hx_eq
          refine ⟨?_, hxle⟩
          rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud]
          rcases fin3_eq_add_one_or_add_two he_src_ne with hs1 | hs2
          · have hk_eq : (if j = x.src + 2 then x.src + 1 else x.src + 2) = j + 2 := by
              rw [hs1]; fin_cases j <;> decide
            rw [hk_eq, mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at he_in_ref
            rcases he_in_ref with hadv2 | hhon2
            · left
              simp only [adv']
              split_ifs
              · exact Set.mem_insert_of_mem x hadv2
              · exact hadv2
            · exact Or.inr ((hhon_le (j + 2) j hj2 x hxle).mpr hhon2)
          · left
            simp only [adv', hs2, and_self, ↓reduceIte]
            exact Set.mem_insert x _
    · rcases lt_or_eq_of_le hxle with hlt | heq_h
      · have hx2 : x ∈ histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j) h := by
          rw [← hpref (j + 2) j hj2]; exact ⟨hx, hlt⟩
        rw [← hmin j, ← hpref (j + 1) j hj1] at hx2
        exact ⟨hx2.1, hxle⟩
      · rcases hunique j x heq_h with hiff | ⟨hj_eq, hx_eq⟩
        · rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at hx ⊢
          refine ⟨?_, hxle⟩
          have hnot_new2 : ¬ (j + 2 = e.src ∧ j = j₀ ∧ x = e) := by
            rintro ⟨hsrc2, rfl, rfl⟩
            have hnot_adv : x ∉ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j := by
              rwa [hsrc2]
            have hne_ref : (if j = x.src + 2 then x.src + 1 else x.src + 2) = j + 1 := by
              rw [← hsrc2]; fin_cases j <;> decide
            rw [hne_ref] at he_in_ref
            exact hnot_adv (hiff.mp he_in_ref)
          have hmem_adv2 : x ∈ lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv (j + 2)) j := by
            rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud]
            rcases hx with hadv' | hhon'
            · left
              simp only [adv'] at hadv'
              split_ifs at hadv' with hcond
              · rcases Set.mem_insert_iff.mp hadv' with rfl | hmem
                · exact absurd ⟨hcond.1, hcond.2, rfl⟩ hnot_new2
                · exact hmem
              · exact hadv'
            · exact Or.inr ((hhon_le (j + 2) j hj2 x hxle).mp hhon')
          have hmem_adv1 := hiff.mpr hmem_adv2
          rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at hmem_adv1
          rcases hmem_adv1 with hadv1 | hhon1
          · left
            simp only [adv']
            split_ifs
            · exact Set.mem_insert_of_mem e hadv1
            · exact hadv1
          · exact Or.inr ((hhon_le (j + 1) j hj1 x hxle).mpr hhon1)
        · subst hj_eq; subst hx_eq
          refine ⟨?_, hxle⟩
          rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud]
          rcases fin3_eq_add_one_or_add_two he_src_ne with hs1 | hs2
          · left
            simp only [adv', hs1, and_self, ↓reduceIte]
            exact Set.mem_insert x _
          · have hk_eq : (if j = x.src + 2 then x.src + 1 else x.src + 2) = j + 1 := by
              rw [hs2]; fin_cases j <;> decide
            rw [hk_eq, mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at he_in_ref
            rcases he_in_ref with hadv1 | hhon1
            · left
              simp only [adv']
              split_ifs
              · exact Set.mem_insert_of_mem x hadv1
              · exact hadv1
            · exact Or.inr ((hhon_le (j + 1) j hj1 x hxle).mpr hhon1)
  have hfin3_ne : ∀ c : Fin 3, c ≠ c + 1 ∧ c ≠ c + 2 := fun c ↦ by fin_cases c <;> decide
  have hfin3_hon : ∀ c : Fin 3, c ∈ lbHonest (c + 1) ∧ c ∈ lbHonest (c + 2) :=
    fun c ↦ by fin_cases c <;> decide
  have he_origin_adv :
      let k_ref : Fin 3 := if j₀ = e.src + 2 then e.src + 1 else e.src + 2
      ∃ s ∈ proto.sends e.src (lbExecHist proto ϑ d uTilde hϑ hu0 k_ref (adv k_ref) e.src),
        s.dst = j₀ ∧ s.msg = e.msg ∧
        lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref j₀
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref e.src).inv s.localTime + d) =
          e.localTime := by
    dsimp only
    set k_ref : Fin 3 := if j₀ = e.src + 2 then e.src + 1 else e.src + 2
    rw [mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud] at he_in_ref
    rcases he_in_ref with hadv_ref | ⟨a, _, s, hs, hdst, _, heq⟩
    · exfalso
      have hsrc_ref := (hst.valid_events k_ref j₀ e hadv_ref).2.1
      have hne_k : e.src ≠ k_ref := by
        simp only [k_ref]
        split_ifs
        · exact (hfin3_ne e.src).1
        · exact (hfin3_ne e.src).2
      exact hne_k hsrc_ref
    · have hsrc : a = e.src := by rw [heq]; rfl
      subst hsrc
      refine ⟨s, hs, hdst, ?_, ?_⟩
      · rw [heq]; rfl
      · rw [heq]; simp only [lbDeliver, hdst]
  have hfrom_hon' : ∀ i r, ∀ x ∈ adv' i r,
      let k_ref : Fin 3 := if r = i + 2 then i + 1 else i + 2
      ∃ s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k_ref (adv' k_ref) i),
        s.dst = r ∧ s.msg = x.msg ∧
        lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref r
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref i).inv s.localTime + d) = x.localTime := by
    intro i r x hx
    have hΔ := lbEpochStep_pos hd hud
    have htransfer : ∀ (k_ref : Fin 3) (s : SendEvent (Fin 3) Msg),
        i ∈ lbHonest k_ref →
        s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k_ref (adv k_ref) i) →
        lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref r
          ((lbClock ϑ uTilde (le_of_lt hϑ) hu0 k_ref i).inv s.localTime + d) ≤ h →
        s ∈ proto.sends i (lbExecHist proto ϑ d uTilde hϑ hu0 k_ref (adv' k_ref) i) := by
      intro k_ref s hi_hon hs harr_le
      have hs0 := proto.sends_nonneg i _ s hs
      have harr_ge := lbClock_honest_arrival_ge ϑ d uTilde hϑ hd hu0 k_ref i r hs0
      have hslt : s.localTime < h := by linarith
      exact (proto.sends_causal_lt i _ _ h (hpref k_ref i hi_hon) s hslt).mpr hs
    have hi_hon : i ∈ lbHonest (if r = i + 2 then i + 1 else i + 2) := by
      split_ifs
      · exact (hfin3_hon i).1
      · exact (hfin3_hon i).2
    simp only [adv'] at hx
    split_ifs at hx with hcond
    · rcases Set.mem_insert_iff.mp hx with rfl | hx_old
      · rcases hcond with ⟨rfl, rfl⟩
        obtain ⟨s, hs, hdst, hmsg, hloc⟩ := he_origin_adv
        exact ⟨s, htransfer _ s hi_hon hs (by linarith), hdst, hmsg, hloc⟩
      · obtain ⟨s, hs, hdst, hmsg, hloc⟩ := hst.from_honest_origin i r x hx_old
        have hxle := (hst.valid_events i r x hx_old).2.2.2
        exact ⟨s, htransfer _ s hi_hon hs (by linarith), hdst, hmsg, hloc⟩
    · obtain ⟨s, hs, hdst, hmsg, hloc⟩ := hst.from_honest_origin i r x hx
      have hxle := (hst.valid_events i r x hx).2.2.2
      exact ⟨s, htransfer _ s hi_hon hs (by linarith), hdst, hmsg, hloc⟩
  have he_nonneg : 0 ≤ e.localTime := by
    obtain ⟨s, _, _, _, hloc⟩ := he_origin_adv
    rw [← hloc]
    exact HardwareClock.nonneg _ _ (add_nonneg (HardwareClock.inv_nonneg _ _) (le_of_lt hd))
  have hvalid' : ∀ i r, ∀ x ∈ adv' i r,
      r ∈ lbHonest i ∧ x.src = i ∧ 0 ≤ x.localTime ∧ x.localTime ≤ h := by
    intro i r x hx
    simp only [adv'] at hx
    split_ifs at hx with hcond
    · rcases Set.mem_insert_iff.mp hx with rfl | hx_old
      · rcases hcond with ⟨rfl, rfl⟩
        exact ⟨hj₀_hon, rfl, he_nonneg, le_of_eq he_time⟩
      · have hv := hst.valid_events i r x hx_old
        exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.trans (le_of_lt hh)⟩
    · have hv := hst.valid_events i r x hx
      exact ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.trans (le_of_lt hh)⟩
  have hcount' : ∃ S' : Finset (Fin 3 × Fin 3 × RecvEvent (Fin 3) Msg),
      S'.card = k + 1 ∧ ∀ i r x, (i, r, x) ∈ S' ↔ x ∈ adv' i r := by
    obtain ⟨S, hScard, hSmem⟩ := hst.finite_count
    have hnotin : (e.src, j₀, e) ∉ S := by
      intro hmem
      have hadv_mem : e ∈ adv e.src j₀ := (hSmem e.src j₀ e).mp hmem
      exact he_not_in_tgt ((mem_lbExecHist_iff proto ϑ d uTilde hϑ hu0 hd hud
        e.src (adv e.src) j₀ e).mpr (Or.inl hadv_mem))
    refine ⟨insert (e.src, j₀, e) S, by rw [Finset.card_insert_of_notMem hnotin, hScard], ?_⟩
    intro i r x
    simp only [Finset.mem_insert, Prod.mk.injEq, hSmem, adv']
    by_cases hcond : i = e.src ∧ r = j₀
    · simp only [hcond, ↓reduceIte, Set.mem_insert_iff, true_and]
    · simp only [hcond, ↓reduceIte]
      constructor
      · rintro (⟨h1, h2, _⟩ | hmem)
        · exact absurd ⟨h1, h2⟩ hcond
        · exact hmem
      · exact Or.inr
  have hind_lt' : ∀ j : Fin 3,
      histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 1) (adv' (j + 1)) j) h =
        histLt (lbExecHist proto ϑ d uTilde hϑ hu0 (j + 2) (adv' (j + 2)) j) h := by
    intro j
    ext x
    have hle := Set.ext_iff.mp (hind_le' j) x
    simp only [histLt, histLe, Set.mem_ofPred_eq] at hle ⊢
    constructor
    · rintro ⟨hx, hlt⟩
      exact ⟨(hle.mp ⟨hx, le_of_lt hlt⟩).1, hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨(hle.mpr ⟨hx, le_of_lt hlt⟩).1, hlt⟩
  refine ⟨adv', ⟨hvalid', hcount', hfrom_hon', hind_le'⟩, ?_, hpref⟩
  intro i r x hx
  have hv := hvalid' i r x hx
  exact faultyMsg_causallyValid_of_indist proto ϑ d uTilde hϑ hu0 hd hud adv' h hind_lt'
    (fun a b y hy ↦ (hvalid' a b y hy).2.1) hv.1 hv.2.2.2 (hfrom_hon' i r x hx)

end EpochTheory

end Papers.arxiv_2203_02553

end
