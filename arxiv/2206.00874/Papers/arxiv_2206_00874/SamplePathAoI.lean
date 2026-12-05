module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Wang and He Chen,
   "Age of Information in Reservation Multi-Access Networks with Stochastic Arrivals",
   arXiv:2206.00874 (v1, 2022), https://arxiv.org/abs/2206.00874.
   Original paper copyright (c) 2022 Qian Wang and He Chen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2206_00874.Moments
public import Papers.arxiv_2206_00874.SystemModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slot-Level Sample-Path AoI Evolution in FSA-RD

This module formalizes the deterministic slot-level Age of Information (AoI) sample-path process
$\delta_n(t)$ and local age $g_n(t)$ on `NetworkOmega N M V` (Section II.B and Section III, Eq. (4)
of Wang and Chen, `arXiv:2206.00874v1`) under standard Lean axioms.

Given a sample path `ω : NetworkOmega N M V` (`2 ≤ M`) and tagged user `u : Fin N`:
* `rxOffset u ω i` ($\alpha_i \in \{2, \dots, M\}$),
  `genAgeCycle u ω i` ($l_i \in \{1, \dots, M\}$),
  and `serviceTimeCycle u ω i` ($S_i = l_i + \alpha_i$) are the cycle-$i$ service-time observables.
* `rxSlot u ω i` ($t_i'$) is the exact reception time slot of the $i$-th received status update.
* `receivesAtSlot u ω t`, `localAgeAtSlot u ω t`, and `slotAoI u ω δ₀ t` define the slot-by-slot
  AoI trajectory $\delta_u(t)$ via `nextAoI`.
* On `ω ∈ infinitelyOften (succEvent u)`, we prove the reset identity
  `slotAoI u ω δ₀ (rxSlot u ω i + 1) = serviceTimeCycle u ω i`, linear growth along each
  inter-departure interval, `rxSlot_add_one_add_rem_eq_frameEnd`, `interDeparture_eq_decomposed`,
  Eq. (4) `cycleArea_eq_polygonArea`, and prefix bounds between partial sums of `slotAoI` and sums
  of `polygonArea`.
-/

public section

namespace Papers.arxiv_2206_00874

/-! ### Cycle Service-Time and Slot-Level AoI Observables -/

/-- Transmission offset `α_i ∈ {2, ..., M}` in the `i`-th successful frame. -/
noncomputable def rxOffset {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  transmissionOffset (ω (succFrame u ω i)) u

/-- Definitional unfolding of `rxOffset`. -/
theorem rxOffset_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    rxOffset u ω i = transmissionOffset (ω (succFrame u ω i)) u := by rfl

/-- Generation age `l_i ∈ {1, ..., M}` in the `i`-th successful frame. -/
noncomputable def genAgeCycle {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  generationAge (ω (succFrame u ω i)) u

/-- Definitional unfolding of `genAgeCycle`. -/
theorem genAgeCycle_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    genAgeCycle u ω i = generationAge (ω (succFrame u ω i)) u := by rfl

/-- Service time `S_i = l_i + α_i` of the `i`-th successfully received status update. -/
noncomputable def serviceTimeCycle {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    ℕ :=
  generationAge (ω (succFrame u ω i)) u + transmissionOffset (ω (succFrame u ω i)) u

/-- Definitional unfolding of `serviceTimeCycle`. -/
theorem serviceTimeCycle_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    serviceTimeCycle u ω i =
      generationAge (ω (succFrame u ω i)) u + transmissionOffset (ω (succFrame u ω i)) u := by
  rfl

/-- Additive decomposition `S_i = l_i + α_i` of the cycle service time. -/
theorem serviceTimeCycle_eq_add {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    serviceTimeCycle u ω i = genAgeCycle u ω i + rxOffset u ω i := by
  rfl

/-- Reception time slot `(k + 1) * M + (transmissionOffset (ω k) u - 1)` in frame `k`. -/
def frameRxSlot {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (k : ℕ) : ℕ :=
  (k + 1) * M + (transmissionOffset (ω k) u - 1)

/-- Definitional unfolding of `frameRxSlot`. -/
theorem frameRxSlot_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (k : ℕ) :
    frameRxSlot u ω k = (k + 1) * M + (transmissionOffset (ω k) u - 1) := by rfl

/-- Exact reception time slot `t'_i` of user `u`'s `i`-th received status update. -/
noncomputable def rxSlot {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  frameRxSlot u ω (succFrame u ω i)

/-- Definitional unfolding of `rxSlot`. -/
theorem rxSlot_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    rxSlot u ω i = frameRxSlot u ω (succFrame u ω i) := by rfl

/-- Generation slot `k * M + (M - generationAge (ω k) u)` of the packet transmitted by user `u`
in frame `k`. -/
def frameGenSlot {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (k : ℕ) : ℕ :=
  k * M + (M - generationAge (ω k) u)

/-- Definitional unfolding of `frameGenSlot`. -/
theorem frameGenSlot_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (k : ℕ) :
    frameGenSlot u ω k = k * M + (M - generationAge (ω k) u) := by rfl

/-- Slot-level reception indicator at slot `t` for user `u` on sample path `ω`. -/
def receivesAtSlot {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (t : ℕ) : Bool :=
  decide (1 ≤ t / M ∧ succeeds (ω (t / M - 1)) u = true ∧
    t % M + 1 = transmissionOffset (ω (t / M - 1)) u)

/-- Definitional unfolding of `receivesAtSlot`. -/
theorem receivesAtSlot_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (t : ℕ) :
    receivesAtSlot u ω t = decide (1 ≤ t / M ∧ succeeds (ω (t / M - 1)) u = true ∧
      t % M + 1 = transmissionOffset (ω (t / M - 1)) u) := by rfl

/-- Local age `g_n(t)` at slot `t` of the status update transmitted in frame `t / M - 1`. -/
def localAgeAtSlot {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (t : ℕ) : ℕ :=
  if 1 ≤ t / M then t - frameGenSlot u ω (t / M - 1) else 0

/-- Definitional unfolding of `localAgeAtSlot`. -/
theorem localAgeAtSlot_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (t : ℕ) :
    localAgeAtSlot u ω t =
      if 1 ≤ t / M then t - frameGenSlot u ω (t / M - 1) else 0 := by rfl

/-- Slot-level AoI evolution `δ_u(t)` starting from initial age `δ₀` at slot `0`. -/
def slotAoI {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (δ₀ : ℕ) : ℕ → ℕ
  | 0 => δ₀
  | t + 1 => nextAoI (receivesAtSlot u ω t) (slotAoI u ω δ₀ t) (localAgeAtSlot u ω t)

/-- Definitional unfolding of `slotAoI` at `0`. -/
@[simp]
theorem slotAoI_zero {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (δ₀ : ℕ) :
    slotAoI u ω δ₀ 0 = δ₀ := by rfl

/-- Definitional unfolding of `slotAoI` at `t + 1`. -/
@[simp]
theorem slotAoI_succ {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (δ₀ t : ℕ) :
    slotAoI u ω δ₀ (t + 1) =
      nextAoI (receivesAtSlot u ω t) (slotAoI u ω δ₀ t) (localAgeAtSlot u ω t) := by rfl

/-- Inter-departure time `X_{i+1} = t'_{i+1} - t'_i` (in slots) between successive receptions. -/
noncomputable def interDeparture {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) : ℕ :=
  rxSlot u ω (i + 1) - rxSlot u ω i

/-- Definitional unfolding of `interDeparture`. -/
theorem interDeparture_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (i : ℕ) :
    interDeparture u ω i = rxSlot u ω (i + 1) - rxSlot u ω i := by rfl

/-- Polygon area `Q_{i+1}` under the AoI curve over `(rxSlot u ω i, rxSlot u ω (i + 1)]`. -/
noncomputable def cycleArea {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (δ₀ i : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (rxSlot u ω i + 1) (rxSlot u ω (i + 1)), (slotAoI u ω δ₀ t : ℝ)

/-- Definitional unfolding of `cycleArea`. -/
theorem cycleArea_def {N M V : ℕ} (u : Fin N) (ω : NetworkOmega N M V) (δ₀ i : ℕ) :
    cycleArea u ω δ₀ i =
      ∑ t ∈ Finset.Icc (rxSlot u ω i + 1) (rxSlot u ω (i + 1)), (slotAoI u ω δ₀ t : ℝ) := by rfl

/-! ### Sample-Path Properties Along Paths Visiting `succEvent u` Infinitely Often -/

private lemma succeeds_succFrame {N M V : ℕ} {u : Fin N} {ω : NetworkOmega N M V}
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    succeeds (ω (succFrame u ω i)) u = true := by
  rw [succFrame_def, ← mem_succEvent_iff]
  exact hitTime_mem_of_infinitelyOften hω i

private lemma rxOffset_mem_Icc {N M V : ℕ} {u : Fin N} {ω : NetworkOmega N M V}
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    2 ≤ rxOffset u ω i ∧ rxOffset u ω i ≤ M :=
  transmissionOffset_mem_Icc (succeeds_succFrame hω i)

private lemma genAgeCycle_mem_Icc {N M V : ℕ} {u : Fin N} {ω : NetworkOmega N M V}
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    1 ≤ genAgeCycle u ω i ∧ genAgeCycle u ω i ≤ M :=
  generationAge_mem_Icc (reserves_implies_hasPacket (succeeds_implies_reserves
    (succeeds_succFrame hω i)))

/-- Slot division and modulo characterization of `frameRxSlot` when `succeeds (ω k) u = true`. -/
private lemma frameRxSlot_div_mod {N M V : ℕ} {u : Fin N} {ω : NetworkOmega N M V} {k : ℕ}
    (hM : 2 ≤ M) (hs : succeeds (ω k) u = true) :
    frameRxSlot u ω k / M = k + 1 ∧ frameRxSlot u ω k % M = transmissionOffset (ω k) u - 1 := by
  have hα := transmissionOffset_mem_Icc hs
  have hlt : transmissionOffset (ω k) u - 1 < M := by omega
  rw [frameRxSlot_def, add_comm ((k + 1) * M), Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, zero_add]
  exact ⟨rfl, rfl⟩

/-- At the `i`-th reception slot `t'_i = rxSlot u ω i`, user `u` receives a status update. -/
theorem receivesAtSlot_rxSlot {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (hM : 2 ≤ M)
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    receivesAtSlot u ω (rxSlot u ω i) = true := by
  have hs : succeeds (ω (succFrame u ω i)) u = true := succeeds_succFrame hω i
  have hα := transmissionOffset_mem_Icc hs
  obtain ⟨hdiv, hmod⟩ := frameRxSlot_div_mod hM hs
  rw [receivesAtSlot_def, decide_eq_true_eq, rxSlot_def, hdiv, hmod, Nat.add_sub_cancel]
  exact ⟨by omega, hs, by omega⟩

/-- At the `i`-th reception slot `t'_i = rxSlot u ω i`, `localAgeAtSlot + 1 = S_i`. -/
theorem localAgeAtSlot_rxSlot_add_one {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V}
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    localAgeAtSlot u ω (rxSlot u ω i) + 1 = serviceTimeCycle u ω i := by
  have hs : succeeds (ω (succFrame u ω i)) u = true := succeeds_succFrame hω i
  have hα := transmissionOffset_mem_Icc hs
  have hl := generationAge_mem_Icc (reserves_implies_hasPacket (succeeds_implies_reserves hs))
  obtain ⟨hdiv, _⟩ := frameRxSlot_div_mod hM hs
  rw [localAgeAtSlot_def, rxSlot_def, hdiv, ite_eq_left_iff.mpr (by omega)]
  simp only [Nat.add_sub_cancel, frameRxSlot_def, frameGenSlot_def, serviceTimeCycle_def]
  set k := succFrame u ω i
  set l := generationAge (ω k) u
  set α := transmissionOffset (ω k) u
  have h1 : k * M + (M - l) ≤ (k + 1) * M + (α - 1) := by
    have hkl : M - l ≤ M := Nat.sub_le M l
    have hmul : k * M + M = (k + 1) * M := by ring
    omega
  zify [h1, show 1 ≤ α by omega, show l ≤ M by omega]
  ring

/-- Immediately after reception at `t'_i`, the slot-level AoI resets to `S_i`. -/
theorem slotAoI_rxSlot_add_one {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (δ₀ : ℕ)
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    slotAoI u ω δ₀ (rxSlot u ω i + 1) = serviceTimeCycle u ω i := by
  rw [slotAoI_succ, receivesAtSlot_rxSlot u hM hω i, nextAoI_true,
    localAgeAtSlot_rxSlot_add_one u hM hω i]

/-- Reception slots `rxSlot u ω i` are strictly increasing in `i`. -/
theorem rxSlot_strictMono {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (_hM : 2 ≤ M)
    (hω : ω ∈ infinitelyOften (succEvent u)) : StrictMono (rxSlot u ω) := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  have hlt : succFrame u ω i < succFrame u ω (i + 1) := by
    rw [succFrame_def, succFrame_def]
    exact hitTime_strictMono (succEvent u) ω (by omega)
  have hαi := rxOffset_mem_Icc hω i
  have hαs := rxOffset_mem_Icc hω (i + 1)
  rw [rxSlot_def, rxSlot_def, frameRxSlot_def, frameRxSlot_def]
  change (succFrame u ω i + 1) * M + (rxOffset u ω i - 1) <
    (succFrame u ω (i + 1) + 1) * M + (rxOffset u ω (i + 1) - 1)
  have hmul : (succFrame u ω i + 1) * M + M ≤ (succFrame u ω (i + 1) + 1) * M := by
    rw [← Nat.add_one_mul]
    exact Nat.mul_le_mul_right M (by omega)
  omega

/-- If user `u` receives at slot `t`, then `t / M - 1 = succFrame u ω j` for some `j` and
`t = rxSlot u ω j`. -/
private lemma eq_rxSlot_of_receivesAtSlot {N M V : ℕ} {u : Fin N} {ω : NetworkOmega N M V}
    (hω : ω ∈ infinitelyOften (succEvent u)) {t : ℕ} (ht : receivesAtSlot u ω t = true) :
    ∃ j : ℕ, t = rxSlot u ω j := by
  rw [receivesAtSlot_def, decide_eq_true_eq] at ht
  rcases ht with ⟨hdiv, hsucc, hmod⟩
  set k := t / M - 1
  have hk_mem : ω k ∈ succEvent u := (mem_succEvent_iff u (ω k)).mpr hsucc
  have hk_hit : ∃ j : ℕ, succFrame u ω j = k := by
    have hex : ∃ m : ℕ, k ≤ succFrame u ω m := by
      refine ⟨k, ?_⟩
      rw [succFrame_def]
      exact (hitTime_strictMono (succEvent u) ω).id_le k
    classical
    rcases eq_or_lt_of_le (Nat.find_spec hex) with heq | hlt
    · exact ⟨Nat.find hex, heq.symm⟩
    · cases hm : Nat.find hex with
      | zero =>
        rw [hm, succFrame_def] at hlt
        exact absurd hk_mem (no_hit_before_zero_of_infinitelyOften hω k hlt)
      | succ j =>
        rw [hm, succFrame_def] at hlt
        have hmin : ¬ k ≤ hitTime (succEvent u) ω j := by
          simpa only [succFrame_def] using Nat.find_min hex (by omega)
        exact absurd hk_mem (no_hit_between_of_infinitelyOften hω j k (lt_of_not_ge hmin) hlt)
  rcases hk_hit with ⟨j, hj⟩
  refine ⟨j, ?_⟩
  rw [rxSlot_def, frameRxSlot_def, hj]
  have hα := transmissionOffset_mem_Icc hsucc
  have hdiv' : t / M = k + 1 := by omega
  have hmod' : t % M = transmissionOffset (ω k) u - 1 := by omega
  rw [← hdiv', ← hmod', Nat.mul_comm (t / M) M, Nat.div_add_mod]

/-- No reception occurs strictly between consecutive reception slots `t'_i` and `t'_{i+1}`. -/
theorem receivesAtSlot_false_between {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V}
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (i t : ℕ)
    (ht1 : rxSlot u ω i < t) (ht2 : t < rxSlot u ω (i + 1)) :
    receivesAtSlot u ω t = false := by
  rw [Bool.eq_false_iff]
  intro ht
  obtain ⟨j, rfl⟩ := eq_rxSlot_of_receivesAtSlot hω ht
  have hmono := rxSlot_strictMono u hM hω
  have hj1 : i < j := hmono.lt_iff_lt.mp ht1
  have hj2 : j < i + 1 := hmono.lt_iff_lt.mp ht2
  omega

/-- No reception occurs strictly before the zeroth reception slot `t'_0`. -/
theorem receivesAtSlot_false_before_zero {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V}
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) {t : ℕ} (ht : t < rxSlot u ω 0) :
    receivesAtSlot u ω t = false := by
  rw [Bool.eq_false_iff]
  intro hrec
  obtain ⟨j, rfl⟩ := eq_rxSlot_of_receivesAtSlot hω hrec
  have hle : rxSlot u ω 0 ≤ rxSlot u ω j := (rxSlot_strictMono u hM hω).monotone (Nat.zero_le j)
  omega

/-- Linear ramp along cycle `i`: for every `1 ≤ k ≤ X_{i+1}`, `δ_u(t'_i + k) = S_i + (k - 1)`. -/
theorem slotAoI_rxSlot_add {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (δ₀ : ℕ)
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (i k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ rxSlot u ω (i + 1) - rxSlot u ω i) :
    slotAoI u ω δ₀ (rxSlot u ω i + k) = serviceTimeCycle u ω i + (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction m with
  | zero =>
    simpa using slotAoI_rxSlot_add_one u δ₀ hM hω i
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hm2 : m + 1 ≤ rxSlot u ω (i + 1) - rxSlot u ω i := by omega
    have ih' := ih hm1 hm2
    have hlt1 : rxSlot u ω i < rxSlot u ω i + (m + 1) := by omega
    have hlt2 : rxSlot u ω i + (m + 1) < rxSlot u ω (i + 1) := by omega
    have hfalse := receivesAtSlot_false_between u hM hω i (rxSlot u ω i + (m + 1)) hlt1 hlt2
    rw [show rxSlot u ω i + (m + 1 + 1) = (rxSlot u ω i + (m + 1)) + 1 by omega,
      slotAoI_succ, hfalse, nextAoI_false, ih']
    omega

/-- Linear growth before the zeroth reception slot: for `t ≤ rxSlot u ω 0`, `δ_u(t) = δ₀ + t`. -/
theorem slotAoI_le_rxSlot_zero {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (δ₀ : ℕ)
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) {t : ℕ} (ht : t ≤ rxSlot u ω 0) :
    slotAoI u ω δ₀ t = δ₀ + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hfalse := receivesAtSlot_false_before_zero u hM hω (by omega : t < rxSlot u ω 0)
    rw [slotAoI_succ, hfalse, nextAoI_false, ih (by omega), Nat.add_assoc]

/-- The slot boundary immediately after the `i`-th reception plus the remaining `M - α_i` slots of
the transmission frame equals the frame end `t_i^* = (succFrame u ω i + 2) * M`. -/
theorem rxSlot_add_one_add_rem_eq_frameEnd {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V}
    (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    rxSlot u ω i + 1 + (M - rxOffset u ω i) = frameEnd u ω i := by
  have hα := rxOffset_mem_Icc hω i
  rw [rxSlot_def, frameRxSlot_def, frameEnd_def, ← rxOffset_def]
  have hmul : (succFrame u ω i + 2) * M = (succFrame u ω i + 1) * M + M := by ring
  omega

/-- Exact inter-departure decomposition:
`X_{i+1} = M - α_i + Y_{i+1} - M + α_{i+1}`. -/
theorem interDeparture_eq_decomposed {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V}
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    (interDeparture u ω i : ℝ) =
      decomposedInterDeparture (M : ℝ) (rxOffset u ω i : ℝ) (interFrameTime u ω i : ℝ)
        (rxOffset u ω (i + 1) : ℝ) := by
  have hle : rxSlot u ω i ≤ rxSlot u ω (i + 1) :=
    (rxSlot_strictMono u hM hω).le_iff_le.mpr (by omega)
  have hαi := rxOffset_mem_Icc hω i
  have hαs := rxOffset_mem_Icc hω (i + 1)
  have hrec := frameEnd_add_interFrameTime u ω i
  have hremi : (rxSlot u ω i : ℝ) + 1 + ((M : ℝ) - (rxOffset u ω i : ℝ)) =
      (frameEnd u ω i : ℝ) := by
    have h := rxSlot_add_one_add_rem_eq_frameEnd u hω i
    rw [← Nat.cast_sub hαi.2]
    exact_mod_cast h
  have hrems : (rxSlot u ω (i + 1) : ℝ) + 1 + ((M : ℝ) - (rxOffset u ω (i + 1) : ℝ)) =
      (frameEnd u ω (i + 1) : ℝ) := by
    have h := rxSlot_add_one_add_rem_eq_frameEnd u hω (i + 1)
    rw [← Nat.cast_sub hαs.2]
    exact_mod_cast h
  rw [interDeparture_def, Nat.cast_sub hle, decomposedInterDeparture_def]
  have hrecR : (frameEnd u ω i : ℝ) + (interFrameTime u ω i : ℝ) = (frameEnd u ω (i + 1) : ℝ) := by
    exact_mod_cast hrec
  linarith

/-- Exact Eq. (4) polygon area identity:
`∑_{t = t'_i + 1}^{t'_{i+1}} δ_u(t) = polygonArea S_i X_{i+1}`. -/
theorem cycleArea_eq_polygonArea {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (δ₀ : ℕ)
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (i : ℕ) :
    cycleArea u ω δ₀ i =
      polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ) := by
  have hle : rxSlot u ω i ≤ rxSlot u ω (i + 1) :=
    (rxSlot_strictMono u hM hω).le_iff_le.mpr (by omega)
  rw [cycleArea_def, ← sum_aoiTrajectory_eq_polygonArea (serviceTimeCycle u ω i : ℝ)
    (interDeparture u ω i), interDeparture_def]
  refine Finset.sum_bij (fun t _ ↦ t - (rxSlot u ω i + 1)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht
    rw [Finset.mem_range]
    omega
  · intro t₁ ht₁ t₂ ht₂ h
    rw [Finset.mem_Icc] at ht₁ ht₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    exact ⟨rxSlot u ω i + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro t ht
    rw [Finset.mem_Icc] at ht
    have hk1 : 1 ≤ t - rxSlot u ω i := by omega
    have hk2 : t - rxSlot u ω i ≤ rxSlot u ω (i + 1) - rxSlot u ω i := by omega
    have hval := slotAoI_rxSlot_add u δ₀ hM hω i (t - rxSlot u ω i) hk1 hk2
    have hadd : rxSlot u ω i + (t - rxSlot u ω i) = t := by omega
    rw [hadd] at hval
    rw [hval]
    have hsub : t - (rxSlot u ω i + 1) = t - rxSlot u ω i - 1 := by omega
    rw [hsub, Nat.cast_add]

/-- Sum of slot-level AoI over `(t'_0, t'_n]` equals the sum of the first `n` cycle polygon
areas. -/
theorem sum_slotAoI_Icc_rxSlot_eq {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V} (δ₀ : ℕ)
    (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) (n : ℕ) :
    ∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω n), (slotAoI u ω δ₀ t : ℝ) =
      ∑ i ∈ Finset.range n,
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ) := by
  induction n with
  | zero =>
    have hempty : Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω 0) = ∅ :=
      Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    have hle1 : rxSlot u ω 0 + 1 ≤ rxSlot u ω n + 1 := by
      have := (rxSlot_strictMono u hM hω).monotone (Nat.zero_le n)
      omega
    have hle2 : rxSlot u ω n ≤ rxSlot u ω (n + 1) :=
      (rxSlot_strictMono u hM hω).le_iff_le.mpr (by omega)
    have hpart : Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω (n + 1)) =
        Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω n) ∪
          Finset.Icc (rxSlot u ω n + 1) (rxSlot u ω (n + 1)) := by
      ext t; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω n))
        (Finset.Icc (rxSlot u ω n + 1) (rxSlot u ω (n + 1))) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_Icc] at ht1 ht2
      omega
    rw [hpart, Finset.sum_union hdisj, ih, Finset.sum_range_succ,
      ← cycleArea_eq_polygonArea u δ₀ hM hω n, cycleArea_def]

/-- Prefix sandwich bounds for `rxSlot u ω n < T ≤ rxSlot u ω (n + 1)`:
the AoI sum over `(t'_0, T]` lies between the first `n` and `n + 1` polygon areas. -/
theorem sum_slotAoI_Icc_between_polygonArea {N M V : ℕ} (u : Fin N) {ω : NetworkOmega N M V}
    (δ₀ : ℕ) (hM : 2 ≤ M) (hω : ω ∈ infinitelyOften (succEvent u)) {n T : ℕ}
    (hT1 : rxSlot u ω n < T) (hT2 : T ≤ rxSlot u ω (n + 1)) :
    (∑ i ∈ Finset.range n,
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) ≤
      (∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) T, (slotAoI u ω δ₀ t : ℝ)) ∧
    (∑ t ∈ Finset.Icc (rxSlot u ω 0 + 1) T, (slotAoI u ω δ₀ t : ℝ)) ≤
      (∑ i ∈ Finset.range (n + 1),
        polygonArea (serviceTimeCycle u ω i : ℝ) (interDeparture u ω i : ℝ)) := by
  have hle0n : rxSlot u ω 0 ≤ rxSlot u ω n := (rxSlot_strictMono u hM hω).monotone (Nat.zero_le n)
  have hsub1 : Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω n) ⊆
      Finset.Icc (rxSlot u ω 0 + 1) T := by
    intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
  have hsub2 : Finset.Icc (rxSlot u ω 0 + 1) T ⊆
      Finset.Icc (rxSlot u ω 0 + 1) (rxSlot u ω (n + 1)) := by
    intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
  rw [← sum_slotAoI_Icc_rxSlot_eq u δ₀ hM hω n, ← sum_slotAoI_Icc_rxSlot_eq u δ₀ hM hω (n + 1)]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ ↦ Nat.cast_nonneg _,
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ Nat.cast_nonneg _⟩

end Papers.arxiv_2206_00874
