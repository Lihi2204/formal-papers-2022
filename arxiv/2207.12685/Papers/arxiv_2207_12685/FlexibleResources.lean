module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiphase Connection Indices and Distributed Energy Resource Models

This module formalizes Section II-A ("DER Models", lines 483–524) of Bai Cui, Ahmed Zamzam,
and Andrey Bernstein, *"Enabling Grid-Aware Market Participation of Aggregate Flexible Resources"*
(`arXiv:2207.12685v1`), proved under standard Lean axioms:

1. **Multiphase connection indices and PV inverter model**: wye and delta phase types `ThreePhase`
   ($\Phi = \{a, b, c\}$) and `DeltaPhase` ($\Phi_\Delta = \{ab, bc, ca\}$), `PVInverter`, active
   bounds `IsPVActiveBounded`, reactive coupling `IsPVReactiveLinked`, feasibility `IsPVFeasible`,
   `exists_isPVFeasible_iff`, and `convex_setOf_isPVFeasible`.
2. **Energy storage unit model and closed-form state-of-charge dynamics**: `EnergyStorage`,
   `IsWellFormedEnergyStorage`, `batterySoC`, `batterySoCFin`, geometric unrollings
   `batterySoC_eq_closed_form` and `batterySoCFin_eq_closed_form`, affine and antitonicity laws,
   linear inequality equivalence `isBatterySoCBounded_iff_linear_ineq`, and convexity
   `convex_setOf_isBatteryFeasibleFin`.
3. **HVAC thermal dynamics and closed-form indoor temperature response**: `HVACUnit`,
   `hvacIndoorTemp`, `hvacIndoorTempFin`, `hvacIndoorTemp_succ_eq`,
   `hvacIndoorTemp_eq_closed_form`, `hvacIndoorTemp_eq_autonomous_add_control`, linear inequality
   equivalence `isHVACTempBounded_iff_linear_ineq`, and `convex_setOf_isHVACFeasibleFin`.

## Main declarations

- `Papers.arxiv_2207_12685.ThreePhase`, `Papers.arxiv_2207_12685.DeltaPhase`
- `Papers.arxiv_2207_12685.PVInverter`, `Papers.arxiv_2207_12685.IsPVFeasible`,
  `Papers.arxiv_2207_12685.exists_isPVFeasible_iff`,
  `Papers.arxiv_2207_12685.convex_setOf_isPVFeasible`
- `Papers.arxiv_2207_12685.EnergyStorage`, `Papers.arxiv_2207_12685.IsWellFormedEnergyStorage`,
  `Papers.arxiv_2207_12685.batterySoC`, `Papers.arxiv_2207_12685.batterySoC_eq_closed_form`,
  `Papers.arxiv_2207_12685.isBatterySoCBounded_iff_linear_ineq`,
  `Papers.arxiv_2207_12685.IsBatteryFeasibleFin`,
  `Papers.arxiv_2207_12685.convex_setOf_isBatteryFeasibleFin`
- `Papers.arxiv_2207_12685.HVACUnit`, `Papers.arxiv_2207_12685.hvacIndoorTemp`,
  `Papers.arxiv_2207_12685.hvacIndoorTemp_eq_closed_form`,
  `Papers.arxiv_2207_12685.hvacIndoorTemp_eq_autonomous_add_control`,
  `Papers.arxiv_2207_12685.isHVACTempBounded_iff_linear_ineq`,
  `Papers.arxiv_2207_12685.IsHVACFeasibleFin`,
  `Papers.arxiv_2207_12685.convex_setOf_isHVACFeasibleFin`

## Source correspondence

- Section II-A (, lines 486–522): wye/delta phases (`ThreePhase`, `DeltaPhase`),
  PV Equations (1)–(2), battery Equations (3)–(6), and HVAC Equations (7)–(9).

## Formalization Notes

None (Equation (9) prints $p_k(t)^{(h)}(t)$ for the phase- and time-indexed HVAC active power
consumption $p_{k,\phi}^{(h)}(t)$ introduced in Equation (7)).
-/

public section

namespace Papers.arxiv_2207_12685

open BigOperators

private lemma convex_combo_bounds {l r x₁ x₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hx₁ : l ≤ x₁ ∧ x₁ ≤ r) (hx₂ : l ≤ x₂ ∧ x₂ ≤ r) :
    l ≤ a * x₁ + b * x₂ ∧ a * x₁ + b * x₂ ≤ r := by
  constructor
  · calc l = (a + b) * l := by rw [hab, one_mul]
      _ = a * l + b * l := by ring
      _ ≤ a * x₁ + b * x₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁.1 ha) (mul_le_mul_of_nonneg_left hx₂.1 hb)
  · calc a * x₁ + b * x₂ ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha) (mul_le_mul_of_nonneg_left hx₂.2 hb)
      _ = (a + b) * r := by ring
      _ = r := by rw [hab, one_mul]

/-! ### 1. Multiphase connection indices and PV inverter model -/

/-- Wye-connected three-phase index set $\Phi = \{a, b, c\}$ of a multiphase distribution feeder. -/
inductive ThreePhase : Type
  /-- Phase `a`. -/
  | phaseA : ThreePhase
  /-- Phase `b`. -/
  | phaseB : ThreePhase
  /-- Phase `c`. -/
  | phaseC : ThreePhase
  deriving DecidableEq, Repr

/-- Finite enumeration of wye phases $\Phi = \{a, b, c\}$. -/
instance instFintypeThreePhase : Fintype ThreePhase where
  elems := {.phaseA, .phaseB, .phaseC}
  complete x := by cases x <;> simp

/-- The wye phase set $\Phi = \{a, b, c\}$ has cardinality $3$. -/
@[simp, grind =]
lemma card_threePhase : Fintype.card ThreePhase = 3 := by rfl

/-- Delta-connected phase-pair index set $\Phi_\Delta = \{ab, bc, ca\}$ of a multiphase
distribution feeder. -/
inductive DeltaPhase : Type
  /-- Line-to-line phase `ab`. -/
  | phaseAB : DeltaPhase
  /-- Line-to-line phase `bc`. -/
  | phaseBC : DeltaPhase
  /-- Line-to-line phase `ca`. -/
  | phaseCA : DeltaPhase
  deriving DecidableEq, Repr

/-- Finite enumeration of delta phases $\Phi_\Delta = \{ab, bc, ca\}$. -/
instance instFintypeDeltaPhase : Fintype DeltaPhase where
  elems := {.phaseAB, .phaseBC, .phaseCA}
  complete x := by cases x <;> simp

/-- The delta phase set $\Phi_\Delta = \{ab, bc, ca\}$ has cardinality $3$. -/
@[simp, grind =]
lemma card_deltaPhase : Fintype.card DeltaPhase = 3 := by rfl

/-- Zero-padded extension of a finite-horizon profile `p : ι → Fin T → ℝ` to discrete time `ℕ`. -/
def extendFinProfile {ι : Type*} {T : ℕ} (p : ι → Fin T → ℝ) (i : ι) (s : ℕ) : ℝ :=
  if h : s < T then p i ⟨s, h⟩ else 0

lemma extendFinProfile_def {ι : Type*} {T : ℕ} (p : ι → Fin T → ℝ) (i : ι) (s : ℕ) :
    extendFinProfile p i s = if h : s < T then p i ⟨s, h⟩ else 0 := by rfl

/-- Evaluation of `extendFinProfile` inside the time horizon `s < T`. -/
@[simp, grind =]
lemma extendFinProfile_apply_lt {ι : Type*} {T : ℕ} (p : ι → Fin T → ℝ) (i : ι) {s : ℕ}
    (hs : s < T) : extendFinProfile p i s = p i ⟨s, hs⟩ := by
  simp [extendFinProfile, hs]

/-- Evaluation of `extendFinProfile` outside the time horizon `T ≤ s`. -/
@[simp, grind =]
lemma extendFinProfile_apply_ge {ι : Type*} {T : ℕ} (p : ι → Fin T → ℝ) (i : ι) {s : ℕ}
    (hs : T ≤ s) : extendFinProfile p i s = 0 := by
  have hnot : ¬ s < T := not_lt_of_ge hs
  simp [extendFinProfile, hnot]

/-- Affine combination preservation for `extendFinProfile`. -/
lemma extendFinProfile_affine_combo {ι : Type*} {T : ℕ} (p₁ p₂ : ι → Fin T → ℝ) (a b : ℝ) :
    extendFinProfile (a • p₁ + b • p₂) = a • extendFinProfile p₁ + b • extendFinProfile p₂ := by
  ext i s
  by_cases hs : s < T <;> simp [extendFinProfile, hs]

/-- Operational parameters of photovoltaic (PV) inverters indexed by phase-bus locations `ι` over a
finite horizon of `T` periods: available active power $\bar{P}^{(R)}_{k,\phi}(t)$ and fixed
active-to-reactive power factor $\psi^{(R)}_k$. -/
@[ext]
structure PVInverter (ι : Type*) (T : ℕ) where
  /-- Available active power $\bar{P}^{(R)}_{k,\phi}(t)$ at unit `i` and time slot `t`. -/
  pMax : ι → Fin T → ℝ
  /-- Fixed power-factor ratio $\psi^{(R)}_k$ linking reactive to active power injection. -/
  psi : ι → ℝ

/-- Active power curtailment constraint $0 \le p^{(R)}_{k,\phi}(t) \le \bar{P}^{(R)}_{k,\phi}(t)$
for all PV units and time periods. -/
def IsPVActiveBounded {ι : Type*} {T : ℕ} (pv : PVInverter ι T)
    (pR : ι → Fin T → ℝ) : Prop :=
  ∀ i t, 0 ≤ pR i t ∧ pR i t ≤ pv.pMax i t

@[simp, grind =]
lemma isPVActiveBounded_iff {ι : Type*} {T : ℕ} {pv : PVInverter ι T}
    {pR : ι → Fin T → ℝ} :
    IsPVActiveBounded pv pR ↔ ∀ i t, 0 ≤ pR i t ∧ pR i t ≤ pv.pMax i t := by rfl

/-- Constant power-factor reactive coupling $q^{(R)}_{k,\phi}(t) = \psi^{(R)}_k p^{(R)}_{k,\phi}(t)$
for PV inverters. -/
def IsPVReactiveLinked {ι : Type*} {T : ℕ} (pv : PVInverter ι T)
    (pR qR : ι → Fin T → ℝ) : Prop :=
  ∀ i t, qR i t = pv.psi i * pR i t

@[simp, grind =]
lemma isPVReactiveLinked_iff {ι : Type*} {T : ℕ} {pv : PVInverter ι T}
    {pR qR : ι → Fin T → ℝ} :
    IsPVReactiveLinked pv pR qR ↔ ∀ i t, qR i t = pv.psi i * pR i t := by rfl

/-- Reactive power profile $q^{(R)}_{k,\phi}(t) = \psi^{(R)}_k p^{(R)}_{k,\phi}(t)$ uniquely
determined by the active power profile `pR`. -/
def pvReactiveFromActive {ι : Type*} {T : ℕ} (pv : PVInverter ι T)
    (pR : ι → Fin T → ℝ) : ι → Fin T → ℝ :=
  fun i t ↦ pv.psi i * pR i t

@[simp, grind =]
lemma pvReactiveFromActive_apply {ι : Type*} {T : ℕ} (pv : PVInverter ι T)
    (pR : ι → Fin T → ℝ) (i : ι) (t : Fin T) :
    pvReactiveFromActive pv pR i t = pv.psi i * pR i t := by rfl

/-- Joint operational feasibility of a PV active-reactive injection pair `(pR, qR)`. -/
def IsPVFeasible {ι : Type*} {T : ℕ} (pv : PVInverter ι T)
    (pR qR : ι → Fin T → ℝ) : Prop :=
  IsPVActiveBounded pv pR ∧ IsPVReactiveLinked pv pR qR

@[simp, grind =]
lemma isPVFeasible_iff {ι : Type*} {T : ℕ} {pv : PVInverter ι T}
    {pR qR : ι → Fin T → ℝ} :
    IsPVFeasible pv pR qR ↔ IsPVActiveBounded pv pR ∧ IsPVReactiveLinked pv pR qR := by rfl

/-- With reactive power set to `pvReactiveFromActive pv pR`, PV feasibility reduces to
`IsPVActiveBounded pv pR`. -/
@[grind =]
lemma isPVFeasible_pvReactiveFromActive_iff {ι : Type*} {T : ℕ} (pv : PVInverter ι T)
    (pR : ι → Fin T → ℝ) :
    IsPVFeasible pv pR (pvReactiveFromActive pv pR) ↔ IsPVActiveBounded pv pR := by
  simp [IsPVFeasible, IsPVReactiveLinked]

/-- The zero PV dispatch `(0, 0)` is feasible if and only if available active power is nonnegative
at all units and time steps. -/
@[grind =]
lemma isPVFeasible_zero_iff {ι : Type*} {T : ℕ} (pv : PVInverter ι T) :
    IsPVFeasible pv 0 0 ↔ ∀ i t, 0 ≤ pv.pMax i t := by
  simp [IsPVFeasible, IsPVActiveBounded, IsPVReactiveLinked]

/-- A PV inverter admits a feasible dispatch pair `(pR, qR)` if and only if `0 ≤ pv.pMax i t` for
all `i` and `t`. -/
theorem exists_isPVFeasible_iff {ι : Type*} {T : ℕ} (pv : PVInverter ι T) :
    (∃ pR qR, IsPVFeasible pv pR qR) ↔ ∀ i t, 0 ≤ pv.pMax i t := by
  constructor
  · rintro ⟨pR, qR, hact, -⟩ i t
    exact (hact i t).1.trans (hact i t).2
  · intro hmax
    exact ⟨0, 0, (isPVFeasible_zero_iff pv).2 hmax⟩

/-- The set of feasible PV active-reactive power pairs `(pR, qR)` is convex. -/
theorem convex_setOf_isPVFeasible {ι : Type*} {T : ℕ} (pv : PVInverter ι T) :
    Convex ℝ {pq : (ι → Fin T → ℝ) × (ι → Fin T → ℝ) | IsPVFeasible pv pq.1 pq.2} := by
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂⟩ a b ha hb hab
  dsimp only at hp₁ hq₁ hp₂ hq₂ ⊢
  refine ⟨fun i t ↦ convex_combo_bounds ha hb hab (hp₁ i t) (hp₂ i t), fun i t ↦ ?_⟩
  change a * q₁ i t + b * q₂ i t = pv.psi i * (a * p₁ i t + b * p₂ i t)
  rw [hq₁ i t, hq₂ i t]; ring

/-! ### 2. Energy storage unit model and closed-form unrolled state-of-charge dynamics -/

/-- Operational and physical parameters of battery energy storage units indexed by `ι`: charging and
discharging rate bounds $\underline{P}^{(B)}_{k,\phi}, \bar{P}^{(B)}_{k,\phi}$, power factor
$\psi^{(B)}_k$, storage efficiency $\kappa_k$, state-of-charge limits
$\underline{e}_{k,\phi}, E_{k,\phi}$, initial state of charge $e_{k,\phi}(0)$, and period duration
$\tau$. -/
@[ext]
structure EnergyStorage (ι : Type*) where
  /-- Minimum active power output (maximum charging rate) $\underline{P}^{(B)}_{k,\phi}$. -/
  pMin : ι → ℝ
  /-- Maximum active power output (maximum discharging rate) $\bar{P}^{(B)}_{k,\phi}$. -/
  pMax : ι → ℝ
  /-- Fixed power-factor ratio $\psi^{(B)}_k$. -/
  psi : ι → ℝ
  /-- Per-period energy retention efficiency factor $\kappa_k \in (0, 1]$. -/
  kappa : ι → ℝ
  /-- Minimum allowed state of charge $\underline{e}_{k,\phi}$. -/
  eMin : ι → ℝ
  /-- Energy storage capacity (maximum state of charge) $E_{k,\phi}$. -/
  eMax : ι → ℝ
  /-- Initial state of charge $e_{k,\phi}(0)$ prior to period $1$. -/
  eInit : ι → ℝ
  /-- Duration $\tau > 0$ of each discretized time period. -/
  tau : ℝ

/-- Physical well-formedness predicate for an energy storage unit: positive step length $\tau > 0$,
efficiency $0 < \kappa_i \le 1$, valid rate bounds $\underline{P}^{(B)}_i \le \bar{P}^{(B)}_i$, and
valid state-of-charge bounds $\underline{e}_i \le E_i$. -/
def IsWellFormedEnergyStorage {ι : Type*} (bat : EnergyStorage ι) : Prop :=
  0 < bat.tau ∧
    (∀ i, 0 < bat.kappa i ∧ bat.kappa i ≤ 1) ∧
    (∀ i, bat.pMin i ≤ bat.pMax i) ∧
    (∀ i, bat.eMin i ≤ bat.eMax i)

@[simp, grind =]
lemma isWellFormedEnergyStorage_iff {ι : Type*} {bat : EnergyStorage ι} :
    IsWellFormedEnergyStorage bat ↔
      0 < bat.tau ∧
        (∀ i, 0 < bat.kappa i ∧ bat.kappa i ≤ 1) ∧
        (∀ i, bat.pMin i ≤ bat.pMax i) ∧
        (∀ i, bat.eMin i ≤ bat.eMax i) := by rfl

/-- Active charging and discharging rate bounds
$\underline{P}^{(B)}_{k,\phi} \le p^{(B)}_{k,\phi}(t) \le \bar{P}^{(B)}_{k,\phi}$ for energy
storage units. -/
def IsBatteryRateBounded {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB : ι → Fin T → ℝ) : Prop :=
  ∀ i t, bat.pMin i ≤ pB i t ∧ pB i t ≤ bat.pMax i

@[simp, grind =]
lemma isBatteryRateBounded_iff {ι : Type*} {T : ℕ} {bat : EnergyStorage ι}
    {pB : ι → Fin T → ℝ} :
    IsBatteryRateBounded bat pB ↔ ∀ i t, bat.pMin i ≤ pB i t ∧ pB i t ≤ bat.pMax i := by rfl

/-- Constant power-factor reactive coupling
$q^{(B)}_{k,\phi}(t) = \psi^{(B)}_k p^{(B)}_{k,\phi}(t)$ for energy storage units. -/
def IsBatteryReactiveLinked {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB qB : ι → Fin T → ℝ) : Prop :=
  ∀ i t, qB i t = bat.psi i * pB i t

@[simp, grind =]
lemma isBatteryReactiveLinked_iff {ι : Type*} {T : ℕ} {bat : EnergyStorage ι}
    {pB qB : ι → Fin T → ℝ} :
    IsBatteryReactiveLinked bat pB qB ↔ ∀ i t, qB i t = bat.psi i * pB i t := by rfl

/-- Reactive power profile $q^{(B)}_{k,\phi}(t) = \psi^{(B)}_k p^{(B)}_{k,\phi}(t)$ induced by a
battery active power profile `pB`. -/
def batteryReactiveFromActive {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB : ι → Fin T → ℝ) : ι → Fin T → ℝ :=
  fun i t ↦ bat.psi i * pB i t

@[simp, grind =]
lemma batteryReactiveFromActive_apply {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB : ι → Fin T → ℝ) (i : ι) (t : Fin T) :
    batteryReactiveFromActive bat pB i t = bat.psi i * pB i t := by rfl

/-- Recursive battery state-of-charge trajectory after `t` periods, driven by 0-indexed dispatch
`pB i s` during period `s + 1` ($s \in \{0, \dots, t - 1\}$):
$e_{k,\phi}(t + 1) = \kappa_k e_{k,\phi}(t) - \tau p^{(B)}_{k,\phi}(t)$ with initial condition
$e_{k,\phi}(0) = e^{\mathrm{init}}_{k,\phi}$. -/
def batterySoC {ι : Type*} (bat : EnergyStorage ι) (pB : ι → ℕ → ℝ) (i : ι) : ℕ → ℝ
  | 0 => bat.eInit i
  | t + 1 => bat.kappa i * batterySoC bat pB i t - bat.tau * pB i t

@[simp, grind =]
lemma batterySoC_zero {ι : Type*} (bat : EnergyStorage ι) (pB : ι → ℕ → ℝ) (i : ι) :
    batterySoC bat pB i 0 = bat.eInit i := by rfl

@[simp, grind =]
lemma batterySoC_succ {ι : Type*} (bat : EnergyStorage ι) (pB : ι → ℕ → ℝ) (i : ι) (t : ℕ) :
    batterySoC bat pB i (t + 1) = bat.kappa i * batterySoC bat pB i t - bat.tau * pB i t := by rfl

/-- Closed-form geometric unrolling of the battery state-of-charge recurrence:
$$e_i(t) = \kappa_i^t e_i(0) - \tau \sum_{s = 0}^{t - 1} \kappa_i^{t - 1 - s} p^{(B)}_i(s).$$ -/
theorem batterySoC_eq_closed_form {ι : Type*} (bat : EnergyStorage ι) (pB : ι → ℕ → ℝ)
    (i : ι) (t : ℕ) :
    batterySoC bat pB i t =
      (bat.kappa i) ^ t * bat.eInit i -
        bat.tau * ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB i s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [batterySoC_succ, ih, Finset.sum_range_succ]
    have hsum :
        ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t + 1 - 1 - s) * pB i s =
          bat.kappa i * ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB i s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hlt : s < t := Finset.mem_range.1 hs
      have hexp : t + 1 - 1 - s = (t - 1 - s) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have hlast : (bat.kappa i) ^ (t + 1 - 1 - t) * pB i t = pB i t := by
      have hzero : t + 1 - 1 - t = 0 := by omega
      rw [hzero, pow_zero, one_mul]
    rw [hsum, hlast, pow_succ']; ring

/-- Under zero active power dispatch, the battery state of charge decays geometrically as
$\kappa_i^t e_i(0)$. -/
@[simp, grind =]
lemma batterySoC_zero_profile {ι : Type*} (bat : EnergyStorage ι) (i : ι) (t : ℕ) :
    batterySoC bat 0 i t = (bat.kappa i) ^ t * bat.eInit i := by
  rw [batterySoC_eq_closed_form]; simp

/-- Affine combination law for `batterySoC`: for scalar weights `a + b = 1`, the state-of-charge
trajectory of `a • pB₁ + b • pB₂` equals the affine combination of the individual trajectories. -/
theorem batterySoC_affine_combo {ι : Type*} (bat : EnergyStorage ι) (pB₁ pB₂ : ι → ℕ → ℝ)
    (i : ι) (t : ℕ) {a b : ℝ} (hab : a + b = 1) :
    batterySoC bat (a • pB₁ + b • pB₂) i t =
      a * batterySoC bat pB₁ i t + b * batterySoC bat pB₂ i t := by
  rw [batterySoC_eq_closed_form, batterySoC_eq_closed_form, batterySoC_eq_closed_form]
  have hsum :
      ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * (a • pB₁ + b • pB₂) i s =
        a * (∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB₁ i s) +
          b * (∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB₂ i s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]
  calc
    (bat.kappa i) ^ t * bat.eInit i -
        bat.tau *
          (a * ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB₁ i s +
            b * ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB₂ i s) =
      (a + b) * ((bat.kappa i) ^ t * bat.eInit i) -
        bat.tau *
          (a * ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB₁ i s +
            b * ∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB₂ i s) := by
      rw [hab, one_mul]
    _ = _ := by ring

/-- Higher discharging power monotonically lowers the battery state of charge whenever
$\tau \ge 0$ and $\kappa_i \ge 0$. -/
theorem batterySoC_antitone {ι : Type*} (bat : EnergyStorage ι) {pB₁ pB₂ : ι → ℕ → ℝ}
    {i : ι} {t : ℕ} (htau : 0 ≤ bat.tau) (hkappa : 0 ≤ bat.kappa i)
    (hle : ∀ s < t, pB₁ i s ≤ pB₂ i s) :
    batterySoC bat pB₂ i t ≤ batterySoC bat pB₁ i t := by
  rw [batterySoC_eq_closed_form, batterySoC_eq_closed_form]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ htau) _
  exact Finset.sum_le_sum fun s hs ↦
    mul_le_mul_of_nonneg_left (hle s (Finset.mem_range.1 hs)) (pow_nonneg hkappa _)

/-- State-of-charge limit constraint $\underline{e}_i \le e_i(t) \le E_i$ across time steps
$t \in \{1, \ldots, T\}$. -/
def IsBatterySoCBounded {ι : Type*} (bat : EnergyStorage ι) (T : ℕ)
    (pB : ι → ℕ → ℝ) : Prop :=
  ∀ i, ∀ t ∈ Finset.Icc 1 T,
    bat.eMin i ≤ batterySoC bat pB i t ∧ batterySoC bat pB i t ≤ bat.eMax i

/-- Pointwise characterization of `IsBatterySoCBounded`. -/
@[simp, grind =]
lemma isBatterySoCBounded_iff {ι : Type*} {bat : EnergyStorage ι} {T : ℕ}
    {pB : ι → ℕ → ℝ} :
    IsBatterySoCBounded bat T pB ↔
      ∀ i, ∀ t ∈ Finset.Icc 1 T,
        bat.eMin i ≤ batterySoC bat pB i t ∧ batterySoC bat pB i t ≤ bat.eMax i := by rfl

/-- Equivalence of the battery state-of-charge bounds $\underline{e}_i \le e_i(t) \le E_i$ to
explicit two-sided linear inequalities on the active power trajectory $p^{(B)}_i$. -/
theorem isBatterySoCBounded_iff_linear_ineq {ι : Type*} (bat : EnergyStorage ι) (T : ℕ)
    (pB : ι → ℕ → ℝ) :
    IsBatterySoCBounded bat T pB ↔
      ∀ i, ∀ t ∈ Finset.Icc 1 T,
        bat.tau * (∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB i s) ≤
            (bat.kappa i) ^ t * bat.eInit i - bat.eMin i ∧
          -(bat.tau * (∑ s ∈ Finset.range t, (bat.kappa i) ^ (t - 1 - s) * pB i s)) ≤
            bat.eMax i - (bat.kappa i) ^ t * bat.eInit i := by
  refine forall_congr' fun i ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [batterySoC_eq_closed_form]
  constructor <;> (rintro ⟨hlow, hhigh⟩; constructor <;> linarith)

/-- Finite-horizon battery state of charge after period `t : Fin T` (corresponding to discrete step
`(t : ℕ) + 1`). -/
def batterySoCFin {ι : Type*} {T : ℕ} (bat : EnergyStorage ι) (pB : ι → Fin T → ℝ)
    (i : ι) (t : Fin T) : ℝ :=
  batterySoC bat (extendFinProfile pB) i ((t : ℕ) + 1)

lemma batterySoCFin_def {ι : Type*} {T : ℕ} (bat : EnergyStorage ι) (pB : ι → Fin T → ℝ)
    (i : ι) (t : Fin T) :
    batterySoCFin bat pB i t = batterySoC bat (extendFinProfile pB) i ((t : ℕ) + 1) := by rfl

/-- Closed-form unrolling of `batterySoCFin` for a finite-horizon profile `pB : ι → Fin T → ℝ`. -/
theorem batterySoCFin_eq_closed_form {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB : ι → Fin T → ℝ) (i : ι) (t : Fin T) :
    batterySoCFin bat pB i t =
      (bat.kappa i) ^ ((t : ℕ) + 1) * bat.eInit i -
        bat.tau *
          ∑ s ∈ Finset.range ((t : ℕ) + 1),
            (bat.kappa i) ^ ((t : ℕ) - s) * extendFinProfile pB i s := by
  rw [batterySoCFin, batterySoC_eq_closed_form]; simp

/-- Finite-horizon battery state-of-charge bounds $\underline{e}_i \le e_i(t) \le E_i$ for all
`t : Fin T`. -/
def IsBatterySoCBoundedFin {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB : ι → Fin T → ℝ) : Prop :=
  ∀ i (t : Fin T),
    bat.eMin i ≤ batterySoCFin bat pB i t ∧ batterySoCFin bat pB i t ≤ bat.eMax i

@[simp, grind =]
lemma isBatterySoCBoundedFin_iff {ι : Type*} {T : ℕ} {bat : EnergyStorage ι}
    {pB : ι → Fin T → ℝ} :
    IsBatterySoCBoundedFin bat pB ↔
      ∀ i (t : Fin T),
        bat.eMin i ≤ batterySoCFin bat pB i t ∧ batterySoCFin bat pB i t ≤ bat.eMax i := by rfl

/-- Complete finite-horizon operational feasibility of a battery dispatch pair `(pB, qB)`. -/
def IsBatteryFeasibleFin {ι : Type*} {T : ℕ} (bat : EnergyStorage ι)
    (pB qB : ι → Fin T → ℝ) : Prop :=
  IsBatteryRateBounded bat pB ∧
    IsBatteryReactiveLinked bat pB qB ∧
    IsBatterySoCBoundedFin bat pB

@[simp, grind =]
lemma isBatteryFeasibleFin_iff {ι : Type*} {T : ℕ} {bat : EnergyStorage ι}
    {pB qB : ι → Fin T → ℝ} :
    IsBatteryFeasibleFin bat pB qB ↔
      IsBatteryRateBounded bat pB ∧
        IsBatteryReactiveLinked bat pB qB ∧
        IsBatterySoCBoundedFin bat pB := by rfl

/-- The set of finite-horizon feasible battery active-reactive profiles `(pB, qB)` is convex. -/
theorem convex_setOf_isBatteryFeasibleFin {ι : Type*} {T : ℕ} (bat : EnergyStorage ι) :
    Convex ℝ {pq : (ι → Fin T → ℝ) × (ι → Fin T → ℝ) | IsBatteryFeasibleFin bat pq.1 pq.2} := by
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁, hs₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂, hs₂⟩ a b ha hb hab
  dsimp only at hp₁ hq₁ hs₁ hp₂ hq₂ hs₂
  refine ⟨fun i t ↦ convex_combo_bounds ha hb hab (hp₁ i t) (hp₂ i t),
    fun i t ↦ ?_, fun i t ↦ ?_⟩
  · change a * q₁ i t + b * q₂ i t = bat.psi i * (a * p₁ i t + b * p₂ i t)
    rw [hq₁ i t, hq₂ i t]; ring
  · change bat.eMin i ≤ batterySoCFin bat (a • p₁ + b • p₂) i t ∧
      batterySoCFin bat (a • p₁ + b • p₂) i t ≤ bat.eMax i
    have haff : batterySoCFin bat (a • p₁ + b • p₂) i t =
        a * batterySoCFin bat p₁ i t + b * batterySoCFin bat p₂ i t := by
      rw [batterySoCFin, extendFinProfile_affine_combo]
      exact batterySoC_affine_combo bat _ _ i _ hab
    rw [haff]
    exact convex_combo_bounds ha hb hab (hs₁ i t) (hs₂ i t)

/-! ### 3. HVAC system model and closed-form unrolled temperature response -/

/-- Operational and thermal parameters of building HVAC units indexed by `ι` over a finite horizon
`T`: active power capacity $\bar{P}^{(h)}_{k,\phi}(t)$, fixed power factor $\psi^{(h)}_k$, indoor
temperature comfort bounds $\underline{H}_k, \bar{H}_k$, building-environment thermal coefficients
$\alpha_k, \beta_k$, outdoor temperature forecast $H^{\mathrm{out}}_k(t)$, initial indoor
temperature $H^{\mathrm{in}}_k(0)$, and period duration $\tau$. -/
@[ext]
structure HVACUnit (ι : Type*) (T : ℕ) where
  /-- Maximum active power consumption $\bar{P}^{(h)}_{k,\phi}(t)$ at time `t`. -/
  pMax : ι → Fin T → ℝ
  /-- Fixed power-factor ratio $\psi^{(h)}_k$. -/
  psi : ι → ℝ
  /-- Minimum acceptable indoor temperature $\underline{H}_k$. -/
  hMin : ι → ℝ
  /-- Maximum acceptable indoor temperature $\bar{H}_k$. -/
  hMax : ι → ℝ
  /-- Thermal relaxation parameter $\alpha_k$ toward outdoor ambient temperature. -/
  alpha : ι → ℝ
  /-- Thermal conversion parameter $\beta_k$ per unit of HVAC energy consumed. -/
  beta : ι → ℝ
  /-- Outdoor ambient temperature forecast $H^{\mathrm{out}}_k(t)$ across the horizon `Fin T`. -/
  hOut : ι → Fin T → ℝ
  /-- Initial indoor temperature $H^{\mathrm{in}}_k(0)$. -/
  hInit : ι → ℝ
  /-- Duration $\tau$ of each discretized time period. -/
  tau : ℝ

/-- HVAC active power consumption bounds
$0 \le p^{(h)}_{k,\phi}(t) \le \bar{P}^{(h)}_{k,\phi}(t)$. -/
def IsHVACRateBounded {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → Fin T → ℝ) : Prop :=
  ∀ i t, 0 ≤ pH i t ∧ pH i t ≤ unit.pMax i t

@[simp, grind =]
lemma isHVACRateBounded_iff {ι : Type*} {T : ℕ} {unit : HVACUnit ι T}
    {pH : ι → Fin T → ℝ} :
    IsHVACRateBounded unit pH ↔ ∀ i t, 0 ≤ pH i t ∧ pH i t ≤ unit.pMax i t := by rfl

/-- Constant power-factor reactive coupling $q^{(h)}_{k,\phi}(t) = \psi^{(h)}_k p^{(h)}_{k,\phi}(t)$
for HVAC systems. -/
def IsHVACReactiveLinked {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH qH : ι → Fin T → ℝ) : Prop :=
  ∀ i t, qH i t = unit.psi i * pH i t

@[simp, grind =]
lemma isHVACReactiveLinked_iff {ι : Type*} {T : ℕ} {unit : HVACUnit ι T}
    {pH qH : ι → Fin T → ℝ} :
    IsHVACReactiveLinked unit pH qH ↔ ∀ i t, qH i t = unit.psi i * pH i t := by rfl

/-- Reactive power demand $q^{(h)}_{k,\phi}(t) = \psi^{(h)}_k p^{(h)}_{k,\phi}(t)$ induced by an
HVAC active power profile `pH`. -/
def hvacReactiveFromActive {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → Fin T → ℝ) : ι → Fin T → ℝ :=
  fun i t ↦ unit.psi i * pH i t

@[simp, grind =]
lemma hvacReactiveFromActive_apply {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → Fin T → ℝ) (i : ι) (t : Fin T) :
    hvacReactiveFromActive unit pH i t = unit.psi i * pH i t := by rfl

/-- Recursive indoor temperature trajectory after `t` periods, driven by 0-indexed dispatch
`pH i s` during period `s + 1` ($s \in \{0, \dots, t - 1\}$):
$$H^{\mathrm{in}}_k(t + 1) = H^{\mathrm{in}}_k(t) +
  \alpha_k (H^{\mathrm{out}}_k(t) - H^{\mathrm{in}}_k(t)) + \tau \beta_k p^{(h)}_{k,\phi}(t)$$
starting from $H^{\mathrm{in}}_k(0) = H^{\mathrm{init}}_k$. -/
def hvacIndoorTemp {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → ℕ → ℝ) (i : ι) :
    ℕ → ℝ
  | 0 => unit.hInit i
  | t + 1 =>
      hvacIndoorTemp unit pH i t +
        unit.alpha i * (extendFinProfile unit.hOut i t - hvacIndoorTemp unit pH i t) +
        unit.tau * unit.beta i * pH i t

@[simp, grind =]
lemma hvacIndoorTemp_zero {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → ℕ → ℝ)
    (i : ι) : hvacIndoorTemp unit pH i 0 = unit.hInit i := by rfl

@[simp, grind =]
lemma hvacIndoorTemp_succ {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → ℕ → ℝ)
    (i : ι) (t : ℕ) :
    hvacIndoorTemp unit pH i (t + 1) =
      hvacIndoorTemp unit pH i t +
        unit.alpha i * (extendFinProfile unit.hOut i t - hvacIndoorTemp unit pH i t) +
        unit.tau * unit.beta i * pH i t := by rfl

/-- First-order linear recurrence form of the HVAC indoor temperature dynamics:
$H^{\mathrm{in}}_i(t + 1) = (1 - \alpha_i) H^{\mathrm{in}}_i(t) + \alpha_i H^{\mathrm{out}}_i(t)
+ \tau \beta_i p^{(h)}_i(t)$. -/
theorem hvacIndoorTemp_succ_eq {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → ℕ → ℝ)
    (i : ι) (t : ℕ) :
    hvacIndoorTemp unit pH i (t + 1) =
      (1 - unit.alpha i) * hvacIndoorTemp unit pH i t +
        unit.alpha i * extendFinProfile unit.hOut i t +
        unit.tau * unit.beta i * pH i t := by
  rw [hvacIndoorTemp_succ]; ring

/-- Closed-form unrolled indoor temperature trajectory:
$$H^{\mathrm{in}}_i(t) = (1 - \alpha_i)^t H^{\mathrm{in}}_i(0) +
  \sum_{s = 0}^{t - 1} (1 - \alpha_i)^{t - 1 - s}
    \left(\alpha_i H^{\mathrm{out}}_i(s) + \tau \beta_i p^{(h)}_i(s)\right).$$ -/
theorem hvacIndoorTemp_eq_closed_form {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → ℕ → ℝ) (i : ι) (t : ℕ) :
    hvacIndoorTemp unit pH i t =
      (1 - unit.alpha i) ^ t * unit.hInit i +
        ∑ s ∈ Finset.range t,
          (1 - unit.alpha i) ^ (t - 1 - s) *
            (unit.alpha i * extendFinProfile unit.hOut i s + unit.tau * unit.beta i * pH i s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hvacIndoorTemp_succ_eq, ih, Finset.sum_range_succ]
    have hsum :
        ∑ s ∈ Finset.range t,
          (1 - unit.alpha i) ^ (t + 1 - 1 - s) *
            (unit.alpha i * extendFinProfile unit.hOut i s + unit.tau * unit.beta i * pH i s) =
          (1 - unit.alpha i) *
            ∑ s ∈ Finset.range t,
              (1 - unit.alpha i) ^ (t - 1 - s) *
                (unit.alpha i * extendFinProfile unit.hOut i s +
                  unit.tau * unit.beta i * pH i s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hlt : s < t := Finset.mem_range.1 hs
      have hexp : t + 1 - 1 - s = (t - 1 - s) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have hlast :
        (1 - unit.alpha i) ^ (t + 1 - 1 - t) *
          (unit.alpha i * extendFinProfile unit.hOut i t + unit.tau * unit.beta i * pH i t) =
          unit.alpha i * extendFinProfile unit.hOut i t + unit.tau * unit.beta i * pH i t := by
      have hzero : t + 1 - 1 - t = 0 := by omega
      rw [hzero, pow_zero, one_mul]
    rw [hsum, hlast, pow_succ']; ring

/-- Autonomous indoor temperature trajectory under zero HVAC power consumption ($p^{(h)} = 0$),
driven solely by the initial indoor temperature and outdoor ambient temperature. -/
def hvacAutonomousTemp {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (i : ι) (t : ℕ) : ℝ :=
  hvacIndoorTemp unit 0 i t

lemma hvacAutonomousTemp_def {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (i : ι) (t : ℕ) :
    hvacAutonomousTemp unit i t = hvacIndoorTemp unit 0 i t := by rfl

/-- Exact affine decomposition of `hvacIndoorTemp` into autonomous thermal drift
`hvacAutonomousTemp` plus a linear convolution of the HVAC active power profile `pH`. -/
theorem hvacIndoorTemp_eq_autonomous_add_control {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → ℕ → ℝ) (i : ι) (t : ℕ) :
    hvacIndoorTemp unit pH i t =
      hvacAutonomousTemp unit i t +
        unit.tau * unit.beta i *
          ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH i s := by
  rw [hvacAutonomousTemp, hvacIndoorTemp_eq_closed_form, hvacIndoorTemp_eq_closed_form]
  have hsplit :
      ∑ s ∈ Finset.range t,
        (1 - unit.alpha i) ^ (t - 1 - s) *
          (unit.alpha i * extendFinProfile unit.hOut i s + unit.tau * unit.beta i * pH i s) =
        (∑ s ∈ Finset.range t,
          (1 - unit.alpha i) ^ (t - 1 - s) * (unit.alpha i * extendFinProfile unit.hOut i s +
            unit.tau * unit.beta i * (0 : ι → ℕ → ℝ) i s)) +
          unit.tau * unit.beta i *
            ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH i s := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Pi.zero_apply]; ring
  rw [hsplit]; ring

/-- Affine combination law for `hvacIndoorTemp` when `a + b = 1`. -/
theorem hvacIndoorTemp_affine_combo {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH₁ pH₂ : ι → ℕ → ℝ) (i : ι) (t : ℕ) {a b : ℝ} (hab : a + b = 1) :
    hvacIndoorTemp unit (a • pH₁ + b • pH₂) i t =
      a * hvacIndoorTemp unit pH₁ i t + b * hvacIndoorTemp unit pH₂ i t := by
  rw [hvacIndoorTemp_eq_autonomous_add_control, hvacIndoorTemp_eq_autonomous_add_control,
    hvacIndoorTemp_eq_autonomous_add_control]
  have hsum :
      ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * (a • pH₁ + b • pH₂) i s =
        a * (∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH₁ i s) +
          b * (∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH₂ i s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]
  calc
    hvacAutonomousTemp unit i t +
        unit.tau * unit.beta i *
          (a * ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH₁ i s +
            b * ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH₂ i s) =
      (a + b) * hvacAutonomousTemp unit i t +
        unit.tau * unit.beta i *
          (a * ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH₁ i s +
            b * ∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH₂ i s) := by
      rw [hab, one_mul]
    _ = _ := by ring

/-- Indoor comfort temperature constraint $\underline{H}_i \le H^{\mathrm{in}}_i(t) \le \bar{H}_i$
across time periods $t \in \{1, \ldots, T\}$. -/
def IsHVACTempBounded {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → ℕ → ℝ) : Prop :=
  ∀ i, ∀ t ∈ Finset.Icc 1 T,
    unit.hMin i ≤ hvacIndoorTemp unit pH i t ∧ hvacIndoorTemp unit pH i t ≤ unit.hMax i

@[simp, grind =]
lemma isHVACTempBounded_iff {ι : Type*} {T : ℕ} {unit : HVACUnit ι T}
    {pH : ι → ℕ → ℝ} :
    IsHVACTempBounded unit pH ↔
      ∀ i, ∀ t ∈ Finset.Icc 1 T,
        unit.hMin i ≤ hvacIndoorTemp unit pH i t ∧
          hvacIndoorTemp unit pH i t ≤ unit.hMax i := by rfl

/-- Equivalence of the indoor temperature comfort bounds
$\underline{H}_i \le H^{\mathrm{in}}_i(t) \le \bar{H}_i$ to explicit two-sided linear inequalities
on the HVAC active power profile $p^{(h)}_i$. -/
theorem isHVACTempBounded_iff_linear_ineq {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → ℕ → ℝ) :
    IsHVACTempBounded unit pH ↔
      ∀ i, ∀ t ∈ Finset.Icc 1 T,
        unit.tau * unit.beta i *
            (∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH i s) ≤
          unit.hMax i - hvacAutonomousTemp unit i t ∧
        -(unit.tau * unit.beta i *
            (∑ s ∈ Finset.range t, (1 - unit.alpha i) ^ (t - 1 - s) * pH i s)) ≤
          hvacAutonomousTemp unit i t - unit.hMin i := by
  refine forall_congr' fun i ↦ forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  rw [hvacIndoorTemp_eq_autonomous_add_control]
  constructor <;> (rintro ⟨hlow, hhigh⟩; constructor <;> linarith)

/-- Finite-horizon indoor temperature after period `t : Fin T` (corresponding to discrete step
`(t : ℕ) + 1`). -/
def hvacIndoorTempFin {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → Fin T → ℝ)
    (i : ι) (t : Fin T) : ℝ :=
  hvacIndoorTemp unit (extendFinProfile pH) i ((t : ℕ) + 1)

lemma hvacIndoorTempFin_def {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) (pH : ι → Fin T → ℝ)
    (i : ι) (t : Fin T) :
    hvacIndoorTempFin unit pH i t =
      hvacIndoorTemp unit (extendFinProfile pH) i ((t : ℕ) + 1) := by rfl

/-- Closed-form unrolling of `hvacIndoorTempFin` into autonomous drift plus active-power
convolution. -/
theorem hvacIndoorTempFin_eq_autonomous_add_control {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → Fin T → ℝ) (i : ι) (t : Fin T) :
    hvacIndoorTempFin unit pH i t =
      hvacAutonomousTemp unit i ((t : ℕ) + 1) +
        unit.tau * unit.beta i *
          ∑ s ∈ Finset.range ((t : ℕ) + 1),
            (1 - unit.alpha i) ^ ((t : ℕ) - s) * extendFinProfile pH i s := by
  rw [hvacIndoorTempFin, hvacIndoorTemp_eq_autonomous_add_control]; simp

/-- Finite-horizon indoor comfort temperature bounds
$\underline{H}_i \le H^{\mathrm{in}}_i(t) \le \bar{H}_i$ for all `t : Fin T`. -/
def IsHVACTempBoundedFin {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH : ι → Fin T → ℝ) : Prop :=
  ∀ i (t : Fin T),
    unit.hMin i ≤ hvacIndoorTempFin unit pH i t ∧ hvacIndoorTempFin unit pH i t ≤ unit.hMax i

@[simp, grind =]
lemma isHVACTempBoundedFin_iff {ι : Type*} {T : ℕ} {unit : HVACUnit ι T}
    {pH : ι → Fin T → ℝ} :
    IsHVACTempBoundedFin unit pH ↔
      ∀ i (t : Fin T),
        unit.hMin i ≤ hvacIndoorTempFin unit pH i t ∧
          hvacIndoorTempFin unit pH i t ≤ unit.hMax i := by rfl

/-- Complete finite-horizon operational feasibility of an HVAC dispatch pair `(pH, qH)`. -/
def IsHVACFeasibleFin {ι : Type*} {T : ℕ} (unit : HVACUnit ι T)
    (pH qH : ι → Fin T → ℝ) : Prop :=
  IsHVACRateBounded unit pH ∧
    IsHVACReactiveLinked unit pH qH ∧
    IsHVACTempBoundedFin unit pH

@[simp, grind =]
lemma isHVACFeasibleFin_iff {ι : Type*} {T : ℕ} {unit : HVACUnit ι T}
    {pH qH : ι → Fin T → ℝ} :
    IsHVACFeasibleFin unit pH qH ↔
      IsHVACRateBounded unit pH ∧
        IsHVACReactiveLinked unit pH qH ∧
        IsHVACTempBoundedFin unit pH := by rfl

/-- The set of finite-horizon feasible HVAC active-reactive profiles `(pH, qH)` is convex. -/
theorem convex_setOf_isHVACFeasibleFin {ι : Type*} {T : ℕ} (unit : HVACUnit ι T) :
    Convex ℝ {pq : (ι → Fin T → ℝ) × (ι → Fin T → ℝ) | IsHVACFeasibleFin unit pq.1 pq.2} := by
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁, hs₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂, hs₂⟩ a b ha hb hab
  dsimp only at hp₁ hq₁ hs₁ hp₂ hq₂ hs₂
  refine ⟨fun i t ↦ convex_combo_bounds ha hb hab (hp₁ i t) (hp₂ i t),
    fun i t ↦ ?_, fun i t ↦ ?_⟩
  · change a * q₁ i t + b * q₂ i t = unit.psi i * (a * p₁ i t + b * p₂ i t)
    rw [hq₁ i t, hq₂ i t]; ring
  · change unit.hMin i ≤ hvacIndoorTempFin unit (a • p₁ + b • p₂) i t ∧
      hvacIndoorTempFin unit (a • p₁ + b • p₂) i t ≤ unit.hMax i
    have haff : hvacIndoorTempFin unit (a • p₁ + b • p₂) i t =
        a * hvacIndoorTempFin unit p₁ i t + b * hvacIndoorTempFin unit p₂ i t := by
      rw [hvacIndoorTempFin, extendFinProfile_affine_combo]
      exact hvacIndoorTemp_affine_combo unit _ _ i _ hab
    rw [haff]
    exact convex_combo_bounds ha hb hab (hs₁ i t) (hs₂ i t)

end Papers.arxiv_2207_12685
