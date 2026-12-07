module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Viet-Anh Le, Andreas
   A. Malikopoulos, "A Safety-Prioritized Receding Horizon Control Framework for Platoon
   Formation in a Mixed Traffic Environment", arXiv:2205.10673 (v2),
   https://arxiv.org/abs/2205.10673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Mixed-Traffic Vehicle Dynamics, Safety, and Platoon Formation Model

This module formalizes, under standard Lean axioms, the mixed-traffic modeling framework of
`arXiv:2205.10673v2` for indirectly forming a platoon of human-driven vehicles (HDVs) behind a
leading connected and automated vehicle (CAV) on a single lane, optionally behind an external
preceding vehicle (PV).

## Main declarations

* **Vehicle index sets and lane-change re-indexing**:
  `vehicleSet`, `hdvSet`, `platoonSet`, `laneExitOldIndex`, `laneExitUpdatedId`, and
  `laneEntryNewIndex`, with cardinality, nonemptiness, no-PV restriction, and bijective
  re-indexing across HDV lane exits and lane entries.
* **Longitudinal vehicle kinematics and compact constraint intervals**:
  `icc_nonempty_complete_totallyBounded_compact`, `IsSmoothVehicleTrajectoryOn`, and
  `IsVehicleTrajectoryOn`, with fundamental-theorem-of-calculus integral representations,
  concatenation, constant-acceleration constructors, and velocity/position monotonicity bounds.
* **Safe following gap, headway, approach rate, and rear-end safety**:
  `safeGap`, `headway`, `approachRate`, `vehicleSafeGap`, `IsRearEndSafeAt`, leader-follower
  telescoping sum identities (`sum_hdvSet_headway`, `sum_hdvSet_vehicleSafeGap`), strict bumper
  ordering under rear-end safety, and time-derivative laws along vehicle trajectories.
* **Car-following feedback and Optimal Velocity Model (OVM)**:
  `IsCarFollowingPolicyOn`, `ovmEquilibriumSpeed`, `ovmControlLaw`, `ovmFeedbackLaw`, and
  `ovmVehicleAccel`, with strict `(0, v_d)` speed bounds, strict monotonicity in spacing error
  and approach rate, and the free-road `Δp → +∞` limit.
* **Zero-delay state information set**:
  `informationSet`, with exact coordinatewise recovery and congruence for headways, approach
  rates, safe gaps, and rear-end safety across the vehicle group.
* **Platoon formation, RMSE relaxations, and control objective**:
  `IsConventionalPlatoonFrom` (`headway_ne_of_heterogeneous_safeGap` and
  `not_isConventionalPlatoonFrom_of_heterogeneous`), `IsPlatoonFormedAtOn`, `IsPlatoonFormedAt`,
  `IsFullPlatoonFormedAt`, `platoonSpacingRmse`, `platoonMeanSpeed`, `platoonSpeedRmse`,
  `IsRmsePlatoonFormedFrom`, `IsPlatoonControlSolution`, and
  `exists_heterogeneous_platoonControlSolution`.

## Source correspondence

* `main.tex`, Remarks 1–2, and
  lane-change re-indexing examples: `vehicleSet`, `hdvSet`, `platoonSet`, `hdvSet_nonempty_iff`,
  `vehicleSet_erase_zero`, `laneExitOldIndex`, `laneExitUpdatedId`, `laneEntryNewIndex`.
* `main.tex`, `\label{eq:dynamics_pv}` and
  `\label{eq:state_control_constraints}`: `icc_nonempty_complete_totallyBounded_compact`,
  `IsSmoothVehicleTrajectoryOn`, `IsVehicleTrajectoryOn`.
* `main.tex`, and
  `\label{eq:rearend_constraint}`: `safeGap`, `headway`, `approachRate`, `vehicleSafeGap`,
  `IsRearEndSafeAt`.
* `main.tex`, and `\label{eq:V(s)}`: `IsCarFollowingPolicyOn`,
  `ovmEquilibriumSpeed`, `ovmControlLaw`, `ovmFeedbackLaw`, `ovmVehicleAccel`.
* `main.tex`, `\label{def:information-set}` and `\label{assum:4}`:
  `informationSet` and exact observable recovery lemmas.
* `main.tex`, and `\label{prob:1}`: `IsConventionalPlatoonFrom`,
  `IsPlatoonFormedAtOn`, `IsPlatoonFormedAt`, `IsFullPlatoonFormedAt`, `platoonSpacingRmse`,
  `platoonMeanSpeed`, `platoonSpeedRmse`, `IsRmsePlatoonFormedFrom`, `IsPlatoonControlSolution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_10673

/-! ### 1. Vehicle Index Sets and Lane-Change Re-Indexing -/

/-- Set `\mathcal{N} = \{0, 1, \dots, N\}` of all vehicles in the mixed-traffic scenario. -/
def vehicleSet (N : ℕ) : Finset ℕ := Finset.Icc 0 N

theorem vehicleSet_def (N : ℕ) : vehicleSet N = Finset.Icc 0 N := rfl

@[simp, grind =]
theorem mem_vehicleSet {N i : ℕ} : i ∈ vehicleSet N ↔ i ≤ N := by simp [vehicleSet]

@[simp]
theorem card_vehicleSet (N : ℕ) : (vehicleSet N).card = N + 1 := by simp [vehicleSet]

theorem vehicleSet_nonempty (N : ℕ) : (vehicleSet N).Nonempty := ⟨0, by simp⟩

/-- Set `\mathcal{N}_{\mathrm{HDV}} = \{2, \dots, N\}` of HDVs following the ego CAV. -/
def hdvSet (N : ℕ) : Finset ℕ := Finset.Icc 2 N

theorem hdvSet_def (N : ℕ) : hdvSet N = Finset.Icc 2 N := rfl

@[simp, grind =]
theorem mem_hdvSet {N i : ℕ} : i ∈ hdvSet N ↔ 2 ≤ i ∧ i ≤ N := by simp [hdvSet]

theorem hdvSet_subset_vehicleSet (N : ℕ) : hdvSet N ⊆ vehicleSet N :=
  fun _ hi ↦ mem_vehicleSet.mpr (mem_hdvSet.mp hi).2

@[simp]
theorem card_hdvSet (N : ℕ) : (hdvSet N).card = N - 1 := by rw [hdvSet, Nat.card_Icc]; omega

/-- Nonemptiness of the HDV follower set `\mathcal{N}_{\mathrm{HDV}}` holds iff `2 ≤ N`. -/
@[simp, grind =]
theorem hdvSet_nonempty_iff {N : ℕ} : (hdvSet N).Nonempty ↔ 2 ≤ N := by
  rw [hdvSet, Finset.nonempty_Icc]

theorem hdvSet_eq_empty_iff {N : ℕ} : hdvSet N = ∅ ↔ N ≤ 1 := by
  rw [← Finset.not_nonempty_iff_eq_empty, hdvSet_nonempty_iff]; omega

/-- Set `\mathcal{N}_p = \{1\} \cup \mathcal{N}_{\mathrm{HDV}}` of vehicles forming the platoon. -/
def platoonSet (N : ℕ) : Finset ℕ := {1} ∪ hdvSet N

theorem platoonSet_def (N : ℕ) : platoonSet N = {1} ∪ hdvSet N := rfl

@[simp, grind =]
theorem mem_platoonSet {N i : ℕ} : i ∈ platoonSet N ↔ i = 1 ∨ (2 ≤ i ∧ i ≤ N) := by
  simp [platoonSet]

theorem hdvSet_subset_platoonSet (N : ℕ) : hdvSet N ⊆ platoonSet N := Finset.subset_union_right

theorem platoonSet_nonempty (N : ℕ) : (platoonSet N).Nonempty := ⟨1, by simp⟩

/-- When `1 ≤ N`, `{1} ∪ \mathcal{N}_{\mathrm{HDV}}` coincides with `{1, …, N}`. -/
theorem platoonSet_eq_Icc {N : ℕ} (hN : 1 ≤ N) : platoonSet N = Finset.Icc 1 N := by
  ext i; simp only [mem_platoonSet, Finset.mem_Icc]; omega

theorem mem_platoonSet_iff_Icc {N i : ℕ} (hN : 1 ≤ N) : i ∈ platoonSet N ↔ 1 ≤ i ∧ i ≤ N := by
  rw [platoonSet_eq_Icc hN, Finset.mem_Icc]

theorem platoonSet_subset_vehicleSet {N : ℕ} (hN : 1 ≤ N) : platoonSet N ⊆ vehicleSet N :=
  fun _ hi ↦ mem_vehicleSet.mpr ((mem_platoonSet_iff_Icc hN).mp hi).2

theorem card_platoonSet {N : ℕ} (hN : 1 ≤ N) : (platoonSet N).card = N := by
  rw [platoonSet_eq_Icc hN, Nat.card_Icc]; omega

/-- Removing PV `0` from `\mathcal{N}` yields `\mathcal{N}_p` when `1 ≤ N` (no-PV case). -/
theorem vehicleSet_erase_zero {N : ℕ} (hN : 1 ≤ N) : (vehicleSet N).erase 0 = platoonSet N := by
  ext i; rw [Finset.mem_erase, mem_vehicleSet, mem_platoonSet_iff_Icc hN]; omega

theorem platoonSet_erase_one (N : ℕ) : (platoonSet N).erase 1 = hdvSet N := by
  ext i; simp only [Finset.mem_erase, mem_platoonSet, mem_hdvSet]; omega

/-- Original HDV identity corresponding to updated index `i` after HDV `r` exits the lane. -/
def laneExitOldIndex (r i : ℕ) : ℕ := if i < r then i else i + 1

theorem laneExitOldIndex_def (r i : ℕ) : laneExitOldIndex r i = if i < r then i else i + 1 := rfl

@[simp, grind =]
theorem laneExitOldIndex_of_lt {r i : ℕ} (h : i < r) : laneExitOldIndex r i = i := by
  simp [laneExitOldIndex, h]

@[simp, grind =]
theorem laneExitOldIndex_of_le {r i : ℕ} (h : r ≤ i) : laneExitOldIndex r i = i + 1 := by
  simp [laneExitOldIndex, Nat.not_lt.mpr h]

/-- Updated HDV identity assigned to remaining HDV `j ≠ r` after HDV `r` leaves the lane. -/
def laneExitUpdatedId (r j : ℕ) : ℕ := if j < r then j else j - 1

theorem laneExitUpdatedId_def (r j : ℕ) : laneExitUpdatedId r j = if j < r then j else j - 1 := rfl

@[simp, grind =]
theorem laneExitUpdatedId_of_lt {r j : ℕ} (h : j < r) : laneExitUpdatedId r j = j := by
  simp [laneExitUpdatedId, h]

@[simp, grind =]
theorem laneExitUpdatedId_of_le {r j : ℕ} (h : r ≤ j) : laneExitUpdatedId r j = j - 1 := by
  simp [laneExitUpdatedId, Nat.not_lt.mpr h]

/-- Updated HDV identity of existing HDV `i` after an adjacent-lane HDV merges at ID `r`. -/
def laneEntryNewIndex (r i : ℕ) : ℕ := if i < r then i else i + 1

theorem laneEntryNewIndex_def (r i : ℕ) : laneEntryNewIndex r i = if i < r then i else i + 1 := rfl

@[simp, grind =]
theorem laneEntryNewIndex_of_lt {r i : ℕ} (h : i < r) : laneEntryNewIndex r i = i := by
  simp [laneEntryNewIndex, h]

@[simp, grind =]
theorem laneEntryNewIndex_of_le {r i : ℕ} (h : r ≤ i) : laneEntryNewIndex r i = i + 1 := by
  simp [laneEntryNewIndex, Nat.not_lt.mpr h]

theorem strictMono_laneExitOldIndex (r : ℕ) : StrictMono (laneExitOldIndex r) := by
  intro i j hij; simp only [laneExitOldIndex_def]; split_ifs <;> omega

theorem strictMono_laneEntryNewIndex (r : ℕ) : StrictMono (laneEntryNewIndex r) := by
  intro i j hij; simp only [laneEntryNewIndex_def]; split_ifs <;> omega

/-- Bijective re-indexing between `hdvSet (N - 1)` and `(hdvSet N).erase r` upon exit of `r`. -/
theorem image_laneExitOldIndex_hdvSet {N r : ℕ} (hr : r ∈ hdvSet N) :
    (hdvSet (N - 1)).image (laneExitOldIndex r) = (hdvSet N).erase r ∧
      ((hdvSet N).erase r).image (laneExitUpdatedId r) = hdvSet (N - 1) := by
  rw [mem_hdvSet] at hr; constructor
  · ext j; simp only [Finset.mem_image, mem_hdvSet, Finset.mem_erase, laneExitOldIndex_def]
    refine ⟨fun ⟨_, _, h⟩ ↦ by split_ifs at h <;> omega, fun ⟨hjr, hj2, hjN⟩ ↦ ?_⟩
    by_cases hlt : j < r
    · exact ⟨j, ⟨hj2, by omega⟩, by simp [hlt]⟩
    · exact ⟨j - 1, ⟨by omega, by omega⟩, by split_ifs <;> omega⟩
  · ext i; simp only [Finset.mem_image, Finset.mem_erase, mem_hdvSet, laneExitUpdatedId_def]
    refine ⟨fun ⟨_, _, h⟩ ↦ by split_ifs at h <;> omega, fun ⟨hi2, hiN⟩ ↦ ?_⟩
    by_cases hlt : i < r
    · exact ⟨i, ⟨by omega, hi2, by omega⟩, by simp [hlt]⟩
    · exact ⟨i + 1, ⟨by omega, by omega, by omega⟩, by split_ifs <;> omega⟩

/-- Inserting a merging HDV at ID `r ∈ \{2, …, N + 1\}` and shifting existing IDs yields
`hdvSet (N + 1)`. -/
theorem insert_image_laneEntryNewIndex_hdvSet {N r : ℕ} (hr : r ∈ Finset.Icc 2 (N + 1)) :
    insert r ((hdvSet N).image (laneEntryNewIndex r)) = hdvSet (N + 1) ∧
      r ∉ (hdvSet N).image (laneEntryNewIndex r) := by
  rw [Finset.mem_Icc] at hr; constructor
  · ext j; simp only [Finset.mem_insert, Finset.mem_image, mem_hdvSet, laneEntryNewIndex_def]
    refine ⟨?_, fun ⟨hj2, hjN⟩ ↦ ?_⟩
    · rintro (rfl | ⟨i, ⟨hi2, hiN⟩, rfl⟩)
      · exact ⟨hr.1, hr.2⟩
      · split_ifs <;> omega
    · rcases lt_trichotomy j r with hjlt | rfl | hjgt
      · exact Or.inr ⟨j, ⟨hj2, by omega⟩, by simp [hjlt]⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by split_ifs <;> omega⟩
  · simp only [Finset.mem_image, mem_hdvSet, laneEntryNewIndex_def]
    rintro ⟨i, _, hi_eq⟩; split_ifs at hi_eq <;> omega

/-- Explicit lane-change re-indexing examples starting from `hdvSet 4 = {2, 3, 4}`. -/
theorem laneChange_reindexing_examples :
    hdvSet 4 = {2, 3, 4} ∧ laneExitUpdatedId 3 4 = 3 ∧
      ((hdvSet 4).erase 3).image (laneExitUpdatedId 3) = {2, 3} ∧ hdvSet 3 = {2, 3} ∧
      laneEntryNewIndex 4 4 = 5 ∧
      insert 4 ((hdvSet 4).image (laneEntryNewIndex 4)) = {2, 3, 4, 5} ∧
      hdvSet 5 = {2, 3, 4, 5} := by
  have hset (n : ℕ) (s : Finset ℕ) (hs : ∀ i, (2 ≤ i ∧ i ≤ n) ↔ i ∈ s) : hdvSet n = s := by
    ext i; exact mem_hdvSet.trans (hs i)
  have h3 : hdvSet 3 = {2, 3} := hset 3 _ fun i ↦ by simp; omega
  have h4 : hdvSet 4 = {2, 3, 4} := hset 4 _ fun i ↦ by simp; omega
  have h5 : hdvSet 5 = {2, 3, 4, 5} := hset 5 _ fun i ↦ by simp; omega
  refine ⟨h4, by simp, ?_, h3, by simp, ?_, h5⟩
  · rw [(image_laneExitOldIndex_hdvSet (N := 4) (r := 3) (by simp)).2, h3]
  · rw [(insert_image_laneEntryNewIndex_hdvSet (N := 4) (r := 4) (by simp)).1, h5]

/-! ### 2. Continuous-Time Longitudinal Dynamics and Compact Constraint Sets -/

/-- Every closed bounded interval `[a, b]` (`a ≤ b`) is nonempty, complete, totally bounded, and
compact in `ℝ`. -/
theorem icc_nonempty_complete_totallyBounded_compact {a b : ℝ} (hab : a ≤ b) :
    (Set.Icc a b).Nonempty ∧ IsComplete (Set.Icc a b) ∧
      TotallyBounded (Set.Icc a b) ∧ IsCompact (Set.Icc a b) := by
  have htb := isCompact_iff_totallyBounded_isComplete.mp (isCompact_Icc (a := a) (b := b))
  exact ⟨Set.nonempty_Icc.mpr hab, htb.2, htb.1, isCompact_Icc⟩

/-- Smooth continuous-time double-integrator longitudinal kinematics `\dot{p}(t) = v(t)` and
`\dot{v}(t) = u(t)` on `s`. -/
def IsSmoothVehicleTrajectoryOn (p v u : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t

theorem isSmoothVehicleTrajectoryOn_def (p v u : ℝ → ℝ) (s : Set ℝ) :
    IsSmoothVehicleTrajectoryOn p v u s = (∀ t ∈ s, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t) :=
  rfl

@[simp, grind =]
theorem isSmoothVehicleTrajectoryOn_iff {p v u : ℝ → ℝ} {s : Set ℝ} :
    IsSmoothVehicleTrajectoryOn p v u s ↔ ∀ t ∈ s, HasDerivAt p (v t) t ∧ HasDerivAt v (u t) t :=
  Iff.rfl

/-- Integral longitudinal double-integrator kinematics on `[t₀, t₁]`. -/
def IsVehicleTrajectoryOn (p v u : ℝ → ℝ) (t₀ t₁ : ℝ) : Prop :=
  ContinuousOn v (Set.Icc t₀ t₁) ∧ (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt p (v t) t) ∧
    (∀ t ∈ Set.Icc t₀ t₁,
      IntervalIntegrable u MeasureTheory.volume t₀ t ∧ v t = v t₀ + ∫ τ in t₀..t, u τ)

theorem isVehicleTrajectoryOn_def (p v u : ℝ → ℝ) (t₀ t₁ : ℝ) :
    IsVehicleTrajectoryOn p v u t₀ t₁ =
      (ContinuousOn v (Set.Icc t₀ t₁) ∧ (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt p (v t) t) ∧
        (∀ t ∈ Set.Icc t₀ t₁,
          IntervalIntegrable u MeasureTheory.volume t₀ t ∧ v t = v t₀ + ∫ τ in t₀..t, u τ)) :=
  rfl

@[simp, grind =]
theorem isVehicleTrajectoryOn_iff {p v u : ℝ → ℝ} {t₀ t₁ : ℝ} :
    IsVehicleTrajectoryOn p v u t₀ t₁ ↔
      ContinuousOn v (Set.Icc t₀ t₁) ∧ (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt p (v t) t) ∧
        (∀ t ∈ Set.Icc t₀ t₁,
          IntervalIntegrable u MeasureTheory.volume t₀ t ∧ v t = v t₀ + ∫ τ in t₀..t, u τ) :=
  Iff.rfl

theorem IsVehicleTrajectoryOn.continuousOn_vel {p v u : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) : ContinuousOn v (Set.Icc t₀ t₁) := h.1

theorem IsVehicleTrajectoryOn.hasDerivAt_pos {p v u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) : HasDerivAt p (v t) t :=
  h.2.1 t ht

theorem IsVehicleTrajectoryOn.continuousOn_pos {p v u : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) : ContinuousOn p (Set.Icc t₀ t₁) :=
  fun _ ht ↦ (h.hasDerivAt_pos ht).continuousAt.continuousWithinAt

theorem IsVehicleTrajectoryOn.intervalIntegrable_control {p v u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    IntervalIntegrable u MeasureTheory.volume t₀ t := (h.2.2 t ht).1

theorem IsVehicleTrajectoryOn.vel_eq_add_integral {p v u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    v t = v t₀ + ∫ τ in t₀..t, u τ := (h.2.2 t ht).2

private lemma uIcc_subset_Icc_of_mem {t₀ t₁ t : ℝ} (ht : t ∈ Set.Icc t₀ t₁) :
    Set.uIcc t₀ t ⊆ Set.Icc t₀ t₁ := by
  rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2

private lemma IsVehicleTrajectoryOn.intervalIntegrable_vel {p v u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    IntervalIntegrable v MeasureTheory.volume t₀ t :=
  (h.continuousOn_vel.mono (uIcc_subset_Icc_of_mem ht)).intervalIntegrable

/-- Smooth longitudinal trajectories with continuous `u` satisfy `IsVehicleTrajectoryOn`. -/
theorem IsSmoothVehicleTrajectoryOn.isVehicleTrajectoryOn {p v u : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hsmooth : IsSmoothVehicleTrajectoryOn p v u (Set.Icc t₀ t₁))
    (hu : ContinuousOn u (Set.Icc t₀ t₁)) : IsVehicleTrajectoryOn p v u t₀ t₁ := by
  refine ⟨fun _ ht ↦ (hsmooth _ ht).2.continuousAt.continuousWithinAt,
    fun t ht ↦ (hsmooth t ht).1, fun t ht ↦ ?_⟩
  have hsub := uIcc_subset_Icc_of_mem ht
  have hint : IntervalIntegrable u MeasureTheory.volume t₀ t := (hu.mono hsub).intervalIntegrable
  refine ⟨hint, ?_⟩
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ (hsmooth τ (hsub hτ)).2) hint]

/-- Position integral formula `p(t) = p(t₀) + \int_{t₀}^t v(\tau)\,d\tau` along any trajectory. -/
theorem IsVehicleTrajectoryOn.pos_eq_add_integral {p v u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁) :
    p t = p t₀ + ∫ τ in t₀..t, v τ := by
  have hsub := uIcc_subset_Icc_of_mem ht
  linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ h.hasDerivAt_pos (hsub hτ)) (h.intervalIntegrable_vel ht)]

/-- Restriction of `IsVehicleTrajectoryOn` from `[t₀, t₁]` to `[s₀, s₁]`. -/
theorem IsVehicleTrajectoryOn.mono {p v u : ℝ → ℝ} {t₀ t₁ s₀ s₁ : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (hs₀ : t₀ ≤ s₀) (hs₁ : s₁ ≤ t₁) :
    IsVehicleTrajectoryOn p v u s₀ s₁ := by
  have hsub : Set.Icc s₀ s₁ ⊆ Set.Icc t₀ t₁ := Set.Icc_subset_Icc hs₀ hs₁
  refine ⟨h.continuousOn_vel.mono hsub, fun t ht ↦ h.hasDerivAt_pos (hsub ht), fun t ht ↦ ?_⟩
  have hs₀_mem : s₀ ∈ Set.Icc t₀ t₁ := ⟨hs₀, ht.1.trans (ht.2.trans hs₁)⟩
  have ht_mem : t ∈ Set.Icc t₀ t₁ := hsub ht
  have hint_sub : IntervalIntegrable u MeasureTheory.volume s₀ t :=
    (h.intervalIntegrable_control ht_mem).mono_set (by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le (hs₀.trans ht.1)]
      exact Set.Icc_subset_Icc_left hs₀)
  refine ⟨hint_sub, ?_⟩
  linarith [h.vel_eq_add_integral hs₀_mem, h.vel_eq_add_integral ht_mem,
    intervalIntegral.integral_add_adjacent_intervals
      (h.intervalIntegrable_control hs₀_mem) hint_sub]

/-- Concatenation of trajectories on `[t₀, t₁]` and `[t₁, t₂]` (`t₀ ≤ t₁ ≤ t₂`). -/
theorem IsVehicleTrajectoryOn.trans {p v u : ℝ → ℝ} {t₀ t₁ t₂ : ℝ}
    (h₁ : IsVehicleTrajectoryOn p v u t₀ t₁) (h₂ : IsVehicleTrajectoryOn p v u t₁ t₂)
    (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) : IsVehicleTrajectoryOn p v u t₀ t₂ := by
  have hunion : Set.Icc t₀ t₂ = Set.Icc t₀ t₁ ∪ Set.Icc t₁ t₂ :=
    (Set.Icc_union_Icc_eq_Icc ht₀₁ ht₁₂).symm
  refine ⟨hunion ▸ h₁.continuousOn_vel.union_of_isClosed h₂.continuousOn_vel isClosed_Icc
    isClosed_Icc, fun t ht ↦ (hunion ▸ ht).elim h₁.hasDerivAt_pos h₂.hasDerivAt_pos, fun t ht ↦ ?_⟩
  by_cases hle : t ≤ t₁
  · exact h₁.2.2 t ⟨ht.1, hle⟩
  · push Not at hle
    have ht₁_mem : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht₀₁, le_rfl⟩
    have ht_mem : t ∈ Set.Icc t₁ t₂ := ⟨hle.le, ht.2⟩
    have hint₁ := h₁.intervalIntegrable_control ht₁_mem
    have hint₂ := h₂.intervalIntegrable_control ht_mem
    refine ⟨hint₁.trans hint₂, ?_⟩
    linarith [h₁.vel_eq_add_integral ht₁_mem, h₂.vel_eq_add_integral ht_mem,
      intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]

private lemma hasDerivAt_quad_pos (p₀ v₀ a t₀ t : ℝ) :
    HasDerivAt (fun τ ↦ p₀ + v₀ * (τ - t₀) + (a / 2) * (τ - t₀) ^ 2) (v₀ + a * (t - t₀)) t := by
  have hsub : HasDerivAt (fun x ↦ x - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
  exact (((hasDerivAt_const t p₀).add (hsub.const_mul v₀)).add
    ((hsub.pow 2).const_mul (a / 2))).congr_deriv (by ring)

/-- Constant-acceleration trajectory constructor allowing switching values of `u` at `t₀, t₁`. -/
theorem isVehicleTrajectoryOn_of_const_accel {p v u : ℝ → ℝ} {t₀ t₁ v₀ a : ℝ}
    (hp : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt p (v t) t)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, v t = v₀ + a * (t - t₀))
    (hu : ∀ τ ∈ Set.Ioo t₀ t₁, u τ = a) : IsVehicleTrajectoryOn p v u t₀ t₁ := by
  refine ⟨ContinuousOn.congr (by fun_prop) hv, hp, fun t ht ↦ ?_⟩
  have heq : Set.EqOn (fun _ ↦ a) u (Set.uIoo t₀ t) := by
    rw [Set.uIoo_of_le ht.1]; exact fun τ hτ ↦ (hu τ ⟨hτ.1, hτ.2.trans_le ht.2⟩).symm
  refine ⟨intervalIntegrable_const.congr_uIoo heq, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo heq.symm, intervalIntegral.integral_const, smul_eq_mul,
    hv t ht, hv t₀ ⟨le_rfl, ht.1.trans ht.2⟩]; ring

/-- Upper speed bound along a vehicle trajectory when `u(τ) ≤ uUpper` on `[t₀, t]`. -/
theorem IsVehicleTrajectoryOn.vel_le_of_control_le {p v u : ℝ → ℝ} {t₀ t₁ t uUpper : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hu : ∀ τ ∈ Set.Icc t₀ t, u τ ≤ uUpper) : v t ≤ v t₀ + uUpper * (t - t₀) := by
  rw [h.vel_eq_add_integral ht]
  have hint_le := intervalIntegral.integral_mono_on ht.1
    (h.intervalIntegrable_control ht) intervalIntegrable_const hu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; linarith

/-- Lower speed bound along a vehicle trajectory when `uLower ≤ u(τ)` on `[t₀, t]`. -/
theorem IsVehicleTrajectoryOn.vel_ge_of_control_ge {p v u : ℝ → ℝ} {t₀ t₁ t uLower : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hu : ∀ τ ∈ Set.Icc t₀ t, uLower ≤ u τ) : v t₀ + uLower * (t - t₀) ≤ v t := by
  rw [h.vel_eq_add_integral ht]
  have hint_ge := intervalIntegral.integral_mono_on ht.1
    intervalIntegrable_const (h.intervalIntegrable_control ht) hu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge; linarith

/-- Upper position bound along a vehicle trajectory when `v(τ) ≤ vUpper` on `[t₀, t]`. -/
theorem IsVehicleTrajectoryOn.pos_le_of_vel_le {p v u : ℝ → ℝ} {t₀ t₁ t vUpper : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hv : ∀ τ ∈ Set.Icc t₀ t, v τ ≤ vUpper) : p t ≤ p t₀ + vUpper * (t - t₀) := by
  rw [h.pos_eq_add_integral ht]
  have hint_le := intervalIntegral.integral_mono_on ht.1
    (h.intervalIntegrable_vel ht) intervalIntegrable_const hv
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; linarith

/-- Lower position bound along a vehicle trajectory when `vLower ≤ v(τ)` on `[t₀, t]`. -/
theorem IsVehicleTrajectoryOn.pos_ge_of_vel_ge {p v u : ℝ → ℝ} {t₀ t₁ t vLower : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hv : ∀ τ ∈ Set.Icc t₀ t, vLower ≤ v τ) : p t₀ + vLower * (t - t₀) ≤ p t := by
  rw [h.pos_eq_add_integral ht]
  have hint_ge := intervalIntegral.integral_mono_on ht.1
    intervalIntegrable_const (h.intervalIntegrable_vel ht) hv
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge; linarith

private lemma integral_affine_eq (v₀ a t₀ t : ℝ) :
    ∫ τ in t₀..t, (v₀ + a * (τ - t₀)) = v₀ * (t - t₀) + (a / 2) * (t - t₀) ^ 2 := by
  have hint : IntervalIntegrable (fun τ ↦ v₀ + a * (τ - t₀)) MeasureTheory.volume t₀ t :=
    (by fun_prop : Continuous fun τ ↦ v₀ + a * (τ - t₀)).intervalIntegrable t₀ t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_quad_pos 0 v₀ a t₀ τ) hint]; ring

/-- Quadratic upper position bound along a vehicle trajectory when `u(τ) ≤ uUpper` on `[t₀, t]`. -/
theorem IsVehicleTrajectoryOn.pos_le_of_control_le {p v u : ℝ → ℝ} {t₀ t₁ t uUpper : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hu : ∀ τ ∈ Set.Icc t₀ t, u τ ≤ uUpper) :
    p t ≤ p t₀ + v t₀ * (t - t₀) + (uUpper / 2) * (t - t₀) ^ 2 := by
  rw [h.pos_eq_add_integral ht]
  have hint_aff : IntervalIntegrable (fun τ ↦ v t₀ + uUpper * (τ - t₀)) MeasureTheory.volume t₀ t :=
    (by fun_prop : Continuous fun τ ↦ v t₀ + uUpper * (τ - t₀)).intervalIntegrable t₀ t
  have hmono := intervalIntegral.integral_mono_on ht.1 (h.intervalIntegrable_vel ht) hint_aff
    fun τ hτ ↦ h.vel_le_of_control_le ⟨hτ.1, hτ.2.trans ht.2⟩ fun s hs ↦
      hu s ⟨hs.1, hs.2.trans hτ.2⟩
  rw [integral_affine_eq] at hmono; linarith

/-- Quadratic lower position bound along a vehicle trajectory when `uLower ≤ u(τ)` on `[t₀, t]`. -/
theorem IsVehicleTrajectoryOn.pos_ge_of_control_ge {p v u : ℝ → ℝ} {t₀ t₁ t uLower : ℝ}
    (h : IsVehicleTrajectoryOn p v u t₀ t₁) (ht : t ∈ Set.Icc t₀ t₁)
    (hu : ∀ τ ∈ Set.Icc t₀ t, uLower ≤ u τ) :
    p t₀ + v t₀ * (t - t₀) + (uLower / 2) * (t - t₀) ^ 2 ≤ p t := by
  rw [h.pos_eq_add_integral ht]
  have hint_aff : IntervalIntegrable (fun τ ↦ v t₀ + uLower * (τ - t₀)) MeasureTheory.volume t₀ t :=
    (by fun_prop : Continuous fun τ ↦ v t₀ + uLower * (τ - t₀)).intervalIntegrable t₀ t
  have hmono := intervalIntegral.integral_mono_on ht.1 hint_aff (h.intervalIntegrable_vel ht)
    fun τ hτ ↦ h.vel_ge_of_control_ge ⟨hτ.1, hτ.2.trans ht.2⟩ fun s hs ↦
      hu s ⟨hs.1, hs.2.trans hτ.2⟩
  rw [integral_affine_eq] at hmono; linarith

/-! ### 3. Safe Following Gap, Headway, Approach Rate, and Rear-End Safety -/

/-- Speed-dependent safe following gap `s(v) = \rho v + s_0`. -/
def safeGap (ρ s₀ v : ℝ) : ℝ := ρ * v + s₀

theorem safeGap_def (ρ s₀ v : ℝ) : safeGap ρ s₀ v = ρ * v + s₀ := rfl

@[simp, grind =]
theorem safeGap_apply (ρ s₀ v : ℝ) : safeGap ρ s₀ v = ρ * v + s₀ := rfl

theorem safeGap_pos {ρ s₀ v : ℝ} (hρ : 0 < ρ) (hs₀ : 0 < s₀) (hv : 0 ≤ v) :
    0 < safeGap ρ s₀ v := by simp only [safeGap_apply]; positivity

/-- Bumper-to-bumper headway `\Delta p_i(t) = p_{i-1}(t) - p_i(t) - l_c`. -/
def headway {T : Type*} (lc : ℝ) (p : ℕ → T → ℝ) (i : ℕ) (t : T) : ℝ := p (i - 1) t - p i t - lc

theorem headway_def {T : Type*} (lc : ℝ) (p : ℕ → T → ℝ) (i : ℕ) (t : T) :
    headway lc p i t = p (i - 1) t - p i t - lc := rfl

@[simp, grind =]
theorem headway_apply {T : Type*} (lc : ℝ) (p : ℕ → T → ℝ) (i : ℕ) (t : T) :
    headway lc p i t = p (i - 1) t - p i t - lc := rfl

/-- Relative speed (approach rate) `\Delta v_i(t) = v_{i-1}(t) - v_i(t)`. -/
def approachRate {T : Type*} (v : ℕ → T → ℝ) (i : ℕ) (t : T) : ℝ := v (i - 1) t - v i t

theorem approachRate_def {T : Type*} (v : ℕ → T → ℝ) (i : ℕ) (t : T) :
    approachRate v i t = v (i - 1) t - v i t := rfl

@[simp, grind =]
theorem approachRate_apply {T : Type*} (v : ℕ → T → ℝ) (i : ℕ) (t : T) :
    approachRate v i t = v (i - 1) t - v i t := rfl

/-- Vehicle-indexed safe following gap `s_i(t) = \rho_i v_i(t) + s_0`. -/
def vehicleSafeGap {T : Type*} (ρ : ℕ → ℝ) (s₀ : ℝ) (v : ℕ → T → ℝ) (i : ℕ) (t : T) : ℝ :=
  safeGap (ρ i) s₀ (v i t)

theorem vehicleSafeGap_def {T : Type*} (ρ : ℕ → ℝ) (s₀ : ℝ) (v : ℕ → T → ℝ) (i : ℕ) (t : T) :
    vehicleSafeGap ρ s₀ v i t = safeGap (ρ i) s₀ (v i t) := rfl

@[simp, grind =]
theorem vehicleSafeGap_apply {T : Type*} (ρ : ℕ → ℝ) (s₀ : ℝ) (v : ℕ → T → ℝ) (i : ℕ) (t : T) :
    vehicleSafeGap ρ s₀ v i t = ρ i * v i t + s₀ := rfl

/-- Rear-end collision-avoidance predicate `\Delta p_i(t) \ge s_i(t)` across `i ∈ S`. -/
def IsRearEndSafeAt {T : Type*} (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → T → ℝ)
    (S : Finset ℕ) (t : T) : Prop :=
  ∀ i ∈ S, vehicleSafeGap ρ s₀ v i t ≤ headway lc p i t

theorem isRearEndSafeAt_def {T : Type*} (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → T → ℝ)
    (S : Finset ℕ) (t : T) :
    IsRearEndSafeAt lc s₀ ρ p v S t = (∀ i ∈ S, vehicleSafeGap ρ s₀ v i t ≤ headway lc p i t) :=
  rfl

@[simp, grind =]
theorem isRearEndSafeAt_iff {T : Type*} {lc s₀ : ℝ} {ρ : ℕ → ℝ} {p v : ℕ → T → ℝ}
    {S : Finset ℕ} {t : T} :
    IsRearEndSafeAt lc s₀ ρ p v S t ↔ ∀ i ∈ S, vehicleSafeGap ρ s₀ v i t ≤ headway lc p i t :=
  Iff.rfl

theorem IsRearEndSafeAt.mono {T : Type*} {lc s₀ : ℝ} {ρ : ℕ → ℝ} {p v : ℕ → T → ℝ}
    {S₁ S₂ : Finset ℕ} {t : T} (hsub : S₁ ⊆ S₂) (h : IsRearEndSafeAt lc s₀ ρ p v S₂ t) :
    IsRearEndSafeAt lc s₀ ρ p v S₁ t := fun i hi ↦ h i (hsub hi)

/-- Leader-follower headway telescoping sum over `hdvSet N` (`1 ≤ N`). -/
theorem sum_hdvSet_headway {T : Type*} {N : ℕ} (hN : 1 ≤ N) (lc : ℝ) (p : ℕ → T → ℝ) (t : T) :
    ∑ i ∈ hdvSet N, headway lc p i t = p 1 t - p N t - ((N : ℝ) - 1) * lc := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  induction k with
  | zero => simp [hdvSet_eq_empty_iff.mpr le_rfl]
  | succ m ih =>
    have hinsert : hdvSet (1 + (m + 1)) = insert (m + 2) (hdvSet (1 + m)) := by
      ext i; simp only [mem_hdvSet, Finset.mem_insert]; omega
    have hnotmem : m + 2 ∉ hdvSet (1 + m) := by simp only [mem_hdvSet]; omega
    rw [hinsert, Finset.sum_insert hnotmem, ih (Nat.le_add_right 1 m), headway_def,
      show m + 2 - 1 = 1 + m by omega, show 1 + (m + 1) = m + 2 by omega]
    push_cast; ring

/-- Reference safe-gap sum over `hdvSet N` (`1 ≤ N`). -/
theorem sum_hdvSet_vehicleSafeGap {T : Type*} {N : ℕ} (hN : 1 ≤ N) (ρ : ℕ → ℝ) (s₀ : ℝ)
    (v : ℕ → T → ℝ) (t : T) :
    ∑ i ∈ hdvSet N, vehicleSafeGap ρ s₀ v i t =
      ((N : ℝ) - 1) * s₀ + ∑ i ∈ hdvSet N, ρ i * v i t := by
  simp only [vehicleSafeGap_def, safeGap_def]
  rw [Finset.sum_add_distrib, Finset.sum_const, card_hdvSet, nsmul_eq_mul,
    Nat.cast_sub hN, Nat.cast_one]; ring

/-- Excess spacing sum `\sum_{i=2}^N (\Delta p_i(t) - s_i(t))` over `hdvSet N` (`1 ≤ N`). -/
theorem sum_hdvSet_headway_sub_vehicleSafeGap {T : Type*} {N : ℕ} (hN : 1 ≤ N)
    (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → T → ℝ) (t : T) :
    ∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t) =
      (p 1 t - p N t - ((N : ℝ) - 1) * lc) -
        (((N : ℝ) - 1) * s₀ + ∑ i ∈ hdvSet N, ρ i * v i t) := by
  rw [Finset.sum_sub_distrib, sum_hdvSet_headway hN, sum_hdvSet_vehicleSafeGap hN]

/-- Strict bumper separation `p_i(t) + l_c < p_{i-1}(t)` under `IsRearEndSafeAt`. -/
theorem IsRearEndSafeAt.pos_add_length_lt {T : Type*} {lc s₀ : ℝ} {ρ : ℕ → ℝ} {p v : ℕ → T → ℝ}
    {S : Finset ℕ} {t : T} {i : ℕ} (hsafe : IsRearEndSafeAt lc s₀ ρ p v S t) (hi : i ∈ S)
    (hs₀ : 0 < s₀) (hρ : 0 ≤ ρ i) (hv : 0 ≤ v i t) : p i t + lc < p (i - 1) t := by
  have hle := hsafe i hi; simp only [vehicleSafeGap_apply, headway_apply] at hle
  linarith [mul_nonneg hρ hv]

/-- Strict leader-to-tail front-bumper ordering `p_N(t) < p_1(t)` under `IsRearEndSafeAt`
(`2 ≤ N`). -/
theorem IsRearEndSafeAt.last_pos_lt_leader_pos {T : Type*} {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → T → ℝ} {t : T} (hsafe : IsRearEndSafeAt lc s₀ ρ p v (hdvSet N) t) (hN : 2 ≤ N)
    (hlc : 0 ≤ lc) (hs₀ : 0 < s₀) (hρ : ∀ i ∈ hdvSet N, 0 ≤ ρ i)
    (hv : ∀ i ∈ hdvSet N, 0 ≤ v i t) : p N t < p 1 t := by
  have hN1 : 1 ≤ N := by omega
  have hsum_le : ∑ i ∈ hdvSet N, vehicleSafeGap ρ s₀ v i t ≤ ∑ i ∈ hdvSet N, headway lc p i t :=
    Finset.sum_le_sum fun i hi ↦ hsafe i hi
  rw [sum_hdvSet_vehicleSafeGap hN1, sum_hdvSet_headway hN1] at hsum_le
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith [Finset.sum_nonneg fun i hi ↦ mul_nonneg (hρ i hi) (hv i hi),
    mul_pos (by linarith : (0 : ℝ) < (N : ℝ) - 1) hs₀,
    mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ) - 1) hlc]

/-- Time derivative of headway `\Delta p_i` equals approach rate `\Delta v_i`. -/
theorem hasDerivAt_headway {lc : ℝ} {p v : ℕ → ℝ → ℝ} {i : ℕ} {t : ℝ}
    (hp_pred : HasDerivAt (p (i - 1)) (v (i - 1) t) t)
    (hp_curr : HasDerivAt (p i) (v i t) t) :
    HasDerivAt (fun τ ↦ headway lc p i τ) (approachRate v i t) t := by
  simpa only [headway_def, approachRate_def] using (hp_pred.fun_sub hp_curr).sub_const lc

/-- Time derivative of safe following gap `s_i` equals `\rho_i u_i(t)`. -/
theorem hasDerivAt_vehicleSafeGap {ρ : ℕ → ℝ} {s₀ : ℝ} {v u : ℕ → ℝ → ℝ} {i : ℕ} {t : ℝ}
    (hv : HasDerivAt (v i) (u i t) t) :
    HasDerivAt (fun τ ↦ vehicleSafeGap ρ s₀ v i τ) (ρ i * u i t) t := by
  simpa only [vehicleSafeGap_def, safeGap_def] using (hv.const_mul (ρ i)).add_const s₀

/-! ### 4. Car-Following Feedback and Optimal Velocity Model (OVM) -/

/-- Generic car-following feedback `u_i(t) = f_i(\Delta p_i(t), \Delta v_i(t), v_i(t))` on
`hdvSet N` over `s`. -/
def IsCarFollowingPolicyOn {T : Type*} (N : ℕ) (lc : ℝ) (f : ℕ → ℝ → ℝ → ℝ → ℝ)
    (p v u : ℕ → T → ℝ) (s : Set T) : Prop :=
  ∀ t ∈ s, ∀ i ∈ hdvSet N, u i t = f i (headway lc p i t) (approachRate v i t) (v i t)

theorem isCarFollowingPolicyOn_def {T : Type*} (N : ℕ) (lc : ℝ) (f : ℕ → ℝ → ℝ → ℝ → ℝ)
    (p v u : ℕ → T → ℝ) (s : Set T) :
    IsCarFollowingPolicyOn N lc f p v u s =
      (∀ t ∈ s, ∀ i ∈ hdvSet N, u i t = f i (headway lc p i t) (approachRate v i t) (v i t)) :=
  rfl

@[simp, grind =]
theorem isCarFollowingPolicyOn_iff {T : Type*} {N : ℕ} {lc : ℝ} {f : ℕ → ℝ → ℝ → ℝ → ℝ}
    {p v u : ℕ → T → ℝ} {s : Set T} :
    IsCarFollowingPolicyOn N lc f p v u s ↔
      ∀ t ∈ s, ∀ i ∈ hdvSet N, u i t = f i (headway lc p i t) (approachRate v i t) (v i t) :=
  Iff.rfl

/-- OVM equilibrium speed-spacing function
`V(\delta, s) = \frac{v_d}{2}(\tanh(\delta) + \tanh(s))`. -/
noncomputable def ovmEquilibriumSpeed (vd δ s : ℝ) : ℝ := (vd / 2) * (Real.tanh δ + Real.tanh s)

theorem ovmEquilibriumSpeed_def (vd δ s : ℝ) :
    ovmEquilibriumSpeed vd δ s = (vd / 2) * (Real.tanh δ + Real.tanh s) := rfl

@[simp]
theorem ovmEquilibriumSpeed_zero_left (δ s : ℝ) : ovmEquilibriumSpeed 0 δ s = 0 := by
  simp [ovmEquilibriumSpeed]

@[simp]
theorem ovmEquilibriumSpeed_zero_zero (vd : ℝ) : ovmEquilibriumSpeed vd 0 0 = 0 := by
  simp [ovmEquilibriumSpeed]

/-- OVM acceleration feedback law `\alpha (V(\delta, s) - v) + \beta \Delta v`. -/
noncomputable def ovmControlLaw (α β vd δ s v Δv : ℝ) : ℝ :=
  α * (ovmEquilibriumSpeed vd δ s - v) + β * Δv

theorem ovmControlLaw_def (α β vd δ s v Δv : ℝ) :
    ovmControlLaw α β vd δ s v Δv = α * (ovmEquilibriumSpeed vd δ s - v) + β * Δv := rfl

@[simp]
theorem ovmControlLaw_at_equilibrium (α β vd δ s : ℝ) :
    ovmControlLaw α β vd δ s (ovmEquilibriumSpeed vd δ s) 0 = 0 := by simp [ovmControlLaw]

/-- OVM behavioral feedback map `(\Delta p, \Delta v, v) \mapsto u_i` for vehicle `i`. -/
noncomputable def ovmFeedbackLaw (s₀ vd : ℝ) (ρ α β : ℕ → ℝ) (i : ℕ) (Δp Δv vel : ℝ) : ℝ :=
  ovmControlLaw (α i) (β i) vd (Δp - safeGap (ρ i) s₀ vel) (safeGap (ρ i) s₀ vel) vel Δv

theorem ovmFeedbackLaw_def (s₀ vd : ℝ) (ρ α β : ℕ → ℝ) (i : ℕ) (Δp Δv vel : ℝ) :
    ovmFeedbackLaw s₀ vd ρ α β i Δp Δv vel =
      ovmControlLaw (α i) (β i) vd (Δp - safeGap (ρ i) s₀ vel) (safeGap (ρ i) s₀ vel) vel Δv :=
  rfl

/-- Vehicle-indexed OVM acceleration `u_i(t) = \alpha_i(V_i(\delta_i(t), s_i(t)) - v_i(t)) +
\beta_i \Delta v_i(t)`. -/
noncomputable def ovmVehicleAccel {T : Type*} (lc s₀ vd : ℝ) (ρ α β : ℕ → ℝ)
    (p v : ℕ → T → ℝ) (i : ℕ) (t : T) : ℝ :=
  ovmControlLaw (α i) (β i) vd (headway lc p i t - vehicleSafeGap ρ s₀ v i t)
    (vehicleSafeGap ρ s₀ v i t) (v i t) (approachRate v i t)

theorem ovmVehicleAccel_def {T : Type*} (lc s₀ vd : ℝ) (ρ α β : ℕ → ℝ)
    (p v : ℕ → T → ℝ) (i : ℕ) (t : T) :
    ovmVehicleAccel lc s₀ vd ρ α β p v i t =
      ovmControlLaw (α i) (β i) vd (headway lc p i t - vehicleSafeGap ρ s₀ v i t)
        (vehicleSafeGap ρ s₀ v i t) (v i t) (approachRate v i t) := rfl

/-- OVM vehicle acceleration instantiates the generic `IsCarFollowingPolicyOn` feedback form. -/
theorem isCarFollowingPolicyOn_of_ovmVehicleAccel {T : Type*} {N : ℕ} {lc s₀ vd : ℝ}
    {ρ α β : ℕ → ℝ} {p v u : ℕ → T → ℝ} {s : Set T}
    (hu : ∀ t ∈ s, ∀ i ∈ hdvSet N, u i t = ovmVehicleAccel lc s₀ vd ρ α β p v i t) :
    IsCarFollowingPolicyOn N lc (ovmFeedbackLaw s₀ vd ρ α β) p v u s := fun t ht i hi ↦ by
  rw [hu t ht i hi, ovmVehicleAccel_def, ovmFeedbackLaw_def, vehicleSafeGap_def]

private lemma tanh_eq_one_sub_two_div (x : ℝ) :
    Real.tanh x = 1 - 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, show Real.exp (2 * x) = Real.exp x * Real.exp x by
    rw [two_mul, Real.exp_add]]
  have hx_pos : 0 < Real.exp x := Real.exp_pos x
  have hsum_pos : 0 < Real.exp x + (Real.exp x)⁻¹ := add_pos hx_pos (inv_pos.mpr hx_pos)
  have hden_pos : 0 < Real.exp x * Real.exp x + 1 := by positivity
  field_simp [hx_pos.ne', hsum_pos.ne', hden_pos.ne']; ring

private lemma strictMono_tanh : StrictMono Real.tanh := fun x y hxy ↦ by
  rw [tanh_eq_one_sub_two_div x, tanh_eq_one_sub_two_div y]
  have hexp : Real.exp (2 * x) + 1 < Real.exp (2 * y) + 1 := by
    linarith [Real.exp_lt_exp.mpr (by linarith : 2 * x < 2 * y)]
  linarith [div_lt_div_of_pos_left two_pos (by positivity : 0 < Real.exp (2 * x) + 1) hexp]

private lemma tendsto_tanh_atTop : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
  have hfun : Real.tanh = fun x ↦ 1 - 2 * (Real.exp (2 * x) + 1)⁻¹ := by
    ext x; rw [tanh_eq_one_sub_two_div, div_eq_mul_inv]
  rw [hfun]
  have hatTop : Filter.Tendsto (fun x : ℝ ↦ Real.exp (2 * x) + 1) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop two_pos Filter.tendsto_id)).atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hatTop))

/-- Strict monotonicity of `ovmEquilibriumSpeed` in the spacing error `\delta` (`0 < vd`). -/
theorem strictMono_ovmEquilibriumSpeed_left {vd : ℝ} (hvd : 0 < vd) (s : ℝ) :
    StrictMono (fun δ ↦ ovmEquilibriumSpeed vd δ s) := fun _ _ hδ ↦ by
  simp only [ovmEquilibriumSpeed_def]
  exact mul_lt_mul_of_pos_left (by linarith [strictMono_tanh hδ]) (half_pos hvd)

/-- Strict monotonicity of `ovmEquilibriumSpeed` in the safe gap `s` (`0 < vd`). -/
theorem strictMono_ovmEquilibriumSpeed_right {vd : ℝ} (hvd : 0 < vd) (δ : ℝ) :
    StrictMono (fun s ↦ ovmEquilibriumSpeed vd δ s) := fun _ _ hs ↦ by
  simp only [ovmEquilibriumSpeed_def]
  exact mul_lt_mul_of_pos_left (by linarith [strictMono_tanh hs]) (half_pos hvd)

/-- Whenever `0 < vd` and `0 < δ + s`, the OVM equilibrium speed lies strictly in `(0, vd)`. -/
theorem ovmEquilibriumSpeed_bounds_of_add_pos {vd δ s : ℝ} (hvd : 0 < vd) (hsum : 0 < δ + s) :
    0 < ovmEquilibriumSpeed vd δ s ∧ ovmEquilibriumSpeed vd δ s < vd := by
  rw [ovmEquilibriumSpeed_def]
  have hhalf : 0 < vd / 2 := half_pos hvd
  have htanh : Real.tanh (-s) < Real.tanh δ := strictMono_tanh (by linarith)
  rw [Real.tanh_neg] at htanh
  refine ⟨mul_pos hhalf (by linarith), ?_⟩
  calc (vd / 2) * (Real.tanh δ + Real.tanh s) < (vd / 2) * 2 :=
      mul_lt_mul_of_pos_left (by linarith [Real.tanh_lt_one δ, Real.tanh_lt_one s]) hhalf
    _ = vd := by ring

/-- For `0 < vd`, `0 ≤ δ`, and `0 < s`, `0 < ovmEquilibriumSpeed vd δ s < vd`. -/
theorem ovmEquilibriumSpeed_pos_and_lt {vd δ s : ℝ} (hvd : 0 < vd) (hδ : 0 ≤ δ) (hs : 0 < s) :
    0 < ovmEquilibriumSpeed vd δ s ∧ ovmEquilibriumSpeed vd δ s < vd :=
  ovmEquilibriumSpeed_bounds_of_add_pos hvd (by linarith)

/-- Strict monotonicity of `ovmControlLaw` in `\delta` (`0 < α`, `0 < vd`). -/
theorem strictMono_ovmControlLaw_delta {α vd : ℝ} (hα : 0 < α) (hvd : 0 < vd) (β s v Δv : ℝ) :
    StrictMono (fun δ ↦ ovmControlLaw α β vd δ s v Δv) := fun δ₁ δ₂ hδ ↦ by
  simp only [ovmControlLaw_def]
  have hv_lt := strictMono_ovmEquilibriumSpeed_left hvd s hδ
  linarith [mul_lt_mul_of_pos_left (by linarith : ovmEquilibriumSpeed vd δ₁ s - v <
    ovmEquilibriumSpeed vd δ₂ s - v) hα]

/-- Strict monotonicity of `ovmControlLaw` in `\Delta v` (`0 < β`). -/
theorem strictMono_ovmControlLaw_approachRate {β : ℝ} (hβ : 0 < β) (α vd δ s v : ℝ) :
    StrictMono (fun Δv ↦ ovmControlLaw α β vd δ s v Δv) := fun Δv₁ Δv₂ hΔv ↦ by
  simp only [ovmControlLaw_def]; linarith [mul_lt_mul_of_pos_left hΔv hβ]

/-- Free-road headway limit (`\Delta p \to +\infty`) of the OVM equilibrium speed. -/
theorem tendsto_ovmEquilibriumSpeed_atTop (vd s : ℝ) :
    Filter.Tendsto (fun Δp ↦ ovmEquilibriumSpeed vd (Δp - s) s)
      Filter.atTop (nhds ((vd / 2) * (1 + Real.tanh s))) := by
  simp only [ovmEquilibriumSpeed_def]
  have hsub := Filter.tendsto_atTop_add_const_right Filter.atTop (-s) Filter.tendsto_id
  exact tendsto_const_nhds.mul ((tendsto_tanh_atTop.comp hsub).add tendsto_const_nhds)

/-! ### 5. Zero-Delay Communication and Information Set -/

/-- State information snapshot `\mathcal{I}(t) = (p_{0:N}(t), v_{0:N}(t))` available to CAV `1`. -/
def informationSet {T : Type*} (N : ℕ) (p v : ℕ → T → ℝ) (t : T) :
    (Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) := (fun i ↦ p i.1 t, fun i ↦ v i.1 t)

theorem informationSet_def {T : Type*} (N : ℕ) (p v : ℕ → T → ℝ) (t : T) :
    informationSet N p v t = (fun i ↦ p i.1 t, fun i ↦ v i.1 t) := rfl

@[simp, grind =]
theorem informationSet_fst_apply {T : Type*} (N : ℕ) (p v : ℕ → T → ℝ) (t : T)
    (i : Fin (N + 1)) : (informationSet N p v t).1 i = p i.1 t := rfl

@[simp, grind =]
theorem informationSet_snd_apply {T : Type*} (N : ℕ) (p v : ℕ → T → ℝ) (t : T)
    (i : Fin (N + 1)) : (informationSet N p v t).2 i = v i.1 t := rfl

/-- Exact recovery of headway `\Delta p_i(t)` from `\mathcal{I}(t)` for `i ≤ N`. -/
theorem headway_eq_of_informationSet {T : Type*} {N i : ℕ} (hi : i ≤ N) (lc : ℝ)
    (p v : ℕ → T → ℝ) (t : T) :
    headway lc p i t = (informationSet N p v t).1 ⟨i - 1, by omega⟩ -
      (informationSet N p v t).1 ⟨i, by omega⟩ - lc := rfl

/-- Exact recovery of approach rate `\Delta v_i(t)` from `\mathcal{I}(t)` for `i ≤ N`. -/
theorem approachRate_eq_of_informationSet {T : Type*} {N i : ℕ} (hi : i ≤ N)
    (p v : ℕ → T → ℝ) (t : T) :
    approachRate v i t = (informationSet N p v t).2 ⟨i - 1, by omega⟩ -
      (informationSet N p v t).2 ⟨i, by omega⟩ := rfl

/-- Exact recovery of safe following gap `s_i(t)` from `\mathcal{I}(t)` for `i ≤ N`. -/
theorem vehicleSafeGap_eq_of_informationSet {T : Type*} {N i : ℕ} (hi : i ≤ N)
    (ρ : ℕ → ℝ) (s₀ : ℝ) (p v : ℕ → T → ℝ) (t : T) :
    vehicleSafeGap ρ s₀ v i t = safeGap (ρ i) s₀ ((informationSet N p v t).2 ⟨i, by omega⟩) :=
  rfl

/-- Zero-delay state observability: `informationSet N p v t` uniquely determines positions,
speeds, headways, approach rates, safe gaps, and rear-end safety across `vehicleSet N`. -/
theorem observables_congr_of_informationSet_eq {T : Type*} {N : ℕ} {p₁ v₁ p₂ v₂ : ℕ → T → ℝ}
    {t : T} (hI : informationSet N p₁ v₁ t = informationSet N p₂ v₂ t) :
    (∀ i ∈ vehicleSet N, p₁ i t = p₂ i t ∧ v₁ i t = v₂ i t) ∧
      (∀ lc : ℝ, ∀ i ∈ vehicleSet N, headway lc p₁ i t = headway lc p₂ i t) ∧
      (∀ i ∈ vehicleSet N, approachRate v₁ i t = approachRate v₂ i t) ∧
      (∀ (ρ : ℕ → ℝ) (s₀ : ℝ), ∀ i ∈ vehicleSet N,
        vehicleSafeGap ρ s₀ v₁ i t = vehicleSafeGap ρ s₀ v₂ i t) ∧
      (∀ (lc s₀ : ℝ) (ρ : ℕ → ℝ) (S : Finset ℕ), S ⊆ vehicleSet N →
        (IsRearEndSafeAt lc s₀ ρ p₁ v₁ S t ↔ IsRearEndSafeAt lc s₀ ρ p₂ v₂ S t)) := by
  have hpv : ∀ i ≤ N, p₁ i t = p₂ i t ∧ v₁ i t = v₂ i t := fun i hi ↦
    ⟨congr_fun (congr_arg Prod.fst hI) ⟨i, by omega⟩,
      congr_fun (congr_arg Prod.snd hI) ⟨i, by omega⟩⟩
  refine ⟨fun i hi ↦ hpv i (mem_vehicleSet.mp hi), fun lc i hi ↦ ?_, fun i hi ↦ ?_,
    fun ρ s₀ i hi ↦ ?_, fun lc s₀ ρ S hS ↦ ?_⟩
  · have hiN := mem_vehicleSet.mp hi
    simp only [headway_apply, (hpv i hiN).1, (hpv (i - 1) (by omega)).1]
  · have hiN := mem_vehicleSet.mp hi
    simp only [approachRate_apply, (hpv i hiN).2, (hpv (i - 1) (by omega)).2]
  · simp only [vehicleSafeGap_apply, (hpv i (mem_vehicleSet.mp hi)).2]
  · simp only [isRearEndSafeAt_iff]; refine forall₂_congr fun i hi ↦ ?_
    have hiN := mem_vehicleSet.mp (hS hi)
    simp only [vehicleSafeGap_apply, headway_apply, (hpv i hiN).1, (hpv i hiN).2,
      (hpv (i - 1) (by omega)).1]

/-! ### 6. Platoon Formation, RMSE Relaxation, and Problem Formulation -/

/-- Conventional homogeneous platoon formation from time `tp` onward with uniform headway `ΔpEq`
and uniform speed `vEq` across `S`. -/
def IsConventionalPlatoonFrom (S : Finset ℕ) (lc ΔpEq vEq tp : ℝ) (p v : ℕ → ℝ → ℝ) : Prop :=
  ∀ t ≥ tp, ∀ i ∈ S, headway lc p i t = ΔpEq ∧ v i t = vEq

theorem isConventionalPlatoonFrom_def (S : Finset ℕ) (lc ΔpEq vEq tp : ℝ) (p v : ℕ → ℝ → ℝ) :
    IsConventionalPlatoonFrom S lc ΔpEq vEq tp p v =
      (∀ t ≥ tp, ∀ i ∈ S, headway lc p i t = ΔpEq ∧ v i t = vEq) := rfl

@[simp, grind =]
theorem isConventionalPlatoonFrom_iff {S : Finset ℕ} {lc ΔpEq vEq tp : ℝ} {p v : ℕ → ℝ → ℝ} :
    IsConventionalPlatoonFrom S lc ΔpEq vEq tp p v ↔
      ∀ t ≥ tp, ∀ i ∈ S, headway lc p i t = ΔpEq ∧ v i t = vEq := Iff.rfl

/-- Distinct safe time headways `\rho_i \ne \rho_j` at a common positive speed `vEq > 0` force
distinct equilibrium headways `\Delta p_i(t) \ne \Delta p_j(t)`. -/
theorem headway_ne_of_heterogeneous_safeGap {T : Type*} {lc s₀ vEq : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → T → ℝ} {i j : ℕ} {t : T} (hvEq : 0 < vEq) (hρ : ρ i ≠ ρ j)
    (hvi : v i t = vEq) (hvj : v j t = vEq)
    (hgi : headway lc p i t = vehicleSafeGap ρ s₀ v i t)
    (hgj : headway lc p j t = vehicleSafeGap ρ s₀ v j t) :
    headway lc p i t ≠ headway lc p j t := fun heq ↦ by
  rw [hgi, hgj, vehicleSafeGap_apply, vehicleSafeGap_apply, hvi, hvj] at heq
  rcases mul_eq_zero.mp (by linarith : (ρ i - ρ j) * vEq = 0) with hsub | hv0
  · exact hρ (sub_eq_zero.mp hsub)
  · linarith

/-- Heterogeneous vehicles achieving zero spacing error at `t ≥ tp` and speed `vEq > 0` cannot
satisfy `IsConventionalPlatoonFrom` for any uniform `ΔpEq`. -/
theorem not_isConventionalPlatoonFrom_of_heterogeneous {S : Finset ℕ} {lc s₀ ΔpEq vEq tp t : ℝ}
    {ρ : ℕ → ℝ} {p v : ℕ → ℝ → ℝ} {i j : ℕ} (hvEq : 0 < vEq) (hi : i ∈ S) (hj : j ∈ S)
    (hρ : ρ i ≠ ρ j) (ht : t ≥ tp)
    (hgi : headway lc p i t = vehicleSafeGap ρ s₀ v i t)
    (hgj : headway lc p j t = vehicleSafeGap ρ s₀ v j t) :
    ¬ IsConventionalPlatoonFrom S lc ΔpEq vEq tp p v := fun hconv ↦
  headway_ne_of_heterogeneous_safeGap hvEq hρ (hconv t ht i hi).2 (hconv t ht j hj).2 hgi hgj
    ((hconv t ht i hi).1.trans (hconv t ht j hj).1.symm)

/-- Heterogeneous platoon formation on index set `S` at formation time `tp`. -/
def IsPlatoonFormedAtOn (S : Finset ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) (tp : ℝ) : Prop :=
  ∀ i ∈ S,
    Filter.Tendsto (fun t ↦ ‖headway lc p i t - vehicleSafeGap ρ s₀ v i t‖) (nhds tp) (nhds 0) ∧
      Filter.Tendsto (fun t ↦ ‖approachRate v i t‖) (nhds tp) (nhds 0)

theorem isPlatoonFormedAtOn_def (S : Finset ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) (tp : ℝ) :
    IsPlatoonFormedAtOn S lc s₀ ρ p v tp =
      (∀ i ∈ S,
        Filter.Tendsto (fun t ↦ ‖headway lc p i t - vehicleSafeGap ρ s₀ v i t‖)
          (nhds tp) (nhds 0) ∧
        Filter.Tendsto (fun t ↦ ‖approachRate v i t‖) (nhds tp) (nhds 0)) := rfl

@[simp, grind =]
theorem isPlatoonFormedAtOn_iff {S : Finset ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} :
    IsPlatoonFormedAtOn S lc s₀ ρ p v tp ↔
      ∀ i ∈ S,
        Filter.Tendsto (fun t ↦ ‖headway lc p i t - vehicleSafeGap ρ s₀ v i t‖)
          (nhds tp) (nhds 0) ∧
        Filter.Tendsto (fun t ↦ ‖approachRate v i t‖) (nhds tp) (nhds 0) := Iff.rfl

theorem isPlatoonFormedAtOn_iff_tendsto_zero {S : Finset ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} :
    IsPlatoonFormedAtOn S lc s₀ ρ p v tp ↔
      ∀ i ∈ S,
        Filter.Tendsto (fun t ↦ headway lc p i t - vehicleSafeGap ρ s₀ v i t)
          (nhds tp) (nhds 0) ∧
        Filter.Tendsto (fun t ↦ approachRate v i t) (nhds tp) (nhds 0) := by
  simp only [isPlatoonFormedAtOn_iff, ← tendsto_zero_iff_norm_tendsto_zero]

theorem IsPlatoonFormedAtOn.mono {S₁ S₂ : Finset ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} (hsub : S₁ ⊆ S₂)
    (h : IsPlatoonFormedAtOn S₂ lc s₀ ρ p v tp) :
    IsPlatoonFormedAtOn S₁ lc s₀ ρ p v tp := fun i hi ↦ h i (hsub hi)

/-- Heterogeneous platoon formation across follower pairs internal to `\mathcal{N}_p`
(`hdvSet N`). -/
def IsPlatoonFormedAt (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ) (tp : ℝ) : Prop :=
  IsPlatoonFormedAtOn (hdvSet N) lc s₀ ρ p v tp

theorem isPlatoonFormedAt_def (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ) (tp : ℝ) :
    IsPlatoonFormedAt N lc s₀ ρ p v tp = IsPlatoonFormedAtOn (hdvSet N) lc s₀ ρ p v tp := rfl

@[simp, grind =]
theorem isPlatoonFormedAt_iff {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ} {p v : ℕ → ℝ → ℝ} {tp : ℝ} :
    IsPlatoonFormedAt N lc s₀ ρ p v tp ↔ IsPlatoonFormedAtOn (hdvSet N) lc s₀ ρ p v tp := Iff.rfl

/-- Full platoon formation across `platoonSet N` (including pair `(0, 1)` with PV `0`). -/
def IsFullPlatoonFormedAt (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ) (tp : ℝ) : Prop :=
  IsPlatoonFormedAtOn (platoonSet N) lc s₀ ρ p v tp

theorem isFullPlatoonFormedAt_def (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ) (tp : ℝ) :
    IsFullPlatoonFormedAt N lc s₀ ρ p v tp =
      IsPlatoonFormedAtOn (platoonSet N) lc s₀ ρ p v tp := rfl

@[simp, grind =]
theorem isFullPlatoonFormedAt_iff {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ} {p v : ℕ → ℝ → ℝ} {tp : ℝ} :
    IsFullPlatoonFormedAt N lc s₀ ρ p v tp ↔ IsPlatoonFormedAtOn (platoonSet N) lc s₀ ρ p v tp :=
  Iff.rfl

theorem IsFullPlatoonFormedAt.isPlatoonFormedAt {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} (h : IsFullPlatoonFormedAt N lc s₀ ρ p v tp) :
    IsPlatoonFormedAt N lc s₀ ρ p v tp := h.mono (hdvSet_subset_platoonSet N)

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {tp : ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) (nhds tp) (nhds 0)) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ s, f i t) (nhds tp) (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Total leader-follower excess spacing `\sum_{i=2}^N (\Delta p_i(t) - s_i(t))` tends to `0`. -/
theorem IsPlatoonFormedAt.tendsto_sum_headway_sub_vehicleSafeGap {N : ℕ} {lc s₀ : ℝ}
    {ρ : ℕ → ℝ} {p v : ℕ → ℝ → ℝ} {tp : ℝ} (h : IsPlatoonFormedAt N lc s₀ ρ p v tp) :
    Filter.Tendsto (fun t ↦ ∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t))
      (nhds tp) (nhds 0) := by
  rw [isPlatoonFormedAt_iff, isPlatoonFormedAtOn_iff_tendsto_zero] at h
  exact tendsto_finset_sum_zero (hdvSet N) fun i hi ↦ (h i hi).1

private lemma sum_hdvSet_approachRate {T : Type*} {N : ℕ} (hN : 2 ≤ N) (v : ℕ → T → ℝ) (t : T) :
    ∑ i ∈ hdvSet N, approachRate v i t = v 1 t - v N t := by
  simpa [headway_def, approachRate_def] using sum_hdvSet_headway (by omega : 1 ≤ N) 0 v t

/-- Leader-to-tail speed difference `v_1(t) - v_N(t)` tends to `0` at `tp` for `2 ≤ N`. -/
theorem IsPlatoonFormedAt.tendsto_leader_sub_last_speed {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ} (hN : 2 ≤ N) (h : IsPlatoonFormedAt N lc s₀ ρ p v tp) :
    Filter.Tendsto (fun t ↦ v 1 t - v N t) (nhds tp) (nhds 0) := by
  rw [isPlatoonFormedAt_iff, isPlatoonFormedAtOn_iff_tendsto_zero] at h
  simpa only [sum_hdvSet_approachRate hN] using
    tendsto_finset_sum_zero (hdvSet N) fun i hi ↦ (h i hi).2

/-- Vanishing approach rates across `hdvSet N` iff all vehicles in `platoonSet N` share `v_1(t)`. -/
theorem forall_hdvSet_approachRate_eq_zero_iff {T : Type*} {N : ℕ} {v : ℕ → T → ℝ} {t : T} :
    (∀ i ∈ hdvSet N, approachRate v i t = 0) ↔ ∀ i ∈ platoonSet N, v i t = v 1 t := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · rcases mem_platoonSet.mp hi with rfl | ⟨hi2, hiN⟩
    · rfl
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi2; clear hi
      induction k with
      | zero =>
        have h2 := h 2 (mem_hdvSet.mpr ⟨le_rfl, hiN⟩)
        simp only [approachRate_apply] at h2; linarith
      | succ m ih =>
        have hstep := h (2 + (m + 1)) (mem_hdvSet.mpr ⟨by omega, hiN⟩)
        rw [approachRate_apply, show 2 + (m + 1) - 1 = 2 + m by omega] at hstep
        linarith [ih (Nat.le_add_right 2 m) (by omega)]
  · have hi2N := mem_hdvSet.mp hi
    rw [approachRate_apply, h i (mem_platoonSet.mpr (Or.inr hi2N)),
      h (i - 1) (mem_platoonSet.mpr (by omega)), sub_self]

/-- Pointwise characterization of `IsPlatoonFormedAt` under continuity at `tp`. -/
theorem isPlatoonFormedAt_iff_of_continuousAt {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ}
    (hcont : ∀ i ∈ platoonSet N, ContinuousAt (p i) tp ∧ ContinuousAt (v i) tp) :
    IsPlatoonFormedAt N lc s₀ ρ p v tp ↔
      (∀ i ∈ hdvSet N, headway lc p i tp = vehicleSafeGap ρ s₀ v i tp) ∧
        (∀ i ∈ platoonSet N, v i tp = v 1 tp) := by
  rw [isPlatoonFormedAt_iff, isPlatoonFormedAtOn_iff_tendsto_zero,
    ← forall_hdvSet_approachRate_eq_zero_iff (t := tp)]
  refine Iff.trans ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
    fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩⟩ (and_congr (forall₂_congr fun i hi ↦ ?_)
      (forall₂_congr fun i hi ↦ ?_))
  · have hi_mem := hdvSet_subset_platoonSet N hi
    have hpred_mem : i - 1 ∈ platoonSet N := by rw [mem_hdvSet] at hi; rw [mem_platoonSet]; omega
    have hc : ContinuousAt (fun t ↦ headway lc p i t - vehicleSafeGap ρ s₀ v i t) tp := by
      simp only [headway_def, vehicleSafeGap_def, safeGap_def]
      exact (((hcont (i - 1) hpred_mem).1.sub (hcont i hi_mem).1).sub continuousAt_const).sub
        (((continuousAt_const.mul (hcont i hi_mem).2)).add continuousAt_const)
    exact ⟨fun htend ↦ sub_eq_zero.mp (tendsto_nhds_unique hc.tendsto htend),
      fun heq ↦ sub_eq_zero.mpr heq ▸ hc.tendsto⟩
  · have hi_mem := hdvSet_subset_platoonSet N hi
    have hpred_mem : i - 1 ∈ platoonSet N := by rw [mem_hdvSet] at hi; rw [mem_platoonSet]; omega
    have hc : ContinuousAt (fun t ↦ approachRate v i t) tp :=
      (hcont (i - 1) hpred_mem).2.sub (hcont i hi_mem).2
    exact ⟨fun htend ↦ tendsto_nhds_unique hc.tendsto htend, fun heq ↦ heq ▸ hc.tendsto⟩

/-- Root-squared spacing error `\sqrt{\sum_{i=2}^N (\Delta p_i(t) - s_i(t))^2}`. -/
noncomputable def platoonSpacingRmse {T : Type*} (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → T → ℝ) (t : T) : ℝ :=
  Real.sqrt (∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t) ^ 2)

theorem platoonSpacingRmse_def {T : Type*} (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → T → ℝ) (t : T) :
    platoonSpacingRmse N lc s₀ ρ p v t =
      Real.sqrt (∑ i ∈ hdvSet N, (headway lc p i t - vehicleSafeGap ρ s₀ v i t) ^ 2) := rfl

/-- Mean speed `\frac{1}{N} \sum_{i=1}^N v_i(t)` across `platoonSet N`. -/
noncomputable def platoonMeanSpeed {T : Type*} (N : ℕ) (v : ℕ → T → ℝ) (t : T) : ℝ :=
  (∑ i ∈ platoonSet N, v i t) / (N : ℝ)

theorem platoonMeanSpeed_def {T : Type*} (N : ℕ) (v : ℕ → T → ℝ) (t : T) :
    platoonMeanSpeed N v t = (∑ i ∈ platoonSet N, v i t) / (N : ℝ) := rfl

/-- Root-squared speed deviation `\sqrt{\sum_{i=1}^N (v_i(t) - \bar{v}(t))^2}`. -/
noncomputable def platoonSpeedRmse {T : Type*} (N : ℕ) (v : ℕ → T → ℝ) (t : T) : ℝ :=
  Real.sqrt (∑ i ∈ platoonSet N, (v i t - platoonMeanSpeed N v t) ^ 2)

theorem platoonSpeedRmse_def {T : Type*} (N : ℕ) (v : ℕ → T → ℝ) (t : T) :
    platoonSpeedRmse N v t =
      Real.sqrt (∑ i ∈ platoonSet N, (v i t - platoonMeanSpeed N v t) ^ 2) := rfl

/-- Root-squared-error platoon formation relaxation from time `tp` onward. -/
def IsRmsePlatoonFormedFrom (N : ℕ) (lc s₀ εp εv tp : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) : Prop :=
  ∀ t ≥ tp, platoonSpacingRmse N lc s₀ ρ p v t ≤ εp ∧ platoonSpeedRmse N v t ≤ εv

theorem isRmsePlatoonFormedFrom_def (N : ℕ) (lc s₀ εp εv tp : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → ℝ → ℝ) :
    IsRmsePlatoonFormedFrom N lc s₀ εp εv tp ρ p v =
      (∀ t ≥ tp, platoonSpacingRmse N lc s₀ ρ p v t ≤ εp ∧ platoonSpeedRmse N v t ≤ εv) := rfl

@[simp, grind =]
theorem isRmsePlatoonFormedFrom_iff {N : ℕ} {lc s₀ εp εv tp : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} :
    IsRmsePlatoonFormedFrom N lc s₀ εp εv tp ρ p v ↔
      ∀ t ≥ tp, platoonSpacingRmse N lc s₀ ρ p v t ≤ εp ∧ platoonSpeedRmse N v t ≤ εv := Iff.rfl

theorem platoonSpacingRmse_nonneg {T : Type*} (N : ℕ) (lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (p v : ℕ → T → ℝ) (t : T) : 0 ≤ platoonSpacingRmse N lc s₀ ρ p v t := Real.sqrt_nonneg _

theorem platoonSpeedRmse_nonneg {T : Type*} (N : ℕ) (v : ℕ → T → ℝ) (t : T) :
    0 ≤ platoonSpeedRmse N v t := Real.sqrt_nonneg _

private lemma sqrt_sum_sq_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sqrt (∑ i ∈ s, (f i) ^ 2) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ sq_nonneg (f i)),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (f i)]
  exact forall₂_congr fun _ _ ↦ sq_eq_zero_iff

@[simp, grind =]
theorem platoonSpacingRmse_eq_zero_iff {T : Type*} {N : ℕ} {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → T → ℝ} {t : T} :
    platoonSpacingRmse N lc s₀ ρ p v t = 0 ↔
      ∀ i ∈ hdvSet N, headway lc p i t = vehicleSafeGap ρ s₀ v i t := by
  rw [platoonSpacingRmse_def, sqrt_sum_sq_eq_zero_iff]; exact forall₂_congr fun _ _ ↦ sub_eq_zero

/-- For `1 ≤ N`, `platoonSpeedRmse N v t = 0` iff every vehicle in `platoonSet N` has speed
`v_1(t)`. -/
theorem platoonSpeedRmse_eq_zero_iff {T : Type*} {N : ℕ} (hN : 1 ≤ N)
    {v : ℕ → T → ℝ} {t : T} :
    platoonSpeedRmse N v t = 0 ↔ ∀ i ∈ platoonSet N, v i t = v 1 t := by
  rw [platoonSpeedRmse_def, sqrt_sum_sq_eq_zero_iff]
  refine ⟨fun h i hi ↦ (sub_eq_zero.mp (h i hi)).trans
    (sub_eq_zero.mp (h 1 (mem_platoonSet.mpr (Or.inl rfl)))).symm, fun h ↦ ?_⟩
  have hmean : platoonMeanSpeed N v t = v 1 t := by
    rw [platoonMeanSpeed_def, Finset.sum_congr rfl fun i hi ↦ h i hi,
      Finset.sum_const, card_platoonSet hN, nsmul_eq_mul]
    exact mul_div_cancel_left₀ (v 1 t) (Nat.cast_ne_zero.mpr (by omega))
  exact fun i hi ↦ by rw [hmean, h i hi, sub_self]

/-- For continuous trajectories at `tp` and `1 ≤ N`, `IsPlatoonFormedAt` is equivalent to
vanishing of both RMSE metrics at `tp`. -/
theorem isPlatoonFormedAt_iff_rmse_eq_zero {N : ℕ} (hN : 1 ≤ N) {lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {p v : ℕ → ℝ → ℝ} {tp : ℝ}
    (hcont : ∀ i ∈ platoonSet N, ContinuousAt (p i) tp ∧ ContinuousAt (v i) tp) :
    IsPlatoonFormedAt N lc s₀ ρ p v tp ↔
      platoonSpacingRmse N lc s₀ ρ p v tp = 0 ∧ platoonSpeedRmse N v tp = 0 := by
  rw [isPlatoonFormedAt_iff_of_continuousAt hcont, platoonSpacingRmse_eq_zero_iff,
    platoonSpeedRmse_eq_zero_iff hN]

/-- Admissible solution predicate for the mixed-traffic platoon formation control problem on
`[t₀, t₀ + tf]` with formation time `tp ∈ (t₀, t₀ + tf]`, state/control bounds on `platoonSet N`,
and rear-end collision avoidance across `S`. -/
def IsPlatoonControlSolution (N : ℕ) (vMin vMax uMin uMax lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (S : Finset ℕ) (p v u : ℕ → ℝ → ℝ) (t₀ tp tf : ℝ) : Prop :=
  0 ≤ vMin ∧ t₀ < tp ∧ tp ≤ t₀ + tf ∧
    (∀ i ∈ platoonSet N, IsVehicleTrajectoryOn (p i) (v i) (u i) t₀ (t₀ + tf)) ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + tf), ∀ i ∈ platoonSet N,
      v i t ∈ Set.Icc vMin vMax ∧ u i t ∈ Set.Icc uMin uMax) ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + tf), IsRearEndSafeAt lc s₀ ρ p v S t) ∧
    IsPlatoonFormedAt N lc s₀ ρ p v tp

theorem isPlatoonControlSolution_def (N : ℕ) (vMin vMax uMin uMax lc s₀ : ℝ) (ρ : ℕ → ℝ)
    (S : Finset ℕ) (p v u : ℕ → ℝ → ℝ) (t₀ tp tf : ℝ) :
    IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf =
      (0 ≤ vMin ∧ t₀ < tp ∧ tp ≤ t₀ + tf ∧
        (∀ i ∈ platoonSet N, IsVehicleTrajectoryOn (p i) (v i) (u i) t₀ (t₀ + tf)) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + tf), ∀ i ∈ platoonSet N,
          v i t ∈ Set.Icc vMin vMax ∧ u i t ∈ Set.Icc uMin uMax) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + tf), IsRearEndSafeAt lc s₀ ρ p v S t) ∧
        IsPlatoonFormedAt N lc s₀ ρ p v tp) := rfl

@[simp, grind =]
theorem isPlatoonControlSolution_iff {N : ℕ} {vMin vMax uMin uMax lc s₀ : ℝ} {ρ : ℕ → ℝ}
    {S : Finset ℕ} {p v u : ℕ → ℝ → ℝ} {t₀ tp tf : ℝ} :
    IsPlatoonControlSolution N vMin vMax uMin uMax lc s₀ ρ S p v u t₀ tp tf ↔
      0 ≤ vMin ∧ t₀ < tp ∧ tp ≤ t₀ + tf ∧
        (∀ i ∈ platoonSet N, IsVehicleTrajectoryOn (p i) (v i) (u i) t₀ (t₀ + tf)) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + tf), ∀ i ∈ platoonSet N,
          v i t ∈ Set.Icc vMin vMax ∧ u i t ∈ Set.Icc uMin uMax) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + tf), IsRearEndSafeAt lc s₀ ρ p v S t) ∧
        IsPlatoonFormedAt N lc s₀ ρ p v tp := Iff.rfl

/-- Concrete heterogeneous three-vehicle (`N = 3`, `\rho_2 = 2 \ne 1 = \rho_3`) witness for
`IsPlatoonControlSolution` with positive speeds and rear-end safety across `platoonSet 3`. -/
theorem exists_heterogeneous_platoonControlSolution :
    ∃ (ρ : ℕ → ℝ) (p v u : ℕ → ℝ → ℝ),
      ρ 2 ≠ ρ 3 ∧ (∀ i ∈ platoonSet 3, 0 < ρ i) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 4, ∀ i ∈ platoonSet 3, 0 < v i t) ∧
        IsPlatoonControlSolution 3 0 35 (-5) 3 5 3 ρ (platoonSet 3) p v u 0 2 4 := by
  let ρ : ℕ → ℝ := fun i ↦ if i = 1 then 3 / 2 else if i = 2 then 2 else 1
  let p : ℕ → ℝ → ℝ := fun i t ↦
    if i = 0 then 74 + 12 * t else if i = 1 then 48 + 8 * t + (1 / 2) * t ^ 2
    else if i = 2 then 18 + 10 * t else 10 * t
  let v : ℕ → ℝ → ℝ := fun i t ↦ if i = 0 then 12 else if i = 1 then 8 + t else 10
  let u : ℕ → ℝ → ℝ := fun i _ ↦ if i = 1 then 1 else 0
  refine ⟨ρ, p, v, u, by norm_num [ρ], fun i hi ↦ ?_, fun t ht i hi ↦ ?_, ?_⟩
  · rw [mem_platoonSet_iff_Icc (by omega)] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> norm_num [ρ]
  · rw [mem_platoonSet_iff_Icc (by omega)] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · simp only [v, ↓reduceIte, one_ne_zero]; linarith [ht.1]
    · norm_num [v]
    · norm_num [v]
  · rw [isPlatoonControlSolution_iff]
    refine ⟨le_rfl, by norm_num, by norm_num, fun i hi ↦ ?_, fun t ht i hi ↦ ?_, fun t ht ↦ ?_, ?_⟩
    · rw [mem_platoonSet_iff_Icc (by omega)] at hi
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
      · exact isVehicleTrajectoryOn_of_const_accel (v₀ := 8) (a := 1)
          (fun t _ ↦ by simpa [p, v] using hasDerivAt_quad_pos 48 8 1 0 t)
          (fun _ _ ↦ by simp [v]) (fun _ _ ↦ by simp [u])
      · exact isVehicleTrajectoryOn_of_const_accel (v₀ := 10) (a := 0)
          (fun t _ ↦ by simpa [p, v] using hasDerivAt_quad_pos 18 10 0 0 t)
          (fun _ _ ↦ by simp [v]) (fun _ _ ↦ by simp [u])
      · exact isVehicleTrajectoryOn_of_const_accel (v₀ := 10) (a := 0)
          (fun t _ ↦ by simpa [p, v] using hasDerivAt_quad_pos 0 10 0 0 t)
          (fun _ _ ↦ by simp [v]) (fun _ _ ↦ by simp [u])
    · rw [mem_platoonSet_iff_Icc (by omega)] at hi; simp only [Set.mem_Icc] at ht
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
      · simp only [Set.mem_Icc, v, u, ↓reduceIte, one_ne_zero]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
      · norm_num [Set.mem_Icc, v, u]
      · norm_num [Set.mem_Icc, v, u]
    · rw [isRearEndSafeAt_iff]; intro i hi
      rw [mem_platoonSet_iff_Icc (by omega)] at hi; simp only [Set.mem_Icc] at ht
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
      · norm_num [vehicleSafeGap_apply, headway_apply, ρ, p, v]; nlinarith [ht.1, ht.2]
      · norm_num [vehicleSafeGap_apply, headway_apply, ρ, p, v]; nlinarith [sq_nonneg (t - 2)]
      · norm_num [vehicleSafeGap_apply, headway_apply, ρ, p, v]
    · have hp_cont (i : ℕ) : Continuous (p i) := by dsimp only [p]; split_ifs <;> fun_prop
      have hv_cont (i : ℕ) : Continuous (v i) := by dsimp only [v]; split_ifs <;> fun_prop
      rw [isPlatoonFormedAt_iff_of_continuousAt
        (fun i _ ↦ ⟨(hp_cont i).continuousAt, (hv_cont i).continuousAt⟩)]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rw [mem_hdvSet] at hi
        rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;> norm_num [ρ, p, v]
      · rw [mem_platoonSet_iff_Icc (by omega)] at hi
        rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;> norm_num [v]

end Papers.arxiv_2205_10673
