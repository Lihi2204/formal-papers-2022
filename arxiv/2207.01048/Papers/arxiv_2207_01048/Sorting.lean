module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lion, Farhad Arbab, Carolyn
   Talcott, "A Formal Framework for Distributed Cyber-Physical Systems", arXiv:2207.01048,
   https://arxiv.org/abs/2207.01048. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01048.Applications
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three-Robot Minimalist Sorting Coordination (Section 4.3, Table 4)

Formalization of the genuine 3-robot grid dynamics (`main.tex:539-544, 631-684`, Table 4) of
Benjamin Lion, Farhad Arbab, and Carolyn Talcott, *A Formal Framework for Distributed
Cyber-Physical Systems* (`arXiv:2207.01048`), covering:

- `sortingGrid`, `sortingSystem`: the 3-robot Table 4 component system composed with the
  discrete `3 × 2` collision-aware grid `G_μ({1, 2, 3})` under `Σ_RF`.
- `minimalistCoordinator`: the minimalist coordinator `C₁₂` over `E_R(1, 1) ∪ {N(2)}`.
- `no_single_robot_sorting_coordinator`: impossibility of single-robot-interface sorting
  coordination for sensor-receptive coordinators with nonempty composite behavior.
- `minimalistCoordinator_not_conforms_unconstrained`: counterexample showing `C₁₂` fails when
  inter-step delays are unconstrained.
- `scheduledSortingSystem`, `no_single_robot_sorting_coordinator_scheduled`,
  `minimalist_coordinator_conforms`: sharp repair under coordinated inter-robot cadence.
-/

public section

namespace Papers.arxiv_2207_01048

universe u

section ThreeRobotSorting

/-- Velocity vector `v(d, p)` (`main.tex:311`) for period `T = 1`. -/
@[expose] def robotVel (d : Direction) (p : ℝ) : ℝ × ℝ :=
  match d with
  | .north => (0, p)
  | .south => (0, -p)
  | .west => (-p, 0)
  | .east => (p, 0)

theorem robotVel_north (p : ℝ) : robotVel .north p = (0, p) := rfl
theorem robotVel_south (p : ℝ) : robotVel .south p = (0, -p) := rfl
theorem robotVel_west (p : ℝ) : robotVel .west p = (-p, 0) := rfl
theorem robotVel_east (p : ℝ) : robotVel .east p = (p, 0) := rfl

private theorem robotVel_injective_one {d₁ d₂ : Direction}
    (h : robotVel d₁ 1 = robotVel d₂ 1) : d₁ = d₂ := by
  cases d₁ <;> cases d₂ <;> (try rfl) <;>
    simp only [robotVel, Prod.mk.injEq] at h <;> norm_num at h

/-- Robot 1 move north (`N(1)`). -/
@[expose] def evN1 : CPSEvent ℕ := CPSEvent.robotMove 1 Direction.north 1
/-- Robot 1 move west (`W(1)`). -/
@[expose] def evW1 : CPSEvent ℕ := CPSEvent.robotMove 1 Direction.west 1
/-- Robot 1 move south (`S(1)`). -/
@[expose] def evS1 : CPSEvent ℕ := CPSEvent.robotMove 1 Direction.south 1
/-- Robot 2 move north (`N(2)`). -/
@[expose] def evN2 : CPSEvent ℕ := CPSEvent.robotMove 2 Direction.north 1
/-- Robot 2 move west (`W(2)`). -/
@[expose] def evW2 : CPSEvent ℕ := CPSEvent.robotMove 2 Direction.west 1
/-- Robot 2 move south (`S(2)`). -/
@[expose] def evS2 : CPSEvent ℕ := CPSEvent.robotMove 2 Direction.south 1
/-- Robot 2 move east (`E(2)`). -/
@[expose] def evE2 : CPSEvent ℕ := CPSEvent.robotMove 2 Direction.east 1
/-- Robot 3 move east (`E(3)`). -/
@[expose] def evE3 : CPSEvent ℕ := CPSEvent.robotMove 3 Direction.east 1

theorem evN1_def : evN1 = CPSEvent.robotMove 1 Direction.north 1 := rfl
theorem evW1_def : evW1 = CPSEvent.robotMove 1 Direction.west 1 := rfl
theorem evS1_def : evS1 = CPSEvent.robotMove 1 Direction.south 1 := rfl
theorem evN2_def : evN2 = CPSEvent.robotMove 2 Direction.north 1 := rfl
theorem evW2_def : evW2 = CPSEvent.robotMove 2 Direction.west 1 := rfl
theorem evS2_def : evS2 = CPSEvent.robotMove 2 Direction.south 1 := rfl
theorem evE2_def : evE2 = CPSEvent.robotMove 2 Direction.east 1 := rfl
theorem evE3_def : evE3 = CPSEvent.robotMove 3 Direction.east 1 := rfl

/-- Interface `E_sorted({1, 2, 3}) = E_R(1, 1) ∪ E_R(2, 1) ∪ E_R(3, 1) ∪ E_G({1, 2, 3})`
of the 3-robot sorting system (`main.tex:662`). -/
def sortingSystemInterface : Set (CPSEvent ℕ) :=
  robotInterface 1 1 ∪ robotInterface 2 1 ∪ robotInterface 3 1 ∪ gridInterface {1, 2, 3}

theorem sortingSystemInterface_eq :
    sortingSystemInterface =
      robotInterface 1 1 ∪ robotInterface 2 1 ∪ robotInterface 3 1 ∪ gridInterface {1, 2, 3} := by
  rfl

/-- Unit time period `T = 1` for discrete robot-grid step traces. -/
@[expose] def unitPeriod : PosReal := ⟨1, zero_lt_one⟩

theorem unitPeriod_val : unitPeriod.1 = 1 := rfl

theorem periodic_unitTime (f : ℕ → Set (CPSEvent ℕ)) :
    (TES.periodic f unitPeriod).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := by
  apply TES.time_eq_of_dom_eq
  ext t
  simp only [TES.mem_dom_iff, TES.periodic_time]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, Subtype.ext (by simp [TES.natMulPos_val, unitPeriod])⟩
  · rintro ⟨i, h⟩
    refine ⟨i, Subtype.ext ?_⟩
    have hv := congrArg Subtype.val h
    simp only [TES.constNat_time_val] at hv
    simpa [TES.natMulPos_val, unitPeriod] using hv

theorem union_obs_of_time_eq {𝔼 : Type u} {σ τ : TES 𝔼} (ht : σ.time = τ.time) :
    (σ.union τ).time = σ.time ∧ ∀ k : ℕ, (σ.union τ).obs k = σ.obs k ∪ τ.obs k := by
  have hdom : (σ.union τ).dom = σ.dom := by
    rw [TES.dom_union, TES.dom_eq_of_time_eq ht, Set.union_self]
  have htime : (σ.union τ).time = σ.time := TES.time_eq_of_dom_eq hdom
  refine ⟨htime, fun k => ?_⟩
  calc
    (σ.union τ).obs k = (σ.union τ).atTime ((σ.union τ).time k) := (TES.atTime_time _ k).symm
    _ = (σ.union τ).atTime (σ.time k) := by rw [htime]
    _ = σ.atTime (σ.time k) ∪ τ.atTime (σ.time k) := TES.atTime_union _ _ _
    _ = σ.obs k ∪ τ.atTime (τ.time k) := by rw [TES.atTime_time, ht]
    _ = σ.obs k ∪ τ.obs k := by rw [TES.atTime_time]

theorem evN1_mem_R1 : evN1 ∈ robotInterface 1 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evW1_mem_R1 : evW1 ∈ robotInterface 1 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.west, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evS1_mem_R1 : evS1 ∈ robotInterface 1 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.south, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evN2_mem_R2 : evN2 ∈ robotInterface 2 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.north, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evW2_mem_R2 : evW2 ∈ robotInterface 2 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.west, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evS2_mem_R2 : evS2 ∈ robotInterface 2 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.south, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evE2_mem_R2 : evE2 ∈ robotInterface 2 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.east, 1, zero_le_one, le_refl 1, rfl⟩)

theorem evE3_mem_R3 : evE3 ∈ robotInterface 3 1 :=
  mem_robotInterface_iff.mpr (Or.inl ⟨Direction.east, 1, zero_le_one, le_refl 1, rfl⟩)

theorem robotInterface_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (robotInterface i 1) (robotInterface j 1) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rw [mem_robotInterface_iff] at he₁ he₂
  rcases he₁ with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
    rcases he₂ with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;>
    cases h <;> exact hij rfl

theorem fieldPos_not_mem_robotInterface1 (i : ℕ) (x y : ℝ) :
    CPSEvent.fieldPos i x y ∉ robotInterface 1 1 := by
  rw [mem_robotInterface_iff]
  rintro (⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> cases h

theorem gridEvent_not_mem_robotInterface1 {e : CPSEvent ℕ} {I : Set ℕ}
    (heG : e ∈ gridInterface I) : e ∉ robotInterface 1 1 := by
  intro heR
  rw [mem_gridInterface_iff] at heG
  rw [mem_robotInterface_iff] at heR
  rcases heG with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;>
    (rw [hEq] at heR; rcases heR with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> cases h)

theorem hasRobotEvent_R123 :
    hasRobotEvent (robotInterface 1 1 ∪ robotInterface 2 1 ∪ robotInterface 3 1) :=
  mem_hasRobotEvent_iff.mpr ⟨evN1, Or.inl (Or.inl evN1_mem_R1), trivial⟩

theorem not_hasRobotEvent_grid (I : Set ℕ) :
    ¬ hasRobotEvent (gridInterface I) := by
  rw [mem_hasRobotEvent_iff]
  rintro ⟨e, heG, he⟩
  rw [mem_gridInterface_iff] at heG
  rcases heG with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact he

/-- Table 4 trace of robot `R(1)` (`main.tex:634-644`): `N(1), W(1), W(1), S(1)` at steps
`n₁ < n₂ < n₃ < n₄`, followed by sensor reading `read(1, (x, y))` for `k ≥ n₅ > n₄`. -/
def table4R1Trace (n₁ n₂ n₃ n₄ n₅ : ℕ) (x y : ℤ) : TES (CPSEvent ℕ) :=
  TES.periodic
    (fun k =>
      (if k = n₁ then {evN1} else ∅) ∪
      (if k = n₂ then {evW1} else ∅) ∪
      (if k = n₃ then {evW1} else ∅) ∪
      (if k = n₄ then {evS1} else ∅) ∪
      (if n₅ ≤ k then {CPSEvent.robotRead 1 x y} else ∅))
    unitPeriod

/-- Table 4 trace of robot `R(2)` (`main.tex:634-644`): `N(2), W(2), S(2), E(2)` at steps
`m₁ < m₂ < m₃ < m₄`, followed by sensor reading `read(2, (x, y))` for `k ≥ m₅ > m₄`. -/
def table4R2Trace (m₁ m₂ m₃ m₄ m₅ : ℕ) (x y : ℤ) : TES (CPSEvent ℕ) :=
  TES.periodic
    (fun k =>
      (if k = m₁ then {evN2} else ∅) ∪
      (if k = m₂ then {evW2} else ∅) ∪
      (if k = m₃ then {evS2} else ∅) ∪
      (if k = m₄ then {evE2} else ∅) ∪
      (if m₅ ≤ k then {CPSEvent.robotRead 2 x y} else ∅))
    unitPeriod

/-- Table 4 trace of robot `R(3)` (`main.tex:634-644`): `E(3), E(3)` at steps `k₁ < k₂`,
followed by sensor reading `read(3, (x, y))` for `k ≥ k₃ > k₂`. -/
def table4R3Trace (k₁ k₂ k₃ : ℕ) (x y : ℤ) : TES (CPSEvent ℕ) :=
  TES.periodic
    (fun k =>
      (if k = k₁ then {evE3} else ∅) ∪
      (if k = k₂ then {evE3} else ∅) ∪
      (if k₃ ≤ k then {CPSEvent.robotRead 3 x y} else ∅))
    unitPeriod

theorem table4R1_obs_eq {n₁ n₂ n₃ n₄ n₅ : ℕ} {x y : ℤ} {k : ℕ} :
    (table4R1Trace n₁ n₂ n₃ n₄ n₅ x y).obs k =
      (if k = n₁ then {evN1} else ∅) ∪
      (if k = n₂ then {evW1} else ∅) ∪
      (if k = n₃ then {evW1} else ∅) ∪
      (if k = n₄ then {evS1} else ∅) ∪
      (if n₅ ≤ k then {CPSEvent.robotRead 1 x y} else ∅) :=
  TES.periodic_obs _ unitPeriod k

theorem table4R2_obs_eq {m₁ m₂ m₃ m₄ m₅ : ℕ} {x y : ℤ} {k : ℕ} :
    (table4R2Trace m₁ m₂ m₃ m₄ m₅ x y).obs k =
      (if k = m₁ then {evN2} else ∅) ∪
      (if k = m₂ then {evW2} else ∅) ∪
      (if k = m₃ then {evS2} else ∅) ∪
      (if k = m₄ then {evE2} else ∅) ∪
      (if m₅ ≤ k then {CPSEvent.robotRead 2 x y} else ∅) :=
  TES.periodic_obs _ unitPeriod k

theorem table4R3_obs_eq {k₁ k₂ k₃ : ℕ} {x y : ℤ} {k : ℕ} :
    (table4R3Trace k₁ k₂ k₃ x y).obs k =
      (if k = k₁ then {evE3} else ∅) ∪
      (if k = k₂ then {evE3} else ∅) ∪
      (if k₃ ≤ k then {CPSEvent.robotRead 3 x y} else ∅) :=
  TES.periodic_obs _ unitPeriod k

theorem table4R1Trace_time (n₁ n₂ n₃ n₄ n₅ : ℕ) (x y : ℤ) :
    (table4R1Trace n₁ n₂ n₃ n₄ n₅ x y).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
  periodic_unitTime _

theorem table4R1Trace_time_val (n₁ n₂ n₃ n₄ n₅ : ℕ) (x y : ℤ) (k : ℕ) :
    ((table4R1Trace n₁ n₂ n₃ n₄ n₅ x y).time k).1 = (k : ℝ) + 1 := by
  rw [table4R1Trace, TES.periodic_time, TES.natMulPos_val, unitPeriod_val]
  push_cast
  ring

theorem table4R2Trace_time (m₁ m₂ m₃ m₄ m₅ : ℕ) (x y : ℤ) :
    (table4R2Trace m₁ m₂ m₃ m₄ m₅ x y).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
  periodic_unitTime _

theorem table4R3Trace_time (k₁ k₂ k₃ : ℕ) (x y : ℤ) :
    (table4R3Trace k₁ k₂ k₃ x y).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
  periodic_unitTime _

theorem table4R1Trace_mem_over {n₁ n₂ n₃ n₄ n₅ : ℕ} {x y : ℤ}
    (hx : -20 ≤ x ∧ x ≤ 20) (hy : -20 ≤ y ∧ y ≤ 20) :
    table4R1Trace n₁ n₂ n₃ n₄ n₅ x y ∈ TES.over (robotInterface 1 1) := by
  rw [TES.mem_over_iff]
  intro k e he
  simp only [table4R1_obs_eq, Set.mem_union] at he
  rcases he with (((h1 | h2) | h3) | h4) | h5
  · split_ifs at h1 <;> [rcases h1 with rfl; exact False.elim h1]; exact evN1_mem_R1
  · split_ifs at h2 <;> [rcases h2 with rfl; exact False.elim h2]; exact evW1_mem_R1
  · split_ifs at h3 <;> [rcases h3 with rfl; exact False.elim h3]; exact evW1_mem_R1
  · split_ifs at h4 <;> [rcases h4 with rfl; exact False.elim h4]; exact evS1_mem_R1
  · split_ifs at h5 <;> [rcases h5 with rfl; exact False.elim h5]
    exact mem_robotInterface_iff.mpr (Or.inr ⟨x, y, hx.1, hx.2, hy.1, hy.2, rfl⟩)

theorem table4R2Trace_mem_over {m₁ m₂ m₃ m₄ m₅ : ℕ} {x y : ℤ}
    (hx : -20 ≤ x ∧ x ≤ 20) (hy : -20 ≤ y ∧ y ≤ 20) :
    table4R2Trace m₁ m₂ m₃ m₄ m₅ x y ∈ TES.over (robotInterface 2 1) := by
  rw [TES.mem_over_iff]
  intro k e he
  simp only [table4R2_obs_eq, Set.mem_union] at he
  rcases he with (((h1 | h2) | h3) | h4) | h5
  · split_ifs at h1 <;> [rcases h1 with rfl; exact False.elim h1]; exact evN2_mem_R2
  · split_ifs at h2 <;> [rcases h2 with rfl; exact False.elim h2]; exact evW2_mem_R2
  · split_ifs at h3 <;> [rcases h3 with rfl; exact False.elim h3]; exact evS2_mem_R2
  · split_ifs at h4 <;> [rcases h4 with rfl; exact False.elim h4]; exact evE2_mem_R2
  · split_ifs at h5 <;> [rcases h5 with rfl; exact False.elim h5]
    exact mem_robotInterface_iff.mpr (Or.inr ⟨x, y, hx.1, hx.2, hy.1, hy.2, rfl⟩)

theorem table4R3Trace_mem_over {k₁ k₂ k₃ : ℕ} {x y : ℤ}
    (hx : -20 ≤ x ∧ x ≤ 20) (hy : -20 ≤ y ∧ y ≤ 20) :
    table4R3Trace k₁ k₂ k₃ x y ∈ TES.over (robotInterface 3 1) := by
  rw [TES.mem_over_iff]
  intro k e he
  simp only [table4R3_obs_eq, Set.mem_union] at he
  rcases he with (h1 | h2) | h3
  · split_ifs at h1 <;> [rcases h1 with rfl; exact False.elim h1]; exact evE3_mem_R3
  · split_ifs at h2 <;> [rcases h2 with rfl; exact False.elim h2]; exact evE3_mem_R3
  · split_ifs at h3 <;> [rcases h3 with rfl; exact False.elim h3]
    exact mem_robotInterface_iff.mpr (Or.inr ⟨x, y, hx.1, hx.2, hy.1, hy.2, rfl⟩)

/-- Robot `R(1)` component for the Table 4 scenario (`main.tex:634-644`). -/
def table4R1 : Component (CPSEvent ℕ) where
  interface := robotInterface 1 1
  behavior :=
    { σ | ∃ n₁ n₂ n₃ n₄ n₅ : ℕ, ∃ x y : ℤ,
      n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅ ∧
      -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
      σ = table4R1Trace n₁ n₂ n₃ n₄ n₅ x y }
  behavior_subset := by
    rintro _ ⟨_, _, _, _, _, x, y, _, _, _, _, hx1, hx2, hy1, hy2, rfl⟩
    exact table4R1Trace_mem_over ⟨hx1, hx2⟩ ⟨hy1, hy2⟩

/-- Robot `R(2)` component for the Table 4 scenario (`main.tex:634-644`). -/
def table4R2 : Component (CPSEvent ℕ) where
  interface := robotInterface 2 1
  behavior :=
    { σ | ∃ m₁ m₂ m₃ m₄ m₅ : ℕ, ∃ x y : ℤ,
      m₁ < m₂ ∧ m₂ < m₃ ∧ m₃ < m₄ ∧ m₄ < m₅ ∧
      -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
      σ = table4R2Trace m₁ m₂ m₃ m₄ m₅ x y }
  behavior_subset := by
    rintro _ ⟨_, _, _, _, _, x, y, _, _, _, _, hx1, hx2, hy1, hy2, rfl⟩
    exact table4R2Trace_mem_over ⟨hx1, hx2⟩ ⟨hy1, hy2⟩

/-- Robot `R(3)` component for the Table 4 scenario (`main.tex:634-644`). -/
def table4R3 : Component (CPSEvent ℕ) where
  interface := robotInterface 3 1
  behavior :=
    { σ | ∃ k₁ k₂ k₃ : ℕ, ∃ x y : ℤ,
      k₁ < k₂ ∧ k₂ < k₃ ∧
      -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
      σ = table4R3Trace k₁ k₂ k₃ x y }
  behavior_subset := by
    rintro _ ⟨_, _, _, x, y, _, _, hx1, hx2, hy1, hy2, rfl⟩
    exact table4R3Trace_mem_over ⟨hx1, hx2⟩ ⟨hy1, hy2⟩

@[simp]
theorem table4R1_interface : table4R1.interface = robotInterface 1 1 := by rfl

@[simp]
theorem table4R2_interface : table4R2.interface = robotInterface 2 1 := by rfl

@[simp]
theorem table4R3_interface : table4R3.interface = robotInterface 3 1 := by rfl

theorem mem_table4R1_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ table4R1.behavior ↔
      ∃ n₁ n₂ n₃ n₄ n₅ : ℕ, ∃ x y : ℤ,
        n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅ ∧
        -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
        σ = table4R1Trace n₁ n₂ n₃ n₄ n₅ x y :=
  Iff.rfl

theorem mem_table4R2_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ table4R2.behavior ↔
      ∃ m₁ m₂ m₃ m₄ m₅ : ℕ, ∃ x y : ℤ,
        m₁ < m₂ ∧ m₂ < m₃ ∧ m₃ < m₄ ∧ m₄ < m₅ ∧
        -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧
        σ = table4R2Trace m₁ m₂ m₃ m₄ m₅ x y :=
  Iff.rfl

theorem mem_table4R3_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ table4R3.behavior ↔
      ∃ k₁ k₂ k₃ : ℕ, ∃ x y : ℤ, k₁ < k₂ ∧ k₂ < k₃ ∧
        -20 ≤ x ∧ x ≤ 20 ∧ -20 ≤ y ∧ y ≤ 20 ∧ σ = table4R3Trace k₁ k₂ k₃ x y := by
  rfl

/-- Discrete `3 × 2` grid component `G_μ({1, 2, 3})` (`main.tex:543, 553-562, 627-660`):
tracks object positions from `μ(1) = (3, 0), μ(2) = (2, 0), μ(3) = (1, 0)` under unit moves
bounded by the `3 × 2` free rectangle and non-overlapping cell physics. -/
def sortingGrid : Component (CPSEvent ℕ) where
  interface := gridInterface {1, 2, 3}
  behavior :=
    { σ ∈ TES.over (gridInterface {1, 2, 3}) |
      σ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time ∧
      ∃ move : ℕ → ℕ → Option Direction,
        (∀ k i : ℕ, ∀ d : Direction,
          (i = 1 ∨ i = 2 ∨ i = 3) →
          (CPSEvent.fieldMove i (robotVel d 1).1 (robotVel d 1).2 ∈ σ.obs k ↔
            move k i = some d)) ∧
        (∀ k i : ℕ, ∀ x y : ℕ,
          CPSEvent.fieldPos i (x : ℝ) (y : ℝ) ∈ σ.obs k →
          (i = 1 ∨ i = 2 ∨ i = 3) ∧ ((x : ℤ), (y : ℤ)) = gridTraj move k i) }
  behavior_subset _ h := h.1

@[simp]
theorem sortingGrid_interface : sortingGrid.interface = gridInterface {1, 2, 3} := by rfl

theorem mem_sortingGrid_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ sortingGrid.behavior ↔
      σ ∈ TES.over (gridInterface {1, 2, 3}) ∧
      σ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time ∧
      ∃ move : ℕ → ℕ → Option Direction,
        (∀ k i : ℕ, ∀ d : Direction,
          (i = 1 ∨ i = 2 ∨ i = 3) →
          (CPSEvent.fieldMove i (robotVel d 1).1 (robotVel d 1).2 ∈ σ.obs k ↔
            move k i = some d)) ∧
        (∀ k i : ℕ, ∀ x y : ℕ,
          CPSEvent.fieldPos i (x : ℝ) (y : ℝ) ∈ σ.obs k →
          (i = 1 ∨ i = 2 ∨ i = 3) ∧ ((x : ℤ), (y : ℤ)) = gridTraj move k i) := by
  rfl

/-- The genuine 3-robot sorting system `S = (R(1) ⋈ R(2) ⋈ R(3)) ×_{Σ_RF} G_μ({1, 2, 3})`
(`main.tex:631-668`, Table 4). -/
noncomputable def sortingSystem : Component (CPSEvent ℕ) :=
  Component.prod (fieldRobotSig ℕ robotVel)
    (syncProd (syncProd table4R1 table4R2) table4R3) sortingGrid

theorem sortingSystem_def :
    sortingSystem =
      Component.prod (fieldRobotSig ℕ robotVel)
        (syncProd (syncProd table4R1 table4R2) table4R3) sortingGrid := by
  rfl

theorem sortingSystem_interface : sortingSystem.interface = sortingSystemInterface := by
  rw [sortingSystem, fieldRobotProd_interface, syncProd_interface, syncProd_interface]
  rfl

theorem mem_sortingSystem_behavior_iff {η : TES (CPSEvent ℕ)} :
    η ∈ sortingSystem.behavior ↔
      ∃ σ ∈ (syncProd (syncProd table4R1 table4R2) table4R3).behavior,
        ∃ τ ∈ sortingGrid.behavior,
          fieldRobotRel robotVel
            (syncProd (syncProd table4R1 table4R2) table4R3).interface
            sortingGrid.interface σ τ ∧
          η = σ.union τ := by
  rw [sortingSystem_def]
  exact mem_fieldRobotProd_behavior_iff

/-- Minimalist coordinator `C₁₂` over `E_R(1, 1) ∪ {N(2)}` (`main.tex:679-681`): enforces that
every `N(1)` observation of `R(1)` occurs one period (`T = 1`) after an `N(2)` observation of
`R(2)`. -/
def minimalistCoordinator : Component (CPSEvent ℕ) where
  interface := robotInterface 1 1 ∪ {evN2}
  behavior :=
    { σ ∈ TES.over (robotInterface 1 1 ∪ {evN2}) |
      ∀ t₁ : PosReal, evN1 ∈ σ.atTime t₁ →
        ∃ t₂ : PosReal, t₁.1 = t₂.1 + 1 ∧ evN2 ∈ σ.atTime t₂ }
  behavior_subset _ h := h.1

@[simp]
theorem minimalistCoordinator_interface :
    minimalistCoordinator.interface = robotInterface 1 1 ∪ {evN2} := by rfl

theorem mem_minimalistCoordinator_behavior_iff {σ : TES (CPSEvent ℕ)} :
    σ ∈ minimalistCoordinator.behavior ↔
      σ ∈ TES.over (robotInterface 1 1 ∪ {evN2}) ∧
      ∀ t₁ : PosReal, evN1 ∈ σ.atTime t₁ →
        ∃ t₂ : PosReal, t₁.1 = t₂.1 + 1 ∧ evN2 ∈ σ.atTime t₂ := by
  rfl

/-- Sensor-receptivity for robot 1 (`main.tex:676`): `C` constrains robot 1's move schedule
without post-selecting on (or rejecting valid physical values of) sensor readings
`robotRead 1 x y`. -/
def SensorReceptive1 (C : Component (CPSEvent ℕ)) : Prop :=
  ∀ τ ∈ C.behavior, ∀ τ' ∈ TES.over C.interface,
    (∀ t : PosReal, ∀ e : CPSEvent ℕ,
      (∀ x y : ℤ, e ≠ CPSEvent.robotRead 1 x y) → (e ∈ τ'.atTime t ↔ e ∈ τ.atTime t)) →
    τ' ∈ C.behavior

theorem sensorReceptive1_iff {C : Component (CPSEvent ℕ)} :
    SensorReceptive1 C ↔
      ∀ τ ∈ C.behavior, ∀ τ' ∈ TES.over C.interface,
        (∀ t : PosReal, ∀ e : CPSEvent ℕ,
          (∀ x y : ℤ, e ≠ CPSEvent.robotRead 1 x y) → (e ∈ τ'.atTime t ↔ e ∈ τ.atTime t)) →
        τ' ∈ C.behavior :=
  Iff.rfl

theorem SensorReceptive1.apply {C : Component (CPSEvent ℕ)} (h : SensorReceptive1 C)
    {τ : TES (CPSEvent ℕ)} (hτ : τ ∈ C.behavior)
    {τ' : TES (CPSEvent ℕ)} (hτ' : τ' ∈ TES.over C.interface)
    (heq : ∀ t : PosReal, ∀ e : CPSEvent ℕ,
      (∀ x y : ℤ, e ≠ CPSEvent.robotRead 1 x y) → (e ∈ τ'.atTime t ↔ e ∈ τ.atTime t)) :
    τ' ∈ C.behavior :=
  h τ hτ τ' hτ' heq

private def replaceRobot1Read (x y : ℤ) (τ : TES (CPSEvent ℕ)) : TES (CPSEvent ℕ) where
  obs :=
    ⟨fun i =>
      (fun e => match e with
        | CPSEvent.robotRead 1 _ _ => CPSEvent.robotRead 1 x y
        | _ => e) '' τ.obs i⟩
  time := τ.time
  strictMono_time := τ.strictMono_time
  nonZeno := τ.nonZeno

private theorem replaceRobot1Read_dom (x y : ℤ) (τ : TES (CPSEvent ℕ)) :
    (replaceRobot1Read x y τ).dom = τ.dom :=
  TES.dom_eq_of_time_eq rfl

private theorem replaceRobot1Read_atTime (x y : ℤ) (τ : TES (CPSEvent ℕ)) (t : PosReal) :
    (replaceRobot1Read x y τ).atTime t =
      (fun e => match e with
        | CPSEvent.robotRead 1 _ _ => CPSEvent.robotRead 1 x y
        | _ => e) '' τ.atTime t := by
  by_cases ht : t ∈ τ.dom
  · obtain ⟨i, rfl⟩ := TES.mem_dom_iff.mp ht
    have htime : (replaceRobot1Read x y τ).time i = τ.time i := rfl
    calc
      (replaceRobot1Read x y τ).atTime (τ.time i)
          = (replaceRobot1Read x y τ).atTime ((replaceRobot1Read x y τ).time i) := by rw [htime]
      _ = (replaceRobot1Read x y τ).obs i := TES.atTime_time _ i
      _ = _ := by rw [TES.atTime_time]; rfl
  · have hnot : t ∉ (replaceRobot1Read x y τ).dom := by rwa [replaceRobot1Read_dom]
    rw [TES.atTime_of_not_mem_dom hnot, TES.atTime_of_not_mem_dom ht, Set.image_empty]

private theorem replaceRobot1Read_mem_over {x y : ℤ}
    (hx : -20 ≤ x ∧ x ≤ 20) (hy : -20 ≤ y ∧ y ≤ 20)
    {τ : TES (CPSEvent ℕ)} (hτ : τ ∈ TES.over (robotInterface 1 1)) :
    replaceRobot1Read x y τ ∈ TES.over (robotInterface 1 1) := by
  rw [TES.mem_over_iff]
  rintro k e ⟨e₀, he₀, rfl⟩
  have he₀R := (TES.mem_over_iff.mp hτ k) he₀
  rw [mem_robotInterface_iff] at he₀R ⊢
  rcases he₀R with ⟨d, p, hp0, hp1, rfl⟩ | ⟨x₀, y₀, _, _, _, _, rfl⟩
  · exact Or.inl ⟨d, p, hp0, hp1, rfl⟩
  · exact Or.inr ⟨x, y, hx.1, hx.2, hy.1, hy.2, rfl⟩

private theorem replaceRobot1Read_nonRead_iff (x y : ℤ) (τ : TES (CPSEvent ℕ))
    (t : PosReal) {e : CPSEvent ℕ} (hne : ∀ a b : ℤ, e ≠ CPSEvent.robotRead 1 a b) :
    e ∈ (replaceRobot1Read x y τ).atTime t ↔ e ∈ τ.atTime t := by
  rw [replaceRobot1Read_atTime]
  constructor
  · rintro ⟨e₀, he₀, heq⟩
    cases e₀ with
    | robotMove _ _ _ | fieldPos _ _ _ | fieldMove _ _ _ => simpa using heq ▸ he₀
    | robotRead id a b =>
      cases id with
      | zero => simpa using heq ▸ he₀
      | succ id' =>
        cases id' with
        | zero => exact absurd heq.symm (hne x y)
        | succ _ => simpa using heq ▸ he₀
  · intro he
    refine ⟨e, he, ?_⟩
    cases e with
    | robotMove _ _ _ | fieldPos _ _ _ | fieldMove _ _ _ => rfl
    | robotRead id a b =>
      cases id with
      | zero => rfl
      | succ id' =>
        cases id' with
        | zero => exact absurd rfl (hne a b)
        | succ _ => rfl

private theorem table4_union3_spec
    {n₁ n₂ n₃ n₄ n₅ m₁ m₂ m₃ m₄ m₅ k₁ k₂ k₃ : ℕ}
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hx₁ : -20 ≤ x₁ ∧ x₁ ≤ 20) (hy₁ : -20 ≤ y₁ ∧ y₁ ≤ 20)
    (hx₂ : -20 ≤ x₂ ∧ x₂ ≤ 20) (hy₂ : -20 ≤ y₂ ∧ y₂ ≤ 20)
    (hx₃ : -20 ≤ x₃ ∧ x₃ ≤ 20) (hy₃ : -20 ≤ y₃ ∧ y₃ ≤ 20)
    (hn : n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅)
    (hm : m₁ < m₂ ∧ m₂ < m₃ ∧ m₃ < m₄ ∧ m₄ < m₅)
    (hk : k₁ < k₂ ∧ k₂ < k₃) :
    let τ₁ := table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁
    let τ₂ := table4R2Trace m₁ m₂ m₃ m₄ m₅ x₂ y₂
    let τ₃ := table4R3Trace k₁ k₂ k₃ x₃ y₃
    let τ := (τ₁.union τ₂).union τ₃
    τ ∈ (syncProd (syncProd table4R1 table4R2) table4R3).behavior ∧
    τ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time ∧
    ∀ k : ℕ, τ.obs k = τ₁.obs k ∪ τ₂.obs k ∪ τ₃.obs k := by
  intro τ₁ τ₂ τ₃ τ
  have h1m : τ₁ ∈ table4R1.behavior :=
    ⟨n₁, n₂, n₃, n₄, n₅, x₁, y₁, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2,
      hx₁.1, hx₁.2, hy₁.1, hy₁.2, rfl⟩
  have h2m : τ₂ ∈ table4R2.behavior :=
    ⟨m₁, m₂, m₃, m₄, m₅, x₂, y₂, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2,
      hx₂.1, hx₂.2, hy₂.1, hy₂.2, rfl⟩
  have h3m : τ₃ ∈ table4R3.behavior :=
    ⟨k₁, k₂, k₃, x₃, y₃, hk.1, hk.2, hx₃.1, hx₃.2, hy₃.1, hy₃.2, rfl⟩
  have ht1 : τ₁.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
  have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
  have h12_mem : τ₁.union τ₂ ∈ (syncProd table4R1 table4R2).behavior := by
    rw [syncProd_behavior_of_disjoint (robotInterface_disjoint (by decide))]
    exact ⟨τ₁, h1m, τ₂, h2m, rfl⟩
  have hdisj12_3 : Disjoint (syncProd table4R1 table4R2).interface table4R3.interface := by
    rw [syncProd_interface]
    exact Disjoint.union_left (robotInterface_disjoint (by decide))
      (robotInterface_disjoint (by decide))
  refine ⟨?_, (h123.1.trans h12.1).trans ht1, fun k => by rw [h123.2, h12.2]⟩
  rw [syncProd_behavior_of_disjoint hdisj12_3]
  exact ⟨τ₁.union τ₂, h12_mem, τ₃, h3m, rfl⟩

/-- Construct a periodic grid TES matching `move` velocities at every step and reporting
positions of robots `1`, `2`, `3` from steps `n₅`, `m₅`, `k₃` onward. -/
noncomputable def mkSortingGridTrace
    (move : ℕ → ℕ → Option Direction) (n₅ m₅ k₃ : ℕ) : TES (CPSEvent ℕ) :=
  TES.periodic
    (fun k =>
      { e | (∃ i d, (i = 1 ∨ i = 2 ∨ i = 3) ∧ move k i = some d ∧
              e = CPSEvent.fieldMove i (robotVel d 1).1 (robotVel d 1).2) ∨
            (n₅ ≤ k ∧ e = CPSEvent.fieldPos 1
              ((gridTraj move k 1).1.toNat : ℝ) ((gridTraj move k 1).2.toNat : ℝ)) ∨
            (m₅ ≤ k ∧ e = CPSEvent.fieldPos 2
              ((gridTraj move k 2).1.toNat : ℝ) ((gridTraj move k 2).2.toNat : ℝ)) ∨
            (k₃ ≤ k ∧ e = CPSEvent.fieldPos 3
              ((gridTraj move k 3).1.toNat : ℝ) ((gridTraj move k 3).2.toNat : ℝ)) })
    unitPeriod

theorem mkSortingGridTrace_time
    (move : ℕ → ℕ → Option Direction) (n₅ m₅ k₃ : ℕ) :
    (mkSortingGridTrace move n₅ m₅ k₃).time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
  periodic_unitTime _

theorem mkSortingGridTrace_mem_behavior
    (move : ℕ → ℕ → Option Direction) (n₅ m₅ k₃ : ℕ) :
    mkSortingGridTrace move n₅ m₅ k₃ ∈ sortingGrid.behavior := by
  refine ⟨TES.mem_over_iff.mpr fun k e he => ?_, periodic_unitTime _, move, ?_, ?_⟩
  · simp only [mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq] at he
    rw [mem_gridInterface_iff]
    rcases he with ⟨i, d, hi, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine Or.inr ⟨i, ?_, (robotVel d 1).1, (robotVel d 1).2, rfl⟩
      rcases hi with rfl | rfl | rfl <;> simp
    · exact Or.inl ⟨1, by simp, _, _, rfl⟩
    · exact Or.inl ⟨2, by simp, _, _, rfl⟩
    · exact Or.inl ⟨3, by simp, _, _, rfl⟩
  · intro k i d hi
    simp only [mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨i', d', _, hm', hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩)
      · injection hEq with hId hVx hVy
        subst hId
        have hd : d' = d := robotVel_injective_one (Prod.ext hVx.symm hVy.symm)
        rwa [← hd]
      · cases hEq
      · cases hEq
      · cases hEq
    · intro hm
      exact Or.inl ⟨i, d, hi, hm, rfl⟩
  · intro k i x y he
    simp only [mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq] at he
    rcases he with ⟨_, _, _, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
    · cases hEq
    · injection hEq with hid hx hy; subst hid
      have hrect := gridTraj_inRect move k 1 (Or.inl rfl)
      have := Nat.cast_injective (R := ℝ) hx
      have := Nat.cast_injective (R := ℝ) hy
      exact ⟨Or.inl rfl, Prod.ext (by omega) (by omega)⟩
    · injection hEq with hid hx hy; subst hid
      have hrect := gridTraj_inRect move k 2 (Or.inr (Or.inl rfl))
      have := Nat.cast_injective (R := ℝ) hx
      have := Nat.cast_injective (R := ℝ) hy
      exact ⟨Or.inr (Or.inl rfl), Prod.ext (by omega) (by omega)⟩
    · injection hEq with hid hx hy; subst hid
      have hrect := gridTraj_inRect move k 3 (Or.inr (Or.inr rfl))
      have := Nat.cast_injective (R := ℝ) hx
      have := Nat.cast_injective (R := ℝ) hy
      exact ⟨Or.inr (Or.inr rfl), Prod.ext (by omega) (by omega)⟩

private theorem fieldRobotMatch_of_time_eq {τ σ : TES (CPSEvent ℕ)}
    (ht : τ.time = σ.time)
    (hread : ∀ k i n m, CPSEvent.robotRead i n m ∈ τ.obs k ↔
      ∃ x y : ℝ, CPSEvent.fieldPos i x y ∈ σ.obs k ∧ n = ⌊x⌋ ∧ m = ⌊y⌋)
    (hmove : ∀ k i d p, 0 ≤ p →
      (CPSEvent.robotMove i d p ∈ τ.obs k ↔
        CPSEvent.fieldMove i (robotVel d p).1 (robotVel d p).2 ∈ σ.obs k)) :
    fieldRobotMatch robotVel τ σ := by
  rw [fieldRobotMatch_iff]
  have hdom : τ.dom = σ.dom := TES.dom_eq_of_time_eq ht
  refine ⟨fun t i n m => ?_, fun t i d p hp => ?_⟩
  · by_cases h : t ∈ τ.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp h
      have htk : τ.time k = σ.time k := congrFun (congrArg DFunLike.coe ht) k
      rw [TES.atTime_time, htk, TES.atTime_time]
      exact hread k i n m
    · have hσ : t ∉ σ.dom := hdom ▸ h
      rw [TES.atTime_of_not_mem_dom h, TES.atTime_of_not_mem_dom hσ]; simp
  · by_cases h : t ∈ τ.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp h
      have htk : τ.time k = σ.time k := congrFun (congrArg DFunLike.coe ht) k
      rw [TES.atTime_time, htk, TES.atTime_time]
      exact hmove k i d p hp
    · have hσ : t ∉ σ.dom := hdom ▸ h
      rw [TES.atTime_of_not_mem_dom h, TES.atTime_of_not_mem_dom hσ]; simp

theorem fieldRobotMatch_mkGrid
    {n₁ n₂ n₃ n₄ n₅ m₁ m₂ m₃ m₄ m₅ k₁ k₂ k₃ : ℕ}
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℤ}
    (hn : n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅)
    (hm : m₁ < m₂ ∧ m₂ < m₃ ∧ m₃ < m₄ ∧ m₄ < m₅)
    (hk : k₁ < k₂ ∧ k₂ < k₃)
    (move : ℕ → ℕ → Option Direction)
    (hmove1 : ∀ k : ℕ, move k 1 =
      if k = n₁ then some .north else if k = n₂ then some .west
      else if k = n₃ then some .west else if k = n₄ then some .south else none)
    (hmove2 : ∀ k : ℕ, move k 2 =
      if k = m₁ then some .north else if k = m₂ then some .west
      else if k = m₃ then some .south else if k = m₄ then some .east else none)
    (hmove3 : ∀ k : ℕ, move k 3 =
      if k = k₁ then some .east else if k = k₂ then some .east else none)
    (hpos1 : ∀ k : ℕ, n₅ ≤ k → gridTraj move k 1 = (x₁, y₁))
    (hpos2 : ∀ k : ℕ, m₅ ≤ k → gridTraj move k 2 = (x₂, y₂))
    (hpos3 : ∀ k : ℕ, k₃ ≤ k → gridTraj move k 3 = (x₃, y₃)) :
    let τ₁ := table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁
    let τ₂ := table4R2Trace m₁ m₂ m₃ m₄ m₅ x₂ y₂
    let τ₃ := table4R3Trace k₁ k₂ k₃ x₃ y₃
    fieldRobotMatch robotVel ((τ₁.union τ₂).union τ₃)
      (mkSortingGridTrace move n₅ m₅ k₃) := by
  intro τ₁ τ₂ τ₃
  have ht1 : τ₁.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have htσ : (mkSortingGridTrace move n₅ m₅ k₃).time =
      (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
  have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
  refine fieldRobotMatch_of_time_eq (((h123.1.trans h12.1).trans ht1).trans htσ.symm) ?_ ?_
  · intro k i n m
    rw [h123.2, h12.2]
    dsimp only [τ₁, τ₂, τ₃]
    simp only [Set.mem_union, table4R1_obs_eq, table4R2_obs_eq, table4R3_obs_eq,
      mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq]
    constructor
    · rintro ((h1 | h2) | h3)
      · rcases h1 with (((h | h) | h) | h) | h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h with hk5
          · cases h
            have hrect := gridTraj_inRect move k 1 (Or.inl rfl)
            have hgp := hpos1 k hk5
            have hgp1 : (gridTraj move k 1).1 = x₁ := congrArg Prod.fst hgp
            have hgp2 : (gridTraj move k 1).2 = y₁ := congrArg Prod.snd hgp
            refine ⟨_, _, Or.inr (Or.inl ⟨hk5, rfl⟩), ?_, ?_⟩ <;>
              · rw [Int.floor_natCast]; omega
          · exact False.elim h
      · rcases h2 with (((h | h) | h) | h) | h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h with hk5
          · cases h
            have hrect := gridTraj_inRect move k 2 (Or.inr (Or.inl rfl))
            have hgp := hpos2 k hk5
            have hgp1 : (gridTraj move k 2).1 = x₂ := congrArg Prod.fst hgp
            have hgp2 : (gridTraj move k 2).2 = y₂ := congrArg Prod.snd hgp
            refine ⟨_, _, Or.inr (Or.inr (Or.inl ⟨hk5, rfl⟩)), ?_, ?_⟩ <;>
              · rw [Int.floor_natCast]; omega
          · exact False.elim h
      · rcases h3 with (h | h) | h
        · split_ifs at h <;> cases h
        · split_ifs at h <;> cases h
        · split_ifs at h with hk3
          · cases h
            have hrect := gridTraj_inRect move k 3 (Or.inr (Or.inr rfl))
            have hgp := hpos3 k hk3
            have hgp1 : (gridTraj move k 3).1 = x₃ := congrArg Prod.fst hgp
            have hgp2 : (gridTraj move k 3).2 = y₃ := congrArg Prod.snd hgp
            refine ⟨_, _, Or.inr (Or.inr (Or.inr ⟨hk3, rfl⟩)), ?_, ?_⟩ <;>
              · rw [Int.floor_natCast]; omega
          · exact False.elim h
    · rintro ⟨rx, ry, ⟨_, _, _, _, hEq⟩ | ⟨hk5, hEq⟩ | ⟨hk5, hEq⟩ | ⟨hk3, hEq⟩, rfl, rfl⟩
      · cases hEq
      · injection hEq with hid hx hy; subst hid hx hy
        have hrect := gridTraj_inRect move k 1 (Or.inl rfl)
        have hgp := hpos1 k hk5
        have hgp1 : (gridTraj move k 1).1 = x₁ := congrArg Prod.fst hgp
        have hgp2 : (gridTraj move k 1).2 = y₁ := congrArg Prod.snd hgp
        have hx' : (⌊((gridTraj move k 1).1.toNat : ℝ)⌋ : ℤ) = x₁ := by
          rw [Int.floor_natCast]; omega
        have hy' : (⌊((gridTraj move k 1).2.toNat : ℝ)⌋ : ℤ) = y₁ := by
          rw [Int.floor_natCast]; omega
        simp [hx', hy', hk5]
      · injection hEq with hid hx hy; subst hid hx hy
        have hrect := gridTraj_inRect move k 2 (Or.inr (Or.inl rfl))
        have hgp := hpos2 k hk5
        have hgp1 : (gridTraj move k 2).1 = x₂ := congrArg Prod.fst hgp
        have hgp2 : (gridTraj move k 2).2 = y₂ := congrArg Prod.snd hgp
        have hx' : (⌊((gridTraj move k 2).1.toNat : ℝ)⌋ : ℤ) = x₂ := by
          rw [Int.floor_natCast]; omega
        have hy' : (⌊((gridTraj move k 2).2.toNat : ℝ)⌋ : ℤ) = y₂ := by
          rw [Int.floor_natCast]; omega
        simp [hx', hy', hk5]
      · injection hEq with hid hx hy; subst hid hx hy
        have hrect := gridTraj_inRect move k 3 (Or.inr (Or.inr rfl))
        have hgp := hpos3 k hk3
        have hgp1 : (gridTraj move k 3).1 = x₃ := congrArg Prod.fst hgp
        have hgp2 : (gridTraj move k 3).2 = y₃ := congrArg Prod.snd hgp
        have hx' : (⌊((gridTraj move k 3).1.toNat : ℝ)⌋ : ℤ) = x₃ := by
          rw [Int.floor_natCast]; omega
        have hy' : (⌊((gridTraj move k 3).2.toNat : ℝ)⌋ : ℤ) = y₃ := by
          rw [Int.floor_natCast]; omega
        simp [hx', hy', hk3]
  · intro k i d p hp
    rw [h123.2, h12.2]
    dsimp only [τ₁, τ₂, τ₃]
    simp only [Set.mem_union, table4R1_obs_eq, table4R2_obs_eq, table4R3_obs_eq,
      mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq]
    constructor
    · rintro ((h1 | h2) | h3)
      · rcases h1 with (((h | h) | h) | h) | h
        · split_ifs at h with hk1
          · cases h; exact Or.inl ⟨1, .north, Or.inl rfl,
              by rw [hmove1, hk1]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hk2
          · cases h; exact Or.inl ⟨1, .west, Or.inl rfl,
              by rw [hmove1, hk2]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hk3
          · cases h; exact Or.inl ⟨1, .west, Or.inl rfl,
              by rw [hmove1, hk3]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hk4
          · cases h; exact Or.inl ⟨1, .south, Or.inl rfl,
              by rw [hmove1, hk4]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h <;> cases h
      · rcases h2 with (((h | h) | h) | h) | h
        · split_ifs at h with hm1
          · cases h; exact Or.inl ⟨2, .north, Or.inr (Or.inl rfl),
              by rw [hmove2, hm1]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hm2
          · cases h; exact Or.inl ⟨2, .west, Or.inr (Or.inl rfl),
              by rw [hmove2, hm2]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hm3
          · cases h; exact Or.inl ⟨2, .south, Or.inr (Or.inl rfl),
              by rw [hmove2, hm3]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hm4
          · cases h; exact Or.inl ⟨2, .east, Or.inr (Or.inl rfl),
              by rw [hmove2, hm4]; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h <;> cases h
      · rcases h3 with (h | h) | h
        · split_ifs at h with hk1'
          · cases h; exact Or.inl ⟨3, .east, Or.inr (Or.inr rfl),
              by rw [hmove3, hk1']; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h with hk2'
          · cases h; exact Or.inl ⟨3, .east, Or.inr (Or.inr rfl),
              by rw [hmove3, hk2']; split_ifs <;> first | rfl | omega, rfl⟩
          · exact False.elim h
        · split_ifs at h <;> cases h
    · rintro (⟨i', d', hi', hm', hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩)
      · injection hEq with hid hvx hvy; subst hid
        have hdp : d' = d ∧ p = 1 := by
          cases d' <;> cases d <;> simp [robotVel] at hvx hvy <;>
            first | exact ⟨rfl, by linarith⟩ | (exfalso; linarith)
        rcases hdp with ⟨rfl, rfl⟩
        rcases hi' with rfl | rfl | rfl
        · rw [hmove1] at hm'; left; left
          split_ifs at hm' with h1 h2 h3 h4 <;> cases hm'
          · simp [evN1, h1]
          · simp [evW1, h2]
          · simp [evW1, h3]
          · simp [evS1, h4]
        · rw [hmove2] at hm'; left; right
          split_ifs at hm' with h1 h2 h3 h4 <;> cases hm'
          · simp [evN2, h1]
          · simp [evW2, h2]
          · simp [evS2, h3]
          · simp [evE2, h4]
        · rw [hmove3] at hm'; right
          split_ifs at hm' with h1 h2 <;> cases hm'
          · simp [evE3, h1]
          · simp [evE3, h2]
      · cases hEq
      · cases hEq
      · cases hEq

private theorem syncRel_robot1_extract {C : Component (CPSEvent ℕ)}
    (hCE : C.interface = robotInterface 1 1)
    {τ₁ τ₂ τ₃ σ τC : TES (CPSEvent ℕ)}
    (hτ₁ : τ₁ ∈ table4R1.behavior) (hτ₂ : τ₂ ∈ table4R2.behavior)
    (hτ₃ : τ₃ ∈ table4R3.behavior) (hσ : σ ∈ sortingGrid.behavior)
    (ht₁ : τ₁.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time)
    (ht₂ : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time)
    (ht₃ : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time)
    (hτCC : τC ∈ C.behavior)
    (hrel : syncRel sortingSystemInterface C.interface (((τ₁.union τ₂).union τ₃).union σ) τC) :
    ∀ t : PosReal, τC.atTime t = τ₁.atTime t := by
  intro t
  have hrelt := (syncRel_iff.mp hrel) t
  have hτCsub : τC.atTime t ∩ sortingSystemInterface = τC.atTime t :=
    Set.inter_eq_left.mpr ((TES.atTime_subset_of_mem_over (C.behavior_subset hτCC) t).trans
      (hCE ▸ Set.Subset.trans Set.subset_union_left
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
  rw [hτCsub, hCE] at hrelt
  rw [← hrelt]
  have h12 := union_obs_of_time_eq (ht₁.trans ht₂.symm)
  have h123 := union_obs_of_time_eq ((h12.1.trans ht₁).trans ht₃.symm)
  have hS := union_obs_of_time_eq ((h123.1.trans h12.1).trans (ht₁.trans hσ.2.1.symm))
  have hS_time : (((τ₁.union τ₂).union τ₃).union σ).time = τ₁.time :=
    hS.1.trans (h123.1.trans h12.1)
  by_cases ht : t ∈ τ₁.dom
  · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
    have htkS : (((τ₁.union τ₂).union τ₃).union σ).time k = τ₁.time k :=
      congrFun (congrArg DFunLike.coe hS_time) k
    conv_lhs => rw [← htkS, TES.atTime_time, hS.2 k, h123.2 k, h12.2 k]
    rw [TES.atTime_time]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨((he1 | he2) | he3) | heσ, heR⟩
      · exact he1
      · have h2 := TES.mem_over_iff.mp (table4R2.behavior_subset hτ₂) k he2
        exact False.elim
          ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 2))) heR h2)
      · have h3 := TES.mem_over_iff.mp (table4R3.behavior_subset hτ₃) k he3
        exact False.elim
          ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 3))) heR h3)
      · exact False.elim (gridEvent_not_mem_robotInterface1
          (TES.mem_over_iff.mp hσ.1 k heσ) heR)
    · intro he1
      exact ⟨Or.inl (Or.inl (Or.inl he1)),
        TES.mem_over_iff.mp (table4R1.behavior_subset hτ₁) k he1⟩
  · have htS : t ∉ (((τ₁.union τ₂).union τ₃).union σ).dom := by
      rwa [TES.dom_eq_of_time_eq hS_time]
    rw [TES.atTime_of_not_mem_dom htS, TES.atTime_of_not_mem_dom ht, Set.empty_inter]

private theorem table4R123_interface :
    (syncProd (syncProd table4R1 table4R2) table4R3).interface =
      robotInterface 1 1 ∪ robotInterface 2 1 ∪ robotInterface 3 1 := by
  rw [syncProd_interface, syncProd_interface]
  rfl

theorem single_robot_blocked_core
    {S C : Component (CPSEvent ℕ)} (hSE : S.interface = sortingSystemInterface)
    (hCE : C.interface = robotInterface 1 1) (hsens : SensorReceptive1 C)
    {n₁ n₂ n₃ n₄ n₅ : ℕ} (hn : n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅)
    {τC : TES (CPSEvent ℕ)} (hτCC : τC ∈ C.behavior)
    (hτC_eq :
      (∀ t : PosReal, τC.atTime t = (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).atTime t) ∨
      (∃ x₁ y₁ : ℤ,
        ∀ t : PosReal, τC.atTime t = (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).atTime t))
    {moveBad : ℕ → ℕ → Option Direction}
    (hmove1 : ∀ k : ℕ, moveBad k 1 =
      if k = n₁ then some .north else if k = n₂ then some .west
      else if k = n₃ then some .west else if k = n₄ then some .south else none)
    (hm23_le : ∀ k : ℕ, k ≤ n₅ → moveBad k 2 = none ∧ moveBad k 3 = none)
    (hm23_ge : ∀ k : ℕ, n₅ + 5 ≤ k → moveBad k 2 = none ∧ moveBad k 3 = none)
    {τ' σ' : TES (CPSEvent ℕ)}
    (hσ' : σ' = mkSortingGridTrace moveBad n₅ (n₅ + 5) (n₅ + 5))
    (hS'_mem : τ'.union σ' ∈ S.behavior)
    (hτ'int : ∀ t : PosReal, τ'.atTime t ∩ robotInterface 1 1 =
      (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).atTime t)
    (hσ'disj : ∀ t : PosReal, Disjoint (σ'.atTime t) (robotInterface 1 1))
    (hτ'noFP : ∀ (t : PosReal) (i : ℕ) (x y : ℝ), CPSEvent.fieldPos i x y ∉ τ'.atTime t)
    (href : (syncProd S C).Refines (sortedComponent {1, 2, 3} sortingSystemInterface)) :
    False := by
  have htraj := delayed23_traj_spec hn moveBad hmove1 hm23_le hm23_ge
  let τC' := replaceRobot1Read 1 1 τC
  have hτC'_mem : τC' ∈ C.behavior :=
    hsens τC hτCC τC' (hCE ▸ replaceRobot1Read_mem_over (by norm_num) (by norm_num)
      (hCE ▸ C.behavior_subset hτCC))
      (fun t _ hne => replaceRobot1Read_nonRead_iff 1 1 τC t hne)
  have hreplace1 : ∀ x₁ y₁ : ℤ,
      replaceRobot1Read 1 1 (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁) =
        table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1 := by
    intro x₁ y₁
    have htime_eq : (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).time =
        (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).time :=
      (periodic_unitTime _).trans (periodic_unitTime _).symm
    apply TES.ext_dom_atTime ((replaceRobot1Read_dom 1 1 _).trans (TES.dom_eq_of_time_eq htime_eq))
    intro s
    by_cases hs : s ∈ (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp hs
      have hL : (replaceRobot1Read 1 1 (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁)).atTime
            ((table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).time k) =
          (fun e => match e with
            | CPSEvent.robotRead 1 _ _ => CPSEvent.robotRead 1 1 1
            | _ => e) '' (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).obs k := by
        rw [replaceRobot1Read_atTime, TES.atTime_time]
      have hR : (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).atTime
            ((table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).time k) =
          (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).obs k := by
        rw [congrFun (congrArg DFunLike.coe htime_eq) k, TES.atTime_time]
      rw [hL, hR]
      ext e
      simp only [Set.mem_image, table4R1_obs_eq, Set.mem_union]
      constructor
      · rintro ⟨e₀, (((h | h) | h) | h) | h, rfl⟩
        · left; left; left; left
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; simp_all [evN1]
        · left; left; left; right
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; simp_all [evW1]
        · left; left; right
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; simp_all [evW1]
        · left; right
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; simp_all [evS1]
        · right
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; simp_all
      · rintro ((((h | h) | h) | h) | h)
        · refine ⟨e, Or.inl (Or.inl (Or.inl (Or.inl h))), ?_⟩
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; rfl
        · refine ⟨e, Or.inl (Or.inl (Or.inl (Or.inr h))), ?_⟩
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; rfl
        · refine ⟨e, Or.inl (Or.inl (Or.inr h)), ?_⟩
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; rfl
        · refine ⟨e, Or.inl (Or.inr h), ?_⟩
          split_ifs at h <;> [rcases h with rfl; exact False.elim h]; rfl
        · split_ifs at h with hk5
          · rcases h with rfl
            exact ⟨CPSEvent.robotRead 1 x₁ y₁, Or.inr (by simp [hk5]), rfl⟩
          · exact False.elim h
    · have hs' : s ∉ (replaceRobot1Read 1 1 (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁)).dom := by
        rwa [replaceRobot1Read_dom]
      have hs'' : s ∉ (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).dom := by
        rwa [← TES.dom_eq_of_time_eq htime_eq]
      rw [TES.atTime_of_not_mem_dom hs', TES.atTime_of_not_mem_dom hs'']
  have hτC'_eq : ∀ t : PosReal, τC'.atTime t = (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).atTime t := by
    intro t
    rcases hτC_eq with h0 | ⟨x₁, y₁, hxy⟩
    · rw [replaceRobot1Read_atTime, h0 t, ← replaceRobot1Read_atTime, hreplace1 1 1]
    · rw [replaceRobot1Read_atTime, hxy t, ← replaceRobot1Read_atTime, hreplace1 x₁ y₁]
  have hrel' : syncRel S.interface C.interface (τ'.union σ') τC' := by
    rw [syncRel_iff, hSE, hCE]
    intro t
    have h1 : (τ'.union σ').atTime t ∩ robotInterface 1 1 =
        (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).atTime t := by
      rw [TES.atTime_union, Set.union_inter_distrib_right, hτ'int t,
        (hσ'disj t).inter_eq, Set.union_empty]
    have h2 : τC'.atTime t ∩ sortingSystemInterface = τC'.atTime t :=
      Set.inter_eq_left.mpr (by
        rw [hτC'_eq t]
        exact (TES.atTime_subset_of_mem_over
          (table4R1Trace_mem_over (x := 1) (y := 1) (by norm_num) (by norm_num)) t).trans
          (Set.Subset.trans Set.subset_union_left
            (Set.Subset.trans Set.subset_union_left Set.subset_union_left)))
    rw [h1, h2, hτC'_eq t]
  have hcomp : (τ'.union σ').union τC' ∈ (syncProd S C).behavior :=
    mem_syncProd_behavior_iff.mpr ⟨τ'.union σ', hS'_mem, τC', hτC'_mem, hrel', rfl⟩
  obtain ⟨_, t, ht⟩ :=
    mem_sortedComponent_behavior_iff.mp ((Component.refines_iff.mp href).2 hcomp)
  have hfp := ht 1 (by simp)
  rw [Nat.cast_one] at hfp
  rw [TES.atTime_union, TES.atTime_union] at hfp
  rcases hfp with (hτ' | hσ'fp) | hτC'fp
  · exact hτ'noFP t 1 1 0 hτ'
  · have hσ'_dom : t ∈ σ'.dom := by
      by_contra hnot
      rw [TES.atTime_of_not_mem_dom hnot] at hσ'fp
      exact hσ'fp
    rw [hσ'] at hσ'_dom
    obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp hσ'_dom
    rw [hσ', TES.atTime_time] at hσ'fp
    simp only [mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq] at hσ'fp
    rcases hσ'fp with ⟨_, _, _, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
    · cases hEq
    · injection hEq with _ hx hy
      have hrect := gridTraj_inRect moveBad k 1 (Or.inl rfl)
      have hx0 : (gridTraj moveBad k 1).1.toNat = 1 :=
        Nat.cast_injective (R := ℝ) (by simpa using hx.symm)
      have hy0 : (gridTraj moveBad k 1).2.toNat = 0 :=
        Nat.cast_injective (R := ℝ) (by simpa using hy.symm)
      exact htraj.1 k (Prod.ext (by omega) (by omega))
    · cases hEq
    · cases hEq
  · rw [hτC'_eq t] at hτC'fp
    exact fieldPos_not_mem_robotInterface1 1 1 0
      (TES.atTime_subset_of_mem_over
        (table4R1Trace_mem_over (x := 1) (y := 1) (by norm_num) (by norm_num)) t hτC'fp)

theorem delayed_single_robot_blocked_aux
    {S C : Component (CPSEvent ℕ)} (hSE : S.interface = sortingSystemInterface)
    (hCE : C.interface = robotInterface 1 1) (hsens : SensorReceptive1 C)
    {n₁ n₂ n₃ n₄ n₅ k₁ k₂ : ℕ}
    (hn : n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅)
    {τC : TES (CPSEvent ℕ)} (hτCC : τC ∈ C.behavior)
    (hτC_eq :
      (∀ t : PosReal, τC.atTime t = (table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).atTime t) ∨
      (∃ x₁ y₁ : ℤ,
        ∀ t : PosReal, τC.atTime t = (table4R1Trace n₁ n₂ n₃ n₄ n₅ x₁ y₁).atTime t))
    (moveBad : ℕ → ℕ → Option Direction)
    (hmove1 : ∀ k : ℕ, moveBad k 1 =
      if k = n₁ then some .north else if k = n₂ then some .west
      else if k = n₃ then some .west else if k = n₄ then some .south else none)
    (hm23_le : ∀ k : ℕ, k ≤ n₅ → moveBad k 2 = none ∧ moveBad k 3 = none)
    (hm23_ge : ∀ k : ℕ, n₅ + 5 ≤ k → moveBad k 2 = none ∧ moveBad k 3 = none)
    {x₂' y₂' x₃' y₃' : ℤ}
    (hr2 : 1 ≤ x₂' ∧ x₂' ≤ 3 ∧ 0 ≤ y₂' ∧ y₂' ≤ 1)
    (hr3 : 1 ≤ x₃' ∧ x₃' ≤ 3 ∧ 0 ≤ y₃' ∧ y₃' ≤ 1)
    (hS'_mem :
      (((table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).union
        (table4R2Trace (n₅ + 1) (n₅ + 2) (n₅ + 3) (n₅ + 4) (n₅ + 5) x₂' y₂')).union
        (table4R3Trace k₁ k₂ (n₅ + 5) x₃' y₃')).union
        (mkSortingGridTrace moveBad n₅ (n₅ + 5) (n₅ + 5)) ∈ S.behavior)
    (href : (syncProd S C).Refines (sortedComponent {1, 2, 3} sortingSystemInterface)) :
    False := by
  let τ₁' := table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1
  let τ₂' := table4R2Trace (n₅ + 1) (n₅ + 2) (n₅ + 3) (n₅ + 4) (n₅ + 5) x₂' y₂'
  let τ₃' := table4R3Trace k₁ k₂ (n₅ + 5) x₃' y₃'
  let τ' := (τ₁'.union τ₂').union τ₃'
  have ht1' : τ₁'.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht2' : τ₂'.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht3' : τ₃'.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have h12' := union_obs_of_time_eq (ht1'.trans ht2'.symm)
  have h123' := union_obs_of_time_eq ((h12'.1.trans ht1').trans ht3'.symm)
  have hτ'time : τ'.time = τ₁'.time := h123'.1.trans h12'.1
  refine single_robot_blocked_core hSE hCE hsens hn hτCC hτC_eq hmove1 hm23_le hm23_ge
    rfl hS'_mem (fun t => ?_) (fun t => ?_) (fun t i x y => ?_) href
  · by_cases ht : t ∈ τ₁'.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      have htk : τ'.time k = τ₁'.time k := congrFun (congrArg DFunLike.coe hτ'time) k
      conv_lhs => rw [← htk, TES.atTime_time, h123'.2, h12'.2]
      rw [TES.atTime_time]
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨(he1 | he2) | he3, heR⟩
        · exact he1
        · exact False.elim ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 2)))
            heR (TES.mem_over_iff.mp (table4R2Trace_mem_over
              (x := x₂') (y := y₂') ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k he2))
        · exact False.elim ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 3)))
            heR (TES.mem_over_iff.mp (table4R3Trace_mem_over
              (x := x₃') (y := y₃') ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k he3))
      · intro he1
        exact ⟨Or.inl (Or.inl he1), TES.mem_over_iff.mp
          (table4R1Trace_mem_over (x := 1) (y := 1) (by norm_num) (by norm_num)) k he1⟩
    · have ht' : t ∉ τ'.dom := by rwa [TES.dom_eq_of_time_eq hτ'time]
      rw [TES.atTime_of_not_mem_dom ht', TES.atTime_of_not_mem_dom ht, Set.empty_inter]
  · rw [Set.disjoint_left]
    intro e heσ heR
    exact gridEvent_not_mem_robotInterface1
      (TES.atTime_subset_of_mem_over
        (mkSortingGridTrace_mem_behavior moveBad n₅ (n₅ + 5) (n₅ + 5)).1 t heσ)
      heR
  · by_cases ht : t ∈ τ'.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      rw [TES.atTime_time, h123'.2, h12'.2]
      rintro ((h1 | h2) | h3)
      · exact fieldPos_not_mem_robotInterface1 i x y
          (TES.mem_over_iff.mp
            (table4R1Trace_mem_over (x := 1) (y := 1) (by norm_num) (by norm_num)) k h1)
      · have := TES.mem_over_iff.mp (table4R2Trace_mem_over
          (x := x₂') (y := y₂') ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k h2
        rw [mem_robotInterface_iff] at this
        rcases this with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> cases h
      · have := TES.mem_over_iff.mp (table4R3Trace_mem_over
          (x := x₃') (y := y₃') ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k h3
        rw [mem_robotInterface_iff] at this
        rcases this with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> cases h
    · rw [TES.atTime_of_not_mem_dom ht]; simp

private def blockedMoveBad (n₁ n₂ n₃ n₄ n₅ : ℕ) (k i : ℕ) : Option Direction :=
  if i = 1 then
    if k = n₁ then some .north else if k = n₂ then some .west
    else if k = n₃ then some .west else if k = n₄ then some .south else none
  else if i = 2 then
    if k = n₅ + 1 then some .north else if k = n₅ + 2 then some .west
    else if k = n₅ + 3 then some .south else if k = n₅ + 4 then some .east else none
  else if i = 3 then
    if k = n₅ + 1 then some .east else if k = n₅ + 2 then some .east else none
  else none

/-- Section 4.3 (`main.tex:672-677`): on the full 3-robot grid dynamics `sortingSystem`, no
sensor-receptive coordinator `C` restricted to `robotInterface 1 1` (with nonempty product)
can force `sortingSystem ⋈ C` to conform to `sortedComponent {1, 2, 3} sortingSystemInterface`. -/
theorem no_single_robot_sorting_coordinator (C : Component (CPSEvent ℕ))
    (hCE : C.interface = robotInterface 1 1)
    (hsens : SensorReceptive1 C)
    (hnonempty : (syncProd sortingSystem C).behavior.Nonempty) :
    ¬ (syncProd sortingSystem C).Refines
      (sortedComponent {1, 2, 3} sortingSystemInterface) := by
  intro href
  obtain ⟨η, hη⟩ := hnonempty
  obtain ⟨ηS, hηS, τC, hτCC, hrel, rfl⟩ := mem_syncProd_behavior_iff.mp hη
  obtain ⟨τ, hτ, σ, hσ, _, rfl⟩ := mem_fieldRobotProd_behavior_iff.mp hηS
  have hdisj12_3 : Disjoint (syncProd table4R1 table4R2).interface table4R3.interface := by
    rw [syncProd_interface]
    exact Disjoint.union_left (robotInterface_disjoint (by decide))
      (robotInterface_disjoint (by decide))
  rw [syncProd_behavior_of_disjoint hdisj12_3] at hτ
  obtain ⟨τ12, hτ12, τ3, hτ3, rfl⟩ := hτ
  rw [syncProd_behavior_of_disjoint (robotInterface_disjoint (by decide))] at hτ12
  obtain ⟨τ1, hτ1, τ2, hτ2, rfl⟩ := hτ12
  rcases hτ1 with ⟨n₁, n₂, n₃, n₄, n₅, x₁, y₁, hn12, hn23, hn34, hn45,
    hx11, hx12, hy11, hy12, rfl⟩
  rcases hτ2 with ⟨m₁, m₂, m₃, m₄, m₅, x₂, y₂, hm12, hm23, hm34, hm45,
    hx21, hx22, hy21, hy22, hτ2eq⟩
  rcases hτ3 with ⟨k₁, k₂, k₃, x₃, y₃, hk12, hk23, hx31, hx32, hy31, hy32, hτ3eq⟩
  have hτC_eq := syncRel_robot1_extract hCE
    ⟨n₁, n₂, n₃, n₄, n₅, x₁, y₁, hn12, hn23, hn34, hn45, hx11, hx12, hy11, hy12, rfl⟩
    ⟨m₁, m₂, m₃, m₄, m₅, x₂, y₂, hm12, hm23, hm34, hm45, hx21, hx22, hy21, hy22, hτ2eq⟩
    ⟨k₁, k₂, k₃, x₃, y₃, hk12, hk23, hx31, hx32, hy31, hy32, hτ3eq⟩
    hσ (periodic_unitTime _) (by rw [hτ2eq]; exact periodic_unitTime _)
    (by rw [hτ3eq]; exact periodic_unitTime _) hτCC (by rwa [← sortingSystem_interface])
  have hn : n₁ < n₂ ∧ n₂ < n₃ ∧ n₃ < n₄ ∧ n₄ < n₅ := ⟨hn12, hn23, hn34, hn45⟩
  have hm1 : ∀ k : ℕ, blockedMoveBad n₁ n₂ n₃ n₄ n₅ k 1 =
      if k = n₁ then some .north else if k = n₂ then some .west
      else if k = n₃ then some .west else if k = n₄ then some .south else none :=
    fun k => rfl
  have hm23_le : ∀ k : ℕ, k ≤ n₅ →
      blockedMoveBad n₁ n₂ n₃ n₄ n₅ k 2 = none ∧
      blockedMoveBad n₁ n₂ n₃ n₄ n₅ k 3 = none := fun k hk => by
    dsimp only [blockedMoveBad]; constructor <;> split_ifs <;> first | rfl | omega
  have hm23_ge : ∀ k : ℕ, n₅ + 5 ≤ k →
      blockedMoveBad n₁ n₂ n₃ n₄ n₅ k 2 = none ∧
      blockedMoveBad n₁ n₂ n₃ n₄ n₅ k 3 = none := fun k hk => by
    dsimp only [blockedMoveBad]; constructor <;> split_ifs <;> first | rfl | omega
  have htraj := delayed23_traj_spec hn (blockedMoveBad n₁ n₂ n₃ n₄ n₅) hm1 hm23_le hm23_ge
  obtain ⟨x₂', y₂', hx₂', hy₂', hr2⟩ : ∃ x y : ℤ,
      (gridTraj (blockedMoveBad n₁ n₂ n₃ n₄ n₅) (n₅ + 5) 2).1 = x ∧
      (gridTraj (blockedMoveBad n₁ n₂ n₃ n₄ n₅) (n₅ + 5) 2).2 = y ∧
      1 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 1 :=
    ⟨_, _, rfl, rfl,
      gridTraj_inRect (blockedMoveBad n₁ n₂ n₃ n₄ n₅) (n₅ + 5) 2 (Or.inr (Or.inl rfl))⟩
  obtain ⟨x₃', y₃', hx₃', hy₃', hr3⟩ : ∃ x y : ℤ,
      (gridTraj (blockedMoveBad n₁ n₂ n₃ n₄ n₅) (n₅ + 5) 3).1 = x ∧
      (gridTraj (blockedMoveBad n₁ n₂ n₃ n₄ n₅) (n₅ + 5) 3).2 = y ∧
      1 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 1 :=
    ⟨_, _, rfl, rfl,
      gridTraj_inRect (blockedMoveBad n₁ n₂ n₃ n₄ n₅) (n₅ + 5) 3 (Or.inr (Or.inr rfl))⟩
  have hτ'_spec := table4_union3_spec
    (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) (n₅ := n₅)
    (m₁ := n₅ + 1) (m₂ := n₅ + 2) (m₃ := n₅ + 3) (m₄ := n₅ + 4) (m₅ := n₅ + 5)
    (k₁ := n₅ + 1) (k₂ := n₅ + 2) (k₃ := n₅ + 5)
    (x₁ := 1) (y₁ := 1) (x₂ := x₂') (y₂ := y₂') (x₃ := x₃') (y₃ := y₃')
    (by norm_num) (by norm_num)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    hn ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega⟩
  dsimp only at hτ'_spec
  have hmatch' := fieldRobotMatch_mkGrid
    (n₁ := n₁) (n₂ := n₂) (n₃ := n₃) (n₄ := n₄) (n₅ := n₅)
    (m₁ := n₅ + 1) (m₂ := n₅ + 2) (m₃ := n₅ + 3) (m₄ := n₅ + 4) (m₅ := n₅ + 5)
    (k₁ := n₅ + 1) (k₂ := n₅ + 2) (k₃ := n₅ + 5)
    (x₁ := 1) (y₁ := 1) (x₂ := x₂') (y₂ := y₂') (x₃ := x₃') (y₃ := y₃')
    hn ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega⟩
    (blockedMoveBad n₁ n₂ n₃ n₄ n₅)
    hm1 (fun k => by simp [blockedMoveBad]) (fun k => by simp [blockedMoveBad])
    (fun k hk => htraj.2.1 k hk)
    (fun k hk => by rw [htraj.2.2.1 k hk]; exact Prod.ext hx₂' hy₂')
    (fun k hk => by rw [htraj.2.2.2 k hk]; exact Prod.ext hx₃' hy₃')
  dsimp only at hmatch'
  have hS'_mem :
      (((table4R1Trace n₁ n₂ n₃ n₄ n₅ 1 1).union
        (table4R2Trace (n₅ + 1) (n₅ + 2) (n₅ + 3) (n₅ + 4) (n₅ + 5) x₂' y₂')).union
        (table4R3Trace (n₅ + 1) (n₅ + 2) (n₅ + 5) x₃' y₃')).union
        (mkSortingGridTrace (blockedMoveBad n₁ n₂ n₃ n₄ n₅) n₅ (n₅ + 5) (n₅ + 5)) ∈
        sortingSystem.behavior :=
    mem_fieldRobotProd_behavior_iff.mpr
      ⟨_, hτ'_spec.1, _,
        mkSortingGridTrace_mem_behavior (blockedMoveBad n₁ n₂ n₃ n₄ n₅) n₅ (n₅ + 5) (n₅ + 5),
        fieldRobotRel_of_robot_field
          (by rw [table4R123_interface]; exact hasRobotEvent_R123)
          (not_hasRobotEvent_grid {1, 2, 3}) hmatch',
        rfl⟩
  exact delayed_single_robot_blocked_aux sortingSystem_interface hCE hsens hn hτCC
    (Or.inr ⟨x₁, y₁, hτC_eq⟩) (blockedMoveBad n₁ n₂ n₃ n₄ n₅) hm1 hm23_le hm23_ge
    hr2 hr3 hS'_mem href

/-- Counterexample showing `minimalistCoordinator` (`C₁₂`) does NOT force conformance to
`sortedComponent` on unconstrained `sortingSystem` (`main.tex:679-681`): `R(2)` can take
`N(2)` at step `0` (preceding `N(1)` at step `1`) and delay `W(2)` until step `6`, blocking
`R(1)` at `(3, 1)` so `R(1)` finishes at `(3, 0) ≠ (1, 0)`. -/
theorem minimalistCoordinator_not_conforms_unconstrained :
    ¬ (syncProd sortingSystem minimalistCoordinator).Refines
      (sortedComponent {1, 2, 3} sortingSystemInterface) := by
  intro href
  obtain ⟨x₂, y₂, hx₂, hy₂, hr2⟩ : ∃ x y : ℤ,
      (gridTraj unconstrainedFailMove 9 2).1 = x ∧
      (gridTraj unconstrainedFailMove 9 2).2 = y ∧
      1 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 1 :=
    ⟨_, _, rfl, rfl, gridTraj_inRect unconstrainedFailMove 9 2 (Or.inr (Or.inl rfl))⟩
  obtain ⟨x₃, y₃, hx₃, hy₃, hr3⟩ : ∃ x y : ℤ,
      (gridTraj unconstrainedFailMove 8 3).1 = x ∧
      (gridTraj unconstrainedFailMove 8 3).2 = y ∧
      1 ≤ x ∧ x ≤ 3 ∧ 0 ≤ y ∧ y ≤ 1 :=
    ⟨_, _, rfl, rfl, gridTraj_inRect unconstrainedFailMove 8 3 (Or.inr (Or.inr rfl))⟩
  let τ₁ := table4R1Trace 1 2 3 4 5 3 0
  let τ₂ := table4R2Trace 0 6 7 8 9 x₂ y₂
  let τ₃ := table4R3Trace 6 7 8 x₃ y₃
  let τ := (τ₁.union τ₂).union τ₃
  let σ := mkSortingGridTrace unconstrainedFailMove 5 9 8
  have hτ_spec := table4_union3_spec
    (n₁ := 1) (n₂ := 2) (n₃ := 3) (n₄ := 4) (n₅ := 5)
    (m₁ := 0) (m₂ := 6) (m₃ := 7) (m₄ := 8) (m₅ := 9)
    (k₁ := 6) (k₂ := 7) (k₃ := 8)
    (x₁ := 3) (y₁ := 0) (x₂ := x₂) (y₂ := y₂) (x₃ := x₃) (y₃ := y₃)
    (by norm_num) (by norm_num)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega⟩
  have htraj := unconstrainedFail_traj_spec
  have hmatch := fieldRobotMatch_mkGrid
    (n₁ := 1) (n₂ := 2) (n₃ := 3) (n₄ := 4) (n₅ := 5)
    (m₁ := 0) (m₂ := 6) (m₃ := 7) (m₄ := 8) (m₅ := 9)
    (k₁ := 6) (k₂ := 7) (k₃ := 8)
    (x₁ := 3) (y₁ := 0) (x₂ := x₂) (y₂ := y₂) (x₃ := x₃) (y₃ := y₃)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega⟩ unconstrainedFailMove
    unconstrainedFailMove_eq_1
    unconstrainedFailMove_eq_2
    unconstrainedFailMove_eq_3
    htraj.2.1
    (fun k hk => by rw [htraj.2.2.1 k hk]; exact Prod.ext hx₂ hy₂)
    (fun k hk => by rw [htraj.2.2.2 k hk]; exact Prod.ext hx₃ hy₃)
  have hS_mem : τ.union σ ∈ sortingSystem.behavior :=
    mem_fieldRobotProd_behavior_iff.mpr
      ⟨τ, hτ_spec.1, σ, mkSortingGridTrace_mem_behavior unconstrainedFailMove 5 9 8,
        fieldRobotRel_of_robot_field
          (by rw [table4R123_interface]; exact hasRobotEvent_R123)
          (not_hasRobotEvent_grid {1, 2, 3}) hmatch,
        rfl⟩
  let τC : TES (CPSEvent ℕ) :=
    TES.periodic (fun k => τ₁.obs k ∪ (if k = 0 then {evN2} else ∅)) unitPeriod
  have hτC_over : τC ∈ TES.over (robotInterface 1 1 ∪ {evN2}) := by
    rw [TES.mem_over_iff]
    intro k e he
    simp only [τC, TES.periodic_obs, Set.mem_union] at he
    rcases he with h1 | h2
    · exact Or.inl (TES.mem_over_iff.mp
        (table4R1Trace_mem_over (x := 3) (y := 0) (by norm_num) (by norm_num)) k h1)
    · split_ifs at h2 with hk0
      · cases h2; exact Or.inr rfl
      · exact False.elim h2
  have hτC_mem : τC ∈ minimalistCoordinator.behavior := by
    refine ⟨hτC_over, fun t₁ ht₁ => ?_⟩
    have ht₁_dom : t₁ ∈ τC.dom := by
      by_contra hn; rw [TES.atTime_of_not_mem_dom hn] at ht₁; exact ht₁
    obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht₁_dom
    rw [TES.atTime_time] at ht₁
    dsimp only [τC] at ht₁
    rw [TES.periodic_obs] at ht₁
    simp only [Set.mem_union] at ht₁
    dsimp only [τ₁] at ht₁
    rw [table4R1_obs_eq] at ht₁
    simp only [Set.mem_union] at ht₁
    have hk1 : k = 1 := by
      rcases ht₁ with ((((h | h) | h) | h) | h) | h
      · split_ifs at h with hk
        · exact hk
        · exact False.elim h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
      · split_ifs at h <;> cases h
    subst hk1
    refine ⟨TES.natMulPos 0 unitPeriod, ?_, ?_⟩
    · rw [TES.periodic_time, TES.natMulPos_val, TES.natMulPos_val]
      norm_num [unitPeriod]
    · have ht0 : TES.natMulPos 0 unitPeriod = τC.time 0 := (TES.periodic_time _ unitPeriod 0).symm
      rw [ht0, TES.atTime_time]
      simp [τC]
  have ht1 : τ₁.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht2 : τ₂.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have ht3 : τ₃.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have htσ : σ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have htC : τC.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time := periodic_unitTime _
  have h12 := union_obs_of_time_eq (ht1.trans ht2.symm)
  have h123 := union_obs_of_time_eq ((h12.1.trans ht1).trans ht3.symm)
  have hτ_time : τ.time = (TES.constNat (∅ : Set (CPSEvent ℕ))).time :=
    (h123.1.trans h12.1).trans ht1
  have hS_obs := union_obs_of_time_eq (hτ_time.trans htσ.symm)
  have hSC_time : (τ.union σ).time = τC.time := (hS_obs.1.trans hτ_time).trans htC.symm
  have hrel : syncRel sortingSystem.interface minimalistCoordinator.interface (τ.union σ) τC := by
    rw [syncRel_iff, sortingSystem_interface]
    intro t
    by_cases ht : t ∈ τC.dom
    · obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht
      have htk : (τ.union σ).time k = τC.time k := congrFun (congrArg DFunLike.coe hSC_time) k
      conv_lhs => rw [← htk, TES.atTime_time, hS_obs.2 k, h123.2 k, h12.2 k]
      rw [TES.atTime_time]
      have hτCobs : τC.obs k = τ₁.obs k ∪ (if k = 0 then {evN2} else ∅) :=
        TES.periodic_obs _ unitPeriod k
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union]
      constructor
      · rintro ⟨((he1 | he2) | he3) | heσ, heC⟩
        · refine ⟨hτCobs ▸ Or.inl he1, ?_⟩
          exact Or.inl (Or.inl (Or.inl (TES.mem_over_iff.mp
            (table4R1Trace_mem_over (x := 3) (y := 0) (by norm_num) (by norm_num)) k he1)))
        · rcases heC with heR1 | heN2
          · exact False.elim
              ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 2))) heR1
                (TES.mem_over_iff.mp (table4R2Trace_mem_over
                  (x := x₂) (y := y₂) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k he2))
          · cases heN2
            dsimp only [τ₂] at he2
            rw [table4R2_obs_eq] at he2
            simp only [Set.mem_union] at he2
            rcases he2 with (((h | h) | h) | h) | h
            · split_ifs at h with hk0
              · cases h
                exact ⟨hτCobs ▸ Or.inr (by simp [hk0]), Or.inl (Or.inl (Or.inr evN2_mem_R2))⟩
              · exact False.elim h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
            · split_ifs at h <;> cases h
        · rcases heC with heR1 | heN2
          · exact False.elim
              ((Set.disjoint_left.mp (robotInterface_disjoint (by decide : 1 ≠ 3))) heR1
                (TES.mem_over_iff.mp (table4R3Trace_mem_over
                  (x := x₃) (y := y₃) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k he3))
          · cases heN2
            have := TES.mem_over_iff.mp (table4R3Trace_mem_over
              (x := x₃) (y := y₃) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k he3
            rw [mem_robotInterface_iff] at this
            rcases this with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> cases h
        · have hG := TES.mem_over_iff.mp
            (mkSortingGridTrace_mem_behavior unconstrainedFailMove 5 9 8).1 k heσ
          rcases heC with heR1 | heN2
          · exact False.elim (gridEvent_not_mem_robotInterface1 hG heR1)
          · cases heN2
            rw [mem_gridInterface_iff] at hG
            rcases hG with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, hEq⟩ <;> cases hEq
      · rintro ⟨heC, _⟩
        rw [hτCobs] at heC
        rcases heC with h1 | h2
        · refine ⟨Or.inl (Or.inl (Or.inl h1)), Or.inl (TES.mem_over_iff.mp
            (table4R1Trace_mem_over (x := 3) (y := 0) (by norm_num) (by norm_num)) k h1)⟩
        · split_ifs at h2 with hk0
          · cases h2
            refine ⟨Or.inl (Or.inl (Or.inr ?_)), Or.inr rfl⟩
            dsimp only [τ₂]
            rw [table4R2_obs_eq]
            simp [hk0]
          · exact False.elim h2
    · have htS : t ∉ (τ.union σ).dom := by rwa [TES.dom_eq_of_time_eq hSC_time]
      rw [TES.atTime_of_not_mem_dom htS, TES.atTime_of_not_mem_dom ht]; simp
  have hcomp : (τ.union σ).union τC ∈ (syncProd sortingSystem minimalistCoordinator).behavior :=
    mem_syncProd_behavior_iff.mpr ⟨τ.union σ, hS_mem, τC, hτC_mem, hrel, rfl⟩
  obtain ⟨_, t, ht⟩ :=
    mem_sortedComponent_behavior_iff.mp ((Component.refines_iff.mp href).2 hcomp)
  have hfp := ht 1 (by simp)
  rw [Nat.cast_one] at hfp
  rw [TES.atTime_union, TES.atTime_union] at hfp
  rcases hfp with (hτfp | hσfp) | hτCfp
  · have ht_dom : t ∈ τ.dom := by
      by_contra hn; rw [TES.atTime_of_not_mem_dom hn] at hτfp; exact hτfp
    obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht_dom
    rw [TES.atTime_time, h123.2, h12.2] at hτfp
    rcases hτfp with (h1 | h2) | h3
    · exact fieldPos_not_mem_robotInterface1 1 1 0
        (TES.mem_over_iff.mp
          (table4R1Trace_mem_over (x := 3) (y := 0) (by norm_num) (by norm_num)) k h1)
    · have := TES.mem_over_iff.mp (table4R2Trace_mem_over
        (x := x₂) (y := y₂) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k h2
      rw [mem_robotInterface_iff] at this
      rcases this with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> cases h
    · have := TES.mem_over_iff.mp (table4R3Trace_mem_over
        (x := x₃) (y := y₃) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) k h3
      rw [mem_robotInterface_iff] at this
      rcases this with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩ <;> cases h
  · have ht_dom : t ∈ σ.dom := by
      by_contra hn; rw [TES.atTime_of_not_mem_dom hn] at hσfp; exact hσfp
    obtain ⟨k, rfl⟩ := TES.mem_dom_iff.mp ht_dom
    rw [TES.atTime_time] at hσfp
    simp only [σ, mkSortingGridTrace, TES.periodic_obs, Set.mem_ofPred_eq] at hσfp
    rcases hσfp with ⟨_, _, _, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨_, hEq⟩
    · cases hEq
    · injection hEq with _ hx hy
      have hr1 := gridTraj_inRect unconstrainedFailMove k 1 (Or.inl rfl)
      have hx0 : (gridTraj unconstrainedFailMove k 1).1.toNat = 1 :=
        Nat.cast_injective (R := ℝ) (by simpa using hx.symm)
      have hy0 : (gridTraj unconstrainedFailMove k 1).2.toNat = 0 :=
        Nat.cast_injective (R := ℝ) (by simpa using hy.symm)
      exact htraj.1 k (Prod.ext (by omega) (by omega))
    · cases hEq
    · cases hEq
  · rcases TES.atTime_subset_of_mem_over hτC_over t hτCfp with h1 | h2
    · exact fieldPos_not_mem_robotInterface1 1 1 0 h1
    · cases h2

end ThreeRobotSorting

end Papers.arxiv_2207_01048
