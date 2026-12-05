module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nodari Vakhania, "On Preemptive Scheduling
   of Unrelated Machines Using Linear Programming", arXiv:2205.02351,
   https://arxiv.org/abs/2205.02351. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2205_02351.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Unrelated-Machine Preemptive Scheduling

This module defines the scheduling problem `R | r_j; pmtn | C_max` and its no-split and
bounded-preemption variants, together with distributions and the linear and mixed-integer
linear programming relaxations `LP1`, `LP2`, `LP3`, and `MILP` from Sections 1, 2, 4.2, and 6
of Nodari Vakhania, *On Preemptive Scheduling of Unrelated Machines Using Linear Programming*
(`arXiv:2205.02351`).

## Main definitions

* `Papers.«arxiv-2205.02351».UnrelatedInstance`: an instance of `R | r_j; pmtn | C_max` with
  nonnegative release times `r_j` and positive processing times `p_ij ∈ (0, ∞]`.
* `Papers.«arxiv-2205.02351».Block`, `Papers.«arxiv-2205.02351».Schedule`: a preemptive schedule
  represented as a finite list of strictly positive-duration execution intervals `[start, stop)`.
* `Papers.«arxiv-2205.02351».Schedule.IsFeasible`, `IsNoSplit`, `partsOn`, `preemptions`,
  `IsOptimal`: feasibility, no-splitting on any machine (representation-invariant via
  `Set.OrdConnected`), coalesced segment/preemption counts, and makespan optimality.
* `Papers.«arxiv-2205.02351».Distribution`, `LP1Feasible`, `LP2Feasible`, `LP3Feasible`,
  `MILPFeasible` and their optimality predicates.

## Main results

* `Schedule.isNoSplit_iff_partsOn_le_one`: equivalence between geometric `OrdConnected`
  no-splitting and having at most one coalesced interval segment per `(machine, job)` pair.
* `Schedule.milpFeasible_toDistribution`, `Schedule.lp3Feasible_toDistribution`,
  `Schedule.lp2Feasible_toDistribution`, `Schedule.lp1Feasible_toDistribution`: every feasible
  schedule induces a feasible solution to `MILP`, `LP3`, `LP2`, and `LP1` with the same makespan.
* `Schedule.optimal_of_makespan_eq_lp2Bound`: equation (3) optimality criterion for
  `R | pmtn | C_max`.
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Unrelated-machine scheduling instances -/

/-- An instance of the preemptive unrelated-machine scheduling problem `R | r_j; pmtn | C_max`.
Processing times take values in `WithTop ℝ`, where `⊤` represents an incompatible `(machine, job)`
pair (`p_ij = ∞`). -/
@[ext]
structure UnrelatedInstance (M J : Type*) where
  /-- Release time `r_j ≥ 0` of each job `j`. -/
  release : J → ℝ
  /-- All release times are nonnegative. -/
  release_nonneg : ∀ j, 0 ≤ release j
  /-- Processing time `p_ij ∈ (0, ∞]` of job `j` on machine `i`. -/
  proc : M → J → WithTop ℝ
  /-- All processing times are strictly positive (possibly `⊤`). -/
  proc_pos : ∀ i j, (0 : WithTop ℝ) < proc i j

namespace UnrelatedInstance

variable {M J : Type*}

/-- Simultaneous-release predicate (`r_j = 0` for all `j`), corresponding to `R | pmtn | C_max`. -/
def SimultaneousRelease (inst : UnrelatedInstance M J) : Prop :=
  ∀ j, inst.release j = 0

theorem simultaneousRelease_iff (inst : UnrelatedInstance M J) :
    inst.SimultaneousRelease ↔ ∀ j, inst.release j = 0 := by rfl

/-- Processing rate `1 / p_ij` of job `j` on machine `i`, defined as `0` when `p_ij = ∞`. -/
noncomputable def rate (inst : UnrelatedInstance M J) (i : M) (j : J) : ℝ :=
  match inst.proc i j with
  | ⊤ => 0
  | (p : ℝ) => p⁻¹

/-- Real processing time `p_ij` when finite, and `0` when `p_ij = ∞`. -/
noncomputable def procReal (inst : UnrelatedInstance M J) (i : M) (j : J) : ℝ :=
  match inst.proc i j with
  | ⊤ => 0
  | (p : ℝ) => p

theorem procReal_pos_of_ne_top (inst : UnrelatedInstance M J) {i : M} {j : J}
    (h : inst.proc i j ≠ ⊤) : 0 < inst.procReal i j := by
  unfold procReal
  have hpos := inst.proc_pos i j
  cases hp : inst.proc i j with
  | top => exact absurd hp h
  | coe p =>
    rw [hp] at hpos
    exact WithTop.coe_lt_coe.mp hpos

theorem rate_pos_of_ne_top (inst : UnrelatedInstance M J) {i : M} {j : J}
    (h : inst.proc i j ≠ ⊤) : 0 < inst.rate i j := by
  unfold rate
  have hpos := inst.procReal_pos_of_ne_top h
  unfold procReal at hpos
  cases hp : inst.proc i j with
  | top => exact absurd hp h
  | coe p =>
    rw [hp] at hpos
    exact inv_pos.mpr hpos

theorem rate_nonneg (inst : UnrelatedInstance M J) (i : M) (j : J) : 0 ≤ inst.rate i j := by
  by_cases h : inst.proc i j = ⊤
  · simp [rate, h]
  · exact (inst.rate_pos_of_ne_top h).le

theorem procReal_nonneg (inst : UnrelatedInstance M J) (i : M) (j : J) :
    0 ≤ inst.procReal i j := by
  by_cases h : inst.proc i j = ⊤
  · simp [procReal, h]
  · exact (inst.procReal_pos_of_ne_top h).le

theorem rate_mul_procReal (inst : UnrelatedInstance M J) {i : M} {j : J}
    (h : inst.proc i j ≠ ⊤) : inst.rate i j * inst.procReal i j = 1 := by
  have hpos := inst.procReal_pos_of_ne_top h
  unfold rate procReal at hpos ⊢
  cases hp : inst.proc i j with
  | top => exact absurd hp h
  | coe p =>
    rw [hp] at hpos
    exact inv_mul_cancel₀ (ne_of_gt hpos)

theorem procReal_mul_rate (inst : UnrelatedInstance M J) {i : M} {j : J}
    (h : inst.proc i j ≠ ⊤) : inst.procReal i j * inst.rate i j = 1 := by
  rw [mul_comm]
  exact inst.rate_mul_procReal h

@[simp]
theorem procReal_eq_zero_of_top (inst : UnrelatedInstance M J) {i : M} {j : J}
    (h : inst.proc i j = ⊤) : inst.procReal i j = 0 := by
  simp [procReal, h]

@[simp]
theorem rate_eq_zero_of_top (inst : UnrelatedInstance M J) {i : M} {j : J}
    (h : inst.proc i j = ⊤) : inst.rate i j = 0 := by
  simp [rate, h]

@[simp]
theorem procReal_coe (inst : UnrelatedInstance M J) {i : M} {j : J} {p : ℝ}
    (h : inst.proc i j = (p : WithTop ℝ)) : inst.procReal i j = p := by
  simp [procReal, h]

@[simp]
theorem rate_coe (inst : UnrelatedInstance M J) {i : M} {j : J} {p : ℝ}
    (h : inst.proc i j = (p : WithTop ℝ)) : inst.rate i j = p⁻¹ := by
  simp [rate, h]

end UnrelatedInstance

/-! ### Distributions and linear / mixed-integer programs (`LP1`, `LP2`, `LP3`, `MILP`) -/

/-- A job-part distribution `{x_ij}` for an unrelated-machine instance: nonnegative fractions
summing to `1` for every job, with `x_ij = 0` whenever `p_ij = ∞`. -/
@[ext]
structure Distribution {M J : Type*} [Fintype M] (inst : UnrelatedInstance M J) where
  /-- Fraction `x_ij = t_ij / p_ij` of job `j` assigned to machine `i`. -/
  x : M → J → ℝ
  /-- Nonnegativity `x_ij ≥ 0`. -/
  nonneg : ∀ i j, 0 ≤ x i j
  /-- Complete assignment `∑ i, x_ij = 1` for every job `j`. -/
  sum_eq_one : ∀ j, ∑ i : M, x i j = 1
  /-- Incompatible machines receive zero fraction. -/
  zero_of_top : ∀ i j, inst.proc i j = ⊤ → x i j = 0

namespace Distribution

variable {M J : Type*} [Fintype M] {inst : UnrelatedInstance M J}

/-- The processing-time matrix `t_ij = x_ij * p_ij` induced by a distribution. -/
noncomputable def timeMatrix (d : Distribution inst) (i : M) (j : J) : ℝ :=
  d.x i j * inst.procReal i j

theorem timeMatrix_eq (d : Distribution inst) (i : M) (j : J) :
    d.timeMatrix i j = d.x i j * inst.procReal i j := by rfl

theorem timeMatrix_nonneg (d : Distribution inst) (i : M) (j : J) :
    0 ≤ d.timeMatrix i j :=
  mul_nonneg (d.nonneg i j) (inst.procReal_nonneg i j)

theorem timeMatrix_eq_zero_of_top (d : Distribution inst) {i : M} {j : J}
    (h : inst.proc i j = ⊤) : d.timeMatrix i j = 0 := by
  simp [timeMatrix, d.zero_of_top i j h]

theorem x_eq_timeMatrix_mul_rate (d : Distribution inst) (i : M) (j : J) :
    d.x i j = d.timeMatrix i j * inst.rate i j := by
  by_cases h : inst.proc i j = ⊤
  · simp [timeMatrix, d.zero_of_top i j h, inst.rate_eq_zero_of_top h]
  · simp only [timeMatrix, mul_assoc, inst.procReal_mul_rate h, mul_one]

theorem x_le_one (d : Distribution inst) (i : M) (j : J) : d.x i j ≤ 1 := by
  have h := Finset.single_le_sum (f := fun i' => d.x i' j)
    (fun i' _ => d.nonneg i' j) (Finset.mem_univ i)
  linarith [d.sum_eq_one j]

/-- Machine load `∑_j x_ij p_ij` of machine `i` in distribution `d`. -/
noncomputable def machineLoad [Fintype J] (d : Distribution inst) (i : M) : ℝ :=
  ∑ j : J, d.timeMatrix i j

/-- Total job processing time `∑_i x_ij p_ij` of job `j` in distribution `d`. -/
noncomputable def jobLoad (d : Distribution inst) (j : J) : ℝ :=
  ∑ i : M, d.timeMatrix i j

theorem machineLoad_eq_sum [Fintype J] (d : Distribution inst) (i : M) :
    d.machineLoad i = ∑ j : J, d.timeMatrix i j := by rfl

theorem jobLoad_eq_sum (d : Distribution inst) (j : J) :
    d.jobLoad j = ∑ i : M, d.timeMatrix i j := by rfl

theorem machineLoad_nonneg [Fintype J] (d : Distribution inst) (i : M) :
    0 ≤ d.machineLoad i :=
  Finset.sum_nonneg fun j _ => d.timeMatrix_nonneg i j

theorem jobLoad_nonneg (d : Distribution inst) (j : J) : 0 ≤ d.jobLoad j :=
  Finset.sum_nonneg fun i _ => d.timeMatrix_nonneg i j

/-- Feasibility for `LP1(C_max)` (Section 2, lines 240–244): machine loads `≤ C`. -/
def LP1Feasible [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ i : M, d.machineLoad i ≤ C

/-- Optimality for `LP1(C_max)`: `d` is `LP1`-feasible with value `C`, and no `LP1`-feasible
distribution achieves a smaller value. -/
def LP1Optimal [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  d.LP1Feasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.LP1Feasible C' → C ≤ C'

/-- Feasibility for `LP2(C_max)` (Lawler–Labetoulle, Section 2, equations (1)–(2)):
both machine loads and job loads are `≤ C`. -/
def LP2Feasible [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ i : M, d.machineLoad i ≤ C) ∧ ∀ j : J, d.jobLoad j ≤ C

/-- Optimality for `LP2(C_max)`. -/
def LP2Optimal [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  d.LP2Feasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.LP2Feasible C' → C ≤ C'

/-- Feasibility for `LP3(C_max)` (Section 4.2, equation (2')): machine loads `≤ C` and
`r_j + ∑_i x_ij p_ij ≤ C` for every job `j`. -/
def LP3Feasible [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  0 ≤ C ∧ (∀ i : M, d.machineLoad i ≤ C) ∧ ∀ j : J, inst.release j + d.jobLoad j ≤ C

/-- Optimality for `LP3(C_max)`. -/
def LP3Optimal [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  d.LP3Feasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.LP3Feasible C' → C ≤ C'

/-- Feasibility for `MILP(C_max)` (Section 6, equation (1')): there exist binary indicators
`z_ij ∈ {0, 1}` with `z_ij = 1` whenever `x_ij > 0`, satisfying equation (1')
`z_ij * r_j + ∑_{l : r_l ≥ r_j} x_il p_il ≤ C`, machine loads `≤ C`, and equation (2')
`r_j + ∑_i x_ij p_ij ≤ C`. -/
def MILPFeasible [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ i : M, d.machineLoad i ≤ C) ∧
  (∀ j : J, inst.release j + d.jobLoad j ≤ C) ∧
  ∃ z : M → J → Bool,
    (∀ i j, 0 < d.x i j → z i j = true) ∧
    ∀ i : M, ∀ j : J,
      (if z i j then inst.release j else 0) +
        ∑ l ∈ Finset.univ.filter (fun l => inst.release j ≤ inst.release l),
          d.timeMatrix i l ≤ C

/-- Optimality for `MILP(C_max)`. -/
def MILPOptimal [Fintype J] (d : Distribution inst) (C : ℝ) : Prop :=
  d.MILPFeasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.MILPFeasible C' → C ≤ C'

theorem lp1Feasible_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.LP1Feasible C ↔ 0 ≤ C ∧ ∀ i : M, d.machineLoad i ≤ C := by rfl

theorem lp1Optimal_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.LP1Optimal C ↔
      d.LP1Feasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.LP1Feasible C' → C ≤ C' := by rfl

theorem lp2Feasible_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.LP2Feasible C ↔
      0 ≤ C ∧ (∀ i : M, d.machineLoad i ≤ C) ∧ ∀ j : J, d.jobLoad j ≤ C := by rfl

theorem lp2Optimal_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.LP2Optimal C ↔
      d.LP2Feasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.LP2Feasible C' → C ≤ C' := by rfl

theorem lp3Feasible_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.LP3Feasible C ↔
      0 ≤ C ∧ (∀ i : M, d.machineLoad i ≤ C) ∧ ∀ j : J, inst.release j + d.jobLoad j ≤ C := by rfl

theorem lp3Optimal_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.LP3Optimal C ↔
      d.LP3Feasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.LP3Feasible C' → C ≤ C' := by rfl

theorem milpOptimal_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.MILPOptimal C ↔
      d.MILPFeasible C ∧ ∀ (d' : Distribution inst) (C' : ℝ), d'.MILPFeasible C' → C ≤ C' := by rfl

/-- Characterization of `MILPFeasible` without existential `z`: using the minimal indicator
`z_ij = 1 ↔ x_ij > 0`. -/
theorem milpFeasible_iff [Fintype J] (d : Distribution inst) (C : ℝ) :
    d.MILPFeasible C ↔
      0 ≤ C ∧
      (∀ i : M, d.machineLoad i ≤ C) ∧
      (∀ j : J, inst.release j + d.jobLoad j ≤ C) ∧
      ∀ i : M, ∀ j : J, 0 < d.x i j →
        inst.release j +
          ∑ l ∈ Finset.univ.filter (fun l => inst.release j ≤ inst.release l),
            d.timeMatrix i l ≤ C := by
  classical
  constructor
  · rintro ⟨hC, hm, hj, z, hz, hineq⟩
    refine ⟨hC, hm, hj, fun i j hx => ?_⟩
    have h := hineq i j
    rw [hz i j hx] at h
    simpa only [↓reduceIte] using h
  · rintro ⟨hC, hm, hj, hineq⟩
    refine ⟨hC, hm, hj, fun i j => decide (0 < d.x i j), fun i j hx => decide_eq_true hx,
      fun i j => ?_⟩
    by_cases hx : 0 < d.x i j
    · simpa only [decide_eq_true hx, ↓reduceIte] using hineq i j hx
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, zero_add]
      calc ∑ l ∈ Finset.univ.filter (fun l => inst.release j ≤ inst.release l), d.timeMatrix i l
          ≤ ∑ l : J, d.timeMatrix i l :=
            Finset.sum_le_univ_sum_of_nonneg fun l => d.timeMatrix_nonneg i l
        _ = d.machineLoad i := rfl
        _ ≤ C := hm i

theorem lp3Feasible_of_milpFeasible [Fintype J] {d : Distribution inst} {C : ℝ}
    (h : d.MILPFeasible C) : d.LP3Feasible C :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem lp2Feasible_of_lp3Feasible [Fintype J] {d : Distribution inst} {C : ℝ}
    (h : d.LP3Feasible C) : d.LP2Feasible C :=
  ⟨h.1, h.2.1, fun j => by linarith [h.2.2 j, inst.release_nonneg j]⟩

theorem lp1Feasible_of_lp2Feasible [Fintype J] {d : Distribution inst} {C : ℝ}
    (h : d.LP2Feasible C) : d.LP1Feasible C :=
  ⟨h.1, h.2.1⟩

/-- The LP2 lower-bound expression of equation (3) (`main.tex:313-316`):
`max { max_i ∑_j t_ij, max_j ∑_i t_ij }` (or `0` if empty). -/
noncomputable def lp2Bound [Fintype J] (d : Distribution inst) : ℝ :=
  max (Finset.univ.fold max (0 : ℝ) d.machineLoad)
      (Finset.univ.fold max (0 : ℝ) d.jobLoad)

private lemma fold_max_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma le_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) {a : ι} (ha : a ∈ s) :
    f a ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

private lemma fold_max_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ a ∈ s, f a ≤ C) : s.fold max (0 : ℝ) f ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    exact max_le (hf b (Finset.mem_insert_self b s))
      (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

theorem lp2Feasible_lp2Bound [Fintype J] (d : Distribution inst) :
    d.LP2Feasible d.lp2Bound := by
  refine ⟨le_max_of_le_left (fold_max_nonneg _ _), fun i => ?_, fun j => ?_⟩
  · exact (le_fold_max Finset.univ d.machineLoad (Finset.mem_univ i)).trans (le_max_left _ _)
  · exact (le_fold_max Finset.univ d.jobLoad (Finset.mem_univ j)).trans (le_max_right _ _)

theorem lp2Bound_le_of_lp2Feasible [Fintype J] {d : Distribution inst} {C : ℝ}
    (h : d.LP2Feasible C) : d.lp2Bound ≤ C :=
  max_le (fold_max_le _ _ h.1 fun i _ => h.2.1 i) (fold_max_le _ _ h.1 fun j _ => h.2.2 j)

end Distribution

/-! ### Preemptive schedules -/

/-- A single strictly positive execution block `[start, stop)` of `job` on `machine`. -/
@[ext]
structure Block (M J : Type*) where
  /-- Machine executing the block. -/
  machine : M
  /-- Job being executed. -/
  job : J
  /-- Start time of the block. -/
  start : ℝ
  /-- Completion time of the block. -/
  stop : ℝ
  /-- Every execution block has strictly positive duration. -/
  start_lt_stop : start < stop

namespace Block

variable {M J : Type*}

/-- Half-open execution interval `[start, stop)`. -/
def interval (b : Block M J) : Set ℝ := Set.Ico b.start b.stop

/-- Duration `stop - start > 0` of an execution block. -/
def duration (b : Block M J) : ℝ := b.stop - b.start

theorem interval_eq (b : Block M J) : b.interval = Set.Ico b.start b.stop := by rfl

theorem duration_eq (b : Block M J) : b.duration = b.stop - b.start := by rfl

theorem duration_pos (b : Block M J) : 0 < b.duration :=
  sub_pos.mpr b.start_lt_stop

theorem duration_nonneg (b : Block M J) : 0 ≤ b.duration :=
  b.duration_pos.le

end Block

/-- A preemptive schedule: a finite list of strictly positive execution blocks. -/
@[ext]
structure Schedule (M J : Type*) where
  /-- List of execution blocks comprising the schedule. -/
  blocks : List (Block M J)

namespace Schedule

variable {M J : Type*}

/-- Intervals `(start, stop)` of all blocks in `S` satisfying predicate `P`. -/
noncomputable def filteredIntervals (S : Schedule M J) (P : Block M J → Prop) : List (ℝ × ℝ) := by
  classical
  exact (S.blocks.filter fun b => decide (P b)).map fun b => (b.start, b.stop)

/-- Intervals `(start, stop)` of all blocks of job `j` on machine `i`. -/
noncomputable def intervalsOn (S : Schedule M J) (i : M) (j : J) : List (ℝ × ℝ) :=
  S.filteredIntervals fun b => b.machine = i ∧ b.job = j

/-- Intervals `(start, stop)` of all blocks on machine `i`. -/
noncomputable def machineIntervals (S : Schedule M J) (i : M) : List (ℝ × ℝ) :=
  S.filteredIntervals fun b => b.machine = i

/-- Intervals `(start, stop)` of all blocks of job `j` across all machines. -/
noncomputable def jobIntervals (S : Schedule M J) (j : J) : List (ℝ × ℝ) :=
  S.filteredIntervals fun b => b.job = j

/-- Total time `t_ij` that machine `i` spends processing job `j` in schedule `S`. -/
noncomputable def timeSpent (S : Schedule M J) (i : M) (j : J) : ℝ :=
  intervalListDuration (S.intervalsOn i j)

/-- Set of times during which machine `i` processes job `j`. -/
noncomputable def activeSet (S : Schedule M J) (i : M) (j : J) : Set ℝ :=
  intervalListUnion (S.intervalsOn i j)

/-- Set of times during which machine `i` is busy. -/
noncomputable def machineActiveSet (S : Schedule M J) (i : M) : Set ℝ :=
  intervalListUnion (S.machineIntervals i)

/-- Set of times during which job `j` is being processed on some machine. -/
noncomputable def jobActiveSet (S : Schedule M J) (j : J) : Set ℝ :=
  intervalListUnion (S.jobIntervals j)

/-- Makespan `C_max` of a schedule: maximum block completion time (or `0` if empty). -/
def makespan (S : Schedule M J) : ℝ :=
  (S.blocks.map Block.stop).foldr max 0

theorem makespan_nonneg (S : Schedule M J) : 0 ≤ S.makespan := by
  rcases S with ⟨blocks⟩
  unfold makespan
  induction blocks with
  | nil => simp
  | cons b tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact le_max_of_le_right ih

theorem stop_le_makespan {S : Schedule M J} {b : Block M J} (hb : b ∈ S.blocks) :
    b.stop ≤ S.makespan := by
  rcases S with ⟨blocks⟩
  unfold makespan
  induction blocks with
  | nil => simp at hb
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact le_max_left _ _
    · exact (ih hb').trans (le_max_right _ _)

theorem makespan_le_iff {S : Schedule M J} {C : ℝ} :
    S.makespan ≤ C ↔ 0 ≤ C ∧ ∀ b ∈ S.blocks, b.stop ≤ C := by
  rcases S with ⟨blocks⟩
  unfold makespan
  induction blocks with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    tauto

/-- A schedule is **valid** (conflict-free and release-respecting) for `inst` if:
1. No machine processes two blocks at overlapping times;
2. No job is processed on two blocks at overlapping times;
3. Every block starts at or after its job's release time;
4. Every block runs on a machine with finite processing time for that job. -/
structure IsValid (inst : UnrelatedInstance M J) (S : Schedule M J) : Prop where
  /-- At most one job at a time on each machine. -/
  machine_disjoint : ∀ a b : Fin S.blocks.length, a ≠ b →
    (S.blocks[a]).machine = (S.blocks[b]).machine →
    Disjoint (S.blocks[a]).interval (S.blocks[b]).interval
  /-- At most one machine at a time for each job. -/
  job_disjoint : ∀ a b : Fin S.blocks.length, a ≠ b →
    (S.blocks[a]).job = (S.blocks[b]).job →
    Disjoint (S.blocks[a]).interval (S.blocks[b]).interval
  /-- No job starts before its release time. -/
  release_le : ∀ b ∈ S.blocks, inst.release b.job ≤ b.start
  /-- Every scheduled block uses a compatible machine (`p_ij < ∞`). -/
  proc_ne_top : ∀ b ∈ S.blocks, inst.proc b.machine b.job ≠ ⊤

/-- A schedule is **feasible** for `inst` (`R | r_j; pmtn | C_max`) if it is valid and completely
processes every job: `∑_i t_ij / p_ij = 1`. -/
structure IsFeasible [Fintype M] (inst : UnrelatedInstance M J) (S : Schedule M J) : Prop
    extends IsValid inst S where
  /-- Every job is completely processed (`∑_i t_ij / p_ij = 1`). -/
  complete : ∀ j : J, ∑ i : M, S.timeSpent i j * inst.rate i j = 1

/-- Schedule `S` respects distribution `d` if `t_ij(S) = x_ij * p_ij` for all `(i, j)`. -/
def RespectsDistribution [Fintype M] {inst : UnrelatedInstance M J}
    (S : Schedule M J) (d : Distribution inst) : Prop :=
  ∀ i j, S.timeSpent i j = d.timeMatrix i j

/-- Schedule `S` is **no-split** (`R | r_j, pmtn - no split | C_max`) if every job part
assigned to any machine is processed without interruption on that machine (its active set on
that machine is order-connected, i.e., empty or a single interval). -/
def IsNoSplit (S : Schedule M J) : Prop :=
  ∀ i j, (S.activeSet i j).OrdConnected

/-- Number of maximal contiguous execution segments of job `j` on machine `i`. -/
noncomputable def partsOn (S : Schedule M J) (i : M) (j : J) : ℕ :=
  (coalesceIntervals (S.intervalsOn i j)).length

/-- Total number of maximal contiguous execution segments of job `j` across all machines. -/
noncomputable def jobParts [Fintype M] (S : Schedule M J) (j : J) : ℕ :=
  ∑ i : M, S.partsOn i j

/-- Total number of preemptions in schedule `S`: `∑_j (jobParts S j - 1)`. -/
noncomputable def preemptions [Fintype M] [Fintype J] (S : Schedule M J) : ℕ :=
  ∑ j : J, (S.jobParts j - 1)

/-- Optimality of a feasible schedule for `R | r_j; pmtn | C_max`. -/
def IsOptimal [Fintype M] (inst : UnrelatedInstance M J) (S : Schedule M J) : Prop :=
  S.IsFeasible inst ∧ ∀ S' : Schedule M J, S'.IsFeasible inst → S.makespan ≤ S'.makespan

/-- Optimality of a feasible schedule among all schedules respecting a given distribution `d`. -/
def IsOptimalRespecting [Fintype M] {inst : UnrelatedInstance M J}
    (d : Distribution inst) (S : Schedule M J) : Prop :=
  S.IsFeasible inst ∧ S.RespectsDistribution d ∧
    ∀ S' : Schedule M J, S'.IsFeasible inst → S'.RespectsDistribution d →
      S.makespan ≤ S'.makespan

theorem respectsDistribution_iff [Fintype M] {inst : UnrelatedInstance M J}
    (S : Schedule M J) (d : Distribution inst) :
    S.RespectsDistribution d ↔ ∀ i j, S.timeSpent i j = d.timeMatrix i j := by rfl

theorem isNoSplit_iff (S : Schedule M J) :
    S.IsNoSplit ↔ ∀ i j, (S.activeSet i j).OrdConnected := by rfl

theorem isOptimal_iff [Fintype M] (inst : UnrelatedInstance M J) (S : Schedule M J) :
    S.IsOptimal inst ↔
      S.IsFeasible inst ∧ ∀ S' : Schedule M J, S'.IsFeasible inst → S.makespan ≤ S'.makespan := by
  rfl

theorem isOptimalRespecting_iff [Fintype M] {inst : UnrelatedInstance M J}
    (d : Distribution inst) (S : Schedule M J) :
    S.IsOptimalRespecting d ↔
      S.IsFeasible inst ∧ S.RespectsDistribution d ∧
        ∀ S' : Schedule M J, S'.IsFeasible inst → S'.RespectsDistribution d →
          S.makespan ≤ S'.makespan := by rfl

/-! ### Fundamental lemmas for valid and feasible schedules -/

theorem mem_filteredIntervals_iff {S : Schedule M J} {P : Block M J → Prop} {q : ℝ × ℝ} :
    q ∈ S.filteredIntervals P ↔ ∃ b ∈ S.blocks, P b ∧ (b.start, b.stop) = q := by
  classical
  unfold filteredIntervals
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨hb, hPb⟩, rfl⟩; exact ⟨b, hb, hPb, rfl⟩
  · rintro ⟨b, hb, hPb, rfl⟩; exact ⟨b, ⟨hb, hPb⟩, rfl⟩

theorem mem_intervalsOn_iff {S : Schedule M J} {i : M} {j : J} {q : ℝ × ℝ} :
    q ∈ S.intervalsOn i j ↔ ∃ b ∈ S.blocks, (b.machine = i ∧ b.job = j) ∧ (b.start, b.stop) = q :=
  mem_filteredIntervals_iff

theorem mem_machineIntervals_iff {S : Schedule M J} {i : M} {q : ℝ × ℝ} :
    q ∈ S.machineIntervals i ↔ ∃ b ∈ S.blocks, b.machine = i ∧ (b.start, b.stop) = q :=
  mem_filteredIntervals_iff

theorem mem_jobIntervals_iff {S : Schedule M J} {j : J} {q : ℝ × ℝ} :
    q ∈ S.jobIntervals j ↔ ∃ b ∈ S.blocks, b.job = j ∧ (b.start, b.stop) = q :=
  mem_filteredIntervals_iff

theorem timeSpent_nonneg (S : Schedule M J) (i : M) (j : J) : 0 ≤ S.timeSpent i j := by
  apply intervalListDuration_nonneg
  intro q hq
  obtain ⟨b, _, _, rfl⟩ := mem_filteredIntervals_iff.mp hq
  exact b.start_lt_stop

private lemma intervalListDisjoint_filter_blocks {p : Block M J → Bool} (L : List (Block M J))
    (h : ∀ a b : Fin L.length, a ≠ b → p L[a] = true → p L[b] = true →
      Disjoint (L[a]).interval (L[b]).interval) :
    IntervalListDisjoint ((L.filter p).map fun b => (b.start, b.stop)) := by
  induction L with
  | nil => exact intervalListDisjoint_nil
  | cons hd tl ih =>
    have h_tl : ∀ a b : Fin tl.length, a ≠ b → p tl[a] = true → p tl[b] = true →
        Disjoint (tl[a]).interval (tl[b]).interval := by
      intro a b hab ha hb
      exact h a.succ b.succ (fun heq => hab (Fin.succ_inj.mp heq)) ha hb
    have ih_tl := ih h_tl
    simp only [List.filter_cons]
    split_ifs with hhd
    · simp only [List.map_cons]
      rw [intervalListDisjoint_cons_iff]
      refine ⟨hd.start_lt_stop, fun q hq => ?_, ih_tl⟩
      simp only [List.mem_map, List.mem_filter] at hq
      obtain ⟨b, ⟨hb_mem, hb_p⟩, rfl⟩ := hq
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb_mem
      exact h ⟨0, by simp⟩ ⟨k + 1, by simp [hk]⟩ (by simp [Fin.ext_iff]) hhd hb_p
    · exact ih_tl

theorem filteredIntervals_disjoint {S : Schedule M J} {P : Block M J → Prop}
    (h : ∀ a b : Fin S.blocks.length, a ≠ b → P S.blocks[a] → P S.blocks[b] →
      Disjoint (S.blocks[a]).interval (S.blocks[b]).interval) :
    IntervalListDisjoint (S.filteredIntervals P) := by
  classical
  unfold filteredIntervals
  exact intervalListDisjoint_filter_blocks S.blocks fun a b hab ha hb =>
    h a b hab (of_decide_eq_true ha) (of_decide_eq_true hb)

theorem IsValid.machineIntervals_disjoint {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (i : M) : IntervalListDisjoint (S.machineIntervals i) :=
  filteredIntervals_disjoint fun a b hab ha hb =>
    hS.machine_disjoint a b hab (ha.trans hb.symm)

theorem IsValid.jobIntervals_disjoint {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (j : J) : IntervalListDisjoint (S.jobIntervals j) :=
  filteredIntervals_disjoint fun a b hab ha hb =>
    hS.job_disjoint a b hab (ha.trans hb.symm)

theorem IsValid.intervalsOn_disjoint {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (i : M) (j : J) : IntervalListDisjoint (S.intervalsOn i j) :=
  filteredIntervals_disjoint fun a b hab ha hb =>
    hS.machine_disjoint a b hab (ha.1.trans hb.1.symm)

theorem IsValid.isNoSplit_iff_partsOn_le_one {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) : S.IsNoSplit ↔ ∀ i j, S.partsOn i j ≤ 1 := by
  unfold IsNoSplit partsOn activeSet
  exact forall₂_congr fun i j => ordConnected_intervalListUnion_iff (hS.intervalsOn_disjoint i j)

theorem IsValid.one_le_partsOn_of_timeSpent_pos {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) {i : M} {j : J} (hpos : 0 < S.timeSpent i j) :
    1 ≤ S.partsOn i j :=
  one_le_coalesceIntervals_length (hS.intervalsOn_disjoint i j) hpos

theorem IsValid.timeSpent_eq_zero_of_top {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) {i : M} {j : J} (htop : inst.proc i j = ⊤) :
    S.timeSpent i j = 0 := by
  have hnil : S.intervalsOn i j = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    obtain ⟨b, hb, ⟨rfl, rfl⟩, rfl⟩ := mem_filteredIntervals_iff.mp hq
    exact hS.proc_ne_top b hb htop
  simp [timeSpent, hnil]

private lemma sum_filter_duration_eq {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Block M J)) (f : Block M J → α) :
    ∑ a : α, intervalListDuration ((L.filter fun b => decide (f b = a)).map
      fun b => (b.start, b.stop)) =
    intervalListDuration (L.map fun b => (b.start, b.stop)) := by
  induction L with
  | nil => simp
  | cons b tl ih =>
    have hsplit : ∀ a : α,
        intervalListDuration (((b :: tl).filter fun c => decide (f c = a)).map
          fun c => (c.start, c.stop)) =
        (if f b = a then b.stop - b.start else 0) +
        intervalListDuration ((tl.filter fun c => decide (f c = a)).map
          fun c => (c.start, c.stop)) := by
      intro a
      by_cases h : f b = a <;> simp [h]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      ih, List.map_cons, intervalListDuration_cons]

private lemma filteredIntervals_eq_filter_filter {S : Schedule M J}
    (P Q : Block M J → Prop) [DecidablePred P] [DecidablePred Q] :
    S.filteredIntervals (fun b => P b ∧ Q b) =
      (((S.blocks.filter fun b => decide (P b)).filter fun b => decide (Q b)).map
        fun b => (b.start, b.stop)) := by
  classical
  unfold filteredIntervals
  congr 1
  rw [List.filter_filter]
  congr 1; funext b
  by_cases h1 : P b <;> by_cases h2 : Q b <;> simp [h1, h2]

theorem sum_timeSpent_over_jobs [Fintype J] (S : Schedule M J) (i : M) :
    ∑ j : J, S.timeSpent i j = intervalListDuration (S.machineIntervals i) := by
  classical
  unfold timeSpent intervalsOn machineIntervals
  have hstep : ∀ j : J, S.filteredIntervals (fun b => b.machine = i ∧ b.job = j) =
      (((S.blocks.filter fun b => decide (b.machine = i)).filter fun b => decide (b.job = j)).map
        fun b => (b.start, b.stop)) := fun j =>
    filteredIntervals_eq_filter_filter (fun b => b.machine = i) (fun b => b.job = j)
  simp_rw [hstep]
  simpa [filteredIntervals] using
    sum_filter_duration_eq (S.blocks.filter fun b => decide (b.machine = i)) Block.job

theorem sum_timeSpent_over_machines [Fintype M] (S : Schedule M J) (j : J) :
    ∑ i : M, S.timeSpent i j = intervalListDuration (S.jobIntervals j) := by
  classical
  unfold timeSpent intervalsOn jobIntervals
  have hstep : ∀ i : M, S.filteredIntervals (fun b => b.machine = i ∧ b.job = j) =
      (((S.blocks.filter fun b => decide (b.job = j)).filter fun b => decide (b.machine = i)).map
        fun b => (b.start, b.stop)) := by
    intro i
    have hcomm : S.filteredIntervals (fun b => b.machine = i ∧ b.job = j) =
        S.filteredIntervals (fun b => b.job = j ∧ b.machine = i) := by
      unfold filteredIntervals; congr 1; congr 1; funext b; simp [and_comm]
    rw [hcomm]
    exact filteredIntervals_eq_filter_filter (fun b => b.job = j) (fun b => b.machine = i)
  simp_rw [hstep]
  simpa [filteredIntervals] using
    sum_filter_duration_eq (S.blocks.filter fun b => decide (b.job = j)) Block.machine

/-- Sum of time spent on machine `i` for jobs satisfying `P` equals the duration of the filtered
machine blocks. -/
theorem sum_timeSpent_filter_jobs [Fintype J] (S : Schedule M J) (i : M)
    (P : J → Prop) [DecidablePred P] :
    ∑ j ∈ Finset.univ.filter P, S.timeSpent i j =
      intervalListDuration (S.filteredIntervals fun b => b.machine = i ∧ P b.job) := by
  classical
  have hfilt_eq : S.filteredIntervals (fun b => b.machine = i ∧ P b.job) =
      (S.blocks.filter fun b => decide (b.machine = i ∧ P b.job)).map
        fun b => (b.start, b.stop) := by
    unfold filteredIntervals
    congr 1; congr 1; funext b
    by_cases h1 : b.machine = i <;> by_cases h2 : P b.job <;> simp [h1, h2]
  rw [hfilt_eq]
  have hsum := sum_filter_duration_eq
    (S.blocks.filter fun b => decide (b.machine = i ∧ P b.job)) Block.job
  rw [← hsum]
  symm
  rw [← Finset.sum_subset (Finset.filter_subset P Finset.univ)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hPj : P j := (Finset.mem_filter.mp hj).2
    unfold timeSpent intervalsOn filteredIntervals
    congr 2
    rw [List.filter_filter]
    congr 1; funext b
    by_cases h1 : b.machine = i <;> by_cases h2 : b.job = j <;> simp [h1, h2, hPj]
  · intro j _ hj
    have hnotP : ¬ P j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have hnil : ((S.blocks.filter fun b => decide (b.machine = i ∧ P b.job)).filter
        fun b => decide (b.job = j)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb hdec
      simp only [List.mem_filter, decide_eq_true_eq] at hb
      have heq : b.job = j := of_decide_eq_true hdec
      exact hnotP (heq ▸ hb.2.2)
    rw [hnil]
    simp

theorem IsValid.sum_timeSpent_machine_le [Fintype J] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) (i : M) :
    ∑ j : J, S.timeSpent i j ≤ S.makespan := by
  rw [sum_timeSpent_over_jobs]
  have hsub : ∀ p ∈ S.machineIntervals i, 0 ≤ p.1 ∧ p.2 ≤ S.makespan := by
    intro p hp
    obtain ⟨b, hb, _, rfl⟩ := mem_filteredIntervals_iff.mp hp
    exact ⟨(inst.release_nonneg b.job).trans (hS.release_le b hb), stop_le_makespan hb⟩
  simpa only [sub_zero] using
    interval_pack_sum_le S.makespan_nonneg (hS.machineIntervals_disjoint i) hsub

theorem IsValid.release_add_sum_timeSpent_job_le [Fintype M] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) (j : J)
    (hle : inst.release j ≤ S.makespan) :
    inst.release j + ∑ i : M, S.timeSpent i j ≤ S.makespan := by
  rw [sum_timeSpent_over_machines]
  have hsub : ∀ p ∈ S.jobIntervals j, inst.release j ≤ p.1 ∧ p.2 ≤ S.makespan := by
    intro p hp
    obtain ⟨b, hb, hbj, rfl⟩ := mem_filteredIntervals_iff.mp hp
    exact ⟨hbj ▸ hS.release_le b hb, stop_le_makespan hb⟩
  have hpack := interval_pack_sum_le hle (hS.jobIntervals_disjoint j) hsub
  linarith

theorem IsValid.release_le_makespan_of_timeSpent_pos {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) {i : M} {j : J} (hpos : 0 < S.timeSpent i j) :
    inst.release j ≤ S.makespan := by
  have hne : S.intervalsOn i j ≠ [] := by
    intro hnil
    simp [timeSpent, hnil] at hpos
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨b, hb, ⟨_, hbj⟩, rfl⟩ := mem_filteredIntervals_iff.mp hq
  have hr := hS.release_le b hb
  have hs := b.start_lt_stop
  have hm := stop_le_makespan hb
  rw [hbj] at hr
  linarith

theorem IsValid.milp_machine_bound [Fintype J] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) (i : M) (r : ℝ) (hr : r ≤ S.makespan) :
    r + ∑ l ∈ Finset.univ.filter (fun l => r ≤ inst.release l), S.timeSpent i l ≤ S.makespan := by
  classical
  rw [sum_timeSpent_filter_jobs]
  have hdisj : IntervalListDisjoint
      (S.filteredIntervals fun b => b.machine = i ∧ r ≤ inst.release b.job) :=
    filteredIntervals_disjoint fun a b hab ha hb =>
      hS.machine_disjoint a b hab (ha.1.trans hb.1.symm)
  have hsub : ∀ p ∈ S.filteredIntervals (fun b => b.machine = i ∧ r ≤ inst.release b.job),
      r ≤ p.1 ∧ p.2 ≤ S.makespan := by
    intro p hp
    obtain ⟨b, hb, ⟨_, hrb⟩, rfl⟩ := mem_filteredIntervals_iff.mp hp
    exact ⟨hrb.trans (hS.release_le b hb), stop_le_makespan hb⟩
  have hpack := interval_pack_sum_le hr hdisj hsub
  linarith

/-- Total duration of a machine's blocks clipped to `[A, B)` is at most `B - A`. -/
theorem IsValid.clip_machine_duration_le {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (i : M) {A B : ℝ} (hAB : A ≤ B) :
    intervalListDuration (clipIntervals A B (S.machineIntervals i)) ≤ B - A :=
  interval_pack_sum_le hAB (intervalListDisjoint_clip (hS.machineIntervals_disjoint i))
    clipIntervals_subset

/-- Total duration of a job's blocks clipped to `[A, B)` is at most `B - A`. -/
theorem IsValid.clip_job_duration_le {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (j : J) {A B : ℝ} (hAB : A ≤ B) :
    intervalListDuration (clipIntervals A B (S.jobIntervals j)) ≤ B - A :=
  interval_pack_sum_le hAB (intervalListDisjoint_clip (hS.jobIntervals_disjoint j))
    clipIntervals_subset

/-- If a job's release time is at least `T`, its clipped duration in `[0, T)` is `0`. -/
theorem IsValid.clip_job_before_release_eq_zero {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (j : J) {T : ℝ} (hT : T ≤ inst.release j) :
    intervalListDuration (clipIntervals 0 T (S.jobIntervals j)) = 0 := by
  have hnil : clipIntervals 0 T (S.jobIntervals j) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    obtain ⟨q, hq_mem, hlt, _⟩ := mem_clipIntervals_iff.mp hp
    obtain ⟨b, hb, hbj, rfl⟩ := mem_filteredIntervals_iff.mp hq_mem
    have hrb : T ≤ b.start := hT.trans (hbj ▸ hS.release_le b hb)
    have hle : min b.stop T ≤ max b.start 0 :=
      (min_le_right _ _).trans (hrb.trans (le_max_left _ _))
    linarith
  simp [hnil]

/-- The distribution `x_ij = t_ij / p_ij` induced by a feasible schedule `S`. -/
noncomputable def toDistribution [Fintype M] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) : Distribution inst where
  x i j := S.timeSpent i j * inst.rate i j
  nonneg i j := mul_nonneg (S.timeSpent_nonneg i j) (inst.rate_nonneg i j)
  sum_eq_one j := hS.complete j
  zero_of_top i j htop := by simp [inst.rate_eq_zero_of_top htop]

theorem toDistribution_timeMatrix [Fintype M] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) (i : M) (j : J) :
    (toDistribution hS).timeMatrix i j = S.timeSpent i j := by
  by_cases h : inst.proc i j = ⊤
  · rw [(toDistribution hS).timeMatrix_eq_zero_of_top h,
      hS.toIsValid.timeSpent_eq_zero_of_top h]
  · simp only [Distribution.timeMatrix, toDistribution, mul_assoc, inst.rate_mul_procReal h,
      mul_one]

theorem respects_toDistribution [Fintype M] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) :
    S.RespectsDistribution (toDistribution hS) :=
  fun i j => (toDistribution_timeMatrix hS i j).symm

/-- Every feasible schedule induces a feasible solution to `MILP(C_max)` with value `S.makespan`. -/
theorem milpFeasible_toDistribution [Fintype M] [Fintype J] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) :
    (toDistribution hS).MILPFeasible S.makespan := by
  rw [Distribution.milpFeasible_iff]
  have htime : ∀ i j, (toDistribution hS).timeMatrix i j = S.timeSpent i j :=
    toDistribution_timeMatrix hS
  refine ⟨S.makespan_nonneg, fun i => ?_, fun j => ?_, fun i j hx => ?_⟩
  · simpa only [Distribution.machineLoad, htime] using hS.toIsValid.sum_timeSpent_machine_le i
  · have hsum1 : ∑ i : M, S.timeSpent i j * inst.rate i j = 1 := hS.complete j
    have hex : ∃ i : M, 0 < S.timeSpent i j := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ i : M, S.timeSpent i j = 0 := fun i =>
        le_antisymm (hnone i) (S.timeSpent_nonneg i j)
      simp [hzero] at hsum1
    obtain ⟨i₀, hi₀⟩ := hex
    have hrm := hS.toIsValid.release_le_makespan_of_timeSpent_pos hi₀
    simpa only [Distribution.jobLoad, htime] using
      hS.toIsValid.release_add_sum_timeSpent_job_le j hrm
  · have htpos : 0 < S.timeSpent i j := by
      dsimp only [toDistribution] at hx
      by_contra hle
      push Not at hle
      have h0 : S.timeSpent i j = 0 := le_antisymm hle (S.timeSpent_nonneg i j)
      simp [h0] at hx
    have hrm := hS.toIsValid.release_le_makespan_of_timeSpent_pos htpos
    simpa only [htime] using hS.toIsValid.milp_machine_bound i (inst.release j) hrm

/-- Every feasible schedule induces a feasible solution to `LP3(C_max)` with value `S.makespan`. -/
theorem lp3Feasible_toDistribution [Fintype M] [Fintype J] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) :
    (toDistribution hS).LP3Feasible S.makespan :=
  Distribution.lp3Feasible_of_milpFeasible (milpFeasible_toDistribution hS)

/-- Every feasible schedule induces a feasible solution to `LP2(C_max)` with value `S.makespan`. -/
theorem lp2Feasible_toDistribution [Fintype M] [Fintype J] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) :
    (toDistribution hS).LP2Feasible S.makespan :=
  Distribution.lp2Feasible_of_lp3Feasible (lp3Feasible_toDistribution hS)

/-- Every feasible schedule induces a feasible solution to `LP1(C_max)` with value `S.makespan`. -/
theorem lp1Feasible_toDistribution [Fintype M] [Fintype J] {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsFeasible inst) :
    (toDistribution hS).LP1Feasible S.makespan :=
  Distribution.lp1Feasible_of_lp2Feasible (lp2Feasible_toDistribution hS)

/-- **Section 2, Equation (3) (`main.tex:309-319`)**: any feasible schedule respecting an
`LP2`-optimal distribution whose makespan equals `d.lp2Bound` is globally optimal. -/
theorem optimal_of_makespan_eq_lp2Bound [Fintype M] [Fintype J] {inst : UnrelatedInstance M J}
    {d : Distribution inst} {C : ℝ} (hd : d.LP2Optimal C) {S : Schedule M J}
    (hS : S.IsFeasible inst) (hm : S.makespan ≤ d.lp2Bound) :
    S.IsOptimal inst := by
  refine ⟨hS, fun S' hS' => ?_⟩
  have h1 : d.lp2Bound ≤ C := Distribution.lp2Bound_le_of_lp2Feasible hd.1
  have h2 : C ≤ S'.makespan :=
    hd.2 (toDistribution hS') S'.makespan (lp2Feasible_toDistribution hS')
  linarith

/-! ### Semantic API lemmas for active sets, segment counts, and block concatenation -/

theorem timeSpent_eq_duration (S : Schedule M J) (i : M) (j : J) :
    S.timeSpent i j = intervalListDuration (S.intervalsOn i j) := by rfl

theorem jobParts_eq_sum [Fintype M] (S : Schedule M J) (j : J) :
    S.jobParts j = ∑ i : M, S.partsOn i j := by rfl

theorem preemptions_eq_sum [Fintype M] [Fintype J] (S : Schedule M J) :
    S.preemptions = ∑ j : J, (S.jobParts j - 1) := by rfl

theorem intervalsOn_eq_filter_map [DecidableEq M] [DecidableEq J] (S : Schedule M J) (i : M)
    (j : J) :
    S.intervalsOn i j =
      (S.blocks.filter fun b => decide (b.machine = i ∧ b.job = j)).map
        fun b => (b.start, b.stop) := by
  unfold intervalsOn filteredIntervals
  congr 1; congr 1; funext b
  by_cases h1 : b.machine = i <;> by_cases h2 : b.job = j <;> simp [h1, h2]

theorem machineIntervals_eq_filter_map [DecidableEq M] (S : Schedule M J) (i : M) :
    S.machineIntervals i =
      (S.blocks.filter fun b => decide (b.machine = i)).map fun b => (b.start, b.stop) := by
  unfold machineIntervals filteredIntervals
  congr 1; congr 1; funext b
  by_cases h : b.machine = i <;> simp [h]

theorem jobIntervals_eq_filter_map [DecidableEq J] (S : Schedule M J) (j : J) :
    S.jobIntervals j =
      (S.blocks.filter fun b => decide (b.job = j)).map fun b => (b.start, b.stop) := by
  unfold jobIntervals filteredIntervals
  congr 1; congr 1; funext b
  by_cases h : b.job = j <;> simp [h]

theorem mem_activeSet_iff {S : Schedule M J} {i : M} {j : J} {x : ℝ} :
    x ∈ S.activeSet i j ↔
      ∃ b ∈ S.blocks, b.machine = i ∧ b.job = j ∧ x ∈ Set.Ico b.start b.stop := by
  unfold activeSet
  rw [mem_intervalListUnion_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨b, hb, ⟨hm, hj⟩, rfl⟩ := mem_filteredIntervals_iff.mp hp
    exact ⟨b, hb, hm, hj, hx⟩
  · rintro ⟨b, hb, hm, hj, hx⟩
    exact ⟨(b.start, b.stop), mem_filteredIntervals_iff.mpr ⟨b, hb, ⟨hm, hj⟩, rfl⟩, hx⟩

theorem mem_machineActiveSet_iff {S : Schedule M J} {i : M} {x : ℝ} :
    x ∈ S.machineActiveSet i ↔
      ∃ b ∈ S.blocks, b.machine = i ∧ x ∈ Set.Ico b.start b.stop := by
  unfold machineActiveSet
  rw [mem_intervalListUnion_iff]
  constructor
  · rintro ⟨p, hp, hx⟩
    obtain ⟨b, hb, hm, rfl⟩ := mem_filteredIntervals_iff.mp hp
    exact ⟨b, hb, hm, hx⟩
  · rintro ⟨b, hb, hm, hx⟩
    exact ⟨(b.start, b.stop), mem_filteredIntervals_iff.mpr ⟨b, hb, hm, rfl⟩, hx⟩

theorem activeSet_eq_empty_of_timeSpent_eq_zero {S : Schedule M J} {i : M} {j : J}
    (h0 : S.timeSpent i j = 0) : S.activeSet i j = ∅ := by
  classical
  ext x
  simp only [mem_activeSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro b hb hbm hbj _
  have hp : (b.start, b.stop) ∈ S.intervalsOn i j :=
    mem_filteredIntervals_iff.mpr ⟨b, hb, ⟨hbm, hbj⟩, rfl⟩
  have hperm := List.perm_cons_erase hp
  have hdur : S.timeSpent i j = (b.stop - b.start) +
      intervalListDuration ((S.intervalsOn i j).erase (b.start, b.stop)) := by
    unfold timeSpent
    rw [intervalListDuration_perm hperm, intervalListDuration_cons]
  have hnn : 0 ≤ intervalListDuration ((S.intervalsOn i j).erase (b.start, b.stop)) := by
    apply intervalListDuration_nonneg
    intro q hq
    obtain ⟨c, _, _, rfl⟩ := mem_filteredIntervals_iff.mp (List.mem_of_mem_erase hq)
    exact c.start_lt_stop
  linarith [b.start_lt_stop]

theorem partsOn_le_length_intervalsOn (S : Schedule M J) (i : M) (j : J) :
    S.partsOn i j ≤ (S.intervalsOn i j).length :=
  coalesceIntervals_length_le _

theorem partsOn_eq_zero_of_timeSpent_eq_zero {S : Schedule M J} {i : M} {j : J}
    (h0 : S.timeSpent i j = 0) : S.partsOn i j = 0 := by
  have hnil : S.intervalsOn i j = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro p hp
    obtain ⟨b, hb, ⟨hbm, hbj⟩, rfl⟩ := mem_filteredIntervals_iff.mp hp
    have hmem : b.start ∈ S.activeSet i j :=
      mem_activeSet_iff.mpr ⟨b, hb, hbm, hbj, le_rfl, b.start_lt_stop⟩
    rw [activeSet_eq_empty_of_timeSpent_eq_zero h0] at hmem
    exact hmem
  have hle := S.partsOn_le_length_intervalsOn i j
  rw [hnil, List.length_nil] at hle
  omega

theorem IsValid.ordConnected_activeSet_iff_partsOn_le_one {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) (i : M) (j : J) :
    (S.activeSet i j).OrdConnected ↔ S.partsOn i j ≤ 1 :=
  ordConnected_intervalListUnion_iff (hS.intervalsOn_disjoint i j)

theorem IsValid.activeSet_eq_Ico_of_timeSpent_eq {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) {i : M} {j : J} {A B : ℝ} (hAB : A ≤ B)
    (hsub : ∀ b ∈ S.blocks, b.machine = i → b.job = j → A ≤ b.start ∧ b.stop ≤ B)
    (heq : S.timeSpent i j = B - A) :
    S.activeSet i j = Set.Ico A B :=
  interval_pack_covers_of_sum_eq hAB (hS.intervalsOn_disjoint i j)
    (fun p hp => by
      obtain ⟨b, hb, ⟨hbm, hbj⟩, rfl⟩ := mem_filteredIntervals_iff.mp hp
      exact hsub b hb hbm hbj)
    heq

theorem IsValid.machineActiveSet_eq_Ico_of_sum_timeSpent_eq [Fintype J]
    {inst : UnrelatedInstance M J} {S : Schedule M J} (hS : S.IsValid inst) {i : M} {A B : ℝ}
    (hAB : A ≤ B) (hsub : ∀ b ∈ S.blocks, b.machine = i → A ≤ b.start ∧ b.stop ≤ B)
    (heq : ∑ j : J, S.timeSpent i j = B - A) :
    S.machineActiveSet i = Set.Ico A B :=
  interval_pack_covers_of_sum_eq hAB (hS.machineIntervals_disjoint i)
    (fun p hp => by
      obtain ⟨b, hb, hbm, rfl⟩ := mem_filteredIntervals_iff.mp hp
      exact hsub b hb hbm)
    (by rwa [← sum_timeSpent_over_jobs])

theorem IsValid.exists_eq_Ico_of_ordConnected_activeSet {inst : UnrelatedInstance M J}
    {S : Schedule M J} (hS : S.IsValid inst) {i : M} {j : J}
    (hord : (S.activeSet i j).OrdConnected) (hpos : 0 < S.timeSpent i j) :
    ∃ a : ℝ, S.activeSet i j = Set.Ico a (a + S.timeSpent i j) :=
  exists_eq_Ico_of_ordConnected (hS.intervalsOn_disjoint i j) hord hpos

theorem IsValid.activeSet_disjoint_of_ne_job {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) (i : M) {j₁ j₂ : J} (hne : j₁ ≠ j₂) :
    Disjoint (S.activeSet i j₁) (S.activeSet i j₂) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨b₁, hb₁, hm₁, hj₁, hxp₁⟩ := mem_activeSet_iff.mp hx₁
  obtain ⟨b₂, hb₂, hm₂, hj₂, hxp₂⟩ := mem_activeSet_iff.mp hx₂
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hb₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hb₂
  have hkne : (⟨k₁, hk₁⟩ : Fin S.blocks.length) ≠ ⟨k₂, hk₂⟩ := by
    intro heq
    have hk : k₁ = k₂ := congrArg Fin.val heq
    subst hk
    exact hne (hj₁.symm.trans hj₂)
  exact Set.disjoint_iff.mp (hS.machine_disjoint ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hkne (hm₁.trans hm₂.symm))
    ⟨hxp₁, hxp₂⟩

theorem IsValid.activeSet_disjoint_of_ne_machine {inst : UnrelatedInstance M J} {S : Schedule M J}
    (hS : S.IsValid inst) {i₁ i₂ : M} (hne : i₁ ≠ i₂) (j : J) :
    Disjoint (S.activeSet i₁ j) (S.activeSet i₂ j) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨b₁, hb₁, hm₁, hj₁, hxp₁⟩ := mem_activeSet_iff.mp hx₁
  obtain ⟨b₂, hb₂, hm₂, hj₂, hxp₂⟩ := mem_activeSet_iff.mp hx₂
  obtain ⟨k₁, hk₁, rfl⟩ := List.getElem_of_mem hb₁
  obtain ⟨k₂, hk₂, rfl⟩ := List.getElem_of_mem hb₂
  have hkne : (⟨k₁, hk₁⟩ : Fin S.blocks.length) ≠ ⟨k₂, hk₂⟩ := by
    intro heq
    have hk : k₁ = k₂ := congrArg Fin.val heq
    subst hk
    exact hne (hm₁.symm.trans hm₂)
  exact Set.disjoint_iff.mp (hS.job_disjoint ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hkne (hj₁.trans hj₂.symm))
    ⟨hxp₁, hxp₂⟩

/-- Pairwise disjointness criterion for concatenating two lists of execution blocks. -/
theorem pairwise_blocks_append {L₁ L₂ : List (Block M J)}
    {R : Block M J → Block M J → Prop} (hRs : ∀ a b, R a b → R b a)
    (h₁ : ∀ a b : Fin L₁.length, a ≠ b → R L₁[a] L₁[b] →
      Disjoint (L₁[a]).interval (L₁[b]).interval)
    (h₂ : ∀ a b : Fin L₂.length, a ≠ b → R L₂[a] L₂[b] →
      Disjoint (L₂[a]).interval (L₂[b]).interval)
    (h₁₂ : ∀ a ∈ L₁, ∀ b ∈ L₂, R a b → Disjoint a.interval b.interval) :
    ∀ a b : Fin (L₁ ++ L₂).length, a ≠ b → R (L₁ ++ L₂)[a] (L₁ ++ L₂)[b] →
      Disjoint ((L₁ ++ L₂)[a]).interval ((L₁ ++ L₂)[b]).interval := by
  intro a b hab hR
  have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
  by_cases ha : a.1 < L₁.length
  · have haeq : (L₁ ++ L₂)[a] = L₁[a.1] := List.getElem_append_left ha
    by_cases hb : b.1 < L₁.length
    · have hbeq : (L₁ ++ L₂)[b] = L₁[b.1] := List.getElem_append_left hb
      rw [haeq, hbeq] at hR ⊢
      exact h₁ ⟨a.1, ha⟩ ⟨b.1, hb⟩ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))) hR
    · have hbeq : (L₁ ++ L₂)[b] = L₂[b.1 - L₁.length]'(by omega) :=
        List.getElem_append_right (by omega)
      rw [haeq, hbeq] at hR ⊢
      exact h₁₂ _ (List.getElem_mem ha) _ (List.getElem_mem (by omega)) hR
  · have haeq : (L₁ ++ L₂)[a] = L₂[a.1 - L₁.length]'(by omega) :=
      List.getElem_append_right (by omega)
    by_cases hb : b.1 < L₁.length
    · have hbeq : (L₁ ++ L₂)[b] = L₁[b.1] := List.getElem_append_left hb
      rw [haeq, hbeq] at hR ⊢
      exact (h₁₂ _ (List.getElem_mem hb) _ (List.getElem_mem (by omega)) (hRs _ _ hR)).symm
    · have hbeq : (L₁ ++ L₂)[b] = L₂[b.1 - L₁.length]'(by omega) :=
        List.getElem_append_right (by omega)
      rw [haeq, hbeq] at hR ⊢
      exact h₂ ⟨a.1 - L₁.length, by omega⟩ ⟨b.1 - L₁.length, by omega⟩
        (fun h => hab (Fin.ext (by
          have hval : a.1 - L₁.length = b.1 - L₁.length := congrArg Fin.val h
          omega))) hR

/-- Checking pairwise block disjointness on an explicit list via `List.Pairwise`. -/
theorem pairwise_of_listPairwise {M J : Type*} {R : Block M J → Block M J → Prop}
    (hRs : ∀ x y, R x y → R y x) {L : List (Block M J)}
    (hp : L.Pairwise fun x y => R x y → Disjoint x.interval y.interval) :
    ∀ a b : Fin L.length, a ≠ b → R L[a] L[b] → Disjoint (L[a]).interval (L[b]).interval := by
  intro a b hab hR
  rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp hp) a.1 b.1 a.isLt b.isLt hlt hR
  · exact ((List.pairwise_iff_getElem.mp hp) b.1 a.1 b.isLt a.isLt hgt (hRs _ _ hR)).symm

/-- Pack a list of `(job, duration)` pairs consecutively on machine `m` starting at time `t`. -/
noncomputable def packBlocks (m : M) : ℝ → List (J × ℝ) → List (Block M J)
  | _, [] => []
  | t, (j, d) :: rest =>
    if hd : 0 < d then
      ⟨m, j, t, t + d, by linarith⟩ :: packBlocks m (t + d) rest
    else
      packBlocks m t rest

theorem packBlocks_mem_props {m : M} {t : ℝ} {L : List (J × ℝ)} (hpos : ∀ p ∈ L, 0 < p.2) :
    ∀ b ∈ packBlocks m t L,
      b.machine = m ∧ t ≤ b.start ∧ b.stop ≤ t + (L.map Prod.snd).sum ∧
        ∃ d, (b.job, d) ∈ L ∧ b.stop - b.start = d := by
  induction L generalizing t with
  | nil => simp [packBlocks]
  | cons p tl ih =>
    have hp : 0 < p.2 := hpos p List.mem_cons_self
    have htl_pos : ∀ q ∈ tl, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have htl_nn : 0 ≤ (tl.map Prod.snd).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact (htl_pos q hq).le
    simp only [packBlocks, hp, ↓reduceDIte, List.mem_cons, List.map_cons, List.sum_cons]
    intro b hb
    rcases hb with rfl | hb'
    · exact ⟨rfl, le_rfl, by linarith, p.2, Or.inl rfl, by linarith⟩
    · obtain ⟨hm, hs, he, d, hd, hdur⟩ := ih htl_pos b hb'
      exact ⟨hm, by linarith, by linarith, d, Or.inr hd, hdur⟩

theorem packBlocks_disjoint {m : M} {t : ℝ} {L : List (J × ℝ)} (hpos : ∀ p ∈ L, 0 < p.2) :
    ∀ a b : Fin (packBlocks m t L).length, a ≠ b →
      Disjoint ((packBlocks m t L)[a]).interval ((packBlocks m t L)[b]).interval := by
  induction L generalizing t with
  | nil => intro a; exact Fin.elim0 a
  | cons p tl ih =>
    have hp : 0 < p.2 := hpos p List.mem_cons_self
    have htl_pos : ∀ q ∈ tl, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hcons : packBlocks m t (p :: tl) =
        ⟨m, p.1, t, t + p.2, by linarith⟩ :: packBlocks m (t + p.2) tl := by
      simp [packBlocks, hp]
    intro a b hab
    let b₀ : Block M J := ⟨m, p.1, t, t + p.2, by linarith⟩
    have hlen : (packBlocks m t (p :: tl)).length = (packBlocks m (t + p.2) tl).length + 1 := by
      rw [hcons, List.length_cons]
    let e : Fin (packBlocks m t (p :: tl)).length ≃
        Fin ((packBlocks m (t + p.2) tl).length + 1) := finCongr hlen
    have hget : ∀ k : Fin (packBlocks m t (p :: tl)).length,
        (packBlocks m t (p :: tl))[k] = (b₀ :: packBlocks m (t + p.2) tl)[e k] := by
      intro k
      simp [e, hcons, b₀]
    rw [hget a, hget b]
    have hab' : e a ≠ e b := fun h => hab (e.injective h)
    generalize e a = a' at hab' ⊢
    generalize e b = b' at hab' ⊢
    induction a' using Fin.cases with
    | zero =>
      induction b' using Fin.cases with
      | zero => exact absurd rfl hab'
      | succ b'' =>
        have hmem := List.getElem_mem b''.isLt
        have hstart := (packBlocks_mem_props htl_pos _ hmem).2.1
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ, Block.interval]
        rw [disjoint_Ico_iff b₀.start_lt_stop (packBlocks m (t + p.2) tl)[b''.1].start_lt_stop]
        exact Or.inl hstart
    | succ a'' =>
      induction b' using Fin.cases with
      | zero =>
        have hmem := List.getElem_mem a''.isLt
        have hstart := (packBlocks_mem_props htl_pos _ hmem).2.1
        simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ, Block.interval]
        rw [disjoint_Ico_iff (packBlocks m (t + p.2) tl)[a''.1].start_lt_stop b₀.start_lt_stop]
        exact Or.inr hstart
      | succ b'' =>
        simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ]
        exact ih htl_pos a'' b'' fun h => hab' (congrArg Fin.succ h)

theorem packBlocks_filter_job [DecidableEq J] {m : M} {t : ℝ} {L : List (J × ℝ)}
    (hpos : ∀ p ∈ L, 0 < p.2) (hnodup : (L.map Prod.fst).Nodup) (j : J) :
    (∀ d, (hd : (j, d) ∈ L) →
      ∃ s, (packBlocks m t L).filter (fun b => decide (b.job = j)) =
        [⟨m, j, s, s + d, by linarith [hpos (j, d) hd]⟩]) ∧
    ((∀ d, (j, d) ∉ L) →
      (packBlocks m t L).filter (fun b => decide (b.job = j)) = []) := by
  induction L generalizing t with
  | nil => simp [packBlocks]
  | cons p tl ih =>
    have hp : 0 < p.2 := hpos p List.mem_cons_self
    have htl_pos : ∀ q ∈ tl, 0 < q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hp_notin, htl_nodup⟩ := hnodup
    have hrec := ih htl_pos htl_nodup (t := t + p.2)
    simp only [packBlocks, hp, ↓reduceDIte, List.filter_cons]
    constructor
    · intro d hd
      rcases List.mem_cons.mp hd with heq | htl
      · cases heq
        have hnotin : ∀ d', (j, d') ∉ tl := fun d' hmem =>
          hp_notin (List.mem_map.mpr ⟨(j, d'), hmem, rfl⟩)
        simp only [decide_true, ↓reduceIte, hrec.2 hnotin]
        exact ⟨t, rfl⟩
      · have hne : p.1 ≠ j := fun h =>
          hp_notin (List.mem_map.mpr ⟨(j, d), htl, h.symm⟩)
        simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        exact hrec.1 d htl
    · intro hnone
      have hne : p.1 ≠ j := fun h => hnone p.2 (by rcases p with ⟨j', d'⟩; simp_all)
      simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact hrec.2 fun d' hmem => hnone d' (List.mem_cons_of_mem _ hmem)

end Schedule

end Papers.arxiv_2205_02351
