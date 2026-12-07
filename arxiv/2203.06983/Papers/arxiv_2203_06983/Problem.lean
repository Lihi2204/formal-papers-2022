module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Bold, Marc Goerigk, "A faster exact
   method for solving the robust multi-mode resource-constrained project scheduling problem",
   arXiv:2203.06983, https://arxiv.org/abs/2203.06983. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Problem Description: Robust MRCPSP

This module formalizes Section 2 (`\section{Problem description}`) of Matthew Bold and Marc
Goerigk, *A faster exact method for solving the robust multi-mode resource-constrained project
scheduling problem* (`arXiv:2203.06983`), under standard Lean axioms.

An instance `MRCPSPInstance` models a project with `n = numActivities` non-dummy activities
together with dummy source `0` and dummy sink `n + 1` (so `V = Fin (n + 2)`), positive mode counts
`numModes` with single-mode dummies, nominal durations `dBar` and maximum deviations `dHat`,
renewable resource usages `r` and availabilities `R`, non-renewable resource usages `r'` and
availabilities `R'`, an acyclic precedence digraph `E` in which every non-source activity is
reachable from the source and every non-sink activity reaches the sink, and a robustness budget
`gamma`.

We define mode selections `ModeSelection`, non-renewable feasibility `IsNonRenewableFeasible`,
the budgeted uncertainty set `uncertaintySet`, extended precedence networks `extNetwork`,
forbidden sets `IsForbiddenSet`, sufficient selections `IsSufficientSelection`, feasible schedules
`IsScheduleFeasible`, `makespan`, `worstCaseMakespan`, and the two-stage robust MRCPSP optimum
`robustMRCPSPOpt`, and establish:

1. **Extreme uncertainty regimes**: collapse of `uncertaintySet` and `worstCaseMakespan` to the
   nominal instance when `gamma = 0` (`uncertaintySet_zero`, `worstCaseMakespan_zero`) and to the
   full duration interval box when `numActivities ≤ gamma` (`uncertaintySet_ge_numActivities`,
   `worstCaseMakespan_ge_numActivities`).
2. **Earliest-start dynamic programming and longest paths**: the topological DP `earliestStart`
   produces the componentwise minimum feasible schedule, attains `makespan`
   (`makespan_eq_earliestStart`), and for nonnegative durations equals the maximum path duration
   from `source` to `sink` (`makespan_eq_isGreatest_path_sum`).
3. **Binary worst-case realization**: via fractional knapsack over unit weights,
   `worstCaseMakespan` is attained by a `{0, 1}` delay vector `ξ` with `∑ i, ξ i ≤ gamma`
   (`exists_binary_worstCase_realization`) and equals the maximum over `source → sink` paths `P`
   and delay subsets `D ⊆ P.tailVertices` of cardinality `≤ gamma`
   (`worstCaseMakespan_eq_max_path_binary`).
4. **Attainment of the two-stage robust optimum**: whenever at least one non-renewable feasible
   mode selection and sufficient selection exist, `robustMRCPSPOpt` is attained
   (`exists_optimal_robustMRCPSP`).

## Main declarations

- `MRCPSPInstance`, `MRCPSPInstance.source`, `MRCPSPInstance.sink`, `MRCPSPInstance.source_ne_sink`
- `ModeSelection`, `IsNonRenewableFeasible`, `uncertaintySet`
- `uncertaintySet_zero`, `uncertaintySet_ge_numActivities`
- `extNetwork`, `extNetwork_mono`, `IsForbiddenSet`, `IsSufficientSelection`
- `IsScheduleFeasible`, `makespan`, `worstCaseMakespan`, `robustMRCPSPOpt`
- `DirectedPath`, `DirectedPath.tailVertices`, `DirectedPath.head_mem_tailVertices_of_ne`,
  `earliestStart`, `makespan_eq_earliestStart`, `makespan_eq_isGreatest_path_sum`
- `worstCaseMakespan_eq_isGreatest_path_binary`, `worstCaseMakespan_eq_max_path_binary`,
  `exists_binary_worstCase_realization`
- `exists_optimal_robustMRCPSP`

## Source correspondence

- `paper.tex`, Section 2:
  - Project network, activities, modes, durations, and resources: `MRCPSPInstance`,
    `ModeSelection`, `IsNonRenewableFeasible`.
  - Budgeted uncertainty set `\U_m(\Gamma)` and extreme cases `\Gamma = 0` and `\Gamma = n`:
    `uncertaintySet`, `uncertaintySet_zero`, `uncertaintySet_ge_numActivities`.
  - Forbidden sets and sufficient selections: `extNetwork`, `IsForbiddenSet`,
    `IsSufficientSelection`.
  - Two-stage robust MRCPSP (Eqs. (1)–(4), `paper.tex:98-103`):
    `IsScheduleFeasible`, `makespan`, `worstCaseMakespan`, `robustMRCPSPOpt`.

## Formalization Notes

- `MRCPSPInstance` makes explicit standard MRCPSP conventions implicit in `paper.tex:82-104`:
  strictly positive nominal durations on non-dummy activities (`dBar_pos_nonDummy`, needed for
  transitivity-cut redundancy at `paper.tex:155`), single-mode zero-duration dummy source/sink
  with `r_source = r_sink = R` (required by Eqs. (13)–(14)) and `r'_source = r'_sink = 0`,
  source/sink reachability (`E_source_reach`, `E_reach_sink`), and integer budget `gamma : ℕ`.
  See `README.md#formalization-notes`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2203_06983

section InstanceAndModes

/-- An instance of the robust multi-mode resource-constrained project scheduling problem (MRCPSP)
with `numActivities` non-dummy activities, dummy source `0`, and dummy sink `numActivities + 1`. -/
@[ext]
structure MRCPSPInstance where
  /-- Number `n` of non-dummy project activities; total activity count is `n + 2`. -/
  numActivities : ℕ
  /-- Number of processing modes `|M_i|` available for each activity `i`. -/
  numModes : Fin (numActivities + 2) → ℕ
  /-- Every activity has at least one available processing mode. -/
  numModes_pos : ∀ i, 0 < numModes i
  /-- The dummy source activity has a unique mode. -/
  numModes_source : numModes 0 = 1
  /-- The dummy sink activity has a unique mode. -/
  numModes_sink : numModes (Fin.last (numActivities + 1)) = 1
  /-- Nominal activity durations `dBar i m`. -/
  dBar : ∀ i, Fin (numModes i) → ℝ
  /-- Maximum durational deviations `dHat i m`. -/
  dHat : ∀ i, Fin (numModes i) → ℝ
  /-- Nominal durations are nonnegative. -/
  dBar_nonneg : ∀ i m, 0 ≤ dBar i m
  /-- Maximum durational deviations are nonnegative. -/
  dHat_nonneg : ∀ i m, 0 ≤ dHat i m
  /-- Non-dummy activities have strictly positive nominal durations. -/
  dBar_pos_nonDummy :
    ∀ i, i ≠ 0 → i ≠ Fin.last (numActivities + 1) → ∀ m, 0 < dBar i m
  /-- The dummy source activity has zero nominal duration. -/
  dBar_source : ∀ m, dBar 0 m = 0
  /-- The dummy source activity has zero durational deviation. -/
  dHat_source : ∀ m, dHat 0 m = 0
  /-- The dummy sink activity has zero nominal duration. -/
  dBar_sink : ∀ m, dBar (Fin.last (numActivities + 1)) m = 0
  /-- The dummy sink activity has zero durational deviation. -/
  dHat_sink : ∀ m, dHat (Fin.last (numActivities + 1)) m = 0
  /-- Number of renewable resource types. -/
  numRenewable : ℕ
  /-- Renewable resource requirement `r i m k` of activity `i` in mode `m` for resource `k`. -/
  r : ∀ i, Fin (numModes i) → Fin numRenewable → ℝ
  /-- Per-period availability `R k` of renewable resource `k`. -/
  R : Fin numRenewable → ℝ
  /-- Renewable resource requirements are nonnegative. -/
  r_nonneg : ∀ i m k, 0 ≤ r i m k
  /-- Renewable resource availabilities are nonnegative. -/
  R_nonneg : ∀ k, 0 ≤ R k
  /-- The dummy source absorbs/supplies the full availability `R k` of each renewable resource. -/
  r_source : ∀ m k, r 0 m k = R k
  /-- The dummy sink absorbs/supplies the full availability `R k` of each renewable resource. -/
  r_sink : ∀ m k, r (Fin.last (numActivities + 1)) m k = R k
  /-- Number of non-renewable resource types. -/
  numNonRenewable : ℕ
  /-- Non-renewable resource requirement `r' i m k`. -/
  r' : ∀ i, Fin (numModes i) → Fin numNonRenewable → ℝ
  /-- Total horizon availability `R' k` of non-renewable resource `k`. -/
  R' : Fin numNonRenewable → ℝ
  /-- Non-renewable resource requirements are nonnegative. -/
  r'_nonneg : ∀ i m k, 0 ≤ r' i m k
  /-- Non-renewable resource availabilities are nonnegative. -/
  R'_nonneg : ∀ k, 0 ≤ R' k
  /-- The dummy source consumes zero non-renewable resources. -/
  r'_source : ∀ m k, r' 0 m k = 0
  /-- The dummy sink consumes zero non-renewable resources. -/
  r'_sink : ∀ m k, r' (Fin.last (numActivities + 1)) m k = 0
  /-- Original strict finish-to-start precedence network. -/
  E : Digraph (Fin (numActivities + 2))
  /-- The precedence network `E` is acyclic. -/
  E_acyclic : E.IsAcyclic
  /-- Every non-source activity is reachable along `E` from the dummy source `0`. -/
  E_source_reach : ∀ i, i ≠ 0 → TransGen E.Adj 0 i
  /-- Every non-sink activity reaches the dummy sink `n + 1` along `E`. -/
  E_reach_sink :
    ∀ i, i ≠ Fin.last (numActivities + 1) → TransGen E.Adj i (Fin.last (numActivities + 1))
  /-- Robustness budget parameter `Γ`. -/
  gamma : ℕ

namespace MRCPSPInstance

/-- The dummy source activity `0`. -/
@[expose] def source (inst : MRCPSPInstance) : Fin (inst.numActivities + 2) := 0

theorem source_def (inst : MRCPSPInstance) : inst.source = 0 := by rfl

/-- The dummy sink activity `n + 1`. -/
@[expose] def sink (inst : MRCPSPInstance) : Fin (inst.numActivities + 2) :=
  Fin.last (inst.numActivities + 1)

theorem sink_def (inst : MRCPSPInstance) : inst.sink = Fin.last (inst.numActivities + 1) := by rfl

/-- The dummy source and sink activities are distinct. -/
@[simp] theorem source_ne_sink (inst : MRCPSPInstance) : inst.source ≠ inst.sink := by
  intro h
  have hval := congrArg Fin.val h
  simp [source, sink] at hval

/-- The dummy sink and source activities are distinct. -/
@[simp] theorem sink_ne_source (inst : MRCPSPInstance) : inst.sink ≠ inst.source :=
  inst.source_ne_sink.symm

@[simp] theorem numModes_source_eq (inst : MRCPSPInstance) : inst.numModes inst.source = 1 :=
  inst.numModes_source
@[simp] theorem numModes_sink_eq (inst : MRCPSPInstance) : inst.numModes inst.sink = 1 :=
  inst.numModes_sink
@[simp] theorem dBar_source_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.source)) :
    inst.dBar inst.source m = 0 := inst.dBar_source m
@[simp] theorem dHat_source_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.source)) :
    inst.dHat inst.source m = 0 := inst.dHat_source m
@[simp] theorem dBar_sink_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.sink)) :
    inst.dBar inst.sink m = 0 := inst.dBar_sink m
@[simp] theorem dHat_sink_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.sink)) :
    inst.dHat inst.sink m = 0 := inst.dHat_sink m
@[simp] theorem r_source_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.source))
    (k : Fin inst.numRenewable) : inst.r inst.source m k = inst.R k := inst.r_source m k
@[simp] theorem r_sink_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.sink))
    (k : Fin inst.numRenewable) : inst.r inst.sink m k = inst.R k := inst.r_sink m k
@[simp] theorem r'_source_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.source))
    (k : Fin inst.numNonRenewable) : inst.r' inst.source m k = 0 := inst.r'_source m k
@[simp] theorem r'_sink_eq (inst : MRCPSPInstance) (m : Fin (inst.numModes inst.sink))
    (k : Fin inst.numNonRenewable) : inst.r' inst.sink m k = 0 := inst.r'_sink m k

/-- Every activity `i ≠ inst.source` is reachable in positive steps from `inst.source` in `E`. -/
theorem source_reach (inst : MRCPSPInstance) {i : Fin (inst.numActivities + 2)}
    (hi : i ≠ inst.source) : TransGen inst.E.Adj inst.source i := inst.E_source_reach i hi

/-- Every activity `i ≠ inst.sink` reaches `inst.sink` in positive steps in `E`. -/
theorem reach_sink (inst : MRCPSPInstance) {i : Fin (inst.numActivities + 2)}
    (hi : i ≠ inst.sink) : TransGen inst.E.Adj i inst.sink := inst.E_reach_sink i hi

/-- In any acyclic superdigraph `G` of `inst.E`, `inst.source` has no incoming arcs. -/
theorem isSource_of_le_of_isAcyclic (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic) :
    G.IsSource inst.source := by
  intro u hu
  by_cases hus : u = inst.source
  · subst hus; exact hG inst.source (.single hu)
  · exact hG inst.source ((TransGen.mono hEG _ _ (inst.source_reach hus)).tail hu)

/-- In any acyclic superdigraph `G` of `inst.E`, `inst.sink` has no outgoing arcs. -/
theorem isSink_of_le_of_isAcyclic (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic) :
    G.IsSink inst.sink := by
  intro w hw
  by_cases hws : w = inst.sink
  · subst hws; exact hG inst.sink (.single hw)
  · exact hG inst.sink (.head hw (TransGen.mono hEG _ _ (inst.reach_sink hws)))

end MRCPSPInstance

/-- A processing mode selection assigning one mode `m i ∈ Fin (inst.numModes i)` to each activity
`i`. -/
abbrev ModeSelection (inst : MRCPSPInstance) : Type :=
  ∀ i, Fin (inst.numModes i)

/-- A mode selection `m` is non-renewable feasible if the total project consumption of every
non-renewable resource `k` does not exceed its availability `R' k`. -/
def IsNonRenewableFeasible (inst : MRCPSPInstance) (m : ModeSelection inst) : Prop :=
  ∀ k, ∑ i, inst.r' i (m i) k ≤ inst.R' k

lemma isNonRenewableFeasible_def (inst : MRCPSPInstance) (m : ModeSelection inst) :
    IsNonRenewableFeasible inst m = (∀ k, ∑ i, inst.r' i (m i) k ≤ inst.R' k) := by rfl

@[grind =] theorem isNonRenewableFeasible_iff (inst : MRCPSPInstance)
    (m : ModeSelection inst) :
    IsNonRenewableFeasible inst m ↔ ∀ k, ∑ i, inst.r' i (m i) k ≤ inst.R' k := .rfl

end InstanceAndModes

section UncertaintySet

/-- The budgeted uncertainty set `U_m(Γ)` of activity duration vectors for mode selection `m`. -/
@[expose] def uncertaintySet (inst : MRCPSPInstance) (m : ModeSelection inst) :
    Set (Fin (inst.numActivities + 2) → ℝ) :=
  {d | ∃ ξ : Fin (inst.numActivities + 2) → ℝ,
    (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) ∧
    ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧
    ∀ i, d i = inst.dBar i (m i) + ξ i * inst.dHat i (m i)}

lemma uncertaintySet_def (inst : MRCPSPInstance) (m : ModeSelection inst) :
    uncertaintySet inst m =
      {d | ∃ ξ : Fin (inst.numActivities + 2) → ℝ,
        (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) ∧
        ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧
        ∀ i, d i = inst.dBar i (m i) + ξ i * inst.dHat i (m i)} := by rfl

@[grind =] theorem mem_uncertaintySet_iff (inst : MRCPSPInstance) (m : ModeSelection inst)
    (d : Fin (inst.numActivities + 2) → ℝ) :
    d ∈ uncertaintySet inst m ↔
      ∃ ξ : Fin (inst.numActivities + 2) → ℝ,
        (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) ∧
        ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧
        ∀ i, d i = inst.dBar i (m i) + ξ i * inst.dHat i (m i) := .rfl

/-- The nominal duration vector `dBar · (m ·)` always belongs to `uncertaintySet inst m`. -/
theorem dBar_mem_uncertaintySet (inst : MRCPSPInstance) (m : ModeSelection inst) :
    (fun i ↦ inst.dBar i (m i)) ∈ uncertaintySet inst m := by
  refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, fun i ↦ by simp⟩
  simp only [Pi.zero_apply, sum_const_zero]
  exact Nat.cast_nonneg _

/-- The budgeted uncertainty set `uncertaintySet inst m` is always nonempty. -/
theorem uncertaintySet_nonempty (inst : MRCPSPInstance) (m : ModeSelection inst) :
    (uncertaintySet inst m).Nonempty :=
  ⟨_, dBar_mem_uncertaintySet inst m⟩

/-- Every duration vector in `uncertaintySet inst m` lies in `[dBar, dBar + dHat]`. -/
theorem le_worstCase_of_mem_uncertaintySet (inst : MRCPSPInstance) (m : ModeSelection inst)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : d ∈ uncertaintySet inst m)
    (i : Fin (inst.numActivities + 2)) :
    inst.dBar i (m i) ≤ d i ∧ d i ≤ inst.dBar i (m i) + inst.dHat i (m i) := by
  obtain ⟨ξ, hξ01, -, hd_eq⟩ := hd
  rw [hd_eq i]
  have hdHat : 0 ≤ inst.dHat i (m i) := inst.dHat_nonneg i (m i)
  refine ⟨?_, ?_⟩
  · have hmul : 0 ≤ ξ i * inst.dHat i (m i) := mul_nonneg (hξ01 i).1 hdHat
    linarith
  · have hmul : ξ i * inst.dHat i (m i) ≤ 1 * inst.dHat i (m i) :=
      mul_le_mul_of_nonneg_right (hξ01 i).2 hdHat
    linarith

/-- Every duration vector in `uncertaintySet inst m` is componentwise nonnegative. -/
theorem nonneg_of_mem_uncertaintySet (inst : MRCPSPInstance) (m : ModeSelection inst)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : d ∈ uncertaintySet inst m)
    (i : Fin (inst.numActivities + 2)) : 0 ≤ d i :=
  (inst.dBar_nonneg i (m i)).trans (le_worstCase_of_mem_uncertaintySet inst m hd i).1

/-- Any duration vector in `uncertaintySet inst m` assigns `0` to the dummy source. -/
theorem mem_uncertaintySet_source_eq (inst : MRCPSPInstance) (m : ModeSelection inst)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : d ∈ uncertaintySet inst m) :
    d inst.source = 0 := by
  obtain ⟨ξ, -, -, hd_eq⟩ := hd
  rw [hd_eq inst.source, inst.dBar_source_eq, inst.dHat_source_eq]
  ring

/-- Any duration vector in `uncertaintySet inst m` assigns `0` to the dummy sink. -/
theorem mem_uncertaintySet_sink_eq (inst : MRCPSPInstance) (m : ModeSelection inst)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : d ∈ uncertaintySet inst m) :
    d inst.sink = 0 := by
  obtain ⟨ξ, -, -, hd_eq⟩ := hd
  rw [hd_eq inst.sink, inst.dBar_sink_eq, inst.dHat_sink_eq]
  ring

/-- When `gamma = 0`, `uncertaintySet inst m` collapses to the singleton nominal durations. -/
theorem uncertaintySet_zero (inst : MRCPSPInstance) (m : ModeSelection inst)
    (hγ : inst.gamma = 0) :
    uncertaintySet inst m = {fun i ↦ inst.dBar i (m i)} := by
  ext d
  constructor
  · rintro ⟨ξ, hξ01, hsum, hd_eq⟩
    rw [hγ, Nat.cast_zero] at hsum
    have hsum0 : ∑ i, ξ i = 0 := le_antisymm hsum (sum_nonneg fun i _ ↦ (hξ01 i).1)
    have hξ0 : ∀ i, ξ i = 0 := fun i ↦
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ (hξ01 j).1).mp hsum0 i (mem_univ i)
    ext i
    rw [hd_eq i, hξ0 i]
    ring
  · intro hd
    rw [Set.mem_singleton_iff] at hd
    subst hd
    exact dBar_mem_uncertaintySet inst m

/-- When `inst.numActivities ≤ inst.gamma`, `uncertaintySet inst m` collapses to the full interval
box `[dBar, dBar + dHat]`, because the dummy source and sink have zero deviation. -/
theorem uncertaintySet_ge_numActivities (inst : MRCPSPInstance) (m : ModeSelection inst)
    (hγ : inst.numActivities ≤ inst.gamma) :
    uncertaintySet inst m =
      {d | ∀ i, inst.dBar i (m i) ≤ d i ∧ d i ≤ inst.dBar i (m i) + inst.dHat i (m i)} := by
  ext d
  constructor
  · intro hd i
    exact le_worstCase_of_mem_uncertaintySet inst m hd i
  · intro hbox
    classical
    let ξ : Fin (inst.numActivities + 2) → ℝ := fun i ↦
      if i = inst.source ∨ i = inst.sink then 0
      else if inst.dHat i (m i) = 0 then 0
      else (d i - inst.dBar i (m i)) / inst.dHat i (m i)
    refine ⟨ξ, ?_, ?_, ?_⟩
    · intro i
      dsimp only [ξ]
      split_ifs with hdom hdHat0
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · have hdHat_pos : 0 < inst.dHat i (m i) :=
          lt_of_le_of_ne (inst.dHat_nonneg i (m i)) (Ne.symm hdHat0)
        have hi := hbox i
        refine ⟨div_nonneg (by linarith) hdHat_pos.le, ?_⟩
        rw [div_le_one hdHat_pos]
        linarith
    · let nonDummy : Finset (Fin (inst.numActivities + 2)) :=
        (univ.erase inst.source).erase inst.sink
      have hcard : nonDummy.card = inst.numActivities := by
        have hsink_mem : inst.sink ∈ univ.erase inst.source :=
          mem_erase.mpr ⟨inst.sink_ne_source, mem_univ _⟩
        rw [card_erase_of_mem hsink_mem, card_erase_of_mem (mem_univ _), card_fin]
        omega
      have hle_ind : ∀ i, ξ i ≤ if i ∈ nonDummy then (1 : ℝ) else 0 := by
        intro i
        dsimp only [ξ, nonDummy]
        by_cases hdom : i = inst.source ∨ i = inst.sink
        · have hnot : i ∉ (univ.erase inst.source).erase inst.sink := by
            rcases hdom with rfl | rfl <;> simp
          simp [hdom, hnot]
        · have hmem : i ∈ (univ.erase inst.source).erase inst.sink := by
            push Not at hdom
            simp [mem_erase, hdom.1, hdom.2]
          simp only [hdom, ite_false, hmem, ite_true]
          split_ifs with hdHat0
          · exact zero_le_one
          · have hdHat_pos : 0 < inst.dHat i (m i) :=
              lt_of_le_of_ne (inst.dHat_nonneg i (m i)) (Ne.symm hdHat0)
            have hi := hbox i
            rw [div_le_one hdHat_pos]
            linarith
      calc
        ∑ i, ξ i ≤ ∑ i, if i ∈ nonDummy then (1 : ℝ) else 0 :=
          sum_le_sum fun i _ ↦ hle_ind i
        _ = (nonDummy.card : ℝ) := by simp
        _ = (inst.numActivities : ℝ) := by rw [hcard]
        _ ≤ (inst.gamma : ℝ) := by exact_mod_cast hγ
    · intro i
      dsimp only [ξ]
      split_ifs with hdom hdHat0
      · rcases hdom with rfl | rfl
        · have hi := hbox inst.source
          rw [inst.dHat_source_eq] at hi ⊢
          linarith
        · have hi := hbox inst.sink
          rw [inst.dHat_sink_eq] at hi ⊢
          linarith
      · have hi := hbox i
        rw [hdHat0] at hi ⊢
        linarith
      · rw [div_mul_cancel₀ _ hdHat0]
        ring

end UncertaintySet

section SufficientSelection

/-- The extended precedence network `G(V, E ∪ X)` obtained by adjoining extra arcs `X` to
`inst.E`. -/
@[expose] def extNetwork (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    Digraph (Fin (inst.numActivities + 2)) :=
  inst.E ⊔ ⟨fun i j ↦ (i, j) ∈ X⟩

lemma extNetwork_def (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    extNetwork inst X = inst.E ⊔ ⟨fun i j ↦ (i, j) ∈ X⟩ := by rfl

@[simp, grind =] theorem extNetwork_adj (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (i j : Fin (inst.numActivities + 2)) :
    (extNetwork inst X).Adj i j ↔ inst.E.Adj i j ∨ (i, j) ∈ X := .rfl

/-- The base precedence network `inst.E` is a spanning subdigraph of `extNetwork inst X`. -/
theorem le_extNetwork (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    inst.E ≤ extNetwork inst X :=
  le_sup_left (a := inst.E)

/-- Extending by the empty arc set recovers `inst.E`. -/
@[simp] theorem extNetwork_empty (inst : MRCPSPInstance) :
    extNetwork inst ∅ = inst.E := by
  rw [extNetwork_def inst ∅]
  ext i j
  simp

/-- Extending by a larger arc set yields a superdigraph. -/
theorem extNetwork_mono (inst : MRCPSPInstance)
    {X₁ X₂ : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : X₁ ⊆ X₂) : extNetwork inst X₁ ≤ extNetwork inst X₂ :=
  fun _ _ ↦ Or.imp_right fun h ↦ hX h

/-- A subset `F` of activities is a forbidden set in digraph `G` under mode selection `m` if no
two members of `F` are precedence-related in `G` and their combined usage exceeds `R k` for some
renewable resource `k`. -/
@[expose] def IsForbiddenSet (inst : MRCPSPInstance) (m : ModeSelection inst)
    (G : Digraph (Fin (inst.numActivities + 2)))
    (F : Finset (Fin (inst.numActivities + 2))) : Prop :=
  (∀ i ∈ F, ∀ j ∈ F, ¬ TransGen G.Adj i j) ∧
    ∃ k, inst.R k < ∑ i ∈ F, inst.r i (m i) k

lemma isForbiddenSet_def (inst : MRCPSPInstance) (m : ModeSelection inst)
    (G : Digraph (Fin (inst.numActivities + 2)))
    (F : Finset (Fin (inst.numActivities + 2))) :
    IsForbiddenSet inst m G F =
      ((∀ i ∈ F, ∀ j ∈ F, ¬ TransGen G.Adj i j) ∧
        ∃ k, inst.R k < ∑ i ∈ F, inst.r i (m i) k) := by rfl

@[grind =] theorem isForbiddenSet_iff (inst : MRCPSPInstance) (m : ModeSelection inst)
    (G : Digraph (Fin (inst.numActivities + 2)))
    (F : Finset (Fin (inst.numActivities + 2))) :
    IsForbiddenSet inst m G F ↔
      (∀ i ∈ F, ∀ j ∈ F, ¬ TransGen G.Adj i j) ∧
        ∃ k, inst.R k < ∑ i ∈ F, inst.r i (m i) k := .rfl

/-- The empty activity set is never a forbidden set. -/
@[simp] theorem not_isForbiddenSet_empty (inst : MRCPSPInstance) (m : ModeSelection inst)
    (G : Digraph (Fin (inst.numActivities + 2))) :
    ¬ IsForbiddenSet inst m G ∅ := by
  rintro ⟨-, k, hk⟩
  simp only [sum_empty] at hk
  exact (inst.R_nonneg k).not_gt hk

/-- Forbidden sets are downward closed with respect to adding arcs (`G₁ ≤ G₂`). -/
theorem IsForbiddenSet.anti {inst : MRCPSPInstance} {m : ModeSelection inst}
    {G₁ G₂ : Digraph (Fin (inst.numActivities + 2))} (hle : G₁ ≤ G₂)
    {F : Finset (Fin (inst.numActivities + 2))} (hF : IsForbiddenSet inst m G₂ F) :
    IsForbiddenSet inst m G₁ F :=
  ⟨fun i hi j hj htr ↦ hF.1 i hi j hj (TransGen.mono hle _ _ htr), hF.2⟩

/-- In any superdigraph `G` of `inst.E`, a forbidden set cannot contain `inst.source`. -/
theorem IsForbiddenSet.source_notMem {inst : MRCPSPInstance} {m : ModeSelection inst}
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G)
    {F : Finset (Fin (inst.numActivities + 2))} (hF : IsForbiddenSet inst m G F) :
    inst.source ∉ F := by
  intro hsrc
  have hsub : F ⊆ {inst.source} := by
    intro j hj
    rw [mem_singleton]
    by_contra hne
    exact hF.1 inst.source hsrc j hj (TransGen.mono hEG _ _ (inst.source_reach hne))
  obtain ⟨k, hk⟩ := hF.2
  have hle : ∑ i ∈ F, inst.r i (m i) k ≤ ∑ i ∈ ({inst.source} : Finset _), inst.r i (m i) k :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ inst.r_nonneg i (m i) k
  rw [sum_singleton, inst.r_source_eq] at hle
  exact hle.not_gt hk

/-- In any superdigraph `G` of `inst.E`, a forbidden set cannot contain `inst.sink`. -/
theorem IsForbiddenSet.sink_notMem {inst : MRCPSPInstance} {m : ModeSelection inst}
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G)
    {F : Finset (Fin (inst.numActivities + 2))} (hF : IsForbiddenSet inst m G F) :
    inst.sink ∉ F := by
  intro hsink
  have hsub : F ⊆ {inst.sink} := by
    intro i hi
    rw [mem_singleton]
    by_contra hne
    exact hF.1 i hi inst.sink hsink (TransGen.mono hEG _ _ (inst.reach_sink hne))
  obtain ⟨k, hk⟩ := hF.2
  have hle : ∑ i ∈ F, inst.r i (m i) k ≤ ∑ i ∈ ({inst.sink} : Finset _), inst.r i (m i) k :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ inst.r_nonneg i (m i) k
  rw [sum_singleton, inst.r_sink_eq] at hle
  exact hle.not_gt hk

/-- A set of additional precedence arcs `X ⊆ V² \ E` is a sufficient selection for mode selection
`m` if `extNetwork inst X` is acyclic and contains no forbidden sets. -/
def IsSufficientSelection (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) : Prop :=
  (∀ p ∈ X, ¬ inst.E.Adj p.1 p.2) ∧
    (extNetwork inst X).IsAcyclic ∧
    ∀ F, ¬ IsForbiddenSet inst m (extNetwork inst X) F

lemma isSufficientSelection_def (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    IsSufficientSelection inst m X =
      ((∀ p ∈ X, ¬ inst.E.Adj p.1 p.2) ∧
        (extNetwork inst X).IsAcyclic ∧
        ∀ F, ¬ IsForbiddenSet inst m (extNetwork inst X) F) := by rfl

@[grind =] theorem isSufficientSelection_iff (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    IsSufficientSelection inst m X ↔
      (∀ p ∈ X, ¬ inst.E.Adj p.1 p.2) ∧
        (extNetwork inst X).IsAcyclic ∧
        ∀ F, ¬ IsForbiddenSet inst m (extNetwork inst X) F := .rfl

theorem IsSufficientSelection.disjoint_E {inst : MRCPSPInstance} {m : ModeSelection inst}
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X) :
    ∀ p ∈ X, ¬ inst.E.Adj p.1 p.2 := hX.1

theorem IsSufficientSelection.isAcyclic {inst : MRCPSPInstance} {m : ModeSelection inst}
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X) :
    (extNetwork inst X).IsAcyclic := hX.2.1

theorem IsSufficientSelection.not_isForbiddenSet {inst : MRCPSPInstance} {m : ModeSelection inst}
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hX : IsSufficientSelection inst m X) (F : Finset (Fin (inst.numActivities + 2))) :
    ¬ IsForbiddenSet inst m (extNetwork inst X) F := hX.2.2 F

end SufficientSelection

section ScheduleAndObjective

/-- A start-time schedule `S` is feasible for extended arc set `X` and realized durations `d` if
`S inst.source = 0`, all precedences `(i, j) ∈ E ∪ X` satisfy `S j - S i ≥ d i`, and all start
times are nonnegative. -/
@[expose] def IsScheduleFeasible (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (d S : Fin (inst.numActivities + 2) → ℝ) : Prop :=
  S inst.source = 0 ∧
    (∀ p : Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2),
      (extNetwork inst X).Adj p.1 p.2 → d p.1 ≤ S p.2 - S p.1) ∧
    (∀ i, 0 ≤ S i)

lemma isScheduleFeasible_def (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (d S : Fin (inst.numActivities + 2) → ℝ) :
    IsScheduleFeasible inst X d S =
      (S inst.source = 0 ∧
        (∀ p : Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2),
          (extNetwork inst X).Adj p.1 p.2 → d p.1 ≤ S p.2 - S p.1) ∧
        (∀ i, 0 ≤ S i)) := by rfl

@[grind =] theorem isScheduleFeasible_iff (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (d S : Fin (inst.numActivities + 2) → ℝ) :
    IsScheduleFeasible inst X d S ↔
      S inst.source = 0 ∧
        (∀ p : Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2),
          (extNetwork inst X).Adj p.1 p.2 → d p.1 ≤ S p.2 - S p.1) ∧
        (∀ i, 0 ≤ S i) := .rfl

/-- The minimum makespan `S (n + 1)` over all feasible schedules `S` for precedence extension `X`
and durations `d`. -/
noncomputable def makespan (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (d : Fin (inst.numActivities + 2) → ℝ) : ℝ :=
  sInf {t : ℝ | ∃ S, IsScheduleFeasible inst X d S ∧ S inst.sink = t}

lemma makespan_def (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (d : Fin (inst.numActivities + 2) → ℝ) :
    makespan inst X d = sInf {t : ℝ | ∃ S, IsScheduleFeasible inst X d S ∧ S inst.sink = t} := by
  rfl

/-- The makespan is always nonnegative. -/
theorem makespan_nonneg (inst : MRCPSPInstance)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)))
    (d : Fin (inst.numActivities + 2) → ℝ) : 0 ≤ makespan inst X d := by
  apply Real.sInf_nonneg
  rintro t ⟨S, hS, rfl⟩
  exact hS.2.2 inst.sink

/-- Any feasible schedule `S` gives an upper bound `makespan inst X d ≤ S inst.sink`. -/
theorem makespan_le_of_isScheduleFeasible {inst : MRCPSPInstance}
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    {d S : Fin (inst.numActivities + 2) → ℝ} (hS : IsScheduleFeasible inst X d S) :
    makespan inst X d ≤ S inst.sink := by
  apply csInf_le
  · exact ⟨0, fun t ⟨S', hS', ht⟩ ↦ ht ▸ hS'.2.2 inst.sink⟩
  · exact ⟨S, hS, rfl⟩

/-- The worst-case makespan over the budgeted uncertainty set `U_m(Γ)` for mode selection `m` and
precedence extension `X`. -/
noncomputable def worstCaseMakespan (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) : ℝ :=
  sSup (makespan inst X '' uncertaintySet inst m)

lemma worstCaseMakespan_def (inst : MRCPSPInstance) (m : ModeSelection inst)
    (X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :
    worstCaseMakespan inst m X = sSup (makespan inst X '' uncertaintySet inst m) := by rfl

/-- The optimal objective value of the two-stage adjustable robust MRCPSP. -/
noncomputable def robustMRCPSPOpt (inst : MRCPSPInstance) : ℝ :=
  sInf {t : ℝ | ∃ m X,
    IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X ∧
      worstCaseMakespan inst m X = t}

lemma robustMRCPSPOpt_def (inst : MRCPSPInstance) :
    robustMRCPSPOpt inst =
      sInf {t : ℝ | ∃ m X,
        IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X ∧
          worstCaseMakespan inst m X = t} := by rfl

end ScheduleAndObjective

section PathsAndEarliestStart

/-- A simple directed path from `u` to `v` in a digraph `G`, stored as its vertex list. -/
@[ext]
structure DirectedPath {V : Type*} (G : Digraph V) (u v : V) where
  /-- Ordered sequence of vertices along the path, from `u` to `v`. -/
  vertices : List V
  /-- A directed path contains at least one vertex. -/
  nonempty : vertices ≠ []
  /-- The path starts at `u`. -/
  head_eq : vertices.head nonempty = u
  /-- The path ends at `v`. -/
  getLast_eq : vertices.getLast nonempty = v
  /-- Consecutive vertices are joined by arcs of `G`. -/
  isChain : vertices.IsChain G.Adj
  /-- No vertex is visited more than once. -/
  nodup : vertices.Nodup

namespace DirectedPath

/-- The finset of arc-tail vertices `vertices.dropLast` traversed along a path `P`. -/
@[expose] def tailVertices {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) : Finset V :=
  P.vertices.dropLast.toFinset

lemma tailVertices_def {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) :
    P.tailVertices = P.vertices.dropLast.toFinset := by rfl

/-- The trivial zero-length directed path at vertex `u`. -/
@[expose] def nil {V : Type*} (G : Digraph V) (u : V) : DirectedPath G u u where
  vertices := [u]
  nonempty := List.cons_ne_nil u []
  head_eq := rfl
  getLast_eq := rfl
  isChain := List.isChain_singleton u
  nodup := List.nodup_singleton u

@[simp] theorem tailVertices_nil {V : Type*} [DecidableEq V] (G : Digraph V) (u : V) :
    (nil G u).tailVertices = ∅ := by rfl

/-- Extend a directed path `P` from `u` to `v` by an arc `G.Adj v w` to a new vertex `w`. -/
def snoc {V : Type*} {G : Digraph V} {u v : V} (P : DirectedPath G u v) (w : V)
    (hvw : G.Adj v w) (hw : w ∉ P.vertices) : DirectedPath G u w where
  vertices := P.vertices ++ [w]
  nonempty := List.append_ne_nil_of_right_ne_nil P.vertices (List.cons_ne_nil w [])
  head_eq := by
    rw [List.head_append_of_ne_nil P.nonempty]
    exact P.head_eq
  getLast_eq := List.getLast_concat
  isChain := by
    rw [List.isChain_append]
    refine ⟨P.isChain, List.isChain_singleton w, fun a ha b hb ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast P.nonempty, Option.mem_some_iff] at ha
    rw [List.head?_singleton, Option.mem_some_iff] at hb
    rw [← ha, ← hb, P.getLast_eq]
    exact hvw
  nodup := by
    rw [List.nodup_append]
    refine ⟨P.nodup, List.nodup_singleton w, fun x hx y hy hxy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hxy hy
    exact hw hx

@[simp] theorem vertices_snoc {V : Type*} {G : Digraph V} {u v : V} (P : DirectedPath G u v)
    (w : V) (hvw : G.Adj v w) (hw : w ∉ P.vertices) :
    (P.snoc w hvw hw).vertices = P.vertices ++ [w] := by rfl

@[simp] theorem tailVertices_snoc {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) (w : V) (hvw : G.Adj v w) (hw : w ∉ P.vertices) :
    (P.snoc w hvw hw).tailVertices = insert v P.tailVertices := by
  ext x
  rw [tailVertices, vertices_snoc, List.dropLast_concat, List.mem_toFinset, mem_insert,
    tailVertices, List.mem_toFinset]
  have hsplit : P.vertices = P.vertices.dropLast ++ [v] := by
    conv_lhs => rw [← List.dropLast_append_getLast P.nonempty]
    rw [P.getLast_eq]
  conv_lhs => rw [hsplit, List.mem_append, List.mem_singleton]
  tauto

/-- The target vertex `v` never belongs to the tail vertex set `P.tailVertices`. -/
theorem target_notMem_tailVertices {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) : v ∉ P.tailVertices := by
  rw [tailVertices, List.mem_toFinset]
  have hnd : (P.vertices.dropLast ++ [v]).Nodup := by
    have hsplit : P.vertices.dropLast ++ [v] = P.vertices := by
      conv_rhs => rw [← List.dropLast_append_getLast P.nonempty]
      rw [P.getLast_eq]
    rw [hsplit]
    exact P.nodup
  rw [List.nodup_append] at hnd
  intro hv
  exact hnd.2.2 v hv v (List.mem_singleton_self v) rfl

/-- When `u ≠ v`, the start vertex `u` belongs to `P.tailVertices`. -/
theorem head_mem_tailVertices_of_ne {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) (huv : u ≠ v) : u ∈ P.tailVertices := by
  rw [tailVertices, List.mem_toFinset]
  have hmem : u ∈ P.vertices.dropLast ++ [v] := by
    have hhead : P.vertices.head P.nonempty ∈ P.vertices := List.head_mem P.nonempty
    have hsplit : P.vertices.dropLast ++ [v] = P.vertices := by
      conv_rhs => rw [← List.dropLast_append_getLast P.nonempty]
      rw [P.getLast_eq]
    rw [P.head_eq, ← hsplit] at hhead
    exact hhead
  rcases List.mem_append.mp hmem with hu | hu
  · exact hu
  · rw [List.mem_singleton] at hu
    exact (huv hu).elim

/-- On a finite vertex type `V`, there are only finitely many simple directed paths from `u` to
`v`. -/
instance instFinite {V : Type*} [Finite V] (G : Digraph V) (u v : V) :
    Finite (DirectedPath G u v) := by
  let _ : Fintype V := Fintype.ofFinite V
  let enc : DirectedPath G u v → Fin (Fintype.card V + 1) → Option V :=
    fun P j ↦ P.vertices[j.1]?
  refine Finite.of_injective enc fun P₁ P₂ h ↦ ?_
  apply DirectedPath.ext
  apply List.ext_getElem?
  intro n
  by_cases hn : n < Fintype.card V + 1
  · exact congrFun h ⟨n, hn⟩
  · have h₁ : P₁.vertices.length ≤ n := P₁.nodup.length_le_card.trans (by omega)
    have h₂ : P₂.vertices.length ≤ n := P₂.nodup.length_le_card.trans (by omega)
    rw [List.getElem?_eq_none h₁, List.getElem?_eq_none h₂]

private theorem reflTransGen_of_mem_isChain {V : Type*} {G : Digraph V} :
    ∀ {l : List V}, l.IsChain G.Adj → ∀ {x y : V}, x ∈ l → l.getLast? = some y →
      ReflTransGen G.Adj x y
  | [], _, _, _, hx, _ => by simp at hx
  | [a], _, x, y, hx, hy => by
    simp only [List.mem_singleton] at hx
    simp only [List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy
    exact .refl
  | a :: b :: rest, hc, x, y, hx, hy => by
    have hbc : (b :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hc).1
    have hlast : (b :: rest).getLast? = some y := by simpa using hy
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact .head hab (reflTransGen_of_mem_isChain hbc List.mem_cons_self hlast)
    · exact reflTransGen_of_mem_isChain hbc hx' hlast

/-- Any vertex visited by a `DirectedPath G u v` reaches its endpoint `v` in `G`. -/
theorem reflTransGen_to_target {V : Type*} {G : Digraph V} {u v x : V}
    (P : DirectedPath G u v) (hx : x ∈ P.vertices) : ReflTransGen G.Adj x v := by
  refine reflTransGen_of_mem_isChain P.isChain hx ?_
  rw [List.getLast?_eq_some_getLast P.nonempty, P.getLast_eq]

private theorem sum_dropLast_le_of_chain {V : Type*} [DecidableEq V] {G : Digraph V}
    {d S : V → ℝ} (hS : ∀ x y, G.Adj x y → d x ≤ S y - S x) :
    ∀ (l : List V) (hne : l ≠ []), l.IsChain G.Adj → l.Nodup →
      ∑ i ∈ l.dropLast.toFinset, d i ≤ S (l.getLast hne) - S (l.head hne) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro hne; exact (hne rfl).elim
  | append_singleton l' w ih =>
    intro hne hchain hnd
    rcases eq_or_ne l' [] with rfl | hl'
    · simp
    · have hchain_app := List.isChain_append.mp hchain
      have hnd_app := List.nodup_append.mp hnd
      have ih' := ih hl' hchain_app.1 hnd_app.1
      let v := l'.getLast hl'
      have hvw : G.Adj v w := by
        refine hchain_app.2.2 v ?_ w ?_
        · rw [List.getLast?_eq_some_getLast hl']
          exact Option.mem_some_iff.mpr rfl
        · exact Option.mem_some_iff.mpr rfl
      have hv_not : v ∉ l'.dropLast.toFinset := by
        rw [List.mem_toFinset]
        have hnd' : (l'.dropLast ++ [v]).Nodup := by
          rw [List.dropLast_append_getLast hl']
          exact hnd_app.1
        rw [List.nodup_append] at hnd'
        intro hv
        exact hnd'.2.2 v hv v (List.mem_singleton_self v) rfl
      have hdrop : (l' ++ [w]).dropLast.toFinset = insert v l'.dropLast.toFinset := by
        rw [List.dropLast_concat]
        conv_lhs => rw [← List.dropLast_append_getLast hl']
        ext x
        simp [v]
      have hhead : (l' ++ [w]).head hne = l'.head hl' :=
        List.head_append_of_ne_nil hl'
      have hlast : (l' ++ [w]).getLast hne = w := List.getLast_concat
      rw [hdrop, sum_insert hv_not, hhead, hlast]
      have hvw_le := hS v w hvw
      linarith

/-- Telescoping lower bound along a `DirectedPath`: for any difference-constraint potential `S`,
the path duration `∑ i ∈ P.tailVertices, d i` is at most `S v - S u`. -/
theorem sum_tailVertices_le {V : Type*} [DecidableEq V] {G : Digraph V} {u v : V}
    (P : DirectedPath G u v) {d S : V → ℝ}
    (hS : ∀ x y, G.Adj x y → d x ≤ S y - S x) :
    ∑ i ∈ P.tailVertices, d i ≤ S v - S u := by
  have h := sum_dropLast_le_of_chain hS P.vertices P.nonempty P.isChain P.nodup
  rwa [P.getLast_eq, P.head_eq] at h

/-- Existence of a simple directed path between any two reachable vertices in an acyclic
digraph. -/
theorem exists_of_reflTransGen {V : Type*} {G : Digraph V} (hG : G.IsAcyclic) {u v : V}
    (huv : ReflTransGen G.Adj u v) : Nonempty (DirectedPath G u v) := by
  induction huv with
  | refl => exact ⟨nil G u⟩
  | @tail x y _ hxy ih =>
    obtain ⟨P⟩ := ih
    have hy_not : y ∉ P.vertices := by
      intro hy
      have hyx : ReflTransGen G.Adj y x := P.reflTransGen_to_target hy
      exact hG y (.tail' hyx hxy)
    exact ⟨P.snoc y hxy hy_not⟩

end DirectedPath

/-- Transitive reachability in an acyclic digraph on a finite vertex set is well-founded. -/
lemma transGen_wf {V : Type*} [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    WellFounded (TransGen G.Adj) := by
  have : IsTrans V (TransGen G.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : Std.Irrefl (TransGen G.Adj) := ⟨hG⟩
  exact Finite.wellFounded_of_trans_of_irrefl (TransGen G.Adj)

/-- Dynamic-programming earliest start time `earliestStart` in an acyclic extended network `G`
under duration vector `d`. -/
noncomputable def earliestStart (inst : MRCPSPInstance)
    (G : Digraph (Fin (inst.numActivities + 2))) (hG : G.IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ)
    (v : Fin (inst.numActivities + 2)) : ℝ := by
  classical
  exact (transGen_wf hG).fix
    (fun w rec ↦
      if w = inst.source then 0
      else
        (insert (0 : ℝ) (univ.attach.image fun u ↦
          if h : G.Adj u.1 w then rec u.1 (.single h) + d u.1 else 0)).max'
          (insert_nonempty _ _))
    v

@[simp] theorem earliestStart_source (inst : MRCPSPInstance)
    (G : Digraph (Fin (inst.numActivities + 2))) (hG : G.IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) :
    earliestStart inst G hG d inst.source = 0 := by
  classical
  unfold earliestStart
  rw [WellFounded.fix_eq]
  simp

private lemma earliestStart_eq_max'_of_ne (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hG : G.IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) {v : Fin (inst.numActivities + 2)}
    (hv : v ≠ inst.source) :
    ∃ S : Finset ℝ, ∃ hne : S.Nonempty,
      earliestStart inst G hG d v = S.max' hne ∧
      (0 : ℝ) ∈ S ∧
      (∀ u, G.Adj u v → earliestStart inst G hG d u + d u ∈ S) ∧
      (∀ x ∈ S, x = 0 ∨ ∃ u, G.Adj u v ∧ x = earliestStart inst G hG d u + d u) := by
  classical
  let S : Finset ℝ := insert (0 : ℝ) (univ.attach.image fun u ↦
    if h : G.Adj u.1 v then earliestStart inst G hG d u.1 + d u.1 else 0)
  have hS_ne : S.Nonempty := insert_nonempty _ _
  refine ⟨S, hS_ne, ?_, mem_insert_self _ _, ?_, ?_⟩
  · unfold earliestStart
    conv_lhs => rw [WellFounded.fix_eq]
    rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim]
    congr 1
  · intro u huv
    refine mem_insert_of_mem (mem_image.mpr ⟨⟨u, mem_univ u⟩, mem_attach _ _, ?_⟩)
    simp [huv]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact .inl rfl
    · obtain ⟨⟨u, -⟩, -, rfl⟩ := mem_image.mp hx'
      by_cases huv : G.Adj u v
      · exact .inr ⟨u, huv, by simp [huv]⟩
      · exact .inl (by simp [huv])

/-- Every vertex has nonnegative earliest start time. -/
theorem earliestStart_nonneg (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hG : G.IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) (v : Fin (inst.numActivities + 2)) :
    0 ≤ earliestStart inst G hG d v := by
  by_cases hv : v = inst.source
  · subst hv
    simp
  · obtain ⟨S, hne, hmax, h0, -, -⟩ := earliestStart_eq_max'_of_ne inst hG d hv
    rw [hmax]
    exact le_max' S 0 h0

/-- Earliest start times satisfy every precedence inequality of `G` when `inst.E ≤ G`. -/
theorem earliestStart_adj_le (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) {u v : Fin (inst.numActivities + 2)}
    (huv : G.Adj u v) :
    earliestStart inst G hG d u + d u ≤ earliestStart inst G hG d v := by
  have hv : v ≠ inst.source := by
    rintro rfl
    exact inst.isSource_of_le_of_isAcyclic hEG hG u huv
  obtain ⟨S, hne, hmax, -, hmem, -⟩ := earliestStart_eq_max'_of_ne inst hG d hv
  rw [hmax]
  exact le_max' S _ (hmem u huv)

/-- For any acyclic extension `X`, `earliestStart` defines a feasible schedule. -/
theorem isScheduleFeasible_earliestStart (inst : MRCPSPInstance)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) :
    IsScheduleFeasible inst X d (earliestStart inst (extNetwork inst X) hacyc d) := by
  refine ⟨earliestStart_source inst _ hacyc d, fun p hp ↦ ?_,
    earliestStart_nonneg inst hacyc d⟩
  have hle := earliestStart_adj_le inst (le_extNetwork inst X) hacyc d hp
  linarith

/-- `earliestStart` is componentwise minimal among all feasible schedules. -/
theorem earliestStart_le_of_isScheduleFeasible {inst : MRCPSPInstance}
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    {d S : Fin (inst.numActivities + 2) → ℝ} (hS : IsScheduleFeasible inst X d S)
    (v : Fin (inst.numActivities + 2)) :
    earliestStart inst (extNetwork inst X) hacyc d v ≤ S v := by
  induction v using (transGen_wf hacyc).induction with
  | h v ih =>
    by_cases hv : v = inst.source
    · subst hv
      rw [earliestStart_source, hS.1]
    · obtain ⟨T, hne, hmax, -, -, hcase⟩ := earliestStart_eq_max'_of_ne inst hacyc d hv
      rw [hmax]
      refine max'_le T hne (S v) fun x hx ↦ ?_
      rcases hcase x hx with rfl | ⟨u, huv, rfl⟩
      · exact hS.2.2 v
      · have ihu := ih u (.single huv)
        have hdiff := hS.2.1 (u, v) huv
        linarith

/-- **DP attainment theorem**: for any acyclic precedence extension `X`, `makespan inst X d`
equals `earliestStart inst (extNetwork inst X) hacyc d inst.sink` and is attained by
`earliestStart`. -/
theorem makespan_eq_earliestStart (inst : MRCPSPInstance)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) :
    makespan inst X d = earliestStart inst (extNetwork inst X) hacyc d inst.sink := by
  apply le_antisymm
  · exact makespan_le_of_isScheduleFeasible (isScheduleFeasible_earliestStart inst hacyc d)
  · apply le_csInf
    · exact ⟨_, _, isScheduleFeasible_earliestStart inst hacyc d, rfl⟩
    · rintro t ⟨S, hS, rfl⟩
      exact earliestStart_le_of_isScheduleFeasible hacyc hS inst.sink

/-- Attainment of `makespan` by a feasible schedule whenever `extNetwork inst X` is acyclic. -/
theorem exists_isScheduleFeasible_makespan_eq (inst : MRCPSPInstance)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    (d : Fin (inst.numActivities + 2) → ℝ) :
    ∃ S, IsScheduleFeasible inst X d S ∧ S inst.sink = makespan inst X d :=
  ⟨earliestStart inst (extNetwork inst X) hacyc d,
    isScheduleFeasible_earliestStart inst hacyc d,
    (makespan_eq_earliestStart inst hacyc d).symm⟩

/-- Monotonicity of `makespan` with respect to activity duration vectors. -/
theorem makespan_mono {inst : MRCPSPInstance}
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    {d₁ d₂ : Fin (inst.numActivities + 2) → ℝ} (hle : ∀ i, d₁ i ≤ d₂ i) :
    makespan inst X d₁ ≤ makespan inst X d₂ := by
  obtain ⟨S₂, hS₂, hmk₂⟩ := exists_isScheduleFeasible_makespan_eq inst hacyc d₂
  have hS₁ : IsScheduleFeasible inst X d₁ S₂ :=
    ⟨hS₂.1, fun p hp ↦ (hle p.1).trans (hS₂.2.1 p hp), hS₂.2.2⟩
  rw [← hmk₂]
  exact makespan_le_of_isScheduleFeasible hS₁

/-- For nonnegative durations `d` and an acyclic superdigraph `G` of `inst.E`, `earliestStart`
is attained as the sum of durations along some directed path from `inst.source` to `v`. -/
theorem earliestStart_eq_isGreatest_path_sum (inst : MRCPSPInstance)
    {G : Digraph (Fin (inst.numActivities + 2))} (hEG : inst.E ≤ G) (hG : G.IsAcyclic)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : ∀ i, 0 ≤ d i)
    (v : Fin (inst.numActivities + 2)) :
    IsGreatest {t : ℝ | ∃ P : DirectedPath G inst.source v, t = ∑ i ∈ P.tailVertices, d i}
      (earliestStart inst G hG d v) := by
  refine ⟨?_, ?_⟩
  · induction v using (transGen_wf hG).induction with
    | h v ih =>
      by_cases hv : v = inst.source
      · subst hv
        refine ⟨DirectedPath.nil G inst.source, ?_⟩
        simp
      · obtain ⟨S, hne, hmax, -, -, hcase⟩ := earliestStart_eq_max'_of_ne inst hG d hv
        have hstep : ∃ u, G.Adj u v ∧
            earliestStart inst G hG d v = earliestStart inst G hG d u + d u := by
          rcases hcase (earliestStart inst G hG d v) (hmax ▸ max'_mem S hne) with h0 | hex
          · have htr : TransGen G.Adj inst.source v :=
              TransGen.mono hEG _ _ (inst.source_reach hv)
            obtain ⟨u₀, -, hu₀v⟩ := TransGen.tail'_iff.mp htr
            refine ⟨u₀, hu₀v, ?_⟩
            have hle := earliestStart_adj_le inst hEG hG d hu₀v
            have hge : 0 ≤ earliestStart inst G hG d u₀ + d u₀ :=
              add_nonneg (earliestStart_nonneg inst hG d u₀) (hd u₀)
            linarith
          · exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
        obtain ⟨u, huv, heq⟩ := hstep
        obtain ⟨P, hP⟩ := ih u (.single huv)
        have hv_not : v ∉ P.vertices := by
          intro hmem
          exact hG v (.tail' (P.reflTransGen_to_target hmem) huv)
        refine ⟨P.snoc v huv hv_not, ?_⟩
        rw [DirectedPath.tailVertices_snoc, sum_insert P.target_notMem_tailVertices,
          ← hP, heq, add_comm]
  · rintro t ⟨P, rfl⟩
    have h := P.sum_tailVertices_le (S := earliestStart inst G hG d) fun x y hxy ↦ by
      have := earliestStart_adj_le inst hEG hG d hxy
      linarith
    simpa using h

/-- For nonnegative durations `d` and acyclic `extNetwork inst X`, `makespan inst X d` equals the
maximum path duration from `inst.source` to `inst.sink`. -/
theorem makespan_eq_isGreatest_path_sum (inst : MRCPSPInstance)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IsGreatest
      {t : ℝ | ∃ P : DirectedPath (extNetwork inst X) inst.source inst.sink,
        t = ∑ i ∈ P.tailVertices, d i}
      (makespan inst X d) := by
  rw [makespan_eq_earliestStart inst hacyc d]
  exact earliestStart_eq_isGreatest_path_sum inst (le_extNetwork inst X) hacyc hd inst.sink

/-- `sSup` form of `makespan_eq_isGreatest_path_sum`. -/
theorem makespan_eq_sSup_path_sum (inst : MRCPSPInstance)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : ∀ i, 0 ≤ d i) :
    makespan inst X d =
      sSup {t : ℝ | ∃ P : DirectedPath (extNetwork inst X) inst.source inst.sink,
        t = ∑ i ∈ P.tailVertices, d i} :=
  (makespan_eq_isGreatest_path_sum inst hacyc hd).csSup_eq.symm

end PathsAndEarliestStart

section WorstCaseBinaryKnapsack

/-- Fractional knapsack over unit weights: for nonnegative profits `w : V → ℝ` on a finite subset
`S : Finset V` and integer budget `γ : ℕ`, any `ξ` satisfying `0 ≤ ξ i ≤ 1` and `∑ i ∈ S, ξ i ≤ γ`
has weighted sum bounded above by `∑ i ∈ D, w i` for some subset `D ⊆ S` with `D.card ≤ γ`. -/
private lemma fractional_knapsack_unit_weights {V : Type*}
    (S : Finset V) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (γ : ℕ) :
    ∃ D ⊆ S, D.card ≤ γ ∧
      ∀ ξ : V → ℝ, (∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1) → ∑ i ∈ S, ξ i ≤ (γ : ℝ) →
        ∑ i ∈ S, ξ i * w i ≤ ∑ i ∈ D, w i := by
  classical
  by_cases hle : S.card ≤ γ
  · refine ⟨S, Subset.rfl, hle, fun ξ hξ _ ↦ sum_le_sum fun i _ ↦ ?_⟩
    have := mul_le_mul_of_nonneg_right (hξ i).2 (hw i)
    linarith
  · have hγ_lt : γ < S.card := Nat.lt_of_not_le hle
    rcases Nat.eq_zero_or_pos γ with rfl | hγ_pos
    · refine ⟨∅, empty_subset S, le_rfl, fun ξ hξ hsum ↦ ?_⟩
      rw [Nat.cast_zero] at hsum
      have hsum0 : ∑ i ∈ S, ξ i = 0 :=
        le_antisymm hsum (sum_nonneg fun i _ ↦ (hξ i).1)
      have hξ0 : ∀ i ∈ S, ξ i = 0 := fun i hi ↦
        (sum_eq_zero_iff_of_nonneg fun j _ ↦ (hξ j).1).mp hsum0 i hi
      calc
        ∑ i ∈ S, ξ i * w i = ∑ _ ∈ S, (0 : ℝ) :=
          sum_congr rfl fun i hi ↦ by rw [hξ0 i hi, zero_mul]
        _ ≤ ∑ i ∈ (∅ : Finset V), w i := by simp
    · obtain ⟨D, hD_mem, hD_max⟩ := exists_max_image (S.powersetCard γ)
        (fun D ↦ ∑ i ∈ D, w i) (powersetCard_nonempty.mpr hγ_lt.le)
      obtain ⟨hDS, hDcard⟩ := mem_powersetCard.mp hD_mem
      have hD_ne : D.Nonempty := card_pos.mp (hDcard ▸ hγ_pos)
      obtain ⟨i₀, hi₀, hi₀_min⟩ := exists_min_image D w hD_ne
      let θ : ℝ := w i₀
      have hθ_nonneg : 0 ≤ θ := hw i₀
      have hcomp_le_θ : ∀ j ∈ S \ D, w j ≤ θ := by
        intro j hj
        obtain ⟨hjS, hjD⟩ := mem_sdiff.mp hj
        let D' : Finset V := insert j (D.erase i₀)
        have hj_not : j ∉ D.erase i₀ := fun h ↦ hjD (mem_of_mem_erase h)
        have hD'_mem : D' ∈ S.powersetCard γ := by
          rw [mem_powersetCard]
          refine ⟨insert_subset hjS ((erase_subset i₀ D).trans hDS), ?_⟩
          rw [card_insert_of_notMem hj_not, card_erase_of_mem hi₀, hDcard]
          omega
        have hle_sum := hD_max D' hD'_mem
        rw [sum_insert hj_not] at hle_sum
        have hsplit : ∑ x ∈ D, w x = w i₀ + ∑ x ∈ D.erase i₀, w x :=
          (add_sum_erase D w hi₀).symm
        linarith
      refine ⟨D, hDS, hDcard.le, fun ξ hξ hsum ↦ ?_⟩
      have hsum_split :
          ∑ i ∈ S, ξ i * w i = ∑ i ∈ D, ξ i * w i + ∑ j ∈ S \ D, ξ j * w j := by
        rw [← sum_sdiff hDS, add_comm]
      have hξ_split :
          ∑ i ∈ S, ξ i = ∑ i ∈ D, ξ i + ∑ j ∈ S \ D, ξ j := by
        rw [← sum_sdiff hDS, add_comm]
      have hD_bound :
          ∑ i ∈ D, ξ i * w i - ∑ i ∈ D, w i ≤ θ * (∑ i ∈ D, ξ i - (γ : ℝ)) := by
        have hterm : ∀ i ∈ D, (ξ i - 1) * (w i - θ) ≤ 0 := fun i hi ↦
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hξ i).2)
            (sub_nonneg.mpr (hi₀_min i hi))
        have hsum_le : ∑ i ∈ D, (ξ i - 1) * (w i - θ) ≤ 0 := sum_nonpos hterm
        have hid :
            ∑ i ∈ D, (ξ i - 1) * (w i - θ) =
              (∑ i ∈ D, ξ i * w i - ∑ i ∈ D, w i) - θ * (∑ i ∈ D, ξ i - (γ : ℝ)) := by
          have hid' : ∀ i ∈ D,
              (ξ i - 1) * (w i - θ) = (ξ i * w i - w i) - θ * (ξ i - 1) := by
            intro i _
            ring
          rw [sum_congr rfl hid', sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_sub_distrib,
            sum_const, nsmul_eq_mul, mul_one, hDcard]
        linarith
      have hcomp_bound : ∑ j ∈ S \ D, ξ j * w j ≤ θ * ∑ j ∈ S \ D, ξ j := by
        calc
          ∑ j ∈ S \ D, ξ j * w j ≤ ∑ j ∈ S \ D, ξ j * θ :=
            sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hcomp_le_θ j hj) (hξ j).1
          _ = θ * ∑ j ∈ S \ D, ξ j := by
            rw [mul_sum]
            exact sum_congr rfl fun j _ ↦ mul_comm _ _
      have hbudget : θ * (∑ i ∈ S, ξ i - (γ : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθ_nonneg (sub_nonpos.mpr hsum)
      have hθ_eq :
          θ * (∑ i ∈ S, ξ i - (γ : ℝ)) =
            θ * (∑ i ∈ D, ξ i - (γ : ℝ)) + θ * ∑ j ∈ S \ D, ξ j := by
        rw [hξ_split]
        ring
      linarith

private lemma makespan_le_binary_path_of_mem (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : d ∈ uncertaintySet inst m) :
    ∃ (P : DirectedPath (extNetwork inst X) inst.source inst.sink)
      (D : Finset (Fin (inst.numActivities + 2))),
      D ⊆ P.tailVertices ∧ D.card ≤ inst.gamma ∧
      makespan inst X d ≤ ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i) := by
  obtain ⟨ξ, hξ01, hξsum, hd_eq⟩ := hd
  have hd_nonneg : ∀ i, 0 ≤ d i := nonneg_of_mem_uncertaintySet inst m ⟨ξ, hξ01, hξsum, hd_eq⟩
  obtain ⟨P, hP⟩ := (makespan_eq_isGreatest_path_sum inst hacyc hd_nonneg).1
  obtain ⟨D, hDsub, hDcard, hknap⟩ := fractional_knapsack_unit_weights P.tailVertices
    (fun i ↦ inst.dHat i (m i)) (fun i ↦ inst.dHat_nonneg i (m i)) inst.gamma
  have hξ_sub : ∑ i ∈ P.tailVertices, ξ i ≤ (inst.gamma : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ P.tailVertices)
      fun i _ _ ↦ (hξ01 i).1).trans hξsum
  have hP_sum :
      ∑ i ∈ P.tailVertices, d i =
        ∑ i ∈ P.tailVertices, inst.dBar i (m i) +
          ∑ i ∈ P.tailVertices, ξ i * inst.dHat i (m i) := by
    rw [sum_congr rfl fun i _ ↦ hd_eq i, sum_add_distrib]
  have hknap' := hknap ξ hξ01 hξ_sub
  exact ⟨P, D, hDsub, hDcard, by linarith⟩

private lemma binary_indicator_realization (inst : MRCPSPInstance) (m : ModeSelection inst)
    {G : Digraph (Fin (inst.numActivities + 2))} (P : DirectedPath G inst.source inst.sink)
    {D : Finset (Fin (inst.numActivities + 2))} (hDsub : D ⊆ P.tailVertices)
    (hDcard : D.card ≤ inst.gamma) :
    ∃ ξ : Fin (inst.numActivities + 2) → ℝ,
      (∀ i, ξ i = 0 ∨ ξ i = 1) ∧
      ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧
      (fun i ↦ inst.dBar i (m i) + ξ i * inst.dHat i (m i)) ∈ uncertaintySet inst m ∧
      ∑ i ∈ P.tailVertices, (inst.dBar i (m i) + ξ i * inst.dHat i (m i)) =
        ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i) := by
  classical
  let ξ : Fin (inst.numActivities + 2) → ℝ := fun i ↦ if i ∈ D then 1 else 0
  have hξ_bin : ∀ i, ξ i = 0 ∨ ξ i = 1 := fun i ↦ by
    dsimp only [ξ]
    split_ifs <;> simp
  have hξ_01 : ∀ i, 0 ≤ ξ i ∧ ξ i ≤ 1 := fun i ↦ by
    rcases hξ_bin i with h0 | h1 <;> constructor <;> linarith
  have hξ_sum : ∑ i, ξ i ≤ (inst.gamma : ℝ) := by
    calc
      ∑ i, ξ i = (D.card : ℝ) := by simp [ξ]
      _ ≤ (inst.gamma : ℝ) := by exact_mod_cast hDcard
  have hterm : ∑ i ∈ P.tailVertices, ξ i * inst.dHat i (m i) = ∑ i ∈ D, inst.dHat i (m i) := by
    calc
      ∑ i ∈ P.tailVertices, ξ i * inst.dHat i (m i) =
          ∑ i ∈ P.tailVertices, if i ∈ D then inst.dHat i (m i) else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [ξ]
        split_ifs <;> ring
      _ = ∑ i ∈ D, inst.dHat i (m i) := by
        rw [← sum_filter]
        congr 1
        ext i
        simp only [mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hDsub h, h⟩⟩
  refine ⟨ξ, hξ_bin, hξ_sum, ⟨ξ, hξ_01, hξ_sum, fun _ ↦ rfl⟩, ?_⟩
  rw [sum_add_distrib, hterm]

/-- **Worst-case makespan binary-knapsack characterization (`IsGreatest` form)**: for any mode
selection `m` and acyclic extension `X`, `worstCaseMakespan inst m X` equals the maximum over
`source → sink` paths `P` and delay subsets `D ⊆ P.tailVertices` (`D.card ≤ inst.gamma`) of
`∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i)`. -/
theorem worstCaseMakespan_eq_isGreatest_path_binary (inst : MRCPSPInstance)
    (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    IsGreatest
      {t : ℝ | ∃ (P : DirectedPath (extNetwork inst X) inst.source inst.sink)
        (D : Finset (Fin (inst.numActivities + 2))),
        D ⊆ P.tailVertices ∧ D.card ≤ inst.gamma ∧
        t = ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i)}
      (worstCaseMakespan inst m X) := by
  classical
  let Vset : Set ℝ :=
    {t : ℝ | ∃ (P : DirectedPath (extNetwork inst X) inst.source inst.sink)
      (D : Finset (Fin (inst.numActivities + 2))),
      D ⊆ P.tailVertices ∧ D.card ≤ inst.gamma ∧
      t = ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i)}
  have htr0 : TransGen (extNetwork inst X).Adj inst.source inst.sink :=
    TransGen.mono (le_extNetwork inst X) _ _ (inst.source_reach inst.sink_ne_source)
  obtain ⟨P₀⟩ := DirectedPath.exists_of_reflTransGen hacyc htr0.to_reflTransGen
  have hV_ne : Vset.Nonempty :=
    ⟨∑ i ∈ P₀.tailVertices, inst.dBar i (m i), P₀, ∅, empty_subset _, Nat.zero_le _, by simp⟩
  have hV_fin : Set.Finite Vset := by
    let F := {p : DirectedPath (extNetwork inst X) inst.source inst.sink ×
      Finset (Fin (inst.numActivities + 2)) |
      p.2 ⊆ p.1.tailVertices ∧ p.2.card ≤ inst.gamma}
    have hF_fin : Set.Finite F := Set.toFinite F
    have hsub : Vset ⊆ (fun p : DirectedPath (extNetwork inst X) inst.source inst.sink ×
        Finset (Fin (inst.numActivities + 2)) ↦
        ∑ i ∈ p.1.tailVertices, inst.dBar i (m i) + ∑ i ∈ p.2, inst.dHat i (m i)) '' F := by
      rintro t ⟨P, D, hDsub, hDcard, rfl⟩
      exact ⟨(P, D), ⟨hDsub, hDcard⟩, rfl⟩
    exact (hF_fin.image _).subset hsub
  obtain ⟨M, hM_mem, hM_max⟩ :=
    exists_max_image (Set.Finite.toFinset hV_fin) id (by simpa using hV_ne)
  rw [Set.Finite.mem_toFinset] at hM_mem
  have hM_le : ∀ x ∈ Vset, x ≤ M := fun x hx ↦
    hM_max x ((Set.Finite.mem_toFinset hV_fin).mpr hx)
  have hupper : ∀ d ∈ uncertaintySet inst m, makespan inst X d ≤ M := by
    intro d hd
    obtain ⟨P, D, hDsub, hDcard, hle⟩ := makespan_le_binary_path_of_mem inst m hacyc hd
    exact hle.trans (hM_le _ ⟨P, D, hDsub, hDcard, rfl⟩)
  have hlower : ∀ t ∈ Vset, t ≤ worstCaseMakespan inst m X := by
    rintro t ⟨P, D, hDsub, hDcard, rfl⟩
    obtain ⟨ξ, -, -, hd_mem, hsum⟩ := binary_indicator_realization inst m P hDsub hDcard
    have hd_nonneg := nonneg_of_mem_uncertaintySet inst m hd_mem
    have hle_mk : ∑ i ∈ P.tailVertices, (inst.dBar i (m i) + ξ i * inst.dHat i (m i)) ≤
        makespan inst X _ :=
      (makespan_eq_isGreatest_path_sum inst hacyc hd_nonneg).2 ⟨P, rfl⟩
    have hmk_le : makespan inst X _ ≤ worstCaseMakespan inst m X :=
      le_csSup ⟨M, by rintro _ ⟨d', hd', rfl⟩; exact hupper d' hd'⟩ ⟨_, hd_mem, rfl⟩
    linarith
  have hwc_eq : worstCaseMakespan inst m X = M := by
    apply le_antisymm
    · apply csSup_le
      · obtain ⟨d, hd⟩ := uncertaintySet_nonempty inst m
        exact ⟨makespan inst X d, d, hd, rfl⟩
      · rintro _ ⟨d, hd, rfl⟩
        exact hupper d hd
    · exact hlower M hM_mem
  rw [hwc_eq]
  exact ⟨hM_mem, hM_le⟩

/-- `sSup` form of `worstCaseMakespan_eq_isGreatest_path_binary`. -/
theorem worstCaseMakespan_eq_max_path_binary (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    worstCaseMakespan inst m X =
      sSup {t : ℝ | ∃ (P : DirectedPath (extNetwork inst X) inst.source inst.sink)
        (D : Finset (Fin (inst.numActivities + 2))),
        D ⊆ P.tailVertices ∧ D.card ≤ inst.gamma ∧
        t = ∑ i ∈ P.tailVertices, inst.dBar i (m i) + ∑ i ∈ D, inst.dHat i (m i)} := by
  obtain ⟨hmem, hmax⟩ := worstCaseMakespan_eq_isGreatest_path_binary inst m hacyc
  exact le_antisymm (le_csSup ⟨_, hmax⟩ hmem) (csSup_le ⟨_, hmem⟩ hmax)

/-- Any duration vector in `uncertaintySet inst m` has makespan at most `worstCaseMakespan`. -/
theorem makespan_le_worstCaseMakespan (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic)
    {d : Fin (inst.numActivities + 2) → ℝ} (hd : d ∈ uncertaintySet inst m) :
    makespan inst X d ≤ worstCaseMakespan inst m X := by
  obtain ⟨P, D, hDsub, hDcard, hle⟩ := makespan_le_binary_path_of_mem inst m hacyc hd
  exact hle.trans ((worstCaseMakespan_eq_isGreatest_path_binary inst m hacyc).2
    ⟨P, D, hDsub, hDcard, rfl⟩)

/-- **Binary worst-case realization**: for any mode selection `m` and acyclic extension `X`, the
worst-case makespan `worstCaseMakespan inst m X` is attained by a `{0, 1}` delay vector `ξ`
satisfying `∑ i, ξ i ≤ inst.gamma`. -/
theorem exists_binary_worstCase_realization (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    ∃ ξ : Fin (inst.numActivities + 2) → ℝ,
      (∀ i, ξ i = 0 ∨ ξ i = 1) ∧
      ∑ i, ξ i ≤ (inst.gamma : ℝ) ∧
      makespan inst X (fun i ↦ inst.dBar i (m i) + ξ i * inst.dHat i (m i)) =
        worstCaseMakespan inst m X := by
  obtain ⟨⟨P, D, hDsub, hDcard, hM⟩, -⟩ := worstCaseMakespan_eq_isGreatest_path_binary inst m hacyc
  obtain ⟨ξ, hξ_bin, hξ_sum, hd_mem, hsum⟩ := binary_indicator_realization inst m P hDsub hDcard
  let d : Fin (inst.numActivities + 2) → ℝ := fun i ↦ inst.dBar i (m i) + ξ i * inst.dHat i (m i)
  have hd_nonneg := nonneg_of_mem_uncertaintySet inst m hd_mem
  have hmk_le : makespan inst X d ≤ worstCaseMakespan inst m X :=
    makespan_le_worstCaseMakespan inst m hacyc hd_mem
  have hwc_le : worstCaseMakespan inst m X ≤ makespan inst X d := by
    rw [hM, ← hsum]
    exact (makespan_eq_isGreatest_path_sum inst hacyc hd_nonneg).2 ⟨P, rfl⟩
  exact ⟨ξ, hξ_bin, hξ_sum, le_antisymm hmk_le hwc_le⟩

/-- Attainment of `worstCaseMakespan` by a duration vector `d ∈ uncertaintySet inst m`. -/
theorem worstCaseMakespan_attained (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    ∃ d ∈ uncertaintySet inst m, makespan inst X d = worstCaseMakespan inst m X := by
  obtain ⟨ξ, hbin, hsum, hmk⟩ := exists_binary_worstCase_realization inst m hacyc
  refine ⟨fun i ↦ inst.dBar i (m i) + ξ i * inst.dHat i (m i),
    ⟨ξ, fun i ↦ ?_, hsum, fun _ ↦ rfl⟩, hmk⟩
  rcases hbin i with h0 | h1 <;> constructor <;> linarith

/-- Worst-case makespan is nonnegative for any acyclic precedence extension `X`. -/
theorem worstCaseMakespan_nonneg (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) :
    0 ≤ worstCaseMakespan inst m X :=
  (makespan_nonneg inst X _).trans
    (makespan_le_worstCaseMakespan inst m hacyc (dBar_mem_uncertaintySet inst m))

/-- When `gamma = 0`, `worstCaseMakespan` reduces to the deterministic nominal makespan. -/
theorem worstCaseMakespan_zero (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hγ : inst.gamma = 0) :
    worstCaseMakespan inst m X = makespan inst X (fun i ↦ inst.dBar i (m i)) := by
  rw [worstCaseMakespan_def, uncertaintySet_zero inst m hγ, Set.image_singleton, csSup_singleton]

/-- When `inst.numActivities ≤ inst.gamma`, `worstCaseMakespan` reduces to the deterministic
makespan at full worst-case durations `dBar + dHat`. -/
theorem worstCaseMakespan_ge_numActivities (inst : MRCPSPInstance) (m : ModeSelection inst)
    {X : Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))}
    (hacyc : (extNetwork inst X).IsAcyclic) (hγ : inst.numActivities ≤ inst.gamma) :
    worstCaseMakespan inst m X =
      makespan inst X (fun i ↦ inst.dBar i (m i) + inst.dHat i (m i)) := by
  have hwc_mem :
      (fun i ↦ inst.dBar i (m i) + inst.dHat i (m i)) ∈ uncertaintySet inst m := by
    rw [uncertaintySet_ge_numActivities inst m hγ]
    intro i
    exact ⟨by linarith [inst.dHat_nonneg i (m i)], le_rfl⟩
  apply le_antisymm
  · obtain ⟨d, hd, hmk⟩ := worstCaseMakespan_attained inst m hacyc
    rw [← hmk]
    exact makespan_mono hacyc fun i ↦ (le_worstCase_of_mem_uncertaintySet inst m hd i).2
  · exact makespan_le_worstCaseMakespan inst m hacyc hwc_mem

end WorstCaseBinaryKnapsack

section OptimalAttainment

/-- **Attainment of the two-stage robust MRCPSP optimum**: if there exist a non-renewable
feasible mode selection `m` and a sufficient selection `X`, then `robustMRCPSPOpt inst` is
attained by an optimal pair `(m*, X*)`. -/
theorem exists_optimal_robustMRCPSP (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) :
    ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X ∧
      worstCaseMakespan inst m X = robustMRCPSPOpt inst ∧
      ∀ m' X', IsNonRenewableFeasible inst m' → IsSufficientSelection inst m' X' →
        robustMRCPSPOpt inst ≤ worstCaseMakespan inst m' X' := by
  classical
  let S : Set ℝ := {t : ℝ | ∃ m X,
    IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X ∧
      worstCaseMakespan inst m X = t}
  have hS_ne : S.Nonempty := by
    obtain ⟨m, X, hm, hX⟩ := hfeas
    exact ⟨worstCaseMakespan inst m X, m, X, hm, hX, rfl⟩
  have hS_fin : Set.Finite S := by
    let F : Set (ModeSelection inst ×
        Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2))) :=
      {p | IsNonRenewableFeasible inst p.1 ∧ IsSufficientSelection inst p.1 p.2}
    have hF_fin : Set.Finite F := Set.toFinite F
    have hsub : S ⊆ (fun p : ModeSelection inst ×
        Set (Fin (inst.numActivities + 2) × Fin (inst.numActivities + 2)) ↦
        worstCaseMakespan inst p.1 p.2) '' F := by
      rintro t ⟨m, X, hm, hX, rfl⟩
      exact ⟨(m, X), ⟨hm, hX⟩, rfl⟩
    exact (hF_fin.image _).subset hsub
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    exists_min_image (Set.Finite.toFinset hS_fin) id (by simpa using hS_ne)
  rw [Set.Finite.mem_toFinset] at ht₀_mem
  have ht₀_le : ∀ t ∈ S, t₀ ≤ t := fun t ht ↦
    ht₀_min t ((Set.Finite.mem_toFinset hS_fin).mpr ht)
  have hopt_eq : robustMRCPSPOpt inst = t₀ := by
    rw [robustMRCPSPOpt_def]
    exact le_antisymm (csInf_le (Set.Finite.bddBelow hS_fin) ht₀_mem) (le_csInf hS_ne ht₀_le)
  obtain ⟨m, X, hm, hX, hmk⟩ := ht₀_mem
  refine ⟨m, X, hm, hX, hmk.trans hopt_eq.symm, fun m' X' hm' hX' ↦ ?_⟩
  rw [hopt_eq]
  exact ht₀_le _ ⟨m', X', hm', hX', rfl⟩

/-- The set of feasible worst-case makespans has `robustMRCPSPOpt inst` as its least element
whenever at least one feasible `(m, X)` exists. -/
theorem isLeast_robustMRCPSPOpt (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) :
    IsLeast
      {t : ℝ | ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X ∧
        worstCaseMakespan inst m X = t}
      (robustMRCPSPOpt inst) := by
  obtain ⟨m, X, hm, hX, hopt, hle⟩ := exists_optimal_robustMRCPSP inst hfeas
  refine ⟨⟨m, X, hm, hX, hopt⟩, ?_⟩
  rintro _ ⟨m', X', hm', hX', rfl⟩
  exact hle m' X' hm' hX'

/-- Optimal objective value of the two-stage robust MRCPSP is nonnegative when a feasible pair
exists. -/
theorem robustMRCPSPOpt_nonneg (inst : MRCPSPInstance)
    (hfeas : ∃ m X, IsNonRenewableFeasible inst m ∧ IsSufficientSelection inst m X) :
    0 ≤ robustMRCPSPOpt inst := by
  obtain ⟨m, X, -, hX, hopt, -⟩ := exists_optimal_robustMRCPSP inst hfeas
  rw [← hopt]
  exact worstCaseMakespan_nonneg inst m hX.isAcyclic

end OptimalAttainment

end Papers.arxiv_2203_06983
