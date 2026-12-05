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

public import Papers.arxiv_2205_02351.LawlerLabetoulle
public import Papers.arxiv_2205_02351.LPWeaknesses
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2205_02351.ScaledSchedule

/-!
# Extended Scheduling Procedure for Non-Simultaneous Release Times (Section 7.1)

This module formalizes Section 7.1 of Nodari Vakhania, *On Preemptive Scheduling of Unrelated
Machines Using Linear Programming* (`arXiv:2205.02351`), covering the positive feasibility theorem
for extended decrementing-set traces, the worked traces of Tables 2, 3, and 4, and the
counterexample refuting the Section 7.1 optimality claim.

## Main definitions

* `Papers.«arxiv-2205.02351».extendedRemainingMatrix`, `extendedTraceMakespan`,
  `IsValidExtendedTrace`, `extendedTraceToSchedule`: execution traces of the Section 7.1 extended
  decrementing-set procedure (`main.tex:1057-1159`).
* `Papers.«arxiv-2205.02351».sec71CounterInst`, `sec71CounterDist`: 2-machine, 3-job
  `LP3`/`MILP`-optimal instance refuting the Section 7.1 optimality claim.

## Main results

* `extendedTraceToSchedule_feasible`: every complete valid Section 7.1 trace compiles to a
  feasible preemptive schedule respecting `d` with makespan at most `extendedTraceMakespan steps`.
* `isValidExtendedTrace_makespan_ge_machineLoad`: lower bound on any valid continuation trace.
* `example3_table2_trace`, `example1_dist3_table4_trace`: verified optimal traces for Table 2
  (`main.tex:1164-1296`) and Table 4 (`main.tex:1526-1705`).
* `section_7_1_table3_suboptimal`: counterexample witness showing Table 3 (`main.tex:1331-1520`) on
  Example 1 Distribution 2 attains makespan `23`, while `ex1Dist2` admits a schedule of makespan
  `21 < 23`.
* `section_7_1_not_optimal_respecting_distribution`: refutation of the Section 7.1 optimality
  claim (`main.tex:107-109, 189-191, 1137-1138, 1723-1725`).
-/

public section

namespace Papers.arxiv_2205_02351

open Finset

/-! ### Section 7.1: Extended scheduling procedure for non-simultaneous release times -/

/-- Remaining processing-time matrix after executing a list of steps `steps` from initial matrix
`T₀`: subtracts `s.duration` from `(i, j)` at each step `s` containing `(i, j)`. -/
def extendedRemainingMatrix {M J : Type*} [DecidableEq M] [DecidableEq J]
    (T₀ : M → J → ℝ) (steps : List (ExtendedStep M J)) (i : M) (j : J) : ℝ :=
  T₀ i j - (steps.map fun s => if (i, j) ∈ s.matching then s.duration else 0).sum

/-- Total elapsed scheduling time `τ^h = ∑ δ^k` of a list of Section 7.1 steps. -/
def extendedTraceMakespan {M J : Type*} (steps : List (ExtendedStep M J)) : ℝ :=
  (steps.map ExtendedStep.duration).sum

/-- Validity of a Section 7.1 extended-procedure trace starting from time `τ` and remaining matrix
`T`: at each step `(D, δ)`, `δ > 0`, `D` is a partial matching of released entries (`r_j ≤ τ`)
with `δ ≤ T i j`, and after all steps the remaining matrix is identically zero. -/
def IsValidExtendedTrace {M J : Type*} [DecidableEq M] [DecidableEq J]
    (inst : UnrelatedInstance M J) (T : M → J → ℝ) (τ : ℝ) :
    List (ExtendedStep M J) → Prop
  | [] => ∀ i j, T i j = 0
  | s :: tl =>
    0 < s.duration ∧
    IsPartialMatching s.matching ∧
    (∀ p ∈ s.matching, inst.release p.2 ≤ τ ∧ inst.proc p.1 p.2 ≠ ⊤ ∧ s.duration ≤ T p.1 p.2) ∧
    IsValidExtendedTrace inst
      (fun i j => T i j - if (i, j) ∈ s.matching then s.duration else 0)
      (τ + s.duration) tl

private lemma isValidExtendedTrace_pos {M J : Type*} [DecidableEq M] [DecidableEq J]
    {inst : UnrelatedInstance M J} {T : M → J → ℝ} {τ : ℝ} {steps : List (ExtendedStep M J)}
    (hv : IsValidExtendedTrace inst T τ steps) : ∀ s ∈ steps, 0 < s.duration := by
  induction steps generalizing T τ with
  | nil => intro _ hs; cases hs
  | cons s tl ih =>
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | htl
    · exact hv.1
    · exact ih hv.2.2.2 s' htl

private lemma isValidExtendedTrace_pm {M J : Type*} [DecidableEq M] [DecidableEq J]
    {inst : UnrelatedInstance M J} {T : M → J → ℝ} {τ : ℝ} {steps : List (ExtendedStep M J)}
    (hv : IsValidExtendedTrace inst T τ steps) : ∀ s ∈ steps, IsPartialMatching s.matching := by
  induction steps generalizing T τ with
  | nil => intro _ hs; cases hs
  | cons s tl ih =>
    intro s' hs'
    rcases List.mem_cons.mp hs' with rfl | htl
    · exact hv.2.1
    · exact ih hv.2.2.2 s' htl

private lemma isValidExtendedTrace_sum_eq {M J : Type*} [DecidableEq M] [DecidableEq J]
    {inst : UnrelatedInstance M J} {T : M → J → ℝ} {τ : ℝ} {steps : List (ExtendedStep M J)}
    (hv : IsValidExtendedTrace inst T τ steps) (i : M) (j : J) :
    (steps.map fun s => if (i, j) ∈ s.matching then s.duration else 0).sum = T i j := by
  induction steps generalizing T τ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact (hv i j).symm
  | cons s tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have htl := ih hv.2.2.2
    linarith

/-- Compile a valid Section 7.1 trace starting at time `0` into a `Schedule`. -/
noncomputable def extendedTraceToSchedule {M J : Type*} [Fintype M] [DecidableEq M] [DecidableEq J]
    {inst : UnrelatedInstance M J} {d : Distribution inst}
    (steps : List (ExtendedStep M J))
    (hv : IsValidExtendedTrace inst d.timeMatrix 0 steps) : Schedule M J :=
  ⟨compileStepsBlocks 0 steps (isValidExtendedTrace_pos hv)⟩

/-- **Positive feasibility of the Section 7.1 extended procedure (`main.tex:1120-1159`)**: any
complete valid trace `(D^h, δ^h)` of the extended procedure compiles to a feasible preemptive
schedule respecting `d` whose makespan is at most `extendedTraceMakespan steps = ∑ δ^h`. -/
theorem extendedTraceToSchedule_feasible {M J : Type*} [Fintype M]
    [DecidableEq M] [DecidableEq J] {inst : UnrelatedInstance M J} {d : Distribution inst}
    (steps : List (ExtendedStep M J))
    (hv : IsValidExtendedTrace inst d.timeMatrix 0 steps) :
    (extendedTraceToSchedule steps hv).IsFeasible inst ∧
    (extendedTraceToSchedule steps hv).RespectsDistribution d ∧
    (extendedTraceToSchedule steps hv).makespan ≤ extendedTraceMakespan steps := by
  have hpos := isValidExtendedTrace_pos hv
  have hpm := isValidExtendedTrace_pm hv
  have hdisj := compileStepsBlocks_disjoint 0 steps hpos hpm
  have hrel_proc : ∀ (t : ℝ) (T : M → J → ℝ) (L : List (ExtendedStep M J))
      (hL : IsValidExtendedTrace inst T t L) (b : Block M J),
      b ∈ compileStepsBlocks t L (isValidExtendedTrace_pos hL) →
      inst.release b.job ≤ b.start ∧ inst.proc b.machine b.job ≠ ⊤ := by
    intro t T L hL b hb
    induction L generalizing t T with
    | nil =>
      rw [compileStepsBlocks_nil] at hb
      cases hb
    | cons s tl ih =>
      rw [compileStepsBlocks_cons, List.mem_append] at hb
      rcases hb with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := sliceBlocks_mem_iff.mp h1
        have hstep := hL.2.2.1 p (Finset.mem_toList.mp hp)
        exact ⟨hstep.1, hstep.2.1⟩
      · exact ih (t + s.duration) _ hL.2.2.2 h2
  have hvalid : (extendedTraceToSchedule steps hv).IsValid inst :=
    ⟨fun a b hab hm => hdisj a b hab (Or.inl hm),
     fun a b hab hj => hdisj a b hab (Or.inr hj),
     fun b hb => (hrel_proc 0 d.timeMatrix steps hv b hb).1,
     fun b hb => (hrel_proc 0 d.timeMatrix steps hv b hb).2⟩
  have hresp : (extendedTraceToSchedule steps hv).RespectsDistribution d := by
    rw [Schedule.respectsDistribution_iff]
    intro i j
    dsimp only [extendedTraceToSchedule]
    rw [compileStepsBlocks_timeSpent, isValidExtendedTrace_sum_eq hv]
  have hfeas : (extendedTraceToSchedule steps hv).IsFeasible inst := by
    refine ⟨hvalid, fun j => ?_⟩
    have hsum := d.sum_eq_one j
    convert hsum using 2 with i
    rw [(Schedule.respectsDistribution_iff _ d).mp hresp i j,
      ← Distribution.x_eq_timeMatrix_mul_rate]
  have hms : (extendedTraceToSchedule steps hv).makespan ≤ extendedTraceMakespan steps := by
    rw [Schedule.makespan_le_iff]
    refine ⟨List.sum_nonneg fun x hx => ?_, fun b hb => ?_⟩
    · simp only [List.mem_map] at hx
      obtain ⟨s, hs, rfl⟩ := hx
      exact (hpos s hs).le
    · have hle := (compileStepsBlocks_mem_bounds 0 steps hpos b hb).2
      simpa [extendedTraceMakespan] using hle
  exact ⟨hfeas, hresp, hms⟩

/-- Any valid continuation trace from `(T, τ)` must have duration at least the remaining load of
every machine `i`. -/
theorem isValidExtendedTrace_makespan_ge_machineLoad {M J : Type*} [Fintype J]
    [DecidableEq M] [DecidableEq J] {inst : UnrelatedInstance M J}
    {T : M → J → ℝ} {τ : ℝ} {steps : List (ExtendedStep M J)}
    (hv : IsValidExtendedTrace inst T τ steps) (i : M) :
    ∑ j : J, T i j ≤ extendedTraceMakespan steps := by
  have hpm := isValidExtendedTrace_pm hv
  have hpos := isValidExtendedTrace_pos hv
  have hsum : ∀ j : J,
      T i j = (steps.map fun s => if (i, j) ∈ s.matching then s.duration else 0).sum :=
    fun j => (isValidExtendedTrace_sum_eq hv i j).symm
  simp_rw [hsum]
  clear hv hsum
  induction steps with
  | nil => simp [extendedTraceMakespan]
  | cons s tl ih =>
    simp only [List.map_cons, List.sum_cons, extendedTraceMakespan, Finset.sum_add_distrib]
    have hstep_le : (∑ j : J, if (i, j) ∈ s.matching then s.duration else 0) ≤ s.duration := by
      have hspos := hpos s List.mem_cons_self
      have hspm := (isPartialMatching_iff _).mp (hpm s List.mem_cons_self)
      by_cases hex : ∃ j₀ : J, (i, j₀) ∈ s.matching
      · obtain ⟨j₀, hj₀⟩ := hex
        have huniq : ∀ j : J, (i, j) ∈ s.matching → j = j₀ := fun j hj =>
          congrArg Prod.snd (hspm.1 (i, j) hj (i, j₀) hj₀ rfl)
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          have hnot : (i, j) ∉ s.matching := fun h => hne (huniq j h)
          simp [hnot]
        · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
      · push Not at hex
        have hzero : ∑ j : J, (if (i, j) ∈ s.matching then s.duration else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hex j]
        linarith
    have htl := ih (fun s' hs' => hpm s' (List.mem_cons_of_mem _ hs'))
      (fun s' hs' => hpos s' (List.mem_cons_of_mem _ hs'))
    dsimp only [extendedTraceMakespan] at htl
    linarith

/-! ### Verified Section 7.1 traces: Table 2 (Example 3), Table 4 (Dist 3), Table 3 (Dist 2) -/

private lemma fin4_cases_ep (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma fin5_cases_ep (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> simp

private lemma list_eq_of_length_le_one {α : Type*} {L : List α} (hlen : L.length ≤ 1)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) : a = b := by
  cases L with
  | nil => cases ha
  | cons x tl =>
    cases tl with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      exact ha.trans hb.symm
    | cons _ _ => simp at hlen

/-- Pure-`ℕ` decidable checker for concrete integer Section 7.1 traces. -/
private def natTraceStepOk {m n : ℕ} (rel : Fin n → ℕ) (compat : Fin m → Fin n → Bool)
    (D : List (Fin m × Fin n)) (δ τ : ℕ) (T : Fin m → Fin n → ℕ) : Bool :=
  decide (0 < δ) &&
  D.all (fun p => decide (rel p.2 ≤ τ) && compat p.1 p.2 && decide (δ ≤ T p.1 p.2)) &&
  (List.finRange m).all (fun i => decide ((D.filter fun p => p.1 == i).length ≤ 1)) &&
  (List.finRange n).all (fun j => decide ((D.filter fun p => p.2 == j).length ≤ 1))

private def natTraceValid {m n : ℕ} (rel : Fin n → ℕ) (compat : Fin m → Fin n → Bool)
    (T : Fin m → Fin n → ℕ) (τ : ℕ) : List (List (Fin m × Fin n) × ℕ) → Bool
  | [] => (List.finRange m).all fun i => (List.finRange n).all fun j => T i j == 0
  | (D, δ) :: tl =>
    natTraceStepOk rel compat D δ τ T &&
    natTraceValid rel compat
      (fun i j => if (i, j) ∈ D then T i j - δ else T i j) (τ + δ) tl

private def natTraceToSteps {m n : ℕ} (tr : List (List (Fin m × Fin n) × ℕ)) :
    List (ExtendedStep (Fin m) (Fin n)) :=
  tr.map fun s => ⟨s.1.toFinset, (s.2 : ℝ)⟩

private lemma natTraceValid_sound {m n : ℕ} {inst : UnrelatedInstance (Fin m) (Fin n)}
    {rel : Fin n → ℕ} {compat : Fin m → Fin n → Bool}
    (hrel : ∀ j, inst.release j = (rel j : ℝ))
    (hcompat : ∀ i j, compat i j = true → inst.proc i j ≠ ⊤)
    (T : Fin m → Fin n → ℕ) (τ : ℕ) (tr : List (List (Fin m × Fin n) × ℕ))
    (hv : natTraceValid rel compat T τ tr = true) :
    IsValidExtendedTrace inst (fun i j => (T i j : ℝ)) (τ : ℝ) (natTraceToSteps tr) := by
  induction tr generalizing T τ with
  | nil =>
    simp only [natTraceToSteps, List.map_nil, IsValidExtendedTrace]
    intro i j
    simp only [natTraceValid, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hv
    simp [hv i j]
  | cons hd tl ih =>
    rcases hd with ⟨D, δ⟩
    simp only [natTraceValid, Bool.and_eq_true] at hv
    obtain ⟨hstep, htl⟩ := hv
    simp only [natTraceStepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_finRange, true_implies] at hstep
    obtain ⟨⟨⟨hδ, hall⟩, hrow⟩, hcol⟩ := hstep
    simp only [natTraceToSteps, List.map_cons, IsValidExtendedTrace]
    refine ⟨Nat.cast_pos.mpr hδ, (isPartialMatching_iff _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp q hq h1
      rw [List.mem_toFinset] at hp hq
      have hp' : p ∈ D.filter fun r => r.1 == p.1 := by simp [hp]
      have hq' : q ∈ D.filter fun r => r.1 == p.1 := by simp [hq, h1]
      exact list_eq_of_length_le_one (hrow p.1) hp' hq'
    · intro p hp q hq h2
      rw [List.mem_toFinset] at hp hq
      have hp' : p ∈ D.filter fun r => r.2 == p.2 := by simp [hp]
      have hq' : q ∈ D.filter fun r => r.2 == p.2 := by simp [hq, h2]
      exact list_eq_of_length_le_one (hcol p.2) hp' hq'
    · intro p hp
      rw [List.mem_toFinset] at hp
      have hp_ok := hall p hp
      exact ⟨by rw [hrel]; exact Nat.cast_le.mpr hp_ok.1.1,
        hcompat p.1 p.2 hp_ok.1.2, Nat.cast_le.mpr hp_ok.2⟩
    · have hih := ih (fun i j => if (i, j) ∈ D then T i j - δ else T i j) (τ + δ) htl
      have hTeq : (fun i j => ((if (i, j) ∈ D then T i j - δ else T i j : ℕ) : ℝ)) =
          (fun i j => (T i j : ℝ) - if (i, j) ∈ D.toFinset then (δ : ℝ) else 0) := by
        funext i j
        by_cases hmem : (i, j) ∈ D
        · have hle : δ ≤ T i j := (hall (i, j) hmem).2
          simp only [hmem, List.mem_toFinset, ↓reduceIte, Nat.cast_sub hle]
        · simp [hmem]
      rw [← hTeq, ← Nat.cast_add]
      exact hih

private lemma natTrace_makespan {m n : ℕ} (tr : List (List (Fin m × Fin n) × ℕ)) :
    extendedTraceMakespan (natTraceToSteps tr) = ((tr.map Prod.snd).sum : ℝ) := by
  induction tr with
  | nil => simp [extendedTraceMakespan, natTraceToSteps]
  | cons hd tl ih =>
    simp only [extendedTraceMakespan, natTraceToSteps, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [← ih]; rfl

private lemma fin3_cases_ep (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private def ex3RelN (j : Fin 5) : ℕ :=
  if j = 2 then 4 else if j = 4 then 3 else 0

private def ex3Compat (i : Fin 3) (j : Fin 5) : Bool :=
  if (i = 0 ∧ (j = 0 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 3 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1)) then true else false

private def ex3MatN (i : Fin 3) (j : Fin 5) : ℕ :=
  if i = 0 ∧ j = 0 then 4
  else if i = 0 ∧ j = 2 then 2
  else if i = 1 ∧ j = 0 then 1
  else if i = 1 ∧ j = 3 then 3
  else if i = 1 ∧ j = 4 then 2
  else if i = 2 ∧ j = 0 then 1
  else if i = 2 ∧ j = 1 then 5
  else 0

private def ex3Inst : UnrelatedInstance (Fin 3) (Fin 5) where
  release j := (ex3RelN j : ℝ)
  release_nonneg _ := Nat.cast_nonneg _
  proc i j :=
    if j = 0 then (6 : ℝ)
    else if j = 1 then if i = 2 then (5 : ℝ) else ⊤
    else if j = 2 then if i = 0 then (2 : ℝ) else ⊤
    else if j = 3 then if i = 1 then (3 : ℝ) else ⊤
    else if i = 1 then (2 : ℝ) else ⊤
  proc_pos i j := by
    rcases fin3_cases_ep i with rfl | rfl | rfl <;>
      rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
      first | exact WithTop.coe_lt_top _ | exact WithTop.coe_lt_coe.mpr (by norm_num)

private noncomputable def ex3Dist : Distribution ex3Inst where
  x i j :=
    if i = 0 ∧ j = 0 then 4 / 6
    else if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then 1 / 6
    else if i = 1 ∧ j = 3 then 1
    else if i = 1 ∧ j = 4 then 1
    else if i = 2 ∧ j = 0 then 1 / 6
    else if i = 2 ∧ j = 1 then 1
    else 0
  nonneg i j := by
    rcases fin3_cases_ep i with rfl | rfl | rfl <;>
      rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;> norm_num
  sum_eq_one j := by
    rw [Fin.sum_univ_three]
    rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;> norm_num
  zero_of_top i j h := by
    rcases fin3_cases_ep i with rfl | rfl | rfl <;>
      rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by simp [ex3Inst])

private lemma ex3Dist_timeMatrix : ex3Dist.timeMatrix = fun i j => (ex3MatN i j : ℝ) := by
  funext i j
  rcases fin3_cases_ep i with rfl | rfl | rfl <;>
    rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (rw [ex3Dist.timeMatrix_eq_zero_of_top rfl]; simp [ex3MatN])
    | (rw [Distribution.timeMatrix_eq, ex3Inst.procReal_coe (p := 6) rfl]
       dsimp [ex3Dist, ex3MatN]; norm_num)
    | (rw [Distribution.timeMatrix_eq, ex3Inst.procReal_coe (p := 5) rfl]
       dsimp [ex3Dist, ex3MatN]; norm_num)
    | (rw [Distribution.timeMatrix_eq, ex3Inst.procReal_coe (p := 2) rfl]
       dsimp [ex3Dist, ex3MatN]; norm_num)
    | (rw [Distribution.timeMatrix_eq, ex3Inst.procReal_coe (p := 3) rfl]
       dsimp [ex3Dist, ex3MatN]; norm_num)

private def ex3Table2Trace : List (List (Fin 3 × Fin 5) × ℕ) :=
  [([(0, 0), (1, 3), (2, 1)], 3),
   ([(0, 0), (1, 4), (2, 1)], 1),
   ([(0, 2), (1, 0), (2, 1)], 1),
   ([(0, 2), (1, 4), (2, 0)], 1)]

/-- **Section 7.1, Example 3 / Table 2 (`main.tex:1164-1296`)**: the aggregated 4-step extended
trace (`δ = 3, 1, 1, 1`, makespan `6`) on the 3-machine, 5-job aggregated Theorem 1 instance
(`r = (0, 0, 4, 0, 3)`) is valid and compiles to a globally optimal makespan-6 schedule. -/
theorem example3_table2_trace :
    ∃ (inst : UnrelatedInstance (Fin 3) (Fin 5)) (d : Distribution inst)
      (steps : List (ExtendedStep (Fin 3) (Fin 5)))
      (hv : IsValidExtendedTrace inst d.timeMatrix 0 steps),
      extendedTraceMakespan steps = 6 ∧
      (extendedTraceToSchedule steps hv).IsOptimal inst ∧
      (extendedTraceToSchedule steps hv).RespectsDistribution d ∧
      (extendedTraceToSchedule steps hv).makespan = 6 := by
  have htv : natTraceValid ex3RelN ex3Compat ex3MatN 0 ex3Table2Trace = true := by decide
  have hv : IsValidExtendedTrace ex3Inst ex3Dist.timeMatrix 0 (natTraceToSteps ex3Table2Trace) := by
    rw [ex3Dist_timeMatrix]
    simpa using natTraceValid_sound (inst := ex3Inst) (fun _ => rfl)
      (fun i j hc => by
        rcases fin3_cases_ep i with rfl | rfl | rfl <;>
          rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
          simp [ex3Compat, ex3Inst] at hc ⊢)
      ex3MatN 0 ex3Table2Trace htv
  obtain ⟨hfeas, hresp, hms⟩ := extendedTraceToSchedule_feasible (natTraceToSteps ex3Table2Trace) hv
  have hlen : extendedTraceMakespan (natTraceToSteps ex3Table2Trace) = 6 := by
    rw [natTrace_makespan]; norm_num [ex3Table2Trace]
  have hlb : ∀ S' : Schedule (Fin 3) (Fin 5), S'.IsFeasible ex3Inst → 6 ≤ S'.makespan := by
    intro S' hS'
    have hlp2 := Schedule.lp2Feasible_toDistribution hS'
    have hj0 := ((Distribution.lp2Feasible_iff _ _).mp hlp2).2.2 0
    rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_three] at hj0
    have hsum := (Schedule.toDistribution hS').sum_eq_one 0
    rw [Fin.sum_univ_three] at hsum
    have hp : ∀ i : Fin 3, (Schedule.toDistribution hS').timeMatrix i 0 =
        (Schedule.toDistribution hS').x i 0 * 6 := fun i => by
      rw [Distribution.timeMatrix_eq, ex3Inst.procReal_coe (p := 6) rfl]
    linarith [hp 0, hp 1, hp 2]
  have heq6 : (extendedTraceToSchedule (natTraceToSteps ex3Table2Trace) hv).makespan = 6 :=
    le_antisymm (by linarith) (hlb _ hfeas)
  exact ⟨ex3Inst, ex3Dist, natTraceToSteps ex3Table2Trace, hv, hlen,
    (Schedule.isOptimal_iff ex3Inst _).mpr ⟨hfeas, fun S' hS' => by linarith [hlb S' hS']⟩,
    hresp, heq6⟩

private def ex1RelN_ep (j : Fin 5) : ℕ :=
  if j = 0 then 2 else if j = 1 then 3 else if j = 2 then 8 else if j = 3 then 0 else 5

private def ex1Compat_ep (i : Fin 4) (j : Fin 5) : Bool :=
  if (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 0 ∨ j = 4)) ∨
      (i = 2 ∧ (j = 0 ∨ j = 1)) ∨ (i = 3 ∧ (j = 0 ∨ j = 3)) then true else false

private def ex1MatN_ep (t01 t10 t20 t30 : ℕ) (i : Fin 4) (j : Fin 5) : ℕ :=
  if i = 0 ∧ j = 1 then t01
  else if i = 0 ∧ j = 2 then 13
  else if i = 1 ∧ j = 0 then t10
  else if i = 1 ∧ j = 4 then 13
  else if i = 2 ∧ j = 0 then t20
  else if i = 2 ∧ j = 1 then 15 - t01
  else if i = 3 ∧ j = 0 then t30
  else if i = 3 ∧ j = 3 then 13
  else 0

private lemma ex1Rel_ep_eq (j : Fin 5) : ex1Inst.release j = (ex1RelN_ep j : ℝ) := by
  rw [ex1Inst_release_eq]
  rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;> norm_num [ex1RelN_ep]

private lemma ex1Compat_ep_sound (i : Fin 4) (j : Fin 5) (hc : ex1Compat_ep i j = true) :
    ex1Inst.proc i j ≠ ⊤ := by
  apply ex1Inst_proc_ne_top
  rcases fin4_cases_ep i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
    simp [ex1Compat_ep] at hc ⊢

private lemma ex1Dist3_timeMatrix_ep :
    ex1Dist3.timeMatrix = fun i j => (ex1MatN_ep 5 5 4 7 i j : ℝ) := by
  funext i j
  rw [ex1Dist3_timeMatrix_eq]
  rcases fin4_cases_ep i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ex1MatN_ep, Fin.reduceEq, and_true, and_false, ↓reduceIte]; norm_num)

private lemma ex1Dist2_timeMatrix_ep :
    ex1Dist2.timeMatrix = fun i j => (ex1MatN_ep 5 5 6 5 i j : ℝ) := by
  funext i j
  rw [ex1Dist2_timeMatrix_eq]
  rcases fin4_cases_ep i with rfl | rfl | rfl | rfl <;>
    rcases fin5_cases_ep j with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ex1MatN_ep, Fin.reduceEq, and_true, and_false, ↓reduceIte]; norm_num)

private def ex1Table4Trace : List (List (Fin 4 × Fin 5) × ℕ) :=
  [([(3, 3)], 2),
   ([(1, 0), (3, 3)], 1),
   ([(0, 1), (1, 0), (3, 3)], 4),
   ([(0, 1), (1, 4), (2, 0), (3, 3)], 1),
   ([(0, 2), (1, 4), (2, 0), (3, 3)], 3),
   ([(0, 2), (1, 4), (2, 1), (3, 3)], 2),
   ([(0, 2), (1, 4), (2, 1), (3, 0)], 7),
   ([(0, 2), (2, 1)], 1)]

/-- **Section 7.1, Example 1 Distribution 3 / Table 4 (`main.tex:1526-1705`)**: the 8-step
extended trace (`δ = 2, 1, 4, 1, 3, 2, 7, 1`, makespan `21`) on `ex1Inst` / `ex1Dist3` is valid
and compiles to a globally optimal makespan-21 schedule respecting `ex1Dist3`. -/
theorem example1_dist3_table4_trace :
    ∃ (steps : List (ExtendedStep (Fin 4) (Fin 5)))
      (hv : IsValidExtendedTrace ex1Inst ex1Dist3.timeMatrix 0 steps),
      extendedTraceMakespan steps = 21 ∧
      (extendedTraceToSchedule steps hv).IsOptimal ex1Inst ∧
      (extendedTraceToSchedule steps hv).RespectsDistribution ex1Dist3 ∧
      (extendedTraceToSchedule steps hv).makespan = 21 := by
  have htv :
      natTraceValid ex1RelN_ep ex1Compat_ep (ex1MatN_ep 5 5 4 7) 0 ex1Table4Trace = true := by
    decide
  have hv :
      IsValidExtendedTrace ex1Inst ex1Dist3.timeMatrix 0 (natTraceToSteps ex1Table4Trace) := by
    rw [ex1Dist3_timeMatrix_ep]
    simpa using natTraceValid_sound ex1Rel_ep_eq ex1Compat_ep_sound (ex1MatN_ep 5 5 4 7) 0
      ex1Table4Trace htv
  obtain ⟨hfeas, hresp, hms⟩ := extendedTraceToSchedule_feasible (natTraceToSteps ex1Table4Trace) hv
  have hlen : extendedTraceMakespan (natTraceToSteps ex1Table4Trace) = 21 := by
    rw [natTrace_makespan]; norm_num [ex1Table4Trace]
  have heq21 : (extendedTraceToSchedule (natTraceToSteps ex1Table4Trace) hv).makespan = 21 :=
    le_antisymm (by linarith) (ex1_makespan_ge_21 hfeas)
  exact ⟨natTraceToSteps ex1Table4Trace, hv, hlen,
    (Schedule.isOptimal_iff ex1Inst _).mpr ⟨hfeas, fun S' hS' => by
      linarith [ex1_makespan_ge_21 hS']⟩,
    hresp, heq21⟩

private def ex1Table3Trace : List (List (Fin 4 × Fin 5) × ℕ) :=
  [([(3, 3)], 2),
   ([(1, 0), (3, 3)], 1),
   ([(0, 1), (1, 0), (3, 3)], 2),
   ([(0, 1), (1, 0), (3, 3)], 2),
   ([(0, 1), (1, 4), (2, 0), (3, 3)], 1),
   ([(0, 2), (1, 4), (2, 0), (3, 3)], 5),
   ([(0, 2), (1, 4), (2, 1), (3, 0)], 5),
   ([(0, 2), (1, 4), (2, 1)], 2),
   ([(0, 2), (2, 1)], 1),
   ([(2, 1)], 2)]

/-- **Suboptimality of Table 3 (`main.tex:1303-1305`, Table 3)**: the 10-step extended trace of
Table 3
(`δ = 2, 1, 2, 2, 1, 5, 5, 2, 1, 2`) on `ex1Inst` / `ex1Dist2` compiles to a feasible schedule
respecting `ex1Dist2` with makespan `23`, whereas `ex1Dist2` admits a feasible schedule of
makespan `21 < 23` — refuting the claim (`main.tex:1304`) that Table 3 / Fig. 2d is optimal
respecting Distribution 2. -/
theorem section_7_1_table3_suboptimal :
    ∃ (steps : List (ExtendedStep (Fin 4) (Fin 5)))
      (hv : IsValidExtendedTrace ex1Inst ex1Dist2.timeMatrix 0 steps),
      extendedTraceMakespan steps = 23 ∧
      (extendedTraceToSchedule steps hv).IsFeasible ex1Inst ∧
      (extendedTraceToSchedule steps hv).RespectsDistribution ex1Dist2 ∧
      (extendedTraceToSchedule steps hv).makespan = 23 ∧
      ∃ S_better : Schedule (Fin 4) (Fin 5),
        S_better.IsFeasible ex1Inst ∧ S_better.RespectsDistribution ex1Dist2 ∧
        S_better.makespan < (extendedTraceToSchedule steps hv).makespan := by
  have htv :
      natTraceValid ex1RelN_ep ex1Compat_ep (ex1MatN_ep 5 5 6 5) 0 ex1Table3Trace = true := by
    decide
  have hv :
      IsValidExtendedTrace ex1Inst ex1Dist2.timeMatrix 0 (natTraceToSteps ex1Table3Trace) := by
    rw [ex1Dist2_timeMatrix_ep]
    simpa using natTraceValid_sound ex1Rel_ep_eq ex1Compat_ep_sound (ex1MatN_ep 5 5 6 5) 0
      ex1Table3Trace htv
  obtain ⟨hfeas, hresp, hms⟩ := extendedTraceToSchedule_feasible (natTraceToSteps ex1Table3Trace) hv
  have hlen : extendedTraceMakespan (natTraceToSteps ex1Table3Trace) = 23 := by
    rw [natTrace_makespan]; norm_num [ex1Table3Trace]
  have hge23 : 23 ≤ (extendedTraceToSchedule (natTraceToSteps ex1Table3Trace) hv).makespan := by
    have hlast : (natTraceToSteps ex1Table3Trace).getLast? =
        some ⟨([(2, 1)] : List _).toFinset, 2⟩ := by
      simp [natTraceToSteps, ex1Table3Trace]
    have hne : (⟨([(2, 1)] : List _).toFinset, (2 : ℝ)⟩ : ExtendedStep (Fin 4) (Fin 5)).matching
        |>.Nonempty := ⟨(2, 1), by simp⟩
    obtain ⟨b, hb, hstop⟩ := compileStepsBlocks_exists_stop_eq 0 (natTraceToSteps ex1Table3Trace)
      (isValidExtendedTrace_pos hv) _ hlast hne
    have hle :=
      Schedule.stop_le_makespan
        (S := extendedTraceToSchedule (natTraceToSteps ex1Table3Trace) hv) hb
    have hsum : ((natTraceToSteps ex1Table3Trace).map ExtendedStep.duration).sum = 23 := hlen
    linarith
  have heq23 : (extendedTraceToSchedule (natTraceToSteps ex1Table3Trace) hv).makespan = 23 :=
    le_antisymm (by linarith) hge23
  obtain ⟨S_opt, hOpt, hOpt_resp, hOpt_ms⟩ := ex1Dist2_admits_opt_schedule
  exact ⟨natTraceToSteps ex1Table3Trace, hv, hlen, hfeas, hresp, heq23, S_opt,
    ((Schedule.isOptimal_iff ex1Inst S_opt).mp hOpt).1, hOpt_resp, by linarith⟩

/-! ### Refutation of the Section 7.1 optimality claim (`main.tex:107-109, 1137-1138, 1723`) -/

private def sec71RelN (j : Fin 3) : ℕ :=
  if j = 0 then 0 else 4

private def sec71Compat (i : Fin 2) (j : Fin 3) : Bool :=
  if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) then false else true

/-- 2-machine, 3-job counterexample instance for Section 7.1: `r = (0, 4, 4)`,
`p_{0,0} = p_{1,0} = 8`, `p_{0,1} = 10`, `p_{1,1} = ∞`, `p_{0,2} = ∞`, `p_{1,2} = 8`. -/
def sec71CounterInst : UnrelatedInstance (Fin 2) (Fin 3) where
  release j := (sec71RelN j : ℝ)
  release_nonneg _ := Nat.cast_nonneg _
  proc i j :=
    if j = 0 then (8 : ℝ)
    else if j = 1 then if i = 0 then (10 : ℝ) else ⊤
    else if i = 1 then (8 : ℝ) else ⊤
  proc_pos i j := by
    fin_cases i <;> fin_cases j <;>
      first | exact WithTop.coe_lt_top _ | exact WithTop.coe_lt_coe.mpr (by norm_num)

/-- `LP3`- and `MILP`-optimal distribution for `sec71CounterInst` with processing-time matrix
`T = [[4, 10, 0], [4, 0, 8]]` (machine loads `14` and `12`). -/
noncomputable def sec71CounterDist : Distribution sec71CounterInst where
  x i j :=
    if j = 0 then 1 / 2
    else if j = 1 then if i = 0 then 1 else 0
    else if i = 1 then 1 else 0
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  sum_eq_one j := by rw [Fin.sum_univ_two]; fin_cases j <;> norm_num
  zero_of_top i j h := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by simp [sec71CounterInst])

private def sec71MatN (i : Fin 2) (j : Fin 3) : ℕ :=
  if i = 0 ∧ j = 0 then 4
  else if i = 0 ∧ j = 1 then 10
  else if i = 1 ∧ j = 0 then 4
  else if i = 1 ∧ j = 2 then 8
  else 0

private lemma sec71CounterDist_tm (i : Fin 2) (j : Fin 3) :
    sec71CounterDist.timeMatrix i j = (sec71MatN i j : ℝ) / ((1 : ℕ) : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    first
    | (rw [sec71CounterDist.timeMatrix_eq_zero_of_top rfl]; simp [sec71MatN])
    | (rw [Distribution.timeMatrix_eq, sec71CounterInst.procReal_coe (p := 8) rfl]
       dsimp [sec71CounterDist, sec71MatN]; norm_num)
    | (rw [Distribution.timeMatrix_eq, sec71CounterInst.procReal_coe (p := 10) rfl]
       dsimp [sec71CounterDist, sec71MatN]; norm_num)

private def sec71OptBlocks : List (ScaledBlock 2 3) :=
  [⟨0, 0, 0, 3⟩, ⟨0, 1, 4, 14⟩, ⟨0, 0, 14, 15⟩,
   ⟨1, 0, 3, 7⟩, ⟨1, 2, 7, 15⟩]

/-- **Refutation of the Section 7.1 optimality claim (`main.tex:107-109, 189-191, 1137-1138,
1723-1725`)**: on the 2-machine, 3-job instance `sec71CounterInst` (`r = (0, 4, 4)`), the
distribution `sec71CounterDist` (`T = [[4, 10, 0], [4, 0, 8]]`) satisfies all standing hypotheses:
1. `sec71CounterDist` is optimal for both `LP3` and `MILP` (at value `14`).
2. There exists a globally optimal schedule `S_opt` respecting `sec71CounterDist` with makespan
   `15` (and every feasible schedule of `sec71CounterInst` has makespan `≥ 15`).
3. At `τ = 0`, Job `0` is the unique released job (`r_0 = 0 < 4 = r_1 = r_2`), and Machine `0`
   strictly dominates Machine `1` in remaining load (`14 > 12`), so the Section 7.1 greedy
   max-load tie-breaking rule (`main.tex:1155-1159`) uniquely forces `D¹ = {(0, 0)}`.
4. **(Literal Lawler–Labetoulle jump formula, `main.tex:880-895, 1130-1132`)**: taking
   `δ¹ = min(4, 14 - 12, 4) = 2` reaches `(T², τ = 2)` where both machines are tight at load `12`
   and only Job `0` is released (`r_1 = r_2 = 4 > 2`), so for EVERY valid matching `D²` of
   released entries, at least one tight machine `i_unc` is uncovered and the literal jump formula
   yields `δ² = C_2 - rowSum(i_unc) = 0` (the procedure stalls).
5. **(Non-stalling Table 3/4 jump rule)**: taking `δ¹ = min(T_{00}, r_1 - 0) = 4` reaches
   `(T², τ = 4)` where Machine `1` still has remaining load `12`, so EVERY valid continuation
   trace `tail` from `(T², 4)` (under ANY subsequent matching/jump choices) has total makespan
   `4 + extendedTraceMakespan tail ≥ 16 > 15`. -/
theorem section_7_1_not_optimal_respecting_distribution :
    sec71CounterDist.LP3Optimal 14 ∧
    sec71CounterDist.MILPOptimal 14 ∧
    (∃ S_opt : Schedule (Fin 2) (Fin 3),
      S_opt.IsOptimal sec71CounterInst ∧ S_opt.RespectsDistribution sec71CounterDist ∧
      S_opt.makespan = 15) ∧
    (sec71CounterDist.machineLoad 1 < sec71CounterDist.machineLoad 0 ∧
      ∀ D : Finset (Fin 2 × Fin 3), IsPartialMatching D → D.Nonempty →
        (∀ p ∈ D, sec71CounterInst.release p.2 ≤ 0 ∧ 0 < sec71CounterDist.timeMatrix p.1 p.2) →
        (∀ p ∈ D, ∀ q : Fin 2 × Fin 3,
          sec71CounterInst.release q.2 ≤ 0 → 0 < sec71CounterDist.timeMatrix q.1 q.2 →
          sec71CounterDist.machineLoad q.1 ≤ sec71CounterDist.machineLoad p.1) →
        D = {(0, 0)}) ∧
    (let T2a : Fin 2 → Fin 3 → ℝ :=
        fun i j => sec71CounterDist.timeMatrix i j - if (i, j) = (0, 0) then 2 else 0;
      (∑ j : Fin 3, T2a 0 j = 12 ∧ ∑ j : Fin 3, T2a 1 j = 12) ∧
      ∀ D : Finset (Fin 2 × Fin 3), IsPartialMatching D →
        (∀ p ∈ D, sec71CounterInst.release p.2 ≤ 2 ∧ 0 < T2a p.1 p.2) →
        ∃ i : Fin 2, ∑ j : Fin 3, T2a i j = 12 ∧ ∀ j : Fin 3, (i, j) ∉ D) ∧
    (let T2b : Fin 2 → Fin 3 → ℝ :=
        fun i j => sec71CounterDist.timeMatrix i j - if (i, j) = (0, 0) then 4 else 0;
      ∀ tail : List (ExtendedStep (Fin 2) (Fin 3)),
        IsValidExtendedTrace sec71CounterInst T2b 4 tail →
        16 ≤ 4 + extendedTraceMakespan tail) := by
  have hlp3_lb :
      ∀ (d' : Distribution sec71CounterInst) (C' : ℝ), d'.LP3Feasible C' → 14 ≤ C' := by
    intro d' C' h'
    have hj1 := ((Distribution.lp3Feasible_iff d' C').mp h').2.2 1
    rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_two] at hj1
    have hz11 : d'.x 1 1 = 0 := d'.zero_of_top 1 1 rfl
    have ht11 : d'.timeMatrix 1 1 = 0 := d'.timeMatrix_eq_zero_of_top rfl
    have hx01 : d'.x 0 1 = 1 := by
      have hs := d'.sum_eq_one 1; rw [Fin.sum_univ_two] at hs; linarith
    have ht01 : d'.timeMatrix 0 1 = 10 := by
      rw [Distribution.timeMatrix_eq, hx01, sec71CounterInst.procReal_coe (p := 10) rfl]; ring
    have hr1 : sec71CounterInst.release 1 = 4 := by simp [sec71CounterInst, sec71RelN]
    linarith
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
  have hmilp14 : sec71CounterDist.MILPFeasible 14 := by
    rw [Distribution.milpFeasible_iff]
    refine ⟨by norm_num, fun i => ?_, fun j => ?_, fun i j _ => ?_⟩
    · rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_three]
      rcases hfin2 i with rfl | rfl <;> (simp only [sec71CounterDist_tm, sec71MatN]; norm_num)
    · rw [Distribution.jobLoad_eq_sum, Fin.sum_univ_two]
      rcases fin3_cases_ep j with rfl | rfl | rfl <;>
        (simp only [sec71CounterDist_tm, sec71MatN]
         simp only [sec71CounterInst, sec71RelN]
         norm_num)
    · rw [Finset.sum_filter, Fin.sum_univ_three]
      rcases hfin2 i with rfl | rfl <;> rcases fin3_cases_ep j with rfl | rfl | rfl <;>
        (simp only [sec71CounterDist_tm, sec71MatN]
         simp only [sec71CounterInst, sec71RelN]
         norm_num)
  have hLP3_opt : sec71CounterDist.LP3Optimal 14 :=
    (Distribution.lp3Optimal_iff _ _).mpr
      ⟨Distribution.lp3Feasible_of_milpFeasible hmilp14, hlp3_lb⟩
  have hMILP_opt : sec71CounterDist.MILPOptimal 14 :=
    (Distribution.milpOptimal_iff _ _).mpr
      ⟨hmilp14, fun d' C' h' => hlp3_lb d' C' (Distribution.lp3Feasible_of_milpFeasible h')⟩
  have hv15 : scaledBlocksValid sec71OptBlocks sec71RelN sec71Compat = true := by decide
  have hmat15 : scaledBlocksMatchesMatrix sec71OptBlocks sec71MatN = true := by decide
  have hmak15 : scaledBlocksMakespanLe sec71OptBlocks 15 = true := by decide
  have hrel15 : ∀ j : Fin 3, sec71CounterInst.release j = (sec71RelN j : ℝ) / ((1 : ℕ) : ℝ) :=
    fun _ => by simp [sec71CounterInst]
  have hcompat15 : ∀ i j, sec71Compat i j = true → sec71CounterInst.proc i j ≠ ⊤ := by
    intro i j hc
    fin_cases i <;> fin_cases j <;> simp [sec71Compat, sec71CounterInst] at hc ⊢
  obtain ⟨hfeas15, hresp15, hms15⟩ := scaledBlocksToSchedule_sound (d := sec71CounterDist)
    Nat.one_pos hrel15 hcompat15 sec71CounterDist_tm hv15 hmat15 hmak15
  let S_opt := scaledBlocksToSchedule 1 Nat.one_pos sec71OptBlocks
    (scaledBlocksValid_start_lt_stop hv15)
  have hlb15 :
      ∀ S' : Schedule (Fin 2) (Fin 3), S'.IsFeasible sec71CounterInst → 15 ≤ S'.makespan := by
    intro S' hS'
    let d' := Schedule.toDistribution hS'
    have htm_eq : ∀ i j, S'.timeSpent i j = d'.timeMatrix i j :=
      fun i j => (Schedule.toDistribution_timeMatrix hS' i j).symm
    have ht11 : d'.timeMatrix 1 1 = 0 := d'.timeMatrix_eq_zero_of_top rfl
    have ht02 : d'.timeMatrix 0 2 = 0 := d'.timeMatrix_eq_zero_of_top rfl
    have ht01 : d'.timeMatrix 0 1 = 10 := by
      have hz := d'.zero_of_top 1 1 rfl
      have hs := d'.sum_eq_one 1; rw [Fin.sum_univ_two] at hs
      rw [Distribution.timeMatrix_eq, show d'.x 0 1 = 1 by linarith,
        sec71CounterInst.procReal_coe (p := 10) rfl]; ring
    have ht12 : d'.timeMatrix 1 2 = 8 := by
      have hz := d'.zero_of_top 0 2 rfl
      have hs := d'.sum_eq_one 2; rw [Fin.sum_univ_two] at hs
      rw [Distribution.timeMatrix_eq, show d'.x 1 2 = 1 by linarith,
        sec71CounterInst.procReal_coe (p := 8) rfl]; ring
    have ht0_sum : d'.timeMatrix 0 0 + d'.timeMatrix 1 0 = 8 := by
      have hs := d'.sum_eq_one 0; rw [Fin.sum_univ_two] at hs
      have hp0 : d'.timeMatrix 0 0 = d'.x 0 0 * 8 := by
        rw [Distribution.timeMatrix_eq, sec71CounterInst.procReal_coe (p := 8) rfl]
      have hp1 : d'.timeMatrix 1 0 = d'.x 1 0 * 8 := by
        rw [Distribution.timeMatrix_eq, sec71CounterInst.procReal_coe (p := 8) rfl]
      linarith
    have h4le : (4 : ℝ) ≤ S'.makespan := by
      have hpos : 0 < S'.timeSpent 0 1 := by rw [htm_eq 0 1, ht01]; norm_num
      have hrel := hS'.toIsValid.release_le_makespan_of_timeSpent_pos hpos
      simpa [sec71CounterInst, sec71RelN] using hrel
    have hsplit := sum_machine_work_le_split hS'.toIsValid (Finset.univ : Finset (Fin 2)) h4le
    have hlhs : ∑ i : Fin 2, ∑ j : Fin 3, S'.timeSpent i j = 26 := by
      simp_rw [htm_eq]
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_three]
      linarith
    have hclip_sum :
        ∑ i : Fin 2, ∑ j : Fin 3, intervalListDuration (clipIntervals 0 4 (S'.intervalsOn i j)) ≤
          4 := by
      rw [Finset.sum_comm]
      simp_rw [clip_job_sum_eq]
      rw [Fin.sum_univ_three]
      have hj0 := clip_job_duration_le_sub_release hS'.toIsValid 0 (T := 4)
        (by simp [sec71CounterInst, sec71RelN])
      have hj1 := hS'.toIsValid.clip_job_before_release_eq_zero 1 (T := 4)
        (by simp [sec71CounterInst, sec71RelN])
      have hj2 := hS'.toIsValid.clip_job_before_release_eq_zero 2 (T := 4)
        (by simp [sec71CounterInst, sec71RelN])
      norm_num [sec71CounterInst, sec71RelN] at hj0
      linarith
    have hcard : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by norm_num
    rw [hlhs, hcard] at hsplit
    linarith
  have heq15 : S_opt.makespan = 15 := le_antisymm (by simpa using hms15) (hlb15 S_opt hfeas15)
  have hload0 : sec71CounterDist.machineLoad 0 = 14 := by
    rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_three]
    simp only [sec71CounterDist_tm, sec71MatN]; norm_num
  have hload1 : sec71CounterDist.machineLoad 1 = 12 := by
    rw [Distribution.machineLoad_eq_sum, Fin.sum_univ_three]
    simp only [sec71CounterDist_tm, sec71MatN]; norm_num
  refine ⟨hLP3_opt, hMILP_opt,
    ⟨S_opt, (Schedule.isOptimal_iff sec71CounterInst S_opt).mpr ⟨hfeas15, fun S' hS' => by
      linarith [hlb15 S' hS']⟩, hresp15, heq15⟩,
    ⟨by linarith, fun D _ hne hrel_ok hgreedy => ?_⟩, ?_, ?_⟩
  · have hsub : D ⊆ {(0, 0)} := by
      intro p hp
      rw [Finset.mem_singleton]
      have h00_rel : sec71CounterInst.release 0 ≤ 0 := by simp [sec71CounterInst, sec71RelN]
      have h00_pos : 0 < sec71CounterDist.timeMatrix 0 0 := by
        rw [sec71CounterDist_tm]; simp [sec71MatN]
      have hml := hgreedy p hp (0, 0) h00_rel h00_pos
      have hp1 : p.1 = 0 := by
        rcases p with ⟨i, j⟩
        rcases hfin2 i with rfl | rfl
        · rfl
        · dsimp only at hml; linarith
      have hp2 : p.2 = 0 := by
        have hpr := (hrel_ok p hp).1
        rcases p with ⟨i, j⟩
        rcases fin3_cases_ep j with rfl | rfl | rfl
        · rfl
        · simp [sec71CounterInst, sec71RelN] at hpr; linarith
        · simp [sec71CounterInst, sec71RelN] at hpr; linarith
      exact Prod.ext hp1 hp2
    obtain ⟨p, hp⟩ := hne
    have hp00 : p = (0, 0) := Finset.mem_singleton.mp (hsub hp)
    exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hp00 ▸ hp))
  · refine ⟨⟨?_, ?_⟩, fun D hpm hok => ?_⟩
    · rw [Fin.sum_univ_three]; simp only [sec71CounterDist_tm, sec71MatN]; norm_num
    · rw [Fin.sum_univ_three]; simp only [sec71CounterDist_tm, sec71MatN]; norm_num
    · have hrow0 : ∑ j : Fin 3, (sec71CounterDist.timeMatrix 0 j -
          if ((0 : Fin 2), j) = (0, 0) then 2 else 0) = 12 := by
        rw [Fin.sum_univ_three]; simp only [sec71CounterDist_tm, sec71MatN]; norm_num
      have hrow1 : ∑ j : Fin 3, (sec71CounterDist.timeMatrix 1 j -
          if ((1 : Fin 2), j) = (0, 0) then 2 else 0) = 12 := by
        rw [Fin.sum_univ_three]; simp only [sec71CounterDist_tm, sec71MatN]; norm_num
      have hj0_only : ∀ p ∈ D, p.2 = 0 := by
        intro p hp
        have hpr := (hok p hp).1
        rcases p with ⟨i, j⟩
        fin_cases j
        · rfl
        · simp [sec71CounterInst, sec71RelN] at hpr; linarith
        · simp [sec71CounterInst, sec71RelN] at hpr; linarith
      by_cases h00 : ((0 : Fin 2), (0 : Fin 3)) ∈ D
      · refine ⟨1, hrow1, fun j h1j => ?_⟩
        have hj0 : j = 0 := hj0_only (1, j) h1j
        subst hj0
        have heq := ((isPartialMatching_iff D).mp hpm).2 (0, 0) h00 (1, 0) h1j rfl
        have : (0 : Fin 2) = 1 := congrArg Prod.fst heq
        exact absurd this (by decide)
      · refine ⟨0, hrow0, fun j h0j => ?_⟩
        have hj0 : j = 0 := hj0_only (0, j) h0j
        exact h00 (hj0 ▸ h0j)
  · dsimp only
    intro tail htail
    have hge := isValidExtendedTrace_makespan_ge_machineLoad htail 1
    have hload_rem : ∑ j : Fin 3, (sec71CounterDist.timeMatrix 1 j -
        if ((1 : Fin 2), j) = (0, 0) then 4 else 0) = 12 := by
      rw [Fin.sum_univ_three]; simp only [sec71CounterDist_tm, sec71MatN]; norm_num
    linarith

/-- **Negated refutation of the Section 7.1 optimality claim (`main.tex:107-109, 189-191,
1137-1138, 1723-1725`)**: on `sec71CounterInst` / `sec71CounterDist` (whose globally optimal
makespan respecting `sec71CounterDist` is `15`), no valid continuation trace from the forced
greedy first step (`δ¹ = 4`) achieves makespan `≤ 15`. -/
theorem section_7_1_optimality_disproof :
    ¬ ∃ (tail : List (ExtendedStep (Fin 2) (Fin 3))),
      IsValidExtendedTrace sec71CounterInst
        (fun i j => sec71CounterDist.timeMatrix i j - if (i, j) = (0, 0) then 4 else 0)
        4 tail ∧
      4 + extendedTraceMakespan tail ≤ 15 := by
  rintro ⟨tail, htail, hle⟩
  have hge := section_7_1_not_optimal_respecting_distribution.2.2.2.2.2 tail htail
  linarith

end Papers.arxiv_2205_02351
