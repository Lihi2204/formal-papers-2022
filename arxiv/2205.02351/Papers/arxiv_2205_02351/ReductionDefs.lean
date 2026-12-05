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

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Papers.arxiv_2205_02351.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Binary-Encoded Scheduling Decision Problems and Polynomial-Time Reductions

This module defines the binary-encoded decision problems for Section 3 (`main.tex:338-415`)
of Nodari Vakhania, *On Preemptive Scheduling of Unrelated Machines Using Linear Programming*
(`arXiv:2205.02351`), together with the polynomial-time reductions `partitionToSched` and
`partitionToDist` from `Cslib.Complexity.Partition`.

## Main definitions

* `Papers.«arxiv-2205.02351».JobInput`, `SchedDecisionInstance`, `DistDecisionInstance`:
  integer scheduling and distribution decision instances with canonical binary encodings
  `encJobInput`, `encSchedDecision`, and `encDistDecision`.
* `Papers.«arxiv-2205.02351».NoSplitMakespan`: decision problem for
  `R | r_j, pmtn - no split | C_max` (Theorem 1).
* `Papers.«arxiv-2205.02351».BoundedPreemptionOpt`, `BoundedPreemptionMakespan`: decision
  problems for optimal / bounded-makespan scheduling with at most `m - 1` preemptions
  (Corollary 1).
* `Papers.«arxiv-2205.02351».NoSplitRespectingOptDist`: decision problem for minimum-makespan
  no-split scheduling respecting an optimal distribution (Corollary 2).
* `Papers.«arxiv-2205.02351».partitionToSched`, `partitionToDist`: reductions from
  `Cslib.Complexity.Partition`.

## Main results

* `computableInPolyTime_partitionToSched`: multi-tape Turing-machine polynomial-time
  computability of `partitionToSched`.
* `computableInPolyTime_partitionToDist`: multi-tape Turing-machine polynomial-time
  computability of `partitionToDist`.
-/

public section

namespace Papers.arxiv_2205_02351

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary-encoded decision instances and languages -/

/-- Integer specification of a single job: nonnegative release time `r_j` and list of machine
processing times `[p_{0,j}, ..., p_{m-1,j}]` (where `0` denotes unavailability `∞` and positive
entries denote finite integer processing times). -/
@[ext]
structure JobInput where
  /-- Nonnegative integer release time `r_j`. -/
  release : ℕ
  /-- Integer processing times across machines (`0` encodes `∞`). -/
  procTimes : List ℕ
  deriving DecidableEq

/-- Binary encoding of a `JobInput` via `encPair encNat (encList encNat)`. -/
def encJobInput : JobInput ↪ List Bool :=
  ⟨fun j => encPair encNat (encList encNat) (j.release, j.procTimes), fun a b h => by
    have h' := (encPair encNat (encList encNat)).injective h
    exact JobInput.ext (congrArg Prod.fst h') (congrArg Prod.snd h')⟩

theorem encJobInput_apply (j : JobInput) :
    encJobInput j = encPair encNat (encList encNat) (j.release, j.procTimes) := by rfl

/-- Integer decision instance for unrelated-machine scheduling: number of machines `m`, list of
job specifications, and target makespan bound `C`. -/
@[ext]
structure SchedDecisionInstance where
  /-- Number of parallel unrelated machines `m`. -/
  numMachines : ℕ
  /-- List of job release and processing-time specifications. -/
  jobs : List JobInput
  /-- Target makespan bound `C`. -/
  bound : ℕ
  deriving DecidableEq

/-- Binary encoding of a `SchedDecisionInstance`. -/
def encSchedDecision : SchedDecisionInstance ↪ List Bool :=
  ⟨fun x => encPair (encPair encNat (encList encJobInput)) encNat
      ((x.numMachines, x.jobs), x.bound),
    fun a b h => by
      have h1 := (encPair (encPair encNat (encList encJobInput)) encNat).injective h
      have h2 := congrArg Prod.fst h1
      exact SchedDecisionInstance.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
        (congrArg Prod.snd h1)⟩

theorem encSchedDecision_apply (x : SchedDecisionInstance) :
    encSchedDecision x =
      encPair (encPair encNat (encList encJobInput)) encNat ((x.numMachines, x.jobs), x.bound) := by
  rfl

/-- Decision instance pairing a scheduling instance with an explicit integer time matrix
`t_ij` (indexed as `[job][machine]`) representing a job-part distribution. -/
@[ext]
structure DistDecisionInstance where
  /-- Underlying scheduling decision instance. -/
  sched : SchedDecisionInstance
  /-- Assigned processing times `t_ij` grouped by job, then machine. -/
  timeMatrix : List (List ℕ)
  deriving DecidableEq

/-- Binary encoding of a `DistDecisionInstance`. -/
def encDistDecision : DistDecisionInstance ↪ List Bool :=
  ⟨fun x => encPair encSchedDecision (encList (encList encNat)) (x.sched, x.timeMatrix),
    fun a b h => by
      have h1 := (encPair encSchedDecision (encList (encList encNat))).injective h
      exact DistDecisionInstance.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)⟩

theorem encDistDecision_apply (x : DistDecisionInstance) :
    encDistDecision x =
      encPair encSchedDecision (encList (encList encNat)) (x.sched, x.timeMatrix) := by rfl

/-- Convert a binary-encoded scheduling decision instance into an `UnrelatedInstance`.
Positive entries `p > 0` become finite processing times `(p : ℝ)`, while `0` (or missing entries)
become `⊤` (`∞`). -/
def SchedDecisionInstance.toUnrelatedInstance (x : SchedDecisionInstance) :
    UnrelatedInstance (Fin x.numMachines) (Fin x.jobs.length) where
  release j := ((x.jobs[j]).release : ℝ)
  release_nonneg j := Nat.cast_nonneg _
  proc i j :=
    let p := (x.jobs[j]).procTimes.getD i.1 0
    if p = 0 then ⊤ else ((p : ℝ) : WithTop ℝ)
  proc_pos i j := by
    dsimp only
    split_ifs with hp
    · exact WithTop.coe_lt_top (0 : ℝ)
    · exact WithTop.coe_lt_coe.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp))

theorem SchedDecisionInstance.toUnrelatedInstance_release (x : SchedDecisionInstance)
    (j : Fin x.jobs.length) :
    x.toUnrelatedInstance.release j = ((x.jobs[j]).release : ℝ) := by rfl

theorem SchedDecisionInstance.toUnrelatedInstance_proc (x : SchedDecisionInstance)
    (i : Fin x.numMachines) (j : Fin x.jobs.length) :
    x.toUnrelatedInstance.proc i j =
      let p := (x.jobs[j]).procTimes.getD i.1 0
      if p = 0 then ⊤ else ((p : ℝ) : WithTop ℝ) := by rfl

/-- Decision version of `R | r_j, pmtn - no split | C_max`: instances admitting a feasible
no-split schedule with makespan at most `x.bound`. -/
def NoSplitMakespan : Set SchedDecisionInstance :=
  {x | ∃ S : Schedule (Fin x.numMachines) (Fin x.jobs.length),
    S.IsFeasible x.toUnrelatedInstance ∧ S.IsNoSplit ∧ S.makespan ≤ x.bound}

/-- Pure optimal-schedule decision problem for Corollary 1: instances of `R | r_j, pmtn | C_max`
admitting a globally optimal schedule with at most `m - 1` preemptions. -/
def BoundedPreemptionOpt : Set SchedDecisionInstance :=
  {x | ∃ S : Schedule (Fin x.numMachines) (Fin x.jobs.length),
    S.IsOptimal x.toUnrelatedInstance ∧ S.preemptions ≤ x.numMachines - 1}

/-- Bounded-makespan decision variant for Corollary 1: instances admitting a feasible preemptive
schedule with makespan at most `x.bound` and at most `m - 1` preemptions. -/
def BoundedPreemptionMakespan : Set SchedDecisionInstance :=
  {x | ∃ S : Schedule (Fin x.numMachines) (Fin x.jobs.length),
    S.IsFeasible x.toUnrelatedInstance ∧ S.preemptions ≤ x.numMachines - 1 ∧
      S.makespan ≤ x.bound}

/-- Decision problem for Corollary 2 (`\label{sch-con}`): instances paired with a distribution
that is optimal for `LP2`, `LP3`, and `MILP`, asking whether a feasible no-split schedule
respecting that distribution achieves makespan at most `x.sched.bound`. -/
def NoSplitRespectingOptDist : Set DistDecisionInstance :=
  {x | ∃ d : Distribution x.sched.toUnrelatedInstance,
    (∀ i j, d.timeMatrix i j = ((x.timeMatrix.getD j.1 []).getD i.1 0 : ℝ)) ∧
    (∃ C : ℝ, d.LP2Optimal C ∧ d.LP3Optimal C ∧ d.MILPOptimal C) ∧
    ∃ S : Schedule (Fin x.sched.numMachines) (Fin x.sched.jobs.length),
      S.IsFeasible x.sched.toUnrelatedInstance ∧ S.RespectsDistribution d ∧
        S.IsNoSplit ∧ S.makespan ≤ x.sched.bound}

theorem mem_noSplitMakespan_iff {x : SchedDecisionInstance} :
    x ∈ NoSplitMakespan ↔
      ∃ S : Schedule (Fin x.numMachines) (Fin x.jobs.length),
        S.IsFeasible x.toUnrelatedInstance ∧ S.IsNoSplit ∧ S.makespan ≤ x.bound := by rfl

theorem mem_boundedPreemptionOpt_iff {x : SchedDecisionInstance} :
    x ∈ BoundedPreemptionOpt ↔
      ∃ S : Schedule (Fin x.numMachines) (Fin x.jobs.length),
        S.IsOptimal x.toUnrelatedInstance ∧ S.preemptions ≤ x.numMachines - 1 := by rfl

theorem mem_boundedPreemptionMakespan_iff {x : SchedDecisionInstance} :
    x ∈ BoundedPreemptionMakespan ↔
      ∃ S : Schedule (Fin x.numMachines) (Fin x.jobs.length),
        S.IsFeasible x.toUnrelatedInstance ∧ S.preemptions ≤ x.numMachines - 1 ∧
          S.makespan ≤ x.bound := by rfl

theorem mem_noSplitRespectingOptDist_iff {x : DistDecisionInstance} :
    x ∈ NoSplitRespectingOptDist ↔
      ∃ d : Distribution x.sched.toUnrelatedInstance,
        (∀ i j, d.timeMatrix i j = ((x.timeMatrix.getD j.1 []).getD i.1 0 : ℝ)) ∧
        (∃ C : ℝ, d.LP2Optimal C ∧ d.LP3Optimal C ∧ d.MILPOptimal C) ∧
        ∃ S : Schedule (Fin x.sched.numMachines) (Fin x.sched.jobs.length),
          S.IsFeasible x.sched.toUnrelatedInstance ∧ S.RespectsDistribution d ∧
            S.IsNoSplit ∧ S.makespan ≤ x.sched.bound := by rfl

/-! ### Polynomial-time reductions from `Partition` -/

/-- Filter strictly positive entries of a list (preserving `Partition` membership). -/
def filterPos (l : List ℕ) : List ℕ :=
  l.filter fun n => decide (0 < n)

/-- Job list for the positive-sum Theorem 1 instance. -/
def posJobList (pos : List ℕ) : List JobInput :=
  let M := pos.sum
  [ ⟨0, [6 * M, 6 * M, 6 * M]⟩,
    ⟨0, [7 * M, 7 * M, 5 * M]⟩,
    ⟨4 * M, [2 * M, 7 * M, 7 * M]⟩,
    ⟨0, [7 * M, 3 * M, 7 * M]⟩ ] ++
  pos.map fun z => ⟨3 * M, [7 * M, 2 * z, 7 * M]⟩

/-- Optimal integer time matrix for the positive-sum Theorem 1 instance. -/
def posTimeMatrix (pos : List ℕ) : List (List ℕ) :=
  let M := pos.sum
  [[4 * M, M, M], [0, 0, 5 * M], [2 * M, 0, 0], [0, 3 * M, 0]] ++
    pos.map fun z => [0, 2 * z, 0]

/-- The scaled Theorem 1 reduction from `Partition` to `SchedDecisionInstance`:
when `M = (filterPos l).sum > 0`, constructs 3 machines, the 4 fixed jobs `J¹, J², J³, J⁴`,
and `k` partition jobs `Z_j` with release times and positive integer processing times scaled
by `M` (using `7 M` for the large entries) and target makespan `6 M`. When `M = 0` (trivial
YES-instance), outputs a fixed 3-machine, 1-job YES-instance. -/
def partitionToSched (l : List ℕ) : SchedDecisionInstance :=
  let pos := filterPos l
  let M := pos.sum
  if decide (0 < M) then
    ⟨3, posJobList pos, 6 * M⟩
  else
    ⟨3, [⟨0, [6, 6, 6]⟩], 6⟩

/-- The reduction for Corollary 2 attaching the explicit optimal time matrix to
`partitionToSched l`. -/
def partitionToDist (l : List ℕ) : DistDecisionInstance :=
  let pos := filterPos l
  let M := pos.sum
  if decide (0 < M) then
    ⟨partitionToSched l, posTimeMatrix pos⟩
  else
    ⟨partitionToSched l, [[6, 0, 0]]⟩

theorem filterPos_eq (l : List ℕ) : filterPos l = l.filter fun n => decide (0 < n) := by rfl

theorem posJobList_eq (pos : List ℕ) :
    posJobList pos =
      [ ⟨0, [6 * pos.sum, 6 * pos.sum, 6 * pos.sum]⟩,
        ⟨0, [7 * pos.sum, 7 * pos.sum, 5 * pos.sum]⟩,
        ⟨4 * pos.sum, [2 * pos.sum, 7 * pos.sum, 7 * pos.sum]⟩,
        ⟨0, [7 * pos.sum, 3 * pos.sum, 7 * pos.sum]⟩ ] ++
      pos.map fun z => ⟨3 * pos.sum, [7 * pos.sum, 2 * z, 7 * pos.sum]⟩ := by rfl

theorem posTimeMatrix_eq (pos : List ℕ) :
    posTimeMatrix pos =
      [[4 * pos.sum, pos.sum, pos.sum], [0, 0, 5 * pos.sum],
       [2 * pos.sum, 0, 0], [0, 3 * pos.sum, 0]] ++
      pos.map fun z => [0, 2 * z, 0] := by rfl

theorem partitionToSched_of_pos {l : List ℕ} (hM : 0 < (filterPos l).sum) :
    partitionToSched l = ⟨3, posJobList (filterPos l), 6 * (filterPos l).sum⟩ := by
  simp [partitionToSched, hM]

theorem partitionToSched_of_zero {l : List ℕ} (hM : (filterPos l).sum = 0) :
    partitionToSched l = ⟨3, [⟨0, [6, 6, 6]⟩], 6⟩ := by
  simp [partitionToSched, hM]

theorem partitionToDist_of_pos {l : List ℕ} (hM : 0 < (filterPos l).sum) :
    partitionToDist l = ⟨⟨3, posJobList (filterPos l), 6 * (filterPos l).sum⟩,
      posTimeMatrix (filterPos l)⟩ := by
  simp [partitionToDist, partitionToSched_of_pos hM, hM]

theorem partitionToDist_of_zero {l : List ℕ} (hM : (filterPos l).sum = 0) :
    partitionToDist l = ⟨⟨3, [⟨0, [6, 6, 6]⟩], 6⟩, [[6, 0, 0]]⟩ := by
  simp [partitionToDist, partitionToSched_of_zero hM, hM]

/-! ### Polynomial-time computability proofs -/

private lemma jobInput_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {r : α → ℕ} {ps : α → List ℕ}
    (hr : ComputableInPolyTime r encIn encNat)
    (hps : ComputableInPolyTime ps encIn (encList encNat)) :
    ComputableInPolyTime (fun x => JobInput.mk (r x) (ps x)) encIn encJobInput :=
  ComputableInPolyTime.of_enc_eq (hr.prod hps) fun x => encJobInput_apply ⟨r x, ps x⟩

private lemma schedDecision_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {m : α → ℕ} {js : α → List JobInput} {b : α → ℕ}
    (hm : ComputableInPolyTime m encIn encNat)
    (hjs : ComputableInPolyTime js encIn (encList encJobInput))
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => SchedDecisionInstance.mk (m x) (js x) (b x))
      encIn encSchedDecision :=
  ComputableInPolyTime.of_enc_eq ((hm.prod hjs).prod hb)
    fun x => encSchedDecision_apply ⟨m x, js x, b x⟩

private lemma distDecision_mk_polyTime {α : Type} {encIn : α ↪ List Bool}
    {s : α → SchedDecisionInstance} {tm : α → List (List ℕ)}
    (hs : ComputableInPolyTime s encIn encSchedDecision)
    (htm : ComputableInPolyTime tm encIn (encList (encList encNat))) :
    ComputableInPolyTime (fun x => DistDecisionInstance.mk (s x) (tm x))
      encIn encDistDecision :=
  ComputableInPolyTime.of_enc_eq (hs.prod htm)
    fun x => encDistDecision_apply ⟨s x, tm x⟩

private lemma list3_polyTime {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ : α → β}
    (h₁ : ComputableInPolyTime f₁ encIn encB)
    (h₂ : ComputableInPolyTime f₂ encIn encB)
    (h₃ : ComputableInPolyTime f₃ encIn encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x]) encIn (encList encB) := by
  have h3 := (ComputableInPolyTime.cons encB).comp (h₃.prod (ComputableInPolyTime.const []))
  have h2 := (ComputableInPolyTime.cons encB).comp (h₂.prod h3)
  exact (ComputableInPolyTime.cons encB).comp (h₁.prod h2)

private lemma list4_polyTime {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β}
    (h₁ : ComputableInPolyTime f₁ encIn encB)
    (h₂ : ComputableInPolyTime f₂ encIn encB)
    (h₃ : ComputableInPolyTime f₃ encIn encB)
    (h₄ : ComputableInPolyTime f₄ encIn encB) :
    ComputableInPolyTime (fun x => [f₁ x, f₂ x, f₃ x, f₄ x]) encIn (encList encB) := by
  have h4 := (ComputableInPolyTime.cons encB).comp (h₄.prod (ComputableInPolyTime.const []))
  have h3 := (ComputableInPolyTime.cons encB).comp (h₃.prod h4)
  have h2 := (ComputableInPolyTime.cons encB).comp (h₂.prod h3)
  exact (ComputableInPolyTime.cons encB).comp (h₁.prod h2)

private lemma mulConst_polyTime {α : Type} {encIn : α ↪ List Bool}
    (c : ℕ) {f : α → ℕ} (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => c * f x) encIn encNat :=
  ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const c).prod hf)

private lemma computableInPolyTime_filterPos :
    ComputableInPolyTime filterPos (encList encNat) (encList encNat) :=
  ComputableInPolyTime.filter ComputableInPolyTime.binary_pos

/-- The reduction `partitionToSched` runs in multi-tape Turing-machine polynomial time. -/
theorem computableInPolyTime_partitionToSched :
    ComputableInPolyTime partitionToSched (encList encNat) encSchedDecision := by
  have hpos : ComputableInPolyTime filterPos (encList encNat) (encList encNat) :=
    computableInPolyTime_filterPos
  have hM : ComputableInPolyTime (fun l => (filterPos l).sum) (encList encNat) encNat :=
    ComputableInPolyTime.binary_sum.comp hpos
  have hcond : ComputableInPolyTime (fun l => decide (0 < (filterPos l).sum))
      (encList encNat) encBool :=
    ComputableInPolyTime.binary_pos.comp hM
  have h2M := mulConst_polyTime 2 hM
  have h3M := mulConst_polyTime 3 hM
  have h4M := mulConst_polyTime 4 hM
  have h5M := mulConst_polyTime 5 hM
  have h6M := mulConst_polyTime 6 hM
  have h7M := mulConst_polyTime 7 hM
  have hfixed : ComputableInPolyTime
      (fun l =>
        [ JobInput.mk 0 [6 * (filterPos l).sum, 6 * (filterPos l).sum, 6 * (filterPos l).sum],
          JobInput.mk 0 [7 * (filterPos l).sum, 7 * (filterPos l).sum, 5 * (filterPos l).sum],
          JobInput.mk (4 * (filterPos l).sum)
            [2 * (filterPos l).sum, 7 * (filterPos l).sum, 7 * (filterPos l).sum],
          JobInput.mk 0 [7 * (filterPos l).sum, 3 * (filterPos l).sum, 7 * (filterPos l).sum] ])
      (encList encNat) (encList encJobInput) :=
    list4_polyTime
      (jobInput_mk_polyTime (ComputableInPolyTime.const 0) (list3_polyTime h6M h6M h6M))
      (jobInput_mk_polyTime (ComputableInPolyTime.const 0) (list3_polyTime h7M h7M h5M))
      (jobInput_mk_polyTime h4M (list3_polyTime h2M h7M h7M))
      (jobInput_mk_polyTime (ComputableInPolyTime.const 0) (list3_polyTime h7M h3M h7M))
  have hpart : ComputableInPolyTime
      (fun l => (filterPos l).map fun z =>
        JobInput.mk (3 * (filterPos l).sum) [7 * (filterPos l).sum, 2 * z, 7 * (filterPos l).sum])
      (encList encNat) (encList encJobInput) := by
    have hMfst : ComputableInPolyTime (fun p : List ℕ × ℕ => (filterPos p.1).sum)
        (encPair (encList encNat) encNat) encNat :=
      hM.comp (ComputableInPolyTime.fst (encList encNat) encNat)
    have hzsnd : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encNat) encNat) encNat :=
      ComputableInPolyTime.snd (encList encNat) encNat
    exact ComputableInPolyTime.mapWithInput hpos
      (jobInput_mk_polyTime (mulConst_polyTime 3 hMfst)
        (list3_polyTime (mulConst_polyTime 7 hMfst) (mulConst_polyTime 2 hzsnd)
          (mulConst_polyTime 7 hMfst)))
  have hjobs : ComputableInPolyTime (fun l => posJobList (filterPos l))
      (encList encNat) (encList encJobInput) :=
    (ComputableInPolyTime.listAppend encJobInput).comp (hfixed.prod hpart)
  have hthen := schedDecision_mk_polyTime (ComputableInPolyTime.const 3) hjobs h6M
  have helse : ComputableInPolyTime
      (fun _ : List ℕ => SchedDecisionInstance.mk 3 [⟨0, [6, 6, 6]⟩] 6)
      (encList encNat) encSchedDecision :=
    ComputableInPolyTime.const _
  exact ComputableInPolyTime.ite' hcond hthen helse

/-- The reduction `partitionToDist` runs in multi-tape Turing-machine polynomial time. -/
theorem computableInPolyTime_partitionToDist :
    ComputableInPolyTime partitionToDist (encList encNat) encDistDecision := by
  have hpos : ComputableInPolyTime filterPos (encList encNat) (encList encNat) :=
    computableInPolyTime_filterPos
  have hM : ComputableInPolyTime (fun l => (filterPos l).sum) (encList encNat) encNat :=
    ComputableInPolyTime.binary_sum.comp hpos
  have hcond : ComputableInPolyTime (fun l => decide (0 < (filterPos l).sum))
      (encList encNat) encBool :=
    ComputableInPolyTime.binary_pos.comp hM
  have h0 : ComputableInPolyTime (fun _ : List ℕ => (0 : ℕ)) (encList encNat) encNat :=
    ComputableInPolyTime.const 0
  have hfixedT : ComputableInPolyTime
      (fun l =>
        [ [4 * (filterPos l).sum, (filterPos l).sum, (filterPos l).sum],
          [0, 0, 5 * (filterPos l).sum],
          [2 * (filterPos l).sum, 0, 0],
          [0, 3 * (filterPos l).sum, 0] ])
      (encList encNat) (encList (encList encNat)) :=
    list4_polyTime
      (list3_polyTime (mulConst_polyTime 4 hM) hM hM)
      (list3_polyTime h0 h0 (mulConst_polyTime 5 hM))
      (list3_polyTime (mulConst_polyTime 2 hM) h0 h0)
      (list3_polyTime h0 (mulConst_polyTime 3 hM) h0)
  have hpartT : ComputableInPolyTime
      (fun l => (filterPos l).map fun z => [0, 2 * z, 0])
      (encList encNat) (encList (encList encNat)) := by
    have h0p : ComputableInPolyTime (fun _ : List ℕ × ℕ => (0 : ℕ))
        (encPair (encList encNat) encNat) encNat :=
      ComputableInPolyTime.const 0
    have hzsnd : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encNat) encNat) encNat :=
      ComputableInPolyTime.snd (encList encNat) encNat
    exact ComputableInPolyTime.mapWithInput hpos
      (list3_polyTime h0p (mulConst_polyTime 2 hzsnd) h0p)
  have hmat : ComputableInPolyTime (fun l => posTimeMatrix (filterPos l))
      (encList encNat) (encList (encList encNat)) :=
    (ComputableInPolyTime.listAppend (encList encNat)).comp (hfixedT.prod hpartT)
  have hthen := distDecision_mk_polyTime computableInPolyTime_partitionToSched hmat
  have helse := distDecision_mk_polyTime computableInPolyTime_partitionToSched
    (ComputableInPolyTime.const [[6, 0, 0]])
  exact ComputableInPolyTime.ite' hcond hthen helse

end Papers.arxiv_2205_02351
